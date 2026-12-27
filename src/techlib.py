"""Technology-independent combinational Liberty reader and NLDM database.

Time and input slew are in ns, capacitances in pF. Area stays in the library's
native units. An input tuple defines the bit order of a truth table, with
inputs[0] the least significant bit of the assignment index. Files in one
corner may provide disjoint subsets of its cells. Corners may have different
pin orderings, templates, characterization units and operating conditions.
"""
from __future__ import annotations

import bisect
from dataclasses import dataclass
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
from tempfile import NamedTemporaryFile

LIMIT = 1e9
SCHEMA = "nldm-2"
_ID = re.compile(r"[a-zA-Z_][a-zA-Z_0-9$]*")
_OP = re.compile(r"[A-Za-z_][A-Za-z0-9_$]*|[!~'()&*+|^01]")
_MAX_INPUTS = 12


def logic(expr, inputs):
    """Evaluate Liberty logic as parallel truth bits without eval/exec."""
    if len(inputs) > _MAX_INPUTS or len(inputs) != len(set(inputs)):
        raise ValueError("unsupported input count or repeated pin")
    tokens = []
    pos = 0
    for match in _OP.finditer(expr):
        if expr[pos:match.start()].strip():
            raise ValueError("unsupported function operator")
        pos = match.end()
        tokens.append(match[0])
    if expr[pos:].strip() or not tokens or len(tokens) > 2048:
        raise ValueError("malformed function")
    tokens.append("")
    mask = (1 << (1 << len(inputs))) - 1
    env = {pin: mask // ((1 << (1 << i)) + 1) << (1 << i) for i, pin in enumerate(inputs)}
    env.update({"1": mask, "0": 0})
    idx = 0

    def primary(depth):
        nonlocal idx
        if depth > 64:
            raise ValueError("excessive function nesting")
        invert = False
        while tokens[idx] in ("!", "~"):
            invert = not invert
            idx += 1
        key = tokens[idx]
        idx += 1
        if key == "(":
            value = binary(1, depth + 1)
            if tokens[idx] != ")":
                raise ValueError("unclosed parenthesis in function")
            idx += 1
        elif key in env:
            value = env[key]
        else:
            raise ValueError(f"unknown pin or missing operand {key!r}")
        while tokens[idx] == "'":
            invert = not invert
            idx += 1
        return value ^ mask if invert else value

    ranks = {"+": 1, "|": 1, "*": 2, "&": 2, "^": 3}

    def binary(rank, depth):
        nonlocal idx
        value = primary(depth)
        while tokens[idx] not in ("", ")"):
            token = tokens[idx]
            op = ranks.get(token, 2)  # adjacency denotes AND
            if op < rank:
                break
            if token in ranks:
                idx += 1
            other = binary(op + 1, depth)
            if op == 1:
                value |= other
            elif op == 2:
                value &= other
            else:
                value ^= other
        return value

    value = binary(1, 0)
    if idx != len(tokens) - 1:
        raise ValueError("extra closing parenthesis in function")
    return value


def _swap(truth, count, i, j):
    result = 0
    for row in range(1 << count):
        flip = ((row >> i) ^ (row >> j)) & 1
        source = row ^ (flip << i) ^ (flip << j)
        result |= ((truth >> source) & 1) << row
    return result


@dataclass(frozen=True)
class Table:
    x: tuple[float, ...]
    y: tuple[float, ...]
    z: tuple[float, ...]

    def lookup(self, slew, load):
        """Bilinear interpolation with linear extrapolation on each outer edge."""
        def pair(axis, value):
            if len(axis) == 1:
                return 0, 0, 0.0
            i = min(max(0, bisect.bisect_right(axis, value) - 1), len(axis) - 2)
            return i, i + 1, (value - axis[i]) / (axis[i + 1] - axis[i])

        i, j, u = pair(self.x, slew)
        p, q, v = pair(self.y, load)
        n = len(self.y)
        a = (1 - v) * self.z[i*n + p] + v * self.z[i*n + q]
        b = (1 - v) * self.z[j*n + p] + v * self.z[j*n + q]
        return (1 - u) * a + u * b


@dataclass(frozen=True)
class Arc:
    src: str
    dst: str
    sense: int
    rise: Table
    fall: Table
    rise_slew: Table
    fall_slew: Table


@dataclass(frozen=True)
class View:
    caps: dict[str, float]
    max_cap: dict[str, float]
    max_slew: dict[str, float]
    max_fanout: dict[str, float]
    arcs: tuple[Arc, ...]


@dataclass(frozen=True)
class Cell:
    name: str
    area: float
    inputs: tuple[str, ...]
    outputs: dict[str, int]
    views: dict[str, View]

    def equivalent_pins(self):
        """Pairs whose exchange preserves every Boolean output (not the delay)."""
        n = len(self.inputs)
        return [(self.inputs[i], self.inputs[j]) for i, j in itertools.combinations(range(n), 2)
                if all(_swap(t, n, i, j) == t for t in self.outputs.values())]


@dataclass(frozen=True)
class Technology:
    corners: tuple[str, ...]
    cells: dict[str, Cell]
    digest: str
    sources: dict[str, tuple[str, ...]]
    skipped: dict[str, str]

    def find_cells(self, inputs, *truths):
        """Match a signature including all outputs, ignoring output ordering."""
        return [c for c in self.cells.values() if len(c.inputs) == inputs
                and sorted(c.outputs.values()) == sorted(truths)]


def models(tech, used):
    """Emit independent Verilog models directly from the stored truth tables."""
    for name in sorted(used):
        cell = tech.cells[name]
        ports = ["input " + x for x in cell.inputs] + ["output " + x for x in cell.outputs]
        yield "module " + name + "(" + ",".join(ports) + ");"
        for pin, truth in cell.outputs.items():
            terms = []
            for row in range(1 << len(cell.inputs)):
                if truth >> row & 1:
                    term = " & ".join(("" if row >> i & 1 else "~") + x
                                     for i, x in enumerate(cell.inputs))
                    terms.append("(" + (term or "1'b1") + ")")
            yield "assign " + pin + " = " + (" | ".join(terms) or "1'b0") + ";"
        yield "endmodule"


# Quoted attributes can contain braces, comments or parentheses. Parse structure
# first and discard non-timing groups, notably large CCS and power waveforms.
_LEX = re.compile(r'\s+|\\\r?\n|/\*.*?\*/|//[^\n]*|"[^"\\]*(?:\\.[^"\\]*)*"|[^"(){}:;,\s/\\]+|.', re.S)
_CHILDREN = {
    "library": {"lu_table_template", "cell", "type"},
    "cell": {"pin", "ff", "ff_bank", "latch", "latch_bank", "statetable", "bus", "bundle", "memory"},
    "pin": {"timing", "memory_read", "memory_write"},
    "bus": {"memory_read", "memory_write", "pin"},
    "timing": {"cell_rise", "cell_fall", "rise_transition", "fall_transition"},
}
_SPLIT = re.compile(r"[,\s]+")
_CONTINUATION = re.compile(r"\\\r?\n")


def _tokens(text):
    for m in _LEX.finditer(text):
        token = m[0]
        if token[0].isspace() or token.startswith(("/*", "//", "\\\n", "\\\r\n")):
            continue
        if token == '"':
            raise ValueError("unterminated Liberty string")
        yield token


def _unquote(token):
    if token.startswith('"'):
        return _CONTINUATION.sub(" ", token[1:-1]).replace('\\"', '"')
    return token


def _group(stream, kind, depth=0):
    if depth > 64:
        raise ValueError("excessive Liberty nesting")
    attrs = {}
    children = {}
    keys = _CHILDREN.get(kind, ())
    while True:
        key = next(stream)
        if key == "}":
            return attrs, children
        if key == ";":
            continue
        mode = next(stream)
        if mode == ":":
            if key == "area":
                # A scalar area is unambiguous even in a semicolon-free export.
                attrs[key] = _unquote(next(stream))
                continue
            values = []
            for token in stream:
                if token == ";":
                    break
                if token in ("{", "}"):
                    raise ValueError(f"missing semicolon for {key}")
                values.append(_unquote(token))
            attrs[key] = " ".join(values)
        elif mode == "(":
            args = []
            nesting = 1
            for token in stream:
                nesting += (token == "(") - (token == ")")
                if not nesting:
                    break
                if token != ",":
                    args.append(_unquote(token))
            tail = next(stream)
            if tail == ";":
                attrs[key] = " ".join(args)
            elif tail != "{":
                raise ValueError(f"expected group body after {key}()")
            elif key in keys:
                contents = _group(stream, key, depth + 1)
                children.setdefault(key, []).append((" ".join(args), *contents))
            else:
                nesting = 1
                for token in stream:
                    nesting += (token == "{") - (token == "}")
                    if not nesting:
                        break
        else:
            raise ValueError(f"invalid Liberty attribute {key!r}")


def _parse(text):
    stream = _tokens(text)
    try:
        if next(stream) != "library" or next(stream) != "(":
            raise ValueError("expected library(name)")
        name = _unquote(next(stream))
        if not name or next(stream) != ")" or next(stream) != "{":
            raise ValueError("invalid library header")
        tree = _group(stream, "library")
        if any(t != ";" for t in stream):
            raise ValueError("trailing text after library group")
        return tree
    except StopIteration as exc:
        raise ValueError("incomplete Liberty library") from exc


def _number(value):
    f = float(value)
    if not math.isfinite(f):
        raise ValueError("nonfinite Liberty value")
    return f


def _unit(spec, scales):
    match = re.fullmatch(r"([0-9.]+(?:[eE][+-]?\d+)?)\s*,?\s*([a-zA-Z]+)", spec.strip())
    if match and match[2].lower() in scales:
        scale = _number(match[1]) * scales[match[2].lower()]
        if math.isfinite(scale) and scale > 0:
            return scale
    raise ValueError(f"unsupported Liberty unit {spec!r}")


def _vector(spec, scale):
    result = tuple(float(v) * scale for v in _SPLIT.split(spec.strip()) if v)
    if not result or not all(map(math.isfinite, result)):
        raise ValueError("empty or nonfinite NLDM table")
    return result


def _table(group, templates, ns, pf):
    name, attrs, _ = group
    template = templates.get(name, {})
    if "values" not in attrs or "index_3" in attrs or "variable_3" in template:
        raise ValueError("unsupported NLDM dimensions or missing values")
    z = _vector(attrs["values"], ns)
    axes = {}
    order = []
    for idx, default in [(1, "input_net_transition"), (2, "total_output_net_capacitance")]:
        key = f"index_{idx}"
        var = template.get(f"variable_{idx}", default)
        spec = attrs.get(key, template.get(key))
        if spec is None:
            if f"variable_{idx}" in template or idx == 1 and "index_2" in attrs:
                raise ValueError(f"missing {key} in NLDM table")
            continue
        if var in ("input_net_transition", "input_transition_time", "related_pin_transition"):
            axis = "x"
        elif var == "total_output_net_capacitance":
            axis = "y"
        else:
            raise ValueError(f"unsupported NLDM variable {var}")
        coords = _vector(spec, ns if axis == "x" else pf)
        if axis in axes or any(a >= b for a, b in zip(coords, coords[1:])):
            raise ValueError("invalid or repeated NLDM axis")
        axes[axis] = coords
        order.append(axis)
    x = axes.get("x", (0.,))
    y = axes.get("y", (0.,))
    if len(z) != len(x) * len(y):
        raise ValueError("NLDM values and axis lengths differ")
    if order == ["y", "x"]:
        z = tuple(z[j*len(x) + i] for i in range(len(x)) for j in range(len(y)))
    return Table(x, y, z)


def _positive(value, scale):
    n = _number(value) * scale
    if not math.isfinite(n) or n < 0:
        raise ValueError("invalid physical quantity")
    return n


def _sense(truth, count, index):
    changes = set()
    for i in range(1 << count):
        if not (i >> index & 1):
            changes.add(((truth >> (i | (1 << index))) & 1) - ((truth >> i) & 1))
    changes.discard(0)
    return next(iter(changes)) if len(changes) == 1 else 0


def _cell(group, corner, library, templates, ns, pf):
    name, attrs, children = group
    if not _ID.fullmatch(name):
        raise ValueError("unsupported cell identifier")
    if set(children) - {"pin"}:
        raise ValueError("sequential, state table or bus cell")
    if attrs.get("dont_use", "false").lower() in ("true", "1"):
        raise ValueError("dont_use")
    area = _positive(attrs.get("area", "0"), 1.)
    if not area:
        raise ValueError("missing or zero area")
    pins = {}
    for key, pin, groups in children.get("pin", ()):
        if not _ID.fullmatch(key) or key in pins:
            raise ValueError("invalid or repeated pin")
        if set(groups) & {"memory_read", "memory_write"}:
            raise ValueError("memory port")
        if pin.get("direction") not in ("input", "output") or "three_state" in pin:
            raise ValueError("unsupported pin direction or three-state cell")
        pins[key] = (pin, groups)
    inputs = tuple(sorted(k for k, (p, _) in pins.items() if p["direction"] == "input"))
    outputs = {}
    caps, max_cap, max_slew, max_fanout, arcs = {}, {}, {}, {}, []
    for pin in inputs:
        p = pins[pin][0]
        base = p.get("capacitance", library.get("default_input_pin_cap", "0"))
        caps[pin] = max(_positive(p.get(edge + "_capacitance", base), pf) for edge in ("rise", "fall"))
    for pin in sorted(set(pins) - set(inputs)):
        p, children = pins[pin]
        truth = logic(p.get("function", ""), inputs)
        outputs[pin] = truth

        def limit(key, scale):
            value = p.get(key, library.get("default_" + key))
            return LIMIT if value is None else _positive(value, scale)

        max_cap[pin] = limit("max_capacitance", pf)
        max_slew[pin] = limit("max_transition", ns)
        max_fanout[pin] = limit("max_fanout", 1.)
        seen = set()
        for _, attr, arc in children.get("timing", ()):
            if attr.get("timing_type", "combinational") != "combinational":
                continue
            related = attr.get("related_pin", "").split()
            if not related or any(src not in inputs for src in related):
                raise ValueError("unknown timing source pin")
            tables = []
            for key in ("cell_rise", "cell_fall", "rise_transition", "fall_transition"):
                groups = arc.get(key, ())
                if len(groups) != 1:
                    raise ValueError(f"missing or repeated {key}")
                tables.append(_table(groups[0], templates, ns, pf))
            for src in related:
                sense = attr.get("timing_sense")
                sense = ({"positive_unate": 1, "negative_unate": -1, "non_unate": 0}.get(sense)
                         if sense else _sense(truth, len(inputs), inputs.index(src)))
                if sense is None:
                    raise ValueError("invalid timing sense")
                arcs.append(Arc(src, pin, sense, *tables))
                seen.add(src)
        # A multi-output cell need only characterize each output's support.
        required = {src for i, src in enumerate(inputs)
                    if src not in seen and any((truth >> k ^ truth >> (k ^ (1 << i))) & 1
                                               for k in range(1 << len(inputs)))}
        if required:
            raise ValueError(f"incomplete timing arcs for {pin}")
    if not outputs:
        raise ValueError("missing combinational output")
    arcs.sort(key=lambda arc: (arc.dst, arc.src, arc.sense))
    view = View(caps, max_cap, max_slew, max_fanout, tuple(arcs))
    return Cell(name, area, inputs, outputs, {corner: view})


def _library(raw, corner):
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    library, children = _parse(raw.decode("utf-8-sig", errors="replace"))
    ns = _unit(library.get("time_unit", "1ns"), {"fs": 1e-6, "ps": 1e-3, "ns": 1., "us": 1e3})
    pf = _unit(library.get("capacitive_load_unit", "1pf"),
               {"af": 1e-6, "ff": 1e-3, "pf": 1., "nf": 1e3})
    templates = {key: t for key, t, _ in children.get("lu_table_template", ())}
    for group in children.get("cell", ()):
        try:
            yield group[0], _cell(group, corner, library, templates, ns, pf), None
        except ValueError as exc:
            yield group[0], None, str(exc)


def _sources(corners):
    if not corners:
        raise ValueError("at least one Liberty corner is required")
    paths, sources = {}, {}
    for name, filenames in corners.items():
        if not re.fullmatch(r"[A-Za-z0-9_.+-]+", name) or name in (".", ".."):
            raise ValueError(f"invalid Liberty corner name {name!r}")
        if isinstance(filenames, (str, os.PathLike)):
            filenames = [filenames]
        files = tuple(Path(p) for p in filenames)
        if not files:
            raise ValueError(f"no libraries in {name}")
        paths[name] = files
        hashes = []
        for path in files:
            h = hashlib.sha256()
            with path.open("rb") as f:
                for chunk in iter(lambda: f.read(1024 * 1024), b""):
                    h.update(chunk)
            hashes.append(h.hexdigest())
        sources[name] = tuple(hashes)
    key = json.dumps([SCHEMA, list(sources.items())], separators=(",", ":"))
    return paths, sources, hashlib.sha256(key.encode()).hexdigest()


def fingerprint(corners):
    """An ordered, path-independent key. First corner supplies the nominal area."""
    return _sources(corners)[2]


def _atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile(dir=path.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            f.write(data)
        except Exception:
            f.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def _decode(data, digest, sources):
    def to_view(d):
        arcs = []
        for a in d["arcs"]:
            tables = []
            for key in ("rise", "fall", "rise_slew", "fall_slew"):
                t = a[key]
                tables.append(Table(tuple(t["x"]), tuple(t["y"]), tuple(t["z"])))
            arcs.append(Arc(a["src"], a["dst"], a["sense"], *tables))
        return View(d["caps"], d["max_cap"], d["max_slew"], d["max_fanout"], tuple(arcs))

    h, payload = data.split(b"\n", 1)
    if h != hashlib.sha256(payload).hexdigest().encode():
        raise ValueError("damaged Liberty cache")
    db = json.loads(payload)
    if digest != db["digest"]:
        raise ValueError("mismatched Liberty cache")
    cells = {}
    for name, c in db["cells"].items():
        views = {k: to_view(v) for k, v in c["views"].items()}
        cells[name] = Cell(name, c["area"], tuple(c["inputs"]), c["outputs"], views)
    return Technology(tuple(sources), cells, digest, sources, db["skipped"])


def load(corners, cache_dir=None):
    """Compile the common combinational subset of {corner: [lib, ...]}.

    Split files at one corner must have disjoint cell names. Only cells with
    identical logical signatures across all corners are returned. The optional
    cache contains characterized library data and must be kept private.
    """
    paths, sources, digest = _sources(corners)
    if cache_dir is not None:
        local = Path(cache_dir) / (digest + ".tech.json")
        try:
            return _decode(local.read_bytes(), digest, sources)
        except (FileNotFoundError, ValueError, TypeError, KeyError):
            pass
    grouped, skipped = {}, {}
    for corner, files in paths.items():
        seen = set()
        for path, expected in zip(files, sources[corner]):
            raw = path.read_bytes()
            if hashlib.sha256(raw).hexdigest() != expected:
                raise ValueError(f"Liberty source changed during import: {path}")
            try:
                for name, cell, error in _library(raw, corner):
                    if name in seen:
                        raise ValueError(f"duplicate cell {name} in corner {corner}")
                    seen.add(name)
                    if error:
                        skipped.setdefault(name, f"{corner}: {error}")
                    else:
                        grouped.setdefault(name, []).append(cell)
            except (ValueError, OSError, EOFError) as exc:
                raise ValueError(f"cannot parse {path.name}: {exc}") from exc
    cells = {}
    for name, versions in sorted(grouped.items()):
        first = versions[0]
        if len(versions) != len(paths):
            skipped.setdefault(name, "not present in all corners")
        elif any(v.inputs != first.inputs or v.outputs != first.outputs for v in versions):
            skipped[name] = "incompatible pin set or Boolean function across corners"
        else:
            views = {k: v.views[k] for k, v in zip(paths, versions)}
            cells[name] = Cell(name, first.area, first.inputs, first.outputs, views)
    if not cells:
        raise ValueError("no common combinational Liberty cells: " +
                         ", ".join(f"{k} ({skipped[k]})" for k in list(skipped)[:4]))
    tech = Technology(tuple(paths), cells, digest, sources, skipped)
    if cache_dir is not None:
        payload = json.dumps(tech, default=vars, separators=(",", ":"), allow_nan=False).encode()
        _atomic(local, hashlib.sha256(payload).hexdigest().encode() + b"\n" + payload)
    return tech


def native_cells(tech):
    """Cells covered by the native 64-row cut mapper, including joint outputs."""
    return [cell for cell in tech.cells.values()
            if 1 <= len(cell.inputs) <= 6 and all(
                t not in (0, (1 << (1 << len(cell.inputs))) - 1)
                for t in cell.outputs.values())]


def write_native(tech, filename):
    """Write the deterministic, unit-normalized text database for the native mapper."""
    cells = native_cells(tech)
    if not cells:
        raise ValueError("no common combinational cells with 1 to 6 inputs and complete timing arcs")
    lines = []

    def line(*values):
        lines.append(" ".join(map(str, values)))

    # Each row is one output timing view. The shared cell name identifies the
    # physical pin set so the native backend can charge area and input loads once.
    line(len(tech.corners), sum(len(c.outputs) for c in cells))
    line(*tech.corners)
    for c, pin, truth in ((c, pin, truth) for c in cells for pin, truth in c.outputs.items()):
        line(c.name, c.area, len(c.inputs), *c.inputs, pin, truth)
        for name in tech.corners:
            v = c.views[name]
            arcs = [arc for arc in v.arcs if arc.dst == pin]
            line(*(v.caps[k] for k in c.inputs), v.max_cap[pin], v.max_slew[pin],
                 v.max_fanout[pin], len(arcs))
            for arc in arcs:
                line(c.inputs.index(arc.src), arc.sense)
                for t in (arc.rise, arc.fall, arc.rise_slew, arc.fall_slew):
                    line(len(t.x), len(t.y), *t.x, *t.y, *t.z)
    target = Path(filename)
    _atomic(target, ("\n".join(lines) + "\n").encode("ascii"))
    return target
