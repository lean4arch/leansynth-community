"""Technology-local cell names, pin bindings and electrical sizing data.

The search uses a private structural vocabulary (e.g. a21oi, ha, mux2).
Operation names are assigned by *all* truth-table bits, including the order
of noninterchangeable pins. Only the serialization boundary uses the actual
Liberty names. A worker owns a single immutable technology context.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
import ast
import gzip
import keyword
import re
import sys

import techlib


def attributes(ctx):
    """Pin data omitted from the compact phase mapper's timing snapshot.

    The declared (average) capacitance is used by the drive estimator. STA
    still receives distinct rise and fall values. Only staged files are read.
    """
    return _attributes(tuple((corner, tuple(paths)) for corner, paths in ctx.paths.items()),
                       ctx.tech.digest)


@lru_cache(maxsize=1)
def _attributes(paths, digest):
    result = {}
    for corner, files in paths:
        for path in files:
            raw = path.read_bytes()
            if raw[:2] == b"\x1f\x8b":
                raw = gzip.decompress(raw)
            lib, children = techlib._parse(raw.decode("utf-8-sig", errors="replace"))
            ns = techlib._unit(lib.get("time_unit", "1ns"),
                               {"fs": 1e-6, "ps": 1e-3, "ns": 1., "us": 1e3})
            pf = techlib._unit(lib.get("capacitive_load_unit", "1pf"),
                               {"af": 1e-6, "ff": 1e-3, "pf": 1., "nf": 1e3})
            for cell, _, groups in children.get("cell", ()):
                for pin, attrs, parts in groups.get("pin", ()):
                    arcs = [a for _, a, _ in parts.get("timing", ())
                            if a.get("timing_type", "combinational") == "combinational"]
                    result[corner, cell, pin] = dict(
                        attrs, _pf=pf, _ns=ns,
                        _max_transition=lib.get("default_max_transition"),
                        _capacitance=lib.get("default_input_pin_cap"),
                        _related=tuple(a.get("related_pin", "") for a in arcs),
                        _sense=tuple(a.get("timing_sense") for a in arcs),
                    )
    return result


def _roles():
    """The logical operations that can be requested by a structural pass."""
    roles = {}

    def add(name, pins, expr, output="X"):
        roles[name] = (tuple(pins.split()), {output: expr})

    add("inv", "A", "~A", "Y")
    add("buf", "A", "A")
    for n in range(2, 5):
        pins = "ABCD"[:n]
        for op, symbol in (("and", "&"), ("or", "|"), ("xor", "^")):
            f = symbol.join(pins)
            add(op + str(n), " ".join(pins), f)
            neg = "xnor" if op == "xor" else "n" + op
            add(neg + str(n), " ".join(pins), "~(" + f + ")", "Y")
    for kind, pins, f in (("a21o", "A1 A2 B1", "(A1&A2)|B1"),
                          ("a22o", "A1 A2 B1 B2", "(A1&A2)|(B1&B2)"),
                          ("o21a", "A1 A2 B1", "(A1|A2)&B1"),
                          ("o22a", "A1 A2 B1 B2", "(A1|A2)&(B1|B2)"),
                          ("mux2", "A0 A1 S", "(A0&~S)|(A1&S)"),
                          ("mux4", "A0 A1 A2 A3 S0 S1",
                           "(A0&~S0&~S1)|(A1&S0&~S1)|(A2&~S0&S1)|(A3&S0&S1)")):
        add(kind, pins, f)
        add(kind + "i", pins, "~(" + f + ")", "Y")
    add("maj3", "A B C", "(A&B)|(A&C)|(B&C)")
    roles["ha"] = (("A", "B"), {"COUT": "A&B", "SUM": "A^B"})
    roles["fa"] = (("A", "B", "CIN"),
                   {"COUT": "(A&B)|(A&CIN)|(B&CIN)", "SUM": "A^B^CIN"})
    return roles


_ROLES = _roles()


@lru_cache(None)
def _patterns():
    # Map a signature in the *physical* input order to the corresponding
    # ordered roles. This also handles swapped data/select and carry pins.
    patterns = {}
    for name, (inputs, outputs) in _ROLES.items():
        for order in permutations(inputs):
            words = {techlib.logic(f, order): pin for pin, f in outputs.items()}
            key = len(order), tuple(sorted(words))
            patterns.setdefault(key, (name, order, words))
    return patterns


def _equations(inputs, outputs):
    """Simple sum-of-products fallback for functions outside the vocabulary."""
    result = {}
    for pin, truth in outputs.items():
        terms = []
        for row in range(1 << len(inputs)):
            if truth >> row & 1:
                terms.append("(" + "&".join(x if (row >> i) & 1 else "~" + x
                                           for i, x in enumerate(inputs)) + ")")
        result[pin] = "|".join(terms)
    return result


_SAFE = re.compile(r"[A-Za-z_]\w*\Z", re.ASCII)
_NATIVE = re.compile(r"([A-Za-z_]\w*?__)(\w+)_(\d+)\Z", re.ASCII)
_INSTANCE = re.compile(r"^([ \t]*)([\w$]+)([ \t]+[\w$]+[ \t]*\([^\n]*\)\s*;)", re.MULTILINE)
_PIN = re.compile(r"\.([\w$]+)(?=\s*\()")


def _namespace(cells):
    """Preserve an existing namespace only when it can be used losslessly."""
    prefixes = {m[1] if (m := _NATIVE.fullmatch(c.name)) else None for c in cells}
    if len(prefixes) == 1 and None not in prefixes:
        name = next(iter(prefixes))
        if not any(x in name for x in ("clk", "buf", "dly", "iso", "lpflow", "delay", "probe")):
            return name
    return "lsct__"


def _expression(raw, cell, inputs, outputs, fallback, pin_map):
    """Keep simple validated source equations for exact structural replay."""
    nominal = next(iter(cell.views))
    result = {}
    for pin, fn in fallback.items():
        attrs = raw.get((nominal, cell.name, pin_map[pin]), {})
        expr = attrs.get("function", "").replace("!", "~").strip()
        if all(k == v for k, v in pin_map.items()) and re.fullmatch(r"[A-Za-z0-9_ ()~&|^]+", expr):
            try:
                tree = ast.parse(expr, mode="eval")
                if (all(isinstance(x, (ast.Expression, ast.Name, ast.Load, ast.UnaryOp, ast.Invert,
                                       ast.BinOp, ast.BitAnd, ast.BitXor, ast.BitOr))
                        for x in ast.walk(tree)) and
                        not ("^" in expr and "&" in expr) and
                        techlib.logic(expr, inputs) == outputs[pin]):
                    fn = expr
            except (SyntaxError, ValueError, RecursionError):
                pass
        result[pin] = fn
    return result


def _recognize(c, prefix):
    """Check pin order as well as function class before retaining an alias."""
    native = _NATIVE.fullmatch(c.name)
    if native is None or native[1] != prefix:
        return None
    if any(not _SAFE.fullmatch(p) or keyword.iskeyword(p) for p in (*c.inputs, *c.outputs)):
        return None
    family, level = native[2], native[3]
    if family in _ROLES:
        inputs, functions = _ROLES[family]
        if inputs != c.inputs:
            return None
        reference = {p: techlib.logic(fn, inputs) for p, fn in functions.items()}
        if reference != c.outputs:
            if (family in ("buf", "inv") or len(c.outputs) != 1 or
                    not set(c.outputs) <= {"X", "Y"} or
                    tuple(c.outputs.values()) != tuple(reference.values())):
                return None
    return family, level


class Catalog:
    """A complete, reversible view of all usable cells for one project."""

    def __init__(self, tech, raw=None):
        raw = raw or {}
        cells = techlib.native_cells(tech)
        self.prefix = _namespace(cells)
        self.gates, self.inputs, self.limits, self.alternatives = {}, {}, {}, {}
        self.physical, self.pins = {}, {}
        recognized = {c.name: alias for c in cells if (alias := _recognize(c, self.prefix))}
        slots = {family for family, level in recognized.values() if level == "1"}
        waiting = defaultdict(list)
        for c in cells:
            key = len(c.inputs), tuple(sorted(c.outputs.values()))
            role, order, words = _patterns().get(key, (None, (), {}))
            native = recognized.get(c.name)
            if native and (not role or role in slots):
                pins = {p: p for p in (*c.inputs, *c.outputs)}
                self._register(c, c.name, pins, c.inputs, c.outputs, raw)
                continue
            if role:
                pins = dict(zip(order, c.inputs))
                pins.update({words[t]: p for p, t in c.outputs.items()})
                inputs, expr = _ROLES[role]
                outputs = {p: techlib.logic(f, inputs) for p, f in expr.items()}
            else:
                inputs = tuple(f"I{i}" for i in range(len(c.inputs)))
                pins = dict(zip(inputs, c.inputs))
                outputs = {}
                for i, (physical, word) in enumerate(sorted(c.outputs.items(), key=lambda x: x[1])):
                    out = "X" if len(c.outputs) == 1 else f"O{i}"
                    pins[out] = physical
                    outputs[out] = word
                role = "lut" + str(len(inputs)) + "_" + "_".join(f"{x:x}" for x in outputs.values())
            waiting[role].append((c, pins, inputs, outputs))
        for role, group in sorted(waiting.items()):
            level = 1
            # Keep every electrically distinct drive. No suffix or family
            # spelling is needed for a library with arbitrary identifiers.
            for c, pins, inputs, outputs in sorted(group, key=lambda z: (z[0].area, z[0].name)):
                while self.has(role + "_" + str(level)):
                    level += 1
                name = self.prefix + role + "_" + str(level)
                self._register(c, name, pins, inputs, outputs, raw)
                level += 1
        self.identity = all(k == v and all(p == q for p, q in self.pins[k].items())
                            for k, v in self.physical.items())
        self.internal = {p: k for k, p in self.physical.items()}
        self._reverse_pins = {k: {q: p for p, q in v.items()} for k, v in self.pins.items()}
        groups = defaultdict(list)
        for k, (area, ins, outs) in self.gates.items():
            signature = tuple((pin, techlib.logic(fn, ins)) for pin, fn in outs.items())
            groups[k.rsplit("_", 1)[0], ins, signature].append(k)
        for group in groups.values():
            drives = sorted(group, key=lambda k: (self.gates[k][0], k))
            for k in group:
                self.alternatives[k] = drives

    def _register(self, c, name, pins, inputs, outputs, raw):
        if name in self.physical or set(pins.values()) != set(c.inputs) | set(c.outputs):
            raise ValueError("non-bijective cell or pin binding")
        fallback = _ROLES.get(name[len(self.prefix):].rsplit("_", 1)[0])
        functions = (fallback[1] if fallback and fallback[1].keys() == outputs.keys()
                     else _equations(inputs, outputs))
        expr = _expression(raw, c, inputs, outputs, functions, pins)
        for pin, fn in expr.items():
            order = tuple(next(x for x in inputs if pins[x] == src) for src in c.inputs)
            if techlib.logic(fn, order) != c.outputs[pins[pin]]:
                raise ValueError("logical pin binding changed a truth table")
        self.physical[name], self.pins[name] = c.name, pins
        self.gates[name] = (c.area, inputs, expr)

        def capacitance(corner, source, fallback):
            attrs = raw.get((corner, c.name, source), {})
            if "capacitance" in attrs:
                return techlib._positive(attrs["capacitance"], attrs["_pf"])
            return fallback

        self.inputs[name] = {
            p: max(capacitance(corner, pins[p], view.caps[pins[p]])
                   for corner, view in c.views.items()) for p in inputs
        }
        self.limits[name] = {
            p: min(view.max_cap[pins[p]] for view in c.views.values()) for p in outputs
        }

    def has(self, short):
        return self.prefix + short in self.physical

    def resolve(self, short):
        if self.has(short):
            return short
        family = self.prefix + short.rsplit("_", 1)[0]
        options = (k for k in self.gates if k.rsplit("_", 1)[0] == family)
        best = min(options, key=lambda k: (self.gates[k][0], k), default=None)
        if best is None:
            raise KeyError(short)
        return best[len(self.prefix):]

    def export(self, text):
        """Rewrite only instance types and connected pin labels."""
        if self.identity:
            return text

        def subst(m):
            name = m[2]
            if name not in self.physical:
                if name.startswith(self.prefix):
                    raise ValueError(f"unbound internal cell {name}")
                return m[0]
            labels = self.pins[name]
            return m[1] + self.physical[name] + _PIN.sub(lambda q: "." + labels[q[1]], m[3])

        return _INSTANCE.sub(subst, text)

    def internalize(self, text):
        """Restore a previously exported physical candidate for refinement."""
        if self.identity:
            return text

        def subst(m):
            name = self.internal.get(m[2])
            if name is None:
                return m[0]
            labels = self._reverse_pins[name]
            return m[1] + name + _PIN.sub(lambda q: "." + labels[q[1]], m[3])

        return _INSTANCE.sub(subst, text)


def get():
    """Return the current worker's catalog, or None in the original worker."""
    ctx = getattr(sys.modules.get("techcontext"), "active", None)
    if ctx is None:
        return None
    return _catalog(ctx.tech.digest, id(ctx))


@lru_cache(maxsize=1)
def _catalog(digest, identity):
    ctx = sys.modules["techcontext"].active
    return Catalog(ctx.tech, attributes(ctx))
