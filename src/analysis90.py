"""Read or remeasure a frozen block and check its Boolean implementation.

The verifier compares the lowered NAND image with the mapped cells. RTL
elaboration and timing are outside that equivalence claim.
"""

from functools import lru_cache
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import random
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
CORNERS = ("ss", "tt", "ff")


def _digest(path):
    with path.open("rb") as stream:
        h = sha256()
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def _read(path):
    return json.loads(path.read_bytes())


def _trace(path, check="setup"):
    """Read the native predecessor trace, reversing it to launch order."""
    rows = []
    endpoint = None
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith(check + " slack "):
            endpoint = line.split(", endpoint ", 1)[1]
        elif endpoint is not None:
            if not line.strip():
                break
            n, edge, _, t, _, s, _, load, label = line.split(maxsplit=8)
            cell = re.fullmatch(r"(.+)\([^.]+\.([^)]+)\)", label)
            rows.append(
                dict(
                    net_id=int(n),
                    edge=edge,
                    arrival_ns=float(t),
                    slew_ns=float(s),
                    load_pf=float(load),
                    instance=cell[1] if cell else label,
                    cell=cell[2] if cell else "input",
                )
            )
    rows.reverse()
    if not rows or rows[0]["cell"] != "input":
        raise ValueError(f"missing or truncated {check} path in {path.name}")
    previous = rows[0]["arrival_ns"]
    for row in rows:
        row["increment_ns"] = round(row["arrival_ns"] - previous, 8)
        previous = row["arrival_ns"]
    return endpoint, rows


def _timing(r, source, directory=None, corners=CORNERS):
    # V89 defines effective delay relative to the global IO and setup
    # allowance, including per-port overrides in the measured slack.
    budget = r["worst"] + r["slack"]
    critical = max(corners, key=lambda c: r[c])
    hold = min(corners, key=lambda c: r[c + "_hold"])
    result = dict(
        source=source,
        output_sha256=r["sha256"],
        area_um2=r["area"],
        period_ns=r["period"],
        worst_ns=r["worst"],
        setup_slack_ns=r["slack"],
        hold_slack_ns=r["hold"],
        electrical_violations=r["drc"],
        corners=[],
        critical_corner=critical,
        hold_corner=hold,
        critical_path=[],
        hold_path=[],
    )
    for c in corners:
        row = dict(
            corner=c,
            delay_ns=r[c],
            setup_slack_ns=round(budget - r[c], 6),
            hold_slack_ns=r[c + "_hold"],
        )
        if directory:
            stats = {
                words[0]: words[1:]
                for line in (directory / f"{c}.summary").read_text().splitlines()
                if (words := line.split())
            }
            for key in ("setup", "hold"):
                active, inactive, failing, slack, tns = stats[key]
                if not int(active) or abs(float(slack) - row[key + "_slack_ns"]) > 2e-6:
                    raise ValueError(f"inconsistent {c} {key} timing summary")
                row.update(
                    {
                        key + "_active": int(active),
                        key + "_inactive": int(inactive),
                        key + "_failing": int(failing),
                        key + "_tns_ns": float(tns),
                    }
                )
            for key in ("logic", "cap", "slew", "fanout", "extrapolations"):
                row[key] = int(stats[key][0])
        result["corners"].append(row)
    if directory:
        result["endpoint"], result["critical_path"] = _trace(directory / f"{critical}.paths.txt")
        result["hold_endpoint"], result["hold_path"] = _trace(
            directory / f"{hold}.paths.txt", "hold"
        )
    return result


def snapshot(out: Path, engine=None) -> dict:
    """Use the selected candidate's records without relaunching STA."""
    out = Path(out)
    base = out if engine is None else Path(engine)
    choice = _read(out / "choice.json")
    key = choice["sha256"]
    if not re.fullmatch("[0-9a-f]{64}", key):
        raise ValueError("invalid timing record digest")
    roots = (
        base / "work/scored" / key / "score",
        base / "base81/scored" / key / "score",
        base / "base81/base80/scored" / key / key,
    )
    if choice.get("mode") == "Resub":
        roots += (base / "base81/base80/Resub/check",)
    for folder in roots:
        if all(
            (folder / f"{c}.{ext}").is_file() for c in CORNERS for ext in ("summary", "paths.txt")
        ):
            try:
                return _timing(choice, "NLDM cache", folder)
            except (IndexError, KeyError, ValueError, OSError):
                # Cache may be stripped or from a different period in a sweep.
                continue
    return _timing(choice, "choice record")


def analyze(out: Path) -> dict:
    """Repeat native NLDM analysis under the exact stored SDC and clock period."""
    if _read(Path(out) / "summary.json").get("technology_sha256"):
        from techflow import retime
        return retime(Path(out).resolve())
    from map80 import prepare
    from pareto78 import score

    out = Path(out).resolve()
    summary, choice = _read(out / "summary.json"), _read(out / "choice.json")
    sdc, net = out / "design/constraints.sdc", out / "mapped.v"
    if _digest(sdc) != summary["sdc_sha256"]:
        raise ValueError("stored SDC digest mismatch")
    if not _digest(net) == summary["output_sha256"] == choice["sha256"]:
        raise ValueError("stored mapped netlist digest mismatch")
    period = float(summary["period_ns"])
    if period != float(choice["period"]):
        raise ValueError("stored clock period mismatch")
    top = choice["name"]
    reports = out / "reports"
    reports.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=reports) as temp:
        work = Path(temp)
        cfg = prepare(work, sdc, period)
        r = score(work, top, top, "sta", net, work / "timing", cfg)
        z = cfg["constraints"]
        offset = sum(z[k] for k in ("in_max", "out_max", "setup"))
        r.update(period=period, slack=round(period - offset - r["worst"], 6))
        if (
            any(
                r[k] != choice[k]
                for k in (
                    "sha256",
                    "area",
                    "drc",
                    "worst",
                    "hold",
                    *CORNERS,
                    *(c + "_hold" for c in CORNERS),
                )
            )
            or abs(r["slack"] - choice["slack"]) > 1.1e-6
        ):
            raise ValueError("recomputed timing does not match recorded choice")
        result = _timing(r, "NLDM reanalysis", work / "sta")
        dest = reports / "sta"
        dest.mkdir(exist_ok=True)
        for file in (work / "sta").iterdir():
            if file.name != "dag":
                file.replace(dest / file.name)
    return result


_ID = r"[a-zA-Z_][a-zA-Z0-9_$]*"
_NET = rf"{_ID}(?:\[\d+\])?"
_VALUE = rf"(?:{_NET}|1'b[01])"
_CONST = ("1'b0", "1'b1")


@lru_cache(maxsize=1)
def _cells():
    from cells75 import library
    from polish80 import truth

    return {
        k: (pins, dict(truth(pins, equations))) for k, (_, pins, equations) in library(HERE).items()
    }


class _Network:
    """Single-module two-state combinational netlist, one truth table per driver."""

    def __init__(self, name, ports):
        self.name, self.ports = name, ports
        self.interface = {}
        self.declared = set()
        self.inputs, self.outputs, self.gates = [], [], {}

    def declare(self, direction, base, msb=None):
        if base in self.declared:
            raise ValueError(f"duplicate declaration {base}")
        self.declared.add(base)
        if direction != "wire":
            self.interface[base] = (direction, msb)
            bits = self.inputs if direction == "input" else self.outputs
            if msb is None:
                bits.append(base)
            else:
                if msb > 1_000_000:
                    raise ValueError("port too wide for equivalence check")
                bits.extend(f"{base}[{i}]" for i in range(msb + 1))

    def add(self, dst, sources, function):
        if dst in self.gates:
            raise ValueError(f"multiple drivers for {dst}")
        self.gates[dst] = (sources, function)

    def validate(self):
        if (
            set(self.ports) != set(self.interface)
            or len(self.ports) != len(self.interface)
            or not self.inputs
            or not self.outputs
        ):
            raise ValueError("invalid module interface")
        driven = (self.declared - self.interface.keys()).union(self.outputs)
        if self.gates.keys() - driven or set(self.outputs) - self.gates.keys():
            raise ValueError("undeclared driven net or missing output")
        known = set(self.inputs).union(_CONST)
        graph = TopologicalSorter({n: s for n, (s, _) in self.gates.items()})
        for n in graph.static_order():
            if n in known:
                continue
            if n not in self.gates:
                raise ValueError(f"undriven net {n}")
            yield n, *self.gates[n]

    def simulate(self, inputs, mask):
        values = {**inputs, _CONST[0]: 0, _CONST[1]: mask}
        for n, src, table in self.validate():
            # Packed Shannon expansion, low bit of the table is row zero.
            if table == 7 and len(src) == 2:
                values[n] = mask ^ (values[src[0]] & values[src[1]])
            elif len(src) == 1 and table == 2:
                values[n] = values[src[0]]
            else:
                level = [mask if table & (1 << i) else 0 for i in range(1 << len(src))]
                for arg in src:
                    bit = values[arg]
                    level = [(lo & ~bit) | (hi & bit) for lo, hi in zip(level[::2], level[1::2])]
                values[n] = level[0]
        return {k: values[k] for k in self.outputs}


def _nand(path):
    with path.open(encoding="ascii") as f:
        ni, no, size = map(int, f.readline().split())
        pins = list(map(int, f.readline().split()))
        if not 1 <= ni <= 1_000_000 or no < 1 or no != len(pins):
            raise ValueError("invalid NAND port counts")
        names = [f"x{i}" for i in range(ni)] + [f"y{i}" for i in range(no)]
        net = _Network("top", names)
        for name in names:
            net.declare("input" if name.startswith("x") else "output", name)
        signals = [*_CONST, *net.inputs]
        for line in f:
            a, b = map(int, line.split())
            if not 0 <= min(a, b) <= max(a, b) < len(signals):
                raise ValueError("invalid NAND fanins")
            dst = f"w{len(signals)}"
            net.declare("wire", dst)
            net.add(dst, (signals[a], signals[b]), 7)
            signals.append(dst)
        if size != len(signals) or any(not 0 <= i < size for i in pins):
            raise ValueError("invalid NAND length or output")
        for y, i in zip(net.outputs, pins):
            net.add(y, (signals[i],), 2)
        return net


def _verilog(path, mapped, database=None):
    """Parse only the emitted declarations, aliases, NANDs or named cell pins."""
    lines = (s.split("//", 1)[0].strip() for s in path.read_text(encoding="utf-8").splitlines())
    lines = [s for s in lines if s]
    head = re.fullmatch(rf"module\s+({_ID})\s*\(([^)]*)\)\s*;", lines[0] if lines else "")
    if not head or lines[-1] != "endmodule":
        raise ValueError(f"expected one emitted module in {path.name}")
    net = _Network(head[1], [n.strip() for n in head[2].split(",")])
    instances = set()
    for line in lines[1:-1]:
        d = re.fullmatch(rf"(input|output|wire)\s+(?:\[(\d+):0\]\s+)?({_ID})\s*;", line)
        if d and not (d[1] == "wire" and d[2]):
            net.declare(d[1], d[3], int(d[2]) if d[2] else None)
            continue
        a = re.fullmatch(rf"assign\s+({_NET})\s*=\s*({_VALUE})\s*;", line)
        if a:
            net.add(a[1], (a[2],), 2)
            continue
        if not mapped:
            g = re.fullmatch(rf"assign\s+({_NET})\s*=\s*~\(({_VALUE})\s*&\s*({_VALUE})\)\s*;", line)
            if not g:
                raise ValueError(f"unsupported NAND image statement {line[:100]}")
            net.add(g[1], (g[2], g[3]), 7)
            continue
        inst = re.fullmatch(rf"({_ID})\s+({_ID})\s*\((.*)\)\s*;", line)
        if database is None:
            database = _cells()
        if not inst or inst[1] not in database or inst[2] in instances:
            raise ValueError(f"unsupported or duplicate cell {line[:100]}")
        instances.add(inst[2])
        inputs, outputs = database[inst[1]]
        pins = {}
        for term in inst[3].split(","):
            pin = re.fullmatch(rf"\.({_ID})\s*\(\s*({_VALUE})\s*\)", term.strip())
            if not pin or pin[1] in pins:
                raise ValueError(f"invalid pin on {inst[2]}")
            pins[pin[1]] = pin[2]
        if pins.keys() != set(inputs).union(outputs):
            raise ValueError(f"pin set mismatch on {inst[2]}")
        sources = tuple(pins[n] for n in inputs)
        for pin, table in outputs.items():
            net.add(pins[pin], sources, table)
    if net.declared & instances:
        raise ValueError("instance and signal name collision")
    return net


def _blif(file, net, inputs, outputs):
    """ABC sees only generated identifiers. Both networks share the PI/PO order."""
    names = {n: f"i{i}" for i, n in enumerate(inputs)}
    names.update({n: f"o{i}" for i, n in enumerate(outputs)})
    names.update(zip(_CONST, ("zero", "one")))
    with file.open("w", encoding="ascii", newline="\n") as f:
        print(".model circuit", file=f)
        for directive, ports in ((".inputs", inputs), (".outputs", outputs)):
            for i in range(0, len(ports), 100):
                print(directive, *(names[n] for n in ports[i : i + 100]), file=f)
        print(".names zero\n.names one\n1", file=f)
        for i, (n, src, table) in enumerate(net.validate()):
            dst = names.setdefault(n, f"w{i}")
            # Repeated pins must collapse to one BLIF input with a restricted table.
            unique = tuple(dict.fromkeys(src))
            permutation = tuple(unique.index(p) for p in src)
            print(".names", *(names[k] for k in unique), dst, file=f)
            for j in range(1 << len(unique)):
                row = sum(((j >> b) & 1) << k for k, b in enumerate(permutation))
                if (table >> row) & 1:
                    print(format(j, f"0{len(unique)}b")[::-1], "1", file=f)
        print(".end", file=f)


def _cec(reference, mapped):
    program = shutil.which("yosys-abc") or shutil.which("berkeley-abc")
    if not program:
        return "unverified", "Sampled vectors agree. Install yosys-abc or berkeley-abc for CEC."
    with TemporaryDirectory() as tmp:
        for path, net in (("gold.blif", reference), ("mapped.blif", mapped)):
            _blif(Path(tmp) / path, net, reference.inputs, reference.outputs)
        try:
            result = subprocess.run(
                [program, "-s", "-c", "cec gold.blif mapped.blif"],
                cwd=tmp,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
                timeout=120,
                check=False,
            )
        except subprocess.TimeoutExpired:
            return "unverified", "ABC equivalence check timed out after 120 seconds."
    log = result.stdout
    if not result.returncode and not re.search(r"(?im)^\s*error\b", log):
        if re.search(r"(?im)^\s*Networks are not equivalent\b", log):
            return "fail", "ABC reported that the NAND and mapped networks differ."
        if re.search(r"(?m)^\s*Networks are equivalent(?:[. ]|$)", log):
            return "pass", "ABC proved combinational equivalence to the NAND image."
    return "unverified", "ABC did not return a conclusive equivalence result."


def verify(out: Path) -> dict:
    """Fail closed. A sample without a counterexample never establishes equivalence."""
    out = Path(out)
    summary = _read(out / "summary.json")
    images = [
        out / "design" / name
        for name in ("nand.txt", "reference_nand.v")
        if (out / "design" / name).is_file()
    ]
    if len(images) != 1:
        raise ValueError("need exactly one stored NAND image")
    image, mapped = images[0], out / "mapped.v"
    nand_hash, net_hash = _digest(image), _digest(mapped)
    report = dict(
        status="unverified",
        method="integrity",
        inputs=None,
        outputs=None,
        vectors=0,
        nand_sha256=nand_hash,
        output_sha256=net_hash,
        scope="combinational NAND image to mapped cells",
    )
    if nand_hash != (summary.get("nand_sha256") or summary["input_sha256"]):
        return dict(report, status="fail", message="NAND image digest mismatch")
    if net_hash != summary["output_sha256"]:
        return dict(report, status="fail", message="Mapped netlist digest mismatch")
    try:
        gold = _nand(image) if image.name == "nand.txt" else _verilog(image, False)
        database = None
        if summary.get("technology_sha256"):
            import technology
            technology.check(out / "design", summary)
            report.update(technology_sha256=summary["technology_sha256"])
            database = _read(out / "design/logic.json")
        if summary.get("binding_sha256"):
            import sequential
            with TemporaryDirectory() as tmp:
                inner = sequential.extract(mapped, out / "design", summary, Path(tmp))
                impl = _verilog(inner, True, database)
            report.update(scope="boundary NAND equivalence and structural binding integrity",
                          binding_sha256=summary["binding_sha256"], sequential_equivalence=False)
        else:
            impl = _verilog(mapped, True, database)
        width = len(gold.inputs)
        report.update(inputs=width, outputs=len(gold.outputs), method="interface")
        if (gold.name, gold.ports, gold.interface) != (impl.name, impl.ports, impl.interface):
            return dict(report, status="fail", message="Mapped module interface differs")
        if width <= 12:
            n = 1 << width
            # For column i repeat 2^i zeros followed by 2^i ones.
            cols = {
                name: ((1 << n) - 1) // ((1 << (1 << i)) + 1) << (1 << i)
                for i, name in enumerate(gold.inputs)
            }
            method = "exhaustive"
        else:
            n = 256
            rng = random.Random(90)
            # Include all-zero and all-one assignments in the low bits.
            cols = {name: (rng.getrandbits(n - 2) << 2) | 2 for name in gold.inputs}
            method = "sampled"
        mask = (1 << n) - 1
        report.update(method=method)
        expected, actual = gold.simulate(cols, mask), impl.simulate(cols, mask)
        report.update(vectors=n)
        for pin, value in expected.items():
            delta = value ^ actual[pin]
            if delta:
                index = (delta & -delta).bit_length() - 1
                vector = {k: (v >> index) & 1 for k, v in cols.items()}
                return dict(
                    report,
                    status="fail",
                    message=f"Output {pin} differs",
                    counterexample=vector,
                    output=pin,
                    expected=(value >> index) & 1,
                    actual=(actual[pin] >> index) & 1,
                )
        if width <= 12:
            return dict(report, status="pass", message=f"All {n} NAND assignments agree.")
        if database is not None:
            from cutcheck import prove
            from proof_sweep import verify_detailed
            count = prove(gold, impl)
            if count is not None:
                return dict(report, status="pass", method="exhaustive cut composition",
                            checked_cells=count, message="Verified every mapped cut and output.")
            # A valid rewrite may have no structural correspondence to the input.
            # Prove local substitutions and pass only residual outputs to ABC.
            report.update(verify_detailed(gold, impl))
            return report
        status, message = _cec(gold, impl)
        return dict(
            report,
            status=status,
            method="sampled + ABC CEC" if "ABC" in message else method,
            message=message,
        )
    except (KeyError, ValueError, OSError, SyntaxError) as exc:
        return dict(report, message=f"Unable to establish equivalence: {str(exc)[:240]}")
