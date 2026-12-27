"""Portable adapter for the technology-neutral cut mapper and delay calculator."""

import hashlib
import os
import json
from pathlib import Path
import re
import subprocess
import tempfile


BIN = Path(__file__).resolve().parent / "bin" / ("techmap.exe" if os.name == "nt" else "techmap")
ID = r"[A-Za-z_][A-Za-z0-9_$]*"
DECL = re.compile(rf"(input|output)\s+(?:\[(\d+):0\]\s+)?({ID})\s*;")
WIRE = re.compile(rf"wire\s+({ID})\s*;")
HEAD = re.compile(rf"module\s+({ID})\s*\(([^)]*)\)\s*;")
NET = rf"(?:{ID}(?:\[\d+\])?|1'b[01])"
ASSIGN = re.compile(rf"assign\s+({NET})\s*=\s*(?:({NET})|~\(\s*({NET})\s*&\s*({NET})\s*\))\s*;")
CELL = re.compile(rf"({ID})\s+({ID})\s*\((.*)\)\s*;")
PIN = re.compile(rf"\.({ID})\s*\(\s*({NET})\s*\)")
CONST = {"1'b0": 0, "1'b1": 1}


def _image(image, file, mapped=False):
    """Translate the scalar NAND text or emitted RTL image to positive ANDs.

    Literal zero is false. Bit zero is polarity. Eliminate copies, repeated
    literals and constants, and hash-cons identical two-input ANDs.
    """
    with Path(image).open(encoding="utf-8") as src:
        first = next((s for raw in src if (s := raw.split("//")[0].strip())), "")
        header = HEAD.fullmatch(first)
        ins, outs, gates, names, outputs = [], [], [], {}, []
        unique = {}
        markers = []

        def nand(a, b):
            if b < a:
                a, b = b, a
            if a == 0 or a ^ b == 1:
                return 1
            if a == 1 or a == b:
                return b ^ 1
            if (a, b) not in unique:
                unique[a, b] = (len(ins) + 1 + len(gates)) * 2 + 1
                gates.append(f"{a} {b}")
            return unique[a, b]

        if header:
            ports = [p.strip() for p in header[2].split(",")]
            head = [first]
            declared, interface, instances, drivers = set(), set(), set(), set()
            names = dict(CONST)
            ended = False
            for raw in src:
                line = raw.split("//", 1)[0].strip()
                if not line:
                    continue
                if ended:
                    raise ValueError("Multiple modules or trailing statements")
                if line == "endmodule":
                    ended = True
                    continue
                if line.startswith("wire ") and (match := WIRE.fullmatch(line)):
                    if match[1] in declared:
                        raise ValueError("Duplicate wire")
                    declared.add(match[1])
                    drivers.add(match[1])
                    continue
                if line.startswith("assign ") and (match := ASSIGN.fullmatch(line)):
                    dst, alias, a, b = match.groups()
                    if dst in names or dst not in drivers:
                        raise ValueError("Unexpected signal or duplicate driver: " + dst)
                    if alias:
                        names[dst] = names[alias]
                    elif not mapped:
                        names[dst] = nand(names[a], names[b])
                    else:
                        raise ValueError("Expect only aliases in a mapped netlist")
                    continue
                if match := DECL.fullmatch(line):
                    direction, msb, base = match.groups()
                    if base in declared or gates or (msb and int(msb) > 1000000):
                        raise ValueError("Invalid port declaration")
                    head.append(line)
                    interface.add(base)
                    bits = [base] if msb is None else [f"{base}[{i}]" for i in range(int(msb) + 1)]
                    declared.add(base)
                    if direction == "input":
                        for name in bits:
                            ins.append(name)
                            names[name] = 2 * len(ins)
                    else:
                        outs.extend(bits)
                        drivers.update(bits)
                    continue
                if mapped and (match := CELL.fullmatch(line)):
                    kind, inst, terms = match.groups()
                    if inst in declared or inst in instances:
                        raise ValueError("Duplicate instance " + inst)
                    instances.add(inst)
                    pins = []
                    for term in terms.split(","):
                        pin = PIN.fullmatch(term.strip())
                        if not pin:
                            raise ValueError("Invalid named pin")
                        pins.append(pin.groups())
                    # All inputs of an emitted cell have prior drivers. Split
                    # its outputs into timing vertices with one instance ID.
                    if len({p for p, _ in pins}) != len(pins):
                        raise ValueError("Duplicate mapped pin")
                    inputs = sorted((pin, names[n]) for pin, n in pins if n in names)
                    drives = [(pin, n) for pin, n in pins if n not in names]
                    if not inputs or not drives:
                        raise ValueError("Missing mapped input or output")
                    args = " ".join(f"{pin} {value}" for pin, value in inputs)
                    for y, dst in drives:
                        if dst not in declared or dst in names or dst in interface:
                            raise ValueError("Invalid mapped wire " + dst)
                        markers.append(dst)
                        gates.append(f"{kind} {inst} {y} {len(inputs)} {args}")
                        names[dst] = (len(ins) + len(gates)) * 2
                    continue
                raise ValueError(f"Unsupported structural statement {line[:80]}")
            if not ended or len(interface) != len(ports) or interface != set(ports):
                raise ValueError("Invalid top module")
            outputs = [names[n] for n in outs]
        else:
            if mapped:
                raise ValueError("Missing mapped module")
            i, o, n = map(int, first.split())
            if not 0 < i <= 1000000 or not 0 < o <= 1000000:
                raise ValueError("Invalid NAND interface")
            ins = [f"x{j}" for j in range(i)]
            outs = [f"y{j}" for j in range(o)]
            head = ["module top(" + ", ".join(ins + outs) + ");"]
            head.extend("input " + p + ";" for p in ins)
            head.extend("output " + p + ";" for p in outs)
            signals = [0, 1, *range(2, i * 2 + 2, 2)]
            ports = list(map(int, next(src, "").split()))
            for raw in src:
                a, b = map(int, raw.split())
                if not 0 <= min(a, b) <= max(a, b) < len(signals):
                    raise ValueError("Invalid NAND input index")
                signals.append(nand(signals[a], signals[b]))
            if len(ports) != o or len(signals) != n or any(j < 0 or j >= n for j in ports):
                raise ValueError("Invalid NAND dimensions")
            outputs = [signals[j] for j in ports]
        if not ins or not outs:
            raise ValueError("Missing primary inputs or outputs")
        with file.open("w", encoding="ascii", newline="\n") as f:
            print(len(ins), len(outs), len(gates), len(head), file=f)
            print("\n".join(head), file=f)
            print(" ".join(ins), file=f)
            for name, net in zip(outs, outputs):
                print(name, net, file=f)
            if gates:
                print("\n".join(gates), file=f)
            if mapped and markers:
                print("markers", *markers, file=f)


ARMS = ("area", "balanced", "speed", "drive", "sharing", "compact")


def _run(image, library, params, out, steps, variant, seed, mapped, model=None, *, prebuilt=False, refine=False):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if not 1 <= steps <= 10000:
        raise ValueError("Invalid search budget")
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        dag = Path(tmp) / "design.txt"
        try:
            if prebuilt:
                dag = Path(image).resolve(strict=True)
            else:
                _image(image, dag, mapped or refine)
        except (KeyError, IndexError) as e:
            raise ValueError(f"Unknown or out-of-order signal {e}") from e
        cmd = [BIN, "sta" if mapped else "refine" if refine else "map", dag, Path(library).resolve(),
               Path(params).resolve(), Path(tmp), str(steps), str(int(seed)), variant]
        if model is not None:
            if isinstance(model, (list, tuple)):
                weights = model
            else:
                from techprior import policy
                weights = policy(model, ARMS)
            if len(weights) != len(ARMS):
                raise ValueError("Invalid prior size")
            cmd.extend(str(float(w)) for w in weights)
        proc = subprocess.run(cmd, text=True, capture_output=True)
        if proc.returncode:
            raise ValueError("Technology mapping: " + proc.stderr.strip()[-1024:])
        rows = []
        for line in proc.stdout.splitlines():
            row = json.loads(line)
            name = row.pop("file")
            if mapped or name:
                if not mapped:
                    src = Path(tmp) / name
                    dst = out / name
                    src.replace(dst)
                else:
                    dst = Path(image).resolve()
                row["path"] = str(dst)
                row["sha256"] = hashlib.sha256(dst.read_bytes()).hexdigest()
                timing = row["timing"]
                timing.update(output_sha256=row["sha256"], area_um2=row["area"],
                              period_ns=row["period"], worst_ns=row["worst"],
                              setup_slack_ns=row["slack"], hold_slack_ns=row["hold"],
                              electrical_violations=row["drc"])
            else:
                row.update(path=None, sha256=None)
            rows.append(row)
        if not rows or not any(row["path"] for row in rows):
            raise ValueError("Mapping produced no implementation")
        return rows


def map_design(image, library, params, out, steps=48, variant="full", seed=0, model=None):
    """Return all measurements. Only surviving frontier rows contain files."""
    return _run(image, library, params, out, steps, variant, seed, False, model)


def retime(mapped, library, params, out):
    return _run(mapped, library, params, out, 1, "full", 0, True)[0]
