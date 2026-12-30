#!/usr/bin/env python3
"""Independent, hash-pinned experiments for LeanSynth Community 1.8.0. Python 3.10+, Linux x86-64."""
import argparse
import csv
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request

RELEASE = "LeanSynth-1.8.0-linux-x86_64"
ARCHIVE = RELEASE + ".tar.gz"
ORIGIN = "https://github.com/lean4arch/leansynth-community/releases/download/v1.8.0/"
DIST_SHA = "36df6719382ca7e615792969e0aa2c082bca79716f0149ebac8942d313b89049"
EPFL = ("https://raw.githubusercontent.com/lsils/benchmarks/"
        "82d8cc6910419298e713a46644ed59fd3df53038/random_control/int2float.v")
RTL_SHA = "0e150d1dba8628b42f44206f74a4d45138da50e7e4f4c384b4530ff5f1ec5151"
PERIODS = {"adder": [16], "epfl": [8], "pareto": [6, 7, 8, 10, 12, 16]}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def acquire(url, local, sha, limit):
    if not local.exists():
        local.parent.mkdir(parents=True, exist_ok=True)
        print("Downloading", local.name, flush=True)
        with urllib.request.urlopen(url, timeout=120) as stream, tempfile.TemporaryDirectory(dir=local.parent) as work:
            temp = Path(work) / "verified"
            with temp.open("xb") as target:
                while block := stream.read(1024 * 128):
                    require(target.tell() + len(block) <= limit, "Unexpected download size")
                    target.write(block)
            require(digest(temp) == sha, "Download digest mismatch")
            if not local.exists():
                temp.replace(local)
    require(local.is_file() and not local.is_symlink() and local.stat().st_size <= limit
            and digest(local) == sha, "Unexpected local file or checksum mismatch for " + local.name)
    return local


class Circuit:
    """Small public circuits expressed in the documented scalar NAND format."""
    def __init__(self, width):
        self.inputs = list(range(2, 2 + width))
        self.gates = []

    def nand(self, a, b):
        self.gates.append((a, b))
        return 1 + len(self.inputs) + len(self.gates)

    def inv(self, a):
        return self.nand(a, a)

    def both(self, a, b):
        return self.inv(self.nand(a, b))

    def xor(self, a, b):
        k = self.nand(a, b)
        return self.nand(self.nand(a, k), self.nand(b, k))

    def add(self, a, b, c):
        bits = []
        for x, y in zip(a, b):
            mid = self.xor(x, y)
            bits.append(self.xor(mid, c))
            c = self.nand(self.inv(self.both(x, y)), self.inv(self.both(c, mid)))
        return bits + [c]

    def save(self, path, output):
        head = (len(self.inputs), len(output), 2 + len(self.inputs) + len(self.gates))
        path.write_text("".join(" ".join(map(str, r)) + "\n" for r in [head, output, *self.gates]), "ascii")


def circuit(kind, path):
    if kind == "adder":
        g = Circuit(17)
        pins = g.inputs
        out = g.add(pins[:8], pins[8:16], pins[16])
    else:
        g = Circuit(12)
        out = [0] * 12
        for k, a in enumerate(g.inputs[:6]):
            row = [0] * k + [g.both(a, b) for b in g.inputs[6:]] + [0] * (6 - k)
            out = g.add(out, row, 0)[:12]
    g.save(path, out)


def collect(tool, run, kind, src):
    """Check every assignment independently, serialize only public numbers and truth tables."""
    sys.path.insert(0, str(tool / "src"))
    import analysis90 as ana
    data = json.loads((run / "summary.json").read_bytes())
    require(data["status"] == "complete" and data["verification"] == "pass", "Unverified synthesis")
    require(data["version"] == "1.8.0" and data["periods"] == PERIODS[kind], "Unexpected release or periods")
    require(digest(run / "mapped.v") == data["output_sha256"], "Mapped image mismatch")
    design = run / "design"
    original = (ana._nand(design / "nand.txt") if (design / "nand.txt").exists()
                else ana._verilog(design / "reference_nand.v", False))
    mapped = ana._verilog(run / "mapped.v", True, json.loads((design / "logic.json").read_bytes()))
    ni, no = len(mapped.inputs), len(mapped.outputs)
    require((ni, no) == {"adder": (17, 9), "epfl": (11, 7), "pareto": (12, 12)}[kind], "Unexpected pins")
    count = 1 << ni
    mask = (1 << count) - 1
    env = {name: mask // ((1 << (1 << i)) + 1) << (1 << i) for i, name in enumerate(mapped.inputs)}
    answers = original.simulate(env, mask)
    require(answers == mapped.simulate(env, mask), "Truth tables disagree")
    # Pack each output as one column, LSB first. Check the arithmetic, including carry-out.
    cols = [answers[k].to_bytes(count // 8, "little") for k in mapped.outputs]
    if kind != "epfl":
        for n in range(count):
            value = sum(((col[n // 8] >> (n % 8)) & 1) << i for i, col in enumerate(cols))
            expected = ((n & 255) + ((n >> 8) & 255) + (n >> 16) if kind == "adder"
                        else (n & 63) * (n >> 6))
            require(value == expected, "Arithmetic mismatch")
    indices = {v: i for i, v in enumerate([*ana._CONST, *mapped.inputs])}
    gates = []
    for name, inputs, table in mapped.validate():
        gates.append([format(table, "x"), *[indices[k] for k in inputs]])
        indices[name] = len(indices)
    points = []
    with (run / "points.csv").open(encoding="utf8") as f:
        for row in csv.DictReader(f):
            point = [float(row[k]) for k in ("period", "area", "worst", "slack", "hold", "drc")]
            require(all(map(math.isfinite, point)), "Non-finite measurement")
            if point not in points:
                points.append(point)
    require({p[0] for p in points} == set(PERIODS[kind]), "Missing measurements")
    return dict(experiment=kind, version=data["version"], periods=data["periods"], steps=48,
                area=data["area_um2"], worst=data["worst_ns"], selected=data["period_ns"],
                meets=data["meets_constraints"], source=digest(src), netlist=data["output_sha256"],
                inputs=ni, outputs=[indices[k] for k in mapped.outputs], gates=gates, points=points,
                vectors=count, truth=hashlib.sha256(b"".join(cols)).hexdigest())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("experiment", choices=PERIODS)
    p.add_argument("--output", type=Path, help="New directory for the report, netlist and measurements")
    p.add_argument("--offline", action="store_true", help="Only use files already in --cache")
    p.add_argument("--cache", type=Path, default=Path(os.environ.get("XDG_CACHE_HOME", str(Path.home() / ".cache"))) / "leansynth-lab")
    args = p.parse_args()
    require(platform.system() == "Linux" and platform.machine() == "x86_64" and sys.version_info >= (3, 10),
            "Use Python 3.10+ on Linux x86-64, or run the GitHub Actions workflow in your fork.")
    kind, cache = args.experiment, args.cache.resolve()
    require(not args.output or not args.output.exists(), "Choose a fresh output directory")
    if args.offline:
        require((cache / ARCHIVE).is_file() and (kind != "epfl" or (cache / "int2float.v").is_file()),
                "Offline input not found. See examples/README.md.")
    package = acquire(ORIGIN + ARCHIVE, cache / ARCHIVE, DIST_SHA, 95000000)
    if kind == "epfl":
        raw = acquire(EPFL, cache / "int2float.v", RTL_SHA, 100000)
    if args.output:
        folder = args.output.resolve()
        folder.mkdir(parents=True)
    else:
        folder = Path(tempfile.mkdtemp(prefix="leansynth-demo.", dir=Path.cwd())).resolve()
    src = folder / ("int2float.v" if kind == "epfl" else "nand.txt")
    if kind == "epfl":
        shutil.copyfile(raw, src)
    else:
        circuit(kind, src)
    run = folder / "project"
    with tempfile.TemporaryDirectory(prefix=".runtime-", dir=folder) as tmp:
        with tarfile.open(package, "r:gz") as tar:
            for member in tar:
                rel = Path(member.name)
                require(member.isfile() and rel.parts[0] == RELEASE and ".." not in rel.parts,
                        "Unexpected archive member")
                tar.extract(member, tmp, **({"filter": "data"} if hasattr(tarfile, "data_filter") else {}))
        home = Path(tmp) / RELEASE
        cli = str(home / "leansynth")
        cmd = [cli, "explore" if kind == "pareto" else "synth", str(src)]
        if kind == "epfl":
            cmd += ["--top", "top"]
        for label in ("tt", "ss", "ff"):
            lib, = (home / "src/nldm").glob("*__" + label + "*.lib")
            cmd += ["--corner", label + "=" + str(lib)]
        cmd += ["--sdc", str(home / "src/block.sdc"), "--periods" if kind == "pareto" else "--period",
                *map(str, PERIODS[kind]), "--steps", "48", "--threads", "1", "--effort", "quality",
                "--theorem", "off" if kind == "adder" else "auto", "--verify", "-o", str(run)]
        print("LeanSynth 1.8.0", kind, "· TT / SS / FF · 48 steps per period", flush=True)
        subprocess.run(cmd, check=True)
        subprocess.run([cli, "report", str(run), "--embed-netlists"], check=True)
        result = collect(home, run, kind, src)
    report = run / "reports/index.html"
    require(report.is_file(), "Missing report")
    (folder / "observation.json").write_text(json.dumps(result, separators=(",", ":"), allow_nan=False)+"\n")
    print("Verified", result["vectors"], "input assignments")
    print("Area", result["area"], "· Worst delay (ns)", result["worst"], "· Meets constraints", result["meets"])
    print("Report", report)
    print("Netlist", run / "mapped.v")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
