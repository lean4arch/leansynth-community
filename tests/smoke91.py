"""Run through the packaged launcher from a disposable, writable workspace."""

import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[1]


def run(work):
    def cli(*args, status=0):
        p = subprocess.run(
            [ROOT / "leansynth", "--json", *args],
            cwd=work,
            capture_output=True,
            text=True,
            timeout=1500,
        )
        assert p.returncode == status, (p.args, p.stdout[-900:], p.stderr[-1000:])
        return json.loads(p.stdout)

    assert cli("--version") == {"version": "1.8.0", "kernel": "V89"}
    assert cli("doctor", "--strict")["ready"]
    (work / "inc").mkdir()
    (work / "inc/mux.svh").write_text("assign y = s ? a : b;\n")
    (work / "mux.sv").write_text(
        "module mux(input a, input b, input s, output y);\n"
        + chr(96)
        + "ifdef ENABLED\n"
        + chr(96)
        + 'include "mux.svh"\n'
        + chr(96)
        + "endif\nendmodule\n"
    )
    rtl = cli(
        "synth",
        "mux.sv",
        "-I",
        "inc",
        "-D",
        "ENABLED=1",
        "--top",
        "mux",
        "--steps",
        "32",
        "--period",
        "16",
        "--verify",
        "-o",
        "rtl",
    )
    assert rtl["verification"] == "pass"
    print("RTL includes and defines passed", flush=True)
    output = work / "base"
    summary = cli("run", ROOT / "examples/leansynth.toml", "-o", output, "--steps", "32")
    with (output / "pareto/frontier.csv").open() as handle:
        point = next(p for p in csv.DictReader(handle) if p["sha256"] != summary["output_sha256"])
    key = point["sha256"]
    report = cli("candidate", output, key, "--sta", "--verify")
    assert report["verification"]["status"] == "pass"
    assert report["timing"]["output_sha256"] == key == report["verification"]["output_sha256"]
    assert report["timing"]["critical_path"] and report["timing"]["worst_ns"] == float(
        point["worst"]
    )
    assert sha256((output / "mapped.v").read_bytes()).hexdigest() == summary["output_sha256"]
    cli("candidate", output, "../bad", "--sta", status=2)
    print("Separate candidate STA and verification passed", flush=True)
    refined = cli(
        "optimize", output, "--candidate", key, "-o", "refined", "--steps", "32", "--verify"
    )
    assert refined["seed_sha256"] == key and refined["verification"] == "pass"
    assert cli("resume", "refined")["seed_sha256"] == key
    seed = work / "refined/seed/p0"
    seed_summary = json.loads((seed / "summary.json").read_text())
    assert (
        seed_summary["output_sha256"] == key == sha256((seed / "mapped.v").read_bytes()).hexdigest()
    )
    assert seed_summary["area_um2"] == float(point["area"])
    (seed / "mapped.v").write_text("changed\n")
    cli("resume", "refined", status=2)
    net = output / "pareto/candidates" / (key + ".v")
    net.write_text("changed\n")
    cli("candidate", output, key, "--verify", status=2)
    print("CANDIDATE_PASS")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="1.8.0 checks ") as scratch:
        run(Path(scratch))
