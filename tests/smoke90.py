"""Exercise project and V89 entry points against the actual native helpers."""

from hashlib import sha256
from base64 import b64encode
from pathlib import Path
import csv
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def invoke(*args, status=0):
    p = subprocess.run(
        [sys.executable, "-B", ROOT / "src/cli.py", "--json", *map(str, args)],
        cwd=ROOT,
        capture_output=True,
        text=True,
        timeout=900,
    )
    assert p.returncode == status, (args, p.returncode, p.stdout, p.stderr)
    value = json.loads(p.stdout)
    assert isinstance(value, dict)
    return value


def run(root):
    block = root / "block"
    synth = root / "synth"
    grid = root / "grid"
    src = ROOT / "examples/xor/nand.txt"
    invoke("block", src, block, "--period", 16, "--steps", 32)
    invoke("synth", src, "-o", synth, "--top", "invalid", status=2)
    assert not synth.exists()
    s = invoke("synth", src, "-o", synth, "--period", 16, "--steps", 32, "--verify")
    assert s["verification"] == "pass" and s["status"] == "complete"
    assert (s["version"], s["kernel"]) == ("1.8.0", "V89")
    assert s["output_sha256"] == "aa4c94342c183b8e7ed8f342369033e41cf4e961e0d2e61d28546db3a5a9dc17"
    comp = invoke("compare", block, synth)
    assert comp["matched"] and comp["identical_netlist"] and not comp["timing_comparable"]
    assert invoke("sta", synth)["worst_ns"] == s["worst_ns"]
    # Repeat with the same physical views using the explicit library API.
    # Confirm that the quality schedule has a population before decision one.
    corners = []
    for name in ("tt", "ss", "ff"):
        path = next((ROOT / "src/nldm").glob(f"*__{name}*.lib"))
        corners.extend(["--corner", f"{name}={path}"])
    output = root / "explicit"
    quality = invoke("synth", src, "--period", 16, "--steps", 32,
                     "--verify", *corners, "-o", output)
    assert quality["effort"] == "quality" and quality["verification"] == "pass"
    assert quality["kernel"] == "liberty"
    assert quality["output_sha256"] == s["output_sha256"]
    assert quality["corner_order"] == ["tt", "ss", "ff"]
    engine = output / "runs/p0"
    stats = json.loads((engine / "summary.json").read_bytes())
    assert stats["controller"] == "adaptive" and stats["budget_unit"] == "decisions"
    assert 0 < stats["initial_rows"] <= stats["measured_rows"]
    with (engine / "schedule.csv").open() as f:
        assert len(list(csv.DictReader(f))) == stats["executed"] == quality["executed"]
    for name in ("early.csv", "checkpoint.csv", "submitted.csv"):
        assert (engine / name).is_file()
    assert invoke("sta", output)["worst_ns"] == quality["worst_ns"]
    assert invoke("resume", output)["output_sha256"] == quality["output_sha256"]
    fast = invoke("synth", src, "--effort", "fast", "--period", 16, "--steps", 32,
                  "--verify", *corners, "-o", root / "fast")
    assert fast["effort"] == "fast" and fast["executed"] == 32
    assert fast["verification"] == "pass" and fast["corner_order"] == quality["corner_order"]
    assert invoke("sta", root / "fast")["output_sha256"] == fast["output_sha256"]
    # A prior project carries its original version string and a schema-1 checkpoint.
    for directory in (synth, synth / "reports"):
        (directory / "summary.json").write_text(json.dumps(dict(s, version="V90")))
    assert json.loads((synth / "checkpoints/project.json").read_bytes())["schema"] == 1
    restored = invoke("resume", synth)
    assert restored["version"] == "1.8.0" and restored["output_sha256"] == s["output_sha256"]
    assert restored["verification"] == "pass" and restored["elapsed_s"] >= s["elapsed_s"]
    portable = Path(invoke("report", synth, "--embed-netlists")["report"])
    assert b64encode((synth / "netlist/mapped.v").read_bytes()) in portable.read_bytes()
    more = invoke(
        "optimize", synth, "-o", root / "more", "--minimize", "delay", "--max-area", 1, status=3
    )
    assert not more["area_met"] and more["inherited_budget"] == 32
    assert not invoke("compare", synth, root / "more")["matched"]
    partial = invoke(
        "explore", src, "--periods", 8, 16, "-o", grid, "--steps", 32, "--budget", "0.01s", status=5
    )
    assert partial["status"] == "partial" and len(partial["periods"]) == 1
    checkpoint = grid / "checkpoints/p0.json"
    before = checkpoint.stat().st_mtime_ns
    assert invoke("resume", grid)["periods"] == [8, 16]
    assert checkpoint.stat().st_mtime_ns == before
    for f in (grid / "pareto/candidates").glob("*.v"):
        assert sha256(f.read_bytes()).hexdigest() == f.stem
    (grid / "design/constraints.sdc").write_text("# changed")
    assert "changed" in invoke("resume", grid, status=2)["error"]
    (synth / "netlist/mapped.v").write_text("// replaced")
    assert invoke("verify", synth, status=4)["status"] == "fail"
    print("1.8.0 project smoke passed")


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        run(Path(root))
