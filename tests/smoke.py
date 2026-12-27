"""Offline integration check from two original NAND images to technology cells."""

from pathlib import Path
import csv
import hashlib
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def invoke(*args, status=0):
    with tempfile.TemporaryFile(mode="w+") as log:
        result = subprocess.run(
            [sys.executable, "-B", *args],
            cwd=ROOT,
            stdout=log,
            stderr=subprocess.STDOUT,
            timeout=600,
        )
        log.seek(0)
        tail = log.read()[-3000:]
    if result.returncode != status:
        raise AssertionError(f"{args} returned {result.returncode}, expected {status}\n{tail}")
    return tail


def block(source, dest, *options):
    tool = ("src/cli.py", "block", source, dest, "--period", "16", "--require-timing", *options)
    invoke(*tool)
    result = json.loads((dest / "summary.json").read_bytes())
    assert result["output_sha256"] == hashlib.sha256((dest / "mapped.v").read_bytes()).hexdigest()
    assert result["meets_constraints"] and result["prior"] == ("local" if options else "online")
    assert 0 < result["executed"] <= result["budget"] == 48
    with (dest / "schedule.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == result["executed"]
    assert all(int(r["added"]) <= 3 for r in rows)
    assert (dest / "pareto.csv").is_file()
    print(dest.name, invoke("tests/check_mapped.py", source, dest / "mapped.v").strip(), flush=True)
    assert "already exists" in invoke(*tool, status=2)
    return rows


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    (ROOT / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build", prefix="check-") as tmp:
        tmp = Path(tmp)
        block("examples/xor/nand.txt", tmp / "xor")
        rows = block("examples/adder2/nand.txt", tmp / "adder")
        assert any(r["arm"] == "critical89" for r in rows)
        assert any(r.get("duel") for r in rows)
        print(invoke("src/cli.py", "train", tmp / "model", tmp / "xor", tmp / "adder").strip())
        loaded = block("examples/adder2/nand.txt", tmp / "learned", "--model", tmp / "model")
        assert any(r.get("model") == "deploy" for r in loaded)
        assert (tmp / "model/calibration.json").is_file()
    print("Smoke tests passed.")


if __name__ == "__main__":
    main()
