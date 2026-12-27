"""End-to-end arithmetic rewrite, re-elaboration, verification and resume."""
import csv
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from smoke90 import invoke, ROOT


def check(folder):
    src = folder / "factor.sv"
    src.write_text("""module factor(input [3:0] a, input [3:0] b, input [3:0] c, output [3:0] y);
  assign y = a*b - a*c;
endmodule
""", encoding="ascii")
    corners = []
    for name in ("tt", "ss", "ff"):
        lib = next((ROOT / "src/nldm").glob(f"*__{name}*.lib"))
        corners += ["--corner", f"{name}={lib}"]
    out = folder / "project"
    info = invoke("synth", src, "--top", "factor", "--period", 16, "--steps", 32,
                  "--verify", *corners, "--theorem", "auto", "-o", out)
    assert info["verification"] == "pass"
    run = out / "runs/p0"
    path = run / "theorem.json"
    certificate = json.loads(path.read_bytes())
    assert certificate["word"]["status"] == "pass", certificate["word"]
    assert certificate["word"]["edits"][0]["name"] == "mul_sub"
    assert certificate["word"]["proof"]["status"] == "pass"
    assert hashlib.sha256(path.read_bytes()).hexdigest() == info["theorem_certificates"][0]["sha256"]
    with (run / "schedule.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == info["executed"] == 32
    assert any(r.get("theorem_arm") == "theorem_word" for r in rows), certificate["actions"]
    assert invoke("resume", out)["output_sha256"] == info["output_sha256"]
    assert invoke("sta", out)["worst_ns"] == info["worst_ns"]
    replay = json.loads(subprocess.check_output(
        [sys.executable, "-B", ROOT / "tools/replay_theorem.py", out, "--verify"], text=True))
    assert replay["word_checked"] and replay["decisions"] == 1 and replay["mapped"]
    print("replayed", replay)
    print("word", certificate["word"]["edits"][0]["name"], "steps", len(rows),
          "rewrite", certificate["word"]["proof"]["method"], "mapped", info["verification"])
    path.write_bytes(path.read_bytes() + b" ")
    invoke("resume", out, status=2)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check(Path(directory))
