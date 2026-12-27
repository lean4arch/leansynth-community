"""Smoke-test the native Lean executable using only a tiny local RTL example."""

from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parent
EXE = ROOT / ".lake" / "build" / "bin" / (
    "leaneda_native_v76.exe" if sys.platform == "win32" else "leaneda_native_v76"
)


def evaluate(netlist, a, b, sel):
    """Evaluate the selector fixture's scalar assignments in topological order."""
    signals = {"a[0]": a, "b[0]": b, "sel[0]": sel, "1'b0": 0, "1'b1": 1}
    for line in netlist.splitlines():
        line = line.strip()
        if not line.startswith("assign "):
            continue
        lhs, rhs = line[7:].removesuffix(";").split(" = ")
        if lhs in signals:
            raise ValueError(f"multiple drivers for {lhs}")
        gate = re.fullmatch(r"~\((\w+) & (\w+)\)", rhs)
        if gate:
            signals[lhs] = 1 - (signals[gate[1]] & signals[gate[2]])
        else:
            signals[lhs] = signals[rhs]
    return signals["y[0]"]


class NativeSmoke(unittest.TestCase):
    def test_selector(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "result"
            args = [
                str(EXE), "native-asic", str(ROOT / "examples" / "selector.sv"),
                "--top", "selector", "--out-dir", str(out),
            ]

            def run(*flags):
                return subprocess.run(
                    [*args, *flags], cwd=tmp, text=True, capture_output=True,
                    encoding="utf-8", timeout=60, check=False,
                )

            # Mapping must never silently select a library from the host.
            for flags in ([], ["--nand-only", "--liberty", "unused.lib"]):
                rejected = run(*flags)
                self.assertNotEqual(rejected.returncode, 0)
                self.assertIn("--liberty", rejected.stderr)
                self.assertFalse(out.exists())

            result = run("--nand-only")
            self.assertEqual(result.returncode, 0, result.stderr)
            report = json.loads((out / "report.json").read_text(encoding="utf-8"))
            self.assertEqual(report["top"], "selector")
            self.assertIs(report["nand_text_readback_checked"], True)
            self.assertIs(report["full_rtl_frontend_formally_verified"], False)
            self.assertFalse((out / "mapped.v").exists())
            path = out / "reference_nand.v"
            text = path.read_text(encoding="utf-8")
            for a, b, sel in product((0, 1), repeat=3):
                self.assertEqual(evaluate(text, a, b, sel), b if sel else a)
            self.assertNotEqual(run("--nand-only").returncode, 0)
            self.assertEqual(path.read_text(encoding="utf-8"), text)


if __name__ == "__main__":
    unittest.main()
