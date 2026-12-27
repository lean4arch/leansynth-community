"""Timing trace and Boolean checks for the 1.0.0 interfaces."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import analysis90 as a


SRC = a.HERE
XOR = """module top(x0, x1, y0);
  input x0;
  input x1;
  output y0;
  wire __leaneda_w2;
  wire __leaneda_w3;
  wire __leaneda_w4;
  assign __leaneda_w2 = x0;
  assign __leaneda_w3 = x1;
  sky130_fd_sc_hd__xor2_1 __leaneda_wcell4 (.X(__leaneda_w4), .A(__leaneda_w2), .B(__leaneda_w3));
  assign y0 = __leaneda_w4;
endmodule
"""
VECTOR = """module invert(y, data);
  input [1:0] data;
  output [0:0] y;
  wire __leaneda_w3;
  wire __leaneda_w4;
  assign __leaneda_w3 = data[1];
  assign __leaneda_w4 = ~(__leaneda_w3 & __leaneda_w3);
  assign y[0] = __leaneda_w4;
endmodule
"""


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


class Analysis(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        design = self.root / "design"
        design.mkdir()
        self.sdc = design / "constraints.sdc"
        self.net = self.root / "mapped.v"
        shutil.copyfile(SRC / "block.sdc", self.sdc)

    def fixture(self, mapped=XOR, nand=None, native=None):
        if native is not None:
            image = self.root / "design/reference_nand.v"
            image.write_text(native)
        else:
            image = self.root / "design/nand.txt"
            image.write_text(nand or (SRC.parent / "examples/xor/nand.txt").read_text())
        self.net.write_text(mapped)
        summary = dict(
            period_ns=16,
            input_sha256=digest(image),
            output_sha256=digest(self.net),
            sdc_sha256=digest(self.sdc),
        )
        (self.root / "summary.json").write_text(json.dumps(summary))
        return summary

    def test_xor(self):
        self.fixture()
        result = a.verify(self.root)
        self.assertEqual(result["status"], "pass", result)
        self.assertEqual(result["vectors"], 4)
        self.net.write_text(XOR.replace("xor2", "and2"))
        self.assertEqual(a.verify(self.root)["method"], "integrity")
        self.fixture(XOR.replace("xor2", "and2"))
        result = a.verify(self.root)
        self.assertEqual(result["status"], "fail")
        self.assertEqual(result["counterexample"], {"x0": 1, "x1": 0})

    def test_full_adders(self):
        mapped = """module top(x0,x1,x2,x3,x4,y0,y1,y2);
input x0;
input x1;
input x2;
input x3;
input x4;
output y0;
output y1;
output y2;
wire carry;
sky130_fd_sc_hd__fa_1 upper (.A(x1),.B(x3),.CIN(carry),.COUT(y2),.SUM(y1));
sky130_fd_sc_hd__fa_1 lower (.A(x0),.B(x2),.CIN(x4),.COUT(carry),.SUM(y0));
endmodule
"""
        self.fixture(mapped, nand=(SRC.parent / "examples/adder2/nand.txt").read_text())
        row = a.verify(self.root)
        self.assertEqual(row["status"], "pass", row)
        self.assertEqual(row["vectors"], 32)
        self.assertEqual(row["outputs"], 3)

    def test_vector_and_repeated_fanin(self):
        net = VECTOR.replace(
            "assign __leaneda_w4 = ~(__leaneda_w3 & __leaneda_w3);",
            "sky130_fd_sc_hd__inv_1 __leaneda_wcell4 (.Y(__leaneda_w4), .A(__leaneda_w3));",
        )
        self.fixture(net, native=VECTOR)
        result = a.verify(self.root)
        self.assertEqual(result["status"], "pass", result)
        self.assertEqual(result["inputs"], 2)
        self.fixture(net.replace("data[1]", "data[0]"), native=VECTOR)
        self.assertEqual(a.verify(self.root)["status"], "fail")
        gold = a._verilog(self.root / "design/reference_nand.v", False)
        a._blif(self.root / "test.blif", gold, gold.inputs, gold.outputs)
        self.assertIn(".names w0 w1\n0 1\n", (self.root / "test.blif").read_text())

    def test_unsupported_and_malformed(self):
        for broken in (
            XOR.replace(".A(", ".B("),
            XOR.replace("xor2", "unknown"),
            XOR.replace("assign y0", "assign __leaneda_w3"),
            XOR.replace(" = x0;", " = __leaneda_w4;"),
            XOR.replace("input x0;", "input x0;\ninput x0;"),
        ):
            self.fixture(broken)
            self.assertEqual(a.verify(self.root)["status"], "unverified", broken)
        self.fixture(XOR.replace("x0, x1", "x1, x0"))
        self.assertEqual(a.verify(self.root)["status"], "fail")
        self.fixture(nand="2 1 5\n4\n2 -1\n")
        self.assertEqual(a.verify(self.root)["status"], "unverified")

    def wide(self):
        names = [f"x{i}" for i in range(13)]
        mapped = (
            "module top("
            + ",".join([*names, "y0"])
            + ");\n"
            + "".join(f"input {n};\n" for n in names)
            + "output y0;\nassign y0 = x2;\nendmodule\n"
        )
        self.fixture(mapped, nand="13 1 15\n4\n")

    def test_sample_never_proves(self):
        self.wide()
        with patch("analysis90.shutil.which", return_value=None):
            row = a.verify(self.root)
        self.assertEqual(row["status"], "unverified")
        self.assertEqual(row["vectors"], 256)
        with patch("analysis90.shutil.which", return_value="yosys-abc"):
            with patch(
                "analysis90.subprocess.run", side_effect=subprocess.TimeoutExpired("cec", 120)
            ):
                self.assertEqual(a.verify(self.root)["status"], "unverified")

    @unittest.skipUnless(shutil.which("yosys-abc") or shutil.which("berkeley-abc"), "optional ABC")
    def test_real_abc(self):
        self.wide()
        row = a.verify(self.root)
        self.assertEqual(row["status"], "pass", row)
        self.fixture(XOR.replace("xor2", "and2"))
        ref = a._nand(self.root / "design/nand.txt")
        bad = a._verilog(self.net, True)
        self.assertEqual(a._cec(ref, bad)[0], "fail")

    def test_trace(self):
        path = self.root / "ss.paths.txt"
        path.write_text(
            "\nsetup slack 9 ns, endpoint y0\n"
            "3 fall arrival 2.5 slew 0.08 load 0.02 top/u4(top.sky130_fd_sc_hd__xor2_1)\n"
            "2 rise arrival 2 slew 0.1 load 0.003 x1\n\n"
        )
        end, rows = a._trace(path)
        self.assertEqual(end, "y0")
        self.assertEqual(rows[0]["instance"], "x1")
        self.assertEqual(rows[1]["cell"], "sky130_fd_sc_hd__xor2_1")
        self.assertEqual(rows[1]["increment_ns"], 0.5)
        with self.assertRaises(ValueError):
            a._trace(path, "hold")

    @unittest.skipUnless(
        (SRC / "timing/sta77").is_file() and shutil.which("tclsh"),
        "run make prepare for native timing",
    )
    def test_native_remeasurement(self):
        self.native_remeasurement()

    def native_remeasurement(self):
        from map80 import prepare
        from pareto78 import score

        summary = self.fixture()
        conf = prepare(self.root, self.sdc, 16)
        base = self.root / "work/scored" / summary["output_sha256"]
        base.mkdir(parents=True)
        choice = score(base, "top", "top", "score", self.net, self.root / "timing", conf)
        choice.update(period=16, slack=round(11.8 - choice["worst"], 6))
        (self.root / "choice.json").write_text(json.dumps(choice))
        cached = a.snapshot(self.root)
        self.assertEqual(len(cached["critical_path"]), 2, cached)
        fresh = a.analyze(self.root)
        self.assertEqual(fresh["corners"], cached["corners"])
        self.assertEqual(len(fresh["corners"]), 3)
        self.assertEqual(fresh["critical_path"], cached["critical_path"])
        self.assertEqual(fresh["hold_path"], cached["hold_path"])
        self.assertEqual(fresh["area_um2"], 8.7584)
        self.assertEqual(fresh["endpoint"], "y0")
        self.sdc.write_text(self.sdc.read_text().replace("2.000000", "1.000000"))
        with self.assertRaisesRegex(ValueError, "SDC digest"):
            a.analyze(self.root)
