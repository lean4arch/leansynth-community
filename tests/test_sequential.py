"""Integration checks for the stateful module boundary and macro requests."""
import json
import os
import subprocess
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

import sequential
import project90
import techflow

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples/state"
FF = """
module pipeline(input clk, rst_n, enable, input [3:0] x, y, output logic [3:0] q);
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) q <= 4'd0;
    else if (enable) q <= (x & y) ^ q;
  end
endmodule
"""
RAM = """
module scratchpad(input clk, we, input [2:0] addr, input [7:0] data, output logic [7:0] out_data);
  logic [7:0] storage [0:7];
  always_ff @(posedge clk) begin
    if (we) storage[addr] <= data;
    else out_data <= storage[addr];
  end
endmodule
"""


class Boundaries(unittest.TestCase):
    def test_state_reset_and_memory_read_during_write(self):
        ff = sequential.parse_rtl(FF, "pipeline")["states"][0]
        self.assertFalse(ff["reset_positive"])
        self.assertEqual(ff["d"], "(x & y) ^ q")
        self.assertEqual(ff["enable"], "enable")
        for text, mode in [(RAM, "hold"), (RAM.replace("else ", ""), "old")]:
            mem = sequential.parse_rtl(text, "scratchpad")["memories"][0]
            self.assertEqual((mem["width"], mem["depth"], mem["collision"]), (8, 8, mode))

    def test_reset_identifiers_are_never_folded_as_literals(self):
        for name in ("_0", "_1", "__1_0", "_123", "d", "f_a"):
            for sensitivity in ("posedge clk", "posedge clk or posedge sel"):
                text = (f"module demo(input clk, sel, {name}, data, output reg q); "
                        f"always @({sensitivity}) if (sel) q <= {name}; else q <= data; endmodule")
                with self.subTest(name=name, sensitivity=sensitivity), \
                        self.assertRaisesRegex(ValueError, "constant reset literal"):
                    sequential.parse_rtl(text, "demo")
        # The same identifier remains legal on the ordinary data path.
        text = "module demo(input clk, _0, output reg q); always @(posedge clk) q <= _0; endmodule"
        self.assertEqual(sequential.parse_rtl(text, "demo")["states"][0]["d"], "_0")

    def test_reset_literals_keep_separators_width_and_radix(self):
        for token, value in [("'0", 0), ("'1", 15), ("1_0", 10), ("4'b1_010", 10),
                             ("4'HA", 10), ("4'd1_0", 10), ("4'o12", 10)]:
            with self.subTest(token=token):
                doc = sequential.parse_rtl(FF.replace("4'd0", token), "pipeline")
                self.assertEqual(doc["states"][0]["reset_value"], value)
        for token in ("4'b_1010", "4'b2", "4'o8", "4'dA", "4'hx", "5'b0", "4'h10", "_4'd0"):
            with self.subTest(token=token), self.assertRaises(ValueError):
                sequential.parse_rtl(FF.replace("4'd0", token), "pipeline")

    def test_port_order(self):
        text = "module m(input clk, output reg q, input d); always @(posedge clk) q <= d; endmodule"
        self.assertEqual(sequential.parse_rtl(text, "m")["port_order"], ["clk", "q", "d"])

    def test_reject_unsupported_logic(self):
        for text in [FF.replace("negedge", "posedge"), FF.replace("4'd0", "4'bx"),
                     FF.replace("if (enable)", "if (x > y)"),
                     FF.replace("endmodule", "initial q = 0; endmodule")]:
            with self.assertRaises(ValueError):
                sequential.parse_rtl(text, "pipeline")

    def test_timing_requires_an_active_boundary(self):
        config = dict(technology="test", technology_sha256="x", corner_order=["tt"],
                      binding_sha256="y", state_summary={"no_combinational_outputs": False})
        for count in [0, 1]:
            corner = dict(corner="tt", delay_ns=0, setup_active=count, hold_active=count,
                          setup_slack_ns=-3.2, hold_slack_ns=0)
            data = dict(worst_ns=0, setup_slack_ns=-3.2, hold_slack_ns=0, corners=[corner])
            timing = techflow.enrich(data, config)
            self.assertIs(timing["timing_applicable"], bool(count))
            self.assertEqual(timing["setup_slack_ns"], -3.2)
            self.assertEqual(corner["setup_slack_ns"], -3.2)
            with tempfile.TemporaryDirectory() as tmp:
                project90.store_timing(Path(tmp), timing)
                report = (Path(tmp) / "reports/timing.rpt").read_text()
                self.assertEqual("no active timing endpoints" in report, not count)
                self.assertEqual("-3.200000" in report, bool(count))

    def test_macro_snapshot(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            doc = sequential.parse_rtl(RAM, "scratchpad")
            cfg = {}
            with self.assertRaises(ValueError):
                sequential.lower(doc, cfg, path, [])
            sequential.lower(doc, cfg, path, [EXAMPLES / "demo_macro.json"])
            self.assertEqual(cfg["state_summary"]["macro_instances"], 2)
            self.assertEqual(sequential.overhead(cfg), 25)
            image = path / "mapped.v"
            image.write_bytes(b"module comb; endmodule\n" + sequential.wrapper(path, cfg))
            self.assertEqual(sequential.extract(image, path, cfg, path).read_bytes(), b"module comb; endmodule\n")
            image.write_bytes(image.read_bytes().replace(b"DemoRam", b"BadRam"))
            with self.assertRaises(ValueError):
                sequential.extract(image, path, cfg, path)
            doc["inputs"]["ls_ls_boundary_mem0_sel0"] = 1
            with self.assertRaises(ValueError):
                sequential.lower(doc, {}, path, [EXAMPLES / "demo_banked_macro.json"])
            del doc["inputs"]["ls_ls_boundary_mem0_sel0"]
            doc["inputs"]["addr"] = 4
            with self.assertRaises(ValueError):
                sequential.lower(doc, {}, path, [EXAMPLES / "demo_macro.json"])

    @unittest.skipUnless(sys.platform.startswith("linux") and shutil.which("tclsh") and
                         os.access(ROOT / "src/bin/techmap", os.X_OK) and
                         os.access(ROOT / "lean/.lake/build/bin/leaneda_native_v76", os.X_OK),
                         "requires make generic and make lean")
    def test_rtl_resume_sta_and_refinement(self):
        sys.path.insert(0, str(ROOT / "python"))
        try:
            import leansynth
        finally:
            sys.path.pop(0)

        def invoke(*args, status=0):
            r = subprocess.run([ROOT / "leansynth", "--json", *args], capture_output=True, text=True)
            self.assertEqual(r.returncode, status, r.stdout + r.stderr)
            return json.loads(r.stdout)

        lib = next((ROOT / "src/nldm").glob("*__tt*.lib"))
        for top, source, extra in (("pipeline", FF, []), ("scratchpad", RAM, ["--macro", EXAMPLES / "demo_macro.json"])):
            with self.subTest(top=top), tempfile.TemporaryDirectory() as tmp:
                tmp = Path(tmp)
                src, dest = tmp / "source.sv", tmp / "project"
                src.write_text(source)
                r = invoke("synth", src, "--top", top, "--liberty", lib, "--period", "16",
                           "--verify", "-o", dest, *extra)
                self.assertEqual(r["verification"], "pass")
                self.assertFalse(r["full_timing_checked"])
                self.assertIn("module " + top + "(", (dest/"mapped.v").read_text())
                self.assertFalse(r["meets_constraints"])
                resumed = leansynth.resume(dest)
                self.assertEqual(resumed["output_sha256"], r["output_sha256"])
                self.assertIs(resumed["timing_applicable"], r["timing_applicable"])
                timing = leansynth.sta(dest)
                self.assertEqual(timing["timing_scope"], sequential.SCOPE)
                self.assertIs(timing["timing_applicable"], top == "pipeline")
                self.assertIs(r["timing_applicable"], top == "pipeline")
                self.assertEqual(invoke("sta", dest), timing)
                if top == "scratchpad":
                    self.assertIsNone(r["boundary_constraints_met"])
                    self.assertIsInstance(r["setup_slack_ns"], (int, float))
                    self.assertIsInstance(timing["corners"][0]["setup_slack_ns"], (int, float))
                    self.assertNotIn("worst_ns", leansynth.compare(dest, dest)["right_minus_left"])
                invoke("resume", dest, "--require-timing", status=3)
                refined = leansynth.optimize(dest, output=tmp / "refined", verify=True)
                self.assertEqual(refined["binding_sha256"], r["binding_sha256"])
                self.assertIs(refined["timing_applicable"], r["timing_applicable"])


if __name__ == "__main__":
    unittest.main()
