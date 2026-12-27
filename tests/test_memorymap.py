"""SRAM protocol matching, wiring and optional simulation of the generated HDL."""

import copy
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import memorymap as mm


def port(**kwargs):
    return dict(
        dict(kind="rw", addr="addr", din="d", dout="q", clock="clk", enable="en", write="we"),
        **kwargs,
    )


def request(**kwargs):
    return dict(dict(depth=4, width=8, ports=[port()], latency=1, collision="hold"), **kwargs)


def macro(**kwargs):
    return request(name="Tiny", area_um2=6, **kwargs)


class MemoryMapping(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def load(self, *macros):
        f = self.root / "spec.json"
        f.write_text(json.dumps(macros[0] if len(macros) == 1 else {"macros": macros}))
        return mm.load([f])

    def test_identity_decode_and_1rw1r(self):
        ports = [
            port(mask="strobe", mask_granularity=4, enable_positive=False, write_positive=False),
            dict(kind="r", addr="a1", clock="clk1", enable="e1", dout="q1"),
        ]
        models = self.load(macro(ports=ports, collision="undefined"))
        pins = {
            k: "s_" + k
            for k in ("addr", "d", "q", "clk", "en", "we", "strobe", "a1", "clk1", "e1", "q1")
        }
        spec = mm.decode(models[0], pins)
        result = mm.bind(models, spec)
        self.assertEqual(result["count"], 1)
        self.assertIn(".we(s_we)", result["verilog"])
        self.assertIn(".en(s_en)", result["verilog"])
        self.assertIn(".q(s_q)", result["verilog"])
        with self.assertRaisesRegex(ValueError, "SRAM pin"):
            mm.decode(models[0], {**pins, "unexpected": "a"})

    def test_tiling_and_width_padding(self):
        models = self.load(macro(depth=3, width=4))
        spec = request(depth=7, width=6)
        r = mm.bind(models, spec)
        self.assertEqual((r["banks"], r["lanes"], r["area_um2"]), (3, 2, 36))
        self.assertEqual(r["select_register_bits"], 2)
        self.assertIn("addr % 3", r["verilog"])
        self.assertIn("addr / 3", r["verilog"])
        self.assertIn("if (en & ~(we))", r["verilog"])
        self.assertIn(".d({1'b0, 1'b0, d[5], d[4]})", r["verilog"])
        for row in range(spec["depth"]):
            for bit in range(spec["width"]):
                chosen = [
                    i for i in r["instances"] if i["bank"] == row // 3 and i["lane"] == bit // 4
                ]
                self.assertEqual(len(chosen), 1)
                self.assertIn(f"d[{bit}]", chosen[0]["pins"]["d"])
        changed = copy.deepcopy(r)
        changed["instances"][0]["pins"]["d"] = "q"
        with self.assertRaisesRegex(ValueError, "wiring"):
            mm.verify(models, spec, changed)

    def test_reordered_ports_and_read_during_write(self):
        read = dict(kind="r", clock="rc", addr="ra", dout="rq", enable="re")
        for mode in ("old", "new"):
            models = self.load(macro(ports=[read, port()], collision=mode))
            spec = request(depth=8, ports=[port(), read], collision=mode)
            r = mm.bind(models, spec)
            self.assertEqual(r["order"], [1, 0])
            self.assertIn("if (en) ls_u_mem_sel0", r["verilog"])
            self.assertIn("if (re) ls_u_mem_sel1", r["verilog"])
        models = self.load(macro(ports=[read, port()]))
        with self.assertRaisesRegex(ValueError, "hold collisions"):
            mm.bind(models, request(depth=8, ports=[port(), read]))
        models = self.load(macro(disabled="undefined"))
        with self.assertRaisesRegex(ValueError, "retain"):
            mm.bind(models, request(depth=8, disabled="undefined"))

    def test_masks_orders_and_active_levels(self):
        physical = port(
            mask="MASK",
            mask_granularity=2,
            mask_positive=False,
            clock_positive=False,
            enable_positive=False,
            write_positive=False,
        )
        model = self.load(macro(ports=[physical], bit_order="msb0", addr_order="msb0"))
        s = request(ports=[port(mask="bytes", mask_granularity=4)])
        text = mm.bind(model, s)["verilog"]
        self.assertIn(".clk(~(clk))", text)
        self.assertIn(".we(~(we))", text)
        self.assertIn(".d({d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7]})", text)
        self.assertIn(".MASK({~(bytes[0]), ~(bytes[0]), ~(bytes[1]), ~(bytes[1])})", text)
        self.assertIn(".addr({ls_u_mem_a0[0], ls_u_mem_a0[1]})", text)
        r = mm.bind(model, request())
        self.assertIn(".MASK({1'b0, 1'b0, 1'b0, 1'b0})", r["verilog"])

    def test_unclocked_read_and_shared_address(self):
        rd = dict(kind="r", addr="a", dout="q", enable="r")
        wr = dict(kind="w", addr="a", din="d", enable="w", clock="ck")
        model = self.load(macro(ports=[rd, wr], latency=0, collision="new"))
        s = request(ports=[rd, wr], depth=8, latency=0, collision="new")
        r = mm.bind(model, s)
        self.assertNotIn("always", r["verilog"])
        self.assertIn("assign q = ((a / 4) == 0)", r["verilog"])
        s["ports"] = [dict(rd, addr="a2"), wr]
        with self.assertRaisesRegex(ValueError, "shared macro pin"):
            mm.bind(model, s)

    def test_reject_protocol_mismatch_and_mask_loss(self):
        plain = self.load(macro())
        for s in (
            request(latency=2),
            request(collision="old"),
            request(disabled="undefined"),
            request(ports=[port(mask="mask", mask_granularity=1)]),
            request(ports=[port(clock_positive="yes")]),
            request(width=0),
            request(ports=[port(extra="unknown")]),
            request(extra="invalid"),
            request(ports=[port(addr="addr;")]),
        ):
            with self.assertRaises(ValueError):
                mm.bind(plain, s)
        coarse = self.load(macro(ports=[port(mask="M", mask_granularity=4)]))
        with self.assertRaisesRegex(ValueError, "write mask"):
            mm.bind(coarse, request(ports=[port(mask="m", mask_granularity=2)]))
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.load(macro(), macro())

    def test_select_minimum_macro_area(self):
        cheaper = dict(macro(width=4), name="Smaller", area_um2=2.5)
        models = self.load(macro(), cheaper)
        choice = mm.bind(models, request())
        self.assertEqual((choice["cell"], choice["count"]), ("Smaller", 2))

    def test_liberty_groups_require_explicit_semantics(self):
        lib = """
        library(memories) {
          type(word) { bit_width:8; }
          type(address) { bit_width:2; }
          cell(ram) {
            area: 7;
            memory() { type:ram; word_width:8; address_width:2;
                       latency:1; collision:hold; bit_order:lsb0; }
            pin(C) { direction:input; }
            pin(EN) { direction:input; }
            pin(W) { direction:input; }
            bus(A) { direction:input; bus_type:address; }
            bus(D) { direction:input; bus_type:word;
                memory_write() { address:A; clocked_on:C; enable:"!EN"; write:W; } }
            bus(Q) { direction:output; bus_type:word;
                memory_read() { address:A; clocked_on:C; enable:"!EN"; } }
          }
        }"""
        f = self.root / "ram.lib.gz"
        f.write_bytes(gzip.compress(lib.encode()))
        catalog = mm.load(f)
        text = mm.bind(catalog, request())["verilog"]
        self.assertIn(".EN(~(en))", text)
        self.assertIn(".Q(q)", text)
        for old, new in (
            ("collision:hold;", ""),
            ("bit_width:8", "bit_width:4"),
            ('enable:"!EN"', 'enable:"EN&W"'),
        ):
            f.write_bytes(gzip.compress(lib.replace(old, new).encode()))
            with self.assertRaises(ValueError):
                mm.load(f)

    @unittest.skipUnless(shutil.which("iverilog") and shutil.which("vvp"), "needs Icarus Verilog")
    def test_gated_banked_readback(self):
        physical = port(mask="mask", mask_granularity=1, enable_positive=False)
        models = self.load(macro(width=4, depth=3, ports=[physical], bit_order="msb0"))
        spec = request(width=6, depth=7, ports=[port(mask="m", mask_granularity=2)])
        body = mm.bind(models, spec)["verilog"]
        bench = (
            """
        module Tiny(input clk, en, we, input [1:0] addr, input [3:0] d, mask, output reg [3:0] q);
          reg [3:0] mem[0:2]; integer b;
          always @(posedge clk) if (!en) begin
            if (we) begin
              for (b=0; b<4; b=b+1) if (mask[b]) mem[addr][b] <= d[b];
            end else q <= mem[addr];
          end
        endmodule
        module check;
        reg clk=0, en=1, we=1; reg [2:0] addr, m; reg [5:0] d; wire [5:0] q;
        integer i;
        """
            + body
            + """
        task tick; begin #2; clk=1; #2; clk=0; #2; end endtask
        initial begin
          for(i=0;i<7;i=i+1) begin addr=i; d=i+8; m=7; tick; end
          addr=5; d=63; m=1; tick;
          we=0;
          for(i=0;i<7;i=i+1) begin
            addr=i; tick;
            if(q !== (i==5 ? 15 : i+8)) $fatal(1,"read mismatch");
            en=0; addr=6-i; tick;
            if(q !== (i==5 ? 15 : i+8)) $fatal(1,"hold mismatch");
            en=1;
          end
          $finish;
        end
        endmodule
        """
        )
        source = self.root / "test.v"
        source.write_text(bench)
        exe = self.root / "sim"
        for command in (["iverilog", "-g2012", "-o", exe.name, source.name], ["vvp", exe.name]):
            proc = subprocess.run(
                command, cwd=self.root, input="", capture_output=True, text=True, timeout=15
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
