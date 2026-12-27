"""Behavioral binding tests using arbitrary names and polarities."""

import copy
import gzip
from pathlib import Path
import tempfile
import unittest

import statecells as sc


def _pin(pin, direction="input", attrs=""):
    return f"pin({pin}) {{ direction: {direction}; {attrs} }}"


def _state(name, kind="ff", expr="D", extra="", extra_inputs="", out="S", d_extra=""):
    control = 'clocked_on: "K"; next_state:' if kind == "ff" else 'enable: "K"; data_in:'
    return (
        f'cell({name}) {{ area: 2; {kind}(S,SN) {{ {control} "{expr}"; {extra} }}'
        + "".join(_pin(p) for p in ("K", "D", *extra_inputs.split()))
        + _pin("Y", "output", f'function: "{out}";')
        + d_extra
        + "}"
    )


def _gate(name, fn):
    return (
        f"cell({name}) {{ area: 0.2;"
        + _pin("A")
        + _pin("B")
        + _pin("O", "output", f'function: "{fn}";')
        + "}"
    )


PLAIN = _state("F")
RESET = _state("FR", extra='clear: "!RX";', extra_inputs="RX")
ENABLE = _state("FE", expr="(!E & D) | (E & S)", extra_inputs="E")
LATCH = _state("L", kind="latch", expr="!D", out="SN")
NAND = _gate("G", "!(A & B)")
BASE = dict(kind="ff", d="din", q="q", clock="clk")


class StateCells(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)

    def file(self, data, name="a.lib"):
        path = self.dir / name
        raw = ("library(test) {" + data + "}").encode()
        path.write_bytes(gzip.compress(raw) if name.endswith(".gz") else raw)
        return path

    def load(self, data):
        return sc.load({"one": [self.file(data)]})

    def test_corner_and_split_intersection(self):
        pins = _state("F", expr="!D")
        library = sc.load(
            {
                "slow": [self.file(PLAIN + LATCH), self.file(RESET, "b.lib")],
                "fast": [self.file(pins + RESET, "f.lib.gz")],
            }
        )
        self.assertEqual(list(library.cells), ["FR"])
        self.assertIn("L", library.skipped)
        self.assertIn("F", library.skipped)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            sc.load({"tt": [self.dir / "a.lib", self.dir / "a.lib"]})

    def test_native_and_fallback_enable(self):
        s = dict(BASE, enable="en_n", enable_positive=False)
        lib = self.load(PLAIN + ENABLE)
        result = sc.bind(lib, s)
        self.assertEqual(result["cell"], "FE")
        self.assertEqual(result["pins"]["E"], "en_n")
        self.assertEqual(result["adapters"], [])
        lib = self.load(PLAIN + NAND)
        result = sc.bind(lib, dict(BASE, enable="en"))
        self.assertEqual(len(result["adapters"]), 4)
        self.assertEqual(result["unmapped_adapters"], 0)
        self.assertAlmostEqual(result["area_um2"], 2.8)
        self.assertTrue(sc.verify(lib, dict(BASE, enable="en"), result))
        altered = copy.deepcopy(result)
        altered["adapters"][0]["args"].reverse()
        altered["verilog"] += "assign q = din;\n"
        with self.assertRaisesRegex(ValueError, "diverges"):
            sc.verify(lib, dict(BASE, enable="en"), altered)

    def test_asynchronous_reset_and_inverted_state(self):
        lib = self.load(RESET)
        s = dict(BASE, clock_positive=False, reset="a", reset_value=1, reset_positive=True, qn="qn")
        r = sc.bind(lib, s)
        self.assertTrue(r["inverted"])
        self.assertEqual(r["pins"]["Y"], "qn")
        self.assertIn("~clk", r["verilog"])
        self.assertTrue(sc.verify(lib, s, r))
        with self.assertRaisesRegex(ValueError, "no compatible"):
            sc.bind(self.load(PLAIN), s)
        with self.assertRaisesRegex(ValueError, "missing reset"):
            sc.bind(lib, dict(BASE, reset_value=1))

    def test_synchronous_reset_over_enable(self):
        lib = self.load(ENABLE)
        s = dict(BASE, enable="run", reset="reset", reset_async=False, reset_value=0)
        r = sc.bind(lib, s)
        self.assertEqual(r["pins"]["E"], "1'b0")
        self.assertIn("run ? din : q", r["verilog"])
        self.assertIn("reset ? 1'b0", r["verilog"])
        self.assertTrue(sc.verify(lib, s, r))

    def test_dual_reset_conflict(self):
        dual = _state(
            "Both",
            extra='clear: "C"; preset: "!P"; clear_preset_var1:L; clear_preset_var2:H;',
            extra_inputs="C P",
        )
        lib = self.load(dual)
        s = dict(BASE, clear="clr", preset="pre", conflict=1)
        r = sc.bind(lib, s)
        self.assertTrue(r["inverted"])
        self.assertEqual(r["pins"]["C"], "pre")
        with self.assertRaisesRegex(ValueError, "conflict"):
            sc.bind(lib, dict(BASE, clear="clr", preset="pre"))
        lib = self.load(dual.replace("var2:H", "var2:L"))
        with self.assertRaisesRegex(ValueError, "no compatible"):
            sc.bind(lib, s)

    def test_latch_does_not_substitute_for_edge_flop(self):
        lib = self.load(LATCH)
        with self.assertRaisesRegex(ValueError, "no compatible"):
            sc.bind(lib, BASE)
        s = dict(BASE, kind="latch", enable="en", clock_positive=False)
        r = sc.bind(lib, s)
        self.assertTrue(sc.verify(lib, s, r))
        self.assertEqual(r["pins"]["D"], "din")

    def test_scan_transfer_and_cached_signals(self):
        src = self.load(_state("Scan", expr="(!D * !T) + (T * !I)", extra_inputs="T I"))
        dst = self.load(PLAIN + NAND)
        self.assertFalse(src.cells["Scan"].scan_positive)
        for i in range(3):
            pins = dict(D=f"d[{i}]", T="sel", I=f"scan[{i}]", K="clk", Y=f"q[{i}]")
            r = sc.rebind(src, dst, "Scan", pins, name=f"x{i}")
            self.assertIn(f"scan[{i}]", r["verilog"])
            self.assertTrue(sc.verify(dst, sc.decode(src.cells["Scan"], pins), r))
        self.assertEqual(len(dst._plans), 1)

    def test_integrated_clock_gate_checks_phase_and_truth(self):
        gate = """
        cell(IC) { area: 1; clock_gating_integrated_cell: latch_posedge;
          statetable("X Y","W") { table: "L L : - : L, L H : - : H, H - : - : N"; }
          pin(X) { direction:input; clock_gate_clock_pin:true; }
          pin(Y) { direction:input; clock_gate_enable_pin:true; }
          pin(Z) { direction:output; clock_gate_out_pin:true; state_function:"X&W"; }
        }"""
        lib = self.load(gate)
        spec = dict(kind="clock_gate", clock="c", enable="e", q="z", test="test")
        r = sc.bind(lib, spec)
        self.assertIn("e | test", r["verilog"])
        self.assertTrue(sc.verify(lib, spec, r))
        with self.assertRaisesRegex(ValueError, "no compatible"):
            sc.bind(lib, dict(spec, clock_positive=False))
        self.assertIn("IC", self.load(gate.replace("L H : - : H", "L H : - : L")).skipped)

    def test_reject_unsupported_controls_and_names(self):
        lib = self.load(PLAIN + _state("X", expr="D ^ E", extra_inputs="E"))
        self.assertIn("X", lib.skipped)
        for bad in (
            dict(BASE, reset_async=1),
            dict(BASE, clock_positive=1),
            dict(BASE, d="bad;"),
            dict(BASE, q="1'b1"),
            dict(BASE, sync=True),
        ):
            with self.assertRaises(ValueError):
                sc.bind(lib, bad)


if __name__ == "__main__":
    unittest.main()
