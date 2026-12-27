"""Functional tests for the Liberty-driven dual-phase mapper."""

from pathlib import Path
import random
import tempfile
import unittest

import analysis90
import cutcheck
import phase_generic
import techlib
import techmap
import techsnapshot


def _gate(name, inputs, output, truth, delay, area):
    pins = "".join(f"pin({p}) {{direction:input; capacitance:0.001;}}" for p in inputs)
    arcs = "".join(
        f'timing() {{related_pin:"{p}"; cell_rise(scalar){{values("{delay}");}}'
        f'cell_fall(scalar){{values("{delay}");}} rise_transition(scalar){{values(".04");}}'
        'fall_transition(scalar){values(".04");}}' for p in inputs
    )
    return (f'cell({name}) {{area:{area}; {pins} pin({output}){{direction:output; '
            f'function:"{truth}"; max_capacitance:0.05; {arcs}}}}}')


class PhaseGeneric(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="phase trial ")
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.params = self.base / "constraints.params"
        self.params.write_text("16 0.2 0.05 0 0.1 0.02 0 2 0 2 1e9 1e9 1e9\n")
        self.constraints = dict(period=16., setup=.2, in_max=2., out_max=2.,
                                input_slew=.1, load=.02)
        self.source = self.base / "nand.txt"
        self.source.write_text("2 2 6\n4 5\n2 3\n4 4\n")
        self.image = self.base / "positive.txt"
        self.out = self.base / "implementation.v"

    def library(self, delays=(.3,), renamed=False, simple=False, invert=True):
        libs = {}
        for i, delay in enumerate(delays):
            a, b, y, u, v = ("ZED", "LOW", "answer", "Moon", "Sun") if renamed else (
                "blue", "red", "return_pin", "one_input", "two_inputs")
            text = _gate(v, [a, b], y, f"!({a} & {b})", delay, 2.5)
            if invert:
                text += _gate(u, [a], y, f"!{a}", delay, 1.)
            if not simple:
                text += _gate(v + "p", [a, b], y, f"{a} & {b}", delay * 2, 3.)
                text += _gate(v + "s", [a, b], y, f"{a} & !{b}", delay, 2.)
                text += _gate(v + "x", [a, b], y, f"{a} ^ {b}", delay * 2, 4.)
            p = self.base / f"view{i}.lib"
            p.write_text('library(L){time_unit:"1ns";capacitive_load_unit(1,pf);' + text + "}")
            libs[f"V{i}"] = [p]
        return techlib.load(libs)

    def measure(self, tech, mode=0, prove=False):
        techmap._image(self.source, self.image)
        self.assertTrue(phase_generic.map_phase(self.image, tech, self.constraints, self.out, mode))
        db = self.base / "library.db"
        techlib.write_native(tech, db)
        result = techmap.retime(self.out, db, self.params, self.base)
        src = analysis90._nand(self.source)
        tables = {k: (cell.inputs, cell.outputs) for k, cell in tech.cells.items()}
        mapped = analysis90._verilog(self.out, True, tables)
        if prove:
            self.assertIsNotNone(cutcheck.prove(src, mapped))
        width = 1 << len(src.inputs)
        mask = (1 << width) - 1
        inputs = {key: sum(1 << j for j in range(width) if j & (1 << i))
                  for i, key in enumerate(src.inputs)}
        self.assertEqual(src.interface, mapped.interface)
        self.assertEqual(src.simulate(inputs, mask), mapped.simulate(inputs, mask))
        return result

    def test_negative_only_basis_and_multiple_corners(self):
        tech = self.library((.05, .15, .3, .6, .09), simple=True)
        for mode in (0, 1, 2):
            result = self.measure(tech, mode, prove=True)
            self.assertAlmostEqual(result["area"], 3.5)
            self.assertAlmostEqual(result["worst"], 1.2)
            self.assertEqual(result["timing"]["critical_corner"], "V3")
            self.assertEqual(result["timing"]["hold_corner"], "V0")
            self.assertEqual(len(result["timing"]["corners"]), 5)

    def test_cell_and_pin_rename(self):
        self.source.write_text("2 1 6\n5\n2 2\n4 3\n")
        self.constraints["effort"] = "full"
        first = self.measure(self.library(), prove=True)
        renamed = self.measure(self.library(renamed=True), prove=True)
        self.assertIn("Sun", self.out.read_text())
        for key in ("area", "worst", "slack", "hold", "drc"):
            self.assertEqual(first[key], renamed[key])

    def test_reconvergent_cut_with_two_reduced_functions(self):
        # y = x & b & c, so x XOR y and x & !y agree on every reachable
        # assignment. Both identities occur on the same reduced support.
        self.source.write_text("3 2 13\n12 8\n3 4\n5 5\n2 6\n7 7\n2 7\n2 2\n10 8\n9 11\n")
        self.constraints["effort"] = "bounded"
        self.measure(self.library())

    def test_reconvergence_constants_and_complemented_edges(self):
        rng = random.Random(527)
        tech = self.library((.12, .3))
        edges = [(rng.randrange(2, n), rng.randrange(2, n)) for n in range(8, 88)]
        self.source.write_text("6 9 88\n0 1 3 5 83 84 85 86 87\n" +
                               "".join(f"{x} {y}\n" for x, y in edges))
        self.constraints["effort"] = "bounded"
        first = self.measure(tech)
        second = self.measure(tech)
        self.assertEqual(first["sha256"], second["sha256"])

    def test_missing_inverse_declines_without_writing(self):
        tech = self.library(invert=False)
        techmap._image(self.source, self.image)
        self.assertFalse(phase_generic.map_phase(self.image, tech, self.constraints, self.out))
        self.assertFalse(self.out.exists())

    def test_staged_round_trip_and_library_isolation(self):
        start = self.library((.01, .08), simple=True)
        before = self.measure(start, prove=True)
        frozen = techsnapshot.load(self.base / "library.db")
        after = self.measure(self.library((.2, .9), simple=True), prove=True)
        self.assertAlmostEqual(before["worst"], .16)
        self.assertAlmostEqual(after["worst"], 1.8)
        restored = self.measure(frozen, prove=True)
        for key in ("worst", "area", "slack", "hold", "sha256"):
            self.assertEqual(before[key], restored[key])
