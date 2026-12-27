"""Paired synthetic tests for the library-conditioned post-map estimate."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import json
import unittest
from unittest.mock import patch

import gain17 as gain
import ordered80 as aig
import techcontext


def search(period=3., delay=4.):
    return SimpleNamespace(grid=[period], offset=0.,
                           cfg={"constraints": {"input_slew": .1, "load": .02}},
                           log=[dict(mode="Envelope", area=8., worst=delay, drc=0, hold=.1)])


def network(path, width=8, balanced=False, label="in_", duplicates=1):
    g = aig.Graph()
    values = [g.pi() for _ in range(width)]
    if balanced:
        while len(values) > 1:
            values = [g.bitand(x, y) for x, y in zip(values[::2], values[1::2])] + (
                values[-1:] if len(values) & 1 else [])
    else:
        while len(values) > 1:
            values[:2] = [g.bitand(*values[:2])]
    inputs = [label + str(i) for i in range(width)]
    outputs = [("z" + str(i), values[0]) for i in range(duplicates)]
    names = inputs + [n for n, _ in outputs]
    head = ["module m(" + ", ".join(names) + ");",
            *("input " + n + ";" for n in inputs), *("output " + n + ";" for n, _ in outputs)]
    aig.emit(path, head, inputs, g, outputs)
    return path


class GainTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.d = Path(folder.name)
        self.prices = {"and": (1., 1.)}
        detached = patch.object(techcontext, "active", None)
        detached.start()
        self.addCleanup(detached.stop)

    def test_delay_gain_and_loss_across_widths(self):
        for width in (7, 10, 17):
            slow = network(self.d / "slow.v", width)
            fast = network(self.d / "fast.v", width, True)
            improved = gain.Predictor(slow, self.prices, search()).predict(fast)
            degraded = gain.Predictor(fast, self.prices, search()).predict(slow)
            self.assertGreater(improved["gain"], 0.)
            self.assertLess(degraded["gain"], 0.)
            self.assertLess(improved["delay"], degraded["delay"])
            self.assertGreater(improved["confidence"], 0.)
            json.dumps(improved, allow_nan=False)

    def test_constrained_gain_uses_best_legal_measured_area(self):
        src = network(self.d / "input.v")
        s = search(period=10.)
        model = gain.Predictor(src, self.prices, s)
        self.assertEqual(model.predict(src)["gain"], 0.)
        s.log.extend([dict(area=1., worst=1., drc=1), dict(area=2., worst=1., hold=-.2),
                      dict(area=6., worst=5., drc=0, hold=0.)])
        r = model.predict(src)
        self.assertEqual(r["incumbent_area"], 6.)
        self.assertLess(r["gain"], 0.)
        self.assertEqual(r["area"], 8.)
        self.assertEqual(r["delay"], 4.)
        self.assertEqual(r["front_gain"], 0.)

    def test_invariant_to_wire_names_and_units(self):
        src = network(self.d / "input.v")
        x = network(self.d / "A.v", 8, True, "abc")
        y = network(self.d / "B.v", 8, True, "Z")
        p = gain.Predictor(src, self.prices, search())
        self.assertEqual(p.predict(x), p.predict(y))
        for unit in (.002, 23.):
            costs = {key: (3., unit) for key in ("not", "nand", "and")}
            q = gain.Predictor(src, costs, search()).predict(y)
            self.assertAlmostEqual(p.predict(x)["gain"], q["gain"])

    def test_independent_calibration_and_outlier_guard(self):
        src = network(self.d / "input.v")
        model = gain.Predictor(src, self.prices, search())
        pred = model.predict(src)
        model.observe(pred, None)
        model.observe(pred, dict(area=23., worst=9., drc=1))
        self.assertEqual(model.predict(src), pred)
        model.observe(pred, dict(area=12., worst=2.))
        after = model.predict(src)
        self.assertGreater(after["area"], pred["area"])
        self.assertLess(after["delay"], pred["delay"])
        self.assertLess(after["confidence"], pred["confidence"])
        self.assertEqual(after["calibration_count"], 1)
        self.assertEqual(gain.Predictor(src, self.prices, search()).predict(src), pred)

    def test_pin_permutation_keeps_truthtable_and_arcs_aligned(self):
        simple = [(1, 1, 1., (1.,)*3), (2, 7, 2., (1.,)*6)]
        order = (2, 0, 1)
        f = 216
        arcs = tuple(map(float, range(1, 10)))
        permuted = tuple(arcs[3*j + order.index(i)] for j in range(3) for i in range(3))
        a = gain._Prices(simple + [(3, f, 2., arcs)], .003, .020)
        b = gain._Prices(simple + [(3, gain._table(f, order, 0), 2., permuted)], .003, .020)
        self.assertEqual(a.matches, b.matches)
        self.assertEqual(a.bin(1, 0), 0)
        self.assertEqual(a.bin(3, 0), 1)
        self.assertEqual(a.bin(1, 1), 2)

    def test_ternary_cover_and_shared_fanout(self):
        lib = [(1, 1, 1., (1.,)*3), (2, 7, 2., (1.,)*6),
               (3, 128, 1.5, (1.,)*3 + (2.,)*3 + (4.,)*3)]
        costs = gain._Prices(lib, .003, .007)
        a = network(self.d / "one.v", 3)
        b = network(self.d / "shared.v", 3, duplicates=4)
        ea = gain._estimate(a, costs, .4)
        eb = gain._estimate(b, costs, .4)
        self.assertGreater(ea["compound"], 0)
        self.assertEqual(ea["area_flow"], eb["area_flow"])
        self.assertGreater(eb["max_fanout"], ea["max_fanout"])
        self.assertGreater(eb["arrival"], ea["arrival"])

    def test_liberty_snapshot_and_named_pins(self):
        from types import ModuleType
        import sys
        from unittest.mock import Mock
        prices = ModuleType("timing80")
        prices.timed_cells = Mock(return_value=(["g1", "g2"],
            ["1 10 11 1 11 21 31", "2 15 41 7 41 26 42 39 55 46"],
            {"g1": 2000, "g2": 3000}, {"g1": ["a"], "g2": ["b", "c"]}, {}))
        catalog = ModuleType("cellcontext")
        catalog.get = lambda: SimpleNamespace(inputs={"g1": {"a": .002}, "g2": {"b": .003, "c": .004}})
        with patch.object(techcontext, "active", object()), patch.dict(
                sys.modules, {"timing80": prices, "cellcontext": catalog}):
            src = network(self.d / "A.v", 5)
            model = gain.Predictor(src, {}, search())
            self.assertEqual(model.pricing, "liberty")
            self.assertEqual(model.prices.cap, .003)
            self.assertEqual(model.predict(src)["gain"], 0.)
            prices.timed_cells.assert_called_once_with(.1, .02)


if __name__ == "__main__":
    unittest.main()
