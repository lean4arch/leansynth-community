"""Cover accounting, per-structure feedback, and legacy ablation checks."""
import json
import math
from pathlib import Path
import random
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import gain17
import gain18
import ordered80
import techcontext


def _search(period=5.):
    return SimpleNamespace(grid=[period], offset=.1,
                           cfg={"constraints": {"input_slew": .1, "load": .02}},
                           log=[dict(mode="Envelope", area=10., worst=4., drc=0, hold=.1)])


def _write(path, g, values):
    inputs = ["x" + str(i) for i, pair in enumerate(g.nodes) if i and not pair]
    outputs = [("y" + str(i), v) for i, v in enumerate(values)]
    names = inputs + [n for n, _ in outputs]
    head = ["module m(" + ", ".join(names) + ");",
            *("input " + n + ";" for n in inputs), *("output " + n + ";" for n, _ in outputs)]
    ordered80.emit(path, head, inputs, g, outputs)
    return path


class CoverTests(unittest.TestCase):
    def test_incremental_matches_rebuild_each_edit(self):
        cells = {6: (2., (2, 4)), 7: (.25, (6,)), 8: (3., (6, 7)),
                 10: (4., (6, 2)), 12: (1., (10, 8, 7))}
        cover = gain18._Cover(cells)
        roots, current = [], 0.
        rng = random.Random(4321)
        for _ in range(200):
            if roots and rng.randrange(2):
                current -= cover.deref(roots.pop(rng.randrange(len(roots))))
            else:
                roots.append(rng.choice([0, 2, 6, 7, 8, 10, 12]))
                current += cover.ref(roots[-1])
            refs, rebuilt = cover.rebuild(roots)
            self.assertEqual(cover.refs, refs)
            self.assertEqual(rebuilt, current)
        while roots:
            current -= cover.deref(roots.pop())
        self.assertEqual(current, 0.)
        self.assertEqual(cover.refs, {})
        with self.assertRaises(ValueError):
            cover.deref(6)

    def test_deep_cover_is_iterative(self):
        cells = {2*i: (1., (2*i-2, 2)) for i in range(2, 4000)}
        result = gain18._Cover(cells).measure([7998, 7998, 2000, 2, 1])
        self.assertTrue(result["ref_verified"])
        self.assertEqual(result["exact_area"], 3998.)
        self.assertEqual(result["cover_shared"], 2)


class PredictorTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.d = Path(folder.name)
        detached = patch.object(techcontext, "active", None)
        detached.start()
        self.addCleanup(detached.stop)
        self.g = ordered80.Graph()
        self.a, self.b, self.c = (self.g.pi() for _ in range(3))
        self.pair = self.g.bitand(self.a, self.b)
        self.triple = self.g.bitand(self.pair, self.c)
        self.src = _write(self.d / "src.v", self.g, [self.pair])

    def test_phase_conversion_and_duplicate_roots(self):
        weights = {"nand": (2., 1.), "not": (.5, 1.)}
        model = gain18.Predictor(self.src, weights, _search())
        candidate = _write(self.d / "both.v", self.g,
                           [self.pair, self.pair ^ 1, self.pair, self.a, self.a ^ 1, 0, 1])
        p = model.predict(candidate)
        f = p["features"]
        self.assertEqual(f["phase_inverters"], 2)
        self.assertEqual(f["exact_area"], 3.)
        self.assertEqual(f["rebuilt_area"], f["deref_area"])
        self.assertEqual(f["cover_cells"], 3)
        self.assertEqual(f["cover_shared"], 2)
        self.assertAlmostEqual(p["area"], 12.)

    def test_three_input_cut_skips_shared_node_used_by_separate_output(self):
        cells = [(1, 1, 1., (1.,)*3), (2, 8, 1., (1.,)*6), (3, 128, 1.25, (.5,)*9)]
        candidate = _write(self.d / "tapped.v", self.g, [self.pair, self.triple])
        with patch.object(gain17, "_cells", return_value=(cells, .001, "liberty")):
            model = gain18.Predictor(self.src, {}, _search())
            ablated = gain18.Predictor(self.src, {}, _search(), exact=False)
            p = model.predict(candidate)
            f = p["features"]
            self.assertEqual(f["cover_compound"], 1)
            self.assertEqual(f["area_flow"], 1.75)
            self.assertEqual(f["exact_area"], 2.25)
            self.assertAlmostEqual(p["area"], 22.5)
            self.assertAlmostEqual(ablated.predict(candidate)["area"], 17.5)

    def test_stratification_handles_interleaved_feedback_and_periods(self):
        state = {}
        m = gain18.Predictor(self.src, {}, _search(), state=state)
        word = m.predict(self.src, "word")
        logic = m.predict(self.src, "logic")
        m.observe(word, {"area": 12., "worst": 2.})
        m.observe(logic, None)
        m.observe(logic, {"area": 11., "worst": 5., "drc": 1})
        m.observe(logic, {"area": 11., "worst": 5., "hold": -.1})
        self.assertEqual(m.predict(self.src), logic)
        m.observe(logic, {"area": 7., "worst": 5.})
        state2 = json.loads(json.dumps(state, allow_nan=False))
        m2 = gain18.Predictor(self.src, {}, _search(3.), state=state2)
        self.assertGreater(m2.predict(self.src, "word")["area"], 10.)
        self.assertLess(m2.predict(self.src, "logic")["area"], 10.)
        self.assertEqual(m2.predict(self.src, "word")["calibration_count"], 1)
        self.assertEqual(m2.predict(self.src, "other")["calibration_count"], 0)
        self.assertEqual(gain18.Predictor(self.src, {}, _search()).predict(self.src), logic)

    def test_double_ablation_recovers_legacy_predictions_and_feedback(self):
        state = {}
        m = gain18.Predictor(self.src, {}, _search(), exact=False, stratified=False, state=state)
        legacy = gain17.Predictor(self.src, {}, _search())
        candidate = _write(self.d / "test.v", self.g, [self.triple, self.pair ^ 1])
        for kind in ("word", "logic", "another"):
            old = legacy.predict(candidate)
            new = m.predict(candidate, kind)
            self.assertEqual({k: new[k] for k in old}, old)
            row = dict(area=14., worst=5.)
            legacy.observe(old, row)
            m.observe(new, row)
        self.assertFalse(state)

    def test_dp_retains_flow_and_arrival_on_random_reconverging_graphs(self):
        rng = random.Random(653)
        for trial in range(32):
            g = ordered80.Graph()
            roots = [g.pi() for _ in range(rng.randint(3, 10))]
            for _ in range(40):
                a, b = rng.sample(roots, 2)
                roots.append(g.bitand(a ^ rng.randrange(2), b ^ rng.randrange(2)))
            path = _write(self.d / f"graph{trial}.v", g, roots[-5:])
            weights = {"and": (1.1, .9), "or": (1.2, 1.), "mux": (2.1, 1.2)}
            model = gain18.Predictor(path, weights, _search())
            old = gain17.Predictor(path, weights, _search()).base
            self.assertEqual({k: model.base[k] for k in old}, old)
            self.assertTrue(math.isclose(model.base["exact_area"], model.base["rebuilt_area"]))
            self.assertEqual(model.predict(path)["area"], 10.)
            json.dumps(model.predict(path), allow_nan=False)


if __name__ == "__main__":
    unittest.main()
