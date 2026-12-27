"""Single-action selector tests with real native pin names and library loads."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import json
import math
import compete89 as m
from test_phasecut81 import build


class PairedModels(TestCase):
    def setUp(self):
        td = TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.src = Path(td.name) / "unit.v"
        build(self.src, 2, [("and2", [0, 1]), ("inv", [2])], [3])
        self.q = dict(
            path=self.src, area=100.0, worst=10.0, tt=8.0, ff=6.0, drc=0, hold=0.2, sha256="a"
        )
        self.c = m.Competition(load=0.02)
        self.targets = [1.0, 6.0]

    def choose(self, tried=()):
        return self.c.choose(self.q, [self.q], self.targets, set(tried))

    def test_paired_cold_start(self):
        arm, info = self.choose()
        self.assertEqual(arm, m.OLD)
        self.assertEqual(info["cells"], 2)
        self.assertEqual(info["reason"], "cold_start")
        self.assertEqual(len(info["x"]), len(m.FEATURES))
        self.assertGreater(info["score87"], info["score88"])
        self.assertEqual(json.loads(json.dumps(info, allow_nan=False)), info)
        tight = [self.q, dict(area=100.01, worst=9.0)]
        chosen, constrained = self.c.choose(self.q, tight, self.targets, set())
        self.assertEqual(chosen, m.NEW)
        self.assertGreater(constrained["score88"], constrained["score87"])
        self.assertEqual(self.choose(), (arm, info))

    def test_graph_and_pin_stress(self):
        a = m._shape(self.src, 0.0)
        b = m._shape(self.src, 0.04)
        self.assertEqual(a["branch"], 0.0)
        self.assertGreater(b["load"], a["load"])
        build(self.src, 3, [("and2", [0, 1]), ("and3", [0, 2, 3]), ("inv", [3])], [4, 5])
        c = m._shape(self.src, 0.04)
        self.assertAlmostEqual(c["branch"], 1 / 3)
        self.assertAlmostEqual(c["wide"], 1 / 3)
        self.assertTrue(0.0 < c["load"] <= 1.0)

    def test_anonymous_and_causal(self):
        pick = self.choose()
        other = self.src.with_name("renamed.v")
        other.write_text(self.src.read_text().replace("toy", "renamed"))
        self.q.update(path=other, sha256="b", name="different", suite="test")
        self.assertEqual(self.choose(), pick)
        arm, info = pick
        bad = [dict(self.q, worst=1.0, drc=1), dict(self.q, worst=0.01, hold=-0.1)]
        result = self.c.feedback(info, self.q, bad, 1.0)
        self.assertLess(result["observed"], 0.0)
        self.assertEqual(result["eligible"], 0)
        winner, scores = self.choose()
        self.assertEqual(winner, m.NEW)
        self.assertEqual(scores["count87"], 1)
        self.assertLess(scores["sigma87"], info["sigma87"])
        self.assertEqual(scores["score88"], info["score88"])
        self.c = m.Competition(load=0.02)
        self.assertEqual(self.choose(), pick)
        self.c.seed(self.q, [self.q], self.targets, arm, bad, 1.0)
        self.assertEqual(self.choose(), (winner, scores))

    def test_observed_gain_respects_area(self):
        _, info = self.choose()
        r = self.c.feedback(info, self.q, [dict(self.q, area=101.0, worst=9.0)], 0.25)
        self.assertGreater(r["fast"], 0.0)
        self.assertEqual(r["fixed"], 0.0)
        self.assertEqual(r["trim"], 0.0)
        _, info = self.choose()
        r = self.c.feedback(info, self.q, [dict(self.q, area=98.0, worst=9.0)], 0.25)
        self.assertGreater(r["fixed"], 0.0)
        self.assertGreater(r["trim"], 0.0)
        with self.assertRaises(ValueError):
            self.c.feedback(info, self.q, [self.q] * 4, 0.1)

    def test_disabled_and_exhausted(self):
        self.assertTrue(self.c.available(self.q, set()))
        old = (m.OLD, "a")
        new = (m.NEW, "a")
        self.assertEqual(self.choose([old])[0], m.NEW)
        self.assertEqual(self.choose([new])[0], m.OLD)
        self.assertIsNone(self.choose([old, new])[0])
        self.assertFalse(self.c.available(self.q, {old, new}))
        self.c = m.Competition(enabled=False)
        arm, info = self.choose()
        self.assertEqual(arm, m.NEW)
        self.assertEqual(info["reason"], "disabled")
        self.assertEqual(self.c.feedback(info, self.q, [], 0.0), {})
        self.assertIsNone(self.choose([new])[0])
        self.assertFalse(self.c.available(self.q, {new}))
        self.assertEqual(self.c.seed(self.q, [self.q], self.targets, m.NEW, [], 0.0), {})

    def test_resource_admission(self):
        with (
            patch.object(m, "MAX_BYTES", 1),
            patch.object(m, "library", side_effect=AssertionError),
        ):
            self.assertFalse(self.c.available(self.q, set()))
            self.assertIsNone(self.choose()[0])
        for bad in (-0.01, math.inf, math.nan):
            with self.assertRaises(ValueError):
                m.Competition(load=bad)
