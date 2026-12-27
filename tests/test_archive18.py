"""Deterministic cross-period archiving and history isolation."""
from pathlib import Path
from unittest import TestCase
from unittest.mock import patch
import json

import archive18


def row(k, a, d, p=8):
    return dict(sha256=k, area=a, worst=d, hold=.1, drc=0, slack=p-2-d,
                mode="synthetic", period=p, path="unused")


class Archive(TestCase):
    def test_default_and_switches(self):
        cfg = dict(periods=[3, 6])
        self.assertFalse(archive18.enabled(cfg))
        cfg["theorem"] = "auto"
        self.assertTrue(archive18.enabled(cfg))
        self.assertFalse(archive18.enabled(dict(cfg, theorem_disable="archive")))
        self.assertFalse(archive18.enabled(dict(cfg, periods=[3])))

    def test_separation(self):
        front = [row(str(i), i, 25/i) for i in range(1, 26)]
        anchors = [front[0], front[-1]]
        selected = archive18.spread(front, anchors, 4)
        self.assertEqual(selected[0]["sha256"], "5")
        self.assertEqual(archive18.spread(front[::-1], anchors, 4), selected)
        self.assertEqual(len(archive18.spread(front, anchors, 80)), 23)
        self.assertEqual(archive18.spread([], anchors, 2), [])
        self.assertEqual(archive18.spread(front, front, 2), [])
        self.assertEqual(archive18.spread(front, anchors, 0), [])

    def test_unit_invariance(self):
        front = [row(str(i), i+1., 1./(i+1)) for i in range(9)]
        scaled = [dict(r, area=r["area"]*1000., worst=r["worst"]*.001) for r in front]
        def select(rows):
            return [r["sha256"] for r in archive18.spread(rows, rows[:1], 4)]
        self.assertEqual(select(front), select(scaled))

    def test_reprice_deadline(self):
        original = row("initial", 7, 5, 8)
        smaller = row("borrowed", 5, 5.5, 16)
        miss = row("infeasible", 1, 9, 16)
        result, = archive18.retarget([smaller, miss], [original], "balanced", None)
        self.assertEqual(result["period"], 8)
        self.assertEqual(result["source_period"], 16)
        self.assertEqual(result["sha256"], "borrowed")
        self.assertEqual(result["slack"], .5)
        self.assertEqual(smaller["slack"], 8.5)
        self.assertEqual(original["period"], 8)
        best, = archive18.retarget([smaller, miss], [original], "delay", None)
        self.assertEqual(best["sha256"], "initial")
        capped, = archive18.retarget([smaller, miss], [original], "delay", 5)
        self.assertEqual(capped["sha256"], "borrowed")

    def test_history(self):
        cfg = dict(threads=2)
        record = dict(arm="theorem_rtl0", admitted=True, drc=0, hold=0, area=5., delay=1.,
                      forecast=dict(area=8., delay=1., kind="tree", calibration_bias=[0.,0.]))
        def prior(folder, cfg, index):
            return dict(engine="runs/p" + str(index))
        def read(path):
            self.assertIn(path, [Path("runs/p0/theorem.json"), Path("runs/p1/theorem.json")])
            return dict(actions=[record, dict(record, drc=1), dict(record, admitted=False)])
        with patch("project90.completed", side_effect=prior), patch("project90.read", side_effect=read):
            first = archive18.history(cfg, 1)
            self.assertFalse(first["gain18"])
            a = archive18.history(cfg, 2)
            self.assertEqual(a, archive18.history(cfg, 3))
            self.assertEqual(a, json.loads(json.dumps(a)))
            self.assertEqual(a["gain18"]["tree"]["count"], 2)
            self.assertLess(a["gain18"]["tree"]["bias"][0], 0)
            self.assertFalse(archive18.history(dict(cfg, theorem_disable="calibrate"), 3))
        with patch("project90.completed", return_value=None):
            with self.assertRaisesRegex(ValueError, "previous calibration"):
                archive18.history(cfg, 2)
