"""Protected search and lexical input invariants."""
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch
import sys

import guided17 as guide
from rtl_names17 import normalize, restore


class Protected(TestCase):
    def test_schedule(self):
        for steps in (32, 33, 34, 48):
            self.assertTrue(guide.scheduled(steps, steps, "auto"))
            self.assertFalse(guide.scheduled(min(steps-1, 34), steps, "auto"))
        self.assertTrue(guide.scheduled(33, 48, "aggressive"))

    def test_frontier_can_improve_when_target_does_not(self):
        p = dict(gain=-.2, front_gain=.2, confidence=1.)
        self.assertAlmostEqual(guide.score_prediction(p), .15)

    def test_protected_commit(self):
        p = guide.GuidedPortfolio.__new__(guide.GuidedPortfolio)
        p.total = 48
        p.stats = {}
        child = dict(sha256="c", area=2)
        p.held = {1: (child, dict(arm="theorem_area", parent="x")),
                  2: (None, dict(arm="theorem_delay", parent="z"))}
        trace = [dict(arm="a", parent="x", children=1, added=1),
                 dict(arm="b", parent="z", children=1, added=1)]
        source = [dict(sha256=a, area=i) for i, a in enumerate("xyz", 3)]
        s = SimpleNamespace(log=source.copy(), schedule_log=trace, cache={})
        with patch.dict(sys.modules, search89=SimpleNamespace(rank=lambda row: row["area"])):
            p.commit(s, 1)
        self.assertEqual([(x["arm"], x["parent"]) for x in trace], [("a", "x"), ("b", "z")])
        self.assertEqual([x["added"] for x in trace], [2, 1])
        self.assertEqual([x["theorem_added"] for x in trace], [1, 0])
        self.assertEqual(s.log, source[:2] + [child] + source[2:])
        self.assertEqual(p.native_winner, "x")

    def test_full_step_never_maps(self):
        p = guide.GuidedPortfolio.__new__(guide.GuidedPortfolio)
        p.protect = True
        p.mode = "auto"
        p.spare(SimpleNamespace(grid=[1]), dict(step=45, added=3), 48)

    def test_identifier_roundtrip(self):
        text = r'''module foo (lsid_0, \foo[2] ); /* \foo[2] */ // \a
assign lsid_0 = \foo[2] ; initial $display("\\x"); endmodule'''
        alias, names = normalize(text)
        self.assertEqual(names, {r"\foo[2]": "lsid_1"})
        self.assertEqual(restore(alias, names), text)
        self.assertEqual(normalize(alias), (alias, {}))
        with self.assertRaises(ValueError):
            normalize(r"assign \foo = foo;")
        with self.assertRaises(ValueError):
            restore(alias, {r"\a": "x", r"\b": "x"})
