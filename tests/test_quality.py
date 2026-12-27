"""Compatibility, technology binding and budget semantics of the adaptive controller."""
import argparse
import gzip
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import project90
import techcontext
import technology
import techlib
import techflow
from test_techmap import logic_cell


class Quality(unittest.TestCase):
    def test_budget_units(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            liberty = root / "cells.lib"
            liberty.touch()
            for requested, expected, steps in [(None, "quality", 48), ("quality", "quality", 48),
                    ("fast", "fast", 48), ("standard", "fast", 32), ("high", "fast", 48)]:
                ns = argparse.Namespace(command="synth", liberty=[str(liberty)], effort=requested,
                                        sources=[], model=None)
                _, cfg = project90.settings(ns)
                self.assertEqual((cfg["effort"], cfg["steps"]), (expected, steps))
            _, cfg = project90.settings(argparse.Namespace(command="block", effort="fast"))
            self.assertEqual(cfg["effort"], "fast")
            self.assertEqual(len(cfg["views"]), 3)

    def test_equal_counts_do_not_make_budgets_equal(self):
        with TemporaryDirectory() as tmp:
            a, b = (Path(tmp) / tag for tag in ("adaptive", "batch"))
            for path, effort in ((a, "quality"), (b, "fast")):
                project90.save(path / "summary.json", dict(input_sha256="d", sdc_sha256="s",
                               period_ns=16, prior="online", budget=48, variant="full",
                               output_sha256="n", effort=effort, area_um2=1, worst_ns=1,
                               hold_slack_ns=1, setup_slack_ns=1, electrical_violations=0))
            r = project90.compare(a, b)
            self.assertFalse(r["matched"])
            self.assertFalse(r["checks"]["effort"])
            self.assertFalse(r["timing_comparable"])

    def test_views_are_not_filenames_or_report_fields(self):
        self.assertEqual(tuple(techcontext.names(["tt", "ss", "ff"])), ("ss","tt","ff"))
        names = ["drc", "area", "TT", "tt", "slow.1", "out"]
        keys = techcontext.names(names)
        self.assertEqual(set(keys.values()), set(names))
        self.assertFalse(set(keys) & {"drc", "area", "out"})
        for n in range(1, 24):
            lanes = techcontext.lanes(range(n))
            self.assertTrue(all(lanes))
            self.assertEqual(len(lanes), 3)
            self.assertEqual(set().union(*lanes), set(range(n)))
        with self.assertRaises(ValueError):
            techcontext.lanes([])

    def test_source_independence_and_digest(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            inp, design = root / "original.lib.gz", root / "design"
            design.mkdir()
            cells = (logic_cell("NO", ["I"], "I'", 0.09) +
                     logic_cell("COPY", ["I"], "I", 0.12) +
                     logic_cell("Pair", ["L","R"], "!(L & R)", 0.1))
            text = 'library(g){time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}"
            inp.write_bytes(gzip.compress(text.encode()))
            cfg = dict(technology="example", views={"area":[str(inp)]}, effort="quality",
                       nand_sha256="nand", sdc_sha256="constraints")
            technology.stage(design, cfg)
            inp.unlink()
            technology.check(design, cfg)
            self.assertNotIn("direct_cover", cfg)
            with patch.dict("sys.modules", {}), patch.object(techcontext, "active", None):
                import sys
                for name in ("pack75", "polish80", "size75"):
                    sys.modules.pop(name, None)
                ctx = techcontext.activate(design, cfg, root / "cache")
                self.assertEqual(ctx.corners, ("tt",))
                self.assertEqual(ctx.views["tt"], "area")
                self.assertEqual(techcontext.features({"tt": 5}), (5,5))
                with self.assertRaises(RuntimeError):
                    techcontext.activate(design, cfg, root / "new")
                snap = ctx.paths["area"][0]
            self.assertEqual(hashlib.sha256(snap.read_bytes()).hexdigest(),
                             cfg["characterization"][snap.name])
            snap.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "characterization"):
                technology.check(design, cfg)

    def test_no_clock_claim_for_state_boundaries(self):
        info = dict(technology="custom", technology_sha256="x", corner_order=["t"],
                    state_summary={"no_combinational_outputs":True}, binding_sha256="b")
        value = techflow.enrich({"corners":[{"corner":"t"}]}, info)
        self.assertFalse(value["full_timing_checked"])
        self.assertFalse(value["timing_applicable"])


if __name__ == "__main__":
    unittest.main()
