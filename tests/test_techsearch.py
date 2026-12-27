"""End-to-end tests for the native search portfolio and its trial ledger."""

import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import techflow
import techmap
import technology

if __package__:
    from .test_techmap import logic_cell
    from .test_techrewrite import CHAIN, PAIR
else:
    from test_techmap import logic_cell
    from test_techrewrite import CHAIN, PAIR


AND = "2 1 6\n5\n2 3\n4 4\n"
OPERATORS = {"cover", "critical", "sharing", "recovery"}


class SearchPortfolio(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="native search ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.design = self.root / "design"
        self.design.mkdir()
        self.image = self.design / "nand.txt"
        self.params = self.root / "timing.params"
        self.library()

    def library(self, drives=False):
        lib = self.root / "cells.lib"
        cells = logic_cell("Combine", ["A", "B"], "A & B", 0.3)
        cells += logic_cell("Neg", ["I"], "I'", 0.3)
        if drives:
            # An area and speed tradeoff at the imposed 0.02 pF load.
            strong = logic_cell("Drive", ["A", "B"], "A & B", 0.1)
            cells += strong.replace("area:2.25", "area:2.45").replace(
                "capacitance:0.002", "capacitance:0.02")
        lib.write_text('library(g) {time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}")
        self.cfg = technology.resolve({"liberty": [lib]})
        with patch.dict(os.environ, LEANSYNTH_TECH_CACHE=str(self.root / "cache")):
            technology.stage(self.design, self.cfg)

    def search(self, graph, variant="full", steps=48, seed=0, period=16):
        self.image.write_text(graph)
        self.params.write_text(f"{period} 0.2 0.05 0 0.1 0.02 0 2 0 2 1e9 1e9 1e9\n")
        rows = techmap.map_design(self.image, self.design / "library.db", self.params,
                                  self.root / "native", steps, variant, seed)
        self.assertEqual(len(rows), steps)
        self.assertTrue(any(r["path"] for r in rows))
        for i, row in enumerate(rows, 1):
            self.assertIn(row["attempt"], OPERATORS)
            self.assertIn(row["action"], techmap.ARMS)
            self.assertLessEqual(abs(row["reward"]), 1)
            if row["operator"] == "cover":
                self.assertEqual((row["edits"], row["parent_step"]), (0, 0))
            else:
                self.assertEqual(row["attempt"], row["operator"])
                self.assertGreater(row["edits"], 0)
                self.assertTrue(0 < row["parent_step"] < i)
                parent = rows[row["parent_step"] - 1]
                self.assertEqual(parent["operator"], "cover")
                self.assertEqual(row["action"], parent["action"])
        return rows

    def test_adaptive_slots_follow_measured_gains(self):
        for graph, winning in ((CHAIN, "critical"), (PAIR, "sharing")):
            with self.subTest(operator=winning):
                full = self.search(graph)
                fixed = self.search(graph, "no_compete")
                # Before adaptive selection starts both schedules try the same
                # operations. Only one kind of edit helps on each fixture.
                self.assertEqual([r["attempt"] for r in full[:31]],
                                 [r["attempt"] for r in fixed[:31]])
                self.assertEqual({r["operator"] for r in full[:31]}, {"cover", winning})
                for index in (31, 39, 47):
                    self.assertEqual(full[index]["operator"], winning)
                    self.assertNotEqual(fixed[index]["attempt"], winning)
                first = next(r for r in full if r["edits"])
                self.assertEqual(first["parent_step"], 1)
                for i, row in enumerate(fixed):
                    if row["edits"]:
                        self.assertEqual(row["parent_step"], i)

    def test_empty_edits_spend_exactly_one_cover_trial(self):
        rows = self.search(AND)
        self.assertEqual({r["attempt"] for r in rows}, OPERATORS)
        self.assertEqual({r["operator"] for r in rows}, {"cover"})
        self.assertEqual({(r["area"], r["worst"]) for r in rows}, {(2.25, 0.3)})
        # With identical rewards the six arms should keep rotating on every
        # fallback, with a single retained representative of the tied frontier.
        self.assertEqual([r["action"] for r in rows], list(techmap.ARMS) * 8)
        self.assertEqual(sum(bool(r["path"]) for r in rows), 1)

    def test_four_ablations_and_legacy_combination(self):
        for variant, disabled in (
            ("no_critical", {"critical"}), ("no_sharing", {"sharing"}),
            ("no_recovery", {"recovery"}), ("no_compete", set()),
            ("no_both", {"critical"}),
        ):
            with self.subTest(variant=variant):
                rows = self.search(PAIR, variant)
                self.assertEqual({r["attempt"] for r in rows}, OPERATORS - disabled)
                self.assertFalse({r["operator"] for r in rows} & disabled)
                self.assertEqual(any(r["operator"] == "sharing" for r in rows),
                                 "sharing" not in disabled)
                # The legacy 'sharing' arm is independent of the sharing edit.
                expected = {"balanced"} if variant in ("no_compete", "no_both") else set(techmap.ARMS)
                self.assertEqual({r["action"] for r in rows}, expected)
        with self.assertRaisesRegex(ValueError, "unknown mapping variant"):
            self.search(AND, "unrecognized")

    def test_recovery_obeys_deadline_and_switch(self):
        self.library(drives=True)
        trials = self.search(AND)
        row = next(r for r in trials if r["operator"] == "recovery")
        parent = trials[row["parent_step"] - 1]
        self.assertLess(row["area"], parent["area"])
        self.assertGreater(row["worst"], parent["worst"])
        self.assertGreaterEqual(row["slack"], 0)
        tight = self.search(AND, period=4.4)
        self.assertIn("recovery", {r["attempt"] for r in tight})
        self.assertNotIn("recovery", {r["operator"] for r in tight})
        disabled = self.search(AND, "no_recovery")
        self.assertNotIn("recovery", {r["attempt"] for r in disabled})

    def test_replay_and_budget_prefix(self):
        rows = self.search(CHAIN, seed=17)
        self.assertEqual(rows, self.search(CHAIN, seed=17))
        self.assertNotEqual(rows[0]["action"], self.search(CHAIN, seed=0)[0]["action"])
        # Later steps may evict an earlier implementation from the frontier.
        # Its measurements and decisions must still agree with a shorter run.
        fields = ("action", "attempt", "operator", "edits", "parent_step", "reward",
                  "area", "worst", "hold", "slack", "drc")
        for steps in (1, 8, 10, 17, 32):
            short = self.search(CHAIN, steps=steps, seed=17)
            for a, b in zip(short, rows):
                for field in fields:
                    self.assertEqual(a[field], b[field], (steps, field))
        for steps in (0, 10001):
            with self.assertRaisesRegex(ValueError, "search budget"):
                self.search(CHAIN, steps=steps)

    @unittest.skipUnless(shutil.which("tclsh"), "SDC compilation requires tclsh")
    def test_exported_schedule_matches_native_trials(self):
        trials = self.search(PAIR)
        sdc = self.design / "constraints.sdc"
        shutil.copyfile(Path(__file__).resolve().parents[1] / "src/block.sdc", sdc)
        cfg = dict(self.cfg, variant="full", periods=[16], steps=48, top="top",
                   nand=self.image.name, nand_sha256=techflow.sha(self.image),
                   sdc_sha256=techflow.sha(sdc))
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(self.root)
        out = self.root / "run"
        techflow.run(cfg, 0, out)
        summary = json.loads((out / "summary.json").read_bytes())
        schedule = out / "schedule.csv"
        self.assertEqual(summary["schedule_sha256"], hashlib.sha256(schedule.read_bytes()).hexdigest())
        self.assertEqual((summary["budget"], summary["executed"]), (48, 48))
        self.assertEqual(summary["output_sha256"], techflow.sha(out / "mapped.v"))
        with schedule.open(newline="", encoding="utf-8") as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len(rows), len(trials))
        for i, (r, trial) in enumerate(zip(rows, trials), 1):
            self.assertEqual(int(r["step"]), i)
            self.assertEqual(r["model"], "normalized")
            self.assertEqual(r["arm"], trial["action"])
            self.assertEqual(r["decision"], trial["mode"])
            self.assertEqual(int(r["added"]), int(bool(trial["path"])))
            for field in ("attempt", "operator", "edits", "parent_step"):
                self.assertEqual(r[field], str(trial[field]))
            for field in ("reward", "area", "worst", "slack", "hold", "drc"):
                self.assertEqual(float(r[field]), trial[field])


if __name__ == "__main__":
    unittest.main()
