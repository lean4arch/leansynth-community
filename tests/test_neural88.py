"""Unit checks of calibrated cut ranking, physical bounds and truth preservation."""

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import math
import unittest
from neural88 import Design, Ranked, area_units, models, run, units
from test_neural87 import sample
from test_phasecut81 import build, truth
from pack75 import prefix


class Calibrated(unittest.TestCase):
    def test_calibration_holdout(self):
        _, _, training = models()
        m = training["calibration"]
        self.assertGreater(m["fit"], 1000)
        self.assertGreater(m["validation"], 200)
        self.assertLess(m["mae_ps"], m["before_mae_ps"])
        self.assertGreater(m["sigma_ps"], 0)
        self.assertEqual(len(m["digest"]), 64)

    def test_area_units(self):
        self.assertEqual(units(1.2512), 12512)
        self.assertEqual(units(1.25129), 12512)
        for cap in [-1.0, math.inf, math.nan]:
            with self.assertRaises(ValueError):
                run("absent.v", "unused", 0.02, 5.0, area_cap=cap)

    def test_frozen_cell_and_signal_equivalence(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "toy.v"
            build(src, 3, [("buf", [0]), ("nand2", [3, 1]), ("and2", [4, 2])], [4, 5])
            g = Design(src)
            t = Ranked(g, 0.02, {}, 10.0, True, True)
            self.assertGreater(t.frozen, 0)
            self.assertEqual(t.limit, t.frozen + g.cost())
            self.assertFalse(t.valid(4, {4: (prefix + "and2_1", (3, 1))}))
            self.assertFalse(t.valid(5, {4: g.nodes[4], 5: g.nodes[5]}))
            self.assertTrue(t.valid(4, {4: (prefix + "nand2_1", (1, 3))}))

    def test_serialization_and_area_ceiling(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "toy.v"
            outputs = list(range(78, 102))
            for seed in (33, 84, 612):
                build(src, 7, sample(seed), outputs)
                expected = truth(Design(src), 7, outputs)
                limit = area_units(Design(src))
                digests = []
                for j, cap in enumerate((None, limit / 10000.0)):
                    dst = Path(tmp) / str(seed) / str(j)
                    stages = run(src, dst, 0.02, 5.0, area_cap=cap)
                    self.assertTrue(stages)
                    self.assertLessEqual(len(stages), 2)
                    signatures = []
                    for tag, meta in stages.items():
                        saved = dst / tag / "net.v"
                        self.assertEqual(truth(Design(saved), 7, outputs), expected)
                        self.assertLessEqual(area_units(Design(saved)), limit)
                        self.assertEqual(
                            json.loads((dst / tag / "done.json").read_text()),
                            json.loads(json.dumps(meta)),
                        )
                        self.assertGreater(meta["stats"]["reranked"], 0)
                        self.assertGreater(meta["stats"]["map_inferences"], 0)
                        self.assertLessEqual(meta["stats"]["trials"], 112)
                        signatures.append(hashlib.sha256(saved.read_bytes()).hexdigest())
                    digests.append(signatures)
                self.assertEqual(*digests)
            self.assertFalse(run(src, Path(tmp) / "reject", 0.02, 5.0, area_cap=0.0))

    def test_disable_mapping(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "toy.v"
            build(src, 7, sample(33), list(range(78, 102)))
            t = Ranked(Design(src), 0.02, {}, 5.0, True, False)
            t.optimize()
            self.assertNotIn("calibration", t.training)
            self.assertEqual(t.stats["map_inferences"], 0)
            self.assertLessEqual(t.frozen + t.area, t.limit)
