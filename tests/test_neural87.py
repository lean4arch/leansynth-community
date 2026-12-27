"""Local functional and model tests, independent of evaluation inputs."""

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import random
import unittest
from neural87 import Design, Ranked, models, run
from test_phasecut81 import build, truth
from pack75 import prefix


def sample(seed, count=95):
    rng = random.Random(seed)
    rows = []
    for i in range(count):
        name = rng.choice(("nand2", "and2", "or2", "nor2", "xnor2", "xor2"))
        args = rng.sample(range(i + 7), 2)
        if i % 4 and rows:
            args[0] = 6 + i
            if args[1] == args[0]:
                args[1] = 0
        rows.append((name, args))
    return rows


class Neural(unittest.TestCase):
    def test_validation(self):
        r, m, stats = models()
        self.assertEqual(set(stats), {"rewrite", "mapping"})
        for row in stats.values():
            self.assertGreater(row["train"], 1000)
            self.assertGreater(row["validation"], 100)
            self.assertLess(row["mae_ps"], row["baseline_mae_ps"])
        self.assertIs(models()[0], r)

    def test_clipped_budget_and_independent_ablation(self):
        digests = {}
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            src = d / "source.v"
            outputs = list(range(78, 102))
            for rewrite, mapping in [(True, True), (True, False), (False, True), (False, False)]:
                signatures = []
                for seed in (33, 84, 612):
                    build(src, 7, sample(seed), outputs)
                    expected = truth(Design(src), 7, outputs)
                    out = d / f"case_{seed}_{rewrite}_{mapping}"
                    got = run(src, out, 0.020, 5.0, rewrite, mapping)
                    self.assertLessEqual(len(got), 2)
                    for tag, stats in got.items():
                        self.assertEqual(stats["rewrite"], rewrite)
                        self.assertEqual(stats["mapping"], mapping)
                        meta = stats["stats"]
                        self.assertLessEqual(meta["trials"], 112)
                        self.assertGreater(meta["checked"], 0)
                        self.assertEqual(meta.get("rewrite_inferences", 0) > 0, rewrite)
                        self.assertEqual(meta.get("map_inferences", 0) > 0, mapping)
                        self.assertEqual(
                            json.loads((out / tag / "done.json").read_text()),
                            json.loads(json.dumps(stats)),
                        )
                        net = out / tag / "net.v"
                        signatures.append(hashlib.sha256(net.read_bytes()).hexdigest())
                        self.assertEqual(truth(Design(net), 7, outputs), expected)
                self.assertTrue(signatures)
                digests[rewrite, mapping] = signatures
        for k in ((True, False), (False, True)):
            self.assertNotEqual(digests[True, True], digests[k])

    def test_reject_wrong_word_and_tapped_cut(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "source.v"
            build(src, 3, [("nand2", [0, 1]), ("nand2", [3, 2])], [3, 4])
            g = Design(src)
            t = Ranked(g, 0.02, {}, 12.0, True, True)
            self.assertFalse(t.valid(4, {4: (prefix + "and2_1", (3, 2))}))
            self.assertFalse(t.valid(4, {3: g.nodes[3], 4: g.nodes[4]}))
            self.assertTrue(t.valid(4, {4: (prefix + "nand2_1", (2, 3))}))
