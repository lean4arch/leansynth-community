"""Tests for decomposed cuts, late selects, tapped branches and batch edits."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import hashlib
import random
import unittest
from critical89 import Design, columns, trees, run, strip
from test_phasecut81 import build, truth
from pack75 import tech


class Critical(unittest.TestCase):
    def test_factor_truth(self):
        _, expr, _, single, _, table = tech()
        g = SimpleNamespace(single=single)
        rng = random.Random(192)
        kinds = set()
        for n in range(2, 9):
            m, b = columns(n)

            def evaluate(tree):
                if isinstance(tree, int):
                    return b[tree]
                k, q = tree
                return table(expr[k], [evaluate(x) for x in q]) & m

            words = list(range(m + 1)) if n <= 3 else [rng.randint(0, m) for _ in range(120)]
            words.extend([b[0] & b[-1], 1 << (2**n - 1), m - 1, b[0] ^ b[-1]])
            for f in words:
                for kind, t in trees(g, f, tuple(range(n))):
                    kinds.add(kind)
                    self.assertEqual(f, evaluate(t))
        self.assertEqual(kinds, {"collapse", "factor", "shannon", "unate"})
        self.assertEqual(strip(columns(7)[1][5], tuple(range(7))), (2, (5,)))

    def check(self, n, rows, outputs):
        with TemporaryDirectory() as td:
            src = Path(td) / "source.v"
            build(src, n, rows, outputs)
            expected = truth(Design(src), n, outputs)
            snapshots = []
            for turn in range(2):
                d = Path(td) / str(turn)
                reports = run(src, d, 0.02, 6.0)
                self.assertLessEqual(len(reports), 3)
                signatures = []
                for tag, report in reports.items():
                    net = d / tag / "net.v"
                    self.assertEqual(truth(Design(net), n, outputs), expected)
                    self.assertTrue(report["events"])
                    self.assertGreater(report["stats"]["verified"], 0)
                    self.assertLessEqual(report["stats"]["plans"], 1900)
                    if tag == "PathTight":
                        self.assertLessEqual(Design(net).cost(), Design(src).cost())
                    signatures.append(hashlib.sha256(net.read_bytes()).hexdigest())
                snapshots.append(signatures)
            self.assertEqual(*snapshots)
            return reports

    def test_taps(self):
        rows = [("and2", [0, 1])] + [("and2", [i + 6, i]) for i in range(2, 8)]
        self.assertTrue(self.check(8, rows, [9, 10, 14]))

    def test_arbitrary_dags(self):
        rng = random.Random(958)
        changed = 0
        for j in range(6):
            rows = []
            for i in range(75):
                a, b = rng.sample(range(i + 7), 2)
                if i % 5 and b != i + 6:
                    a = i + 6
                rows.append((rng.choice(("xor2", "and2", "or2", "nand2", "nor2", "xnor2")), [a, b]))
            changed += bool(self.check(7, rows, list(range(66, 82))))
        self.assertGreater(changed, 0)
