"""Check serialized V86 shared-cone moves on all assignments of small DAGs."""

import json
import random
import unittest
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from phasecut81 import Design
from share86 import run
from test_phasecut81 import build, truth


class SharedTest(unittest.TestCase):
    def check_case(self, n, rows, outputs):
        with TemporaryDirectory() as td:
            root = Path(td)
            src = root / "source.v"
            build(src, n, rows, outputs)
            original = Design(src)
            baseline = truth(original, n, outputs)
            ports = [
                line
                for line in original.lines
                if line.strip().startswith(("module ", "input ", "output ", "assign "))
            ]
            results = run(src, root, 0.020, 12.0)
            json.dumps(results)
            self.assertLessEqual(len(results), 2)
            all_moves = Counter()
            for tag, info in results.items():
                self.assertTrue(tag.startswith("Share"))
                new = Design(root / tag / "net.v")
                self.assertEqual(
                    ports,
                    [
                        line
                        for line in new.lines
                        if line.strip().startswith(("module ", "input ", "output ", "assign "))
                    ],
                )
                self.assertEqual(truth(new, n, outputs), baseline)
                all_moves.update(info["moves"])
                if tag == "ShareArea":
                    self.assertLess(new.cost(), original.cost())
            return all_moves

    def test_duplicates_and_tapped_output(self):
        rows = [("and2", [0, 1]), ("and2", [1, 0]), ("xor2", [4, 2]), ("xor2", [5, 3])]
        moves = self.check_case(4, rows, [4, 6, 7])
        self.assertGreater(moves["merged"], 0)

    def test_shared_absorption(self):
        rows = [("and2", [0, 1]), ("and2", [4, 2]), ("and2", [4, 3])]
        moves = self.check_case(4, rows, [5, 6])
        self.assertGreater(moves["absorbed"], 0)

    def test_split_and_random(self):
        rng = random.Random(402)
        moves = Counter()
        for count in [12, 20, 32, 38]:
            rows = [("xor2", [0, 1])]
            for j in range(count):
                rows.append(("xor2", [7, 2 + j % 5]))
            last = 8
            for j in range(12):
                rows.append(("xor2", [last, j % 7]))
                last = 6 + len(rows)
            moves.update(self.check_case(7, rows, [last, *range(9, 8 + count)]))
        for trial in range(5):
            rows = []
            for i in range(90):
                k = rng.choice(["xor2", "nand2", "and2", "nor2", "or2", "xnor2"])
                rows.append((k, rng.sample(range(7 + i), 2)))
            moves.update(self.check_case(7, rows, list(range(70, 97))))
        self.assertGreater(sum(moves.values()), 0)
