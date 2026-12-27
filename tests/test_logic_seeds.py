"""Functional checks for logic-only seeds. No technology files required."""

import hashlib
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import logic_seeds as seeds
import techmap
from window80 import Graph


def evaluate(path):
    """Read serialized images independently, then evaluate every input vector."""
    rows = path.read_text(encoding="ascii").splitlines()
    n, m, size, h = map(int, rows[0].split())
    start = h + 2
    ports = [line.split() for line in rows[start : start + m]]
    gates = [tuple(map(int, line.split())) for line in rows[start + m :]]
    if len(gates) != size:
        raise ValueError("Wrong gate count")
    result = []
    for pattern in range(1 << n):
        values = [0, *[(pattern >> i) & 1 for i in range(n)]]

        def get(q):
            return values[q >> 1] ^ (q & 1)

        for a, b in gates:
            values.append(get(a) & get(b))
        result.append(tuple((k, get(int(v))) for k, v in ports))
    return rows[1:start], result


class LogicSeeds(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.path = self.base / "input.txt"
        self.folder = self.base / "seeds"

    def emit(self, g, outs):
        ports = [f"i{k}" for k in range(g.n)]
        names = [k for k, _ in outs]
        data = [
            f"{g.n} {len(names)} {len(g.edges)-g.n-1} {g.n+len(names)+1}",
            "module arbitrary(" + ", ".join(ports + names) + ");",
            *(f"input {k};" for k in ports),
            *(f"output {k};" for k in names),
            " ".join(ports),
            *(f"{k} {v}" for k, v in outs),
            *(f"{x} {y}" for x, y in g.edges[g.n + 1 :]),
        ]
        self.path.write_text("\n".join(data) + "\n", encoding="ascii")

    def check(self, limit=4):
        reference = evaluate(self.path)
        result = seeds.generate(self.path, self.folder, limit)
        self.assertLessEqual(len(result), limit)
        log = json.loads((self.folder / "seeds.json").read_text())
        self.assertEqual(log["source"], hashlib.sha256(self.path.read_bytes()).hexdigest())
        self.assertEqual([x["name"] for x in log["candidates"]], [x[0] for x in result])
        self.assertEqual(len({p.read_bytes() for _, p in result}), len(result))
        for (kind, path), record in zip(result, log["candidates"]):
            self.assertEqual(reference, evaluate(path), kind)
            self.assertEqual(path.name, record["file"])
            self.assertEqual(record["sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
        return dict(result)

    def test_disable_bound_and_validation(self):
        self.assertEqual(seeds.generate(self.path, self.folder, 0), [])
        self.assertFalse(self.folder.exists())
        self.path.write_text("1 1 123456789 3\n")
        self.assertEqual(seeds.generate(self.path, self.folder), [])
        self.assertIn("node-bound", (self.folder / "seeds.json").read_text())
        self.path.write_text("1 1 1 1\nmodule top(a, x);\na\nx 4\n2 4\n")
        with self.assertRaisesRegex(ValueError, "topological"):
            seeds.generate(self.path, self.folder)

    def test_mapper_input_and_bdd_determinism(self):
        # (a AND b) OR (a AND NOT b) with taps and literal constants.
        source = self.base / "raw.txt"
        source.write_text("2 5 8\n7 4 2 0 1\n3 3\n2 3\n2 4\n5 6\n")
        techmap._image(source, self.path)
        result = self.check(limit=1)
        self.assertIn("bdd", result)
        self.assertEqual(int(result["bdd"].read_text().split()[2]), 0)
        self.assertEqual(result, self.check(limit=1))

    def test_duplicate_structures_and_port_order(self):
        g = Graph(4)
        a, b = g.join(2, 4), g.join(6, 8)
        root = g.join(a, b)
        self.emit(g, [("x", root), ("xn", root ^ 1), ("t0", a), ("t1", b)])
        self.assertEqual(self.check(), {})
        h = Graph(4)
        y, x = h.join(8, 6), h.join(4, 2)
        z = h.join(y, x)

        def key(graph, ports):
            return seeds._fingerprint(graph, ports, graph.live(v for _, v in ports))

        self.assertEqual(key(g, [("x", root)]), key(h, [("x", z)]))
        self.assertNotEqual(key(g, [("x", root)]), key(h, [("x", z ^ 1)]))

    def test_compressor_with_tapped_half_sum(self):
        g = Graph(3)

        def xor(a, b):
            return g.join(g.join(a, b ^ 1) ^ 1, g.join(a ^ 1, b) ^ 1) ^ 1

        half = xor(2, 4)
        total = xor(half, 6)
        carry = g.join(g.join(2, 4) ^ 1, g.join(half, 6) ^ 1) ^ 1
        self.emit(g, [("sum", total), ("carry", carry), ("tap", half), ("negative", carry ^ 1)])
        self.assertIn("counter", self.check())

    def test_reconvergence_and_complemented_side_output(self):
        g = Graph(4)
        ab = g.join(2, 4)
        top = g.join(ab, g.join(2, 6))
        bottom = g.join(ab, g.join(2, 8))
        self.emit(g, [("a", top), ("b", bottom ^ 1), ("wire", 2), ("zero", 0), ("one", 1)])
        self.assertTrue(self.check())
        h = Graph(4)
        p = h.join(2, 6)
        q = h.join(4, 8)
        root = h.join(p, q)
        self.emit(h, [("y", root)])
        self.assertIn("assoc", self.check())

    def test_random_multiroot_exhaustive(self):
        rng = random.Random(32071)
        attempted = set()
        for _ in range(30):
            g = Graph(rng.randrange(3, 8))

            def lit():
                return rng.randrange(2, len(g.edges) * 2)

            for j in range(45):
                g.join(lit(), lit())
            self.emit(g, [(f"o{i}", lit()) for i in range(8)])
            attempted.update(self.check())
        self.assertTrue({"cone", "bdd", "assoc"} <= attempted)

    def test_fail_closed_on_incorrect_proposal(self):
        g = Graph(3)
        z = g.join(g.join(2, 4), 6)
        self.emit(g, [("out", z)])
        bad = (g, [("out", z ^ 1)], {"check": "invalid"})
        with patch.object(seeds, "_bdd", return_value=bad):
            with self.assertRaisesRegex(ValueError, "Output mismatch"):
                seeds.generate(self.path, self.folder)
        self.assertFalse(any(self.folder.glob("*.txt")))


if __name__ == "__main__":
    unittest.main()
