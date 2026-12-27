"""python -B test_window85.py. Pure structural tests; no toolchain needed."""

import random
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import window80 as w
import window85 as win

DELAY = tuple([0] + [200 + i * 13 for i in range(64)])


def evaluate(g, ports, bits):
    # Independent bit-parallel simulation with arbitrary packed inputs.
    val = [0, *bits]

    def lit(x):
        return val[x >> 1] ^ -(x & 1)

    for a, b in g.edges[g.n + 1 :]:
        val.append(lit(a) & lit(b))
    return [(name, lit(x)) for name, x in ports]


def vectors(n):
    return [sum(((row >> j) & 1) << row for row in range(1 << n)) for j in range(n)]


def example():
    g = w.Graph(6)
    a, b, c, d, e, f = range(2, 14, 2)
    p = g.join(g.join(a, b) ^ 1, g.join(a, b ^ 1) ^ 1) ^ 1
    q = g.join(g.join(c, b) ^ 1, g.join(c, b ^ 1) ^ 1) ^ 1
    shared = g.join(p, q)
    return g, [
        ("p", p),
        ("q", q),
        ("neg", p ^ 1),
        ("side", shared ^ 1),
        ("nested", g.join(g.join(shared, d), e)),
        ("pi", f),
        ("fixed", 1),
    ]


class WindowTest(unittest.TestCase):
    def test_shared_exports(self):
        g, outputs = example()
        h, new, stats = win.rewrite(g, outputs, DELAY, 4)
        self.assertGreater(stats["joint_changes"], 0)
        self.assertGreater(stats["rows_verified"], 0)
        self.assertLess(stats["output_ands"], stats["input_ands"])
        self.assertLess(stats["peak_after_ps"], stats["peak_ps"])
        self.assertEqual(evaluate(g, outputs, vectors(6)), evaluate(h, new, vectors(6)))

    def test_random_independent_inputs_crossing_cuts(self):
        rnd = random.Random(801)
        changed = 0
        for n in range(3, 10):
            bits = vectors(n)
            for j in range(16):
                g = w.Graph(n)

                def input_lit():
                    return rnd.randrange(2 * len(g.edges))

                for _ in range(160):
                    g.join(input_lit(), input_lit())
                outputs = [(str(i), input_lit()) for i in range(27)]
                expected = evaluate(g, outputs, bits)
                for speed, k, budget in ((True, 6, 32), (False, 5, 128), (False, 4, 0)):
                    h, ports, stats = win.rewrite(g, outputs, DELAY, 3, k, budget, speed)
                    self.assertEqual(evaluate(h, ports, bits), expected)
                    self.assertLessEqual(stats.get("tried", 0), budget)
                    changed += stats.get("changed", 0)
        self.assertGreater(changed, 0)

    def test_large_graph_not_skipped(self):
        rnd = random.Random(823)
        g = w.Graph(480)
        outputs = []
        for j in range(500):
            z = 2 * (1 + j % g.n)
            for _ in range(26):
                z = g.join(z, rnd.randrange(2, 2 * g.n + 2))
            outputs.append((str(j), z))
        h, ports, stats = win.rewrite(g, outputs, DELAY, 3, 6, 64)
        self.assertGreater(stats["input_ands"], 10000)
        self.assertGreater(stats["tried"], 0)
        self.assertLessEqual(stats["tried"], 64)
        bits = [rnd.getrandbits(2048) for _ in range(g.n)]
        self.assertEqual(evaluate(g, outputs, bits), evaluate(h, ports, bits))

    def test_verify_rejects_flipped_port(self):
        g = w.Graph(2)
        lit = g.join(2, 4)
        self.assertEqual(win.verify(g, [lit], [8]), 4)
        with self.assertRaises(ValueError):
            win.verify(g, [lit ^ 1], [8])

    def test_io_roundtrip(self):
        g, ports = example()
        names = ["x" + str(i) for i in range(g.n)]
        head = ["module top(" + ", ".join(names + [p for p, _ in ports]) + ");"]
        head += ["  input " + x + ";" for x in names] + ["  output " + p + ";" for p, _ in ports]
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "reference_nand.v"
            w.write_native(src, head, names, ports, g)
            _, _, old, image = win.cone81.parse(src)
            new, out, _ = win.rewrite(image, old, DELAY, 4)
            w.write_native(src, head, names, out, new)
            _, _, final, g2 = win.cone81.parse(src)
            self.assertEqual(evaluate(g, ports, vectors(6)), evaluate(g2, final, vectors(6)))

    def test_liberty_proxy_bins(self):
        from pack75 import prefix

        k = prefix + "nand2_1"
        caps = {(i, k, p): 2000 for i in range(3) for p in ("A", "B")}
        arcs = {(i, k, "Y", p): [j + 100 * i for j in range(60)] for i, k, p in caps}
        win.delay_table.cache_clear()
        with patch("timing82.db", return_value=(caps, arcs)):
            table, port = win.delay_table(0.1, 0.02)
            self.assertEqual(port, 10)
            self.assertEqual(table[1], 206)
            self.assertEqual(table[-1], 211)
            self.assertEqual(sorted(table), list(table))
        win.delay_table.cache_clear()
