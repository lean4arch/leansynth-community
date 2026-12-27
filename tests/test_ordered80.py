"""Exhaustive small-network tests and tapped, reconvergent stress cases."""

import random
from pathlib import Path
import tempfile
import unittest
import ordered80 as o


def evaluate(g, out, vectors):
    it = iter(vectors)
    v = [0]

    def get(x):
        return v[x // 2] ^ -(x & 1)

    for pair in g.nodes[1:]:
        v.append(get(pair[0]) & get(pair[1]) if pair else next(it))
    return [get(x) for x in out]


def mux(g, q, a, b):
    return g.bitor(g.bitand(q, a), g.bitand(q ^ 1, b))


class PrefixTest(unittest.TestCase):
    def check(self, g, outputs, n):
        rng = random.Random(13)
        if n <= 12:
            vectors = [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]
        else:
            vectors = [rng.getrandbits(2048) for i in range(n)]
        expected = evaluate(g, outputs, vectors)
        for block, dual, margin in [(1, False, 1), (4, True, 2)]:
            new, out, stats = o.rewrite(g, outputs, block, dual, margin=margin)
            self.assertEqual(evaluate(new, out, vectors), expected)
            yield stats

    def test_taps_and_shared_arms(self):
        g = o.Graph()
        a = [g.pi() for i in range(11)]
        x = g.bitand(a[0], a[1])
        out = []
        for i in range(40):
            if i % 3:
                x = g.bitand(x ^ 1, a[2 + i % 9])
            else:
                q = a[(i + 5) % 11]
                out.append(g.bitand(x, q))
                x = mux(g, q, x, a[(i + 1) % 11])
            out.extend([x, x ^ 1])
        out.extend([0, 1, g.bitand(out[9], out[17]), out[8]])
        for s in self.check(g, out, len(a)):
            self.assertGreater(s["steps"], 20)
            self.assertLess(s["depth_after"], s["depth_before"])

    def test_two_state(self):
        g = o.Graph()
        a = [g.pi() for i in range(12)]
        out = [a[0], g.bitand(a[0], a[1])]
        for i in range(37):
            out.append(mux(g, a[2 + i % 10], out[-1], out[-2]))
        for s in self.check(g, out, len(a)):
            self.assertGreater(s["pair_steps"], 20)
            self.assertLess(s["depth_after"], s["depth_before"])

    def test_forks_reconvergence_and_phase_changes(self):
        rng = random.Random(4452)
        for trial in range(32):
            g = o.Graph()
            a = [g.pi() for _ in range(32)]
            out = a[:]
            for i in range(123):
                x = out[-1] ^ rng.randrange(2)
                q = rng.choice(a)
                b = rng.choice([out[-2], rng.choice(out), rng.choice(a)]) ^ rng.randrange(2)
                out.append(mux(g, q, x, b) if rng.randrange(2) else g.bitand(x, q))
            list(self.check(g, out, len(a)))

    def test_formats_and_output_order(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "nand.txt"
            src.write_text("2 6 6\n5 0 2 1 4 5\n2 3\n4 4\n")
            h, a, g, po = o.read(src)
            dst = Path(tmp) / "reference_nand.v"
            o.emit(dst, h, a, g, po)
            h2, a2, g2, po2 = o.read(dst)
            self.assertEqual((h2, a2), (h, a))
            self.assertEqual([p for p, x in po2], ["y" + str(i) for i in range(6)])
            self.assertEqual(evaluate(g2, [x for p, x in po2], [10, 12]), [8, 0, 10, -1, ~8, 8])
