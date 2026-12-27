"""Combinational equivalence and work-bound tests for cone81."""

from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import cone81 as c
else:
    import cone81 as c


def evaluate(g, out, patterns):
    """Independent simulation of every output bit, with complemented edges."""
    width = g.n
    values = [0] * (width + 1)
    for i in range(width):
        values[i + 1] = sum(((x >> i) & 1) << j for j, x in enumerate(patterns))
    mask = (1 << len(patterns)) - 1

    def literal(x):
        return values[x // 2] ^ (mask if x & 1 else 0)

    for a, b in g.edges[width + 1 :]:
        values.append(literal(a) & literal(b))
    return [(name, literal(y)) for name, y in out]


class LocalRewrite(unittest.TestCase):
    def check(self, g, outs, **kw):
        inputs = list(range(1 << g.n))
        expected = evaluate(g, outs, inputs)
        before = g.edges.copy()
        h, values, stats = c.rewrite(g, outs, **kw)
        self.assertEqual(before, g.edges)
        self.assertEqual(expected, evaluate(h, values, inputs))
        self.assertLessEqual(stats["output_ands"], stats["input_ands"])
        return stats

    def test_observability_and_tapped_ports(self):
        g = c.w.Graph(4)
        a, b, x, y = 2, 4, 6, 8
        internal = g.join(a, b)
        # A tap on the target itself must block its substitution by b.
        outputs = [("p", g.join(internal, g.join(a, x))), ("q", g.join(internal, g.join(a, y)))]
        stats = self.check(g, outputs)
        self.assertGreater(stats.get("odc_changes", 0), 0)
        self.assertGreater(stats.get("multi_exit", 0), 0)
        self.check(g, outputs + [("tap", internal), ("tap_n", internal ^ 1)])
        self.check(g, outputs + [("unrelated", g.join(internal, x))])

    def test_reconvergence_and_hidden_escape(self):
        g = c.w.Graph(5)
        a, b, x, y, z = 2, 4, 6, 8, 10
        inner = g.join(a, b)
        u = g.join(x, inner)
        v = g.join(y, inner ^ 1)
        w = g.join(z, v)
        t = g.join(u ^ 1, w ^ 1)
        for r in range(5):
            self.check(g, [("r", t), ("copy", v), ("po", a), ("const", 1)], reach=r, k=4)
        self.check(g, [("r", t)], k=2, span=0, budget=0)

    def test_random_multiroot_exhaustive(self):
        rng = random.Random(91073)
        hits = 0
        for j in range(100):
            g = c.w.Graph(rng.randrange(3, 9))

            def lit():
                return rng.randrange(2 * len(g.edges))

            for _ in range(150):
                g.join(lit(), lit())
            outs = [(str(i), lit()) for i in range(rng.randint(1, 20))]
            for sides, limit in [(False, 500), (True, 500), (True, 3)]:
                st = self.check(
                    g,
                    outs,
                    k=rng.randrange(3, 10),
                    reach=rng.randrange(1, 5),
                    span=rng.randrange(3, 13),
                    sides=sides,
                    budget=limit,
                )
                self.assertLessEqual(st.get("tried", 0), limit)
                hits += st.get("odc_changes", 0)
        self.assertGreater(hits, 50)

    def test_both_native_formats(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "any_name.txt"
            src.write_text("3 3 9\n7 8 3\n2 3\n5 5\n4 6\n5 6\n")
            head, ins, out, g = c.parse(src)
            st = self.check(g, out)
            self.assertGreater(st["input_ands"], 0)
            v = Path(tmp) / "image.v"
            c.w.write_native(v, head, ins, out, g)
            _, _, other, h = c.parse(v)
            self.assertEqual(evaluate(g, out, range(8)), evaluate(h, other, range(8)))
            src.write_text("3 1 6\n5\n2 7\n")
            with self.assertRaises(ValueError):
                c.parse(src)
