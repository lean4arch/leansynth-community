"""Exhaustive signed-compressor, fanout tap and deterministic-budget tests."""

import random
import unittest

if __package__:
    from . import counter81 as m
    from .test_cone81 import evaluate
else:
    import counter81 as m
    from test_cone81 import evaluate


def compressor(g, args):
    def xor(a, b):
        return g.join(g.join(a ^ 1, b) ^ 1, g.join(a, b ^ 1) ^ 1) ^ 1

    a, b = args[:2]
    p = xor(a, b)
    generate = g.join(a, b)
    if len(args) == 2:
        return p, generate
    c = args[2]
    return xor(p, c), g.join(generate ^ 1, g.join(p, c) ^ 1) ^ 1


def execute(g, outs, tiles):
    n = g.n
    mask = (1 << (1 << n)) - 1
    values = {0: 0}
    for i in range(n):
        values[i + 1] = sum(((j >> i) & 1) << j for j in range(1 << n))

    def lit(x):
        return values[x >> 1] ^ (mask if x & 1 else 0)

    recipes = {}
    for args, s, c in tiles:
        assert s >> 1 not in recipes and c >> 1 not in recipes
        recipes[s >> 1] = recipes[c >> 1] = (args, s, c)
    for i in range(n + 1, len(g.edges)):
        if i in values:
            continue
        if i in recipes:
            args, s, c = recipes[i]
            a, b, z = [lit(t) for t in args] + [0] * (3 - len(args))
            values[s >> 1] = (a ^ b ^ z) ^ (mask if s & 1 else 0)
            values[c >> 1] = ((a & b) | ((a ^ b) & z)) ^ (mask if c & 1 else 0)
        else:
            x, y = g.edges[i]
            values[i] = lit(x) & lit(y)
    return [(p, lit(x)) for p, x in outs]


class CounterTests(unittest.TestCase):
    def verify(self, g, outs, allflags=True):
        expected = evaluate(g, outs, range(1 << g.n))
        pairs, stats = m.extract(g, outs)
        best = 0
        for ha in ([False, True] if allflags else [True]):
            chosen, dead = m.select(g, outs, pairs, ha)
            tiles = m.orient(g, outs, chosen, dead)
            self.assertEqual(execute(g, outs, tiles), expected)
            self.assertEqual(m.orient(g, outs, chosen, dead), tiles)
            best = max(best, len(tiles))
        return best

    def test_signed_counters(self):
        for n in (2, 3):
            for bits in range(1 << (n + 2)):
                g = m.cone81.w.Graph(n)
                args = [(2 * i + 2) ^ ((bits >> i) & 1) for i in range(n)]
                s, c = compressor(g, args)
                outs = [("s", s ^ ((bits >> n) & 1)), ("c", c ^ ((bits >> (n + 1)) & 1))]
                self.assertEqual(self.verify(g, outs), 1)

    def test_reconvergent_taps(self):
        g = m.cone81.w.Graph(7)
        a, b, c, d, e, f, h = range(2, 16, 2)
        s, p = compressor(g, [a, b ^ 1, c])
        t, q = compressor(g, [d, e, p ^ 1])
        u, v = compressor(g, [s ^ 1, t, h])
        outs = [("a", s), ("b", p), ("c", q), ("d", u), ("e", v), ("f", g.join(q, f))]
        self.assertGreaterEqual(self.verify(g, outs), 3)
        self.verify(g, outs + [("interior", g.join(a, b ^ 1))])
        for budget in (0, 1, 4, 8):
            _, stats = m.extract(g, outs, budget)
            self.assertLessEqual(stats["cuts"], budget)

    def test_random_networks(self):
        rng = random.Random(237)
        events = 0
        for _ in range(80):
            n = rng.randrange(4, 9)
            g = m.cone81.w.Graph(n)
            known = list(range(2, 2 * n + 2, 2))
            for _ in range(20):
                args = [x ^ rng.randrange(2) for x in rng.sample(known, rng.choice((2, 3)))]
                known.extend(compressor(g, args))
                if rng.getrandbits(1):
                    known.append(g.join(*rng.sample(known, 2)))
            outs = [
                ("o" + str(j), x ^ rng.randrange(2)) for j, x in enumerate(rng.sample(known, 15))
            ]
            events += self.verify(g, outs)
        self.assertGreater(events, 200)
