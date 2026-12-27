"""Regression tests for bounded window decomposition."""

import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import window80 as w
else:
    import window80 as w


def simulate(g, outputs):
    """Independent row-by-row simulation. No use of optimizer truth columns."""
    result = [0] * len(outputs)
    for row in range(1 << g.n):
        bits = [0] + [(row >> j) & 1 for j in range(g.n)]

        def val(x):
            return bits[x // 2] ^ (x & 1)

        for a, b in g.edges[g.n + 1 :]:
            bits.append(val(a) & val(b))
        for j, (_, x) in enumerate(outputs):
            result[j] |= val(x) << row
    return result


class Windows(unittest.TestCase):
    def test_all_three_input_functions_and_complements(self):
        for style in ("share", "late", "pair"):
            for f in range(256):
                g = w.Graph(3)
                funcs = [f, 255 ^ f, f]
                a, b, c = w.Cofactors(3, funcs).build(g, [2, 4, 6], style)
                self.assertEqual((b, c), (a ^ 1, a))
                self.assertEqual(simulate(g, [("f", a)]), [f])

    def test_cancelled_dependencies_and_aliases(self):
        g = w.Graph(3)
        a, b, c = 2, 4, 6
        x = g.join(g.join(a, b) ^ 1, g.join(a, b ^ 1) ^ 1) ^ 1
        y = g.join(g.join(c, b) ^ 1, g.join(c, b ^ 1) ^ 1) ^ 1
        outputs = [("u", x), ("v", y), ("w", x ^ 1), ("d", 1)]
        h, new, stats = w.rewrite(g, outputs)
        self.assertEqual(stats["multi"], 1)
        self.assertEqual(stats["input_ands"], 6)
        self.assertEqual(stats["output_ands"], 0)
        self.assertEqual(simulate(g, outputs), simulate(h, new))

    def test_crossing_windows_and_budget(self):
        randomizer = random.Random(22)
        saw_pair = False
        for _ in range(35):
            g = w.Graph(randomizer.randrange(4, 9))

            def lit():
                return randomizer.randrange(2 * len(g.edges))

            for j in range(120):
                g.join(lit(), lit())
            outs = [(str(i), lit()) for i in range(21)]
            expected = simulate(g, outs)
            for fast, budget in [(False, 32000), (True, 32000), (False, 10)]:
                h, new, stats = w.rewrite(g, outs, randomizer.randrange(3, 7), fast, budget)
                self.assertEqual([p for p, _ in new], [p for p, _ in outs])
                self.assertEqual(simulate(h, new), expected)
                saw_pair |= stats.get("pair", 0) > 0
        self.assertTrue(saw_pair)

    def test_roundtrip_both_inputs(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "nand.txt"
            src.write_text("3 6 10\n7 8 9 5 2 0\n2 3\n2 4\n5 6\n3 3\n5 5\n")
            head, names, outputs, graph = w.parse(src)
            self.assertEqual(simulate(graph, outputs), [168, 51, 136, 119, 170, 0])
            path = src.with_name("reference_nand.v")
            w.write_native(path, head, names, outputs, graph)
            head2, names2, outs2, g2 = w.parse(path)
            self.assertEqual((head, names), (head2, names2))
            self.assertEqual(simulate(graph, outputs), simulate(g2, outs2))

    def test_direct_wires_do_not_require_a_cell(self):
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "nand.txt"
            src.write_text("2 4 4\n2 1 3 0\n")
            results = w.run(src, Path(tmp), 0.02)
            self.assertEqual(set(results), {"WinFast", "WinArea"})
            for variant in results:
                dest = Path(tmp) / variant
                info = json.loads((dest / "done.json").read_text())
                self.assertEqual(info["sized"]["area"], 0)
                _, _, outs, graph = w.parse(dest / "net.v")
                self.assertEqual(simulate(graph, outs), [10, 15, 12, 0])
