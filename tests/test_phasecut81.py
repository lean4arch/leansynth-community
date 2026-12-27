"""Standalone cut, sharing, all-output and serialization tests for phasecut81."""

from pathlib import Path
from tempfile import TemporaryDirectory
import random
import unittest

if __package__:
    from . import phasecut81 as pc
else:
    import phasecut81 as pc


def build(path, n, rows, out):
    _, _, pins, _, outputs, _ = pc.tech()
    w = pc.wire
    lines = [
        "module toy("
        + ",".join([f"i{i}" for i in range(n)] + [f"o{i}" for i in range(len(out))])
        + ");"
    ]
    lines.extend(f"  input i{i};" for i in range(n))
    lines.extend(f"  output o{i};" for i in range(len(out)))
    lines.extend(f"  wire {w}{i};" for i in range(n + len(rows)))
    lines.extend(f"  assign {w}{i} = i{i};" for i in range(n))
    for z, (k, inputs) in enumerate(rows, n):
        k = pc.prefix + k + "_1"
        assert len(inputs) == len(pins[k])
        conns = ",".join(f".{p}({w}{j})" for p, j in [*zip(pins[k], inputs), (outputs[k], z)])
        lines.append(f"  {k} inst{z} ({conns});")
    lines.extend(f"  assign o{i} = {w}{j};" for i, j in enumerate(out))
    lines.append("endmodule")
    path.write_text("\n".join(lines) + "\n")


def truth(graph, n, outs):
    topo = graph.inspect()
    inputs = tuple(range(n))
    return [graph.word(topo, inputs, x) for x in outs]


class Recut(unittest.TestCase):
    def check(self, n, rows, outs):
        with TemporaryDirectory() as td:
            src = Path(td) / "net.v"
            build(src, n, rows, outs)
            g = pc.Design(src)
            expected = truth(g, n, outs)
            passes = []
            for slack in [0, 1, 1]:
                area = g.cost()
                change = g.improve(allowance=slack, maxgates=5)
                passes.append(change)
                self.assertEqual(g.cost(), area - change["saved"])
                self.assertEqual(truth(g, n, outs), expected)
                self.assertFalse(any(k.startswith("rejected_") for k in change), change)
                g.write(src)
                g = pc.Design(src)
                self.assertEqual(truth(g, n, outs), expected)
            return passes

    def test_joint_factoring(self):
        rows = [("and2", [0, 3]), ("and4", [8, 1, 2, 4]), ("and2", [0, 5]), ("and4", [10, 1, 2, 7])]
        passes = self.check(8, rows, [9, 11])
        self.assertTrue(passes[0].get("shared"), passes)
        # Explicit ports block removal of the two private terms.
        self.assertFalse(self.check(8, rows, [8, 9, 10, 11])[0]["accepted"])

    def test_repeatable_budget(self):
        rows = [("and2", [0, 1]), ("and2", [2, 3]), ("or2", [4, 5])]
        with TemporaryDirectory() as td:
            src = Path(td) / "net.v"
            build(src, 4, rows, [6])
            for limit in (0, 1, 2, 3):
                runs = []
                for _ in range(2):
                    graph = pc.Design(src)
                    change = graph.improve(limit=limit)
                    self.assertLessEqual(change["visited"], limit)
                    change.pop("seconds")
                    runs.append((change, graph.nodes))
                self.assertEqual(*runs)

    def test_single_and_reuse(self):
        rows = [("and2", [0, 1]), ("and2", [1, 2]), ("or2", [3, 4])]
        passes = self.check(3, rows, [5, 5, 1])
        self.assertGreater(passes[0]["saved"], 0)
        rows = [("and3", [0, 1, 2]), ("and2", [0, 3]), ("and4", [6, 1, 2, 4])]
        passes = self.check(5, rows, [5, 7])
        self.assertTrue(passes[0].get("reuse"), passes)

    def test_exhaustive_multiroot(self):
        rng = random.Random(812012)
        accepted = 0
        cells = [
            "and2",
            "nand2",
            "nor2",
            "or2",
            "and2b",
            "nor3",
            "inv",
            "a21oi",
            "or3",
            "or4",
            "mux2i",
            "xor2",
            "xnor2",
            "maj3",
            "a22o",
        ]
        pins = pc.tech()[2]
        for _ in range(75):
            n = rng.randint(3, 8)
            rows = []
            for i in range(n, n + 60):
                k = rng.choice(cells)
                args = [rng.randint(max(0, i - 14), i - 1) for _ in pins[pc.prefix + k + "_1"]]
                rows.append((k, args))
            passes = self.check(n, rows, [n + 59] + [rng.randrange(n + 60) for _ in range(12)])
            accepted += sum(r["accepted"] for r in passes)
        self.assertGreater(accepted, 10)
