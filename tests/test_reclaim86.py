"""Standalone area-recovery checks on native synthetic mapped circuits."""

from pathlib import Path
from tempfile import TemporaryDirectory
import random
import unittest
from pack75 import prefix, wire, tech
from phasecut81 import columns
from reclaim86 import Cover, Recover, run


def emit(path, gates, outputs):
    _, _, pins, _, out, _ = tech()
    body = [
        "module top(a,b,c,y);",
        "  input a;",
        "  input b;",
        "  input c;",
        f"  output [{len(outputs)-1}:0] y;",
    ]
    body += [f"  wire {wire}{i};" for i in range(2, len(gates) + 5)]
    body += [f"  assign {wire}{i} = {x};" for i, x in enumerate("abc", 2)]
    for i, (name, q) in enumerate(gates, 5):
        k = prefix + name
        signals = [(out[k], i), *zip(pins[k], q)]
        conns = ", ".join(f".{p}({wire}{x})" for p, x in signals)
        body.append(f"  {k} u{i} ({conns});")
    body.extend(f"  assign y[{i}] = {wire}{z};" for i, z in enumerate(outputs))
    path.write_text("\n".join([*body, "endmodule", ""]))


def truth(g, outputs):
    mask, cols = columns(3)
    values = dict(zip((2, 3, 4), cols))
    for z in g.inspect():
        k, args = g.nodes[z]
        values[z] = g.table(g.expr[k], [values[x] for x in args]) & mask
    return [values[x] for x in outputs]


class Recovery(unittest.TestCase):
    def test_area(self):
        for gates, outputs, label in [
            ([("nand2_8", (2, 3))], [5], "downsize"),
            ([("buf_1", (2,)), ("nand2_1", (5, 3)), ("nand2_1", (4, 5))], [6, 7], "bypass"),
            ([("nand2_1", (2, 3)), ("inv_1", (5,))], [6], "collapse"),
            ([("nand2_1", (2, 3)), ("inv_1", (4,))], [5], "unused"),
        ]:
            with self.subTest(label=label), TemporaryDirectory() as td:
                root = Path(td)
                src = root / "old.v"
                emit(src, gates, outputs)
                old = Cover(src)
                result = run(src, root / "new", 0.02, 15)
                row = result["ReclaimFixed"]
                self.assertGreater(row["stats"].get(label, 0), 0)
                new = Cover(root / "new" / "ReclaimFixed" / "net.v")
                self.assertLess(new.cost(), old.cost())
                self.assertEqual(truth(old, outputs), truth(new, outputs))
                self.assertLessEqual(row["estimated"][2], 15000)
                self.assertEqual(row["estimated"][:2], (0, 0))

    def test_tapped_and_rollback(self):
        with TemporaryDirectory() as td:
            src = Path(td) / "old.v"
            emit(src, [("nand2_8", (2, 3)), ("inv_1", (5,)), ("buf_1", (6,))], [5, 6, 7])
            graph = Cover(src)
            baseline = Recover(graph, 0.02, {})
            old = baseline.score, graph.nodes.copy(), [dict(z) for z in baseline.state]
            baseline.optimize_fixed(1)
            self.assertGreater(baseline.stats["rollback"], 0)
            self.assertEqual(old, (baseline.score, graph.nodes, baseline.state))
            self.assertTrue({5, 6, 7} <= graph.nodes.keys())

    def test_random(self):
        rng = random.Random(15)
        count = 0
        for _ in range(20):
            gates = []
            for i in range(5, 45):
                k = rng.choice(("nand2_1", "nand2_8", "and2_1", "buf_4", "inv_8", "inv_1"))
                x = tuple(rng.randrange(2, i) for _ in tech()[2][prefix + k])
                gates.append((k, x))
            outputs = list(range(40, 45))
            with TemporaryDirectory() as td:
                root = Path(td)
                src = root / "old.v"
                emit(src, gates, outputs)
                old = Cover(src)
                result = run(src, root / "new", 0.02, 20)
                for label, row in result.items():
                    new = Cover(root / "new" / label / "net.v")
                    self.assertEqual(truth(old, outputs), truth(new, outputs))
                    self.assertLess(new.cost(), old.cost())
                    self.assertLessEqual(row["estimated"][2], 20000)
                    count += 1
        self.assertGreater(count, 5)
