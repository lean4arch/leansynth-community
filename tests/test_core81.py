"""Function-first tests. Build unrelated DAGs, evaluate the actual mapped pins."""

from pathlib import Path
from tempfile import TemporaryDirectory
import random
import unittest
import re
from pack75 import cell, pin, tech
from remap81 import remap
from polish80 import prepare
from resub80 import resub, vectors
from timing81 import timed_cells
import logic81
import cover81
import cone81
import window80
import split81
import algebra81
from test_cone81 import evaluate as simulate


def evaluate(f, x):
    _, expr, pins, _, outs, table = tech()
    mask = (1 << (1 << len(x))) - 1
    known = {0: 0, 1: mask}
    pending = []
    po = {}
    for l in f.read_text().splitlines():
        c = cell.match(l)
        if c:
            d = dict((k, int(v)) for k, v in pin.findall(c[2]))
            k = c[1]
            pending.append((d[outs[k]], k, tuple(d[p] for p in pins[k])))
        elif m := re.search(r"assign __leaneda_w(\d+) = x(\d+);", l):
            known[int(m[1])] = x[int(m[2])]
        elif m := re.search(r"assign y(\d+) = __leaneda_w(\d+);", l):
            po[int(m[1])] = int(m[2])
    while pending:
        prev = len(pending)
        rest = []
        for z, k, a in pending:
            if all(v in known for v in a):
                known[z] = table(expr[k], [known[v] for v in a]) & mask
            else:
                rest.append((z, k, a))
        assert len(rest) < prev
        pending = rest
    return [known[po[i]] for i in range(len(po))]


class Generic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        prepare()

    def test_pin_classes(self):
        types, prices, *_ = timed_cells(0.1, 0.02)
        for g, p in zip(types, prices):
            n, area, delay, truth, *arcs = map(int, p.split())
            self.assertEqual(len(arcs), 3 * n, g)
            self.assertGreater(min(arcs), 0)
        self.assertTrue(any(len(set(p.split()[4:])) > 1 for p in prices))

        self.assertIn(6, {int(p.split()[0]) for p in prices})

    def test_mapped_dags(self):
        rng = random.Random(391)
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            raw = d / "nand.txt"
            for case in range(40):
                n = rng.randint(3, 8)
                x = vectors(n)
                mask = (1 << (1 << n)) - 1
                values = [0, mask, *x]
                pairs = []
                for _ in range(rng.randrange(32, 75)):
                    i, j = rng.choices(range(2, len(values)), k=2)
                    pairs.append((i, j))
                    values.append(mask ^ (values[i] & values[j]))
                q = [n + 2] + rng.sample(range(n + 2, len(values)), 5)
                raw.write_text(
                    f"{n} {len(q)} {len(values)}\n"
                    + " ".join(map(str, q))
                    + "\n"
                    + "".join(f"{a} {b}\n" for a, b in pairs)
                )
                net = d / "net.v"
                rec = remap(
                    raw,
                    net,
                    -rng.choice([600, 1600, 9000]),
                    14,
                    12,
                    7,
                    case % 4,
                    policy=(case // 4) % 4,
                )
                self.assertTrue(rec["rounds"][0].startswith("pareto "))
                self.assertEqual(evaluate(net, x), [values[i] for i in q])
                ghead, ins, outputs, graph = cone81.parse(raw)
                expect = simulate(graph, outputs, list(range(1 << n)))
                for make in (logic81.candidates, cover81.candidates, algebra81.candidates):
                    for new, outs, meta in make(graph, outputs):
                        self.assertEqual(simulate(new, outs, list(range(1 << n))), expect)
                stats = resub(net, d / "after", 0.02)
                if stats["changes"]:
                    self.assertEqual(evaluate(d / "after/net.v", x), [values[i] for i in q])

    def test_spines(self):
        rng = random.Random(950)
        splits = 0
        for i in range(90):
            n = rng.randint(4, 9)
            g = window80.Graph(n)
            z = 2
            outputs = []
            for j in range(66):
                x, y = (rng.randrange(2, 2 * n + 2) for _ in range(2))
                if j % 4 == 0:
                    z = g.mux(x, z ^ rng.randrange(2), y)
                else:
                    z = g.join(x, z ^ rng.randrange(2))
                if j % 19 == 0:
                    outputs.append(("tap" + str(j), z ^ 1))
            outputs.append(("end", z))
            t, o, stats = split81.rewrite(g, outputs, span=7, barrier=4)
            splits += stats.get("pivots", 0)
            self.assertEqual(simulate(g, outputs, range(1 << n)), simulate(t, o, range(1 << n)))
        self.assertGreater(splits, 100)

    def test_wide_complements(self):
        # Six distinct variables, complemented edge and a shared side output.
        g = window80.Graph(6)
        a, b, c = [g.join(k, k + 2) for k in (2, 6, 10)]
        z = g.join(g.join(a ^ 1, b ^ 1), c ^ 1)
        outs = [("y0", z), ("y1", z ^ 1), ("y2", a)]
        with TemporaryDirectory() as td:
            d = Path(td)
            inputs = ["x" + str(i) for i in range(6)]
            head = (
                ["module top(" + ",".join(inputs + ["y0", "y1", "y2"]) + ");"]
                + ["  input " + k + ";" for k in inputs]
                + ["  output " + k + ";" for k, q in outs]
            )
            window80.write_native(d / "reference_nand.v", head, inputs, outs, g)
            for k in range(4):
                remap(d / "reference_nand.v", d / "net.v", -10000, 30, 14, 7, 0, policy=k)
                self.assertEqual(
                    evaluate(d / "net.v", vectors(6)), [x for _, x in simulate(g, outs, range(64))]
                )
