"""Exercise both V85 mapping switches and check serialized outputs exhaustively.

Run in a prepared installation after compiling bin/phase84 and bin/phase85.
The generated DAGs have no dependency on the evaluation suite.
"""

import random
import re
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from pack75 import tech, cell, pin, wire
from wide85 import run


def random_dag(root, seed):
    rng = random.Random(seed)
    bits = 7
    values = [0, ~0] + [sum(1 << i for i in range(1 << bits) if (i >> j) & 1) for j in range(bits)]
    edges = []
    for i in range(600):
        a = rng.randrange(2, len(values))
        b = rng.randrange(2, len(values)) if i % 3 else bits + 2
        if i == 0:
            b = 4
        edges.append(f"{a} {b}")
        values.append(~(values[a] & values[b]))
    outputs = list(range(len(values) - 180, len(values)))
    target = root / "nand.txt"
    lines = [f"{bits} {len(outputs)} {len(values)}", " ".join(map(str, outputs)), *edges]
    target.write_text("\n".join(lines) + "\n")
    return target, values[2 : 2 + bits], [values[x] for x in outputs]


def simulate(path, inputs):
    _, expr, pins, _, out, evaluate = tech()
    nets = {0: 0, 1: ~0}
    outputs, todo = {}, {}
    for line in path.read_text().splitlines():
        src = re.fullmatch(r"\s*assign " + wire + r"(\d+) = x(\d+);", line)
        dst = re.fullmatch(r"\s*assign y(\d+) = " + wire + r"(\d+);", line)
        gate = cell.match(line)
        if src:
            nets[int(src[1])] = inputs[int(src[2])]
        elif dst:
            outputs[int(dst[1])] = int(dst[2])
        elif gate:
            k = gate[1]
            mapping = {p: int(x) for p, x in pin.findall(gate[2])}
            z = mapping[out[k]]
            assert z not in todo and z not in nets
            todo[z] = k, [mapping[p] for p in pins[k]]
    while todo:
        count = len(todo)
        for z, (k, args) in list(todo.items()):
            if all(x in nets for x in args):
                nets[z] = evaluate(expr[k], [nets[x] for x in args])
                del todo[z]
        if len(todo) == count:
            raise ValueError("cyclic or incomplete netlist")
    return [nets[outputs[i]] for i in range(len(outputs))]


class ProfileTest(unittest.TestCase):
    def test_profiles_trees_and_clone(self):
        config = dict(load=0.02, input_slew=0.1, in_max=2, out_max=2, setup=0.2)
        periods = [8.0, 12.0, 16.0, 20.0, 32.0, 64.0]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            seen = 0
            for seed in (2, 3):
                src, inputs, expect = random_dag(root, seed)
                for states, fanout in ((True, True), (False, True), (True, False), (False, False)):
                    folder = root / f"case_{seed}_{states}_{fanout}"
                    data = run(src, folder, config, periods, states, fanout)
                    self.assertEqual(len(data), int(states or fanout))
                    for tag, info in data.items():
                        self.assertEqual(simulate(folder / tag / "net.v", inputs), expect)
                        raw = info["raw"]
                        if states:
                            self.assertTrue(any("backptr" in line for line in raw["rounds"]))
                        if fanout:
                            self.assertGreater(raw["fanout85"]["buffers"], 0)
                            seen += raw["fanout85"]["clones"]
            self.assertGreater(seen, 0)
