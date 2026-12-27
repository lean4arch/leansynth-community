"""Connectivity, training, and tripwires for V87's learned graph representation."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
import numpy as np
import encoder87 as enc


def gate(kind, number, **pins):
    args = ", ".join(".%s(__leaneda_w%d)" % (p, w) for p, w in pins.items())
    return "  sky130_fd_sc_hd__%s_1 __leaneda_cell%d (%s);" % (kind, number, args)


class TestGraph(unittest.TestCase):
    def image(self, lines, output, rename=False):
        content = "\n".join(
            [
                "module top(a,b,y);",
                "  input a,b;",
                "  output y;",
                "  assign __leaneda_w2 = a;",
                "  assign __leaneda_w3 = b;",
                *lines,
                "  assign y = __leaneda_w%d;" % output,
                "endmodule",
            ]
        )
        if rename:
            content = content.replace("__leaneda_w", "__leaneda_w10").replace(" top(", " other(")
        with TemporaryDirectory() as tmp:
            p = Path(tmp) / "mapped.v"
            p.write_text(content)
            return enc.graph(p)

    def sample(self):
        gs = []
        for i, k in enumerate(("inv", "buf", "and2", "nand2", "xor2", "mux2", "maj3", "a21o")):
            lines = []
            for t in range(4):
                ins = {"A": (t + 3 if t else 2)}
                if i > 1:
                    ins["B"] = 3
                if i > 4:
                    ins["S" if i == 5 else "C"] = 2
                lines.append(gate(k, t, X=4 + t, **ins))
                gs.append(self.image(lines, t + 4))
        return np.stack(gs)

    def test_edges_and_numbering(self):
        lines = [
            gate("xor2", 1, X=4, A=2, B=3),
            gate("inv", 2, Y=5, A=4),
            gate("or2", 3, X=6, A=5, B=4),
        ]
        g = self.image(lines, 6)
        self.assertEqual(g.shape, enc.SHAPE)
        np.testing.assert_array_equal(self.image(lines[::-1], 6, True), g)
        a = g[:, enc.FEATURES :]
        self.assertEqual((a[16, 9], a[9, 0], a[9, 4], a[0, 4], a[4, 17]), (2, 1, 1, 1, 1))
        self.assertEqual(a.sum(), 6)
        changed = self.image(lines[:2] + [gate("or2", 3, X=6, A=5, B=2)], 6)
        self.assertFalse(np.array_equal(g, changed))

    def test_multioutput_and_duplicate_pin(self):
        lines = [gate("fa", 0, A=2, B=3, CIN=2, SUM=7, COUT=4), gate("xor2", 1, A=7, B=4, X=5)]
        a = self.image(lines, 5)[:, enc.FEATURES :]
        self.assertEqual(a[16, 13], 3)
        self.assertEqual(a[13, 8], 2)
        self.assertEqual(a[8, 17], 1)
        self.assertEqual(a.sum(), 6)

    def test_reject_invalid_dags(self):
        with self.assertRaisesRegex(ValueError, "loop"):
            self.image([gate("inv", 1, A=5, Y=4), gate("inv", 2, A=4, Y=5)], 5)
        with self.assertRaisesRegex(ValueError, "multiple gate drivers"):
            self.image([gate("inv", 1, A=2, Y=4), gate("inv", 2, A=3, Y=4)], 4)

    def test_gradient(self):
        # Directional finite differences for each of the four parameter tensors.
        rng = np.random.default_rng(34)
        batch = enc._inputs(self.sample()[::3])
        y = rng.normal(size=(len(batch[0]), 3))
        shapes = [
            (3 * enc.FEATURES, enc.HIDDEN),
            (3 * enc.HIDDEN, enc.EMBED_DIM),
            (enc.EMBED_DIM, 3),
            (3,),
        ]
        params = [rng.normal(scale=0.2, size=s) for s in shapes]
        _, grad = enc._lossgrad(batch, y, params)
        for i, p in enumerate(params):
            direction = rng.normal(size=p.shape)
            h = 1e-6
            params[i] = p + h * direction
            f1, _ = enc._lossgrad(batch, y, params)
            params[i] = p - h * direction
            f2, _ = enc._lossgrad(batch, y, params)
            params[i] = p
            self.assertAlmostEqual(
                float((direction * grad[i]).sum()), (f1 - f2) / (2 * h), places=7
            )

    def test_learning_and_holdout(self):
        G = self.sample()
        y = np.stack([np.tile(np.arange(4), 8), np.repeat(np.arange(8) % 2, 4)], axis=1)
        train = G[:-4]
        labels = y[:-4]
        labels = (labels - labels.mean(0)) / labels.std(0)
        model = enc.fit(train, labels, 87)
        self.assertLess(model["final_mse"], 0.20 * model["initial_mse"])
        self.assertEqual(model, enc.fit(train, labels, 87))
        frozen = json.loads(json.dumps(model, allow_nan=False))
        E = enc.encode(G, frozen)
        self.assertEqual(E.shape, (len(G), 8))
        np.testing.assert_allclose(E[-1:], enc.encode(G[-1:], frozen), atol=1e-13)
        self.assertEqual(model, frozen)
        # Keep all input attributes fixed and remove only message edges.
        disconnected = G.copy()
        disconnected[:, :, enc.FEATURES :] = 0
        self.assertGreater(np.linalg.norm(E - enc.encode(disconnected, model)), 0.1)
