"""Library and netlist renaming invariance for the portable online graph model."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import numpy as np

from encoder87 import SHAPE, FEATURES
import techlib
from transfer_graph import Calibrator, _family


def cell(name, inputs, outputs, load):
    view = techlib.View({pin: 0.001 for pin in inputs}, {pin: load for pin in outputs}, {}, {}, ())
    return techlib.Cell(name, 1.0, tuple(inputs), outputs, {"view": view})


def tech(renamed=False):
    if renamed:
        cells = [
            cell("untyped", ["z"], {"a": 1}, 0.002),
            cell("other", ["z"], {"a": 1}, 0.008),
            cell("xor_fake", ["sum", "p", "q"], {"i": 232, "j": 150}, 0.012),
            cell("flip", ["x", "y"], {"out": 6}, 0.006),
        ]
    else:
        cells = [
            cell("unit9", ["D"], {"Q": 1}, 0.02),
            cell("unit1", ["D"], {"Q": 1}, 0.08),
            cell("compound", ["A", "B", "C"], {"F": 150, "Z": 232}, 0.12),
            cell("gate", ["A", "X"], {"B": 6}, 0.06),
        ]
    return techlib.Technology(("view",), {c.name: c for c in cells}, "", {}, {})


class Transfer(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def net(self, name, text):
        p = self.root / name
        p.write_text(text, encoding="ascii")
        return p

    def image(self, renamed=False, strong=False):
        if renamed:
            physical = "other" if strong else "untyped"
            return self.net(
                "new" + str(strong) + ".v",
                f"""module test(port,y);
input [1:0] port;
output y;
wire alpha;
wire beta;
wire gamma;
{physical} stage (.a(y),.z(gamma));
flip u (.out(gamma),.y(alpha),.x(beta));
xor_fake w (.sum(port[1]),.q(port[0]),.p(port[0]),.j(beta),.i(alpha));
endmodule
""",
            )
        physical = "unit1" if strong else "unit9"
        return self.net(
            "old" + str(strong) + ".v",
            f"""module top(x,output_bit);
input [1:0] x;
output output_bit;
wire sum;
wire carry;
wire value;
wire tmp;
compound c (.A(x[0]),.B(x[0]),.C(x[1]),.F(sum),.Z(carry));
gate g (.A(sum),.X(carry),.B(value));
{physical} h (.D(value),.Q(tmp));
assign output_bit = tmp;
endmodule
""",
        )

    def test_renaming_preserves_connectivity_and_feedback(self):
        old, new = Calibrator(tech()), Calibrator(tech(True))
        refs = [self.image(strong=v) for v in (False, True)]
        renamed = [self.image(True, v) for v in (False, True)]
        for a, b, reward in zip(refs, renamed, (-0.9, 0.9)):
            x = old.graph(a)
            np.testing.assert_array_equal(x, new.graph(b))
            self.assertEqual(x.shape, SHAPE)
            self.assertFalse(x.flags.writeable)
            edges = x[:, FEATURES:]
            self.assertEqual((edges[16, 13], edges[13, 8], edges[8, 0], edges[0, 17]), (3, 2, 1, 1))
            old.observe(a, reward)
            new.observe(b, reward)
        self.assertEqual(old.graph(refs[0])[0, 13] * 4, old.graph(refs[1])[0, 13])
        original = [old.predict(p) for p in refs]
        self.assertLess(original[0], original[1])
        self.assertTrue(all(-1 <= x <= 1 for x in original))
        np.testing.assert_allclose(original, [new.predict(p) for p in renamed], atol=1e-9)

    def test_feedback_is_run_local_and_cache_tracks_content(self):
        model = Calibrator(tech())
        other = Calibrator(tech())
        path = self.image()
        self.assertEqual(model.predict(path), 0)
        model.observe(path, -2)
        self.assertLess(model.predict(path), 0)
        self.assertEqual(other.predict(path), 0)
        with self.assertRaisesRegex(ValueError, "finite"):
            model.observe(path, float("nan"))
        before = model.graph(path)
        path.write_bytes(self.image(strong=True).read_bytes())
        self.assertFalse(np.array_equal(before, model.graph(path)))
        for _ in range(36):
            model.observe(path, 1.0)
        self.assertGreater(model.predict(path), 0)

    def test_truth_assignment_and_pin_permutations(self):
        examples = [
            (1, (1,)),
            (1, (2,)),
            (2, (8,)),
            (2, (7,)),
            (2, (9,)),
            (3, (0xCA,)),
            (3, (232,)),
            (3, (0xE0,)),
        ]
        for k, (n, words) in enumerate(examples):
            for j in range(n):
                swapped = tuple(techlib._swap(v, n, 0, j) for v in words)
                self.assertEqual(_family(n, swapped), k)
        self.assertEqual(_family(2, (6, 8)), 6)
        self.assertEqual(_family(3, (232, 150)), 6)

    def test_invalid_graphs_are_detected(self):
        model = Calibrator(tech())
        for body in [
            "other z (.D(a),.Q(y));",
            "unit9 z (.D(a),.missing(y));",
            "unit9 z (.D(y),.Q(y));",
            "unit9 z (.D(missing),.Q(y));",
            "unit9 z (.D(a),.Q(y));\nassign y = a;",
            "assign y = x;\nassign x = y;",
        ]:
            path = self.net(
                "invalid.v", f"module t(a,y);\ninput a;\noutput y;\n{body}\nendmodule\n"
            )
            with self.assertRaises(ValueError):
                model.graph(path)


if __name__ == "__main__":
    unittest.main()
