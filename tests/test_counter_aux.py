"""Check ordinary and repacked fanout branches against an independent AND cone."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

if __package__:
    from .test_ledger81 import checker, write
else:
    from test_ledger81 import checker, write


class CounterAux(unittest.TestCase):
    def verify(self, gates, output=8):
        # The original graph has three inputs and a single AND. Wires 8/9
        # represent its opposite phases. Extra wires start at 10.
        with TemporaryDirectory() as tmp:
            src, dest = Path(tmp) / "ref.v", Path(tmp) / "net.v"
            head, inputs, ports = write(dest, 3, [2, 4, 6], [output], gates)
            graph = checker.c.cone81.w.Graph(3)
            checker.c.cone81.w.write_native(src, head, inputs, [(ports[0], graph.join(2, 4))], graph)
            return checker.verify_counter(src, dest, [])

    def test_ordinary_buffer_preserves_ledger(self):
        with patch.object(checker, "_auxiliary_label", side_effect=AssertionError):
            result = self.verify([("and2", dict(A=2, B=4, X=8)), ("buf", dict(A=8, X=11))], 11)
        self.assertEqual(result, dict(single=1, assignments=4, buffers=1, logic_levels=1,
                                      outputs=1, mapped_cells=2, input_nodes=4, len_residual=1))

    def test_repacked_inversion_and_composite(self):
        # The wire number never chooses polarity, even when two consecutive
        # auxiliary wires are driven by the same gate function.
        for extra in (10, 11):
            with self.subTest(extra=extra):
                result = self.verify([("nand2", dict(A=2, B=4, Y=extra)),
                                      ("inv", dict(A=extra, Y=8))])
                self.assertEqual(result["assignments"], 6)
                result = self.verify([("nand2", dict(A=2, B=4, Y=9)),
                                      ("inv", dict(A=9, Y=extra))], extra)
                self.assertEqual(result["assignments"], 6)

    def test_forged_polarity_input_and_output(self):
        with self.assertRaisesRegex(ValueError, "incorrect mapped function"):
            self.verify([("and2", dict(A=2, B=4, X=10)), ("inv", dict(A=10, Y=8))])
        with self.assertRaisesRegex(ValueError, "unresolved auxiliary literal"):
            self.verify([("nand2", dict(A=2, B=6, Y=10)), ("inv", dict(A=10, Y=8))])
        with self.assertRaisesRegex(ValueError, "PO connection"):
            self.verify([("nand2", dict(A=2, B=4, Y=11))], 11)


if __name__ == "__main__":
    unittest.main()
