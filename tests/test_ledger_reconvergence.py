"""Reject incorrect polarities and verify correlated counter inputs."""

from collections import Counter
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


if __package__:
    from . import ledger81 as ledger
else:
    import ledger81 as ledger

Graph = ledger.c.cone81.w.Graph


class Reconvergence(unittest.TestCase):
    def run_cell(self, g, target, gates, output):
        pins = ["i%d" % i for i in range(g.n)]
        head = ["module top(" + ", ".join([*pins, "y"]) + ");"]
        head += ["  input " + p + ";" for p in pins] + ["  output y;"]
        nodes = {0, 1, *(2 * (i + 1) for i in range(g.n))}
        for _, connections in gates:
            nodes.update(connections.values())
        name = ledger.wire
        text = [*head, *[f"  wire {name}{w};" for w in sorted(nodes)]]
        text += [f"  assign {name}{i} = 1'b{i};" for i in range(2)]
        text += [f"  assign {name}{2*i} = {p};" for i, p in enumerate(pins, 1)]
        for j, (kind, connections) in enumerate(gates):
            ports = ", ".join(f".{p}({name}{w})" for p, w in connections.items())
            text.append(f"  {ledger.prefix}{kind}_1 cell{j} ({ports});")
        text.extend([f"  assign y = {name}{output};", "endmodule"])
        with TemporaryDirectory() as tmp:
            src, dest = Path(tmp) / "reference.v", Path(tmp) / "net.v"
            ledger.c.cone81.w.write_native(src, head, pins, [("y", target)], g)
            dest.write_text("\n".join(text) + "\n")
            return ledger.verify_counter(src, dest, [])

    def oai(self, second=5, output=15):
        # D = (A | ~B | C) & E, output = ~D. An independent cut admits
        # (A,B,C,D)=(0,1,0,1), which is impossible on the source graph.
        g = Graph(4)
        z = g.join(g.join(3, 4), 7)
        d = g.join(z ^ 1, 8)
        return self.run_cell(g, d ^ 1, [
            ("inv", dict(A=4, Y=5)),
            ("or3", dict(A=2, B=5, C=6, X=13)),
            ("and2", dict(A=13, B=8, X=14)),
            ("o31ai", dict(A1=2, A2=second, A3=6, B1=14, Y=15)),
        ], output)

    def test_single_discrepancy(self):
        with patch.object(ledger, "_reconvergent", wraps=ledger._reconvergent) as check:
            stats = self.oai()
        self.assertEqual(check.call_count, 1)
        self.assertEqual(check.call_args.args[3:5], ((255,), (1279,)))
        self.assertEqual((stats["reconvergent_cells"], stats["reconvergent_rows"]), (1, 1))

    def test_wrong_phase_port_and_exhaustion(self):
        with self.assertRaisesRegex(ValueError, "incorrect mapped function"):
            self.oai(second=4)
        with self.assertRaisesRegex(ValueError, "PO connection"):
            self.oai(output=14)
        with patch.object(ledger, "_MAX_VISITS", 0), self.assertRaisesRegex(ValueError, "incorrect mapped function"):
            self.oai()

    def test_unchanged_independent_cut(self):
        g = Graph(2)
        with patch.object(ledger, "_reconvergent", side_effect=AssertionError):
            result = self.run_cell(g, g.join(2, 4), [("and2", dict(A=2, B=4, X=6))], 6)
        self.assertEqual(result, dict(assignments=4, single=1, logic_levels=1, outputs=1,
                                      mapped_cells=1, input_nodes=3, len_residual=1))

    def test_missing_cut_leaf_requires_proof_for_both_phases(self):
        # The source is (A & B) | (A & ~B). The mapped cell uses only A.
        g = Graph(2)
        y = g.join(g.join(2, 4) ^ 1, g.join(2, 5) ^ 1) ^ 1
        def verify(x):
            return self.run_cell(g, y, [("and2", dict(A=x, B=x, X=y))], y)
        result = verify(2)
        self.assertEqual(result["reconvergent_rows"], 2)
        self.assertGreater(result["reconvergent_splits"], 0)
        with self.assertRaisesRegex(ValueError, "input escapes cut"):
            verify(4)
        with patch.object(ledger, "_MAX_SPLITS", 0), self.assertRaisesRegex(ValueError, "input escapes cut"):
            verify(2)

    def test_multioutput_and_constants(self):
        g = Graph(2)
        carry = g.join(2, 4)
        leaves = [1, 2, carry >> 1]
        mask, cols = ledger.sk.vectors(len(leaves))
        a, b, z = cols
        # Replacing A&B by z and complementing both outputs must still
        # honor the original signed targets for every reachable row.
        target = (carry, carry ^ 1)
        truth = (z, z ^ mask)
        expected = (a & b, (a & b) ^ mask)
        self.assertTrue(ledger._reconvergent(g, leaves, target, truth, expected, Counter()))
        self.assertFalse(ledger._reconvergent(g, leaves, target, truth, (a & b, a), Counter()))
        self.assertFalse(ledger._impossible(g, [1, 2, 2], Counter()))
        self.assertTrue(ledger._impossible(g, [0], Counter()))

    def test_conflicts_against_exhaustive_oracle(self):
        rng = Random(316)
        for _ in range(40):
            g = Graph(5)
            for _ in range(36):
                g.join(*(rng.randrange(2, len(g.edges) * 2) for _ in range(2)))
            mask, columns = ledger.sk.vectors(g.n)
            words = [0, *columns]
            def read(v):
                return words[v >> 1] ^ (mask if v & 1 else 0)
            for left, right in g.edges[g.n + 1:]:
                words.append(read(left) & read(right))
            for _ in range(40):
                assumptions = [rng.randrange(len(g.edges) * 2) for _ in range(rng.randrange(1, 7))]
                possible = mask
                for lit in assumptions:
                    possible &= read(lit)
                self.assertEqual(ledger._impossible(g, assumptions, Counter()), possible == 0)


if __name__ == "__main__":
    unittest.main()
