"""Proof, STA replay and independent switches for timing-guided rewrites."""

from pathlib import Path
import tempfile
import unittest

import analysis90
import cutcheck
import techlib
import techmap
from test_techmap import logic_cell


CHAIN = "4 1 12\n11\n2 3\n6 6\n7 4\n8 8\n9 5\n10 10\n"
PAIR = "4 2 14\n9 13\n2 3\n6 6\n7 4\n8 8\n2 5\n10 10\n11 4\n12 12\n"


class WindowRewrite(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="window proof ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.db = self.root / "lib.db"
        self.image = self.root / "nand.txt"
        self.params = self.root / "timing.params"
        self.params.write_text("16 0.2 0.05 0 0.1 0.02 0 2 0 2 1e9 1e9 1e9\n")
        corners = {}
        for corner, delay in (("low", 0.1), ("high", 0.3)):
            path = self.root / (corner + ".lib")
            cells = logic_cell("Combine", ["A", "B"], "A & B", delay)
            cells += logic_cell("Reverse", ["A"], "A'", delay)
            path.write_text('library(g) {time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}")
            corners[corner] = [path]
        tech = techlib.load(corners)
        techlib.write_native(tech, self.db)
        self.logic = {name: (c.inputs, c.outputs) for name, c in tech.cells.items()}

    def run_search(self, variant="full"):
        rows = techmap.map_design(self.image, self.db, self.params, self.root / variant,
                                  steps=24, variant=variant)
        self.assertEqual(len(rows), 24)
        return rows

    def check_rewrite(self, operator):
        rows = self.run_search()
        row = next(r for r in rows if r["operator"] == operator and r["path"])
        parent = rows[row["parent_step"] - 1]
        self.assertEqual(parent["operator"], "cover")
        self.assertEqual(row["edits"], 1)
        self.assertEqual(row["attempt"], operator)
        reference = analysis90._nand(self.image)
        mapped = analysis90._verilog(Path(row["path"]), True, self.logic)
        self.assertEqual(cutcheck.prove(reference, mapped), row["cuts_checked"])
        # Pack all primary-input assignments independently of the cut verifier.
        count = 1 << len(reference.inputs)
        mask = (1 << count) - 1
        values = {name: sum(1 << j for j in range(count) if j & (1 << i))
                  for i, name in enumerate(reference.inputs)}
        self.assertEqual(reference.simulate(values, mask), mapped.simulate(values, mask))
        replay = techmap.retime(row["path"], self.db, self.params, self.root / "sta")
        self.assertEqual(row["area"], replay["area"])
        self.assertEqual(row["timing"]["corners"], replay["timing"]["corners"])
        for key in ("worst", "hold", "drc", "slack"):
            self.assertEqual(row[key], replay[key])
        ablated = self.run_search("no_" + operator)
        self.assertFalse(any(r["attempt"] == operator for r in ablated))
        self.assertFalse(any(r["operator"] == operator for r in ablated))
        self.assertEqual(min(r["area"] for r in ablated), parent["area"])
        self.assertEqual(min(r["worst"] for r in ablated), parent["worst"])
        return parent, row, mapped

    def test_chain_rebalanced_without_extra_area(self):
        # (((a & b) & c) & d) becomes a two-level tree.
        self.image.write_text(CHAIN)
        parent, row, impl = self.check_rewrite("critical")
        self.assertEqual(parent["area"], row["area"])
        self.assertAlmostEqual(parent["worst"], 0.9)
        self.assertAlmostEqual(row["worst"], 0.6)
        # A forged helper cannot acquire a reference identity from its slot.
        name = next(n for n in impl.gates if n.startswith("ls_aux_"))
        args, t = impl.gates[name]
        impl.gates[name] = (args, t ^ 1)
        self.assertIsNone(cutcheck.prove(analysis90._nand(self.image), impl))

    def test_two_negative_helpers_use_full_six_input_support(self):
        # NOR(NAND(a,b,c), NAND(d,e,f)) is true only on minterm 63.
        left = ((2, 4, 6), 0x7F)
        right = ((8, 10, 12), 0x7F)
        wires, truth = cutcheck._compose([left, right], 1)
        self.assertEqual(wires, [2, 4, 6, 8, 10, 12])
        self.assertEqual(truth, 1 << 63)
        with self.assertRaises(cutcheck.Inconclusive):
            cutcheck._compose([left, right, 14], 1)

    def test_critical_arrival_controls_order(self):
        self.image.write_text("3 1 9\n8\n2 3\n5 5\n6 4\n7 7\n")
        self.assertFalse(any(r["operator"] == "critical" for r in self.run_search()))
        with self.params.open("a") as f:
            f.write("x0 in_max 3\n")
        parent, row, impl = self.check_rewrite("critical")
        self.assertAlmostEqual(parent["worst"] - row["worst"], 0.3)
        # Late x0 bypasses the first gate after reordering.
        helper = next(n for n in impl.gates if n.startswith("ls_aux_"))
        self.assertEqual(set(impl.gates[helper][0]), {"x1", "x2"})

    def test_sharing_requires_both_root_proofs(self):
        # (a & b) & c and (a & d) & c now share a & c.
        self.image.write_text(PAIR)
        parent, row, impl = self.check_rewrite("sharing")
        self.assertEqual(parent["worst"], row["worst"])
        self.assertEqual(parent["area"], 9)
        self.assertEqual(row["area"], 6.75)
        self.assertEqual(row["cuts_checked"], 3)
        helper, = (n for n in impl.gates if n.startswith("ls_aux_"))
        roots = [n for n, (args, _) in impl.gates.items() if helper in args]
        self.assertEqual(len(roots), 2)
        for name in roots:
            args, t = impl.gates[name]
            impl.gates[name] = (args, t ^ 1)
            self.assertIsNone(cutcheck.prove(analysis90._nand(self.image), impl))
            impl.gates[name] = (args, t)


if __name__ == "__main__":
    unittest.main()
