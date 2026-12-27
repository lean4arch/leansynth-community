"""Truth-table, timing and generation checks for the native mapper."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import analysis90
import cutcheck
import techmap
import techlib
if __package__:
    from .test_techmap import logic_cell
else:
    from test_techmap import logic_cell


class Refinement(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(prefix="mapped_refine_")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.db = self.root / "cells.db"
        self.params = self.root / "params"
        self.params.write_text("16 .2 .05 0 .1 .02 0 2 0 2 1e9 1e9 1e9\n")
        if "TECHMAP_BIN" in os.environ:
            p = patch.object(techmap, "BIN", Path(os.environ["TECHMAP_BIN"]).resolve())
            p.start()
            self.addCleanup(p.stop)

    def library(self, kind="normal"):
        paths = {}
        for name, delay in [("c0", 0.1), ("c1", 0.03), ("c2", 0.075), ("c3", 0.065)]:
            cells = "" if kind == "plain" else logic_cell("TT", ["A", "B"], "!(A&B)", delay)
            if kind != "ties":
                cells += logic_cell("MM", ["A", "B"], "A&B", 2 * delay)
                cells += logic_cell("HH", ["A", "B"], "A&B", 2 * delay).replace(
                    "area:2.25", "area:3.00")
                cells += logic_cell("FF", ["I"], "I", delay).replace("area:2.25", "area:1.0")
            path = self.root / f"{name}.lib"
            path.write_text('library(test) {time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}")
            paths[name] = [path]
        lib = techlib.load(paths)
        techlib.write_native(lib, self.db)
        self.logic = {name: (c.inputs, c.outputs) for name, c in lib.cells.items()}

    def check_winners(self, ref, rows):
        width = 1 << len(ref.inputs)
        mask = (1 << width) - 1
        values = {src: sum(1 << word for word in range(width) if word & (1 << i))
                  for i, src in enumerate(ref.inputs)}
        winners = []
        for index, r in enumerate(rows):
            if r["parent_step"]:
                self.assertLessEqual(r["parent_step"], index)
                self.assertEqual(rows[r["parent_step"] - 1]["edit_depth"] + 1, r["edit_depth"])
            if not r["path"]:
                continue
            graph = analysis90._verilog(Path(r["path"]), True, self.logic)
            self.assertEqual(ref.interface, graph.interface)
            self.assertEqual(ref.simulate(values, mask), graph.simulate(values, mask))
            check = techmap.retime(r["path"], self.db, self.params, self.root)
            for attr in ("worst", "drc", "slack", "hold", "area"):
                self.assertAlmostEqual(check[attr], r[attr], places=9)
            winners.append((r, graph))
        self.assertTrue(winners)
        return winners

    def test_pad_logic_and_constraints(self):
        source = self.root / "nand.txt"
        source.write_text("2 4 4\n2 3 2 1\n")
        self.params.write_text(self.params.read_text() + "y1 out_min .1\ny2 out_min .025\n")
        for kind, pads in (("normal", 3), ("ties", 4)):
            self.library(kind)
            rows = techmap.map_design(source, self.db, self.params, self.root / "cover", 12)
            ref = analysis90._nand(source)
            for row, graph in self.check_winners(ref, rows):
                self.assertEqual(row["hold_pads"], pads)
                self.assertGreaterEqual(row["hold"], 0)
                self.assertEqual(cutcheck.prove(ref, graph), row["cuts_checked"])
                wire = next(k for k in graph.gates if k.startswith("ls_pad_"))
                pins, _ = graph.gates[wire]
                graph.gates[wire] = (pins, 0)
                self.assertIsNone(cutcheck.prove(ref, graph))

    def test_too_tight_unchanged(self):
        self.library()
        self.params.write_text("4.21 .2 .05 0 .1 .02 0 2 0 2 1e9 1e9 1e9\n")
        source = self.root / "nand.txt"
        source.write_text("1 1 3\n2\n")
        row, = techmap.map_design(source, self.db, self.params, self.root / "map", 1)
        self.assertEqual(row["hold_pads"], 0)
        self.assertAlmostEqual(row["hold"], -.05)
        self.assertGreaterEqual(row["slack"], 0)
        self.check_winners(analysis90._nand(source), [row])

    def seed(self):
        self.library()
        source = self.root / "seed.v"
        lines = ["module top(a,b,c,d,e,f,w,x,y,z);"]
        lines.extend(f"input {v};" for v in "abcdef")
        lines.extend(f"output {v};" for v in "wxyz")
        for j, (a, b) in enumerate([("a", "b"), ("h0", "c"), ("h1", "d"),
                                   ("a", "e"), ("h3", "d"), ("a", "f"), ("h5", "d")]):
            lines.append(f"wire h{j};")
            lines.append(f"HH g{j} (.A({a}), .B({b}), .RESULT(h{j}));")
        lines.extend(["assign w = h2;", "assign x = h4;", "assign y = h6;",
                      "assign z = f;", "endmodule"])
        source.write_text("\n".join(lines) + "\n")
        return source

    def refine(self, source, variant="full", steps=6):
        return techmap._run(source, self.db, self.params, self.root / "refine", steps,
                            variant, 0, False, refine=True)

    def test_inherit_refine_and_ablations(self):
        source = self.seed()
        ref = analysis90._verilog(source, True, self.logic)
        raw = techmap.retime(source, self.db, self.params, self.root)
        self.assertLess(raw["hold"], 0)
        rows = self.refine(source)
        self.assertEqual(len(rows), 6)
        self.assertEqual(rows[0]["hold_pads"], 2)
        self.assertGreaterEqual(rows[0]["hold"], 0)
        self.assertGreaterEqual(max(v["edit_depth"] for v in rows), 2)
        self.assertEqual(rows[1]["operator"], "recovery")
        self.assertLess(rows[1]["area"], rows[0]["area"])
        self.check_winners(ref, rows)
        for variant in ("no_critical", "no_recovery", "no_compete", "no_sharing"):
            subset = self.refine(source, variant)
            self.assertNotIn(variant[3:], [r["operator"] for r in subset])
            self.check_winners(ref, subset)
        for n in (1, 2, 3):
            short = self.refine(source, steps=n)
            self.assertEqual(len(short), n)
            for a, b in zip(short, rows):
                for key in ("area", "worst", "hold", "parent_step", "operator", "edits", "edit_depth"):
                    self.assertEqual(a[key], b[key])
            self.check_winners(ref, short)


    def test_imported_literal_hints_are_rechecked(self):
        self.library("plain")
        reference = self.root / "nand.txt"
        # A dead first AND makes the graph's literal IDs differ from the
        # three consecutive mapped wire slots. The names are hints only.
        reference.write_text("4 1 13\n12\n2 5\n2 3\n7 7\n8 4\n9 9\n10 5\n11 11\n")
        source = self.root / "imported.v"
        source.write_text(
            "module top(x0,x1,x2,x3,y0);\ninput x0;\ninput x1;\ninput x2;\ninput x3;\noutput y0;\n"
            "wire ls_n12;\nwire ls_n14;\nwire ls_n16;\n"
            "HH g1 (.A(x0), .B(x1), .RESULT(ls_n12));\n"
            "HH g2 (.A(ls_n12), .B(x2), .RESULT(ls_n14));\n"
            "HH g3 (.A(ls_n14), .B(x3), .RESULT(ls_n16));\n"
            "assign y0 = ls_n16;\nendmodule\n")
        ref = analysis90._nand(reference)
        for n in (1, 2, 4):
            for row, graph in self.check_winners(ref, self.refine(source, steps=n)):
                self.assertEqual(cutcheck.prove(ref, graph), row["cuts_checked"])
        source.write_text(source.read_text().replace("ls_n12", "ls_n20"))
        (_, bad), = self.check_winners(ref, self.refine(source, steps=1))
        self.assertIsNone(cutcheck.prove(ref, bad))

    def test_alias_constant_and_reserved_namespace(self):
        self.library("plain")
        source = self.root / "aliases.v"
        head = "module top(ls_n12,y,z);\ninput ls_n12;\noutput y;\noutput z;\n"
        for graph, value in (
            ("", "1'b0"),
            ("", "ls_n12"),
            ("wire ls_n6;\nFF g (.I(ls_n12), .RESULT(ls_n6));\n", "ls_n6"),
        ):
            source.write_text(head + graph + f"assign y = {value};\nassign z = 1'b1;\nendmodule\n")
            ref = analysis90._verilog(source, True, self.logic)
            rows = self.refine(source)
            self.check_winners(ref, rows)
            emitted = Path(next(r["path"] for r in rows if r["path"])).read_text()
            self.assertNotIn("wire ls_n", emitted)
            if not graph:
                rows = techmap.map_design(source, self.db, self.params, self.root / "raw", 1)
                self.check_winners(ref, rows)

    def test_bad_import_rejected(self):
        source = self.seed()
        source.write_text(source.read_text().replace(".RESULT(h3)", ".OTHER(h3)"))
        with self.assertRaisesRegex(ValueError, "unknown mapped output"):
            self.refine(source)


if __name__ == "__main__":
    unittest.main()
