"""Portable mapper tests using synthetic, non-vendor Liberty fixtures."""

from pathlib import Path
import hashlib
import os
import random
import tempfile
import unittest

import analysis90
import cutcheck
import techflow
import techlib
import techmap


def logic_cell(name, inputs, function, delay):
    pins = "".join(f"pin ({p}) {{direction:input; capacitance:0.002;}}" for p in inputs)
    arcs = "".join(
        f'timing () {{ related_pin : "{p}"; '
        f'cell_rise(scalar) {{ values("{delay}"); }} '
        f'cell_fall(scalar) {{ values("{delay}"); }} '
        'rise_transition(scalar) { values("0.04"); } '
        'fall_transition(scalar) { values("0.04"); } }'
        for p in inputs
    )
    return (
        f"cell ({name}) {{area:2.25; {pins} "
        f'pin (RESULT) {{ direction:output; function:"{function}"; '
        f'max_capacitance:0.03; max_fanout:8; {arcs} }} }}'
    )


class NeutralMapper(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="cut map ")
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)
        self.params = self.base / "timing.params"
        self.params.write_text("16 0.2 0.05 0 0.1 0.02 0 2 0 2 1e9 1e9 1e9\n")
        self.image = self.base / "nand.txt"
        self.image.write_text("2 1 5\n4\n2 3\n")
        self.db = self.base / "normalized.db"

    def library(self, corners=None, nand_only=False):
        paths = {}
        for name, delay in (corners or {"nominal": 0.3}).items():
            cells = logic_cell("REV", ["U", "V"], "!(U & V)", delay)
            if not nand_only:
                cells += logic_cell("Negative", ["I"], "I'", delay)
                cells += logic_cell("Difference", ["LEFT", "RIGHT"], "LEFT ^ RIGHT", delay)
            path = self.base / f"{name}.lib"
            path.write_text('library(g) {time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}")
            paths[name] = [path]
        tech = techlib.load(paths)
        techlib.write_native(tech, self.db)
        self.logic = {name: (c.inputs, c.outputs) for name, c in tech.cells.items()}

    def test_equal_area_cells_follow_physical_data_under_renaming(self):
        traces = []
        for i, names in enumerate((("a", "z"), ("z", "a"))):
            cells = [logic_cell(name, ["U", "V"], "!(U & V)", d)
                     for name, d in zip(names, (0.21, 0.37))]
            lib = self.base / f"tied{i}.lib"
            lib.write_text('library(g) {time_unit:"1ns"; capacitive_load_unit(1,pf);'
                           + "".join(cells) + "}")
            tech = techlib.load({"nominal": [lib]})
            techlib.write_native(tech, self.db)
            rows = techmap.map_design(self.image, self.db, self.params, self.base / f"map{i}", 12)
            traces.append([(r["area"], r["worst"], r["hold"], r["drc"]) for r in rows])
        self.assertEqual(traces[0], traces[1])

    def run_map(self, **options):
        return techmap.map_design(self.image, self.db, self.params, self.base / "mapped", **options)

    def equivalent(self, row):
        source = analysis90._nand(self.image) if self.image.suffix == ".txt" else (
            analysis90._verilog(self.image, False))
        impl = analysis90._verilog(Path(row["path"]), True, self.logic)
        count = 1 << len(source.inputs)
        mask = (1 << count) - 1
        assignments = {
            name: sum(1 << k for k in range(count) if k & (1 << i))
            for i, name in enumerate(source.inputs)
        }
        self.assertEqual(source.interface, impl.interface)
        self.assertEqual(source.simulate(assignments, mask), impl.simulate(assignments, mask))
        self.assertEqual(hashlib.sha256(Path(row["path"]).read_bytes()).hexdigest(), row["sha256"])

    def test_single_corner_port_constraints(self):
        self.library()
        with self.params.open("a") as f:
            f.write("x1 in_max 3.0\ny0 out_max 2.5\ny0 load 0.04\n")
        result = self.run_map(steps=1)[0]
        self.equivalent(result)
        self.assertEqual(result["area"], 2.25)
        self.assertEqual(result["drc"], 1)
        self.assertAlmostEqual(result["slack"], 16 - 0.2 - 3 - 2.5 - 0.3)
        self.assertAlmostEqual(result["hold"], 0.25)
        self.assertEqual(result["timing"]["critical_path"][0]["instance"], "x1")
        self.assertEqual(result["timing"]["endpoint"], "y0")
        self.assertEqual(result["cuts_checked"], 1)

    def test_four_corners_replay_and_overrides(self):
        corners = {"nom": 0.3, "max_rc": 0.73, "min_rc": 0.02, "hot": 0.6}
        self.library(corners)
        result = self.run_map(steps=4)[0]
        timing = result["timing"]
        self.assertEqual([c["corner"] for c in timing["corners"]], list(corners))
        self.assertEqual(timing["critical_corner"], "max_rc")
        self.assertEqual(timing["hold_corner"], "min_rc")
        self.assertAlmostEqual(result["worst"], 0.73)
        self.assertAlmostEqual(result["hold"], -0.03)
        measured = techmap.retime(result["path"], self.db, self.params, self.base)
        for key in ("slack", "hold", "worst", "area", "sha256", "drc"):
            self.assertEqual(result[key], measured[key])
        self.params.write_text(self.params.read_text().replace("16 ", "10 ", 1))
        retimed = techmap.retime(result["path"], self.db, self.params, self.base)
        self.assertAlmostEqual(retimed["slack"], result["slack"] - 6)
        self.assertAlmostEqual(retimed["worst"], result["worst"])

    def test_inversion_with_tied_pins(self):
        self.library(nand_only=True)
        self.image.write_text("2 3 6\n4 5 1\n2 2\n3 4\n")
        for r in self.run_map(steps=6):
            if r["path"]:
                self.equivalent(r)
                self.assertIn(".V(x0)", Path(r["path"]).read_text())

    def test_bus_aliases_and_constants(self):
        self.library()
        self.image = self.base / "reference_nand.v"
        self.image.write_text(
            "module Demo(a, r);\ninput [1:0] a;\noutput [2:0] r;\n"
            "wire w;\nassign w = ~(a[1] & a[0]);\n"
            "assign r[0] = w;\nassign r[1] = 1'b0;\nassign r[2] = a[0];\nendmodule\n"
        )
        self.equivalent(self.run_map(steps=1)[0])

    def test_reconvergence_and_policy(self):
        self.library()
        gen = random.Random(0)
        count = 450
        gates = [f"{gen.randrange(max(2,i-7),i)} {gen.randrange(max(2,i-7),i)}"
                 for i in range(7, count)]
        self.image.write_text(f"5 {len(gates)} {count}\n" +
                              " ".join(map(str, range(7, count))) + "\n" +
                              "\n".join(gates) + "\n")
        for seed in [0, 23]:
            results = self.run_map(steps=8, seed=seed, model=[0.0] * 6)
            self.assertEqual(len(results), 8)
            self.assertEqual({r["action"] for r in results}, set(techmap.ARMS))
            for result in results:
                if result["path"]:
                    self.equivalent(result)

    def test_malformed_files(self):
        self.library()
        good = self.run_map(steps=1)[0]
        path = Path(good["path"])
        path.write_text(path.read_text().replace(".RESULT(", ".UNKNOWN("))
        with self.assertRaises(ValueError):
            techmap.retime(path, self.db, self.params, self.base)
        self.image.write_text("2 1 5\n4\n4 3\n")
        with self.assertRaises(ValueError):
            self.run_map(steps=1)

    def test_incremental_remeasures_and_guards(self):
        self.library()
        selected = self.run_map(steps=1)[0]
        parent = self.base / "prior" / "periods" / "p00"
        parent.mkdir(parents=True)
        source = parent / "mapped.v"
        source.write_bytes(Path(selected["path"]).read_bytes())
        selected["path"] = str(source.relative_to(self.base / "prior"))
        selected.pop("timing")
        techflow.table(parent / "points.csv", [selected])
        techflow.save(parent / "summary.json", dict(technology_sha256="uid",
                      input_sha256="graph", sdc_sha256="sdc", period_ns=16))
        cfg = dict(parent=str(parent), technology_sha256="uid", nand_sha256="graph",
                   sdc_sha256="sdc", parent_population=techflow.sha(parent / "points.csv"))
        (self.base / "design").mkdir()
        (self.base / "design/library.db").write_bytes(self.db.read_bytes())
        before = Path.cwd()
        try:
            os.chdir(self.base)
            for delta in ({"technology_sha256": "changed"}, {"parent_population": "changed"}):
                with self.assertRaises(ValueError):
                    techflow.inherit({**cfg, **delta}, self.base, 16, self.params)
            replay = techflow.inherit(cfg, self.base, 16, self.params)
        finally:
            os.chdir(before)
        self.assertEqual(len(replay), 1)
        self.assertEqual(replay[0]["mode"], "inherited")
        self.assertEqual(replay[0]["sha256"], selected["sha256"])
        self.assertEqual(replay[0]["worst"], selected["worst"])

    def test_normalized_action_prior(self):
        self.library()
        weights = [0.0] * len(techmap.ARMS)
        weights[-1] = 1.0
        guided = self.run_map(steps=7, model=weights)
        self.assertEqual(guided[-1]["action"], techmap.ARMS[-1])
        static = self.run_map(steps=7, variant="no_compete", model=weights)
        self.assertEqual({r["action"] for r in static}, {"balanced"})
        with self.assertRaises(ValueError):
            self.run_map(steps=7, model=[float("nan")] * len(weights))

    def test_two_dimensional_delay(self):
        self.library()
        path = self.base / "nominal.lib"
        path.write_text(path.read_text().replace(
            'library(g) {',
            'library(g) { lu_table_template(grid) { variable_1:input_net_transition; '
            'variable_2:total_output_net_capacitance; index_1("0.05,0.15"); '
            'index_2("0.01,0.03"); }'
        ).replace('(scalar) { values("0.3"); }', '(grid) { values("0.1,0.3","0.5,0.7"); }'))
        techlib.write_native(techlib.load({"tt": [path]}), self.db)
        item = self.run_map(steps=1)[0]
        self.assertAlmostEqual(item["worst"], 0.4)
        self.assertAlmostEqual(item["hold"], 0.35)
        self.assertEqual(item["timing"]["corners"][0]["extrapolations"], 0)

    def composite_library(self):
        corners = {}
        for corner, scale in (("slow", 2), ("fast", 1)):
            cells = logic_cell("Reverse", ["U", "V"], "!(U & V)", 0.6 * scale)
            for n in (2, 3, 5, 6):
                inputs = list("ABCDEF"[:n])
                expr = " & ".join(inputs)
                if n > 3:
                    cells += logic_cell(f"Gate{n}", inputs, expr, 0.25 * scale)
                    continue
                part = logic_cell(f"Joint{n}", inputs, " ^ ".join(inputs), 0.4 * scale)
                aux = logic_cell("Other", inputs, expr if n == 2 else "A B + B C + C A",
                                 0.2 * scale)
                cells += part[:-1] + aux[aux.index("pin (RESULT)"):].replace("RESULT", "CARRY")
            path = self.base / f"{corner}.lib"
            path.write_text('library(g) {time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}")
            corners[corner] = [path]
        tech = techlib.load(corners)
        techlib.write_native(tech, self.db)
        self.logic = {n: (c.inputs, c.outputs) for n, c in tech.cells.items()}

    def check_joint(self, expected, driven):
        row = self.run_map(steps=1)[0]
        self.equivalent(row)
        path = Path(row["path"])
        self.assertEqual(path.read_text().count("  " + expected + " "), 1)
        model = analysis90._verilog(path, True, self.logic)
        self.assertEqual(cutcheck.prove(analysis90._nand(self.image), model), driven)
        replay = techmap.retime(path, self.db, self.params, self.base)
        self.assertEqual(row["area"], 2.25)
        self.assertEqual(replay["area"], row["area"])
        self.assertEqual(replay["timing"]["corners"], row["timing"]["corners"])
        self.assertEqual(row["cuts_checked"], driven)
        for corner in replay["timing"]["corners"]:
            self.assertEqual(corner["logic"], 1)
            self.assertEqual(corner["driven_outputs"], driven)
        return row

    def test_multi_output_pair_and_unused_output(self):
        self.composite_library()
        gates = "2 3\n2 4\n3 4\n5 6\n4 4\n"
        self.image.write_text("2 2 9\n7 8\n" + gates)
        row = self.check_joint("Joint2", 2)
        timing = row["timing"]
        self.assertAlmostEqual(row["worst"], 0.8)
        self.assertAlmostEqual(row["hold"], 0.15)
        self.assertEqual(timing["corners"][0]["multi_output_cells"], 1)
        self.assertEqual(timing["critical_path"][-1]["output_pin"], "RESULT")
        self.assertEqual(timing["hold_path"][-1]["output_pin"], "CARRY")
        self.assertAlmostEqual(timing["critical_path"][0]["load_pf"], 0.002)
        self.image.write_text("2 1 9\n7\n" + gates)
        row = self.check_joint("Joint2", 1)
        path = Path(row["path"])
        text = path.read_text()
        self.assertIn(".CARRY(ls_unused_", text)
        left, right = text.split(".CARRY(")
        path.write_text(left + right.split(", ", 1)[1])
        with self.assertRaises(ValueError):
            techmap.retime(path, self.db, self.params, self.base)

    def test_three_inputs_two_outputs(self):
        self.composite_library()
        self.image.write_text("3 2 14\n12 13\n2 3\n2 5\n3 5\n6 7\n8 4\n8 9\n4 9\n10 11\n5 9\n")
        self.check_joint("Joint3", 2)

    def test_wide_cuts(self):
        self.composite_library()
        for n in (5, 6):
            edges = []
            a = 2
            for i in range(3, n+2):
                edges.append(f"{a} {i}")
                b = n + len(edges) + 1
                edges.append(f"{b} {b}")
                a = b + 1
            self.image.write_text(f"{n} 1 {a+1}\n{a}\n" + "\n".join(edges) + "\n")
            row = self.check_joint(f"Gate{n}", 1)
            self.assertEqual(row["timing"]["corners"][0]["wide_cells"], 1)
