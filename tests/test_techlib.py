"""Tiny generated libraries exercise functionality without vendor files."""

from collections import OrderedDict
import gzip
from pathlib import Path
import tempfile
import unittest

import techlib


def cell(name="gate", order=("X", "D"), formula="!(D*X)"):
    pins = "".join(
        f'pin ({p}) {{direction:input; rise_capacitance:2; fall_capacitance:3;}}'
        for p in order
    )
    timing = "".join(
        f'timing () {{ related_pin:"{p}"; timing_type:combinational; '
        'cell_rise (reversed) { values("1, 3", "4, 6"); }'
        'cell_fall (scalar) {values("4");}'
        'rise_transition (line) { values("1,3"); }'
        'fall_transition (scalar) {values("3");} }'
        for p in order
    )
    return (f'cell ("{name}") {{area:2.5;\n{pins}\n'
            f'pin(Y){{direction:output; function:"{formula}"; max_capacitance:25;'
            f'max_fanout:10; {timing}}}}}')


def library(body):
    return (
        'library ("tiny") { /* stray )"{} ; */ time_unit:"1ps";\n'
        'capacitive_load_unit (1, fF); default_max_transition:123;'
        'comment:"closing brace is data }";\n'
        'lu_table_template(reversed) { variable_1: total_output_net_capacitance;'
        ' variable_2: input_net_transition; index_1("1,4"); index_2("10,20"); }'
        'lu_table_template(line){ variable_1 : total_output_net_capacitance;'
        ' index_1("1,4"); }'
        f'{body}}}\n'
    )


class TechnologyLibrary(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.path = Path(self.tmp.name)

    def file(self, name, text):
        p = self.path / name
        data = text.encode()
        if name.endswith(".gz"):
            data = gzip.compress(data)
        p.write_bytes(data)
        return p

    def test_logic(self):
        pins = ("A", "B", "C")
        self.assertEqual(techlib.logic("A", pins), 0xAA)
        self.assertEqual(techlib.logic("B", pins), 0xCC)
        self.assertEqual(techlib.logic("C", pins), 0xF0)
        self.assertEqual(techlib.logic("A' B + A B'", pins), 0x66)
        self.assertEqual(techlib.logic("(A ^ B) & !C", pins), 0x06)
        self.assertEqual(techlib.logic("(!A)(B|C)", pins), 0x54)
        self.assertEqual(techlib.logic("!0", ()), 1)
        self.assertEqual(techlib.logic("(A & B)'", pins), 0x77)
        for expr in ["(A", "A&B)", "A | X", "A &", "A @ B", "A ? B : C", '']:
            with self.subTest(expr=expr), self.assertRaises(ValueError):
                techlib.logic(expr, pins)

    def test_axes_and_units(self):
        p = self.file("g.lib.gz", library(cell()))
        db = techlib.load({"custom": p})
        c, = db.find_cells(2, 0x7)
        self.assertEqual(c.inputs, ("D", "X"))
        self.assertEqual(c.equivalent_pins(), [("D", "X")])
        v = c.views["custom"]
        self.assertEqual(v.caps["D"], 0.003)
        self.assertEqual(v.max_cap["Y"], 0.025)
        self.assertEqual(v.max_slew["Y"], 0.123)
        self.assertEqual(v.max_fanout["Y"], 10)
        a = v.arcs[0]
        self.assertEqual(a.sense, -1)
        self.assertEqual(a.rise.x, (0.010, 0.020))
        self.assertEqual(a.rise.y, (0.001, 0.004))
        self.assertEqual(a.rise.z, (0.001, 0.004, 0.003, 0.006))
        self.assertAlmostEqual(a.rise.lookup(0.015, 0.0025), 0.0035)
        self.assertAlmostEqual(a.fall.lookup(0.003, 0.01), 0.004)
        self.assertAlmostEqual(a.rise_slew.lookup(0.003, 0.0025), 0.002)
        self.assertAlmostEqual(a.rise_slew.lookup(0.003, 0.0055), 0.004)
        self.assertIn("assign Y", "\n".join(techlib.models(db, ["gate"])))
        path = techlib.write_native(db, self.path / "lib.db")
        self.assertEqual(path.read_text().split()[:10],
                         ["1", "1", "custom", "gate", "2.5", "2", "D", "X", "Y", "7"])

    def test_corner_intersection_and_split_files(self):
        a = self.file("a.lib", library(cell() + cell("missing") + cell("changed")))
        b = self.file("b.lib", library(cell("extra", formula="D&!X")))
        z = self.file("z.lib", library(cell(order=("D", "X"), formula="(X D)'")
                                       + cell("extra", formula="!X D")
                                       + cell("changed", formula="X+D")))
        db = techlib.load(OrderedDict([("nominal", [a, b]), ("high-V", [z])]))
        self.assertEqual(set(db.cells), {"gate", "extra"})
        self.assertEqual(set(db.skipped), {"missing", "changed"})
        self.assertEqual(db.corners, ("nominal", "high-V"))
        self.assertEqual(db.cells["extra"].equivalent_pins(), [])
        self.assertEqual(db.cells["gate"].views["nominal"], db.cells["gate"].views["high-V"])
        with self.assertRaisesRegex(ValueError, "duplicate cell"):
            techlib.load({"one": [a, a]})

    def test_fingerprint_cache_integrity(self):
        a = self.file("original.lib", library(cell()))
        b = self.file("renamed.lib", library(cell()))
        cache = self.path / "cache"
        first = techlib.load({"new": a}, cache)
        self.assertEqual(first.digest, techlib.fingerprint({"new": [b]}))
        self.assertEqual(first, techlib.load({"new": [b]}, cache))
        cached, = cache.glob("*.tech.json")
        cached.write_bytes(b"broken")
        self.assertEqual(first, techlib.load({"new": b}, cache))
        b.write_bytes(library(cell(formula="X & D")).encode())
        self.assertNotEqual(first.digest, techlib.load({"new": b}, cache).digest)
        self.assertNotEqual(first.digest, techlib.fingerprint({"slow": [a]}))

    def test_multioutput_query_uses_truth_not_names(self):
        raw = cell("g7", formula="X ^ D")
        carry = raw[raw.index("pin(Y)"):-1].replace("pin(Y)", "pin(Z)").replace("X ^ D", "X & D")
        body = raw[:-1] + carry + "}" + cell("g8")
        p = self.file("multiple.lib", library(body))
        db = techlib.load({"corner": [p]})
        adder, = db.find_cells(2, 0x8, 0x6)
        self.assertEqual(adder.name, "g7")
        self.assertEqual(adder.outputs, {"Y": 0x6, "Z": 0x8})
        self.assertEqual(adder.equivalent_pins(), [("D", "X")])
        self.assertEqual([c.name for c in techlib.native_cells(db)], ["g7", "g8"])
        path = techlib.write_native(db, self.path / "multi.db")
        self.assertEqual(path.read_text().splitlines()[0], "1 3")

    def test_diagnostics(self):
        body = cell("good").replace("area:2.5;", "area:2.5\n")
        body += cell("bad").replace("1, 3", "1")
        body += cell("reg").replace("area:2.5;", "area:2.5;ff(Q,QN){clocked_on:CLK;}")
        body += cell("unused").replace("area:2.5;", "area:2.5;dont_use:true;")
        body += cell("notimed").replace("cell_fall", "wrong_table")
        body += cell("nan").replace("max_fanout:10", "max_fanout:NaN")
        db = techlib.load({"ok": self.file("g.lib", library(body))})
        self.assertEqual(list(db.cells), ["good"])
        self.assertEqual(set(db.skipped), {"reg", "unused", "bad", "notimed", "nan"})
        with self.assertRaisesRegex(ValueError, "incomplete"):
            techlib.load({"test": self.file("broken.lib", library(cell())[:-3])})
        with self.assertRaisesRegex(ValueError, "unit"):
            techlib.load({"test": self.file("units.lib", library(cell()).replace("1ps", "1fps"))})
        with self.assertRaisesRegex(ValueError, "no common"):
            techlib.load({"test": self.file("bad.lib", library(cell(formula="A")))})


if __name__ == "__main__":
    unittest.main()
