"""Technology-independent role binding and exact native compatibility."""
from pathlib import Path
from collections import Counter
import random
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cellcontext import Catalog, attributes, _ROLES
import techlib
import cells75
import size75
import arith82
import checkarith82
import counter81
import pack75
import skip81


def cell(name, inputs, words, area=1.0):
    cap = {p: 0.002 + 0.001 * i for i, p in enumerate(inputs)}
    limit = {p: 0.1 * area for p in words}
    view = techlib.View(cap, limit, {}, {}, ())
    return techlib.Cell(name, area, tuple(inputs), words, {"cold": view})


def catalog(*cells):
    return Catalog(techlib.Technology(("cold",), {c.name: c for c in cells}, "test", {}, {}))


class TestCellCatalog(unittest.TestCase):
    def test_filter_only_missing_physical_counters(self):
        example = [((2, 4), 6, 8), ((10, 12, 14), 16, 18)]
        c = catalog(cell("small", ("D", "E"), {"O1": 6, "O2": 8}))
        with patch("cellcontext.get", return_value=c):
            self.assertEqual(counter81.physical_pairs(example), example[:1])
            with self.assertRaisesRegex(counter81.Skip, "no characterized"):
                counter81.emit([], [], [], None, example, None, 0.)
        name = c.prefix + "ha_1"
        checkarith82.check_counter(c.gates, name, 2)
        c.gates[name][2]["COUT"] = "A|B"
        with self.assertRaisesRegex(ValueError, "truth mismatch"):
            checkarith82.check_counter(c.gates, name, 2)

    def test_signed_primitive_counters_and_carry_decomposition(self):
        # Exhaustively evaluate a minimal physical basis, both counter widths
        # and all possible incoming phases. No implicit adder or XOR is legal.
        area, expr, pins, matches, outputs, evaluate = pack75.tech()
        for primitive in ("nand2", "nor2"):
            keep = {pack75.prefix + k + "_1" for k in ("inv", primitive)}
            restricted = [{key: d[key] for key in keep} for d in (area, expr, pins)]
            simple = {key: t for key, t in matches.items() if t[1] in keep}
            net = SimpleNamespace(lib=size75.load()[0], delay=Counter())
            for width in (2, 3):
                for phase in range(1 << width):
                    builder = arith82.Builder(net, None, 20)
                    builder.db = (*restricted, simple, outputs, evaluate)
                    builder.split = "none"
                    terms = [arith82.signal(i + 2, (phase >> i) & 1) for i in range(width)]
                    y, co = builder.add(terms)
                    values = {2: 0xAA, 3: 0xCC, 4: 0xF0, 0: 0, 1: 255}
                    def lit(x):
                        return values[arith82.base(x)] ^ (255 if x > 1 and x & 1 else 0)
                    for k, ins, (z,) in builder.ops:
                        self.assertIn(k, keep)
                        values[z] = evaluate(expr[k], [values[x] for x in ins]) & 255
                    a, b, c = list(map(lit, terms)) + [0] * (3 - width)
                    self.assertEqual((lit(y), lit(co)), (a ^ b ^ c, (a & b) | (c & (a ^ b))))
            rewrite = skip81.Rewrite(SimpleNamespace(next=8))
            rewrite.expr = restricted[1]
            expected = {"a21o": 0xF8, "a21oi": 7, "o21ai": 0x1F, "xor2": 0x66}
            for kind, word in expected.items():
                z = rewrite.gate(kind, *(2, 3, 4)[:2 if kind == "xor2" else 3])
                values = {2: 0xAA, 3: 0xCC, 4: 0xF0}
                for w, k, args in rewrite.emitted:
                    self.assertIn(k, keep)
                    values[w] = evaluate(expr[k], [values[t] for t in args]) & 255
                self.assertEqual(values[z], word)

    def test_all_roles_permuted_and_renamed(self):
        rng = random.Random(453)
        for role, (inputs, outputs) in sorted(_ROLES.items()):
            with self.subTest(role=role):
                order = list(inputs)
                rng.shuffle(order)
                renamed = ["p$" + str(rng.randrange(1 << 30)) for _ in inputs]
                words = {f"out{i}": techlib.logic(expr, order)
                         for i, expr in enumerate(reversed(tuple(outputs.values())))}
                physical = cell("sub$gate", renamed, words)
                c = catalog(physical)
                name = c.prefix + role + "_1"
                self.assertTrue(c.has(role + "_1"))
                self.assertEqual(c.gates[name][1], inputs)
                inv = {v: k for k, v in c.pins[name].items()}
                physical_order = tuple(inv[p] for p in physical.inputs)
                for p, word in physical.outputs.items():
                    self.assertEqual(techlib.logic(outputs[inv[p]], physical_order), word)
                connections = ", ".join(f".{p}(w{i})" for i, p in enumerate((*inputs, *outputs)))
                line = f"  {name} inst ({connections});\n"
                mapped = c.export(line)
                self.assertIn("sub$gate inst (", mapped)
                self.assertEqual(c.internalize(mapped), line)
                for pin in inputs:
                    self.assertEqual(c.inputs[name][pin], physical.views["cold"].caps[c.pins[name][pin]])

    def test_incorrect_native_label_and_swapped_selector(self):
        db = catalog(cell("test__and2_1", ("A", "B"), {"X": 7}),
                     cell("test__mux2_1", ("A0", "A1", "S"),
                          {"X": techlib.logic("(A1&~A0)|(S&A0)", ("A0", "A1", "S"))}))
        self.assertFalse(db.has("and2_1"))
        self.assertTrue(db.has("nand2_1"))
        self.assertEqual(db.pins[db.prefix + "mux2_1"]["S"], "A0")
        self.assertFalse(db.has("fa_1"))
        with self.assertRaises(KeyError):
            db.resolve("fa_1")

    def test_sizes_and_nonstandard_truth(self):
        c = catalog(cell("tall", ("A",), {"V": 1}, 8),
                    cell("short", ("C",), {"data": 1}),
                    cell("pass", ("D",), {"E": 2}),
                    cell("odd", ("X", "Y", "Z"), {"Q": 42}))
        k = c.prefix + "inv_1"
        self.assertEqual(c.physical[k], "short")
        self.assertEqual(c.resolve("inv_9"), "inv_1")
        self.assertEqual(c.alternatives[k], [k, c.prefix + "inv_2"])
        lut = c.internal["odd"]
        _, pins, expr = c.gates[lut]
        self.assertEqual(techlib.logic(expr["X"], pins), 42)

    def test_compatible_names_without_unit_drive(self):
        c = catalog(cell("t__inv_16", ("A",), {"Y": 1}),
                    cell("t__buf_2", ("A",), {"X": 2}))
        self.assertEqual(c.physical[c.prefix + "inv_1"], "t__inv_16")
        self.assertEqual(c.physical[c.prefix + "buf_1"], "t__buf_2")

    def test_native_catalog_replay(self):
        root = Path(__file__).resolve().parents[1] / "src"
        files = {k: [next((root / "nldm").glob(f"*__{k}*.lib"))] for k in ("tt", "ss", "ff")}
        with TemporaryDirectory() as tmp:
            tech = techlib.load(files)
            import techsnapshot
            db = techsnapshot.load(techlib.write_native(tech, Path(tmp) / "library.db"))
            ctx = SimpleNamespace(tech=db, paths=files)
            c = Catalog(db, attributes(ctx))
        self.assertTrue(c.identity)
        self.assertEqual(c.gates, cells75.library(root))
        for old, new in zip(size75.load(), (c.gates, c.inputs, c.limits, c.alternatives)):
            self.assertEqual(old, new)
            self.assertEqual(list(old), list(new))


if __name__ == "__main__":
    unittest.main()
