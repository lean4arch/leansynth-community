"""Small exhaustive regressions. No PDK, compiled engine or EDA executable needed."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from copy import deepcopy
from windows82 import (
    CORNERS,
    Counter,
    FEATURES,
    Gate,
    Logic,
    Model,
    Pin,
    Sample,
    Windows,
    area,
    audit_module,
    check,
    columns,
    depth,
    digest,
    evaluate,
    heappop,
    heappush,
    library,
    lru_cache,
    materialize,
    parse,
    parse_func,
    read,
    save,
)
from apply82 import emit
from topology82 import choose, DRC, CLASSES
from plan82 import coalesce


def cell(ins, expr):
    t = parse_func(expr)
    mask, v = columns(len(ins))
    return Logic(tuple(ins), "X", t, 1.0, evaluate(t, dict(zip(ins, v)), mask))


def model():
    db = {
        "pair": cell("AB", "A&B"),
        "triple": cell("ABC", "A&B&C"),
        "quad": cell("ABCD", "(A&B)&(C&D)"),
        "disj": cell("AB", "A|B"),
        "disj3": cell("ABC", "A|B|C"),
        "disj4": cell("ABCD", "A|B|C|D"),
        "mux": cell(("A0", "A1", "S"), "(A0&!S) | (A1&S)"),
        "neg": cell("A", "!A"),
        "nand": cell("AB", "!(A&B)"),
    }
    with TemporaryDirectory() as tmp:
        p = Path(tmp) / "libdata"
        lines = []
        for key, v in db.items():
            lines.append(f"C {key} 0 {len(v.ins)+1} 1")
            lines.append("X output 1 0 0 1 1")
            for pin in v.ins:
                lines.append(pin + " input 1 0.001 0.001 1 1")
                tab = "2 2 0 1 0 1 .2 10 .2 10 "
                lines.append(f"A 0 X {pin} 1 " + 2 * tab)
            lines.append("E")
        p.write_text("\n".join(lines))
        return Model(db, p)


def cone(gates, name="arbitrary", extra=b"", loads=None):
    m = model()
    points = {}
    payload = f"module {name}(input a,output b);\nwire [120:2] _ls;\n".encode()
    for g in gates:
        logic = m.db[g.cell]
        payload += g.line(m.db) + b"\n"
        pins = {k: Pin(1.0, 0.08, 0.003, 0) for k in logic.ins}
        pins["X"] = Pin(10.0, 0.08, 0.003, 0)
        points[g.serial] = Sample(g.cell, -1, 1, 0, 0, pins)
    if loads:
        loads(points)
    payload += extra + b"endmodule\n"
    return Windows(m, payload, points), payload


class TestWindows(TestCase):
    def edit(self, gates, kind):
        w, part = cone(gates)
        c = getattr(w, kind)(gates[-1])
        self.assertIsNotNone(c)
        r, _, _ = materialize(c, w.db, w.maxid + 1, w.high + 1)
        data = emit(part, [r], w.db)
        self.assertEqual(audit_module("test", part, data, [r], w.db), 1)
        return w, part, r, data

    def test_multi_level_reduction(self):
        gs = [Gate(i, "pair", (2 if i == 0 else i + 29, 3 + i), i + 30) for i in range(8)]
        w, part, r, data = self.edit(gs, "balance")
        self.assertLess(len(r["new"]), len(r["old"]))
        self.assertEqual(r["support"], 9)
        with self.assertRaises(ValueError):
            audit_module("any", part, data.replace(b"endmodule", b"altered"), [r], w.db)
        w2, _ = cone(gs, "unrelated_module_name")
        self.assertEqual(w.balance(gs[-1]), w2.balance(gs[-1]))

    def test_mux_priority_not_one_hot(self):
        for count in (4, 5, 7, 8):
            gates = [
                Gate(i, "mux", (2 if i == 0 else i + 29, 3 + 2 * i, 4 + 2 * i), i + 30)
                for i in range(count)
            ]
            w, part, r, data = self.edit(gates, "priority")
            self.assertEqual(r["support"], 2 * count + 1)
            bad = deepcopy(r)
            a = bad["new"][-1][2]
            a[0], a[1] = a[1], a[0]
            with self.assertRaisesRegex(ValueError, "truth mismatch"):
                audit_module("any", part, emit(part, [bad], w.db), [bad], w.db)

    def test_absorption(self):
        gates = [Gate(1, "pair", (2, 3), 4), Gate(2, "neg", (4,), 5)]
        _, _, r, _ = self.edit(gates, "absorb")
        self.assertEqual(r["new"][0][1], "nand")

    def test_shared_child_can_be_lifted_without_removal(self):
        def loads(t):
            t[1] = t[1]._replace(fan=3, outside=1)
            t[2].pins["A"] = Pin(2.0, 0.08, 0.004, 0)

        gs = [Gate(1, "pair", (2, 3), 4), Gate(2, "pair", (4, 5), 6)]
        w, part = cone(gs, extra=b"assign out=_ls[4];\n", loads=loads)
        r, _, _ = materialize(w.lift(gs[-1]), w.db, w.maxid + 1, w.high + 1)
        self.assertEqual(r["roots"], [6, 4])
        self.assertEqual(r["new"][0][1], "triple")
        audit_module("m", part, emit(part, [r], w.db), [r], w.db)

    def test_pin_symmetry_with_asymmetric_delays(self):
        g = Gate(1, "pair", (2, 3), 4)
        w, part = cone([g])
        w.points[1].pins["B"] = Pin(3.0, 0.08, 0.01, 0)
        w.m.lag = lambda cell, pin, slew, load: 0.3 if pin == "B" else 0.1
        r, _, _ = materialize(w.skew(g), w.db, w.maxid + 1, w.high + 1)
        self.assertEqual(r["new"][0][2], [3, 2])
        audit_module("m", part, emit(part, [r], w.db), [r], w.db)

    def test_shared_valid_functions(self):
        gates = []
        for b in range(3):
            gates.extend(
                Gate(
                    10 * b + i,
                    "mux",
                    (10 * b + 2 if i == 0 else 10 * b + i + 49, 10 * b + i + 3, 81 + i),
                    10 * b + 50 + i,
                )
                for i in range(6)
            )
        w, part = cone(gates)
        groups = []
        i, n = w.maxid + 1, w.high + 1
        for k in (5, 11, 17):
            x, i, n = materialize(w.priority(gates[k]), w.db, i, n)
            groups.append(x)
        data = coalesce({"m": dict(records=groups)}, w.m)["m"]["records"]
        self.assertGreater(len(data[1]["shared"]), 0)
        audit_module("m", part, emit(part, data, w.db), data, w.db)
        data[1]["shared"][0] = 999999
        with self.assertRaisesRegex(ValueError, "shared driver"):
            audit_module("m", part, emit(part, data, w.db), data, w.db)

    def test_bus_alias_or_pin_blocks_elimination(self):
        a = Gate(1, "pair", (2, 3), 4)
        b = Gate(2, "pair", (4, 5), 6)
        for extra in (b"assign out=_ls[4];\n", b"assign bus=_ls[9:3];\n"):
            w, _ = cone([a, b], extra=extra)
            self.assertIsNone(w.balance(b))
            self.assertIsNone(w.absorb(b))

    def test_replication_keeps_shared_output(self):
        def loads(t):
            t[1] = t[1]._replace(fan=10, outside=5)
            t[1].pins["X"] = Pin(3.0, 0.08, 0.04, 0)
            t[2].pins["A"] = t[1].pins["X"]

        gs = [Gate(1, "pair", (2, 3), 4), Gate(2, "pair", (4, 5), 6)]
        w, part = cone(gs, extra=b"assign out=_ls[4];\n", loads=loads)
        c = w.replicate(gs[-1])
        r, _, _ = materialize(c, w.db, w.maxid + 1, w.high + 1)
        self.assertEqual(r["roots"], [6, 4])
        self.assertEqual(len(r["new"]), 3)
        audit_module("any", part, emit(part, [r], w.db), [r], w.db)

    def test_safety_gate(self):
        values = {k: 0 for k in DRC}
        values.update(
            period_ns=1, clock_pins=1, seq=1, macros=0, blocks=1, icg_checks=0, standard_mm2=1.0
        )
        for c in CLASSES:
            values.update({c + "_" + k: 0 for k in ("active", "inactive", "wns", "tns")})
        by = {c: dict(values) for c in CORNERS}
        by["ss"]["setup_wns"] = -1
        better = deepcopy(by)
        better["ss"]["setup_wns"] = -0.2
        self.assertEqual(choose({"control": by, "rewrite": better})[0], "rewrite")
        larger = deepcopy(better)
        larger["ss"]["standard_mm2"] = 1.1
        winner, _, front = choose({"control": by, "rewrite": larger})
        self.assertEqual(winner, "control")
        self.assertEqual(set(front), {"control", "rewrite"})
        for key, value in (
            ("cap", 1),
            ("hold_wns", -0.2),
            ("ram_setup_tns", -0.2),
            ("setup_inactive", 1),
        ):
            bad = deepcopy(better)
            bad["ff"][key] = value
            self.assertEqual(choose({"control": by, "rewrite": bad})[0], "control")
