"""Test fixed-period recovery independently of the search policy.

A small native harness supplies known legal covers so that timing and sharing
decisions can be tested without relying on the mapper picking a specific drive.
"""

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import techlib


HARNESS = r"""
#define main leansynth_cli_main
#include "techmap.cpp"
#undef main
namespace {
#include "techrecover.h"
}

int main(int argc, char **argv) {
    try {
        Library l("cells.db");
        l.catalogue();
        Design d("input.dag",l,false);
        Sdc s("timing.params",d);
        Mapper m(d,l,s);
        AreaRecovery recovery(m);
        string mode = argv[1];
        auto drive = [&](int a, const string &kind, const string &pin, Pins args, int owner=0) {
            d.net[a] = {l.ids.at({kind,pin}),args,owner};
            d.order.push_back(a);
        };
        if (mode=="phase") {
            drive(7,"Neg","Y",{2,4});
            drive(6,"Big","Y",{2,4});
        } else if (mode=="packed") {
            drive(6,"Pair","Y",{2,4});
            drive(7,"Pair","Z",{2,4},6);
        } else if (mode=="packed_fan") {
            drive(8,"Pair","Y",{2,4});
            drive(9,"Pair","Z",{2,4},8);
            drive(10,"Small","Y",{8,6});
        } else if (mode=="cut" || mode=="load") {
            drive(8,"Small","Y",{2,4});
            drive(10,mode=="cut" ? "Small" : "Big","Y",{8,6});
        } else {
            drive(6,"Big","Y",{2,4});
        }
        m.verify();
        Sta timer(d,l,s);
        Metrics before = timer.run(false);
        int edits = recovery.run(stod(argv[2]),stoi(argv[3]));
        m.verify();
        Metrics after = timer.run(false);
        need(after.area<=before.area && (!edits || after.area<before.area),"invalid area delta");
        need(after.drc<=before.drc,"electrical regression");
        d.write("mapped.v",l);
        cout << edits << " " << after.area << " " << after.worst << " "
             << after.hold << " " << d.order.size() << "\n";
        return 0;
    } catch (const exception &e) {
        cerr << e.what() << "\n";
        return 2;
    }
}
"""


def cell(name, area, inputs, functions, delays, cap=0.002, limit=0.04):
    parts = [f"cell({name}) {{ area:{area};"]
    for pin in inputs:
        parts.append(f"pin({pin}) {{ direction:input; capacitance:{cap}; }}")
    for pin, fn in functions.items():
        parts.append(f'pin({pin}) {{ direction:output; function:"{fn}"; max_capacitance:{limit};')
        for src, delay in zip(inputs, delays):
            parts.append(f"timing() {{ related_pin:{src};")
            for key in ("cell_rise", "cell_fall", "rise_transition", "fall_transition"):
                val = delay if key.startswith("cell") else 0.04
                parts.append(f'{key}(scalar) {{ values("{val}"); }}')
            parts.append("}")
        parts.append("}")
    return "".join(parts) + "}"


@unittest.skipUnless(shutil.which("g++"), "native harness needs a C++17 compiler")
class FixedPeriodRecovery(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        src = Path(__file__).resolve().parents[1] / "src"
        (cls.root / "check.cpp").write_text(HARNESS, encoding="ascii")
        cls.exe = cls.root / "recover.exe"
        r = subprocess.run(
            ["g++", "-std=c++17", "-O1", "-I", src, "check.cpp", "-o", cls.exe.name],
            cwd=cls.root,
            input="",
            text=True,
            capture_output=True,
            timeout=120,
        )
        if r.returncode:
            raise RuntimeError(r.stderr)

    def run_recovery(
        self,
        mode="drive",
        outputs=(6,),
        period=10,
        effort=2,
        small=(0.9, 0.9),
        cap=0.002,
        limit=0.04,
        hold=0.02,
        load=0.003,
        extra="",
        second=None,
    ):
        files = {}
        for tag, delays in (("typical", small), ("slow", second)):
            if delays is None:
                continue
            lib = [
                cell("Inv", 0.3, "A", {"Y": "!A"}, [0.2]),
                cell("Neg", 0.85, "AB", {"Y": "!(A&B)"}, [0.2, 0.2]),
                cell("Big", 3, "AB", {"Y": "A&B"}, [0.1, 0.1]),
                cell("Small", 1, "AB", {"Y": "A&B"}, delays, cap, limit),
            ]
            if mode == "cut":
                lib.append(cell("Wide", 1.5, "ABC", {"Y": "A&B&C"}, [0.8] * 3))
            if mode == "packed_fan":
                lib.append(cell("Wide", 0.5, "ABC", {"Y": "A&B&C"}, [0.8] * 3))
            if mode in ("packed", "packed_fan"):
                lib.append(cell("Pair", 2.5, "AB", {"Y": "A&B", "Z": "!(A&B)"}, [0.7] * 2))
            f = self.root / (tag + ".lib")
            f.write_text("library(g) {" + "".join(lib) + "}", encoding="ascii")
            files[tag] = [f]
        db = techlib.load(files)
        techlib.write_native(db, self.root / "cells.db")
        inputs = ["a", "b", "c"] if mode in ("cut", "load", "packed_fan") else ["a", "b"]
        edges = ["2 4", "8 6"] if len(inputs) == 3 else ["2 4"]
        ports = [f"y{i}" for i in range(len(outputs))]
        lines = [
            f"{len(inputs)} {len(outputs)} {len(edges)} 1",
            "module test(" + ", ".join(inputs + ports) + ");",
            " ".join(inputs),
            *[f"{y} {v}" for y, v in zip(ports, outputs)],
            *edges,
        ]
        (self.root / "input.dag").write_text("\n".join(lines) + "\n", encoding="ascii")
        (self.root / "timing.params").write_text(
            f"10 0.1 {hold} 0 0.1 {load} 0 0 0 0 1e9 1e9 1e9\n" + extra,
            encoding="ascii",
        )
        run = subprocess.run(
            [self.exe, mode, str(period), str(effort)],
            cwd=self.root,
            text=True,
            input="",
            capture_output=True,
            timeout=20,
        )
        self.assertEqual(run.returncode, 0, run.stderr)
        edits, area, delay, hold_slack, signals = map(float, run.stdout.split())
        return edits, area, delay, hold_slack, signals, (self.root / "mapped.v").read_text()

    def test_target_period_and_disabled_pass(self):
        self.assertEqual(self.run_recovery(period=0.5)[:2], (0, 3))
        self.assertEqual(self.run_recovery(period=2)[:2], (1, 1))
        self.assertEqual(self.run_recovery(effort=0)[:2], (0, 3))
        self.assertEqual(self.run_recovery(period=2, extra="y0 out_max 1.1\n")[:2], (0, 3))

    def test_corner_and_hold_guards(self):
        self.assertEqual(self.run_recovery(period=1.2, second=(1.2, 1.2))[:2], (0, 3))
        self.assertEqual(self.run_recovery(small=(0.01, 0.01), hold=0.05)[:2], (0, 3))

    def test_upstream_load_is_recomputed(self):
        self.assertEqual(self.run_recovery("load", (10,), cap=0.02, limit=0.01)[:2], (0, 4))
        self.assertEqual(self.run_recovery("load", (10,), cap=0.002, limit=0.01)[:2], (1, 2))

    def test_pin_symmetry(self):
        result = self.run_recovery(period=1.1, small=(0.9, 0.1), extra="a in_max 0.85\n")
        self.assertEqual(result[:2], (1, 1))
        self.assertIn(".A(b), .B(a)", result[-1])
        self.assertAlmostEqual(result[2], 0.95)

    def test_phase_sharing_and_packed_owner(self):
        edits, area, _, _, _, net = self.run_recovery("phase", (6, 7))
        self.assertEqual((edits, area), (1, 1.15))
        self.assertIn("Inv ", net)
        packed = self.run_recovery("packed", (6, 7))
        self.assertEqual(packed[:2], (0, 2.5))
        self.assertEqual(packed[-1].count("Pair "), 1)

    def test_recursively_dereferenced_packed_output_stays_live(self):
        protected = self.run_recovery("packed_fan", (9, 10))
        self.assertEqual(protected[:2], (0, 3.5))
        self.assertEqual(protected[-1].count("Pair "), 1)
        self.assertIn("Small ", protected[-1])
        self.assertNotIn("Wide ", protected[-1])

    def test_recover_only_unshared_cone(self):
        one = self.run_recovery("cut", (10,))
        self.assertEqual(one[:2], (1, 1.5))
        self.assertEqual(one[4], 1)
        self.assertIn("Wide ", one[-1])
        shared = self.run_recovery("cut", (8, 10))
        self.assertEqual(shared[:2], (0, 2))
        self.assertEqual(shared[4], 2)
        self.assertNotIn("Wide ", shared[-1])


if __name__ == "__main__":
    unittest.main()
