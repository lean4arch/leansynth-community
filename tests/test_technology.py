"""End-to-end technology selection, replay and integrity tests without a vendor PDK."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import analysis90
import cutcheck
import project90
import technology

if __package__:
    from .test_techmap import logic_cell
else:
    from test_techmap import logic_cell


SRC = Path(__file__).resolve().parents[1] / "src"
native = unittest.skipUnless(
    sys.platform.startswith("linux")
    and os.access(SRC / "bin/techmap", os.X_OK)
    and shutil.which("tclsh"),
    "requires Linux, make generic and tclsh",
)


class TechnologyFlow(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="technology flow ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.inputs = self.root / "inputs"
        self.inputs.mkdir()
        self.nand = self.inputs / "nand.txt"
        self.nand.write_text("2 1 5\n4\n2 3\n")
        env = patch.dict(os.environ, LEANSYNTH_TECH_CACHE=str(self.root / "cache"))
        env.start()
        self.addCleanup(env.stop)

        def library(name, cells):
            path = self.inputs / name
            data = ('library(g) { time_unit:"1ns"; capacitive_load_unit(1,pf);'
                    + cells + "}").encode()
            path.write_bytes(gzip.compress(data) if name.endswith(".gz") else data)
            return path

        def nand(delay):
            return logic_cell("REV", ["U", "V"], "!(U & V)", delay)

        def inv(delay):
            return logic_cell("Negative", ["I"], "I'", delay)

        self.slow = library("slow.lib", nand(0.7))
        self.inv = library("slow_inv.lib", inv(0.7))
        self.fast = library("fast.lib.gz", nand(0.1) + inv(0.1))
        self.tt = library("nominal.lib", nand(0.3) + inv(0.3))
        self.profile = self.inputs / "cells.toml"
        self.profile.write_text(
            '[technology]\nname = "democells"\n'
            '[[technology.corners]]\nname = "slow"\nliberty = ["slow.lib", "slow_inv.lib"]\n'
            '[[technology.corners]]\nname = "fast"\nliberty = "fast.lib.gz"\n'
        )
        self.project = self.root / "example.toml"
        self.project.write_text(
            '[design]\nsources = ["inputs/nand.txt"]\n'
            '[constraints]\nperiods = [8, 16]\n'
            '[search]\nsteps = 32\nthreads = 2\n'
            '[verification]\nequivalence = true\nrequire_timing = true\n'
            '[technology]\nlibrary = "inputs/cells.toml"\n'
        )

    def cli(self, *args, status=0):
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(SRC / "cli.py"), "--json", *map(str, args)],
            cwd=self.root, capture_output=True, encoding="utf8", timeout=60,
            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONPATH=str(SRC)),
        )
        self.assertEqual(proc.returncode, status, (args, proc.stdout, proc.stderr))
        return json.loads(proc.stdout)

    def test_split_and_compressed_views_match_cli_configuration(self):
        args = argparse.Namespace(command="run", project=self.project)
        kw, cfg = project90.settings(args)
        self.assertEqual(kw["sources"], [self.nand])
        self.assertEqual(cfg["technology"], "democells")
        self.assertEqual(cfg["corner_order"], ["slow", "fast"])
        self.assertEqual(cfg["views"], {"slow": [str(self.slow), str(self.inv)],
                                        "fast": [str(self.fast)]})
        explicit = technology.resolve(dict(technology_name="democells", corner=[
            f"slow={self.slow}", f"slow={self.inv}", f"fast={self.fast}",
        ]))
        self.assertEqual({k: cfg[k] for k in explicit}, explicit)
        # An invocation may select another technology without modifying the project.
        args.liberty = [str(self.tt), str(self.fast)]
        _, override = project90.settings(args)
        self.assertEqual(override["technology"], "custom")
        self.assertEqual(override["views"], {"corner1": [str(self.tt)], "corner2": [str(self.fast)]})
        self.assertEqual(override["periods"], [8, 16])
        self.assertTrue(override["verify"])

    def test_legacy_selectors_and_rejected_settings(self):
        legacy = dict(library="sky130hd", corners=["ss", "tt", "ff"])
        self.assertEqual(technology.resolve(technology.config(legacy, self.root)), {})
        self.assertEqual(technology.resolve({}), {})
        for table in (
            {"corners": []}, {"corners": ["tt"]}, {"liberty": []},
            {"library": "sky130hd", "liberty": ["nominal.lib"]},
            {"corners": [{"name": "tt", "path": "nominal.lib"}]},
            {"name": "../invalid", "liberty": "nominal.lib"},
        ):
            with self.subTest(table=table), self.assertRaises(ValueError):
                technology.config(table, self.inputs)

    def test_checkpoint_guards_compiled_logic_and_provenance(self):
        cfg = technology.resolve({"technology": self.profile})
        design = self.root / "design"
        design.mkdir()
        technology.stage(design, cfg)
        identity = technology.identity(cfg)
        technology.check(design, identity)
        logic = json.loads((design / "logic.json").read_bytes())
        self.assertEqual(logic["REV"], [["U", "V"], {"RESULT": 7}])
        self.assertIn("Negative", logic)
        for file in ("logic.json", "library.db", "technology.json"):
            with self.subTest(file=file):
                path = design / file
                original = path.read_bytes()
                path.write_bytes(original + b" ")
                with self.assertRaisesRegex(ValueError, "checkpoint changed"):
                    technology.check(design, identity)
                path.write_bytes(original)
        with self.assertRaisesRegex(ValueError, "incompatible technology"):
            technology.check(design, dict(identity, corner_order=["fast", "slow"]))

    def test_cli_invalid_selection_does_not_start_synthesis(self):
        for options in (
            ["--technology-name", "no_files"],
            ["--technology", self.profile, "--liberty", self.tt],
            ["--liberty", self.tt, "--corner", f"T={self.tt}"],
            ["--corner", f"T={self.tt}", "--corner", f"T={self.tt}"],
            ["--corner", f"bad/name={self.tt}"],
            ["--liberty", self.nand],
            ["--liberty", "missing.lib"],
        ):
            with self.subTest(options=options):
                result = self.cli("synth", self.nand, "-o", "invalid", *options, status=2)
                self.assertTrue(result["error"])
                self.assertFalse((self.root / "invalid").exists())

    @native
    def test_project_replay_and_incremental_use_frozen_technology(self):
        result = self.cli("run", self.project, "-o", "result")
        self.assertEqual(result["status"], "complete")
        self.assertEqual(result["technology"], "democells")
        self.assertEqual(result["corner_order"], ["slow", "fast"])
        self.assertEqual(result["executed"], 64)
        self.assertTrue(result["meets_constraints"])
        self.assertEqual(result["verification"], "pass")
        self.assertAlmostEqual(result["area_um2"], 2.25)
        self.assertAlmostEqual(result["worst_ns"], 0.7)
        self.assertAlmostEqual(result["setup_slack_ns"], result["period_ns"] - 4.2 - 0.7)
        self.assertAlmostEqual(result["hold_slack_ns"], 0.1 - 0.05)
        output = self.root / "result"
        mapped = (output / "netlist/mapped.v").read_bytes()
        self.assertIn(b"REV", mapped)
        self.assertEqual(hashlib.sha256(mapped).hexdigest(), result["output_sha256"])
        self.assertTrue((output / "reports/index.html").is_file())

        self.inputs.rename(self.root / "offline")
        timing = self.cli("sta", "result")
        self.assertEqual(timing["output_sha256"], result["output_sha256"])
        self.assertEqual(timing["critical_corner"], "slow")
        self.assertEqual(timing["hold_corner"], "fast")
        self.assertEqual([r["delay_ns"] for r in timing["corners"]], [0.7, 0.1])
        resumed = self.cli("resume", "result")
        self.assertEqual(resumed["output_sha256"], result["output_sha256"])
        self.assertEqual(resumed["executed"], result["executed"])
        refined = self.cli("optimize", "result", "-o", "refined", "--verify")
        self.assertEqual(refined["inherited_budget"], 32)
        self.assertEqual(refined["technology_sha256"], result["technology_sha256"])
        self.assertEqual(refined["verification"], "pass")

    @native
    def test_block_equivalence_and_mismatched_technology(self):
        for directory, lib, delay in [("a", self.tt, 0.3), ("b", self.fast, 0.1)]:
            result = self.cli("block", self.nand, directory, "--period", 16, "--steps", 32,
                              "--technology-name", "demo", "--liberty", lib, "--require-timing")
            self.assertEqual(result["technology"], "demo")
            self.assertEqual(result["corner_order"], ["corner1"])
            self.assertAlmostEqual(result["worst_ns"], delay)
            check = self.cli("verify", directory)
            self.assertEqual(check["status"], "pass")
            self.assertEqual(check["vectors"], 4)
        comparison = self.cli("compare", "a", "b")
        self.assertFalse(comparison["matched"])
        self.assertTrue(comparison["checks"]["technology"])
        self.assertFalse(comparison["checks"]["technology_sha256"])
        self.assertFalse(comparison["timing_comparable"])
        self.cli("block", self.nand, "alias", "--period", 16, "--steps", 32,
                 "--technology-name", "alias", "--liberty", self.tt, "--require-timing")
        self.assertTrue(self.cli("compare", "a", "alias")["matched"])
        path = self.root / "alias/summary.json"
        summary = json.loads(path.read_bytes())
        for key in ("logic_sha256", "library_sha256"):
            path.write_text(json.dumps(dict(summary, **{key: "0" * 64})))
            self.assertFalse(self.cli("compare", "a", "alias")["matched"])

    @native
    def test_timing_failure_and_altered_library(self):
        result = self.cli("synth", self.nand, "--corner", f"nominal={self.tt}",
                          "--period", 1, "--steps", 32, "--require-timing", "-o", "bad", status=3)
        self.assertFalse(result["meets_constraints"])
        self.assertLess(result["setup_slack_ns"], 0)
        with (self.root / "bad/design/library.db").open("ab") as fp:
            fp.write(b"changed")
        for cmd in ("sta", "resume"):
            failure = self.cli(cmd, "bad", status=2)
            self.assertIn("checkpoint changed", failure["error"])


class CoverTests(unittest.TestCase):
    def network(self):
        net = analysis90._Network("test", ["a", "b", "c", "y"])
        for pin in net.ports:
            net.declare("output" if pin == "y" else "input", pin)
        return net

    def test_composed_gate_and_wrong_hint(self):
        gold, mapped = self.network(), self.network()
        gold.declare("wire", "w")
        gold.add("w", ("a", "b"), 7)
        gold.add("y", ("w", "c"), 7)
        mapped.declare("wire", "ls_n11")
        # ~(~(a & b) & c) has truth rows 0..3 and 7 set.
        mapped.add("ls_n11", ("a", "b", "c"), 143)
        mapped.add("y", ("ls_n11",), 2)
        self.assertEqual(cutcheck.prove(gold, mapped), 1)
        mapped.gates["ls_n11"] = (("a", "b", "c"), 142)
        self.assertIsNone(cutcheck.prove(gold, mapped))
        mapped.gates["ls_n11"] = (("a", "b", "c"), 143)
        mapped.gates["y"] = (("a",), 2)
        self.assertIsNone(cutcheck.prove(gold, mapped))

    def test_complemented_wire_and_duplicate_pin(self):
        gold, mapped = self.network(), self.network()
        gold.add("y", ("a", "a"), 7)
        mapped.declare("wire", "ls_n3")
        mapped.add("ls_n3", ("a", "a"), 7)
        mapped.add("y", ("ls_n3",), 2)
        self.assertEqual(cutcheck.prove(gold, mapped), 1)
        mapped.gates["ls_n3"] = (("b", "b"), 7)
        self.assertIsNone(cutcheck.prove(gold, mapped))


if __name__ == "__main__":
    unittest.main()
