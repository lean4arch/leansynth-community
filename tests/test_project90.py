"""Fast public CLI tests. No compiler or downloaded model is needed."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import project90 as project

ROOT = Path(__file__).resolve().parents[1]


class Projects(unittest.TestCase):
    def cli(self, *args):
        return subprocess.run(
            [sys.executable, "-BS", ROOT / "src/cli.py", *args],
            capture_output=True,
            text=True,
            timeout=30,
        )

    def test_help_without_site_packages(self):
        self.assertEqual(self.cli("--version").stdout.strip(), "LeanSynth 1.8.0")
        for flags in [("--json", "--version"), ("--version", "--json")]:
            status = self.cli(*flags)
            self.assertEqual(status.returncode, 0)
            self.assertEqual(json.loads(status.stdout), {"version": "1.8.0", "kernel": "V89"})
        self.assertIn("explore", self.cli("--help").stdout)
        d = self.cli("doctor", "--json")
        self.assertEqual(d.returncode, 0)
        self.assertFalse(json.loads(d.stdout)["checks"]["numpy"])
        bad = self.cli("--json", "synth", "foo.sv", "--period", "nan")
        self.assertEqual(bad.returncode, 2)
        self.assertIn("positive", json.loads(bad.stdout)["error"])

    def test_public_command_help(self):
        commands = {
            "doctor": ["--strict"],
            "prepare": [],
            "block": ["--period", "--sdc", "--variant", "--steps", "--model", "--require-timing"],
            "synth": ["--top", "--include", "--define", "--period", "--output", "--objective"],
            "explore": ["--periods", "--threads", "--max-candidates", "--budget"],
            "run": ["--output", "--steps", "--verify", "--open"],
            "optimize": ["--candidate", "--minimize", "--max-area", "--output"],
            "resume": ["--threads", "--budget", "--verify", "--require-timing"],
            "compare": [],
            "sta": ["--open"],
            "verify": ["--open"],
            "candidate": ["--sta", "--verify"],
            "report": ["--embed-netlists", "--open"],
            "train": [],
            "gui": ["--no-open", "--port"],
        }
        for command, flags in commands.items():
            with self.subTest(command=command):
                result = self.cli(command, "--help")
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("leansynth " + command, result.stdout)
                if command in ("block", "synth", "run", "explore", "optimize"):
                    for option in ("--effort", "quality", "fast", "standard", "high"):
                        self.assertIn(option, result.stdout)
                for option in flags:
                    self.assertIn(option, result.stdout)

    def test_project_settings(self):
        parser = argparse.ArgumentParser()
        project.arguments(parser.add_subparsers(dest="command"))
        a = parser.parse_args(
            [
                "run",
                str(ROOT / "examples/leansynth.toml"),
                "--steps",
                "45",
                "--max-candidates",
                "110",
            ]
        )
        kw, cfg = project.settings(a)
        self.assertEqual(cfg["steps"], 36)
        self.assertEqual(cfg["seconds"], 1800)
        self.assertEqual(cfg["periods"], [8, 16, 20])
        self.assertEqual(kw["sources"], [ROOT / "examples/adder2/nand.txt"])
        self.assertTrue(cfg["verify"])
        for flags in (
            ["--threads", "0"],
            ["--steps", "31"],
            ["--max-candidates", "95"],
            ["--budget", "-1s"],
        ):
            with self.assertRaises(ValueError):
                project.settings(parser.parse_args(["synth", "a.v", flags[0] + "=" + flags[1]]))

    def test_portable_optimizer_binding_order(self):
        # Execute in a fresh interpreter, as real period workers do. No
        # compiler or packaged installation is needed to check import order.
        probe = """
from pathlib import Path
import sys
root = Path(sys.argv[1])
sys.path[:0] = [str(root / "tools/portable"), str(root / "src")]
import runtime90, techcontext
runtime90.activate()
assert "polish80" not in sys.modules and "pack75" not in sys.modules
import techlib
tech = techlib.Technology(("view",), {}, "synthetic", {}, {})
techcontext.active = techcontext.TechContext(tech, {}, Path("project-cache"), {"tt":"view"}, "test")
runtime90.bind_bundled()
assert "polish80" not in sys.modules and "pack75" not in sys.modules
import polish80
assert polish80.active is techcontext.active
assert polish80.CACHE == techcontext.active.cache
assert polish80.BINARY == runtime90.CACHE / polish80.EXE
assert polish80.prepare is not runtime90.prepare
runtime90.bind_bundled()
assert polish80.prepare is not runtime90.prepare
"""
        run = subprocess.run([sys.executable, "-BS", "-c", probe, str(ROOT)],
                             capture_output=True, text=True, timeout=30)
        self.assertEqual(run.returncode, 0, run.stderr)

    def test_effort_selection(self):
        parser = argparse.ArgumentParser()
        project.arguments(parser.add_subparsers(dest="command"))
        args = ["synth", str(ROOT / "examples/xor/nand.txt")]
        lib = ["--liberty", str(next((ROOT / "src/nldm").glob("*__tt*.lib")))]
        for flags, mode, count in [((), "quality", 48), (("--effort", "quality"), "quality", 48),
                                    (("--effort", "fast"), "fast", 48),
                                    (("--effort", "standard"), "fast", 32),
                                    (("--effort", "high"), "fast", 48)]:
            with self.subTest(flags=flags):
                _, cfg = project.settings(parser.parse_args([*args, *lib, *flags]))
                self.assertEqual((cfg["effort"], cfg["steps"]), (mode, count))
                self.assertEqual(cfg["corner_order"], ["corner1"])
        _, bundled = project.settings(parser.parse_args(args))
        self.assertEqual(bundled["effort"], "quality")
        self.assertNotIn("views", bundled)
        _, fast = project.settings(parser.parse_args([*args, "--effort", "fast"]))
        self.assertEqual(fast["effort"], "fast")
        self.assertEqual(set(fast["views"]), {"ss", "tt", "ff"})
        with TemporaryDirectory() as tmp:
            policy = Path(tmp) / "policy.json"
            policy.write_text("{}")
            args += [*lib, "--model", tmp]
            _, compatible = project.settings(parser.parse_args(args))
            self.assertEqual(compatible["effort"], "fast")
            self.assertEqual(compatible["weights"], {"policy.json": project.sha(policy)})
            with self.assertRaisesRegex(ValueError, "calibration"):
                project.settings(parser.parse_args([*args, "--effort", "quality"]))

    def test_unknown_keys_and_globs(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("b.sv", "a.sv"):
                (root / name).touch()
            f = root / "project.toml"
            f.write_text('[design]\nsources=["*.sv"]\n')
            self.assertEqual(project.project(f)["sources"], [root / "a.sv", root / "b.sv"])
            for line in (
                '[timing]\nsdc="block.sdc"',
                "[search]\nstep=42",
                '[technology]\ncorners=["tt"]',
            ):
                f.write_text(line)
                with self.assertRaises(ValueError):
                    project.project(f)

    def test_area_delay_selection(self):
        small = dict(mode="A", area=1, worst=3, drc=0, slack=0, hold=0)
        quick = dict(small, mode="B", area=2, worst=2, slack=1)
        bad = dict(quick, mode="C", area=1, worst=1, drc=1)
        self.assertEqual(project.select([small, quick, bad], "delay", 1), small)
        self.assertEqual(project.select([small, quick, bad], "delay", 2), quick)
        self.assertEqual(project.select([small, quick, bad], "area", None), small)
        self.assertEqual(project.select([dict(small, slack=-1), quick], "area", None), quick)

    def test_compare(self):
        r = dict(
            input_sha256="gold",
            sdc_sha256="sdc",
            output_sha256="digest",
            budget=48,
            variant="full",
            prior="online",
            period_ns=16,
        )
        with TemporaryDirectory() as tmp:
            left, right = Path(tmp) / "v89", Path(tmp) / "v90"
            for path in (left, right):
                path.mkdir()
            project.save(left / "summary.json", r)
            for data, expected in (
                ({}, True),
                ({"version": "V90", "kernel": "V89"}, True),
                ({"version": "1.4.0", "kernel": "V89"}, True),
                ({"version": "1.8.0", "kernel": "V89", "effort": "quality"}, True),
                ({"objective": "delay"}, False),
                ({"max_area_um2": 40}, False),
                ({"status": "partial"}, False),
                ({"parent_population": "old"}, False),
                ({"periods": [8, 16]}, False),
            ):
                project.save(right / "summary.json", dict(r, nand_sha256="gold", **data))
                result = project.compare(left, right)
                self.assertEqual(result["matched"], expected)
                self.assertFalse(result["timing_comparable"])

    def test_resume_preserves_period_provenance(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            cfg = {"views": {"tt": ["example.lib"]}, "periods": [16]}
            for version in (None, "1.3.0"):
                with self.assertRaisesRegex(ValueError, "search version"):
                    project.schedule(root, dict(cfg, search_version=version), print, False)
            cfg.update(search_version=project.VERSION, structures_sha256="a" * 64)
            (root / "checkpoints").mkdir()
            folder = root / "runs/p0"
            folder.mkdir(parents=True)
            for version, digest in (("1.3.0", "a" * 64), (project.VERSION, "b" * 64)):
                summary = folder / "summary.json"
                project.save(summary, {"version": version, "structures_sha256": digest})
                project.save(root / "checkpoints/p0.json",
                             {"engine": "runs/p0", "files": {"summary.json": project.sha(summary)}})
                with self.assertRaisesRegex(ValueError, "search version"):
                    project.completed(root, cfg, 0)

    def test_changed_configuration(self):
        with TemporaryDirectory() as tmp:
            f = Path(tmp) / "state.json"
            f.with_suffix(".json.new").write_text("interrupted")
            project.save(f, {"ok": True})
            self.assertTrue(project.read(f)["ok"])
            with patch.dict("os.environ", {"LS80_TRIALS": "101"}):
                with self.assertRaisesRegex(ValueError, "overrides"):
                    project.check_files(Path(tmp), {"overrides_sha256": None})
