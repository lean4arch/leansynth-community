"""Check public entry points and checkpoint integrity without running synthesis."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import project90 as project
import web90

ROOT = Path(__file__).resolve().parents[1]
STRUCTURAL_ABLATIONS = ("predict", "budget", "word", "exact", "calibrate", "archive")
with patch.object(sys, "path", [str(ROOT / "python"), *sys.path]):
    import leansynth


class TheoremInterfaces(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.lib = self.root / "cells.lib"
        self.lib.touch()
        (self.root / "nand.txt").touch()
        self.parser = argparse.ArgumentParser()
        project.arguments(self.parser.add_subparsers(dest="command"))

    def cfg(self, *args):
        return project.settings(self.parser.parse_args(list(map(str, args))))[1]

    def test_defaults_and_modes(self):
        d = self.cfg("synth", "nand.txt")
        self.assertEqual((d["theorem"], d["theorem_disable"]), ("off", "none"))
        args = ("explore", "nand.txt", "--periods", 8, 16, "--liberty", self.lib)
        for mode in ("auto", "aggressive"):
            for key in ("none", "compiler", "egraph", "extract", "compete", "learn", "reuse",
                        *STRUCTURAL_ABLATIONS):
                with self.subTest(mode=mode, key=key):
                    d = self.cfg(*args, "--theorem", mode, "--theorem-disable", key, "--steps", 32)
                    self.assertEqual((d["theorem"], d["theorem_disable"]), (mode, key))
                    self.assertEqual((d["steps"], d["effort"], d["variant"]), (32, "quality", "full"))

    def test_reject_incompatible_modes(self):
        with self.assertRaisesRegex(ValueError, "Liberty"):
            self.cfg("synth", "nand.txt", "--theorem", "auto")
        with self.assertRaisesRegex(ValueError, "requires"):
            self.cfg("synth", "nand.txt", "--theorem-disable", "compiler")
        for mode in ("standard", "high", "fast"):
            with self.assertRaisesRegex(ValueError, "quality"):
                self.cfg("synth", "nand.txt", "--liberty", self.lib, "--effort", mode,
                         "--theorem", "auto")
        with self.assertRaisesRegex(ValueError, "structural mapping"):
            project.check_theorem(dict(effort="quality", views={"tt": []}, theorem="auto",
                                       direct_cover="no_binary_cuts"))

    def test_toml_and_cli_override(self):
        config = self.root / "design.toml"
        config.write_text('[design]\nsources=["nand.txt"]\n[technology]\nliberty="cells.lib"\n'
                          '[search]\ntheorem="auto"\ntheorem_disable="learn"\n')
        a = self.cfg("run", config)
        self.assertEqual((a["theorem"], a["theorem_disable"]), ("auto", "learn"))
        b = self.cfg("run", config, "--theorem", "off")
        self.assertEqual((b["theorem"], b["theorem_disable"]), ("off", "none"))
        config.write_text('[search]\ntheorem=true\n')
        with self.assertRaisesRegex(ValueError, "theorem"):
            self.cfg("run", config)

    def test_rtl_ablation_roundtrip(self):
        rtl = self.root / "example.sv"
        rtl.write_text("module example(input a, output y); assign y = ~a; endmodule\n")
        config = self.root / "design.toml"
        for key in STRUCTURAL_ABLATIONS:
            with self.subTest(key=key):
                config.write_text('[design]\nsources=["example.sv"]\ntop="example"\n'
                                  '[technology]\nliberty="cells.lib"\n'
                                  '[search]\ntheorem="auto"\ntheorem_disable="' + key + '"\n')
                cfg = self.cfg("run", config)
                self.assertEqual(cfg["theorem_disable"], key)
                self.assertEqual(self.cfg("run", config, "--theorem-disable", "none")["theorem_disable"],
                                 "none")
                inherited = dict(effort="quality", views=cfg["views"])
                project.inherit_theorem(inherited, cfg, {})
                self.assertEqual((inherited["theorem"], inherited["theorem_disable"]), ("auto", key))
                with self.assertRaisesRegex(ValueError, "requires"):
                    self.cfg("synth", rtl, "--top", "example", "--liberty", self.lib,
                             "--theorem-disable", key)
                cmd = web90.command(self.root, dict(input=rtl.name, top="example", output="out",
                                     period="8 16", steps=48, liberty=self.lib.name, theorem="auto",
                                     theorem_disable=key))
                self.assertIn("explore", cmd)
                self.assertEqual(cmd[cmd.index("--theorem-disable") + 1], key)
                self.assertEqual(cmd[cmd.index("--steps") + 1], "48")

    def test_block_option_does_not_silently_fall_back(self):
        p = subprocess.run([sys.executable, "-B", ROOT / "src/cli.py", "--json", "block",
                            "nand.txt", "out", "--period", "16", "--theorem", "aggressive"],
                           cwd=self.root, capture_output=True, text=True, timeout=15)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Liberty", json.loads(p.stdout)["error"])

    def test_incremental_inheritance(self):
        parent = dict(theorem="aggressive", theorem_disable="egraph")
        cfg = dict(effort="quality", views={"tt": []}, theorem="off", theorem_disable="none")
        project.inherit_theorem(cfg, parent, {"theorem": "off"})
        self.assertEqual((cfg["theorem"], cfg["theorem_disable"]), ("off", "none"))
        project.inherit_theorem(cfg, parent, {})
        self.assertEqual((cfg["theorem"], cfg["theorem_disable"]), ("aggressive", "egraph"))
        project.inherit_theorem(cfg, {}, {})
        self.assertEqual(cfg["theorem"], "off")

    def test_certificate_checkpoint(self):
        cfg = dict(theorem="auto", theorem_disable="none", nand_sha256="a", sdc_sha256="s",
                   periods=[8], steps=48, variant="full")
        run = self.root / "runs/p0"
        run.mkdir(parents=True)
        (run / "mapped.v").write_text("example\n")
        cert = run / "theorem.json"
        project.save(cert, {"records": []})
        project.save(run / "summary.json", dict(theorem="auto", theorem_sha256=project.sha(cert),
                                                input_sha256="a", sdc_sha256="s", period_ns=8,
                                                variant="full", budget=48,
                                                output_sha256=project.sha(run / "mapped.v")))
        rec = dict(engine="runs/p0", files={p.name: project.sha(p) for p in run.iterdir()})
        project.save(self.root / "checkpoints/p0.json", rec)
        self.assertEqual(project.completed(self.root, cfg, 0), rec)
        with self.assertRaisesRegex(ValueError, "theorem configuration"):
            project.completed(self.root, dict(cfg, theorem_disable="reuse"), 0)
        cert.write_text("{}")
        with self.assertRaisesRegex(ValueError, "checkpoint file changed"):
            project.completed(self.root, cfg, 0)

    def test_web_command(self):
        body = dict(input="nand.txt", output="out", period="8", steps=48, liberty="cells.lib",
                    theorem="aggressive", theorem_disable="learn")
        cmd = web90.command(self.root, body)
        self.assertEqual(cmd[cmd.index("--theorem") + 1], "aggressive")
        self.assertEqual(cmd[cmd.index("--theorem-disable") + 1], "learn")
        for kw in [dict(theorem="off"), dict(theorem=["auto"]), dict(effort="fast"),
                   dict(theorem_disable="--help"), dict(theorem_disable=["egraph"])]:
            with self.assertRaises(ValueError):
                web90.command(self.root, dict(body, **kw))
        html = web90.html(None).decode("utf-8")
        for key in ("theorem", "theorem_disable"):
            self.assertIn(f'name="{key}"', html)
        for value in (*project.THEOREM_MODES, *project.THEOREM_ABLATIONS):
            self.assertIn(f'<option value="{value}"', html)

    @unittest.skipUnless(shutil.which("node"), "JavaScript runtime unavailable")
    def test_web_validation(self):
        app = (web90.ASSETS / "app.js").read_text(encoding="utf-8")
        script = """
let zh = false;
const fields = {theorem: {setCustomValidity(msg) {this.error = msg;}},
                theorem_disable: {}, effort: {}, input: {value: "nand.txt"}};
const elements = {submit: {elements: fields}, "theorem-hint": {}, "tech-mode": {}};
const $ = id => elements[id];
""" + app[app.index("const tr ="):app.index("const walker =")] + \
            app[app.index("function updateTheorem("):app.index("function selectTechnology(")] + """
function state(mode, tech, effort) {
  fields.theorem.value = mode;
  fields.effort.value = effort;
  $("tech-mode").value = tech;
  updateTheorem();
  return [fields.theorem_disable.disabled, Boolean(fields.theorem.error)];
}
console.log(JSON.stringify([state("off", "", "fast"), state("auto", "", "quality"),
                            state("auto", "corner", "fast"), state("aggressive", "liberty", "quality")]));
"""
        r = subprocess.run(["node"], input=script, capture_output=True, encoding="utf-8",
                           timeout=10, check=True)
        self.assertEqual(json.loads(r.stdout), [[True, False], [False, True],
                                                [False, True], [False, False]])

    def test_python_binding(self):
        for key in ("reuse", *STRUCTURAL_ABLATIONS):
            with self.subTest(key=key):
                with self.assertRaises(leansynth.LeanSynthError) as status:
                    leansynth.Client(cwd=self.root).synth("nand.txt", output="out", theorem="auto",
                                                          theorem_disable=key, liberty=self.lib,
                                                          effort="fast")
                self.assertIn("theorem search requires", status.exception.result["error"])

    @unittest.skipUnless(shutil.which("tclsh"), "Tcl 8.6 unavailable")
    def test_tcl_binding(self):
        script = self.root / "options.tcl"
        script.write_text("""
source [lindex $argv 0]
foreach key {reuse predict budget word exact calibrate archive} {
    set code [catch {::leansynth::synth nand.txt --output out --liberty cells.lib --effort fast \
                                       --theorem auto --theorem-disable $key} msg opts]
    if {!$code || ![string match "*theorem search requires*" $msg]} {error $msg}
}
""")
        job = subprocess.run(["tclsh", str(script), str(ROOT / "tcl/leansynth.tcl")],
                             cwd=self.root, env=dict(os.environ, PYTHON=sys.executable),
                             capture_output=True, text=True, timeout=15)
        self.assertEqual(job.returncode, 0, job.stderr)


if __name__ == "__main__":
    unittest.main()
