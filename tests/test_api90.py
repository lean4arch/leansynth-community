"""Exercise both language bindings, including true subprocess argument boundaries."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "python"))
import leansynth

sys.path.pop(0)

ECHO = r"""
import json
import sys
from pathlib import Path
assert sys.argv[1] == "--json"
cmd, *args = sys.argv[2:]
print("loading", file=sys.stderr)
if cmd == "report":
    print("unexpected text")
elif cmd == "verify":
    print(json.dumps({"error": "timing check", "meets_constraints": False}))
    sys.exit(3)
else:
    print(json.dumps(dict(command=cmd, argv=args, cwd=Path.cwd().name,
                          nested=[None, True, False, -1e-11, {"name": "门\\a\n\""}])))
"""

TCL = r"""
if {[info exists ::env(LS_TEST_DOCTOR)]} {
    lappend auto_path [file join $::env(LS_TEST_DOCTOR) tcl]
} else {
    lappend auto_path [file join [file dirname [info script]] tcl]
}
set requested $::env(LS_TEST_API)
set api [package require -exact leansynth $requested]
set ::leansynth::diagnostics [open diagnostics.txt w]
proc check {condition} {
    if {![uplevel 1 [list expr $condition]]} {error "failed $condition"}
}
check {$api eq $requested}
check {$::leansynth::version eq $::env(LS_TEST_VERSION)}
foreach command {doctor prepare synth explore run report sta verify candidate optimize resume compare block train} {
    check {[llength [info commands ::leansynth::$command]] == 1}
}
if {[info exists ::env(LS_TEST_DOCTOR)]} {
    set d [::leansynth::doctor]
    check {[dict get $d version] eq $::env(LS_TEST_VERSION)}
    check {[dict exists $d ready]}
} else {
    set input {dir/$env(HOME)/foo [error danger]; bar.sv}
    set opts [list $input --top abc --output {out two} --period 16]
    set res [::leansynth::synth {*}$opts]
    check {[dict get $res command] eq "synth"}
    check {[dict get $res argv] eq $opts}
    set left {cell sets/a $single [error no].lib}
    set parts [::leansynth::technology from_corners Slow-25 $left Slow-25 cells.lib.gz ff fast.lib]
    set expanded [list --corner "Slow-25=$left" --corner Slow-25=cells.lib.gz --corner ff=fast.lib]
    check {[dict get [::leansynth::synth {*}$opts {*}$parts] argv] eq [concat $opts $expanded]}
    foreach mode {quality fast standard high} {
        set choice [list --effort $mode --steps 48]
        set actual [::leansynth::synth {*}$opts {*}$parts {*}$choice]
        check {[dict get $actual argv] eq [concat $opts $expanded $choice]}
    }
    set opts [::leansynth::technology from_liberty $left other.lib]
    check {$opts eq [list --liberty $left --liberty other.lib]}
    set descriptor {macro dir/a $x [error untrusted].json}
    set macros [::leansynth::technology from_macros $descriptor $left memory.lib.gz]
    set flags [list --macro $descriptor --macro $left --macro memory.lib.gz]
    check {$macros eq $flags}
    set invocation [::leansynth::synth design.json {*}$opts {*}$macros]
    check {[dict get $invocation argv] eq [concat [list design.json] $opts $flags]}
    check {[catch {::leansynth::technology from_macros}]}
    check {[catch {::leansynth::technology from_macros memory.v}]}
    set opts [::leansynth::technology from_file {designs/test project.toml}]
    check {$opts eq [list --technology {designs/test project.toml}]}
    check {[catch {::leansynth::technology from_corners w}]}
    check {[catch {::leansynth::technology from_corners bad=name f.lib}]}
    check {[catch {::leansynth::technology from_liberty}]}
    set row [dict get $res nested]
    check {[lindex $row 0] eq "" && [lindex $row 1] && ![lindex $row 2]}
    check {[lindex $row 3] == -1e-11}
    check {[dict get [lindex $row 4] name] eq "\u95e8\\a\n\""}
    set raw [::leansynth::json train model a b]
    check {[dict get [::leansynth::decode $raw] argv] eq {model a b}}
    check {[catch {::leansynth::verify test} msg details]}
    check {[dict get $details -errorcode] eq {LEANSYNTH EXIT 3}}
    check {![dict get $details -leansynth-result meets_constraints]}
    check {[catch {::leansynth::report test} msg] && [string match "*JSON*" $msg]}
    foreach text [list {{"a":1} tail} {{"a":}} {{"a":[],"b":0,}} {[1]}] {
        check {[catch {::leansynth::decode $text}]}
    }
    foreach item [list |> | |& >output <input 2>file] {
        check {[catch {::leansynth::synth $item} msg] && [string match "Unsafe*" $msg]}
    }
    check {![file exists output] && ![file exists file]}
}
close $::leansynth::diagnostics
"""


class Bindings(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="api check ")
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)
        self.echo = self.cwd / "src" / "cli.py"
        self.echo.parent.mkdir()
        self.echo.write_text(ECHO, encoding="utf-8")
        self.lines = []
        self.client = leansynth.Client(cwd=self.cwd, progress=self.lines.append)

    def test_doctor(self):
        status = self.client.doctor()
        self.assertEqual(status["version"], (ROOT / "VERSION").read_text().strip())
        self.assertEqual(status["version"], leansynth.__version__)
        self.assertEqual(status["kernel"], "V89")
        self.assertIsInstance(status["ready"], bool)

    def test_bound_commands(self):
        commands = (
            "doctor prepare synth explore run report sta verify candidate optimize "
            "resume compare block train call"
        )
        for name in commands.split():
            self.assertIs(getattr(leansynth, name).__func__, getattr(leansynth.Client, name))

    def test_technology_bindings(self):
        with patch.object(leansynth, "_CLI", self.echo):
            def flags(**opts):
                return self.client.synth("nand.txt", output="dst", **opts)["argv"][3:]
            tech = leansynth.Technology
            parts = [Path("cells A/base.lib"), "cells A/other.lib.gz"]
            args = ["--liberty", str(parts[0]), "--liberty", parts[1]]
            self.assertEqual(flags(technology=tech.from_liberty(iter(parts))), args)
            self.assertEqual(flags(liberty=parts), args)
            self.assertEqual(flags(liberty="a.lib"), ["--liberty", "a.lib"])
            config = Path("my tech/lib.toml")
            self.assertEqual(flags(technology=tech.from_file(config)), ["--technology", str(config)])
            self.assertEqual(flags(technology=config), ["--technology", str(config)])
            self.assertEqual(flags(technology="sky130hd"), ["--technology", "sky130hd"])
            corners = {"slow-40C": parts, "F+25": "fast.lib"}
            expected = [
                "--corner", f"slow-40C={parts[0]}",
                "--corner", "slow-40C=cells A/other.lib.gz",
                "--corner", "F+25=fast.lib",
            ]
            self.assertEqual(flags(corners=corners), expected)
            self.assertEqual(flags(corner=expected[1::2]), expected)
            self.assertEqual(flags(technology=tech.from_corners(corners)), expected)
            for mode in ("quality", "fast", "standard", "high"):
                self.assertEqual(flags(corners=corners, effort=mode, steps=48),
                                 [*expected, "--effort", mode, "--steps", "48"])
            for opts in [
                {"liberty": []},
                {"liberty": [""]},
                {"corners": {}},
                {"corners": {"bad name": "one.lib"}},
                {"corners": {"slow": []}},
                {"corner": ["slow=a.lib"], "liberty": "a.lib"},
                {"technology": "sky130hd", "liberty": parts},
            ]:
                with self.subTest(opts=opts), self.assertRaises(ValueError):
                    flags(**opts)

    def test_macro_arguments(self):
        with patch.object(leansynth, "_CLI", self.echo):
            files = [Path("macro files/wide.json"), "macros/$sram.lib", "cache.lib.gz"]
            expected = ["--macro", str(files[0]), "--macro", files[1], "--macro", files[2]]
            tech = leansynth.Technology.from_liberty("cells.lib")
            args = ["design.json", "--output", "out", "--liberty", "cells.lib"]
            for opts in [
                dict(technology=tech, macro=files),
                dict(technology=tech, macros=iter(files)),
                dict(technology=tech.with_macros(files)),
            ]:
                result = self.client.synth("design.json", output="out", **opts)
                self.assertEqual(result["argv"], args + expected)
            self.assertEqual(self.client.run("project.toml", macro=files[0])["argv"],
                             ["project.toml", "--macro", str(files[0])])
            self.assertEqual(tech._argv, ("--liberty", "cells.lib"))
            for opts in [{"macro": []}, {"macros": [""]}, {"macros": ["wrong.v"]},
                         {"macro": files[0], "macros": files}]:
                with self.subTest(opts=opts), self.assertRaises(ValueError):
                    self.client.run("project.toml", **opts)

    def test_candidate_and_preprocessor_arguments(self):
        with patch.object(leansynth, "_CLI", self.echo):
            key = "b" * 64
            r = self.client.candidate("result dir", key)
            self.assertEqual(r["argv"], ["result dir", key, "--sta", "--verify"])
            r = self.client.optimize("base", candidate=key, output="refined")
            self.assertEqual(r["argv"], ["base", "--output", "refined", "--candidate", key])
            r = self.client.synth(
                "dut.sv", output="rtl", include=["inc one", "inc2"], define=["TEST", "WIDTH=8"]
            )
            self.assertEqual(
                r["argv"][3:],
                [
                    "--include",
                    "inc one",
                    "--include",
                    "inc2",
                    "--define",
                    "TEST",
                    "--define",
                    "WIDTH=8",
                ],
            )

    def test_python_arguments(self):
        path = "units with spaces/$HOME/[foo];bar.sv"
        with patch.object(leansynth, "_CLI", self.echo):
            result = self.client.synth(
                [Path("other.sv"), path],
                output="out dir",
                top="dut",
                verify=True,
                max_area=12.0,
                model=None,
                quiet=False,
            )
            self.assertEqual(
                result["argv"],
                [
                    "other.sv",
                    path,
                    "--output",
                    "out dir",
                    "--top",
                    "dut",
                    "--verify",
                    "--max-area",
                    "12.0",
                ],
            )
            self.assertEqual(result["cwd"], self.cwd.name)
            self.assertEqual(self.lines, ["loading"])
            self.assertEqual(result["nested"][4]["name"], '门\\a\n"')
            result = self.client.explore("nand.txt", output=Path("dst"), periods=iter([8, 12]))
            self.assertEqual(
                result["argv"], ["nand.txt", "--periods", "8", "12", "--output", "dst"]
            )
            self.assertEqual(leansynth.train("model", ["a", "b"])["argv"], ["model", "a", "b"])
            with self.assertRaises(ValueError):
                self.client.explore("nand.txt", periods=[], output="out")

    def test_python_errors(self):
        with patch.object(leansynth, "_CLI", self.echo):
            with self.assertRaises(leansynth.LeanSynthError) as status:
                self.client.verify("bad")
            error = status.exception
            self.assertEqual(error.returncode, 3)
            self.assertIs(error.result["meets_constraints"], False)
            self.assertIn("loading", error.diagnostics)
            with self.assertRaisesRegex(leansynth.LeanSynthError, "JSON object"):
                self.client.report("bad")

    def _tcl(self, doctor=False, api="90.0"):
        script = self.cwd / "test.tcl"
        script.write_text(TCL, encoding="utf-8")
        shutil.copytree(ROOT / "tcl", self.cwd / "tcl")
        shutil.copyfile(ROOT / "VERSION", self.cwd / "VERSION")
        env = {"PYTHON": sys.executable, "LS_TEST_API": api, "LS_TEST_VERSION": leansynth.__version__}
        if doctor:
            env["LS_TEST_DOCTOR"] = str(ROOT)
        if shutil.which("tclsh"):
            result = subprocess.run(
                ["tclsh", str(script)],
                cwd=self.cwd,
                env={**os.environ, **env},
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            try:
                import tkinter
            except ImportError:
                self.skipTest("Tcl 8.6 unavailable")
            with patch.dict(os.environ, env):
                tcl = tkinter.Tcl()
                old = Path.cwd()
                try:
                    tcl.call("cd", str(self.cwd))
                    tcl.call("source", str(script))
                finally:
                    tcl.call("cd", str(old))
        if not doctor:
            self.assertIn("loading", (self.cwd / "diagnostics.txt").read_text())

    def test_tcl_arguments_and_errors(self):
        self._tcl()

    def test_tcl_doctor(self):
        self._tcl(doctor=True)

    def test_tcl_release_doctor(self):
        self._tcl(doctor=True, api=leansynth.__version__)

    def test_tcl_release_arguments_and_errors(self):
        self._tcl(api=leansynth.__version__)

    def test_tcl_exact_package_compatibility(self):
        self._tcl(api="1.0.0")

    def test_tcl_previous_package_compatibility(self):
        self._tcl(api="1.2.0")

    def test_tcl_13_package_compatibility(self):
        self._tcl(api="1.3.0")

    def test_tcl_14_package_compatibility(self):
        self._tcl(api="1.4.0")

    def test_tcl_older_package_compatibility(self):
        self._tcl(api="1.1.0")


if __name__ == "__main__":
    unittest.main()
