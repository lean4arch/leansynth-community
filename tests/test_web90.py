"""Exercise offline output and the authenticated loopback protocol without a browser."""

import hashlib
from contextlib import nullcontext, redirect_stdout
from http.client import HTTPConnection
import io
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import threading
import unittest
from unittest.mock import patch

import cli
import web90


def fixture(out):
    for folder in ["reports", "netlist", "pareto/candidates", "verification"]:
        (out / folder).mkdir(parents=True)
    net = b"module top(); endmodule\n"
    digest = hashlib.sha256(net).hexdigest()
    (out / "netlist/mapped.v").write_bytes(net)
    (out / "pareto/candidates/p01.v").write_bytes(net)
    (out / "reports/summary.json").write_text(
        json.dumps(
            dict(
                top="test</script><script>throw 1</script>",
                output_sha256=digest,
                period_ns=16,
                area_um2=40,
                worst_ns=2,
                setup_slack_ns=9.8,
                hold_slack_ns=0.1,
                meets_constraints=True,
            )
        )
    )
    (out / "pareto/frontier.csv").write_text(
        "candidate,sha256,area,worst,path\np01," + digest + ",40,2,internal-path\n"
    )


class TestWeb90(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.run_dir = self.root / "demo"
        fixture(self.run_dir)
        (self.root / "nand.txt").touch()
        self.request = dict(input="nand.txt", output="fresh", period="16", steps="48")

    def test_standalone(self):
        path = web90.render(self.run_dir)
        html = path.read_text(encoding="utf-8")
        self.assertIn(r"test\u003c/script", html)
        self.assertNotIn("<script>throw 1", html)
        self.assertNotIn("internal-path", html)
        self.assertNotIn("<script src=", html)
        self.assertIn("Pareto Explorer", html)
        self.assertIn("AI Search", html)
        self.assertIn(f"<span>{web90.VERSION}</span>", html)
        self.assertIn('id="tech-mode"', html)
        self.assertIn("Named corners", html)
        self.assertIn('name="macro"', html)
        self.assertIn('name="variant"', html)
        self.assertIn('name="effort"', html)
        self.assertIn('<option value="quality">', html)
        self.assertIn('<option value="fast">', html)
        self.assertIn('<option value="full" selected>', html)
        for variant in web90.SEARCH_VARIANTS:
            self.assertIn(f'<option value="{variant}"', html)
        self.assertNotIn("{{VERSION}}", html)
        self.assertNotIn("/*PAYLOAD*/", html)
        self.assertEqual(html, web90.render(self.run_dir).read_text(encoding="utf-8"))

    def test_legacy_report_keeps_its_version(self):
        path = self.run_dir / "reports/summary.json"
        old = dict(json.loads(path.read_bytes()), version="V90", kernel="V89", top="{{VERSION}}")
        path.write_text(json.dumps(old))
        text = web90.render(self.run_dir).read_text(encoding="utf-8")
        self.assertIn(f"<span>{web90.VERSION}</span>", text)
        self.assertIn('"version":"V90"', text)
        self.assertIn('"top":"{{VERSION}}"', text)
        self.assertEqual(json.loads(path.read_bytes()), old)

    def test_command(self):
        args = web90.command(self.root, self.request)
        self.assertIn("synth", args)
        self.assertNotIn("--variant", args)
        self.assertNotIn("--effort", args)
        for effort in ("quality", "fast", "standard", "high"):
            args = web90.command(self.root, {**self.request, "effort": effort})
            self.assertEqual(args.count("--effort"), 1)
            self.assertEqual(args[args.index("--effort") + 1], effort)
        args = web90.command(self.root, {**self.request, "period": "3.5, 4", "verify": "on"})
        for opt in ("explore", "--periods", "--verify"):
            self.assertIn(opt, args)
        for extra in [
            {"steps": 31},
            {"sdc": "user.sdc"},
            {"period": "nan"},
            {"period": "1 1"},
            {"output": "demo"},
            {"input": "../nand.txt"},
            {"top": "--help"},
            {"output": str(self.root / "abs")},
            {"threads": "128"},
            {"area": -1},
            {"variant": "--help"},
            {"variant": ["full"]},
            {"variant": ""},
            {"effort": ["fast"]},
            {"effort": "--help"},
        ]:
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                web90.command(self.root, {**self.request, **extra})

    def test_search_variants(self):
        (self.root / "cells.lib").touch()
        (self.root / "cells.toml").write_text('[technology]\nliberty = "cells.lib"\n')
        (self.root / "pipe.json").write_text("{}")
        (self.root / "pipe.sv").write_text("always_ff @(posedge clk) q <= d;")
        (self.root / "logic.sv").write_text("// always_ff\nassign q = a & b;")
        variants = ("full", "no_seeds", "no_path", "no_reward", "no_critical",
                    "no_sharing", "no_recovery", "no_compete", "no_both")
        self.assertEqual(web90.SEARCH_VARIANTS, variants)
        for variant in variants:
            request = {**self.request, "variant": variant}
            for options in [
                {"liberty": "cells.lib"}, {"corner": "tt=cells.lib", "period": "8 16"},
                {"technology": "cells.toml"}, {"input": "pipe.sv", "top": "pipe"},
                {"input": "pipe.json", "technology": "sky130hd"},
            ]:
                with self.subTest(variant=variant, options=options):
                    args = web90.command(self.root, {**request, **options})
                    self.assertEqual(args.count("--variant"), 1)
                    self.assertEqual(args[args.index("--variant") + 1], variant)
            for options in [{}, {"technology": "sky130hd"}, {"input": "logic.sv", "top": "logic"}]:
                with self.subTest(variant=variant, options=options):
                    if variant in ("no_sharing", "no_recovery"):
                        with self.assertRaisesRegex(ValueError, "explicit Liberty"):
                            web90.command(self.root, {**request, **options})
                    else:
                        args = web90.command(self.root, {**request, **options})
                        self.assertEqual(args[args.index("--variant") + 1], variant)

    def test_search_log_records_attempt_and_executed_operator(self):
        (self.run_dir / "schedule.csv").write_text(
            "period,step,arm,attempt,operator,edits,parent_step,private_path\n"
            "8,10,balanced,critical,cover,0,0,private\n"
            "8,12,sharing,recovery,recovery,2,7,private\n"
        )
        rows = web90.dataset(self.run_dir)["schedule"]
        self.assertEqual((rows[0]["attempt"], rows[0]["operator"]), ("critical", "cover"))
        self.assertEqual((rows[1]["arm"], rows[1]["operator"]), ("sharing", "recovery"))
        self.assertEqual((rows[1]["edits"], rows[1]["parent_step"]), ("2", "7"))
        self.assertNotIn("private_path", rows[1])

    @unittest.skipUnless(shutil.which("node"), "JavaScript runtime unavailable")
    def test_variant_hints(self):
        app = (web90.ASSETS / "app.js").read_text(encoding="utf-8")
        script = """
let zh = false;
const elements = {
  variant: {setCustomValidity(msg) {this.error = msg;}},
  "tech-mode": {}, "variant-hint": {}, submit: {elements: {input: {}}},
};
const $ = id => elements[id];
""" + app[app.index("const tr ="):app.index("const walker =")] + \
            app[app.index("function updateVariant("):app.index("function selectTechnology(")] + """
function hint(variant, tech, input, chinese) {
  zh = chinese;
  $("variant").value = variant;
  $("tech-mode").value = tech;
  $("submit").elements.input.value = input;
  updateVariant();
  return [$("variant-hint").textContent, $("variant").error];
}
console.log(JSON.stringify([
  hint("no_sharing", "", "demo/nand.txt", false),
  hint("no_sharing", "corner", "demo/nand.txt", true),
  hint("no_recovery", "", "reference_nand.v", true),
  hint("no_recovery", "", "pipe.sv", true),
  hint("full", "", "nand.txt", false),
]));
"""
        result = subprocess.run(["node"], input=script, capture_output=True, encoding="utf-8",
                                timeout=10, check=True)
        rows = json.loads(result.stdout)
        self.assertIn("explicit Liberty", rows[0][1])
        self.assertIn("共享", rows[1][0])
        self.assertIn("工艺库", rows[2][1])
        self.assertEqual([rows[i][1] for i in (1, 3, 4)], ["", "", ""])
        self.assertIn("full", rows[4][0])

    def test_symlink(self):
        try:
            (self.root / "indirect").symlink_to(self.run_dir, target_is_directory=True)
        except OSError:
            self.skipTest("directory links unavailable")
        with self.assertRaises(ValueError):
            web90.relative(self.root, "indirect/other")
        (self.run_dir / "slow.lib").touch()
        with self.assertRaises(ValueError):
            web90.command(self.root, {**self.request, "liberty": "indirect/slow.lib"})
        with self.assertRaises(ValueError):
            web90.command(self.root, {**self.request, "macro": "indirect/slow.lib"})
        (self.run_dir / "points.csv").symlink_to(self.root / "nand.txt")
        with self.assertRaises(ValueError):
            web90.dataset(self.run_dir)

    def test_library_inputs(self):
        names = ["cells/first part.lib", "cells/other.lib.gz"]
        (self.root / "cells").mkdir()
        for name in names:
            (self.root / name).touch()
        a, b = [str(self.root / name) for name in names]
        self.assertEqual(
            web90.technology_args(self.root, {"liberty": "\n".join(names)}),
            ["--liberty", a, "--liberty", b],
        )
        body = {**self.request, "corner": ["slow-40=" + names[0], "fast+25=" + names[1]]}
        command = web90.command(self.root, body)
        pos = command.index("--corner")
        self.assertEqual(command[pos:pos+4], ["--corner", "slow-40=" + a, "--corner", "fast+25=" + b])
        config = self.root / "cells" / "my tech.toml"
        config.write_text(
            '[technology]\nname="sample"\n'
            '[[technology.corners]]\nname="hot"\nliberty=["first part.lib","other.lib.gz"]\n'
            '[[technology.corners]]\nname="cold"\nliberty="other.lib.gz"\n'
        )
        args = web90.technology_args(self.root, {"technology": "cells/my tech.toml"})
        self.assertEqual(
            args,
            ["--technology-name", "sample", "--corner", "hot=" + a, "--corner", "hot=" + b,
             "--corner", "cold=" + b],
        )
        self.assertNotIn(str(config), args)
        config.write_text('[technology]\nliberty = ["first part.lib", "other.lib.gz"]\n')
        self.assertEqual(
            web90.technology_args(self.root, {"technology":"cells/my tech.toml"}),
            ["--technology-name", "custom", "--liberty", a, "--liberty", b],
        )

    def test_bad_library_inputs(self):
        (self.root / "valid.lib").touch()
        for opt in [
            {"technology": "missing.toml"},
            {"liberty": "valid.lib", "corner": "fast=valid.lib"},
            {"technology": "sky130hd", "liberty": "valid.lib"},
            {"liberty": ["valid.lib", "--help"]},
            {"liberty": []},
            {"liberty": "nand.txt"},
            {"corner": "broken"},
            {"corner": "-bad=valid.lib"},
            {"corner": "slow=../valid.lib"},
            {"corner": "slow=.hidden.lib"},
            {"corner": "fast=" + str(self.root / "valid.lib")},
            {"corner": "fast=valid.lib\nbad=unknown.lib"},
        ]:
            with self.subTest(opt=opt), self.assertRaises(ValueError):
                web90.command(self.root, {**self.request, **opt})
        (self.root / "tech").mkdir()
        cfg = self.root / "tech" / "config.toml"
        (self.root / "tech" / "ok.lib").touch()
        for invalid in ['library="nested.toml"', 'liberty="../valid.lib"', 'liberty=["ok.lib","../valid.lib"]']:
            cfg.write_text("[technology]\n" + invalid)
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                web90.command(self.root, {**self.request, "technology": "tech/config.toml"})
        for value in ['"../valid.lib"', '["ok.lib","../valid.lib"]', '[]', '""', 'false']:
            cfg.write_text('[[technology.corners]]\nname="slow"\nliberty=' + value)
            with self.subTest(value=value), self.assertRaises(ValueError):
                web90.command(self.root, {**self.request, "technology": "tech/config.toml"})

    def test_macro_files_and_hardware_json(self):
        (self.root / "unit.json").write_text('{"top":"unit"}')
        (self.root / "unit.sv").touch()
        (self.root / "cells").mkdir()
        names = ["cells/sram model.json", "cells/cache.lib", "cells/memory.lib.gz"]
        for name in names:
            (self.root / name).touch()
        body = {**self.request, "input": "unit.json", "macro": "\n".join(names)}
        args = web90.command(self.root, body)
        self.assertIn(str(self.root / "unit.json"), args)
        self.assertNotIn("--top", args)
        i = args.index("--macro")
        expected = [v for name in names for v in ("--macro", str(self.root / name))]
        self.assertEqual(args[i:i+len(expected)], expected)
        args = web90.command(self.root, {**body, "input": "unit.sv", "top": "unit"})
        self.assertIn("--top", args)
        with self.assertRaises(ValueError):
            web90.command(self.root, {**body, "input": "unit.sv"})
        for invalid in ["../unit.json", ".hidden.lib", "--name.lib", "unit.sv", "missing.json",
                        str(self.root / "unit.json"), [], [names[0], "not a path"]]:
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                web90.command(self.root, {**body, "macro": invalid})

    def test_macro_paths_in_technology_profile(self):
        folder = self.root / "cells"
        folder.mkdir()
        (folder / "sram.json").touch()
        (folder / "nominal.lib").touch()
        (self.root / "override.lib").touch()
        profile = folder / "demo.toml"
        base = '[technology]\nliberty = "nominal.lib"\n'
        profile.write_text(base + 'macros = ["sram.json"]\n')
        options = {"technology": "cells/demo.toml"}
        result = web90.technology_args(self.root, options)
        self.assertEqual(result[-2:], ["--macro", str(folder / "sram.json")])
        override = web90.technology_args(self.root, {**options, "macro": "override.lib"})
        self.assertEqual(override.count("--macro"), 1)
        self.assertEqual(override[-1], str(self.root / "override.lib"))
        profile.write_text(base + 'macros = ["../override.lib"]\n')
        with self.assertRaises(ValueError):
            web90.technology_args(self.root, options)

    def test_stateful_report_keeps_timing_scope(self):
        path = self.run_dir / "reports/summary.json"
        summary = json.loads(path.read_bytes())
        self.assertNotIn("state_summary", web90.dataset(self.run_dir)["summary"])
        summary["state_summary"] = dict(registers=8, memories=1, macro_instances=2,
                                        state_area=31.5, macro_area=100.125)
        summary["timing_scope"] = "combinational boundaries only"
        summary.update(meets_constraints=False, boundary_constraints_met=True,
                       full_timing_checked=False)
        path.write_text(json.dumps(summary))
        self.assertEqual(web90.dataset(self.run_dir)["summary"], summary)
        html = web90.render(self.run_dir).read_text(encoding="utf-8")
        self.assertIn('"macro_instances":2', html)
        self.assertIn('"timing_scope":"combinational boundaries only"', html)
        self.assertIn('"boundary_constraints_met":true', html)
        self.assertIn("Macro area", html)

    def test_cli_distinguishes_boundary_and_full_timing(self):
        summary = web90.dataset(self.run_dir)["summary"]
        summary.update(status="complete", executed=32, pareto_points=1,
                       elapsed_s=1.0, report="index.html")

        def report(**changes):
            text = io.StringIO()
            with patch("project90.execute", return_value=({**summary, **changes}, 0)), \
                    patch.object(cli, "diagnostics", return_value=nullcontext()), redirect_stdout(text):
                self.assertEqual(cli.main(["synth", "example.sv", "--top", "example"]), 0)
            return text.getvalue()

        self.assertIn("Constraints met | 32 steps", report())
        self.assertIn("Constraints unmet | 32 steps", report(meets_constraints=False))
        state = dict(state_summary={"registers": 1}, full_timing_checked=False,
                     meets_constraints=False, timing_scope="combinational boundaries only")
        for value, expected in [(True, "met"), (False, "unmet"), (None, "unavailable")]:
            result = report(**state, boundary_constraints_met=value)
            self.assertIn(f"Boundary constraints {expected} | combinational boundaries only", result)
            self.assertIn("Full timing unchecked", result)
        result = report(**state, timing_applicable=False, boundary_constraints_met=None)
        self.assertIn("No active timing endpoints", result)
        self.assertNotIn("setup ", result)
        self.assertIn("Full timing unchecked", result)

    @unittest.skipUnless(shutil.which("node"), "JavaScript runtime unavailable")
    def test_web_boundary_badge(self):
        # Exercise the same status formatter that the offline HTML embeds.
        app = (web90.ASSETS / "app.js").read_text(encoding="utf-8")
        formatter = app[app.index("function constraintStatus("):app.index("function overview(")]
        script = """
const tr = (en, zh) => en;
const badge = (text, ok) => [text, ok];
""" + formatter + """
const s = {state_summary: {registers: 1}, meets_constraints: false, area_met: true};
console.log(JSON.stringify([
  constraintStatus({...s, boundary_constraints_met: true}),
  constraintStatus({...s, boundary_constraints_met: false}),
  constraintStatus({...s, timing_applicable: false, boundary_constraints_met: null}),
  constraintStatus(s),
  constraintStatus({meets_constraints: true}),
]));
"""
        result = subprocess.run(["node"], input=script, capture_output=True, encoding="utf-8",
                                timeout=10, check=True)
        self.assertEqual(json.loads(result.stdout), [
            ["Boundary constraints met", True], ["Boundary constraints missed", False],
            ["No active timing endpoints", None],
            ["Boundary constraints unavailable", None], ["Constraints met", True],
        ])

    def test_multiple_corners(self):
        names = ["hot", "cold", "max-T", "lowV", "F+125"]
        data = {"corners": [{"corner": x, "delay_ns": i + 1} for i, x in enumerate(names)]}
        (self.run_dir / "reports/timing.json").write_text(json.dumps(data))
        self.assertEqual(web90.dataset(self.run_dir)["timing"], data)
        self.assertIn('"corner":"F+125"', web90.render(self.run_dir).read_text(encoding="utf-8"))

    def test_integrity(self):
        self.assertEqual(web90.download(self.run_dir, "p01"), web90.download(self.run_dir, None))
        (self.run_dir / "netlist/mapped.v").write_bytes(b"corrupted")
        for name in [None, "p02", "../mapped"]:
            with self.assertRaises(ValueError):
                web90.download(self.run_dir, name)

    def test_session(self):
        server = web90.ThreadingHTTPServer(("127.0.0.1", 0), web90.Handler)
        server.app = web90.Workspace(self.root)
        self.addCleanup(server.server_close)
        worker = threading.Thread(target=server.serve_forever, daemon=True)
        worker.start()
        self.addCleanup(server.shutdown)
        authority = f"127.0.0.1:{server.server_port}"
        headers = {
            "Origin": "http://" + authority,
            "X-LeanSynth-Token": server.app.token,
            "Content-Type": "application/json",
        }

        def post(route, body, **changed):
            conn = HTTPConnection(authority, timeout=5)
            try:
                conn.request("POST", route, json.dumps(body), {**headers, **changed})
                res = conn.getresponse()
                return res.status, res.read()
            finally:
                conn.close()

        for change in [{"Host": "example.invalid"}, {"Origin": "null"}, {"X-LeanSynth-Token": ""}]:
            self.assertEqual(post("/state", {}, **change)[0], 403)
        self.assertEqual(post("/open", {"output": "../demo"})[0], 400)
        self.assertEqual(post("/open", {"output": "demo"})[0], 200)
        self.assertEqual(post("/download", {"output": "demo", "candidate": "p01"})[0], 200)
        self.assertEqual(post("/download", {"output": "demo", "candidate": "../p01"})[0], 400)
        with patch.object(server.app, "worker"):
            self.assertEqual(post("/run", self.request)[0], 200)
            self.assertEqual(post("/run", self.request)[0], 400)
        self.assertEqual(json.loads(post("/state", {})[1])["phase"], "running")
