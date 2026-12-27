"""Run with "$root/python3" -B test_deploy.py "$root" on Linux."""

import argparse
import hashlib
from http.client import HTTPConnection
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


def check(ok, detail):
    if not ok:
        raise RuntimeError(str(detail))


def inventory(folder):
    return {
        str(p.relative_to(folder)): (s.st_size, s.st_mtime_ns, s.st_mode)
        for p in folder.rglob("*")
        for s in [p.lstat()]
    }


def gui(cli, work, digest):
    log = work / "gui.log"
    with (
        log.open("wb") as stream,
        subprocess.Popen(
            [cli, "gui", ".", "--no-open"],
            cwd=work,
            stdout=stream,
            stderr=subprocess.STDOUT,
        ) as server,
    ):
        try:
            until = time.monotonic() + 30
            while True:
                lines = log.read_text(errors="replace")
                match = re.search(r"http://127\.0\.0\.1:(\d+)/#([A-Za-z0-9_-]+)", lines)
                if match:
                    break
                check(
                    server.poll() is None and time.monotonic() < until,
                    "GUI did not start\n" + lines,
                )
                time.sleep(0.05)
            port, token = match.groups()
            authority = f"127.0.0.1:{port}"

            def request(route, body=None):
                conn = HTTPConnection(authority, timeout=10)
                try:
                    if body is None:
                        conn.request("GET", route)
                    else:
                        conn.request(
                            "POST",
                            route,
                            json.dumps(body),
                            {
                                "Origin": "http://" + authority,
                                "X-LeanSynth-Token": token,
                                "Content-Type": "application/json",
                            },
                        )
                    res = conn.getresponse()
                    data = res.read()
                    check(res.status == 200, (route, res.status, data[:200]))
                    return data
                finally:
                    conn.close()

            page = request("/")
            check(b"Pareto Explorer" in page and b"/*PAYLOAD*/" not in page, "GUI assets")
            view = json.loads(request("/open", {"output": "xor"}))
            check(view["summary"]["output_sha256"] == digest and view["front"], "GUI results")
            netlist = request("/download", {"output": "xor"})
            check(hashlib.sha256(netlist).hexdigest() == digest, "GUI download")
            print("GUI page, authenticated report and netlist download passed", flush=True)
        finally:
            server.terminate()
            try:
                server.wait(5)
            except subprocess.TimeoutExpired:
                server.kill()


def exercise(root, work):
    cli = root / "leansynth"
    python = root / "python3" if (root / "python3").exists() else sys.executable
    tclsh = root / "tclsh" if (root / "tclsh").exists() else "tclsh"

    def invoke(*args):
        p = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=900)
        check(p.returncode == 0, (args, p.returncode, p.stdout[-1000:], p.stderr[-3000:]))
        return p.stdout.strip()

    def run(*args):
        return json.loads(invoke(cli, "--json", *args))

    version = invoke(cli, "--version")
    check(version == "LeanSynth 1.8.0", version)
    check(run("--version") == {"version": "1.8.0", "kernel": "V89"}, version)
    info = run("doctor", "--strict")
    check(info["ready"] and info["rtl"] and info["kernel"] == "V89", info)
    check(run("prepare")["ready"], "prebuilt timing cache")
    print(version, "doctor and prepare passed", flush=True)

    invoke(
        root / "lean/.lake/build/bin/leansynth-frontend", "native-asic",
        root / "lean/examples/selector.sv", "--top", "selector",
        "--out-dir", "frontend", "--nand-only",
    )
    check((work / "frontend/reference_nand.v").is_file(), "LeanSynth frontend")
    print("LeanSynth frontend NAND export passed", flush=True)

    example = root / "examples/state"
    for design, option, key in [
        ("pipeline", [], "registers"),
        ("scratchpad", ["--macro", example / "demo_banked_macro.json"], "macro_instances"),
    ]:
        state = run("synth", example / (design + ".json"), "--period", "16",
                    "--liberty", next((root / "src/nldm").glob("*__tt*.lib")),
                    "--verify", "-o", design, *option)
        check(state["state_summary"][key] == 4 and state["verification"] == "pass", design)
        check(run("sta", design)["full_timing_checked"] is False, "state timing scope")
    print("Register mapping and banked SRAM binding passed", flush=True)

    # Frozen reference observations at 16 ns and 48 decisions.
    def synth(name, source, expected, vectors, *args):
        s = run(
            "synth",
            root / source,
            *args,
            "--period",
            "16",
            "--steps",
            "48",
            "--require-timing",
            "--verify",
            "--output",
            name,
        )
        check(
            s["status"] == "complete"
            and s["meets_constraints"]
            and s["verification"] == "pass"
            and s["budget"] == 48,
            s,
        )
        actual = (round(s["area_um2"], 4), round(s["worst_ns"], 6), round(s["hold_slack_ns"], 6))
        check(actual == expected, (name, actual, expected))
        result = json.loads((work / name / "verification/result.json").read_bytes())
        check(result["method"] == "exhaustive" and result["vectors"] == vectors, result)
        netlist = (work / name / "netlist/mapped.v").read_bytes()
        check(hashlib.sha256(netlist).hexdigest() == s["output_sha256"], name)
        print(name, actual, "vectors", vectors, "SHA256", s["output_sha256"], flush=True)
        return s

    xor = synth("xor", "examples/xor/nand.txt", (8.7584, 0.635557, 0.052176), 4)
    corners = []
    for view in ("tt", "ss", "ff"):
        lib = next((root / "src/nldm").glob(f"*__{view}*.lib"))
        corners.extend(("--corner", f"{view}={lib}"))
    explicit = synth("quality", "examples/xor/nand.txt",
                     (8.7584, 0.635557, 0.052176), 4, *corners)
    check(explicit["effort"] == "quality" and explicit["kernel"] == "liberty", explicit)
    check(explicit["output_sha256"] == xor["output_sha256"], "bundled/quality replay")
    engine = json.loads((work / "quality/runs/p0/summary.json").read_bytes())
    check(engine["controller"] == "adaptive" and engine["budget_unit"] == "decisions"
          and engine["initial_rows"] > 0, engine)
    repeated = run("sta", "quality")
    check(repeated["worst_ns"] == explicit["worst_ns"] and
          repeated["output_sha256"] == explicit["output_sha256"], "portable quality STA")
    fast = run("synth", root / "examples/xor/nand.txt", "--effort", "fast", *corners,
               "--period", "16", "--steps", "48", "--verify", "--output", "fast")
    check(fast["effort"] == "fast" and fast["executed"] == 48
          and fast["verification"] == "pass", fast)
    check(run("sta", "fast")["output_sha256"] == fast["output_sha256"], "portable fast STA")
    print("Quality controller, explicit Liberty replay and fast search passed", flush=True)
    rtl = synth(
        "selector",
        "lean/examples/selector.sv",
        (11.2608, 0.795889, 0.102904),
        8,
        "--top",
        "selector",
    )

    tcl = work / "verify deployment.tcl"
    tcl.write_text(
        "lappend auto_path [lindex $argv 0]\n"
        "package require leansynth 90.0\n"
        "puts [dict get [::leansynth::sta xor] worst_ns]\n"
    )
    check(float(invoke(tclsh, tcl, root / "tcl")) == xor["worst_ns"], "Tcl STA")
    sdk = (
        "import sys, json; sys.path.insert(0, sys.argv[1]); import leansynth; "
        "print(json.dumps(leansynth.verify('selector')))"
    )
    verified = json.loads(invoke(python, "-B", "-c", sdk, root / "python"))
    check(
        verified["status"] == "pass" and verified["output_sha256"] == rtl["output_sha256"], verified
    )
    print("Tcl STA and Python verification passed", flush=True)
    gui(cli, work, xor["output_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    package = parser.parse_args().directory.resolve(strict=True)
    before = inventory(package)
    with TemporaryDirectory(prefix="LeanSynth deployment ") as scratch:
        exercise(package, Path(scratch).resolve())
    after = inventory(package)
    changed = sorted(p for p in before.keys() | after.keys() if before.get(p) != after.get(p))
    check(not changed, f"Installation changed: {changed[:10]}")
    print("RELEASE_DEPLOY_PASS")
