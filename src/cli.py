"""Synthesize circuits and inspect technology-mapped results."""

import argparse
from contextlib import contextmanager, redirect_stdout
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys
import traceback

import engine90 as engine
from engine90 import HERE, ROOT, positive_ns
from release_version import KERNEL, VERSION

VARIANTS = ("full", "no_seeds", "no_path", "no_reward",  "no_critical", "no_sharing", "no_recovery", "no_compete", "no_both", "v86_long", "v87_long", "v88_long")
FRONTEND = ROOT / "lean/.lake/build/bin/leaneda_native_v76"


def doctor():
    checks = {
        "linux": sys.platform.startswith("linux"),
        "python": sys.version_info >= (3, 10),
        "assertions": __debug__,
        "numpy": importlib.util.find_spec("numpy") is not None,
        "toml": any(importlib.util.find_spec(n) for n in ("tomllib", "tomli")),
        "g++": bool(shutil.which("g++")),
        "tclsh": bool(shutil.which("tclsh")),
        "native": all(
            os.access(HERE / n, os.X_OK)
            for n in ["timing/sta77", "bin/techmap", *["bin/phase" + p for p in "77 79 80 81 82 84 85".split()]]
        ),
    }
    return dict(
        version=VERSION,
        kernel=KERNEL,
        ready=all(checks.values()),
        checks=checks,
        rtl=os.access(FRONTEND, os.X_OK),
        abc=bool(shutil.which("yosys-abc") or shutil.which("berkeley-abc")),
        advice="Install requirements.txt and run make for blocks. Run make lean for RTL.",
    )


class Parser(argparse.ArgumentParser):
    def error(self, message):
        if "--json" in sys.argv:
            raise ValueError(message)
        super().error(message)


@contextmanager
def diagnostics(silent):
    """Include native children that bypass Python's stdout in the log stream."""
    sys.stdout.flush()
    original = os.dup(1)
    with open(os.devnull, "w") as sink:
        stream = sink if silent else sys.stderr
        try:
            os.dup2(stream.fileno(), 1)
            with redirect_stdout(stream):
                yield
        finally:
            stream.flush()
            os.dup2(original, 1)
            os.close(original)


def main(argv):
    flags = Parser(add_help=False, allow_abbrev=False)
    flags.add_argument("--json", action="store_true", help="one JSON object on stdout")
    level = flags.add_mutually_exclusive_group()
    level.add_argument("--quiet", "-q", action="store_true")
    level.add_argument("--verbose", "-v", action="store_true")
    flags.add_argument("--log-level", choices=("debug", "info", "warning", "error"), default="info")
    flags.add_argument("--no-color", action="store_true")
    g, rest = flags.parse_known_args(argv)
    if g.json and rest == ["--version"]:
        print(json.dumps({"version": VERSION, "kernel": KERNEL}))
        return 0
    p = Parser(
        prog="leansynth",
        description=f"LeanSynth {VERSION}. {__doc__}",
        parents=[flags],
        allow_abbrev=False,
    )
    p.add_argument("--version", action="version", version=f"LeanSynth {VERSION}")
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("doctor", help="check native tools and optional RTL support").add_argument(
        "--strict", action="store_true"
    )
    sub.add_parser("prepare", help="build optimizer and timing tables")
    b = sub.add_parser("block", help="map a NAND graph and write the block results")
    import technology
    technology.arguments(b)
    b.add_argument("input", type=Path)
    b.add_argument("output", type=Path)
    b.add_argument("--period", type=positive_ns, required=True)
    b.add_argument("--sdc", type=Path, default=HERE / "block.sdc")
    b.add_argument(
        "--variant", choices=VARIANTS, default="full", metavar="VARIANT",
        help="search configuration: full, no_critical, no_sharing, no_recovery, no_compete or no_both",
    )
    b.add_argument("--steps", type=int, choices=(32, 48), default=48)
    b.add_argument("--effort", choices=("quality", "fast", "standard", "high"))
    b.add_argument("--model", type=Path)
    b.add_argument("--require-timing", action="store_true")
    t = sub.add_parser("train", help="fit a local graph prior from completed runs")
    t.add_argument("output", type=Path)
    t.add_argument("runs", type=Path, nargs="+")
    from project90 import arguments, theorem_arguments

    theorem_arguments(b)
    arguments(sub)
    a = p.parse_args(rest)
    color = sys.stderr.isatty() and not (g.no_color or g.json or "NO_COLOR" in os.environ)

    def progress(message):
        if not g.quiet and g.log_level not in ("warning", "error"):
            prefix = "\033[36mLeanSynth\033[0m" if color else "LeanSynth"
            print(prefix, message, file=sys.stderr, flush=True)

    status = 0
    with diagnostics(g.quiet or g.log_level in ("warning", "error")):
        if a.command == "doctor":
            result = doctor()
            status = 2 if a.strict and not result["ready"] else 0
        elif a.command == "train":
            def training_folder(d):
                ref = d / "checkpoints/selected.json"
                if not ref.exists():
                    return d
                selected = d / json.loads(ref.read_bytes())["engine"]
                if not selected.resolve().is_relative_to(d.resolve()):
                    raise ValueError("invalid run path")
                return selected

            sources = [training_folder(d) for d in a.runs]
            reports = [json.loads((d / "summary.json").read_bytes()) for d in sources]
            if any(r.get("technology_sha256") and r.get("controller") != "adaptive"
                   for r in reports):
                from techprior import train
            else:
                from fit_prior import train
            train(a.output, sources)
            result = {"model": str(a.output), "graphs": len(a.runs)}
        elif a.command == "prepare":
            engine.check_tools()
            import polish80

            polish80.prepare()
            result = {"ready": True}
        elif a.command == "block" and a.macro:
            raise ValueError("use synth or explore for memory designs")
        elif a.command == "block" and a.effort != "fast" and not (a.liberty or a.corner or a.technology_name or a.macro
                                           or a.technology not in (None, technology.BUILTIN)):
            if a.theorem not in (None, "off") or a.theorem_disable not in (None, "none"):
                raise ValueError("theorem search requires Liberty views and --effort quality")
            if a.variant in ("no_sharing", "no_recovery"):
                raise ValueError("this ablation requires a Liberty profile or explicit corner")
            engine.check_tools()
            result = engine.run(a)
            status = 3 if a.require_timing and not result["meets_constraints"] else 0
        else:
            from project90 import execute

            result, status = execute(a, progress, g.verbose or g.log_level == "debug")
    if g.json or not g.quiet:
        if g.json or a.command == "block":
            print(json.dumps(result, indent=None if g.json else 2, allow_nan=False))
        elif a.command == "doctor":
            for k, v in {
                **result["checks"],
                "RTL frontend": result["rtl"],
                "optional ABC": result["abc"],
            }.items():
                print(f"{k:18} {'ok' if v else 'unavailable'}")
            print(result["advice"])
        elif a.command == "prepare":
            print("Ready for synthesis.")
        elif a.command in ("synth", "run", "explore", "resume", "optimize"):
            if result.get("state_summary"):
                met = result.get("boundary_constraints_met")
                outcome = "unavailable" if met is None else (
                    "met" if met and result.get("area_met", True) else "unmet"
                )
                scope = result.get("timing_scope", "combinational boundaries only")
                constraints = f"Boundary constraints {outcome} | {scope} | Full timing unchecked"
            else:
                constraints = f"Constraints {'met' if result['meets_constraints'] else 'unmet'}"
            timing = "No active timing endpoints" if result.get("timing_applicable") is False else (
                f"{result['worst_ns']:.6f} ns  setup {result['setup_slack_ns']:+.6f} ns  "
                f"hold {result['hold_slack_ns']:+.6f} ns"
            )
            print(f"{result['status']}  {result['top']}  {result['area_um2']:.4f} "
                  f"{result.get('area_unit', 'um^2')}  {timing}")
            print(
                f"{constraints} | {result['executed']} steps | {result['pareto_points']} Pareto points | {result['elapsed_s']:.2f} s"
            )
            print(result["report"])
        else:
            print(json.dumps(result, indent=2, allow_nan=False))
    return status


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except KeyboardInterrupt:
        print("Interrupted. Use resume on the project directory.", file=sys.stderr)
        sys.exit(130)
    except Exception as exc:
        if "--verbose" in sys.argv or "debug" in sys.argv or "-v" in sys.argv:
            traceback.print_exc()
        message = str(exc) or repr(exc)
        if isinstance(exc, ModuleNotFoundError):
            message += ". Install requirements.txt in the selected Python environment."
        print("leansynth:", message, file=sys.stderr)
        if "--json" in sys.argv:
            print(json.dumps({"error": message}))
        sys.exit(2)
