"""V89 compatibility driver shared by new projects and legacy block invocations."""

import argparse
import json
import math
import os
from pathlib import Path
import shutil
import sys
import hashlib
import re


def overrides():
    knobs = {k: v for k, v in os.environ.items() if re.match(r"LS\d+_", k) and k != "LS80_CACHE"}
    return hashlib.sha256(json.dumps(knobs, sort_keys=True).encode()).hexdigest() if knobs else None


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
os.environ.setdefault("LS80_CACHE", str(ROOT / "build/cache"))


def check_tools(custom=False):
    if not __debug__:
        raise RuntimeError("LeanSynth requires Python assertions")
    if os.name != "posix":
        raise RuntimeError("native synthesis requires Linux, see README.md")
    import resource

    if custom:
        if not all(os.access(HERE / "bin" / x, os.X_OK) for x in ("techmap", "phase_generic")) or not shutil.which("tclsh"):
            raise RuntimeError("Liberty mapper or tclsh unavailable. Run make generic")
        return

    missing = [x for x in ("g++", "tclsh") if not shutil.which(x)]
    if missing:
        raise RuntimeError("missing system tools: " + ", ".join(missing))
    tools = ["bin/phase" + t for t in ("77", "79", "80", "81", "82", "84", "85")]
    if not all(os.access(HERE / n, os.X_OK) for n in [*tools, "timing/sta77"]):
        raise RuntimeError("native helpers are missing, run make in the repository")
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    goal = 256 * 1024**2
    if soft != resource.RLIM_INFINITY and soft < goal:
        resource.setrlimit(resource.RLIMIT_STACK, (goal if hard < 0 else min(goal, hard), hard))


def positive_ns(value):
    p = float(value)
    if not math.isfinite(p) or p <= 0:
        raise argparse.ArgumentTypeError("period must be finite and positive")
    return p


def run(args):
    import lean89
    from search89 import load, pareto, sha, write

    src = args.input.resolve(strict=True)
    sdc = args.sdc.resolve(strict=True)
    out = args.output.absolute()
    if out.exists() or out.is_symlink():
        raise FileExistsError(f"output already exists: {out}")
    if not (src.name == "nand.txt" or src.suffix == ".v"):
        raise ValueError("expected nand.txt or a native .v NAND image")
    if args.model:
        model = args.model.resolve(strict=True)
        (model / "deploy.json").resolve(strict=True)
        (model / "calibration.json").resolve(strict=True)
        os.environ["LEANSYNTH_MODEL"] = str(model)
    else:
        os.environ.pop("LEANSYNTH_MODEL", None)
    if getattr(args, "parent", None):
        if sha(args.parent / "points.csv") != args.population or json.loads(
            (args.parent / "summary.json").read_bytes()
        )["input_sha256"] != sha(src):
            raise ValueError("incremental seed or design changed")
        refine(args.parent, sdc, out, args.period, args.variant, args.steps)
    else:
        lean89.block(src, sdc, out, args.period, args.variant, args.steps)
    choice = json.loads((out / "choice.json").read_bytes())
    if choice["sha256"] != sha(out / "mapped.v"):
        raise ValueError("selected output digest mismatch")
    closed = choice["slack"] >= 0 and choice["hold"] >= 0 and choice["drc"] == 0
    stats = json.loads((out / "complete89.json").read_bytes())
    # These are measured by the internal engine only, not external signoff.
    points = pareto(load(out / "submitted.csv"))
    if points:
        write(out / "pareto.csv", points)
    report = dict(
        input_sha256=sha(src),
        sdc_sha256=sha(sdc),
        output_sha256=choice["sha256"],
        period_ns=args.period,
        area_um2=choice["area"],
        worst_ns=choice["worst"],
        setup_slack_ns=choice["slack"],
        hold_slack_ns=choice["hold"],
        electrical_violations=choice["drc"],
        meets_constraints=closed,
        variant=args.variant,
        budget=args.steps,
        executed=stats["steps"],
        pareto_points=len(points),
        prior="local" if args.model else "online",
        overrides_sha256=overrides(),
        model_sha256=(
            {k: sha(model / k) for k in ("deploy.json", "calibration.json")} if args.model else None
        ),
    )
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def refine(parent, sdc, out, period, variant, steps):
    """Spend one more V89 decision budget on a previous measured population."""
    import search89

    prior = json.loads((parent / "summary.json").read_bytes())
    if prior["period_ns"] != period or prior["sdc_sha256"] != search89.sha(sdc):
        raise ValueError("incremental constraints changed")
    rows = search89.load(parent / "points.csv")
    out.mkdir(parents=True)
    seeds = out / "base81"
    seeds.mkdir()
    for r in rows:
        source = Path(r["path"])
        if not source.is_absolute():
            source = parent.parents[1] / source
        if not source.resolve().is_relative_to(parent):
            raise ValueError("seed outside parent run")
        local = seeds / (r["sha256"] + ".v")
        if not local.exists():
            shutil.copyfile(source, local)
        r["path"] = str(local.relative_to(Path.cwd()))
    shutil.copytree(parent / "structures85", out / "structures85")
    name = rows[0]["name"]
    search89.scenario(
        out / "work",
        out,
        "block",
        name,
        name,
        (period,),
        sdc,
        rows,
        out / "structures82",
        out / "structures84",
        [out / "structures85"],
        variant,
        steps,
    )


if __name__ == "__main__":
    # One interpreter per period keeps the process-local model and caches isolated.
    from types import SimpleNamespace

    cfg = json.loads(Path("checkpoints/project.json").read_bytes())
    check_tools(bool(cfg.get("views")))
    index = int(sys.argv[1])
    if cfg.get("views"):
        if cfg.get("effort") == "quality":
            check_tools()
            import quality
            quality.run(cfg, index, Path(sys.argv[2]))
        else:
            import techflow
            techflow.run(cfg, index, Path(sys.argv[2]))
        sys.exit(0)
    run(
        SimpleNamespace(
            input=Path("design") / cfg["nand"],
            sdc=Path("design/constraints.sdc"),
            model=Path(cfg["model"]) if cfg["model"] else None,
            period=cfg["periods"][index],
            output=Path(sys.argv[2]),
            variant=cfg["variant"],
            steps=cfg["steps"],
            parent=Path(cfg["parent"]) if cfg.get("parent") else None,
            population=cfg.get("parent_population"),
        )
    )
