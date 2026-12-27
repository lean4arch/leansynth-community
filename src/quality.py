"""Full adaptive search with a project-local, arbitrary Liberty binding."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import math
import os
import shutil
import subprocess
import sys

import techcontext
import technology
from project90 import sha, read, rows, table, save
from release_version import VERSION


def _decode(src, design, cfg, catalog, work):
    import sequential
    inner = sequential.extract(src, design, cfg, work)
    if catalog.identity:
        return inner
    text = inner.read_text()
    raw = catalog.internalize(text)
    if catalog.export(raw) != text:
        raise ValueError("cell or pin decoding changed the implementation")
    result = work / "internal.v"
    result.write_text(raw)
    return result


def _replay(out, temp):
    import sequential
    from analysis90 import _timing
    info, choice = read(out / "summary.json"), read(out / "choice.json")
    design = out / "design"
    technology.check(design, info)
    context = techcontext.activate(design, info, temp / "tables")
    import cellcontext
    from map80 import prepare, score
    catalog = cellcontext.get()
    period = info["period_ns"]
    conf = prepare(temp, design / "constraints.sdc", period)
    subject = _decode(out / "mapped.v", design, info, catalog, temp)
    r = score(temp, choice["name"], choice["name"], "sta", subject, temp / "timing", conf)
    offset = sum(conf["constraints"][k] for k in ("in_max", "out_max", "setup"))
    r.update(period=period, slack=round(period - offset - r["worst"], 6),
             sha256=sha(out / "mapped.v"))
    if info.get("binding_sha256"):
        r["area"] += sequential.overhead(info)
    for key in ("sha256", "area", "worst", "drc", "slack", "hold",
                *(k for c in context.corners for k in (c, c + "_hold"))):
        if key == "sha256":
            if r[key] != choice[key]:
                raise ValueError("selected netlist changed")
        elif not math.isclose(float(choice[key]), r[key], abs_tol=1.1e-6, rel_tol=1.e-10):
            raise ValueError(f"timing replay mismatch in {key}")
    report = _timing(r, "Liberty NLDM reanalysis", temp / "sta", context.corners)
    for key in ("critical_corner", "hold_corner"):
        report[key] = context.views[report[key]]
    for key in ("critical_path", "hold_path"):
        for item in report[key]:
            item["cell"] = catalog.physical.get(item["cell"], item["cell"])
    for item in report["corners"]:
        item["corner"] = context.views[item["corner"]]
    report["corners"].sort(key=lambda c: info["corner_order"].index(c["corner"]))
    save(temp / "result.json", report)


def replay(out, info, choice):
    # Never rebind a library underneath process-global optimization caches.
    with TemporaryDirectory(dir=out) as tmp:
        job = subprocess.run([sys.executable, "-B", __file__, str(out.resolve()), str(Path(tmp).resolve())],
                             text=True, capture_output=True)
        if job.returncode:
            raise ValueError("NLDM replay failed: " + (job.stderr or job.stdout)[-1100:])
        return read(Path(tmp) / "result.json")


def _continue(cfg, design, raw, catalog, period, theorem=None):
    """Rebind previous physical candidates and rescore before starting new actions."""
    import search89
    import explore85
    from sdc77 import compile_sdc
    parent = Path(cfg["parent"])
    previous = read(parent / "summary.json")
    if (previous["period_ns"] != period or previous["input_sha256"] != cfg["nand_sha256"]
            or previous["sdc_sha256"] != cfg["sdc_sha256"]
            or previous.get("technology_sha256") != cfg["technology_sha256"]
            or sha(parent / "points.csv") != cfg["parent_population"]):
        raise ValueError("incompatible prior implementation")
    raw.mkdir()
    sdc = design / "constraints.sdc"
    constraints = compile_sdc(sdc, raw / "technology", str(period), top="block")["constraints"]
    baseline = rows(parent / "points.csv")
    top = baseline[0]["name"]
    start = search89.Search(raw / "base81", "block", top, top, (period,), sdc)
    for row in baseline:
        src = (parent.parents[1] / row["path"]).resolve(strict=True)
        if not src.is_relative_to(parent.resolve()) or sha(src) != row["sha256"]:
            raise ValueError("invalid incremental seed")
        d = raw / "seeds" / row["sha256"]
        d.mkdir(parents=True, exist_ok=True)
        local = d / "seed.v"
        if not local.exists():
            shutil.copyfile(src, local)
        start.candidate(row["mode"], _decode(local, design, cfg, catalog, d))
    for kind in search89.families(cfg["variant"]):
        explore85.gen((design / cfg["nand"]).resolve(), raw / "structures85" / kind,
                      constraints, (period,), kind)
    search89.scenario(raw / "work", raw, "block", top, top, (period,), sdc, start.log,
                      raw / "structures82", raw / "structures84", [raw / "structures85"],
                      cfg["variant"], cfg["steps"], theorem=theorem)


def run(cfg, index, dest, *, shared_cache=None):
    design = Path("design")
    technology.check(design, cfg)
    if cfg.get("direct_cover"):
        import techflow
        return techflow.run(cfg, index, dest)
    period = cfg["periods"][index]
    techcontext.activate(design, cfg, shared_cache or dest / "tables")
    import cellcontext
    import sequential
    import lean89
    from search89 import load
    catalog = cellcontext.get()
    if cfg.get("model"):
        os.environ["LEANSYNTH_MODEL"] = str(Path(cfg["model"]).resolve(strict=True))
    else:
        os.environ.pop("LEANSYNTH_MODEL", None)
    dest.mkdir()
    raw = dest / "quality"
    theorem = None
    if cfg.get("theorem", "off") != "off":
        from guided17 import GuidedPortfolio as Portfolio
        from archive18 import history
        theorem = Portfolio(design, cfg, raw, period)
        theorem.history = history(cfg, index)
    if cfg.get("parent"):
        _continue(cfg, design, raw, catalog, period, theorem)
    else:
        lean89.block(design / cfg["nand"], (design / "constraints.sdc").resolve(), raw,
                     period, cfg["variant"], cfg["steps"], theorem=theorem)
    stats = read(raw / "complete89.json")
    schedule = rows(raw / "schedule.csv")
    if not (0 < stats["steps"] == len(schedule) <= cfg["steps"]):
        raise ValueError("inconsistent search budget")
    suffix = sequential.wrapper(design, cfg) if cfg.get("binding_sha256") else b""
    extra = sequential.overhead(cfg) if suffix else 0
    materialized = {}

    def publish(row):
        key = row["sha256"]
        if key not in materialized:
            path = Path(row["path"]).resolve(strict=True)
            if not path.is_relative_to(raw.resolve()) or sha(path) != key:
                raise ValueError("invalid quality candidate")
            fingerprint = key
            if not catalog.identity or suffix:
                target = dest / "physical" / (key + ".v")
                target.parent.mkdir(exist_ok=True)
                target.write_bytes(catalog.export(path.read_text()).encode() + suffix)
                path = target.resolve()
                fingerprint = sha(path)
            materialized[key] = str(path.relative_to(Path.cwd())), fingerprint
        path, fingerprint = materialized[key]
        return dict(row, sha256=fingerprint, path=path, area=row["area"] + extra)

    for filename in ("points.csv", "submitted.csv", "early.csv", "checkpoint.csv", "front.csv"):
        if (raw / filename).exists():
            table(dest / filename, [publish(r) for r in load(raw / filename)])
    choice = publish(read(raw / "choice.json"))
    shutil.copyfile(choice["path"], dest / "mapped.v")
    save(dest / "choice.json", choice)
    shutil.copyfile(raw / "schedule.csv", dest / "schedule.csv")
    shutil.copyfile(raw / "complete89.json", dest / "complete89.json")
    summary = dict(version=VERSION, kernel="liberty", effort="quality", controller="adaptive",
                   input_sha256=cfg["nand_sha256"], nand_sha256=cfg["nand_sha256"],
                   sdc_sha256=cfg["sdc_sha256"], period_ns=period, variant=cfg["variant"],
                   budget=cfg["steps"], executed=stats["steps"], budget_unit="decisions",
                   initial_rows=stats["initial"], measured_rows=stats["rows"],
                   unique_netlists=stats["unique"], model_sha256=cfg.get("weights"),
                   schedule_sha256=sha(dest / "schedule.csv"), output_sha256=choice["sha256"],
                   area_um2=choice["area"], worst_ns=choice["worst"],
                   setup_slack_ns=choice["slack"], hold_slack_ns=choice["hold"],
                   electrical_violations=choice["drc"], **technology.identity(cfg))
    # Store features from the actual internal graph. A trainer may subsequently
    # consume logs from multiple unrelated catalogs in the same process.
    learned = next((row for row in schedule if row.get("context") and row.get("seed")), None)
    if learned:
        import encoder87
        seed = learned["seed"]
        image = next(Path(r["path"]) for r in rows(raw / "points.csv") if r["sha256"] == seed)
        if sha(image) != seed:
            raise ValueError("training seed changed")
        save(dest / "graph.json", dict(seed=seed, graph=encoder87.graph(image).tolist()))
        summary["graph_sha256"] = sha(dest / "graph.json")
    if theorem is not None:
        save(dest / "theorem.json", theorem.report(schedule, choice))
        summary.update(theorem=theorem.mode, theorem_disable=theorem.disable,
                       theorem_sha256=sha(dest / "theorem.json"))
    save(dest / "summary.json", summary)


if __name__ == "__main__":
    _replay(Path(sys.argv[1]), Path(sys.argv[2]))
