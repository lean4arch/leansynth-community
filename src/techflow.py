"""Liberty-backed project execution, independent of any installed PDK."""

import math
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from project90 import read, rows, save, sha, table
from release_version import VERSION
from sdc77 import compile_sdc
import techmap
import technology


def load(path):
    data = rows(path)
    for item in data:
        for key in ("period", "area", "worst", "slack", "hold"):
            item[key] = float(item[key])
            if not math.isfinite(item[key]):
                raise ValueError("invalid candidate measurement")
        item["drc"] = int(item["drc"])
    return data


def rank(row):
    return (row["drc"], max(0, -row["hold"]), max(0, -row["slack"]),
            row["area"], row["worst"], row["mode"])


def pareto(data):
    result = []
    for item in sorted(data, key=lambda r: (r["area"], r["worst"], r["period"], r["mode"])):
        if item["hold"] >= 0 and item["drc"] == 0:
            if not result or item["worst"] < result[-1]["worst"]:
                result.append(item)
    return result


def remeasure(net, design, cfg, params, work):
    if not cfg.get("binding_sha256"):
        return techmap.retime(net, design / "library.db", params, work)
    import sequential
    with TemporaryDirectory(dir=work) as tmp:
        inner = sequential.extract(net, design, cfg, Path(tmp))
        r = techmap.retime(inner, design / "library.db", params, Path(tmp))
    r["area"] += sequential.overhead(cfg)
    r.update(path=str(net.resolve()), sha256=sha(net))
    r["timing"].update(area_um2=r["area"], output_sha256=r["sha256"],
                       timing_scope=sequential.SCOPE, full_timing_checked=False)
    return r


def retime(out):
    info = read(out / "summary.json")
    design = out / "design"
    technology.check(design, info)
    net = out / "mapped.v"
    sdc = design / "constraints.sdc"
    if sha(net) != info["output_sha256"] or sha(sdc) != info["sdc_sha256"]:
        raise ValueError("netlist or SDC digest mismatch")
    choice = read(out / "choice.json")
    if choice["sha256"] != info["output_sha256"] or choice["period"] != info["period_ns"]:
        raise ValueError("timing selection mismatch")
    if info.get("effort") == "quality" and not info.get("direct_cover"):
        import quality
        return enrich(quality.replay(out, info, choice), info)
    with TemporaryDirectory(dir=out) as tmp:
        d = Path(tmp)
        compile_sdc(sdc, d, str(info["period_ns"]))
        r = remeasure(net, design, info, d / "timing.params", d)
        for field in ("area", "worst", "slack", "hold", "drc"):
            if not math.isclose(float(choice[field]), r[field], rel_tol=1e-6, abs_tol=1e-6):
                raise ValueError(f"timing replay mismatch in {field}")
        return enrich(r["timing"], info)


def enrich(timing, info):
    timing.setdefault("source", "Liberty NLDM")
    timing.setdefault("critical_path", [])
    timing.setdefault("hold_path", [])
    timing.update(technology_sha256=info["technology_sha256"], technology=info["technology"])
    if [r["corner"] for r in timing["corners"]] != info["corner_order"]:
        raise ValueError("timing corner identity mismatch")
    if info.get("binding_sha256"):
        # A pure memory wrapper has a constant placeholder output. Keep the
        # numeric fields for existing clients and explicitly mark the absence
        # of measured slack. The search budget is not a timing measurement.
        import sequential
        timing.update(timing_scope=sequential.SCOPE, full_timing_checked=False)
        empty = info["state_summary"].get("no_combinational_outputs", False)
        active = any(c.get("setup_active", 1) or c.get("hold_active", 1) for c in timing["corners"])
        timing["timing_applicable"] = bool(active and not empty)
    return timing


def inherit(cfg, dest, period, params):
    if not cfg.get("parent"):
        return []
    parent = Path(cfg["parent"])
    root = parent.parent.parent
    meta = read(parent / "summary.json")
    if (meta.get("technology_sha256") != cfg["technology_sha256"]
            or meta["input_sha256"] != cfg["nand_sha256"]
            or meta["sdc_sha256"] != cfg["sdc_sha256"] or meta["period_ns"] != period
            or sha(parent / "points.csv") != cfg["parent_population"]):
        raise ValueError("incremental design, technology, population or constraints changed")
    seeds = dest / "seeds"
    seeds.mkdir()
    previous = []
    for point in load(parent / "points.csv"):
        src = (root / point["path"]).resolve(strict=True)
        if not src.is_relative_to(parent.resolve()) or sha(src) != point["sha256"]:
            raise ValueError("invalid incremental input")
        copy = seeds / (point["sha256"] + ".v")
        shutil.copyfile(src, copy)
        r = remeasure(copy, Path("design"), cfg, params, dest)
        r.update(mode="inherited", path=str(copy.resolve()))
        previous.append(r)
    return previous


def run(cfg, index, dest):
    design = Path("design")
    technology.check(design, cfg)
    image = design / cfg["nand"]
    period = cfg["periods"][index]
    dest.mkdir()
    lib = design / "library.db"
    compile_sdc(design / "constraints.sdc", dest / "timing", str(period))
    params = dest / "timing/timing.params"
    previous = inherit(cfg, dest, period, params)
    variant = cfg["variant"]
    if cfg.get("direct_cover") and variant in ("no_seeds", "no_path", "no_reward"):
        # No action queue exists for an alias or a constant.
        variant = "full"
    if variant not in ("full", "no_critical", "no_sharing", "no_recovery", "no_compete", "no_both"):
        raise ValueError("unsupported Liberty search variant")
    seed = cfg.get("inherited_budget", 0)
    if cfg.get("seed_sha256"):
        seed ^= int(cfg["seed_sha256"][:7], 16)
    options = {}
    if cfg.get("model"):
        from techprior import policy
        options["model"] = policy(cfg["model"], techmap.ARMS, cfg["weights"]["policy.json"])
    import portfolio
    graphs = None
    if cfg.get("structures_sha256"):
        graphs = portfolio.restore(image, design / "structures", cfg["structures_sha256"])
    trials = portfolio.map_design(image, lib, params, dest / "maps", cfg["steps"], variant,
                                  seed, graphs=graphs, history=previous if not cfg.get("binding_sha256") else (),
                                  **options)
    if cfg.get("binding_sha256"):
        import sequential
        suffix = sequential.wrapper(design, cfg)
        seen = {}
        for r in trials:
            r["area"] += sequential.overhead(cfg)
            if r.get("path"):
                path = Path(r["path"])
                if path not in seen:
                    with path.open("ab") as f:
                        f.write(suffix)
                    seen[path] = sha(path)
                r["sha256"] = seen[path]
    from techprior import imported
    schedule = []
    for i, item in enumerate(trials, 1):
        external = imported(item.get("route", "original"))
        arm = "imported" if external else item.get("action", item["mode"])
        model = "imported" if external else "transfer" if options else "normalized"
        schedule.append(dict(step=i, arm=arm,
                             route=item.get("route", "original"), edit_depth=item.get("edit_depth", 0),
                             hold_pads=item.get("hold_pads", 0), fixed_gain=item.get("fixed_gain", 0),
                             prediction=item.get("prediction", ""),
                             reward=item.get("reward", 0), added=int(bool(item.get("path"))),
                             decision=item["mode"], operator=item.get("operator", "cover"),
                             attempt=item.get("attempt", "cover"), edits=item.get("edits", 0),
                             parent_step=item.get("parent_step", 0), model=model, area=item["area"],
                             worst=item["worst"], slack=item["slack"], hold=item["hold"],
                             drc=item["drc"]))
    points = {}
    for r in previous + trials:
        if not r.get("path"):
            continue
        source = Path(r["path"]).resolve(strict=True)
        if not source.is_relative_to(dest.resolve()) or sha(source) != r["sha256"]:
            raise ValueError("invalid native candidate")
        pt = {key: r[key] for key in ("area", "worst", "slack", "hold", "drc", "mode", "sha256")}
        pt.update(period=period, name=cfg["top"], path=str(source.relative_to(Path.cwd())))
        if r.get("cuts_checked") is not None:
            pt["cuts_checked"] = r["cuts_checked"]
        points[pt["sha256"]] = pt
    pool = list(points.values())
    if not pool or not schedule or len(schedule) > cfg["steps"]:
        raise ValueError("invalid mapping population or budget")
    chosen = min(pool, key=rank)
    for name in ("submitted.csv", "points.csv"):
        table(dest / name, pool)
    table(dest / "schedule.csv", schedule)
    save(dest / "choice.json", chosen)
    shutil.copyfile(chosen["path"], dest / "mapped.v")
    summary = dict(version=VERSION, kernel="liberty", effort=cfg.get("effort", "fast"), input_sha256=cfg["nand_sha256"],
                   sdc_sha256=cfg["sdc_sha256"], period_ns=period, variant=cfg["variant"], effective_variant=variant,
                   budget=cfg["steps"], model_sha256=cfg.get("weights"), executed=len(schedule), output_sha256=chosen["sha256"],
                   area_um2=chosen["area"], worst_ns=chosen["worst"],
                   setup_slack_ns=chosen["slack"], hold_slack_ns=chosen["hold"],
                   electrical_violations=chosen["drc"], **technology.identity(cfg))
    summary["schedule_sha256"] = sha(dest / "schedule.csv")
    summary["structures_sha256"] = cfg.get("structures_sha256")
    summary["routes"] = sorted({r["route"] for r in schedule})
    save(dest / "summary.json", summary)
