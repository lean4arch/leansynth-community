"""Analyze a published frontier point and prepare isolated incremental searches."""

from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from project90 import check_files, completed, read, rows, save, sha, table


def lookup(base, key):

    if not re.fullmatch("[a-f0-9]{64}", key):
        raise ValueError("candidate requires a full SHA-256")
    cfg = read(base / "checkpoints/project.json")
    if cfg.get("views"):
        from techflow import load
    else:
        from search81 import load
    check_files(base, cfg)
    listed = [
        p
        for p in rows(base / "pareto/frontier.csv")
        if p["candidate"] == key and p["sha256"] == key
    ]
    if len(listed) != 1:
        raise ValueError("unknown or ambiguous frontier candidate")
    index = cfg["periods"].index(float(listed[0]["period"]))
    rec = completed(base, cfg, index)
    if not rec or "submitted.csv" not in rec["files"]:
        raise ValueError("missing submitted population checkpoint")
    parent = base / rec["engine"]
    from archive18 import enabled
    population = "points.csv" if enabled(cfg) else "submitted.csv"
    if population not in rec["files"]:
        raise ValueError("missing candidate checkpoint")
    point = next((p for p in load(parent / population) if p["sha256"] == key), None)
    net = base / "pareto/candidates" / (key + ".v")
    if not point or point["period"] != cfg["periods"][index] or sha(net) != key:
        raise ValueError("candidate digest, period or checkpoint mismatch")
    return cfg, parent, point, net


def analyze(base, key, sta, verify):
    import analysis90
    from engine90 import check_tools

    if not sta and not verify:
        raise ValueError("choose --sta and/or --verify")
    cfg, parent, point, net = lookup(base, key)
    summary = read(parent / "summary.json")
    summary.update(output_sha256=key, nand_sha256=cfg["nand_sha256"])
    if summary["sdc_sha256"] != cfg["sdc_sha256"]:
        raise ValueError("candidate SDC mismatch")
    result = dict(candidate=key, period=point["period"])
    with TemporaryDirectory(dir=base / "reports") as tmp:
        work = Path(tmp)
        (work / "design").mkdir()
        for f in (cfg["nand"], "constraints.sdc"):
            shutil.copyfile(base / "design" / f, work / "design" / f)
        if cfg.get("views"):
            for f in ("library.db", "logic.json", "technology.json"):
                shutil.copyfile(base / "design" / f, work / "design" / f)
        if cfg.get("characterization"):
            shutil.copytree(base / "design/characterization", work / "design/characterization")
        if cfg.get("binding_sha256"):
            shutil.copyfile(base / "design/binding.json", work / "design/binding.json")
        shutil.copyfile(net, work / "mapped.v")
        save(work / "summary.json", summary)
        save(work / "choice.json", point)
        if sta:
            check_tools(bool(cfg.get("views")))
            result["timing"] = analysis90.analyze(work)
        if verify:
            result["verification"] = analysis90.verify(work)
    dest = base / "reports/candidates" / key
    dest.mkdir(parents=True, exist_ok=True)
    for kind in ("timing", "verification"):
        if kind in result:
            save(dest / (kind + ".json"), result[kind])
    return result, 4 if verify and result["verification"]["status"] != "pass" else 0


def make_seed(out, selected):
    """Build one immutable parent image in the child, keeping V89 refinement untouched."""
    _, parent, point, net = selected
    seed = out / "seed/p0"
    seed.mkdir(parents=True)
    shutil.copyfile(net, seed / "mapped.v")
    if sha(seed / "mapped.v") != point["sha256"]:
        raise ValueError("seed netlist changed while copying")
    prior = read(parent / "summary.json")
    save(
        seed / "summary.json",
        dict(
            input_sha256=prior["input_sha256"],
            sdc_sha256=prior["sdc_sha256"],
            period_ns=point["period"],
            output_sha256=point["sha256"],
            area_um2=point["area"],
            worst_ns=point["worst"],
            setup_slack_ns=point["slack"],
            hold_slack_ns=point["hold"],
            electrical_violations=point["drc"],
        ),
    )
    if prior.get("technology_sha256"):
        import technology
        save(seed / "summary.json", dict(read(seed / "summary.json"), **technology.identity(prior)))
    else:
        shutil.copytree(parent / "structures85", seed / "structures85")
    table(seed / "points.csv", [dict(point, path="seed/p0/mapped.v")])
    return dict(
        parent=str(seed),
        parent_population=sha(seed / "points.csv"),
        seed_sha256=point["sha256"],
        seed_summary_sha256=sha(seed / "summary.json"),
    )


def check_seed(out, cfg):
    seed = out / "seed/p0"
    if (
        Path(cfg["parent"]).resolve() != seed.resolve()
        or sha(seed / "points.csv") != cfg["parent_population"]
        or sha(seed / "summary.json") != cfg["seed_summary_sha256"]
        or sha(seed / "mapped.v") != cfg["seed_sha256"]
    ):
        raise ValueError("incremental candidate seed changed since the run")
