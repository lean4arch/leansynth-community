"""Versioned project flow. The synthesis kernel is isolated from presentation policy."""

import csv
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import webbrowser
import technology
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from contextlib import contextmanager
from tempfile import NamedTemporaryFile, TemporaryDirectory

from engine90 import HERE, ROOT, positive_ns, overrides
from release_version import KERNEL, VERSION

THEOREM_MODES = ("off", "auto", "aggressive")
THEOREM_ABLATIONS = (
    "none", "compiler", "egraph", "extract", "compete", "learn", "reuse",
    "predict", "budget", "word", "exact", "calibrate", "archive",
)


def theorem_arguments(p):
    p.add_argument("--theorem", choices=THEOREM_MODES,
                   help="theorem-guided search with Liberty views and quality effort (default off)")
    p.add_argument("--theorem-disable", choices=THEOREM_ABLATIONS,
                   help="disable one theorem search component (default none). "
                        "Use predict for post-mapping gain prediction, budget for adaptive "
                        "decision allocation, word for extended word-level RTL rewrites, "
                        "exact for exact shared-logic cover costing, calibrate for calibration "
                        "by structure class or archive for extra nondominated candidates across periods")


def check_theorem(cfg):
    mode = cfg.get("theorem", "off")
    disabled = cfg.get("theorem_disable", "none")
    if mode not in THEOREM_MODES or disabled not in THEOREM_ABLATIONS:
        raise ValueError("invalid theorem mode or theorem_disable setting")
    if mode == "off":
        if disabled != "none":
            raise ValueError("--theorem-disable requires --theorem auto or aggressive")
        return
    if not cfg.get("views") or cfg.get("effort") != "quality":
        raise ValueError("theorem search requires Liberty views and --effort quality")
    if cfg.get("direct_cover"):
        raise ValueError("theorem search requires structural mapping, unavailable for " +
                         str(cfg["direct_cover"]))


def inherit_theorem(cfg, parent, kw):
    if "theorem" not in kw:
        cfg["theorem"] = parent.get("theorem", "off")
    if "theorem_disable" not in kw:
        cfg["theorem_disable"] = "none" if cfg["theorem"] == "off" else parent.get("theorem_disable", "none")
    check_theorem(cfg)


def arguments(sub):
    p = sub.add_parser("candidate", help="recheck one exported Pareto netlist")
    p.add_argument("directory", type=Path)
    p.add_argument("digest")
    p.add_argument("--sta", action="store_true")
    p.add_argument("--verify", action="store_true")
    for cmd, description in [
        ("synth", "map RTL or a NAND graph to standard cells"),
        ("explore", "sweep clock periods and merge area-delay fronts"),
        ("run", "run a leansynth.toml project"),
        ("optimize", "refine the selected period of a completed project"),
        ("resume", "continue missing periods from saved inputs"),
    ]:
        p = sub.add_parser(cmd, help=description, allow_abbrev=False)
        if cmd in ("synth", "explore", "run"):
            technology.arguments(p)
        if cmd in ("synth", "explore"):
            p.add_argument("sources", nargs="+", type=Path)
            p.add_argument("--top")
            p.add_argument("-I", "--include", action="append", type=Path)
            p.add_argument("-D", "--define", action="append")
            p.add_argument("--sdc", type=Path)
            p.add_argument(
                "--variant",
                metavar="VARIANT",
                help="search configuration: full, no_critical, no_sharing, no_recovery, no_compete or no_both",
                choices=(
                    "full",
                    "no_seeds", "no_path", "no_reward", "no_critical",
                    "no_sharing",
                    "no_recovery",
                    "no_compete",
                    "no_both",
                    "v86_long",
                    "v87_long",
                    "v88_long",
                ),
            )
            if cmd == "synth":
                p.add_argument("--period", type=positive_ns, help="ns, overrides SDC")
            else:
                p.add_argument("--periods", type=positive_ns, nargs="+", required=True)
        elif cmd == "run":
            p.add_argument("project", type=Path, nargs="?", default=Path("leansynth.toml"))
        else:
            p.add_argument("directory", type=Path)
        if cmd == "optimize":
            p.add_argument("--candidate", help="seed with one frontier SHA-256")
        if cmd != "resume":
            p.add_argument("--output", "-o", type=Path, required=cmd == "optimize")
            p.add_argument("--model", type=Path)
            p.add_argument("--objective", choices=["balanced", "area", "delay", "pareto"])
            p.add_argument("--minimize", choices=["area", "delay"])
            p.add_argument("--max-area", type=positive_ns, help="library area units, fails if no candidate fits")
            p.add_argument("--steps", type=int, help="32 to 48 actions per clock")
            p.add_argument("--effort", choices=["standard", "high", "fast", "quality"])
            theorem_arguments(p)
            p.add_argument(
                "--max-candidates",
                type=int,
                help="per-period upper bound on action outputs (3 slots/step)",
            )
        p.add_argument("--threads", type=int, help="concurrent clock periods")
        p.add_argument("--budget", help="soft scheduling time, e.g. 30m or 60s")
        p.add_argument("--verify", action="store_true", default=None)
        p.add_argument("--require-timing", action="store_true", default=None)
        p.add_argument("--open", action="store_true")
    for cmd, description in [
        ("sta", "recompute timing for the project's Liberty views"),
        ("verify", "check mapped logic against NAND"),
        ("report", "regenerate offline HTML"),
    ]:
        p = sub.add_parser(cmd, help=description)
        p.add_argument("directory", type=Path)
        p.add_argument("--open", action="store_true")
        if cmd == "report":
            p.add_argument(
                "--embed-netlists",
                action="store_true",
                help="include verified netlists in HTML (up to 32 MiB)",
            )
    p = sub.add_parser("compare", help="compare matching metrics and Pareto coverage")
    p.add_argument("left", type=Path)
    p.add_argument("right", type=Path)
    p = sub.add_parser("gui", help="start a local browser workspace")
    p.add_argument("root", type=Path, nargs="?", default=Path("."))
    p.add_argument("--port", type=int, default=0)
    p.add_argument("--no-open", action="store_true")


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for part in iter(lambda: f.read(2**20), b""):
            h.update(part)
    return h.hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile("w", dir=path.parent, encoding="utf-8", delete=False) as f:
        temp = Path(f.name)
        json.dump(value, f, sort_keys=True, indent=2, allow_nan=False)
        f.write("\n")
    temp.replace(path)


def duration(value):
    if value is None:
        return None
    m = re.fullmatch(r"(\d+(?:\.\d+)?)([smh]?)", str(value))
    if not m:
        raise ValueError("use a positive time budget such as 30m")
    return positive_ns(m[1]) * {"": 1, "s": 1, "m": 60, "h": 3600}[m[2]]


def project(path):
    try:
        import tomllib
    except ImportError:
        import tomli as tomllib
    path = path.resolve(strict=True)
    data = tomllib.loads(path.read_text(encoding="utf-8"))
    groups = dict(
        design="top sources output include define",
        constraints="sdc period periods max_area",
        search="objective effort budget threads steps max_candidates model variant theorem theorem_disable",
        verification="equivalence require_timing",
    )
    opts = technology.config(data.pop("technology", {}), path.parent)
    for group, row in data.items():
        if group not in groups or not isinstance(row, dict):
            raise ValueError(f"invalid table [{group}]")
        for key, val in row.items():
            if key not in groups[group].split():
                raise ValueError(f"unknown setting {group}.{key}")
            opts[key] = val
    opts["verify"] = opts.pop("equivalence", False)
    if "include" in opts:
        if not isinstance(opts["include"], list):
            raise ValueError("design.include must be an array")
        opts["include"] = [path.parent / x for x in opts["include"]]
    for key in ("output", "sdc", "model"):
        if key in opts:
            opts[key] = path.parent / opts[key]
    files = []
    patterns = opts.pop("sources", [])
    if not isinstance(patterns, list):
        raise ValueError("design.sources must be a list")
    for pattern in patterns:
        if Path(pattern).is_absolute():
            matches = [Path(pattern)]
        else:
            matches = sorted(path.parent.glob(pattern))
        if not matches:
            raise ValueError(f"no sources match {pattern}")
        files += matches
    opts["sources"] = files
    return opts


def settings(a):
    kw = project(a.project) if a.command == "run" else {}
    if getattr(a, "theorem", None) == "off":
        kw.pop("theorem_disable", None)
    if any(getattr(a, k, None) for k in ("technology", "corner", "liberty")):
        for k in ("technology", "corner", "liberty", "technology_name", "macro"):
            kw.pop(k, None)
    kw.update({k: v for k, v in vars(a).items() if v is not None})
    target = technology.resolve(kw)
    if a.command in ("synth", "explore", "run", "block"):
        import sequential
        files = [Path(p) for p in kw.get("sources", [])]
        kw["stateful"] = sequential.is_state(files)
        if not target and (kw["stateful"] or kw.get("effort") == "fast"):
            target = technology.resolve(dict(technology_name=technology.BUILTIN,
                corner=[f"{c}={next((HERE / 'nldm').glob('*__' + c + '*.lib'))}" for c in ("ss", "tt", "ff")]))
        if not target and kw.get("variant") in ("no_sharing","no_recovery"):
            raise ValueError("this ablation requires a Liberty profile or explicit corner")
        if kw.get("macro") and not kw["stateful"]:
            raise ValueError("macro selection requires stateful RTL or a structural JSON design")
    for key in ("verify", "require_timing"):
        if type(kw.get(key, False)) != bool:
            raise ValueError(f"{key} must be boolean")
    for k, allowed in dict(
        effort=("standard", "high", "quality", "fast"),
        objective=("balanced", "area", "pareto", "delay"),
        variant=(
            "full",
            "no_seeds", "no_path", "no_reward", "no_critical",
            "no_sharing",
            "no_recovery",
            "no_compete",
            "no_both",
            "v86_long",
            "v87_long",
            "v88_long",
        ),
    ).items():
        if k in kw and kw[k] not in allowed:
            raise ValueError(f"invalid {k}")
    if "objective" in kw and "minimize" in kw and kw["objective"] != kw["minimize"]:
        raise ValueError("conflicting objectives")
    threads = kw.get("threads", 1)
    if type(threads) != int or not 1 <= threads <= 256:
        raise ValueError("threads must be 1..256")
    steps = kw.get("steps", 32 if kw.get("effort") == "standard" else 48)
    if type(steps) != int or not 32 <= steps <= 48:
        raise ValueError("steps must be 32..48")
    limit = kw.get("max_candidates", steps * 3)
    if type(limit) != int or limit < 96:
        raise ValueError("max-candidates must allow the protected 32 steps (96 slots)")
    if "periods" in kw and "period" in kw:
        raise ValueError("set period or periods, not both")
    periods = kw.get("periods", [kw["period"]] if "period" in kw else None)
    if periods is not None:
        if not isinstance(periods, list) or not periods:
            raise ValueError("periods must be a nonempty list")
        periods = [positive_ns(p) for p in periods]
        if len(set(periods)) != len(periods):
            raise ValueError("duplicate periods")
    model = kw.get("model")
    model = str(model.resolve(strict=True)) if model else None
    cfg = dict(
        schema=1,
        overrides_sha256=overrides(),
        periods=periods,
        threads=threads,
        steps=min(limit // 3, steps),
        variant=kw.get("variant", "full"),
        theorem=kw.get("theorem", "off"),
        theorem_disable=kw.get("theorem_disable", "none"),
        objective=kw.get("minimize", kw.get("objective", "balanced")),
        max_area=positive_ns(kw["max_area"]) if "max_area" in kw else None,
        seconds=duration(kw.get("budget")),
        verify=kw.get("verify", False),
        require_timing=kw.get("require_timing", False),
        model=model,
    )
    cfg.update(target)
    # Preserve the prior Liberty policy format, including explicit standard/high runs.
    explicit_fast = kw.get("effort") in ("fast", "standard", "high")
    if model and target and (Path(model) / "policy.json").is_file():
        if kw.get("effort") == "quality":
            raise ValueError("quality requires a deploy.json and calibration.json model")
        explicit_fast = True
    cfg["effort"] = "fast" if explicit_fast and target else "quality"
    if a.command != "optimize":
        check_theorem(cfg)
    if model:
        model_path = Path(model)
        custom = target or (a.command == "optimize" and
                            read(a.directory / "checkpoints/project.json").get("views"))
        keys = ("policy.json",) if custom and (cfg["effort"] == "fast" or (a.command == "optimize" and (model_path / "policy.json").is_file())) else ("deploy.json", "calibration.json")
        cfg["weights"] = {k: sha(model_path / k) for k in keys}
    return kw, cfg


def stage(out, kw, cfg, progress):
    from sdc77 import compile_sdc

    d = out / "design"
    d.mkdir()
    if cfg.get("views"):
        progress("loading Liberty views and normalizing timing units")
        technology.stage(d, cfg)
    files = [p.resolve(strict=True) for p in kw.get("sources", [])]
    if not files or len(set(files)) != len(files):
        raise ValueError("provide one or more distinct sources")
    sdc = d / "constraints.sdc"
    shutil.copyfile(kw.get("sdc", HERE / "block.sdc"), sdc)
    if cfg["periods"] is None:
        cfg["periods"] = [compile_sdc(sdc, d / "compiled")["period"]]
    cfg["sources"] = [p.name for p in files]
    cfg["source_hashes"] = [sha(p) for p in files]
    includes = [p.resolve(strict=True) for p in kw.get("include", [])]
    macros = kw.get("define", [])
    if not all(p.is_dir() for p in includes) or not isinstance(macros, list) or not all(
        isinstance(m, str) and re.fullmatch(r"[A-Za-z_]\w*(?:=[^\x00\r\n]+)?", m)
        for m in macros
    ):
        raise ValueError("invalid include directory or macro definition")
    if includes or macros:
        cfg.update(include=[str(p) for p in includes], define=macros)
    top = kw.get("top")
    if top and not re.fullmatch(r"[A-Za-z_][\w$]*", top):
        raise ValueError("invalid top module name")
    if len(files) == 1 and (files[0].name in ("nand.txt", "reference_nand.v")
                            or (kw["command"] == "block" and files[0].suffix == ".v")):
        if includes or macros:
            raise ValueError("includes and defines require RTL sources")
        src = files[0]
        image = d / ("reference_nand.v" if src.suffix == ".v" else src.name)
        shutil.copyfile(src, image)
        actual = "top"
        if src.suffix == ".v":
            with src.open() as f:
                m = re.search(r"\bmodule\s+(\w+)", f.read(65536))
            if not m:
                raise ValueError("missing NAND module")
            actual = m[1]
        if top and top != actual:
            raise ValueError(f"NAND top is {actual}")
        top = actual
    else:
        structured = len(files) == 1 and files[0].suffix.lower() == ".json"
        if structured:
            doc = read(files[0])
            if not isinstance(doc, dict) or not doc.get("top") or (top and top != doc["top"]):
                raise ValueError("structural design requires a matching top")
            top = doc["top"]
        elif not top or any(p.suffix.lower() not in (".sv", ".v") for p in files):
            raise ValueError("RTL requires .sv or .v sources and --top")
        exe = ROOT / "lean/.lake/build/bin/leaneda_native_v76"
        if not exe.is_file():
            raise ValueError("RTL frontend missing, run make lean")
        progress(f"elaborating {top} with Lean 4")
        rtl = d / "source.sv"
        with rtl.open("wb") as h:
            for p in files:
                with p.open("rb") as f:
                    shutil.copyfileobj(f, h)
                h.write(b"\n")
        if not structured and not (includes or macros or kw.get("stateful")):
            from rtl_names17 import normalize
            text = rtl.read_bytes().decode("utf8")
            converted, names = normalize(text)
            if names:
                rtl.rename(d / "source.original.sv")
                rtl.write_bytes(converted.encode("utf8"))
                save(d / "identifier_map.json", names)
                cfg["identifier_map_sha256"] = sha(d / "identifier_map.json")
                progress("escaped RTL names normalized; pin map: design/identifier_map.json")
        logic_top = top
        if kw.get("stateful"):
            import sequential
            if includes or macros:
                raise ValueError("preprocess stateful RTL before supplying it as a single module")
            if not structured:
                doc = sequential.parse_rtl(rtl.read_text(encoding="utf-8"), top)
            else:
                rtl.rename(d / "source.json")
            logic_top = sequential.lower(doc, cfg, d, kw.get("macro", []))
            rtl = d / "boundary.sv"
        with (out / "logs/frontend.log").open("w") as log:
            job = subprocess.run(
                [exe, "native-asic", rtl, "--top", logic_top, "--out-dir", d / "native", "--nand-only",
                 *("-I" + str(p) for p in includes), *("-D" + m for m in macros)],
                stdout=log,
                stderr=log,
            )
        if job.returncode:
            detail = (out / "logs/frontend.log").read_text(errors="replace")[-1500:].strip()
            raise ValueError(f"RTL frontend failed ({job.returncode}). {detail}")
        image = d / "reference_nand.v"
        shutil.copyfile(d / "native/reference_nand.v", image)
    cfg.update(top=top, nand=image.name, nand_sha256=sha(image), sdc_sha256=sha(sdc))
    if cfg.get("views"):
        import portfolio
        cfg["search_version"] = VERSION
        if cfg["effort"] == "quality" and not cfg.get("direct_cover"):
            # Identity, inverted-wire and constant outputs have no shared
            # two-input cuts. They cannot seed the structural action queue.
            from techmap import _image
            with TemporaryDirectory(dir=d) as scratch:
                dag = Path(scratch) / "cuts"
                _image(image, dag)
                with dag.open() as f:
                    if int(f.readline().split()[2]) == 0:
                        cfg["direct_cover"] = "no_binary_cuts"
        if cfg["effort"] == "fast":
            cfg["structures_sha256"] = portfolio.prepare(image, d / "structures", cfg["steps"])
    check_theorem(cfg)
    save(out / "checkpoints/project.json", cfg)


def check_files(out, cfg):
    if cfg.get("identifier_map_sha256"):
        from rtl_names17 import restore
        d = out / "design"
        names = d / "identifier_map.json"
        if (sha(names) != cfg["identifier_map_sha256"] or
                restore((d / "source.sv").read_bytes().decode("utf8"), read(names)).encode("utf8")
                != (d / "source.original.sv").read_bytes()):
            raise ValueError("RTL identifier mapping changed")
    check_theorem(cfg)
    if cfg.get("views"):
        technology.check(out / "design", cfg)
    if cfg.get("overrides_sha256") != overrides():
        raise ValueError("Engine environment overrides changed since the run")
    if cfg.get("schema") != 1 or cfg["nand"] not in ("nand.txt", "reference_nand.v"):
        raise ValueError("unsupported checkpoint")
    for file, key in ((cfg["nand"], "nand_sha256"), ("constraints.sdc", "sdc_sha256")):
        if sha(out / "design" / file) != cfg[key]:
            raise ValueError(f"{file} changed since the run")
    for file, digest in cfg.get("weights", {}).items():
        if sha(Path(cfg["model"]) / file) != digest:
            raise ValueError("model has changed")
    if cfg.get("seed_sha256"):
        from candidate import check_seed

        check_seed(out, cfg)


def rows(path):
    if not path.is_file():
        return []
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def table(path, data, header=()):
    with path.open("w", newline="", encoding="utf-8") as f:
        cols = list(dict.fromkeys(k for r in data for k in r)) or header
        if cols:
            w = csv.DictWriter(f, fieldnames=cols)
            w.writeheader()
            w.writerows(data)


def completed(out, cfg, i):
    path = out / f"checkpoints/p{i}.json"
    if not path.is_file():
        return None
    rec = read(path)
    d = (out / rec["engine"]).resolve()
    if d.parent != out / "runs":
        raise ValueError("invalid engine path")
    for f, digest in rec["files"].items():
        if sha(d / f) != digest:
            raise ValueError(f"checkpoint file changed: {d/f}")
    r = read(d / "summary.json")
    if (r.get("theorem", "off") != cfg.get("theorem", "off") or
            r.get("theorem_disable", "none") != cfg.get("theorem_disable", "none")):
        raise ValueError("period checkpoint uses a different theorem configuration")
    if cfg.get("theorem", "off") != "off" and (
            not rec["files"].get("theorem.json") or
            rec["files"]["theorem.json"] != r.get("theorem_sha256")):
        raise ValueError("missing or inconsistent theorem certificate")
    if technology.identity(r) != technology.identity(cfg) and (cfg.get("views") or r.get("technology_sha256")):
        raise ValueError("period checkpoint uses a different technology")
    if cfg.get("views") and cfg.get("search_version") and (
        r.get("effort", "fast") != cfg.get("effort", "fast") or
        r.get("version") != cfg["search_version"] or
        r.get("structures_sha256") != cfg.get("structures_sha256")
    ):
        raise ValueError("period checkpoint uses a different search version or logic portfolio")
    if cfg.get("views") and r.get("model_sha256") != cfg.get("weights"):
        raise ValueError("period checkpoint uses a different model")
    if (
        r["input_sha256"],
        r["sdc_sha256"],
        r["period_ns"],
        r["variant"],
        r["budget"],
        r["output_sha256"],
    ) != (
        cfg["nand_sha256"],
        cfg["sdc_sha256"],
        cfg["periods"][i],
        cfg["variant"],
        cfg["steps"],
        rec["files"]["mapped.v"],
    ):
        raise ValueError("incompatible period checkpoint")
    return rec


def worker(out, cfg, i, progress, debug):
    period = cfg["periods"][i]
    target = f"runs/p{i}"
    n = 0
    while (out / target).exists():
        n += 1
        target = f"runs/p{i}_retry{n}"
    path = out / target
    log = out / "logs" / (path.name + ".log")
    progress(f"{period:g} ns | mapping and search | {cfg['steps']} steps")
    start = time.monotonic()
    with log.open("w", encoding="utf-8") as stream:
        with subprocess.Popen(
            [sys.executable, "-Bu", HERE / "engine90.py", str(i), target],
            cwd=out,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
        ) as proc:
            try:
                for line in proc.stdout:
                    stream.write(line)
                    if debug or line.startswith(
                        ("SEARCH ", "BLOCK_DONE ", "BLOCK81_DONE ", "SCENARIO89 ")
                    ):
                        stream.flush()
                        progress(f"{period:g} ns | " + line.rstrip())
            except BaseException:
                proc.terminate()
                raise
    if proc.returncode:
        detail = log.read_text(encoding="utf-8", errors="replace").strip().splitlines()
        message = detail[-1][:320] if detail else f"exit {proc.returncode}"
        raise RuntimeError(f"{period:g} ns failed. {message}. See {log}")
    elapsed = time.monotonic() - start
    files = {
        f: sha(path / f)
        for f in (
            "points.csv",
            "choice.json",
            "mapped.v",
            "submitted.csv",
            "schedule.csv",
            "summary.json",
            "complete89.json",
            "theorem.json",
        )
        if (path / f).exists()
    }
    save(out / f"checkpoints/p{i}.json", dict(engine=target, files=files, elapsed_s=elapsed))
    progress(f"{period:g} ns | checkpoint saved | {elapsed:.2f} s")
    return completed(out, cfg, i)


def schedule(out, cfg, progress, debug):
    if cfg.get("views") and cfg.get("search_version") != VERSION:
        raise ValueError("cannot resume a different Liberty search version. Use the original "
                         "release or optimize the completed project in a new directory")
    check_files(out, cfg)
    if cfg.get("views") and cfg.get("structures_sha256"):
        import portfolio
        design = out / "design"
        portfolio.restore(design / cfg["nand"], design / "structures", cfg["structures_sha256"])
    records = [completed(out, cfg, i) for i in range(len(cfg["periods"]))]
    todo = [i for i, v in enumerate(records) if not v]
    if not todo:
        return records
    start = time.monotonic()
    seconds = cfg["seconds"]
    active = {}
    limit = min(cfg["threads"], len(todo))
    durations = []
    waves = (cfg.get("theorem", "off") != "off" and
             cfg.get("theorem_disable") not in ("predict", "calibrate", "compete"))
    with ThreadPoolExecutor(limit) as pool:
        while todo or active:
            while todo and len(active) < limit:
                if waves and active and todo[0] // cfg["threads"] != min(active.values()) // cfg["threads"]:
                    break
                # Admit whole periods only. Never shorten a protected V89 prefix.
                elapsed = time.monotonic() - start
                if (
                    seconds
                    and (durations or active)
                    and elapsed + sum(durations) / max(1, len(durations)) >= seconds
                ):
                    break
                i = todo.pop(0)
                active[pool.submit(worker, out, cfg, i, progress, debug)] = i
            if not active:
                break
            for job in wait(active, return_when=FIRST_COMPLETED).done:
                records[active.pop(job)] = job.result()
                durations.append(job.result()["elapsed_s"])
    return [r for r in records if r]


def select(points, objective, limit):
    from techflow import rank

    def key(r):
        over = max(0, r["area"] - limit) if limit is not None else 0
        prefix = (r["drc"], max(0, -r["hold"]), over)
        if objective == "delay":
            return (*prefix, r["worst"], r["area"], r["mode"])
        return (*prefix, *rank(r)[2:])

    return min(points, key=key)


def store_timing(out, timing):
    save(out / "reports/timing.json", timing)
    lines = [
        "LeanSynth internal timing (ns)",
        timing["source"],
        "corner  delay  setup_slack  hold_slack",
    ]
    for c in timing["corners"]:
        if timing.get("timing_applicable") is False:
            lines.append(f"{c['corner']}  N/A  N/A  N/A  (no active timing endpoints)")
            continue
        lines.append(
            "{corner}  {delay_ns:.6f}  {setup_slack_ns:+.6f}  {hold_slack_ns:+.6f}".format(**c)
        )
    for k in ("critical_path", "hold_path"):
        lines.append(k)
        lines.extend(json.dumps(r, sort_keys=True) for r in timing[k])
    (out / "reports/timing.rpt").write_text("\n".join(lines) + "\n", encoding="utf-8")


def publish(out, cfg, records, progress, start):
    if cfg.get("views"):
        from techflow import load, pareto
    else:
        from search89 import load, pareto
    import analysis90, web90

    previous = read(out / "summary.json") if (out / "summary.json").is_file() else {}
    full = len(records) == len(cfg["periods"])
    progress("exporting area-delay frontier and selected netlist")
    points, submitted, actions, winners = [], [], [], []
    origins = {}
    for rec in records:
        d = out / rec["engine"]
        p = read(d / "summary.json")["period_ns"]
        raw = load(d / "points.csv")
        points += raw
        submitted += load(d / "submitted.csv")
        winners.append(read(d / "choice.json"))
        actions.extend(dict(r, period=p) for r in rows(d / "schedule.csv"))
        for r in raw:
            origins[(r["period"], r["sha256"])] = rec
    import archive18
    retain = archive18.enabled(cfg)
    front = pareto(points if retain else submitted)
    if cfg["objective"] not in ("balanced", "pareto") or cfg["max_area"] is not None:
        winners = [
            select(
                [pt for pt in points if pt["period"] == r["period"]],
                cfg["objective"],
                cfg["max_area"],
            )
            for r in winners
        ]
    best = select(winners, cfg["objective"], cfg["max_area"])
    selected = origins[(best["period"], best["sha256"])]

    def export(r, dest):
        path = (out / r["path"]).resolve(strict=True)
        if not path.is_relative_to(out / "runs") or sha(path) != r["sha256"]:
            raise ValueError("invalid candidate digest or path")
        with NamedTemporaryFile(dir=dest.parent, delete=False) as f:
            tmp = Path(f.name)
            with path.open("rb") as source:
                shutil.copyfileobj(source, f)
        tmp.replace(dest)

    export(best, out / "mapped.v")
    export(best, out / "netlist/mapped.v")
    save(out / "checkpoints/selected.json", selected)
    save(out / "choice.json", best)
    table(out / "points.csv", points)
    table(out / "schedule.csv", actions)
    table(out / "pareto.csv", front, ["area", "worst", "sha256"])
    published = []
    for r in front:
        stem = r["sha256"]
        export(r, out / f"pareto/candidates/{stem}.v")
        published.append(dict(r, candidate=stem, path=f"pareto/candidates/{stem}.v"))
    table(out / "pareto/frontier.csv", published, ["candidate", "area", "worst", "sha256"])
    table(out / "reports/periods.csv", winners)
    area_met = cfg["max_area"] is None or best["area"] <= cfg["max_area"]
    closed = best["hold"] >= 0 and best["slack"] >= 0 and best["drc"] == 0 and area_met
    stats = dict(
        version=VERSION,
        effort=cfg.get("effort", "fast" if cfg.get("views") else "quality"),
        theorem=cfg.get("theorem", "off"),
        theorem_disable=cfg.get("theorem_disable", "none"),
        kernel="liberty" if cfg.get("views") else KERNEL,
        top=cfg["top"],
        technology=cfg.get("technology", technology.BUILTIN),
        objective=cfg["objective"],
        input_sha256=(
            cfg["source_hashes"][0]
            if len(cfg["source_hashes"]) == 1
            else hashlib.sha256("".join(cfg["source_hashes"]).encode()).hexdigest()
        ),
        nand_sha256=cfg["nand_sha256"],
        sdc_sha256=cfg["sdc_sha256"],
        output_sha256=best["sha256"],
        sources=cfg["sources"],
        period_ns=best["period"],
        periods=[r["period"] for r in winners],
        requested_periods=cfg["periods"],
        status="complete" if full else "partial",
        area_um2=best["area"],
        max_area_um2=cfg["max_area"],
        area_met=area_met,
        worst_ns=best["worst"],
        setup_slack_ns=best["slack"],
        hold_slack_ns=best["hold"],
        electrical_violations=best["drc"],
        meets_constraints=closed,
        variant=cfg["variant"],
        overrides_sha256=cfg.get("overrides_sha256"),
        verify_requested=cfg["verify"],
        sessions=previous.get("sessions", 0) + 1,
        budget=cfg["steps"],
        threads=cfg["threads"],
        executed=len(actions),
        pareto_points=len(front),
        prior="local" if cfg["model"] else "online",
        model_sha256=cfg.get("weights"),
        parent_population=cfg.get("parent_population"),
        seed_sha256=cfg.get("seed_sha256"),
        inherited_budget=cfg.get("inherited_budget", 0),
        engine_seconds=sum(r["elapsed_s"] for r in records),
        elapsed_s=round(time.monotonic() - start, 6),
        report=str(out / "reports/index.html"),
    )
    stats.update(technology.identity(cfg))
    if retain:
        stats["archive"] = archive18.publish(out, cfg, front, winners, published)
    if stats["theorem"] != "off":
        stats["theorem_certificates"] = [
            {"path": rec["engine"] + "/theorem.json", "sha256": rec["files"]["theorem.json"]}
            for rec in records
        ]
    quality = stats["effort"] == "quality" and not cfg.get("direct_cover")
    stats["budget_unit"] = "decisions" if quality else "evaluations"
    stats["measured_rows"] = len(points)
    stats["unique_netlists"] = len({r["sha256"] for r in points})
    if quality:
        stats["initial_rows"] = sum(read(out / rec["engine"] / "complete89.json")["initial"]
                                    for rec in records)
    if cfg.get("binding_sha256"):
        stats.update(boundary_constraints_met=closed, full_timing_checked=False,
                     meets_constraints=False)
        save(out / "reports/binding.json", read(out / "design/binding.json"))
    stats["area_unit"] = "library units" if cfg.get("views") else "um^2"
    save(out / "summary.json", stats)
    (out / "reports/area.rpt").write_text(
        f"Library {stats['technology']}\nArea {best['area']:.4f} {stats['area_unit']}\nMode {best['mode']}\n"
    )
    if cfg.get("views"):
        from techflow import retime
        timing = retime(out)
    else:
        timing = analysis90.snapshot(out, engine=out / selected["engine"])
    timing_path = out / "reports/timing.json"
    if cfg.get("binding_sha256"):
        stats["timing_applicable"] = timing["timing_applicable"]
        if not stats["timing_applicable"]:
            stats["boundary_constraints_met"] = None
    elif not timing["critical_path"] and timing_path.is_file():
        old = read(timing_path)
        if old.get("output_sha256") == best["sha256"] and old.get("period_ns") == best["period"]:
            timing = old
    store_timing(out, timing)
    verification = dict(status="unverified", message="Run leansynth verify on this project.")
    verify_path = out / "verification/result.json"
    if verify_path.is_file():
        old = read(verify_path)
        if (
            old.get("output_sha256") == best["sha256"]
            and old.get("nand_sha256") == cfg["nand_sha256"]
        ):
            verification = old
    if cfg["verify"]:
        progress("checking NAND-to-mapped equivalence")
        verification = analysis90.verify(out)
    save(out / "verification/result.json", verification)
    stats["verification"] = verification["status"]
    stats["invocation_s"] = round(time.monotonic() - start, 6)
    stats["elapsed_s"] = round(previous.get("elapsed_s", 0) + stats["invocation_s"], 6)
    save(out / "summary.json", stats)
    save(out / "reports/summary.json", stats)
    web90.render(out)
    return stats


def compare(left, right):
    a, b = [read(p / "summary.json") for p in (left, right)]

    def conditions(r):
        periods = r.get("periods", [r["period_ns"]])
        return dict(
            nand_sha256=r.get("nand_sha256", r["input_sha256"]),
            sdc_sha256=r["sdc_sha256"],
            technology="liberty" if r.get("technology_sha256") else r.get("technology", "sky130hd"),
            library_sha256=r.get("library_sha256"),
            logic_sha256=r.get("logic_sha256"),
            corner_order=r.get("corner_order"),
            binding_sha256=r.get("binding_sha256"),
            technology_sha256=r.get("technology_sha256"),
            periods=periods,
            requested_periods=r.get("requested_periods", periods),
            status=r.get("status", "complete"),
            budget=r["budget"],
            effort=r.get("effort", "fast" if r.get("technology_sha256") else "quality"),
            theorem=r.get("theorem", "off"),
            theorem_disable=r.get("theorem_disable", "none"),
            direct_cover=r.get("direct_cover"),
            variant=r["variant"],
            prior=r["prior"],
            objective=r.get("objective", "balanced"),
            max_area_um2=r.get("max_area_um2"),
            parent_population=r.get("parent_population"),
            inherited_budget=r.get("inherited_budget", 0),
            period_ns=r["period_ns"],
            overrides_sha256=r.get("overrides_sha256"),
            model_sha256=r.get("model_sha256"),
        )

    x, y = conditions(a), conditions(b)
    same = {k: x[k] == y[k] for k in x}
    if x["technology_sha256"] or y["technology_sha256"]:
        for key in ("library_sha256", "logic_sha256", "corner_order"):
            same[key] = same[key] and bool(x[key])
    if x["prior"] == "local" and not x["model_sha256"]:
        same["model_sha256"] = False
    if x["status"] != "complete":
        same["status"] = False
    timed = (
        all(same.values())
        and "elapsed_s" in a
        and "elapsed_s" in b
        and a.get("sessions") == b.get("sessions") == 1
        and all(a.get(k) == b.get(k) for k in ("threads", "verify_requested"))
    )
    fronts = [
        [(float(r["area"]), float(r["worst"])) for r in rows(p / "pareto.csv")]
        for p in (left, right)
    ]

    def covered(x, y):
        return sum(any(a <= s and t <= u for a, t in y) for s, u in x)

    active = all(summary.get("timing_applicable", True) for summary in (a, b))
    return dict(
        matched=all(same.values()),
        timing_comparable=timed,
        checks=same,
        identical_netlist=a["output_sha256"] == b["output_sha256"],
        right_minus_left={
            k: round(b[k] - a[k], 8)
            for k in (
                "area_um2",
                "worst_ns",
                "setup_slack_ns",
                "hold_slack_ns",
                "electrical_violations",
                "executed",
                "elapsed_s",
            )
            if a.get(k) is not None and b.get(k) is not None and (k != "elapsed_s" or timed)
            and (active or k not in ("worst_ns", "setup_slack_ns", "hold_slack_ns"))
        },
        left_points=len(fronts[0]),
        right_points=len(fronts[1]),
        left_covered_by_right=covered(*fronts),
        right_covered_by_left=covered(*reversed(fronts)),
    )


@contextmanager
def lock(out):
    import fcntl

    with (out / "checkpoints/project.lock").open("a") as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise ValueError("another process is using this project") from None
        yield


def execute(a, progress, debug):
    start = time.monotonic()
    cmd = a.command
    if cmd == "candidate":
        import candidate

        base = a.directory.resolve(strict=True)
        with lock(base):
            return candidate.analyze(base, a.digest, a.sta, a.verify)
    if cmd == "gui":
        import web90

        if not 0 <= a.port <= 65535:
            raise ValueError("invalid port")
        if not a.root.is_dir():
            raise ValueError("workspace must be a directory")
        web90.serve(a.root.resolve(), a.port, not a.no_open)
        return {"status": "closed"}, 0
    if cmd == "compare":
        return compare(a.left, a.right), 0
    if hasattr(a, "directory"):
        base = a.directory.resolve(strict=True)
    if cmd in ("report", "verify", "sta"):
        import analysis90, web90

        with lock(base):
            stats = read(base / "summary.json")
            status = 0
            if cmd == "verify":
                result = analysis90.verify(base)
                if sha(base / "netlist/mapped.v") != stats["output_sha256"]:
                    result.update(status="fail", message="Exported netlist digest mismatch")
                save(base / "verification/result.json", result)
                stats["verification"] = result["status"]
                save(base / "summary.json", stats)
                save(base / "reports/summary.json", stats)
                if result["status"] != "pass":
                    status = 4
            else:
                if any(
                    sha(base / f) != stats["output_sha256"]
                    for f in ("mapped.v", "netlist/mapped.v")
                ):
                    raise ValueError("netlist digest mismatch")
                if cmd == "sta":
                    from engine90 import check_tools

                    check_tools(bool(stats.get("technology_sha256")))
                    result = analysis90.analyze(base)
                    store_timing(base, result)
                else:
                    result = {"report": str(base / "reports/index.html")}
            report = web90.render(base, embed=getattr(a, "embed_netlists", False))
        if getattr(a, "open", False):
            webbrowser.open(report.as_uri())
        return result, status
    from engine90 import check_tools

    if cmd == "resume":
        out = base
    else:
        selected = None
        if cmd == "optimize" and a.candidate:
            import candidate

            selected = candidate.lookup(base, a.candidate)
        kw, cfg = settings(a)
        if cmd == "block":
            kw.update(sources=[a.input], output=a.output)
        if cmd != "optimize":
            check_tools(bool(cfg.get("views")))
        target = kw.get("output", Path("build/synth"))
        if target.exists() or target.is_symlink():
            raise FileExistsError(
                f"output already exists: {target}. Choose --output or use resume."
            )
        out = target.resolve()
        out.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=out.parent, prefix=".stage-") as tmp:
            staging = Path(tmp)
            for path in (
                "checkpoints",
                "logs",
                "netlist",
                "reports",
                "pareto/candidates",
                "verification",
                "runs",
            ):
                (staging / path).mkdir(parents=True)
            if cmd != "optimize":
                progress("reading design and timing constraints")
                stage(staging, kw, cfg, progress)
            if out.exists() or out.is_symlink():
                raise FileExistsError(out)
            staging.rename(out)
    with lock(out):
        if cmd == "resume":
            cfg = read(out / "checkpoints/project.json")
            if a.threads is not None:
                if not 1 <= a.threads <= 256:
                    raise ValueError("threads must be 1..256")
                cfg["threads"] = a.threads
            cfg["seconds"] = duration(a.budget)
            if a.verify:
                cfg["verify"] = True
            if a.require_timing:
                cfg["require_timing"] = True
            progress("validating project and completed periods")
        elif cmd == "optimize":
            parent = read(base / "checkpoints/project.json")
            check_files(base, parent)
            if parent.get("views"):
                cfg.update(technology.identity(parent), views=parent["views"])
            prior = read(base / "summary.json")
            if selected:
                prior["period_ns"] = selected[2]["period"]
            i = parent["periods"].index(prior["period_ns"])
            rec = completed(base, parent, i)
            for k in (
                "nand",
                "nand_sha256",
                "sdc_sha256",
                "sources",
                "source_hashes",
                "top",
                "variant",
            ):
                cfg[k] = parent[k]
            if a.steps is None and a.effort is None and a.max_candidates is None:
                cfg["steps"] = parent["steps"]
            if a.objective is None and a.minimize is None:
                cfg["objective"] = parent["objective"]
            if a.max_area is None:
                cfg["max_area"] = parent["max_area"]
            if not a.model and parent["model"]:
                cfg.update(model=parent["model"], weights=parent["weights"])
            cfg.update(periods=[prior["period_ns"]], parent=str(base / rec["engine"]))
            cfg.update(
                parent_population=rec["files"]["points.csv"],
                inherited_budget=prior.get("inherited_budget", 0) + prior["budget"],
            )
            shutil.copytree(base / "design", out / "design")
            if cfg.get("views"):
                import portfolio
                design = out / "design"
                cfg["search_version"] = VERSION
                # Continuations must inherit a compatible physical representation.
                previous_effort = parent.get("effort", "fast")
                if a.effort is None:
                    cfg["effort"] = previous_effort
                if cfg["effort"] != previous_effort:
                    raise ValueError("optimize requires the parent's search engine")
                if cfg["effort"] == "fast":
                    cfg["structures_sha256"] = portfolio.prepare(
                        design / cfg["nand"], design / "structures", cfg["steps"])
            inherit_theorem(cfg, parent, kw)
            if selected:
                cfg.update(candidate.make_seed(out, selected))
            save(out / "checkpoints/project.json", cfg)
        check_tools(bool(cfg.get("views")))
        records = schedule(out, cfg, progress, debug)
        result = publish(out, cfg, records, progress, start)
    if getattr(a, "open", False):
        webbrowser.open(Path(result["report"]).as_uri())
    status = 0
    if not result["area_met"] or (cfg["require_timing"] and not result["meets_constraints"]):
        status = 3
    if cfg["verify"] and result["verification"] != "pass":
        status = 4
    if result["status"] == "partial":
        progress("time budget exhausted. Use resume to finish remaining periods.")
        status = status or 5
    return result, status
