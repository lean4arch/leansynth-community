"""Resolve technology views once and keep the compiled library with the project."""

import hashlib
import json
import os
from pathlib import Path
import re

NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.+-]{0,95}")
BUILTIN = "sky130hd"


def arguments(parser):
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--technology", metavar="NAME_OR_FILE",
                       help="bundled sky130hd profile or a technology TOML file")
    group.add_argument("--liberty", action="append", metavar="FILE",
                       help="one Liberty file per corner, in order (.lib or .lib.gz)")
    group.add_argument("--corner", action="append", metavar="NAME=FILE",
                       help="repeat a name to combine split libraries in that corner")
    parser.add_argument("--macro", action="append", metavar="FILE",
                        help="repeatable SRAM contract (.json) or memory Liberty view")
    parser.add_argument("--technology-name", help="label for --corner or --liberty")


def valid_name(value):
    if not isinstance(value, str) or not NAME.fullmatch(value):
        raise ValueError("invalid technology or corner name")
    return value


def config(data, base):
    """Parse the [technology] table. File names are relative to its containing file."""
    if isinstance(data, dict) and "macros" in data:
        item = dict(data)
        macro = [str(base / f) for f in paths(item.pop("macros"))]
        return dict(config(item, base), macro=macro)
    if not isinstance(data, dict) or set(data) - {"library", "name", "corners", "liberty"}:
        raise ValueError("unknown technology setting")
    views = data.get("corners")
    if not views and "liberty" not in data:
        if views is not None or "name" in data:
            raise ValueError("expected nonempty technology corners")
        lib = data.get("library", BUILTIN)
        if not isinstance(lib, str) or not lib:
            raise ValueError("invalid technology library")
        return {"technology": lib if lib == BUILTIN else str(base / lib)}
    if not isinstance(views, list) and views is not None:
        raise ValueError("corners must be an array")
    if views and all(isinstance(v, str) for v in views):
        if (sorted(views) != ["ff", "ss", "tt"] or data.get("library", BUILTIN) != BUILTIN
                or "liberty" in data or "name" in data):
            raise ValueError("use named corner tables with explicit Liberty files")
        return {"technology": BUILTIN}
    if "library" in data:
        raise ValueError("choose a library profile or specify named corners")
    opts = dict(technology_name=valid_name(data.get("name", "custom")))
    if "liberty" in data:
        if views is not None:
            raise ValueError("choose liberty or corners")
        opts["liberty"] = [str(base / f) for f in paths(data["liberty"])]
    else:
        opts["corner"] = []
        for view in views:
            if not isinstance(view, dict) or set(view) != {"name", "liberty"}:
                raise ValueError("each corner needs name and liberty")
            name = valid_name(view["name"])
            opts["corner"].extend(f"{name}={base / f}" for f in paths(view["liberty"]))
    return opts


def paths(value):
    raw = [value] if isinstance(value, str) else value
    if not isinstance(raw, list) or not raw or not all(isinstance(f, str) and f for f in raw):
        raise ValueError("expected a Liberty path or nonempty path list")
    return raw


def resolve(kw):
    tech = kw.get("technology")
    if tech is not None:
        if any(kw.get(k) for k in ("technology_name", "corner", "liberty")):
            raise ValueError("do not mix a technology profile and explicit libraries")
        if tech == BUILTIN:
            return {}
        try:
            import tomllib
        except ImportError:
            import tomli as tomllib
        path = Path(tech).resolve(strict=True)
        with path.open("rb") as handle:
            data = tomllib.load(handle)
        if set(data) != {"technology"}:
            raise ValueError("a technology file must contain only [technology]")
        profile = config(data["technology"], path.parent)
        if profile.get("macro") and not kw.get("macro"):
            kw["macro"] = profile["macro"]
        kw = profile
        if kw.get("technology"):
            raise ValueError("a technology file must define its Liberty views directly")
    libs, corners = kw.get("liberty"), kw.get("corner")
    if not (libs or corners):
        if kw.get("technology_name"):
            raise ValueError("--technology-name requires Liberty files")
        return {}
    if libs and corners:
        raise ValueError("cannot combine --liberty and --corner")
    groups = {}
    if libs:
        corners = [f"corner{i}={value}" for i, value in enumerate(libs, 1)]
    for item in corners:
        name, eq, value = item.partition("=")
        if not eq or not value:
            raise ValueError("use --corner NAME=FILE")
        path = Path(value).resolve(strict=True)
        if not path.is_file() or not path.name.lower().endswith((".lib", ".lib.gz")):
            raise ValueError("supply a .lib or .lib.gz Liberty file")
        group = groups.setdefault(valid_name(name), [])
        if str(path) in group:
            raise ValueError(f"duplicate Liberty file in corner {name}")
        group.append(str(path))
    return dict(technology=valid_name(kw.get("technology_name", "custom")),
                views=groups, corner_order=list(groups))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(design, cfg):
    import techlib

    groups = cfg["views"]
    tech = techlib.load(groups, cache_dir=os.environ.get("LEANSYNTH_TECH_CACHE") or None)
    target = design / "library.db"
    techlib.write_native(tech, target)
    if cfg.get("effort") == "quality":
        import techcontext
        techcontext.stage(design, cfg, tech)
        # Some minimal cell sets cannot represent a standalone inverter or
        # split fanout using a buffer. Use the generic cut basis in that case.
        if not (tech.find_cells(1, 1) and tech.find_cells(1, 2)
                and any(tech.find_cells(2, t) for t in (1, 7, 8, 14))):
            cfg["direct_cover"] = "minimal_boolean_basis"
    logic = design / "logic.json"
    logic.write_text(json.dumps({k: [v.inputs, v.outputs] for k, v in tech.cells.items()},
                                sort_keys=True), encoding="utf-8")
    cfg.update(technology_sha256=tech.digest, library_sha256=digest(target),
               logic_sha256=digest(logic), corner_order=list(tech.corners))
    (design / "technology.json").write_text(
        json.dumps(dict(name=cfg["technology"], digest=tech.digest,
                        files=tech.sources, corners=tech.corners, cells=len(tech.cells),
                        skipped=tech.skipped), indent=2), encoding="utf-8")
    cfg["technology_record_sha256"] = digest(design / "technology.json")


def check(design, cfg):
    if cfg.get("characterization"):
        import techcontext
        techcontext.sources(design, cfg)
    if cfg.get("binding_sha256"):
        import sequential
        sequential.wrapper(design, cfg)
    for file, key in [("library.db", "library_sha256"), ("logic.json", "logic_sha256"),
                      ("technology.json", "technology_record_sha256")]:
        if digest(design / file) != cfg[key]:
            raise ValueError(f"technology checkpoint changed: {file}")
    record = json.loads((design / "technology.json").read_bytes())
    if (record["digest"], record["corners"], record["name"]) != (
        cfg["technology_sha256"], cfg["corner_order"], cfg["technology"]
    ):
        raise ValueError("incompatible technology checkpoint")


def identity(cfg):
    return {key: cfg[key] for key in ("technology", "technology_sha256", "logic_sha256",
                                      "library_sha256", "technology_record_sha256", "corner_order",
                                      "binding_sha256", "state_summary", "timing_scope", "characterization", "direct_cover")
            if key in cfg}
