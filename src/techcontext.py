"""A single immutable technology binding per isolated synthesis worker.

Keep the process-local memoization of the original search engine. A worker
must bind its views before importing any modules with library-dependent caches.
"""
from dataclasses import dataclass
import gzip
from hashlib import sha256
from pathlib import Path
import sys


@dataclass(frozen=True)
class TechContext:
    tech: object
    paths: dict
    cache: Path
    views: dict
    fingerprint: str

    @property
    def corners(self):
        return tuple(self.views)


active = None


def names(corners):
    """Safe internal keys. Never use user-chosen corner names as file paths."""
    mapping = {}
    for index, name in enumerate(corners):
        key = name.lower()
        if key not in ("ss", "tt", "ff") or key in mapping:
            key = "view%d" % index
        mapping[key] = name
    if not mapping:
        raise ValueError("empty corner set")
    if len(mapping) == 1:
        return {"tt": corners[0]}
    return {k: mapping[k] for k in dict.fromkeys(("ss", "tt", "ff", *mapping)) if k in mapping}


def stage(design, cfg, tech):
    """Preserve unrounded per-edge pin caps, equations and table order for replay."""
    root = design / "characterization"
    root.mkdir(mode=0o700)
    digests = {}
    for i, corner in enumerate(tech.corners):
        expected = tech.sources[corner]
        for j, path in enumerate(cfg["views"][corner]):
            original = Path(path).read_bytes()
            if sha256(original).hexdigest() != expected[j]:
                raise ValueError("Liberty changed during staging")
            data = gzip.decompress(original) if original.startswith(b"\x1f\x8b") else original
            filename = f"v{i}_{j}.lib"
            (root / filename).write_bytes(data)
            digests[filename] = sha256(data).hexdigest()
    cfg["characterization"] = digests


def sources(design, cfg):
    import json
    root = design / "characterization"
    record = json.loads((design / "technology.json").read_bytes())
    groups = {}
    digests = {}
    for i, c in enumerate(cfg["corner_order"]):
        paths = []
        for j in range(len(record["files"][c])):
            f = root / f"v{i}_{j}.lib"
            digests[f.name] = sha256(f.read_bytes()).hexdigest()
            paths.append(f.resolve())
        groups[c] = tuple(paths)
    if not digests or digests != cfg.get("characterization"):
        raise ValueError("characterization snapshot changed")
    return groups


def activate(design, cfg, cache):
    global active
    import techsnapshot
    if active is not None or any(m in sys.modules for m in ("pack75", "polish80", "size75")):
        raise RuntimeError("each technology needs an isolated unbound worker")
    tech = techsnapshot.load(design / "library.db", cfg["library_sha256"])
    paths = sources(design, cfg)
    if tuple(paths) != tech.corners:
        raise ValueError("Liberty snapshot view order changed")
    token = sha256((cfg["technology_sha256"] + tech.digest + cfg["nand_sha256"] +
                    cfg["sdc_sha256"] + "".join(sorted(cfg["characterization"].values()))).encode())
    active = TechContext(tech, paths, cache.resolve(), names(tech.corners), token.hexdigest())
    return active


def features(row):
    """Preserve the trained nominal/fast feature pair for arbitrary view sets."""
    if active is None:
        return row["tt"], row["ff"]
    delays = sorted(row[k] for k in active.corners)
    return row.get("tt", delays[len(delays)//2]), row.get("ff", delays[0])


def lanes(corners):
    """Price phase proposals in three vector lanes. Final STA uses every view.

    Small view sets broadcast their last lane. Larger ones take a conservative
    componentwise maximum within each lane, without discarding views.
    """
    n = len(corners)
    if not n:
        raise ValueError("no pricing views")
    return tuple(tuple(range(i, n, 3)) or (n - 1,) for i in range(3))
