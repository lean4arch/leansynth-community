"""Evaluate full-cell candidates against an isolated three-corner control."""

from pathlib import Path
from apply82 import FIXED
from proof82 import (
    CORNERS,
    Counter,
    check,
    columns,
    digest,
    evaluate,
    hashlib,
    json,
    library,
    lru_cache,
    parse,
    read,
    save,
)
from plan82 import select, coalesce
from windows82 import FEATURES

HERE = Path(__file__).resolve().parent
CLASSES = (
    "setup",
    "hold",
    "ram_setup",
    "ram_hold",
    "output_setup",
    "output_hold",
    "recovery",
    "removal",
)
DRC = ("cap", "slew", "fanout", "missing", "missing_arcs", "cycles")
FIELDS = DRC + (
    "clock_pins",
    "no_launch",
    "extrapolations",
    "logic",
    "seq",
    "macros",
    "blocks",
    "icg_checks",
)


def reason(base, rows):
    for c in CORNERS:
        a, b = base[c], rows[c]
        for k in DRC:
            if b[k]:
                return c + "_" + k
        for k in ("period_ns", "clock_pins", "seq", "macros", "blocks", "icg_checks"):
            check(a[k] == b[k], (c, k))
        for k in CLASSES:
            for k2 in ("active", "inactive"):
                if a[k + "_" + k2] != b[k + "_" + k2]:
                    return c + "_" + k + "_" + k2
            for k2 in ("wns", "tns"):
                q = k + "_" + k2
                if b[q] < min(0.0, a[q]) - (1e-5 if k2 == "wns" else 0.01):
                    return c + "_" + q
    return "admissible"


def objective(data):
    return (
        min(r["setup_wns"] for r in data.values()),
        sum(r["setup_tns"] for r in data.values()),
        -data["ss"]["standard_mm2"],
    )


def choose(data):
    baseline = data["control"]
    status = {k: reason(baseline, v) for k, v in data.items()}
    check(status["control"] == "admissible", status)
    valid = [k for k in data if status[k] == "admissible"]

    def rank(key):
        w, t, a = objective(data[key])
        return min(0.0, w), t, a, w

    under = [k for k in valid if data[k]["ss"]["standard_mm2"] <= baseline["ss"]["standard_mm2"]]
    winner = max(under, key=rank)

    def dominates(x, y):
        a, b = objective(data[x]), objective(data[y])
        return all(i >= j for i, j in zip(a, b)) and any(i > j for i, j in zip(a, b))

    frontier = [k for k in valid if not any(dominates(j, k) for j in valid)]
    return winner, status, frontier


def variants(plan, model):
    seen = set()
    for name, features in (
        ("balance", FEATURES[:1]),
        ("compact", FEATURES[:2]),
        ("priority", FEATURES[:3]),
        ("full", FEATURES),
        ("shared", FEATURES[:3]),
        ("shared_full", FEATURES),
        ("shared_skew", FEATURES[:3] + ("skew",)),
        ("shared_lift", FEATURES[:3] + ("lift", "skew")),
        ("shared_all", FEATURES[:3] + ("lift", "replicate", "skew")),
        ("dense", FEATURES[:3]),
        ("dense_pin", FEATURES[:3] + ("skew",)),
        ("dense_joint", FEATURES[:3] + ("lift", "replicate", "skew")),
        ("compact_pin", FEATURES[:2] + ("skew",)),
    ):
        records = select(plan, features)
        if name.startswith("shared"):
            records = coalesce(records, model)
        if name.startswith("dense"):
            records = coalesce(records, model, internal=True)
        if not records:
            continue
        digest = hashlib.sha256(json.dumps(records, sort_keys=True).encode()).hexdigest()
        if digest in seen:
            continue
        seen.add(digest)
        yield name, records
