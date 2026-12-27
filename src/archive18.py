"""Within-project Pareto archive and structural calibration, without remapping."""
from pathlib import Path
import math


def enabled(cfg):
    return (cfg.get("theorem", "off") != "off" and cfg.get("theorem_disable") != "archive"
            and len(cfg.get("periods", ())) > 1)


def history(cfg, index):
    """Replay only committed waves, in requested order, never in finish order."""
    from project90 import completed, read
    if cfg.get("theorem_disable") in ("predict", "calibrate", "compete"):
        return {}
    width = cfg.get("threads", 1)
    boundary = index - index % width
    result = {}
    for i in range(boundary):
        rec = completed(Path.cwd(), cfg, i)
        if rec is None:
            raise ValueError("missing previous calibration wave")
        doc = read(Path(rec["engine"]) / "theorem.json")
        for a in doc["actions"]:
            f = a.get("forecast")
            if not f or not a["admitted"] or a["drc"] or a["hold"] < 0:
                continue
            # At threaded wave boundaries reduce the independent observations
            # against their uncalibrated estimates, in deterministic order.
            data = result.setdefault(f["kind"], dict(count=0, error=0., bias=[0., 0.]))
            data["count"] += 1
            rate = 1. / (data["count"] + 1)
            residual = []
            for j, key in enumerate(("area", "delay")):
                pred = f[key] * math.exp(data["bias"][j] - f["calibration_bias"][j])
                e = math.log((a[key] + 1.e-12) / (pred + 1.e-12))
                data["bias"][j] = max(-.7, min(.7, data["bias"][j] + rate * max(-.7, min(.7, e))))
                residual.append(abs(e))
            data["error"] += rate * (max(residual) - data["error"])
    return {"gain18": result}


def spread(front, winners, limit):
    """Maximize separation from previous choices on a scale-free log plane."""
    if limit < 1 or not front:
        return []
    ids = {r["sha256"] for r in winners}
    remaining = {r["sha256"]: r for r in front if r["sha256"] not in ids}
    anchors = [r for r in winners if not r["drc"] and r["hold"] >= 0]
    if not remaining:
        return []
    axes = []
    for key in ("area", "worst"):
        values = [r[key] for r in front if r[key] > 0.]
        floor = min(values, default=1.) / 2.
        low = math.log(min(values, default=1.))
        span = math.log(max(values, default=1.)) - low
        axes.append((key, floor, low, span if span > 1.e-12 else 1.))

    def xy(r):
        return tuple((math.log(max(r[key], floor))-low)/span for key, floor, low, span in axes)

    xy_map = {k: xy(r) for k, r in remaining.items()}
    distances = dict.fromkeys(remaining, math.inf)

    def update(point):
        u, v = xy(point)
        for k in remaining:
            x, y = xy_map[k]
            distances[k] = min(distances[k], (x-u)**2 + (y-v)**2)
    for r in anchors:
        update(r)
    output = []
    while remaining and len(output) < limit:
        k = min(remaining, key=lambda k: (-distances[k], k))
        row = remaining.pop(k)
        update(row)
        output.append(row)
    return output


def retarget(front, winners, objective, limit):
    """Only the setup deadline changes in a period sweep. Preserve provenance."""
    from project90 import select
    for original in winners:
        p = original["period"]
        required = original["slack"] + original["worst"]
        candidates = [dict(r, slack=round(required - r["worst"], 6)) for r in front]
        best = select([original, *candidates], objective, limit)
        yield dict(best, source_period=best["period"], period=p,
                   original_sha256=original["sha256"], changed=int(best["sha256"] != original["sha256"]))


def publish(out, cfg, front, winners, published):
    from project90 import table, sha
    from collections import Counter
    targets = list(retarget(front, winners, cfg["objective"], cfg["max_area"]))
    table(out / "reports/retarget.csv", targets)
    reps = spread(published, winners, len(winners))
    path = out / "pareto/representatives.csv"
    table(path, reps, ["candidate", "area", "worst", "sha256"])
    return dict(front=len(front), by_period=dict(Counter(r["period"] for r in front)),
                extra=len(reps), changed=sum(r["changed"] for r in targets),
                representatives_sha256=sha(path), retarget_sha256=sha(out / "reports/retarget.csv"))
