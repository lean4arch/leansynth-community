"""Plan reproducible, independent candidate batches from one immutable control."""

from proof82 import CORNERS, check, columns, digest, evaluate, library, lru_cache, parse, read, save
from windows82 import FEATURES
from collections import Counter


def select(plan, features, band=None):
    """Use disjoint regions, keeping the arrival and fanout evidence with each edit."""
    result = {}
    priority = {f: i for i, f in enumerate(features)}
    least = min(
        (v["slack"] for group in plan["candidates"].values() for v in group["records"]), default=0
    )
    for name, group in plan["candidates"].items():
        items = [
            t
            for t in group["records"]
            if t["kind"] in priority and (band is None or t["slack"] <= least + band)
        ]
        items.sort(
            key=lambda r: (priority[r["kind"]], r["slack"], -r["estimate_ns"], r["area_um2"])
        )
        blocked = set()
        records = []
        for t in items:
            old = {x[0] for x in t["old"]}
            if blocked & old:
                continue
            blocked.update(old)
            records.append(t)
        if records:
            result[name] = dict(repetitions=group["repetitions"], records=records)
    return result


def coalesce(selection, model, limit=4, internal=False):
    """Share identical valid functions among sibling priority chains.

    Keep the original per-output cut. Each later consumer cites an earlier
    explicit producer whose complete truth function is replayed in its proof.
    """
    result = {}
    for name, group in selection.items():
        reused = {}
        records = []
        for r in group["records"]:
            if r["kind"] != "priority":
                records.append(r)
                continue
            ins = {n for _, _, a, _ in r["old"] for n in a} - {n for _, _, _, n in r["old"]}
            oldout = set(r["roots"]) if internal else {d for _, _, _, d in r["old"]}
            ren = {}
            saved = 0.0
            found = []
            for i, c, a, d in r["new"]:
                if d in oldout or not set(a) <= ins or model.flat.get(c) != "or":
                    continue
                key = (c, tuple(a))
                # Restrict to an isolated valid producer with a single local load.
                if sum(x[2].count(d) for x in r["new"]) != 1:
                    continue
                if key in reused and reused[key][1] < limit and reused[key][0] not in ren.values():
                    target = reused[key][0]
                    reused[key][1] += 1
                    ren[d] = target
                    saved += model.db[c].area
                else:
                    found.append((key, d))
            for key, d in found:
                reused[key] = [d, 1]
            if ren:
                gates = [
                    [i, c, [ren.get(x, x) for x in a], d] for i, c, a, d in r["new"] if d not in ren
                ]
                records.append(
                    dict(
                        r,
                        new=gates,
                        shared=sorted(ren.values()),
                        area_um2=round(r["area_um2"] - saved, 7),
                    )
                )
            else:
                records.append(r)
        result[name] = dict(group, records=records)
    return result
