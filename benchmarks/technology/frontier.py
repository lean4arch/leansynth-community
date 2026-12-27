"""Area-delay envelopes for the period winners, with one shared box per design and library."""
from collections import defaultdict
import csv
import io
import math
from statistics import geometric_mean, median

GRID = (8, 12, 16, 20, 32, 64)
LIBS = ("sky130hd", "sky130hs", "gf180", "nangate45", "asap7")
SUITES = {"epfl": 20, "xs": 13}
ARMS = ("full", "no_critical", "no_sharing", "no_recovery", "no_compete")
TOOLS = ("full", "prior", "bundled", "yosys", "alternative", *ARMS[1:])


def encode(rows):
    stream = io.StringIO(newline="")
    writer = csv.DictWriter(stream, list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return stream.getvalue()


def enabled(tool, lib):
    return tool != "bundled" or lib == "sky130hd"


def idx(records):
    groups = defaultdict(dict)
    for row in records:
        group = groups[row["suite"], row["library"], row["design"], row["tool"]]
        period = int(row["period_ns"])
        if period in group or period not in GRID:
            raise ValueError("duplicate or unexpected period")
        group[period] = row
    return groups


def point(row):
    return float(row["area"]), float(row["delay"])


def front(rows):
    result = []
    for r in sorted(rows.values(), key=lambda x: (*point(x), int(x["period_ns"]))):
        if not result or point(r)[1] < point(result[-1])[1]:
            result.append(r)
    return result


def volume(curve, right, high):
    total = 0.
    for r in curve:
        area, delay = point(r)
        total += (right - area) * (high - delay)
        high = delay
    return total


def best(curve, area):
    return min((point(r)[1] for r in curve if point(r)[0] <= area), default=None)


def timing(r):
    return point(r)[1] <= int(r["period_ns"]) - 4.2 + 1e-7 and float(r["hold"]) >= 0


def compare(observations):
    """Exclude incomplete curves pairwise. Unobserved points never contribute a loss."""
    grouped = idx(observations)
    profiles, caps, envelopes = [], [], []
    for s, lib, name, engine in sorted(grouped):
        if engine != "full":
            continue
        complete = {k: grouped[s, lib, name, k] for k in TOOLS
                    if enabled(k, lib) and len(grouped[s, lib, name, k]) == len(GRID)}
        curves = {k: front(rows) for k, rows in complete.items()}
        if "full" not in complete:
            continue
        for tool, curve in curves.items():
            envelopes.extend(curve)
        # This box never mixes units from different processes or circuits.
        right, high = [1.10 * max(point(r)[i] for c in curves.values() for r in c) for i in (0, 1)]
        full = curves["full"]
        a = volume(full, right, high)
        for tool, ref in curves.items():
            if tool == "full":
                continue
            b = volume(ref, right, high)
            common = dict(suite=s, library=lib, design=name, reference=tool)
            each = []
            for r in ref:
                area, delay = point(r)
                achieved = best(full, area)
                each.append(dict(**common, reference_period_ns=int(r["period_ns"]),
                                 area_cap=area, reference_delay_ns=delay,
                                 full_delay_ns=achieved if achieved is not None else "",
                                 reached=int(achieved is not None and achieved <= delay)))
            caps.extend(each)
            def ratio(field):
                return geometric_mean(float(complete["full"][p][field]) /
                                      float(complete[tool][p][field]) for p in GRID)
            profiles.append(dict(**common, area_bound=round(right, 9), delay_bound=round(high, 9),
                                 full_points=len(full), reference_points=len(ref),
                                 reached=sum(u["reached"] for u in each),
                                 reverse_reached=sum((d := best(ref, point(u)[0])) is not None
                                                     and d <= point(u)[1] for u in full),
                                 hv_ratio=round(a/b, 10), area_ratio=round(ratio("area"), 10),
                                 delay_ratio=round(ratio("delay"), 10),
                                 full_timing=sum(map(timing, complete["full"].values())),
                                 reference_timing=sum(map(timing, complete[tool].values()))))
    return profiles, caps, envelopes


def common_grid(profiles):
    """Match complete curves from every applicable external and earlier baseline."""
    seen = defaultdict(set)
    for r in profiles:
        seen[r["suite"], r["library"], r["design"]].add(r["reference"])
    shared = []
    for r in profiles:
        key = r["suite"], r["library"], r["design"]
        required = {t for t in TOOLS[1:5] if enabled(t, key[1])}
        if required <= seen[key] and r["reference"] in required:
            shared.append(r)
    return [r for r in paired(shared) if r["reference"] in TOOLS[1:5]]


def targets(observations):
    """Use measured pairs at each target even if another period was missing."""
    groups = idx(observations)
    out = []
    for s in SUITES:
        for l in LIBS:
            for tool in TOOLS[1:5]:
                if not enabled(tool, l):
                    continue
                for p in GRID:
                    rows = [(g[p], groups[s,l,d,tool][p]) for (z,b,d,t),g in list(groups.items())
                            if (z,b,t) == (s,l,"full") and p in g and p in groups[s,l,d,tool]]
                    def gain(key):
                        if rows:
                            ratio = geometric_mean(float(f[key])/float(r[key]) for f,r in rows)
                            return round(100*(ratio-1), 6)
                        return ""
                    def dominates(x,y):
                        a, d = point(x)
                        b, e = point(y)
                        return a <= b and d <= e and (a < b or d < e)
                    out.append(dict(suite=s, library=l, reference=tool, period_ns=p, matched=len(rows),
                               full_dominates=sum(dominates(f,r) for f,r in rows),
                               ref_dominates=sum(dominates(r,f) for f,r in rows),
                               full_timing=sum(timing(f) for f,r in rows),
                               ref_timing=sum(timing(r) for f,r in rows),
                               both_timing=sum(timing(f) and timing(r) for f,r in rows),
                               area_pct=gain("area"), delay_pct=gain("delay")))
    return out


def paired(profiles):
    results = []
    for suite in (*SUITES, "all"):
        for lib in (*LIBS, "all"):
            for ref in TOOLS[1:]:
                if lib != "all" and not enabled(ref, lib):
                    continue
                rows = [r for r in profiles if r["reference"] == ref
                        and suite in ("all", r["suite"]) and lib in ("all", r["library"])]
                def change(k, fn=geometric_mean):
                    return round(100*(fn(float(r[k]) for r in rows)-1), 5) if rows else ""
                n = len(rows)
                w = sum(float(r["hv_ratio"]) > 1 + 1e-7 for r in rows)
                l = sum(float(r["hv_ratio"]) < 1 - 1e-7 for r in rows)
                counts = {k: sum(int(r[k]) for r in rows)
                          for k in ("reached", "reference_points", "reverse_reached", "full_points",
                                    "full_timing", "reference_timing")}
                results.append(dict(suite=suite, library=lib, reference=ref, designs=n, wins=w,
                                    ties=n-w-l, losses=l, hv_gmean_pct=change("hv_ratio"),
                                    hv_median_pct=change("hv_ratio", median),
                                    area_gmean_pct=change("area_ratio"),
                                    delay_gmean_pct=change("delay_ratio"), **counts))
    return results
