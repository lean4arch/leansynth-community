"""Critical connected cuts and measured mapper competition at hierarchy boundaries.

The full search starts from the original 22 V88 evaluations. No observations
in an ablation or an extended control enter the model or the full portfolio.
"""

import os
from collections import Counter, defaultdict
import topology88 as old
from topology88 import base, prior, graph

SLOTS = ("timing", "deficit", "compact")
POLICIES = ("bounded_wns", "bounded_tns", "bounded_knee")
VARIANTS = ("full", "no_critical", "no_compete", "V86", "V87", "V88")
TRIMS = (
    0.013,
    0.042,
    0.092,
    0.143,
    0.215,
    0.263,
    0.391,
    0.532,
    0.681,
    0.858,
    -0.003,
    -0.015,
    -0.043,
    -0.092,
    -0.21,
    -0.42,
)


def charge(g):
    return sum(p["repetitions"] * sum(r["area_um2"] for r in p["records"]) for p in g.values())


def neighbors(records):
    """Slack-banded two-sided delay messages along contiguous candidate cuts.
    Alternative cuts occupying the same gates cannot reinforce each other.
    """
    ins = []
    outs = []
    bits = []
    drivers = defaultdict(list)
    users = defaultdict(list)
    for i, r in enumerate(records):
        ids = {z[0] for z in r["old"]}
        out = {z[3] for z in r["old"]}
        leaves = {x for z in r["old"] for x in z[2] if x >= 2} - out
        roots = set(r["roots"])
        for x in roots:
            drivers[x].append(i)
        for x in leaves:
            users[x].append(i)
        bits.append(ids)
        ins.append(leaves)
        outs.append(roots)

    def side(i, wires, lut):
        return [j for x in sorted(wires) for j in lut[x] if bits[i].isdisjoint(bits[j])]

    return [(side(i, ins[i], drivers), side(i, outs[i], users)) for i in range(len(records))]


def restructure(plan, model, period, critical=True):
    """Rebuild priority trees, absorb cuts and isolate loaded receivers.
    Different load caps expose sharing versus path-specific implementations.
    Decide overlapping edits before introducing shared wires.
    """
    groups = plan["candidates"]
    low = min((r["slack"] for p in groups.values() for r in p["records"]), default=0.0)
    out = [{} for _ in SLOTS]
    for mod, group in groups.items():
        records = group["records"]
        reps = group["repetitions"]
        adjacency = neighbors(records) if critical else [([], [])] * len(records)
        for d, (band, fee) in enumerate(((0.045, 0.012), (0.19, 0.055), (0.32, 0.20))):
            width = max(0.01, period * band)
            scores = []
            weights = []
            for r in records:
                speed = max(0.0, r["estimate_ns"])
                urgency = 1 / (1.0 + max(0.0, r["slack"] - low) / width)
                risk = r["crossing"] / max(1, len(r["old"]))
                weights.append(speed / (speed + 0.08) * urgency / (1.0 + risk * 0.18))
            for i, (left, right) in enumerate(adjacency):
                r = records[i]
                area = r["area_um2"] * reps
                if area > 0 and (low >= 0 or r["slack"] > min(0.0, low + width)):
                    continue

                def credit(js):
                    return max(
                        (
                            weights[j] / (1.0 + abs(records[j]["slack"] - r["slack"]) / width)
                            for j in js
                        ),
                        default=0.0,
                    )

                gain = weights[i]
                if critical:
                    reach = credit(left) + credit(right)
                    structural = float(len(r["old"]) > 1)
                    gain = gain * (1.0 + reach + 0.4 * structural) + 0.1 * reach * structural
                value = gain - fee * area / (abs(area) + 4.0)
                if value > 0:
                    scores.append((-value, r["slack"], i))
            used = set()
            rows = []
            for _, _, i in sorted(scores):
                ids = {z[0] for z in records[i]["old"]}
                if ids & used:
                    continue
                used.update(ids)
                rows.append(records[i])
            if rows:
                out[d][mod] = dict(records=rows, repetitions=reps)
    maps = {}
    for k, g, fan in zip(SLOTS, out, (2, 4, 7)):
        mapped = base.coalesce(g, model, limit=fan, internal=True)
        if not mapped:
            continue
        maps["tree_" + k] = mapped
        # Never delete the source of an inter-window shared wire.
        cheap = {}
        for mod, group in mapped.items():
            rows = []
            for unit in prior.bundles(group["records"]):
                if sum(r["area_um2"] for r in unit) <= 1.0e-6:
                    rows.extend(unit)
            if rows:
                cheap[mod] = dict(records=rows, repetitions=group["repetitions"])
        if cheap:
            maps["trim_" + k] = cheap
    return maps


def extend88(catalog, reg, seen, options, policies=POLICIES):
    anchor = catalog.get(reg["winner"], {})
    for j, policy in enumerate(policies):
        for trim in TRIMS:
            g, budget, cost = old.propose(options, reg, anchor, policy, trim)
            h = base.key_of(g)
            if not g or h in seen:
                continue
            seen.add(h)
            yield j, g, dict(trim=trim, limit_um2=budget, delta_um2=cost)
            break


def compete(plan, model, catalog, reg, variant):
    """Keep complete producer/consumer groups, compare old and new mappings
    per module under the same chip-wide bound. The objective is trained
    on actual area, WNS and TNS, with leave-one-out confidence shrinkage.
    """
    new = restructure(plan, model, reg["period"], variant != "no_critical")
    options = old.library(new if variant == "no_compete" else {**catalog, **new}, reg)
    known = {(m, base.key_of(p)) for g in catalog.values() for m, p in g.items()}
    # Earn a local structural prior for candidates which shorten loaded
    # trees or separate receivers. Bound its influence by the learned
    # within-module scale; it cannot purchase extra area.
    if variant != "no_critical":
        for m, opts in options:
            for i, (g, c, z, u, physical) in enumerate(opts):
                if not g:
                    continue
                gain = 0.0
                for r in g["records"]:
                    if len(r["old"]) < 2:
                        continue
                    near = max(0.0, r["slack"] - reg["critical"]) / max(0.01, 0.03 * reg["period"])
                    gain += max(0.0, r["estimate_ns"]) / (
                        1.0 + near + r["crossing"] / len(r["old"])
                    )
                opts[i] = (g, c, z, u, physical * 0.25 + gain * g["repetitions"])
    seen = {base.key_of(g) for g in catalog.values()}
    # The compact branch may exhaust its positive-gain upgrades. Fill
    # unused slots only with distinct, disjoint options from this mapper.
    issued = set()

    def annotate(g, info):
        reused = sum((m, base.key_of(p)) in known for m, p in g.items())
        return dict(info, inherited_modules=reused, novel_modules=len(g) - reused)

    for j, g, info in extend88(catalog, reg, seen, options):
        issued.add(j)
        yield j, g, annotate(g, info)
    for j in range(len(SLOTS)):
        if j in issued:
            continue
        for g in new.values():
            key = base.key_of(g)
            if not g or key in seen:
                continue
            seen.add(key)
            yield j, g, annotate(
                g, dict(trim=0.0, limit_um2=charge(g), delta_um2=charge(g), fallback=True)
            )
            break


def additional(plan, model, pool, probes, catalog, legacy, reg, runs):
    """Same number of new full-chip timing slots in all six branches."""
    fit = old.fit_standard(plan, runs, catalog, True)
    refs = os.environ.get("LS89_REFERENCE_SWEEPS") == "1"
    for variant in VARIANTS[: 3 if refs else 1]:
        for j, g, info in compete(plan, model, catalog, fit, variant):
            hat, spread = old.predict(fit, g)
            yield variant, j, g, dict(info, objective=hat, uncertainty=spread)
    if not refs:
        return
    # Original V88 regression and opportunity pool, unseen operating points.
    seen = {base.key_of(g) for g in catalog.values()}
    options = old.library(legacy, reg)
    for j, g, info in extend88(legacy, reg, seen, options):
        yield "V88", j, g, info
    # Reference sweeps use only their original versions' histories.
    first = dict(old.sweeps(plan, model, pool, probes, legacy))
    seen = {
        base.key_of(g) for g in [*legacy.values(), *(first[k] for k in old.REF86 if k in first)]
    }
    for j, tag in enumerate(("share_rebalance", "joint_reclaim", "area_reclaim")):
        if tag not in legacy:
            continue
        units = []
        for mod, v in legacy[tag].items():
            for unit in prior.bundles(v["records"]):
                units.append((min(r["slack"] for r in unit), mod, unit, v["repetitions"]))
        units.sort(key=lambda u: u[0])
        for retain in (0.817, 0.657, 0.521, 0.438, 0.904, 0.375, 0.228):
            g = {}
            for _, mod, unit, reps in units[: max(1, int(len(units) * retain))]:
                g.setdefault(mod, dict(repetitions=reps, records=[]))["records"].extend(unit)
            h = base.key_of(g)
            if g and h not in seen:
                seen.add(h)
                yield "V86", j, g, dict(trim=1.0 - retain)
                break
    fit87 = old.fit_standard(plan, pool, probes)
    seen = {base.key_of(g) for g in probes.values()}
    list(graph.additions(plan, model, fit87, seen))
    seen.update(base.key_of(first[k]) for k in old.REF87 if k in first)
    for j, k in enumerate(("graph_wns", "graph_tns", "graph_joint")):
        for trim in (0.32, 0.43, 0.19, 0.092, 0.51, 0.013, 0.083, 0.202):
            g = graph.propose(plan, model, fit87, k, trim)
            h = base.key_of(g)
            if g and h not in seen:
                seen.add(h)
                yield "V87", j, g, dict(trim=trim)
                break
