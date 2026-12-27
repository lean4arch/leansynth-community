"""Area-constrained continuation. The only input to cap allocation is the
current design's own search trace. No comparator, suite, or design identifier."""

import math
import json
from collections import Counter
import learning87 as ml
from calibration88 import Agent
from search87 import (
    old,
    pareto,
    eligible,
    rank,
    hv,
    indicators,
    gains,
    objective,
    inverse_gain,
    parents,
    deadline,
)
from search84 import credit


def bands(front, seed, deadlines):
    # Freeze the anchors *before* any new proposals. Include delay-tight
    # endpoints so that sparse knee regions are not lost between log bins.
    if not front:
        return [max(0.001, seed["area"])]
    lo = max(0.001, front[0]["area"])
    hi = max(lo, front[-1]["area"])
    limits = {lo, hi, max(hi, seed["area"])}
    limits.update(lo * (hi / lo) ** (j / 16) for j in range(1, 16))
    for t in deadlines:
        q = next((z for z in front if z["worst"] <= t), None)
        if q:
            limits.add(q["area"])
    for i in range(1, min(12, len(front))):
        limits.add(front[len(front) * i // min(12, len(front))]["area"])
    return sorted(limits)


def cap_gain(before, after, caps, focus):
    """Average and worst-case feasible log-delay gain, with explicit feasibility
    credit. At the parent's area a smaller, slower net has zero timing credit."""
    keys = list(caps) + [focus]
    left = objective(before, keys)
    right = objective(after, keys)
    ds = [
        (
            0.0
            if y is None
            else 1.0 if x is None else max(0.0, math.log(max(1.0e-9, x) / max(1.0e-9, y)))
        )
        for x, y in zip(left, right)
    ]
    z = ds[:-1]
    return sum(z) / len(z), max(z), ds[-1]


def fixed_credit(changes, normal, fast):
    mean, peak, local = changes
    return (
        0.26 * math.tanh(220.0 * mean)
        + 0.16 * math.tanh(52.0 * peak)
        + 0.29 * math.tanh(75.0 * local)
        + 0.17 * math.tanh(60.0 * fast)
        + 0.12 * normal
    )


def priority(front, caps, deadlines, seen, weight, area_aware):
    winners = Counter()
    for c in caps:
        for z in reversed(front):
            if z["area"] <= c + 1.0e-8:
                winners[z["sha256"]] += 1
                break
    result = {}
    for i, q in enumerate(front):
        key = q["sha256"]
        nxt = front[min(i + 1, len(front) - 1)]
        gap = max(0.0, math.log(max(q["worst"], 0.001) / max(0.001, nxt["worst"])))
        speed = front[-1]["worst"] / max(0.001, q["worst"])
        w = weight[key]
        critical = any(q["worst"] <= d and (i == 0 or front[i - 1]["worst"] > d) for d in deadlines)
        if area_aware:
            w = (
                0.24 * w
                + 0.34 * speed
                + 0.28 * min(1.0, winners[key] * 3 / len(caps))
                + 0.17 * math.tanh(6 * gap)
                + 0.10 * critical
            )
        result[key] = w - 0.065 * min(4, seen[key])
    return result


def choose(
    front,
    search,
    agent,
    caps,
    deadlines,
    quality,
    cost,
    plays,
    hits,
    source,
    index,
    step,
    aware,
    enhanced,
):
    pool, weights = parents(front, search.grid, search.offset)
    w = priority(front, caps, deadlines, hits, weights, aware)
    for q in front:
        if w[q["sha256"]] > 0.38:
            pool.setdefault(q["sha256"], q)
    # Periodic local mapping trials interleaved with ordinary timing cleanup.
    mapper = "neural88" if enhanced else "neural87"
    fixed = {0: mapper, 3: "share86", 5: mapper, 8: "timing84", 10: mapper}.get(index)
    if fixed == "share86" and getattr(search, "ablation", None) == "no_sharing":
        fixed = None
    if fixed:
        weighted = []
        for i, q in enumerate(front):
            h = q["sha256"]
            if (fixed, h) in search.tried:
                continue
            a = w[h]
            if index == 0:
                a += 1.2 * (i + 1 == len(front))
            if index == 5:
                a += 0.36 * (0 < i < len(front) - 1) + 0.19 * (h in source)
            if index == 10:
                a += 0.4 * (i + 1 == len(front))
            if index == 3:
                a += 0.28 * (source.get(h, "") == mapper)
            weighted.append((-a, i, q))
        if weighted:
            q = min(weighted)[-1]
            return q, fixed
    candidates = []
    for pos, (h, q) in enumerate(pool.items()):
        for j, a in enumerate(("refit", "timing84", "recover", "phasecut81")):
            if (a, h) in search.tried:
                continue
            value = quality[a] / max(0.5, cost[a]) + 0.20 * math.sqrt(
                math.log(step + 2) / (1 + plays[a])
            )
            value += 0.46 * w[h] + 0.18 * (j < 2) + 0.28 * (h == front[-1]["sha256"] and j < 2)
            value += 0.13 * (source.get(h, "") in ("neural88", "share86", "neural87") and j < 2)
            value += 0.08 * (j == 1 and source.get(h, "") == "refit")
            candidates.append((value, pos, j, q, a))
    if not candidates:
        return None
    predictions = agent.predict([(q, a) for _, _, _, q, a in candidates], step)

    def score(i):
        v, p, j, q, a = candidates[i]
        da, dt, reward, uncertainty, utility = predictions[i]
        if aware:
            # Utility is bounded; high uncertainty backs off to native evidence.
            feasible = 1.0 / (1.0 + math.exp(min(32.0, max(-32.0, da * 60.0))))
            utility = (
                0.45 * utility
                + 0.22 * math.tanh(-dt * 45.0) * feasible
                + 0.10 * math.tanh(-max(0.0, da) * 45.0)
            )
        return -(v + utility / (1.0 + max(0.0, uncertainty) * 4)), p, j

    return candidates[min(range(len(candidates)), key=score)][-2:]


def extend(search, variant, init, count):
    trace = search.schedule_log
    prefix = len(trace)
    span = len(search.grid)
    deadlines = sorted(p - search.offset for p in search.grid)
    seed = search.log[0]
    front = pareto(search.log)
    aware = variant != "no_reward"
    enhanced = variant not in ("no_mapping", "no_map_cal")
    calibrated = variant not in ("no_calibration", "no_map_cal")
    agent = Agent(seed, deadlines, variant, calibrate=calibrated)
    caps = bands(front, seed, deadlines)
    orig = pareto(search.log[:init])
    lo = max(0.01, orig[0]["area"]) if orig else min(z["area"] for z in search.log[:init])
    hi = max(lo, orig[-1]["area"] if orig else max(z["area"] for z in search.log[:init]))
    limits = [lo * max(1.15, hi / lo) ** (j / 8) for j in range(9)]
    ref = (trace[0]["area_ref"], trace[0]["delay_ref"])
    quality = Counter()
    cost = Counter()
    plays = Counter()
    hits = Counter()
    source = {}
    offset = init
    for row in trace:
        arm = row["arm"]
        n = row["added"]
        h = row["parent"]
        cost[arm] += 0.5 + n / 3.0
        plays[arm] += 1
        quality[arm] += row["reward"]
        for x in search.log[offset : offset + span * n : span]:
            source.setdefault(x["sha256"], arm)
        offset += span * n
    assert offset == len(search.log)
    for k in range(prefix, count):
        step = 19 * k / (count - 1)
        offer = choose(
            front or [min(search.log, key=rank)],
            search,
            agent,
            caps,
            deadlines,
            quality,
            cost,
            plays,
            hits,
            source,
            k - prefix,
            step,
            aware,
            enhanced,
        )
        if not offer:
            break
        q, arm = offer
        key = q["sha256"]
        x = y = raw = pred = None
        if arm in ml.ARMS:
            x = ml.context(q, seed, arm, step, deadlines)
            raw = agent.raw_predict([(q, arm)], step)[0]
            pred = agent.predict([(q, arm)], step)[0]
        start = len(search.log)
        search.forced = q
        cut = ""
        decision = ""
        saving = ""
        if arm in ("neural88", "neural87", "share86"):
            cut = (
                max(0.001, q["worst"] * 0.98)
                if aware and arm.startswith("neural")
                else deadline(q, deadlines)
            )
            # In the mapping ablation use the complete V87 mapper, not a disabled V87 head.
            search.variant = "full"
            decision, saving = search.targeted(arm, q, cut)
            search.variant = variant
        else:
            search.improve(arm, 1)
        search.forced = None
        children = search.log[start::span]
        assert len(search.log) - start == span * len(children) and len(children) <= 3
        before = front
        front = pareto(search.log)
        h0 = hv(before, ref)
        h1 = hv(front, ref)
        assert h1 + 1.0e-12 >= h0
        g = gains(
            indicators(before, search.grid, search.offset),
            indicators(front, search.grid, search.offset),
            h1 - h0,
        )
        dual = inverse_gain(objective(before, limits), objective(front, limits))
        normal = 0.78 * credit(h1 - h0, g) + 0.22 * min(1.0, dual * 100.0)
        delta = cap_gain(before, front, caps, q["area"])
        reward = fixed_credit(delta, normal, g[0]) if aware else normal
        if pred is not None:
            # The supervised reward head stays on its historical scale.
            y = ml.target(q, children, normal)
            agent.feedback(arm, pred, y)
        quality[arm] += reward
        plays[arm] += 1
        cost[arm] += 0.5 + len(children) / 3.0
        hits[key] += 1
        if key in source:
            quality[source[key]] += 0.3 * reward
        for result in children:
            source.setdefault(result["sha256"], arm)
        enc = lambda v: json.dumps(v) if v is not None else ""
        trace.append(
            dict(
                step=k + 1,
                arm=arm,
                parent=key,
                children=len({z["sha256"] for z in children}),
                added=len(children),
                hv0=h0,
                hv1=h1,
                reward=reward,
                fast_gain=g[0],
                area_gain=g[1],
                budget_gain=g[2],
                timing_gain=g[3],
                area_ref=ref[0],
                delay_ref=ref[1],
                area_cap_gain=dual,
                reserved="",
                deadline=cut,
                decision=decision,
                saving=saving,
                area_limit=q["area"],
                mean_log_gain=delta[0],
                peak_log_gain=delta[1],
                focus_log_gain=delta[2],
                legacy_reward=normal,
                seed=seed["sha256"],
                model=agent.tag,
                weights=agent.digest,
                embedding=agent.identifier,
                calibration_digest=agent.calibration_digest,
                context=enc(x),
                raw_prediction=enc(raw),
                prediction=enc(pred),
                outcome=enc(y),
            )
        )
