"""Second-stage search. One action consumes one slot even when it returns nothing."""

from pathlib import Path
from policy88 import (
    Agent,
    bands,
    cap_gain,
    priority,
    choose,
    fixed_credit,
    credit,
    ml,
    hv,
    gains,
    inverse_gain,
    indicators,
    objective,
    rank,
    pareto,
    parents,
    deadline,
)
from compete89 import Competition
from collections import Counter
import json

STRUCTURE = (0, 4, 8, 12)
MAPPING = (2, 6, 10, 14)


def propose(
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
    duel,
    struct,
):
    """Select the parent first. Both mapping estimators get this same parent."""
    info = {}
    _, weights = parents(front, search.grid, search.offset)
    pr = priority(front, caps, deadlines, hits, weights,
                  getattr(search, "ablation", None) != "no_reward")

    def key(q, hot=False):
        fast = front[-1]["worst"] / max(0.001, q["worst"])
        tail = 1.0 if q == front[-1] else 0.0
        critical = source.get(q["sha256"]) == "critical89"
        return (
            pr[q["sha256"]]
            + (0.85 if hot else 0.25) * fast
            + (0.84 if hot else 0.08) * tail
            + 0.18 * critical
        )

    if index in STRUCTURE and struct:
        candidates = [
            r
            for r in front
            if ("critical89", r["sha256"]) not in search.tried
            and Path(r["path"]).stat().st_size <= 28_000_000
        ]
        if candidates:
            q = max(candidates, key=lambda r: key(r, index != 8))
            return (q, "critical89"), info
    if index in MAPPING:
        candidates = [r for r in front if duel.available(r, search.tried)]
        if candidates:
            q = max(candidates, key=lambda r: key(r, index in (2, 10)))
            arm, info = duel.choose(q, front, deadlines, search.tried)
            if arm:
                return (q, arm), info
    # Follow a fresh structural improvement with a conventional timing or sizing pass.
    if index % 4 == 1 and struct:
        for r in reversed(front):
            h = r["sha256"]
            if source.get(h) == "critical89":
                a = "refit" if index % 8 == 1 else "timing84"
                if (a, h) not in search.tried:
                    return (r, a), info
    # A disabled operation returns its slot to ordinary ranked search.
    return (
        choose(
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
            3 if index == 11 else 1,
            step,
            getattr(search, "ablation", None) != "no_reward",
            True,
        ),
        info,
    )


def launch(search, variant, init, count):
    struct = variant not in ("no_critical", "no_both")
    duel = Competition(enabled=variant not in ("no_compete", "no_both"), load=search.load)
    trace = search.schedule_log
    prefix = len(trace)
    span = len(search.grid)
    deadlines = sorted(p - search.offset for p in search.grid)
    seed = search.log[0]
    front = pareto(search.log)
    agent = Agent(seed, deadlines, variant, calibrate=True)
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
        if row.get("prediction"):
            agent.feedback(arm, json.loads(row["prediction"]), json.loads(row["outcome"]))
        if arm in ("neural87", "neural88"):
            f = pareto(search.log[:offset])
            r = next((r for r in f if r["sha256"] == h), None)
            if f and r:
                duel.seed(
                    r,
                    f,
                    deadlines,
                    arm,
                    search.log[offset : offset + span * n : span],
                    row["reward"],
                )
        cost[arm] += 0.5 + n / 3.0
        plays[arm] += 1
        quality[arm] += row["reward"]
        for x in search.log[offset : offset + span * n : span]:
            source.setdefault(x["sha256"], arm)
        offset += span * n
    assert offset == len(search.log)
    for k in range(prefix, count):
        step = 19 * k / (count - 1)
        offer, info = propose(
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
            duel,
            struct,
        )
        extension = getattr(search, "theorem", None)
        if extension is not None and not extension.protect:
            challenger = extension.offer(search, front, offer, k, prefix, count)
            if challenger:
                offer, info = challenger, {}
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
        if extension is not None and arm.startswith("theorem_"):
            decision, saving = extension.apply(search, q, arm)
        elif arm in ("neural88", "neural87", "share86", "critical89"):
            cut = max(0.001, q["worst"] * 0.98) if arm != "share86" else deadline(q, deadlines)
            search.variant = "full"
            decision, saving = search.targeted(arm, q, cut)
            search.variant = "full"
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
        reward = normal if variant == "no_reward" else fixed_credit(delta, normal, g[0])
        if info:
            info.update(duel.feedback(info, q, children, reward))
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
                duel=enc(info) if info else "",
                context=enc(x),
                raw_prediction=enc(raw),
                prediction=enc(pred),
                outcome=enc(y),
            )
        )
        if extension is not None and extension.protect:
            extension.spare(search, trace[-1], count)
