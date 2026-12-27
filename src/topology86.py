"""Hierarchy: fixed-delay area recovery and verified sharing of priority logic.

Retain the control and the thirteen common probes. Build the four additional
candidates only from the sampled timing catalogue. Actual acceptance is by
the unmodified serialized-image proof, three-corner STA and control gates.
"""

from collections import defaultdict
import topology84 as base
from plan82 import select

# Maximum shared loads, fraction of period near the worst violating path
# where expansion is allowed, pin swaps away from the critical band,
# allow a local lift (still subject to the area and slack tests).
POLICIES = {
    "area_reclaim": (0, 0.0, False, True),
    "share_rebalance": (7, None, True, False),
    "joint_reclaim": (6, 0.12, True, True),
    "joint_slack": (3, 0.35, False, True),
}


def bundles(records):
    """Partition coalesced edits into indivisible producer/consumer groups.

    A consumer references a real earlier producer via its shared wire.
    Keeping only the inexpensive consumers without that driver is unsound.
    """
    owner = {}
    parent = list(range(len(records)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, r in enumerate(records):
        for wire in r.get("shared", ()):
            base.check(wire in owner, "missing producer")
            a, b = find(i), find(owner[wire])
            parent[max(a, b)] = min(a, b)
        for _, _, _, wire in r["new"]:
            base.check(wire not in owner, "duplicate producer")
            owner[wire] = i
    groups = defaultdict(list)
    for i, r in enumerate(records):
        groups[find(i)].append(r)
    return list(groups.values())


def propose(plan, model, weights, policy, period):
    """Price a block once after sharing, multiplied by actual instances."""
    share, band, all_pins, allow_lift = POLICIES[policy]
    candidates = plan["candidates"]
    low = min((r["slack"] for g in candidates.values() for r in g["records"]), default=0.0)
    critical = min(0.0, low) + max(0.001, 0.04 * period)
    # Start from disjoint priority chains. An internal OR may be offered
    # only when its cut inputs and every shared use can be reconstructed.
    shared = {}
    if share:
        chains = select(plan, ("priority",))
        shared = base.coalesce(chains, model, limit=share, internal=True)

    selected = {}
    for mod, group in candidates.items():
        reps = group["repetitions"]
        chosen, blocked = [], set()
        for unit in bundles(shared.get(mod, {}).get("records", [])):
            delta = sum(r["area_um2"] for r in unit) * reps
            slack = min(r["slack"] for r in unit)
            # Reserve a delay-improving expansion only within the sampled
            # critical band of an unmet target. Closed targets recover area.
            if band is not None and delta > 1e-6:
                if low >= 0 or slack > min(0.0, low + band * period):
                    continue
            for r in unit:
                ids = {z[0] for z in r["old"]}
                base.check(not blocked & ids, "overlapping chain")
                blocked.update(ids)
                chosen.append(r)

        # Fill uncovered cuts after pruning, including displaced pin moves.
        # This uses no cell or module names. An expansion is never paid for
        # by a saving already counted in another overlapping replacement.
        options = []
        for i, r in enumerate(group["records"]):
            kind = r["kind"]
            if kind == "priority" or (kind == "lift" and not allow_lift):
                continue
            price = r["area_um2"] * reps
            gain = r["estimate_ns"]
            if price > 1e-6 or gain < 0:
                continue
            if price >= -1e-6 and (gain <= 0 or (not all_pins and r["slack"] > critical)):
                continue
            ids = frozenset(z[0] for z in r["old"])
            if ids & blocked:
                continue
            confidence = max(0.1, 1.0 + weights.get(kind, 0.0))
            exposure = r["crossing"] / max(1, len(ids))
            urgent = 1.0 / (1.0 + max(0.0, r["slack"] - low) / max(0.001, 0.05 * period))
            rate = max(0.0, -price) / len(ids)
            speed = confidence * gain * urgent / (1.0 + exposure)
            # In the slack-guarded branch preserve an inexpensive path
            # improvement even when it conflicts with an area-only choice.
            rank = (
                (-speed, -rate)
                if policy == "joint_slack" and r["slack"] <= critical
                else (0.0, -rate)
            )
            options.append((rank, -speed, r["slack"], i, ids))
        for _, _, _, i, ids in sorted(options):
            if blocked.isdisjoint(ids):
                blocked.update(ids)
                chosen.append(group["records"][i])
        if chosen:
            selected[mod] = dict(records=chosen, repetitions=reps)
    return selected
