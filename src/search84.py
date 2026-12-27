"""Independent front search. Only the synthesis DAG, constraints and local STA are visible.
The original V82 arm is used as the control when incremental repair is disabled.
"""

import collections
import math
import search82 as ref
import search81 as prev
from search82 import hv, profile, distance, pareto, rank, write, sha, load, GRID
from explore84 import FAMILIES

VARIANTS = ("full", "no_reward", "no_timing", "no_map", "no_heap", "no_joint", "no_portfolio")
OMIT = {"no_map": "wide84", "no_joint": "joint84", "no_heap": "arith84"}
STEPS = 20


def indicators(front, periods, offset):
    if not front:
        return None
    fast = front[-1]["worst"]
    bounds = [max(0.001, p - offset) for p in periods]
    feasible = [[r["area"] for r in front if r["worst"] <= d] for d in bounds]
    return (
        fast,
        front[0]["area"],
        [min(xs) if xs else None for xs in feasible],
        sum(max(0, fast - d) / max(fast, d) for d in bounds) / len(bounds),
    )


def gains(a, b, h):
    if not b:
        return 0.0, 0.0, 0.0, 0.0
    if not a:
        return 1.0, 1.0, 1.0, 1.0

    def rel(x, y):
        return max(0.0, (x - y) / max(0.000001, x))

    gains = [rel(x, y) if x and y else 0.0 for x, y in zip(a[2], b[2])]
    coverage = sum(x is None and y is not None for x, y in zip(a[2], b[2]))
    return (
        rel(a[0], b[0]),
        rel(a[1], b[1]),
        sum(gains) / len(gains),
        max(0.0, a[3] - b[3]) + coverage / len(gains),
    )


def credit(delta, g):
    # Retain a Pareto term, but a legitimate endpoint improvement must
    # receive credit even when the endpoint is outside the reference box.
    t, a, grid, coverage = g
    return min(
        1.0,
        0.25 * min(1.0, 350 * max(0.0, delta))
        + 0.38 * min(1.0, 75 * t)
        + 0.14 * min(1.0, 100 * a)
        + 0.15 * min(1.0, 130 * grid)
        + 0.08 * min(1.0, 30 * coverage),
    )


def eligible(r):
    return not r["drc"] and r["hold"] >= 0


def proposals(rows, tags):
    # Keep a speed endpoint per structural generator plus a sparse knee.
    valid = [r for r in rows if eligible(r)]
    if not valid:
        return [], []
    best_t = max(0.000001, min(r["worst"] for r in valid))
    best_a = max(0.01, min(r["area"] for r in valid))
    leaders = []
    alternates = []
    for typ in sorted(tags):
        subset = [r for r in valid if r["sha256"] in tags[typ]]
        if not subset:
            continue
        key = lambda r: (r["worst"], r["area"], r["mode"])
        fast = min(subset, key=key)
        knee = min(subset, key=lambda r: (r["area"] / best_a + r["worst"] / best_t, key(r)))
        leaders.append((fast["worst"] / best_t + 0.25 * fast["area"] / best_a, typ, fast))
        alternates.append(knee)
    return [(k, r) for _, k, r in sorted(leaders)], alternates


class Search(ref.Beam):
    def plan(self, variant, tags, count):
        timing = "speed82" if variant == "no_timing" else "timing84"
        arms = (timing, "phasecut81", "recover", "refit")
        self.schedule_log = []
        self.forced = None
        seen_profiles = []
        quality = collections.Counter()
        trials = collections.Counter()
        refbox = (
            max(0.1, 1.55 * min(r["area"] for r in self.log)),
            max(0.1, 1.75 * min(r["worst"] for r in self.log)),
        )
        prev_hv = hv(self.log, refbox)
        unique = {r["sha256"]: r for r in self.log}
        leaders, knees = (
            proposals(list(unique.values()), tags) if variant != "no_portfolio" else ([], [])
        )
        pending = leaders.copy()
        for step in range(count):
            data = list(unique.values())
            front = pareto(data)
            extremes = front or [min(data, key=rank)]
            fast = extremes[-1]
            small = extremes[0]
            winners = [min((r for r in self.log if r["period"] == p), key=rank) for p in self.grid]
            best = {r["sha256"] for r in winners}
            queue = [fast, small, *winners, *self.seeds(10, True)]
            close = sorted(
                (r for r in data if eligible(r)),
                key=lambda r: (
                    min(
                        max(r["worst"] / max(0.001, f["worst"]), r["area"] / max(0.01, f["area"]))
                        for f in extremes
                    ),
                    r["mode"],
                ),
            )
            families = set()
            for r in close:
                family = r["mode"].split("_")[0].rstrip("0123456789")
                if family in families:
                    continue
                families.add(family)
                queue.append(r)
                if len(families) >= 10:
                    break
            queue.extend(knees)
            queue.extend(r for _, r in leaders)
            pool = list({r["sha256"]: r for r in queue}.values())
            offers = []
            for i, r in enumerate(pool):
                key = r["sha256"]
                hist = profile(r["path"], key)
                novelty = min((distance(hist, h) for h in seen_profiles), default=1.0)
                for j, arm in enumerate(arms):
                    if (arm, key) in self.tried:
                        continue
                    n = trials[arm]
                    ucb = quality[arm] / n + 0.28 * math.sqrt(math.log(step + 2) / n) if n else 4.0
                    endpoint = fast if arm in (timing, "refit") else small
                    value = (
                        ucb
                        + 0.27 * (key == endpoint["sha256"])
                        + 0.16 * (key in best)
                        + 0.35 * novelty
                        + 0.12 / (1 + i)
                    )
                    if arm in ("recover", "phasecut81") and ("_" + timing + "_") in r["mode"]:
                        value += 0.14
                    offers.append((-value, i, j))
            if not offers:
                # A tiny design may exhaust all distinct legal offers.
                break
            _, idx, j = min(offers)
            seed = pool[idx]
            arm = arms[j]
            reservation = ""
            if step >= 3 and step % 3 == 0:
                while pending:
                    kind, point = pending.pop(0)
                    if ("refit", point["sha256"]) in self.tried:
                        continue
                    arm = "refit"
                    seed = point
                    reservation = kind
                    break
            before = indicators(front, self.grid, self.offset)
            size = len(self.log)
            self.forced = seed
            self.improve(arm, 1)
            self.forced = None
            children = {r["sha256"]: r for r in self.log[size:]}
            unique.update(children)
            now = hv(self.log, refbox)
            assert now + 1e-12 >= prev_hv
            after = indicators(pareto(list(unique.values())), self.grid, self.offset)
            g = gains(before, after, now - prev_hv)
            reward = (
                credit(now - prev_hv, g)
                if variant != "no_reward"
                else min(1.0, max(0.0, 350 * (now - prev_hv)))
            )
            trials[arm] += 1
            quality[arm] += reward
            seen_profiles.append(profile(seed["path"], seed["sha256"]))
            self.schedule_log.append(
                dict(
                    step=step + 1,
                    arm=arm,
                    parent=seed["sha256"],
                    children=len(children),
                    hv0=prev_hv,
                    hv1=now,
                    reward=reward,
                    area_ref=refbox[0],
                    delay_ref=refbox[1],
                    fast_gain=g[0],
                    area_gain=g[1],
                    budget_gain=g[2],
                    timing_gain=g[3],
                    reserved=reservation,
                )
            )
            prev_hv = now
