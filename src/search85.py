"""V85 synthesis-side budget. Only graph, native measurements and SDC are used.
Each fresh structural batch consumes one of the same 20 actions as refinement.
"""

from pathlib import Path as P
from collections import Counter
import math
import json
import search84 as old
from search84 import (
    eligible,
    pareto,
    rank,
    load,
    write,
    hv,
    profile,
    distance,
    indicators,
    gains,
    sha,
)
from explore85 import SOURCES, WIDE

VARIANTS = (
    "full",
    "no_states",
    "no_fanout",
    "no_window",
    "no_arith",
    "no_chain",
    "no_search",
    "no_datapath",
    "no_parents",
    "no_credit",
)
BUDGET = old.STEPS


def families(v):
    assert v in VARIANTS
    mapping = {"no_states": "tree85", "no_fanout": "wave85"}.get(v, "wide85")
    return [mapping] + [
        k + "85"
        for k in ("window", "arith", "chain")
        if v != "no_" + k and not (v == "no_datapath" and k in ("arith", "chain"))
    ]


def batches(v, roots):
    # Interleave representations by round. One proposal per representation
    # before taking a second; no post-hoc scoring or comparator information.
    for kind in families(v):
        candidates = []
        # Block mode has one proposal root. Batch mode deliberately separates
        # segment proofs from the other structural families.
        active_roots = roots if len(roots) == 1 else [roots[1 if kind == "chain85" else 0]]
        for d in active_roots:
            for meta in sorted(d.glob(kind + "*/summary85.json")):
                rec = json.loads(meta.read_text())
                assert rec["identity"]["kind"] == kind
                assert rec["identity"]["source"] == sha(
                    P(__file__).parent / (("wide85" if kind in WIDE else kind) + ".py")
                )
                candidates.append(
                    [
                        (tag + "_" + meta.parent.name, meta.parent / tag / "net.v", h)
                        for tag, h in rec["images"].items()
                    ]
                )
        assert candidates, ("missing structural generation", kind)
        order = []
        seen = set()
        for j in range(max(map(len, candidates))):
            for group in candidates:
                if j < len(group) and group[j][2] not in seen:
                    order.append(group[j])
                    seen.add(group[j][2])
        if order:
            yield kind, order[:3]


def objective(front, area_limits):
    return [
        min((z["worst"] for z in front if z["area"] <= a + 1e-8), default=None) for a in area_limits
    ]


def inverse_gain(b, a):
    return sum(
        (1.0 if x is None else max(0.0, 1 - y / max(1.0e-9, x))) if y is not None else 0.0
        for x, y in zip(b, a)
    ) / len(b)


def parents(front, grid, offset):
    """Min area at actual deadlines, min delay at area budgets, sparse knees."""
    bonus = Counter()
    order = {}

    def add(x, w):
        key = x["sha256"]
        bonus[key] = max(bonus[key], w)
        order[key] = x

    add(front[-1], 1.0)
    add(front[0], 0.58)
    for t in grid:
        pick = next((z for z in front if z["worst"] <= t - offset), None)
        if pick:
            add(pick, 0.74)
    lo = max(0.001, front[0]["area"])
    hi = max(lo, front[-1]["area"])
    for i in range(1, 7):
        a = lo * (hi / lo) ** (i / 7)
        add(next(z for z in reversed(front) if z["area"] <= a + 1e-8), 0.56)
    intervals = []
    for l, r in zip(front, front[1:]):
        jump = math.log(r["area"] / l["area"]) * math.log(
            max(0.001, l["worst"]) / max(0.001, r["worst"])
        )
        intervals.append((jump, l, r))
    for gap, l, r in sorted(intervals, key=lambda k: -k[0])[:4]:
        add(l, 0.73 + min(0.25, math.sqrt(max(0.0, gap))))
        add(r, 0.54)
    return order, bonus


class Search(old.Search):
    def run(self, variant, roots, tags, count):
        reference = (
            max(0.1, 1.55 * min(r["area"] for r in self.log)),
            max(0.1, 1.75 * min(r["worst"] for r in self.log)),
        )
        trace = []
        self.forced = None
        self.schedule_log = trace
        front = pareto(self.log)
        lo = max(0.01, front[0]["area"]) if front else min(z["area"] for z in self.log)
        hi = max(lo, front[-1]["area"] if front else max(z["area"] for z in self.log))
        limits = [lo * (max(1.15, hi / lo) ** (j / 8)) for j in range(9)]
        parents_of = {}
        quality = Counter()
        trials = Counter()
        cost = Counter()
        history = []
        initial = {r["sha256"] for r in self.log}

        def record(arm, key, start, stop, reserved="", reward=None):
            nonlocal front
            before = front
            front = pareto(self.log[:stop])
            h0 = hv(before, reference)
            h1 = hv(front, reference)
            assert h1 + 1e-12 >= h0
            g = gains(
                indicators(before, self.grid, self.offset),
                indicators(front, self.grid, self.offset),
                h1 - h0,
            )
            dual = inverse_gain(objective(before, limits), objective(front, limits))
            if reward is None:
                reward = 0.78 * old.credit(h1 - h0, g) + 0.22 * min(1.0, dual * 100.0)
            children = self.log[start:stop]
            assert len(children) % len(self.grid) == 0
            nr = len(children) // len(self.grid)
            unique = {r["sha256"] for r in children}
            assert nr <= 3, (arm, nr)
            trials[arm] += 1
            quality[arm] += reward
            cost[arm] += 1.0 if variant == "no_credit" else 0.5 + nr / 3.0
            ancestor = key
            for factor in (() if variant == "no_credit" else (0.5, 0.25, 0.125)):
                if ancestor not in parents_of:
                    break
                prev, ancestor = parents_of[ancestor]
                quality[prev] += factor * reward
            for k in unique - initial:
                parents_of.setdefault(k, (arm, key))
            trace.append(
                dict(
                    step=len(trace) + 1,
                    arm=arm,
                    parent=key,
                    children=len(unique),
                    added=nr,
                    hv0=h0,
                    hv1=h1,
                    reward=reward,
                    area_ref=reference[0],
                    delay_ref=reference[1],
                    fast_gain=g[0],
                    area_gain=g[1],
                    budget_gain=g[2],
                    timing_gain=g[3],
                    area_cap_gain=dual,
                    reserved=reserved,
                )
            )

        queue = list(batches(variant, roots))

        def introduce():
            kind, rows = queue.pop(0)
            i = len(self.log)
            for mode, path, h in rows:
                assert sha(path) == h
                self.candidate(mode, path)
            record(kind, "", i, len(self.log), kind)

        if variant == "no_search":
            while queue and len(trace) < count:
                introduce()
            start = len(self.log)
            # Same structural cost and four original arms. No dual caps or
            # multi-hop credit. Preserve the baseline policy without re-ranking.
            indices = []
            orig = self.improve

            def observed(arm, effort):
                orig(arm, effort)
                indices.append(len(self.log))

            self.improve = observed
            super().plan("full", tags, count - len(trace))
            for a, stop in zip(self.schedule_log, indices):
                record(a["arm"], a["parent"], start, stop, a["reserved"], a["reward"])
                start = stop
            self.schedule_log = trace
        else:
            for step in range(count):
                if queue and (step % 2 == 0 or count - step <= len(queue)):
                    introduce()
                    continue
                fast = front[-1] if front else min(self.log, key=rank)
                if variant == "no_parents":
                    pool = {r["sha256"]: r for r in self.seeds(10, True) if eligible(r)}
                    pool.setdefault(fast["sha256"], fast)
                    weights = Counter()
                else:
                    pool, weights = parents(front or [fast], self.grid, self.offset)
                for r in self.seeds(8, True):
                    if eligible(r):
                        pool.setdefault(r["sha256"], r)
                offers = []
                for pos, (key, r) in enumerate(pool.items()):
                    vec = profile(r["path"], key)
                    novelty = min((distance(vec, q) for q in history), default=1.0)
                    tight = min(
                        (
                            abs(r["worst"] - t + self.offset) / max(0.01, t - self.offset)
                            for t in self.grid
                        ),
                        default=1.0,
                    )
                    for j, arm in enumerate(("refit", "timing84", "recover", "phasecut81")):
                        if (arm, key) in self.tried:
                            continue
                        n = trials[arm]
                        score = (
                            (
                                quality[arm] / max(0.5, cost[arm])
                                + 0.23 * math.sqrt(math.log(step + 2) / n)
                            )
                            if n
                            else 2.0
                        )
                        speed = j < 2
                        value = score + 0.18 * novelty + 0.24 * weights[key] + 0.08 / (1 + pos)
                        value += 0.15 * max(0.0, 1.0 - 5 * tight) + (
                            0.36 if speed and key == fast["sha256"] else 0.0
                        )
                        if not speed and "_refit_" in r["mode"]:
                            value += 0.10
                        if j == 0 and key in parents_of and parents_of[key][0] in SOURCES:
                            value += 0.13
                        offers.append((-value, pos, j, key, arm))
                if not offers:
                    if queue:
                        introduce()
                        continue
                    break
                _, _, _, key, arm = min(offers)
                self.forced = pool[key]
                start = len(self.log)
                self.improve(arm, 1)
                self.forced = None
                history.append(profile(pool[key]["path"], key))
                record(arm, key, start, len(self.log))
        assert len(set((a["arm"], a["parent"]) for a in trace)) == len(trace)
        assert len(trace) <= count
        assert pareto(self.log) == front
