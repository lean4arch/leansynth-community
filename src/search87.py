"""V87 synthesis-side budget. Only graph, native measurements and SDC are used.
Each fresh structural batch consumes one of the same 20 actions as refinement.
"""

from pathlib import Path as P
from collections import Counter
import math
import json
import learning87 as ml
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
    GRID,
)
from explore85 import SOURCES, WIDE
import search85 as prior
from search85 import objective, inverse_gain, parents

VARIANTS = (
    "full",
    "no_graph",
    "no_ppa",
    "no_policy",
    "no_rewrite",
    "no_mapping",
    "no_replay",
    "transfer",
)
EXTRA = ("reclaim86", "share86", "neural87")
BUDGET = old.STEPS


def families(variant):
    assert variant in VARIANTS
    return prior.families("full")


# Opportunities are positions, not extra trials. Disabled and exhausted
# opportunities always fall through to the regular V85 action policy.
SLOTS = {
    8: "share86",
    10: "refit",
    12: "neural87",
    14: "share86",
    16: "timing84",
    17: "neural87",
    19: "reclaim86",
}


def deadline(r, targets):
    """For an open endpoint protect its current arrival instead of loosening the fastest goal."""
    return next((d for d in targets if d >= r["worst"] - 1e-8), r["worst"])


def opportunity(front, tried, steps, targets, agent):
    """Epsilon-constraint selection using only the evolving front and the SDC.

    For area recovery, prefer current winners whose loss in area vs. the
    next cheaper implementation is large. For speed, search the inexpensive
    side of a delay cliff, taking account of the area premium of the next point.
    """
    arm = SLOTS.get(steps)
    if not arm or not front:
        return None
    estimates = agent.predict([(x, arm) for x in front], steps) if arm in ml.ARMS else None
    winners = Counter()
    for t in targets:
        for x in front:
            if x["worst"] <= t:
                winners[x["sha256"]] += 1
                break
    base = max(0.001, front[0]["area"])
    high = max(base, front[-1]["area"])
    fastest = max(1.0e-5, front[-1]["worst"])
    choices = []
    for i, q in enumerate(front):
        key = q["sha256"]
        if (arm, key) in tried:
            continue
        left = front[max(0, i - 1)]
        right = front[min(len(front) - 1, i + 1)]
        t = deadline(q, targets)
        margin = max(0.0, (t - q["worst"]) / max(0.01, t))
        premium = math.log(q["area"] / base)
        attract = math.log(q["area"] / left["area"])
        dt = math.log(max(0.001, q["worst"]) / max(0.001, right["worst"]))
        da = math.log(right["area"] / q["area"])
        low = base / q["area"]
        urgency = fastest / max(fastest, q["worst"])
        if arm == "reclaim86":
            # The first pass protects real SDC winners, the next two
            # sample the two sides of a large discontinuity.
            weight = (1.15 if winners[key] else 0.0) + 0.10 * min(winners[key], 3) + 0.23 * margin
            weight += 0.6 * min(1.0, 3 * attract) + 0.14 * min(1.0, premium)
            if steps == 17:
                weight = 0.32 * weight + 0.77 * urgency + 0.26 * min(1.0, premium)
            if steps == 19:
                weight = 0.59 * weight + 0.35 * low + 0.23 * (i == 0)
        else:
            cliff = math.sqrt(max(0.0, dt * da)) + 0.25 * min(1.0, dt)
            speed_front = arm == "share86" and steps == 14
            weight = (
                (0.9 * urgency + 0.28 * min(1.0, premium) + 0.10 * bool(winners[key]))
                if speed_front
                else (
                    0.9 * min(1.0, cliff)
                    + 0.32 * low
                    + 0.20 * (0 < i < len(front) - 1)
                    + 0.19 * bool(winners[key])
                    + 0.12 * urgency
                )
            )
            if arm in ("refit", "timing84"):
                # Interleave fixed-area refinement rather than always
                # choosing the fastest image in the archive.
                weight += 0.32 * (q["area"] <= math.sqrt(base * high)) + 0.14 * (i > 0)
                if i == len(front) - 1:
                    weight -= 0.5
        if arm == "neural87":
            # Neural candidates compete for a sparse knee and a fast endpoint.
            weight = (
                (weight + 0.12 * urgency)
                if steps == 12
                else (0.92 * urgency + 0.22 * min(1.0, premium))
            )
        if estimates:
            weight += 0.68 * estimates[i][-1]
        choices.append((-weight, i, arm, q, t))
    return min(choices)[2:] if choices else None


class Search(old.Search):
    def targeted(self, arm, parent, cap):
        from semantic80 import Skip
        from importlib import import_module

        mod = import_module(arm)
        h = parent["sha256"]
        assert (arm, h) not in self.tried and sha(parent["path"]) == h
        self.tried.add((arm, h))
        name = "d" + float(cap).hex().replace("+", "p").replace("-", "m")
        opts = {}
        if arm == "neural87":
            opts = dict(rewrite=self.variant != "no_rewrite", mapping=self.variant != "no_mapping")
            name += "_r%dm%d" % (opts["rewrite"], opts["mapping"])
        base = self.root / "jobs" / arm / h / name
        base.mkdir(parents=True, exist_ok=True)
        identity = dict(
            parent=h, deadline=cap, source=sha(mod.__file__), timing=self.fingerprint, options=opts
        )
        marker = base / "completion.json"
        if not marker.exists():
            try:
                answers = mod.run(P(parent["path"]), base, self.load, cap, **opts)
                status = "ok"
            except Skip as e:
                answers = {}
                status = "skipped: " + str(e)
            nets = {k: sha(base / k / "net.v") for k in answers}
            data = dict(identity=identity, status=status, results=nets, detail=answers)
            tmp = base / "complete.tmp"
            tmp.write_text(json.dumps(data))
            tmp.replace(marker)
        data = json.loads(marker.read_text())
        assert data["identity"] == identity and len(data["results"]) <= 3
        accepted = []
        for tag, digest in data["results"].items():
            path = base / tag / "net.v"
            assert sha(path) == digest
            q = self.candidate(tag + "_" + arm + "_" + h[:12], path)
            assert q["sha256"] == digest
            self.meta.append(
                dict(parent=old.prev.stats(parent), child=old.prev.stats(q), stage=arm)
            )
            accepted.append(eligible(q) and q["worst"] <= cap + 1e-6 and q["area"] < parent["area"])
        return data["status"], int(any(accepted))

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
        self.variant = variant
        agent = ml.Agent(self.log[0], sorted(p - self.offset for p in self.grid), variant)

        def record(arm, key, start, stop, reserved="", constraint="", decision="", saving=""):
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
            reward = 0.78 * old.credit(h1 - h0, g) + 0.22 * min(1.0, dual * 100.0)
            children = self.log[start:stop]
            assert len(children) % len(self.grid) == 0
            nr = len(children) // len(self.grid)
            unique = {r["sha256"] for r in children}
            assert nr <= 3, (arm, nr)
            trials[arm] += 1
            quality[arm] += reward
            cost[arm] += 0.5 + nr / 3.0
            ancestor = key
            for factor in (0.5, 0.25, 0.125):
                if ancestor not in parents_of:
                    break
                prev, ancestor = parents_of[ancestor]
                quality[prev] += factor * reward
            for k in unique - initial:
                parents_of.setdefault(k, (arm, key))
            extra = dict(
                seed=agent.first["sha256"],
                model=agent.tag,
                weights=agent.digest,
                embedding=agent.identifier,
                context="",
                prediction="",
                outcome="",
            )
            if arm in ml.ARMS:
                parent = pool[key]
                pred = agent.predict([(parent, arm)], len(trace))[0]
                obs = ml.target(parent, children[:: len(self.grid)], reward)
                extra.update(
                    context=json.dumps(
                        ml.context(parent, agent.first, arm, len(trace), agent.limits)
                    ),
                    prediction=json.dumps(pred),
                    outcome=json.dumps(obs),
                )
                agent.feedback(arm, pred, obs)
            trace.append(
                dict(
                    step=len(trace) + 1,
                    arm=arm,
                    parent=key,
                    children=len(unique),
                    added=nr,
                    **extra,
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
                    deadline=constraint,
                    decision=decision,
                    saving=saving,
                )
            )

        queue = list(prior.batches("full", roots))
        deadlines = sorted(p - self.offset for p in self.grid)

        def introduce():
            kind, rows = queue.pop(0)
            i = len(self.log)
            for mode, path, h in rows:
                assert sha(path) == h
                self.candidate(mode, path)
            record(kind, "", i, len(self.log), kind)

        for step in range(count):
            if queue and (step % 2 == 0 or count - step <= len(queue)):
                introduce()
                continue
            fast = front[-1] if front else min(self.log, key=rank)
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
            estimates = agent.predict([(pool[key], arm) for _, _, _, key, arm in offers], step)
            # Keep V86's uncertainty bonus. Replace the relative preference
            # for conventional actions with a calibrated contextual correction.
            _, _, _, key, arm = min(
                (v - est[-1], i, j, k, a) for (v, i, j, k, a), est in zip(offers, estimates)
            )
            pick = opportunity(front, self.tried, step, deadlines, agent)
            cap = ""
            decision = ""
            saving = ""
            if pick:
                arm, r, cap = pick
                key = r["sha256"]
                pool[key] = r
                decision = "area_cap"
            self.forced = pool[key]
            start = len(self.log)
            if arm in EXTRA:
                decision, saving = self.targeted(arm, self.forced, cap)
            else:
                self.improve(arm, 1)
            self.forced = None
            history.append(profile(pool[key]["path"], key))
            record(arm, key, start, len(self.log), constraint=cap, decision=decision, saving=saving)
        assert len(set((a["arm"], a["parent"]) for a in trace)) == len(trace)
        assert len(trace) <= count
        assert pareto(self.log) == front
