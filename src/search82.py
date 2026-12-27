"""Separate counterfactual searches, shared pure transforms. No comparator inputs."""

from pathlib import Path as P
from collections import Counter
from functools import lru_cache
import math
import search81 as prev
from search81 import load, sha, rank, pareto, write, GRID
from explore82 import FAMILIES
from pack75 import cell

TOGGLES = {
    "no_speed": "speed82",
    "no_map": "wide82",
    "no_heap": "arith82",
    "no_joint": "factor82",
    "no_adapt": "adapt",
}
VARIANTS = ("full", *TOGGLES)
ARMS = ("speed82", "phasecut81", "recover", "refit")
STEPS = 20


def hv(rows, corner):
    # The dominated rectangle is clipped to a *fixed* seed-derived reference.
    x, y = corner
    area = 0.0
    top = y
    for r in pareto(rows):
        if r["area"] >= x:
            break
        if r["worst"] < top:
            area += (x - r["area"]) * (top - r["worst"])
            top = r["worst"]
    return area / (x * y)


@lru_cache(1024)
def profile(path, digest):
    bag = Counter()
    with open(path) as f:
        for line in f:
            m = cell.match(line)
            if m:
                bag[m[1].rsplit("_", 1)[0]] += 1
    n = max(sum(bag.values()), 1)
    return {k: v / n for k, v in bag.items()}


def distance(a, b):
    return 1 - sum(min(v, b.get(k, 0)) for k, v in a.items())


class Beam(prev.Search):
    def seeds(self, count, near=False):
        if self.forced is not None:
            return [self.forced]
        return super().seeds(count, near)

    def schedule(self, disabled, budget):
        self.forced = None
        arms = [a for a in ARMS if a != disabled]
        dynamic = disabled != "adapt"
        self.schedule_log = []
        band = Counter()
        credit = Counter()
        neighborhood = []
        ref = (
            max(0.1, 1.55 * min(r["area"] for r in self.log)),
            max(0.1, 1.75 * min(r["worst"] for r in self.log)),
        )
        past = hv(self.log, ref)
        for step in range(budget):
            unique = list({r["sha256"]: r for r in self.log}.values())
            front = pareto(unique)
            extremes = front or [min(unique, key=rank)]
            fast = min(extremes, key=lambda r: r["worst"])
            small = extremes[0]
            if dynamic:
                # Rebuild an epsilon-neighborhood of the measured envelope.
                # Keep interval endpoints and each constraint's actual incumbent.
                targets = [
                    min((x for x in self.log if x["period"] == p), key=rank) for p in self.grid
                ]
                winners = {x["sha256"] for x in targets}
                queue = [fast, small, *targets, *self.seeds(10, True)]
                # Keep a near-front parent after an uphill speed or area move.
                close = sorted(
                    (r for r in unique if not r["drc"] and r["hold"] >= 0),
                    key=lambda r: (
                        min(
                            max(
                                r["worst"] / max(0.001, f["worst"]),
                                r["area"] / max(0.01, f["area"]),
                            )
                            for f in extremes
                        ),
                        r["mode"],
                    ),
                )
                seen = set()
                for r in close:
                    fam = r["mode"].split("_")[0].rstrip("0123456789")
                    if fam in seen:
                        continue
                    seen.add(fam)
                    queue.append(r)
                    if len(seen) >= 10:
                        break
                pool = list({r["sha256"]: r for r in queue}.values())
                offers = []
                for i, r in enumerate(pool):
                    h = r["sha256"]
                    portrait = profile(r["path"], h)
                    novelty = min((distance(portrait, a) for a in neighborhood), default=1.0)
                    for arm in arms:
                        if (arm, h) in self.tried:
                            continue
                        n = band[arm]
                        # The bonus decays only with measured trials, independent
                        # of execution order, processor speed or cache hits.
                        ucb = (
                            (credit[arm] / n + 0.28 * math.sqrt(math.log(step + 2) / n))
                            if n
                            else 4.0
                        )
                        timing = arm in ("speed82", "refit")
                        focus = (fast if timing else small)["sha256"] == h
                        x = (
                            ucb
                            + (0.27 if focus else 0)
                            + 0.16 * (h in winners)
                            + 0.35 * novelty
                            + 0.12 / (1 + i)
                        )
                        # A speed excursion can create a promising recovery parent.
                        if arm in ("recover", "phasecut81") and "_speed82_" in r["mode"]:
                            x += 0.14
                        offers.append((-x, i, arms.index(arm)))
                if not offers:
                    break
                _, idx, j = min(offers)
                seed = pool[idx]
                arm = arms[j]
            else:
                # Equal cyclic transform allocation, no gain or diversity feedback.
                pool = list(
                    {
                        r["sha256"]: r
                        for r in [fast, small, *self.seeds(20, True), *sorted(unique, key=rank)]
                    }.values()
                )
                choices = [
                    (a, r)
                    for a in arms[step % len(arms) :] + arms[: step % len(arms)]
                    for r in pool
                    if (a, r["sha256"]) not in self.tried
                ]
                if not choices:
                    break
                arm, seed = choices[0]
            self.forced = seed
            n0 = len(self.log)
            self.improve(arm, 1)
            self.forced = None
            value = hv(self.log, ref)
            assert value + 1e-12 >= past
            reward = min(1.0, max(0.0, (value - past) * 350))
            band[arm] += 1
            credit[arm] += reward
            neighborhood.append(profile(seed["path"], seed["sha256"]))
            self.schedule_log.append(
                dict(
                    step=step + 1,
                    arm=arm,
                    parent=seed["sha256"],
                    children=len({r["sha256"] for r in self.log[n0:]}),
                    hv0=past,
                    hv1=value,
                    reward=reward,
                    adaptive=int(dynamic),
                    area_ref=ref[0],
                    delay_ref=ref[1],
                )
            )
            past = value

    def finish_at(self, dest):
        work = self.root
        self.root = P(dest)
        self.root.mkdir(exist_ok=True, parents=True)
        if self.schedule_log:
            write(self.root / "schedule.csv", self.schedule_log)
        done = self.finish()
        self.root = work
        return done
