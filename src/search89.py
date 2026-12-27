"""V89. Equal 48-decision budgets. Payloads are generated from the current input."""

from collections import defaultdict
import time
import json
import search86 as v86
from search87 import old, sha, load, write, rank, pareto, prior
import search88 as v88

VARIANTS = ("full", "no_seeds", "no_path", "no_reward", "no_sharing", "no_recovery", "no_critical", "no_compete", "no_both", "v86_long", "v87_long", "v88_long")
CONTROLS = VARIANTS[-3:]
PREFIX = 32
BUDGET = 48


def families(variant):
    assert variant in VARIANTS
    return prior.families("full")


class Search(v88.Search):
    def run(self, variant, roots, tags, count):
        assert variant in VARIANTS and count >= PREFIX
        self.ablation = variant
        n = len(self.log)
        if variant in CONTROLS:
            # Exact released algorithm with its native count parameter.
            super().run("full" if variant == "v88_long" else variant, roots, tags, count)
        else:
            from policy89 import launch

            start = variant if variant in ("no_path", "no_reward") else "full"
            # A minimum-budget theorem run needs one slot inside the 32 decisions.
            ext = getattr(self, "theorem", None)
            prefix = PREFIX - int(ext is not None and not ext.protect and count == PREFIX)
            super().run(start, roots, tags, prefix)
            self.variant = "full"
            if self.schedule_log and len(self.schedule_log) == prefix and count > prefix:
                launch(self, variant, n, count)
        columns = {k: "" for r in self.schedule_log for k in r}
        self.schedule_log = [{**columns, **r} for r in self.schedule_log]
        assert len(self.schedule_log) <= count and all(
            int(q["added"]) <= 3 for q in self.schedule_log
        )
        assert len({(q["arm"], q["parent"]) for q in self.schedule_log}) == len(self.schedule_log)


def scenario(
    work, dest, suite, name, top, grid, sdc, baseline, oldraw, newraw, roots, variant, steps=BUDGET,
    *, theorem=None
):
    start = time.monotonic()
    x = Search(work, suite, name, top, grid, sdc)
    if theorem is not None:
        if variant in CONTROLS:
            raise ValueError("theorem search requires the adaptive controller")
        x.theorem = theorem
    seen = {}
    tags = defaultdict(set)
    for row in baseline:
        f = row["path"]
        if f not in seen:
            seen[f] = sha(f)
        assert seen[f] == row["sha256"]
        x.cache.setdefault(row["sha256"], row)
        x.log.append(row.copy())
    for d in (oldraw, newraw):
        for mode, f in old.prev.additions(d):
            kind = f.parent.parent.name.split("_")[0]
            offset = len(x.log)
            x.add(mode, f)
            if kind in old.FAMILIES:
                tags[kind].update(r["sha256"] for r in x.log[offset:])
    initial = len(x.log)
    initial_nets = len(x.cache)
    x.run(variant, roots, tags, steps)
    if theorem is not None and theorem.protect:
        theorem.commit(x, initial)
    mark = initial + sum(a["added"] for a in x.schedule_log[:20]) * len(grid)
    early = x.log[:mark]
    origin = pareto(early) + [min((r for r in early if r["period"] == p), key=rank) for p in grid]
    checkpoint = initial + sum(a["added"] for a in x.schedule_log[:PREFIX]) * len(grid)
    prefix = x.log[:checkpoint]
    keep = pareto(prefix) + [min((r for r in prefix if r["period"] == p), key=rank) for p in grid]
    _, picks, front = x.finish_at(dest)
    # Keep the protected checkpoints alongside the final native Pareto front.
    write(dest / "early.csv", origin)
    write(dest / "checkpoint.csv", keep)
    write(
        dest / "submitted.csv",
        list({(r["period"], r["sha256"]): r for r in front + keep + origin}.values()),
    )
    stats = dict(
        suite=suite,
        name=name,
        variant=variant,
        initial=initial,
        rows=len(x.log),
        unique=len(x.cache),
        steps=len(x.schedule_log),
        front=len(front),
        wall=round(time.monotonic() - start, 4),
        initial_unique=initial_nets,
        new_unique=len(x.cache) - initial_nets,
        scored_slots=sum(a["added"] for a in x.schedule_log),
    )
    tmp = dest / "pending.json"
    tmp.write_text(json.dumps(stats))
    tmp.replace(dest / "complete89.json")
    print(
        "SCENARIO89",
        suite,
        name,
        variant,
        stats["steps"],
        stats["new_unique"],
        len(front),
        stats["wall"],
        flush=True,
    )
    return picks, front
