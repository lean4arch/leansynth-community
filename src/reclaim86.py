"""Constrained area recovery on a mapped, combinational native netlist.

Use a fixed deadline for the whole pass.  Collapse private equivalent cuts,
remove transparent internal buffers, and recover drive on slack-rich paths.
All three timing views are updated after changing both driver and sink loads.
"""

from polish80 import CORNERS
from heapq import heappop, heappush
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import math
import re
import time
from phasecut81 import Design, columns
from pack75 import cell, pin, wire, prefix
from semantic80 import Skip
from size75 import load as library, size
from timing84 import Incremental, arc


class Cover(Design):
    """Include proven identity buffers but preserve all externally tapped nets."""

    def __init__(self, path):
        super().__init__(path)
        self.blocked.clear()
        for i, line in enumerate(self.lines):
            m = cell.match(line)
            if not m:
                if line.strip().startswith("assign "):
                    self.blocked.update(map(int, re.findall(wire + r"(\d+)", line)))
                continue
            k = m[1]
            a = {p: int(x) for p, x in pin.findall(m[2])}
            if k in self.expr and k.startswith(prefix + "buf_") and len(self.pins[k]) == 1:
                if self.table(self.expr[k], [2]) & 3 != 2:
                    raise Skip("non-identity buffer")
                z = a[self.out[k]]
                self.nodes[z] = k, (a[self.pins[k][0]],)
                self.place[z] = i, line.split()[1].split("(")[0]
            elif k not in self.expr or a[self.out[k]] not in self.nodes:
                self.blocked.update(a.values())


class Recover(Incremental):
    max_visits = 38000
    max_trials = 128

    def slack(self):
        # Latest legal arrival per driven pin using its current waveform.
        slack = {}
        for i, state in enumerate(self.state):
            required = dict.fromkeys(self.out, self.deadline)
            for z in reversed(self.order):
                if z not in required:
                    continue
                t = required[z]
                slack[z] = min(slack.get(z, self.deadline), t - state[z][0])
                k, q, y = self.edges[z]
                for p, x in zip(self.lib[k][1], q):
                    if x not in self.edges:
                        continue
                    dt = arc(i, k, y, p, state[x][2], self.cap[i][z])
                    if dt is not None:
                        required[x] = min(required.get(x, self.deadline), t - dt[0])
        return slack

    def proposals(self):
        g = self.g
        slack = self.slack()
        alts = library()[3]
        choices = []

        def offer(kind, plan):
            before = sum(g.area[g.nodes[x][0]] for x in plan)
            after = sum(g.area[r[0]] for r in plan.values() if r is not None)
            gain = before - after
            if gain <= 0:
                return
            margin = min(slack.get(x, self.deadline) for x in plan)
            priority = gain * (32 + min(600, max(0, margin)))
            support = set(plan)
            for x in plan:
                support.update(g.nodes[x][1])
            choices.append((priority, kind, plan, support))

        for z, (k, q) in g.nodes.items():
            for alt in alts.get(k, ()):
                if alt not in g.expr or g.area[alt] >= g.area[k]:
                    continue
                if g.pins[alt] != g.pins[k] or g.expr[alt] != g.expr[k]:
                    continue
                if any(
                    self.cap[i][z] > 0.92 * self.limits[i, alt, g.out[alt]][0] for i in range(len(CORNERS))
                ):
                    continue
                offer("downsize", {z: (alt, q)})
                break
            if z in g.blocked:
                continue
            if not self.users[z]:
                offer("unused", {z: None})
            elif (
                len(q) == 1
                and len(self.users[z]) <= 8
                and (g.table(g.expr[k], [2]) & 3) == 2
                and self.users[z] <= g.nodes.keys()
            ):
                plan = {z: None}
                for y in sorted(self.users[z]):
                    name, args = g.nodes[y]
                    plan[y] = (name, tuple(q[0] if x == z else x for x in args))
                offer("bypass", plan)
        # Exhaustive truth, including pin permutations and tied inputs.
        roots = sorted(g.nodes, key=lambda x: (-g.area[g.nodes[x][0]], -slack.get(x, 0), x))
        for z in roots[:3200]:
            for cut, leaves in g.cuts(z, 4):
                if len(leaves) > 4:
                    continue
                word = g.word(sorted(cut, key=self.rank.get), leaves, z)
                binding = g.single.get((len(leaves), word))
                if binding is None:
                    continue
                _, k, perm = binding
                args = tuple(leaves[j] for j in perm)
                mask, cols = columns(len(leaves))
                if (g.table(g.expr[k], [cols[j] for j in perm]) & mask) != word:
                    raise ValueError("bad cut binding")
                if any(self.users[x] - cut or x in g.blocked for x in cut - {z}):
                    continue
                plan = dict.fromkeys(sorted(cut))
                plan[z] = k, args
                offer("collapse", plan)
        # Independent sets allow a rejected transaction to be bisected
        # without invalidating the logical proof of either half.
        used = set()
        for _, kind, plan, support in sorted(choices, key=lambda x: -x[0]):
            if support.isdisjoint(used):
                used.update(support)
                yield kind, plan

    def apply(self, plan):
        dirty = set(plan)
        for z in plan:
            if z not in self.edges:
                continue
            k, q, _ = self.edges.pop(z)
            del self.g.nodes[z]
            self.area -= self.g.area[k]
            self._charge(k, q, -1)
            for x in set(q):
                self.users[x].remove(z)
            dirty.update(q)
        for z, entry in plan.items():
            if entry is None:
                continue
            k, q = entry
            self.g.nodes[z] = entry
            self.edges[z] = k, q, self.g.out[k]
            self.area += self.g.area[k]
            self._charge(k, q, 1)
            for x in set(q):
                self.users[x].add(z)
            dirty.update(q)
        return dirty

    def attempt(self, items):
        if self.stats["visits"] >= self.max_visits or self.stats["trials"] >= self.max_trials:
            return
        self.stats["trials"] += 1
        plan = {z: e for _, p in items for z, e in p.items()}
        before = {z: self.g.nodes[z] for z in plan}
        dirty = self.apply(plan)
        changed = {}
        accepted = False
        try:
            queue = []
            for z in dirty:
                if z in self.edges:
                    heappush(queue, self.rank[z])
                elif z in plan:
                    if self.users[z] or z in self.out:
                        raise ValueError("tapped deletion")
                    self.drc -= sum(s[z][4] for s in self.state)
            while queue:
                if self.stats["visits"] >= self.max_visits or len(changed) > 6400:
                    raise Skip("incremental visit limit")
                z = self.order[heappop(queue)]
                self.stats["visits"] += 1
                propagate = False
                for i, state in enumerate(self.state):
                    prev = state[z]
                    now = self.evaluate(i, z)
                    if now != prev:
                        changed[i, z] = prev
                        state[z] = now
                        self.drc += now[4] - prev[4]
                        propagate |= now[:3] != prev[:3]
                if propagate:
                    for dst in self.users[z]:
                        if dst not in dirty:
                            dirty.add(dst)
                            heappush(queue, self.rank[dst])
            cost = self.metric()
            # Delay is a hard upper bound, not the objective of this arm.
            if not cost[0] and not cost[1] and cost[2] <= self.deadline and cost[4] < self.score[4]:
                accepted = True
                self.score = cost
                self.stats["commits"] += 1
                for kind, _ in items:
                    self.stats[kind] += 1
        except Skip:
            self.stats["bounded"] += 1
        finally:
            if not accepted:
                self.apply(before)
                for (i, z), v in changed.items():
                    self.state[i][z] = v
                self.drc = self.score[0]
                self.stats["rollback"] += 1
        if not accepted and len(items) > 1:
            mid = len(items) // 2
            self.attempt(items[:mid])
            self.attempt(items[mid:])

    def optimize_fixed(self, deadline):
        self.deadline = deadline
        proposals = list(self.proposals())
        self.stats["proposals"] = len(proposals)
        for i in range(0, len(proposals), 32):
            self.attempt(proposals[i : i + 32])
        if self.g.cost() != self.area:
            raise ValueError("area accounting")
        self.g.inspect()


def run(src: Path, d: Path, load: float, deadline: float):
    start = time.monotonic()
    src, d = Path(src), Path(d)
    if not math.isfinite(deadline) or deadline <= 0 or not math.isfinite(load) or load < 0:
        raise Skip("invalid area recovery budget")
    if src.stat().st_size > 24000000:
        raise Skip("mapped file limit")
    g = Cover(src)
    if len(g.nodes) > 72000:
        raise Skip("mapped graph limit")
    if not g.nodes:
        return {}
    cfg = next(
        (
            p / "timing" / "constraints.json"
            for p in d.parents[:4]
            if (p / "timing" / "constraints.json").is_file()
        ),
        None,
    )
    conf = json.loads(cfg.read_text()) if cfg else {}
    conf = conf.get("constraints", conf)
    timer = Recover(g, load, conf)
    base = timer.score
    timer.optimize_fixed(math.floor(1000 * deadline))
    if timer.area >= timer.start_area or not timer.area:
        return {}
    tag = "ReclaimFixed"
    d.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=d) as temp:
        work = Path(temp)
        g.write(work / "raw.v")
        sized = size(work / "raw.v", work / "net.v", load)
        if sized["unresolved"]:
            return {}
        # Independent whole-DAG replay also detects stale incremental state.
        final = Recover(Cover(work / "net.v"), load, conf).score
        if not sized["replaced"] and final != timer.score:
            raise ValueError("incremental replay mismatch")
        if final[0] or final[1] or final[2] > timer.deadline or final[4] >= base[4]:
            return {}
        row = dict(
            kind="reclaim86",
            variant=tag,
            source=str(src),
            load=load,
            deadline=deadline,
            before=base,
            estimated=final,
            sized=sized,
            stats=dict(timer.stats),
            saved=(base[4] - final[4]) / 10000,
            seconds=round(time.monotonic() - start, 5),
        )
        (work / "done.json").write_text(json.dumps(row))
        place = d / tag
        place.mkdir(exist_ok=True)
        for f in ("net.v", "done.json"):
            (work / f).replace(place / f)
    return {tag: row}
