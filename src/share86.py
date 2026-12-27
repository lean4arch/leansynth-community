"""V86: load-sensitive remapping of shared, mapped combinational cones.

All identities use complete local truth words on physical support nets. Only
single-output cells are rewritten. Other cells and aliases are fixed and are
included in the capacitive loads and timing of their neighbours.
"""

from polish80 import CORNERS
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import math
import re
import time
from pack75 import cell, wire
from phasecut81 import Design, columns
from semantic80 import Skip
from size75 import size
from timing84 import Incremental, _catalog, arc


class Shared:
    def __init__(self, g, t, deadline):
        self.g, self.t = g, t
        self.catalog = _catalog()
        self.target = int(round(1000 * deadline))
        self.critical = set(t.critical())
        self.base = g.nodes
        self.loads = {z: tuple(c[z] for c in t.cap) for z in self.base}
        self.next_id = max(map(int, re.findall(wire + r"(?:cell)?(\d+)", "\n".join(g.lines)))) + 1
        self.hot = set(self.critical)
        # Include the branch feeding each critical sink. Criticality is
        # determined by STA, not by cell naming or a circuit identifier.
        for z in sorted(self.critical):
            self.hot.update(g.nodes[z][1])
        self.area = g.area

    def signature(self, nodes, z):
        leaves = tuple(sorted({x for v in nodes for x in self.base[v][1] if x not in nodes}))
        if not 1 <= len(leaves) <= 4:
            return None
        return leaves, self.g.word(nodes, leaves, z)

    def inputs(self, k, args, corner):
        return sum(self.t.caps[corner, k, p] for p in self.g.pins[k])

    def price(self, rec, load):
        k, args = rec
        # Compare complete triplets of loads. Preserve per-view arrivals and
        # slew until the last stage, and screen electrical limits first.
        worst = 0
        bad = 0
        pin_load = 0
        for i, c in enumerate(load):
            t, s = 0, 0
            for p, v in zip(self.g.pins[k], args):
                a, _, w, _, _ = self.t.state[i].get(v, self.t.pi)
                q = arc(i, k, self.g.out[k], p, w, c)
                if q is None:
                    return (100, 10**12, 10**12)
                t = max(t, a + q[0])
                s = max(s, q[2])
            limit, slew = self.t.limits[i, k, self.g.out[k]]
            bad += int(c > limit) + int(s > slew)
            worst = max(worst, t + s // 5)
            pin_load = max(pin_load, self.inputs(k, args, i))
        return bad, worst, pin_load

    def choices(self, signature, default=None):
        if not signature:
            return []
        leaves, target = signature
        options = self.catalog.get((len(leaves), target), ())
        # Sample both low-area and high-drive options for common functions.
        options = options if len(options) <= 14 else options[:7] + options[-7:]
        result = [default] if default else []
        for _, k, perm in options:
            args = tuple(leaves[j] for j in perm)
            if (k, args) not in result:
                result.append((k, args))
        return result

    def choose(self, signature, load, fast, budget, default=None):
        if not signature:
            return None
        valid = []
        for rec in self.choices(signature, default):
            bad, t, pin = self.price(rec, load)
            if bad:
                continue
            a = self.area[rec[0]]
            rank = (t + pin // 100, a) if fast else (max(0, t - budget), a, t + pin // 100)
            valid.append((rank, t, rec))
        if not valid:
            return None
        _, t, rec = min(valid)
        # Independently check the selected pin binding on the actual leaves.
        leaves, target = signature
        mask, bits = columns(len(leaves))
        args = dict(zip(leaves, bits))
        k, q = rec
        if (self.g.table(self.g.expr[k], [args[x] for x in q]) & mask) != target:
            raise ValueError("invalid shared-cone truth match")
        return t, rec

    def receiver(self, z, y):
        k, args = self.base[y]
        return tuple(
            sum(self.t.caps[i, k, p] for p, x in zip(self.g.pins[k], args) if x == z)
            for i in range(len(CORNERS))
        )

    def redirect(self, z, new, users):
        # Every rewritten pin observes an identical truth function.
        return {
            y: (self.base[y][0], tuple(new if x == z else x for x in self.base[y][1]))
            for y in users
        }

    def moves(self, fast):
        # A move is accepted into a batch only if its write and support
        # sets are disjoint from the other moves' neighbourhoods.
        g, t, base = self.g, self.t, self.base
        plan, touched, clones, counts = {}, set(), {}, Counter()
        delta = 0

        def accept(changes, deleted, kind, clone=None):
            nonlocal delta
            write = set(changes) | set(deleted)
            footprint = set(write)
            for v in write:
                if v in base:
                    footprint.update(base[v][1])
                if v in changes:
                    footprint.update(changes[v][1])
            if not touched.isdisjoint(footprint):
                return False
            cost = sum(self.area[k] for k, q in changes.values()) - sum(
                self.area[base[v][0]] for v in write if v in base
            )
            if not fast and cost >= 0:
                return False
            if fast and delta + cost > max(80000, t.start_area // 40):
                return False
            plan.update(changes)
            for v in deleted:
                plan[v] = None
            if clone is not None:
                clones[clone] = changes[clone]
            counts[kind] += 1
            touched.update(footprint)
            delta += cost
            return True

        if not fast:
            # Collapse redundant drivers with identical functions and
            # support. A blocked net may supply its value but cannot vanish.
            tests = 0
            for sig, group in g.existing.items():
                if len(group) < 2:
                    continue
                donor = min(group, key=t.rank.get)
                for z in group:
                    if tests >= 100 or len(plan) > 800:
                        break
                    if z == donor or z in g.blocked or z in touched or donor in touched:
                        continue
                    users = sorted(t.users[z])
                    if not users or len(users) > 20 or any(y not in base for y in users):
                        continue
                    tests += 1
                    c = tuple(x + y for x, y in zip(self.loads[z], self.loads[donor]))
                    late = max(self.price(base[u], self.loads[u])[1] for u in (donor, z))
                    budget = late + (0 if z in self.hot or donor in self.hot else 110)
                    win = self.choose(sig, c, False, budget, base[donor])
                    if win and win[0] <= budget:
                        edits = self.redirect(z, donor, users)
                        edits[donor] = win[1]
                        accept(edits, {z}, "merged")
                if tests >= 100:
                    break
        pool = [z for z in base if 2 <= len(t.users[z]) <= 40]
        pool.sort(
            key=lambda z: (
                int(z not in self.hot) if fast else int(z in self.hot),
                -max(self.loads[z]) if fast else -self.area[base[z][0]],
                z,
            )
        )
        for z in pool[: 140 if fast else 220]:
            if len(plan) > 850 or z in touched:
                continue
            users = sorted(
                (y for y in t.users[z] if y in base),
                key=lambda y: (y not in self.critical, -t.state[0][y][0], y),
            )
            if not users:
                continue
            sig = self.signature((z,), z)
            load = self.loads[z]
            _, old, old_pin = self.price(base[z], load)
            # Absorb the shared driver into an individual receiver, without
            # deleting it if another output still needs the original value.
            saved, change = 0, {}
            for y in users[:5]:
                if y in touched:
                    continue
                target = self.signature((z, y), y)
                if not target:
                    continue
                old_y = self.price(base[y], self.loads[y])[1]
                bound = old_y + (0 if y in self.hot else 75)
                win = self.choose(target, self.loads[y], fast, bound)
                if not win:
                    continue
                time_y, rec = win
                gain = self.area[base[y][0]] - self.area[rec[0]]
                if time_y <= bound and (
                    (fast and old_y - time_y > 8 + max(0, -gain) // 2000)
                    or (not fast and gain >= 0)
                ):
                    change[y] = rec
                    saved += gain
            if change:
                drop = {z} if z not in g.blocked and set(t.users[z]) == set(change) else set()
                if (fast or saved or drop) and accept(change, drop, "absorbed"):
                    continue
            if not sig:
                continue
            # Compare a single re-sized/reordered root against a split at
            # a critical receiver boundary and at a capacitance median.
            bound = old + (
                0 if z in self.hot else min(150, max(0, self.target - t.score[2]) // 3 + 45)
            )
            whole = self.choose(sig, load, fast, bound, base[z])
            if fast and z in self.hot and len(clones) < 32:
                cap = [self.receiver(z, y) for y in users]
                median = 1
                total = 0
                for j, v in enumerate(cap):
                    total += v[0]
                    if 2 * total >= load[0]:
                        median = j + 1
                        break
                cuts = sorted({1, median, sum(y in self.critical for y in users)})
                offers = []
                for m in cuts:
                    if not 0 < m < len(users):
                        continue
                    left = tuple(sum(v[i] for v in cap[:m]) for i in range(len(CORNERS)))
                    right = tuple(x - y for x, y in zip(load, left))
                    if min(right) < 0:
                        continue
                    hot = self.choose(sig, left, True, bound, base[z])
                    cold = self.choose(sig, right, False, old + 100, base[z])
                    if not hot or not cold or cold[0] > old + 100:
                        continue
                    # Include the new load of both replicas on the cut's
                    # predecessors in the ranking and check their cap limits.
                    drivers = (hot[1], cold[1])
                    feasible = True
                    penalty = 0
                    for x in sig[0]:
                        if x not in t.edges:
                            continue
                        k, _, port = t.edges[x]
                        for i in range(len(CORNERS)):

                            def charge(rec):
                                return sum(
                                    t.caps[i, rec[0], p]
                                    for p, w in zip(g.pins[rec[0]], rec[1])
                                    if w == x
                                )

                            diff = sum(charge(u) for u in drivers) - charge(base[z])
                            feasible &= t.cap[i][x] + diff <= t.limits[i, k, port][0]
                            penalty = max(penalty, diff // 90)
                    if feasible:
                        offers.append((hot[0] + penalty + 15, m, drivers))
                if offers:
                    score, m, (hi, lo) = min(offers)
                    if score < min(old, whole[0] if whole else old):
                        new = self.next_id + len(clones)
                        edits = self.redirect(z, new, users[:m])
                        edits.update({z: lo, new: hi})
                        if accept(edits, set(), "split", new):
                            continue
            if whole and whole[1] != base[z]:
                new_t, new_rec = whole
                if (fast and new_t + 6 < old) or (not fast and new_t <= bound):
                    accept({z: new_rec}, set(), "recovered")
        return plan, clones, dict(counts), delta

    def write(self, path, plan, clones):
        g = self.g
        nodes = self.base.copy()
        for z, rec in plan.items():
            if rec is None:
                del nodes[z]
            else:
                nodes[z] = rec
        g.nodes = nodes
        try:
            g.write(path)
        finally:
            g.nodes = self.base
        if clones:
            lines = path.read_text().splitlines()
            start = next(i for i, line in enumerate(lines) if cell.match(line))
            decls, instances = [], []
            for z, (k, q) in clones.items():
                decls.append(f"  wire {wire}{z};")
                ports = [(g.out[k], z), *zip(g.pins[k], q)]
                conn = ", ".join(f".{p}({wire}{v})" for p, v in ports)
                instances.append(f"  {k} {wire}cell{z} ({conn});")
            lines[start:start] = decls + instances
            path.write_text("\n".join(lines) + "\n")


def run(src: Path, d: Path, load: float, deadline: float) -> dict:
    src, d = Path(src), Path(d)
    start = time.monotonic()
    if src.stat().st_size > 24000000:
        raise Skip("shared cone work limit")
    if not math.isfinite(load) or load < 0 or not math.isfinite(deadline):
        raise ValueError("invalid timing request")
    g = Design(src)
    if not g.nodes:
        return {}
    if len(g.nodes) > 72000:
        raise Skip("shared cone graph limit")
    t = Incremental(g, load, {})
    arm = Shared(g, t, deadline)
    answers = {}
    for tag, fast in [("ShareFast", True), ("ShareArea", False)]:
        plan, clones, counts, delta = arm.moves(fast)
        if not plan:
            continue
        folder = d / tag
        folder.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=folder) as tmp:
            path = Path(tmp) / "raw.v"
            arm.write(path, plan, clones)
            sized = size(path, Path(tmp) / "net.v", load)
            if not fast and sized["area"] >= sum(
                arm.t.lib[m[1]][0] for line in g.lines if (m := cell.match(line))
            ):
                continue
            (Path(tmp) / "net.v").replace(folder / "net.v")
        row = dict(
            kind="shared86",
            tag=tag,
            source=str(src),
            deadline=deadline,
            moves=counts,
            estimated_delta=delta / 10000,
            sized=sized,
            seconds=round(time.monotonic() - start, 5),
        )
        (folder / "done.json").write_text(json.dumps(row))
        answers[tag] = row
    return answers
