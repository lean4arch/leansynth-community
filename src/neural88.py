"""Area-constrained neural cut ranking with a frozen synthetic calibration split.

The parent netlist supplies the default area budget. Embedded lookup tables
supply both training labels and the physical screen. No design identifiers,
external measurements, solution archives or DC reference points are inputs.
"""

from polish80 import CORNERS
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import math
import random
import time
import numpy as np
from pack75 import cell, tech
from phasecut81 import Design
from semantic80 import Skip
from size75 import load as library, size
from timing84 import _catalog, arc
from neural87 import Ranked as OldRanked, models as raw_models, features, measure


def _basis(f, estimate):
    # Residual bias depends on stage count and the shape of the output load
    # curve. The products correct the reference line at high slew and load.
    two = float(f[8] > 0)
    edge = f[11] * f[16] / 1000.0
    load = f[16] / 20000.0
    wave = f[12] / 200.0
    corr = (estimate - f[9]) / 100.0
    return (
        1.0,
        two,
        corr,
        edge,
        load,
        wave,
        load * wave,
        edge * wave,
        edge * load,
        two * load,
        two * corr,
        two * edge,
        wave * wave,
        max(0.0, load - 1.0),
        max(0.0, edge - 0.6),
        max(0.0, wave - 1.0),
        f[9] / 1000.0,
        f[10] / 1000.0,
        f[8] / 1e5,
        f[17] / 1e5,
        f[13] / 4000.0,
        f[14] / 200.0,
        f[15] / 10000.0,
    )


def _calibrate(net):
    """Separate generated circuits for fitting and held-out validation.

    Both samples in a pair share the same logic, boundary and load. The split
    keeps a pair together. Ridge regression only corrects residuals of the
    frozen neural model. A reliability estimate enters physical screening.
    """
    rng = random.Random(880043)
    pins = tech()[2]
    alts = library()[3]
    funcs = [v[0][1] for _, v in sorted(_catalog().items()) if v[0][1] in alts]
    multi = [k for k in funcs if len(pins[k]) > 1]
    data = []
    for j in range(960):
        k = rng.choice(funcs)
        plan = {}
        args = list(range(len(pins[k])))
        if j % 2:
            plan[7] = k, tuple(args)
            k = rng.choice(multi)
            args = [7] + list(range(len(args), len(args) + len(pins[k]) - 1))
            rng.shuffle(args)
        plan[8] = k, tuple(args)
        state = {x: (-rng.randint(0, 900), rng.randint(20, 520)) for x in range(7)}
        peak = max(state[x][0] for _, q in plan.values() for x in q if x != 7)
        state = {x: (v - peak, w) for x, (v, w) in state.items()}
        c = round(10 ** rng.uniform(2.9, 4.95))
        try:
            pair = []
            for p in [plan, {v: (rng.choice(alts[k]), q) for v, (k, q) in plan.items()}]:
                pair.append((features(p, state, c), measure(p, state, c)))
            data.extend(pair)
        except Skip:
            continue
    n = 2 * (len(data) * 3 // 8)
    xs, ys = zip(*data)
    pred = net(xs)
    residual = np.asarray(ys) - pred
    mat = np.asarray([_basis(x, e) for x, e in zip(xs, pred)])
    w = np.zeros(mat.shape[1])
    # Iteratively reweighted residual fit with a guard against outlier arcs.
    for _ in range(4):
        weight = 1.0 / np.maximum(1.0, np.abs(residual[:n] - mat[:n] @ w) / 55.0)
        a = mat[:n].T * weight
        w = np.linalg.solve(a @ mat[:n] + 0.8 * np.eye(mat.shape[1]), a @ residual[:n])

    def correction(a):
        return np.clip(a @ w, -250.0, 250.0)

    def infer(feats):
        raw = net(feats)
        return raw + correction(np.asarray([_basis(x, e) for x, e in zip(feats, raw)]))

    err = np.abs(residual - correction(mat))
    stats = dict(
        fit=n,
        validation=len(data) - n,
        before_mae_ps=round(float(np.abs(residual[n:]).mean()), 4),
        mae_ps=round(float(err[n:].mean()), 4),
        sigma_ps=round(float(np.median(err[:n])), 4),
        digest=hashlib.sha256(np.round(w, 8).tobytes()).hexdigest(),
    )
    return infer, stats


@lru_cache(None)
def models():
    r, m, s = raw_models()
    inf, stats = _calibrate(m)
    return r, inf, dict(**s, calibration=stats)


def area_units(g):
    """Include frozen buffers, multi-output cells and unmodifiable instances."""
    costs = library()[0]
    return sum(round(costs[m[1]][0] * 10000) for line in g.lines if (m := cell.match(line)))


def units(x):
    if not math.isfinite(x) or x < 0:
        raise ValueError("invalid area constraint")
    return math.floor(x * 10000 + 1.0e-6)


class Ranked(OldRanked):
    def __init__(self, g, load, conf, deadline, rewrite, mapping, area_cap=None):
        super().__init__(g, load, conf, deadline, rewrite, mapping)
        if mapping:
            self.rnet, self.mnet, self.training = models()
        total = area_units(g)
        self.frozen = total - self.start_area
        self.limit = total if area_cap is None else units(area_cap)
        # Scale area prices by the active technology rather than circuit size.
        self.quantum = min(a for a in g.area.values() if a > 0)
        self.reserve_target = 6 * self.quantum
        self.headroom = min(self.headroom, max(0, self.limit - total))
        self.uncertainty = self.training["calibration"]["sigma_ps"] if mapping else 0.0

    def bindings(self, plan):
        yield from super().bindings(plan)
        # Simultaneous lower/upper drive substitutions can be area-neutral
        # even when increasing either drive in isolation cannot fit.
        if len(plan) != 2:
            return
        (u, (a, x)), (v, (b, y)) = plan.items()
        for ia in self.drives.get(a, ())[:3]:
            if ia == a:
                continue
            for ib in self.drives.get(b, ())[:3]:
                if ib != b:
                    yield {u: (ia, x), v: (ib, y)}

    def _arrival(self, i, k, q, y, c, local):
        """Corner-aware estimate with actual transitions and output load."""
        at, sw = -(10**18), 0
        for p, x in zip(self.lib[k][1], q):
            if x in local:
                high, slew = local[x]
            else:
                high, _, slew, _, _ = self.state[i].get(x, self.pi)
            a = arc(i, k, y, p, slew, c)
            if a:
                at, sw = max(at, high + a[0]), max(sw, a[2])
        if at == -(10**18):
            raise Skip("unpriced binding")
        return at, sw

    def _physical(self, z, plan):
        # Estimate input-driver delay changes as well as the output delay.
        # The subsequent transaction recomputes the entire affected cone.
        g = self.g
        worst = -1.0e12
        for i, state in enumerate(self.state):
            charge = {}
            for v, (k, q) in plan.items():
                prev, args = g.nodes[v]
                for p, x in zip(g.pins[k], q):
                    charge[x] = charge.get(x, 0) + self.caps[i, k, p]
                for p, x in zip(g.pins[prev], args):
                    charge[x] = charge.get(x, 0) - self.caps[i, prev, p]
            local = {}
            penalty = 0.0
            for x in sorted(
                (x for x in charge if x not in plan and x in self.edges and charge[x]),
                key=self.rank.get,
            ):
                k, q, y = self.edges[x]
                c = self.cap[i][x] + charge[x]
                local[x] = self._arrival(i, k, q, y, c, local)
                a, w = self.limits[i, k, y]
                penalty += min(600.0, 0.03 * max(0, c - a) + max(0, local[x][1] - w))
            for x, (k, q) in plan.items():
                c = self.cap[i][x] + charge.get(x, 0)
                local[x] = self._arrival(i, k, q, g.out[k], c, local)
                a, w = self.limits[i, k, g.out[k]]
                penalty += min(600.0, 0.03 * max(0, c - a) + max(0, local[x][1] - w))
            worst = max(worst, local[z][0] + 0.12 * local[z][1] + penalty)
        return worst

    def offers(self, z, area_only):
        if not self.use_map:
            yield from super().offers(z, area_only)
            return
        g = self.g
        bases = {}
        for plan in self.alternatives(z):
            key = tuple((x, k.rsplit("_", 1)[0], q) for x, (k, q) in plan.items())
            bases.setdefault(key, plan)
            if len(bases) >= 36:
                break
        self.stats["rewrite_options"] += len(bases)
        if not bases:
            return
        i = max(range(len(CORNERS)), key=lambda i: self.state[i][z][0])
        state = self.state[i]
        root_load = self.cap[i][z]
        before = state[z][0] + 0.12 * state[z][2]
        budget = self.limit - self.frozen - self.area
        pressure = max(0.0, 1.0 - max(0, budget) / self.reserve_target)
        urgency = min(1.0, max(0.0, (self.score[2] - self.deadline) / max(1, self.score[2])))

        def stage(plans, net, label):
            items = []
            for plan in plans:
                cost = sum(g.area[k] - g.area[g.nodes[x][0]] for x, (k, q) in plan.items())
                if label == "map":
                    if all(g.nodes[x] == p for x, p in plan.items()):
                        continue
                    if (
                        (area_only and cost >= 0)
                        or cost > max(0, budget)
                        or self.area + cost > self.start_area + self.headroom
                    ):
                        self.stats["area_pruned"] += 1
                        continue
                boundary = {x for _, args in plan.values() for x in args if x not in plan}
                signals = {x: state.get(x, self.pi) for x in boundary}
                anchor = max(s[0] for s in signals.values())
                vec = {x: (max(-1300, s[0] - anchor), s[2]) for x, s in signals.items()}
                try:
                    f = features(plan, vec, root_load)
                except Skip:
                    continue
                items.append((f, plan, cost, anchor))
            if not items:
                return []
            if net:
                scores = net([f for f, *_ in items])
                self.stats[label + "_inferences"] += len(items)
            else:
                scores = [f[9] for f, *_ in items]
            result = []
            for j, ((f, plan, cost, anchor), y) in enumerate(zip(items, scores)):
                if not math.isfinite(y):
                    raise ValueError("non-finite mapping score")
                diff = anchor + float(y) - before
                bias = (cost / self.quantum) * (
                    340.0 if area_only else (7.0 + 14.0 * pressure) / (1.0 + urgency)
                )
                estimate = diff + bias + 0.0015 * (f[6] + f[15])
                result.append((round(estimate, 4), j, plan, bias))
            return sorted(result)

        first = stage(bases.values(), self.rnet if self.use_rewrite else None, "rewrite")
        # Include the unchanged Boolean decomposition for drive-only moves.
        beam = [plan for _, _, plan, _ in first[:4]] + [{z: g.nodes[z]}]
        self.stats["beam"] += len(beam)
        bindings = {tuple(plan.items()): plan for p in beam for plan in self.bindings(p)}
        self.stats["map_options"] += len(bindings)
        second = stage(bindings.values(), self.mnet, "map")
        physical = []
        for rank, (score, index, plan, bias) in enumerate(second[:7]):
            if rank >= 3 and score > second[0][0] + 2.5 * self.uncertainty:
                break
            if not self.valid(z, plan):
                raise ValueError("truth word, boundary or rank mismatch")
            self.stats["checked"] += 1
            try:
                exact = self._physical(z, plan) - before + bias
            except Skip:
                continue
            self.stats["reranked"] += 1
            physical.append((round(0.94 * exact + 0.06 * score, 4), index, plan))
        for _, _, plan in sorted(physical)[:4]:
            yield plan

    def reserve(self):
        """Free slack away from the worst paths before spending it on timing."""
        critical = set(self.critical())

        def rank(z):
            k, _ = self.g.nodes[z]
            return -self.g.area[k], len(self.users[z]), z

        for z in sorted((z for z in self.g.nodes if z not in critical), key=rank)[:32]:
            if (
                self.stats["trials"] >= 12
                or self.stats["visits"] >= 6500
                or self.start_area - self.area >= self.reserve_target
            ):
                break
            for plan in self.offers(z, True):
                if self.transact(plan):
                    self.stats["moves"] += 1
                    self.stats["pretrim"] += 1
                break


def run(
    src: Path, d: Path, load: float, deadline: float, rewrite=True, mapping=True, area_cap=None
):
    src, d = Path(src), Path(d)
    if not math.isfinite(load) or load < 0 or not math.isfinite(deadline):
        raise ValueError("invalid timing request")
    if area_cap is not None:
        units(area_cap)
    if src.stat().st_size > 24000000:
        raise Skip("mapped file limit")
    g = Design(src)
    if len(g.nodes) > 72000:
        raise Skip("mapped graph limit")
    if not g.nodes:
        return {}
    cfg = next(
        (
            p / "timing" / "constraints.json"
            for p in (d, *d.parents[:5])
            if (p / "timing" / "constraints.json").is_file()
        ),
        None,
    )
    conf = json.loads(cfg.read_text()) if cfg else {}
    start = time.monotonic()
    t = Ranked(g, load, conf.get("constraints", conf), deadline, rewrite, mapping, area_cap)
    base, last = t.score, 0
    result = {}
    t.reserve()
    for tag, area_only in [("NeuralStep", False), ("NeuralTrim", True)]:
        t.optimize(area_only)
        if t.stats["committed"] == last:
            continue
        last = t.stats["committed"]
        if t.area + t.frozen > t.limit:
            t.stats["over_cap"] += 1
            continue
        target = d / tag
        target.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=target) as tmp:
            raw = Path(tmp) / "raw.v"
            g.write(raw)
            sized = size(raw, Path(tmp) / "net.v", load)
            if sized["unresolved"] or round(10000 * sized["area"]) > t.limit:
                t.stats["size_pruned"] += 1
                continue
            (Path(tmp) / "net.v").replace(target / "net.v")
        row = dict(
            kind="neural88",
            stage=tag,
            source=str(src),
            deadline=deadline,
            area_cap=t.limit / 10000,
            frozen_area=t.frozen / 10000,
            rewrite=rewrite,
            mapping=mapping,
            stats=dict(t.stats),
            training=t.training,
            before=base,
            estimated=t.score,
            sized=sized,
            seconds=round(time.monotonic() - start, 4),
        )
        (target / "done.json").write_text(json.dumps(row))
        result[tag] = row
    return result
