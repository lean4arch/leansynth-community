"""Neural ranking for truth-preserving, bounded local rewrites and technology mapping.

Two small regression networks are trained once per process, solely on
deterministic synthetic cuts measured with the active Liberty tables.
One predicts the best delay after re-sizing a decomposition, the other
predicts the cost of a particular pin binding and drive assignment.
Only full truth-word and incremental MCMM checks can commit a move.
"""

from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import math
import random
import time
import numpy as np
from pack75 import tech
from phasecut81 import Design
from semantic80 import Skip
from size75 import load as library, size
from timing84 import Incremental, _catalog, arc, tables


@lru_cache(None)
def pin_data(k, p):
    # Approximate load lines at one input slew and two reference loads.
    # These are features. Labels below use the original nonlinear tables.
    y = tech()[4][k]
    a = arc(0, k, y, p, 100, 4000)
    b = arc(0, k, y, p, 100, 20000)
    if a is None or b is None:
        raise Skip("missing local arc")
    return a[0], (b[0] - a[0]) / 16000.0, tables()[0][0, k, p]


def features(plan, state, load):
    # Ordered cut wires are local to this call. No net id, cell name,
    # workload id, performance table or target-design label is a feature.
    area, _, pins, _, _, _ = tech()
    end = next(reversed(plan))
    feats = [0.0] * 9 if len(plan) == 1 else []
    local = {}
    for z, (k, q) in plan.items():
        if z == end:
            c = load
        else:
            up, uq = plan[end]
            c = sum(pin_data(up, p)[2] for p, x in zip(pins[up], uq) if x == z)
        t = -1.0e12
        peak = charge = 0
        for p, x in zip(pins[k], q):
            off, slope, ci = pin_data(k, p)
            a, w = local[x] if x in local else state[x]
            dt = off + slope * (c - 4000)
            if a + dt > t:
                t, late, edge, sw, cap = a + dt, a, slope, w, ci
            peak = max(peak, w)
            charge += ci
        local[z] = (t, max(10, 2 * (t - late) // 3))
        feats.extend((t, late, edge, sw, cap, peak, charge, c, area[k]))
    return feats


def measure(plan, state, load):
    """Worst late arrival on synthetic cuts including internal transition propagation."""
    _, _, pins, _, out, _ = tech()
    caps, limits, _ = tables()
    end = next(reversed(plan))
    worst = -1.0e12
    from timing84 import CORNERS
    for i in range(len(CORNERS)):
        vals = state.copy()
        penalty = 0.0
        for z, (k, q) in plan.items():
            if z == end:
                c = load
            else:
                up, uq = plan[end]
                c = sum(caps[i, up, p] for p, x in zip(pins[up], uq) if x == z)
            t = -1.0e12
            slew = 0
            for p, x in zip(pins[k], q):
                a, w = vals[x]
                v = arc(i, k, out[k], p, w, c)
                if v is None:
                    raise Skip("missing label arc")
                t, slew = max(t, a + v[0]), max(slew, v[2])
            vals[z] = (t, slew)
            lim, sl = limits[i, k, out[k]]
            penalty += min(800, max(0, c - lim) * 0.02 + max(0, slew - sl))
        worst = max(worst, t + 0.12 * slew + penalty)
    return worst


def fit(samples, seed):
    """Fit an 18-24-1 tanh MLP by back-propagation, with fixed validation split."""
    x = np.asarray([f for f, y in samples], dtype=np.float64)
    y = np.asarray([y for f, y in samples], dtype=np.float64)
    # Learn the correction to the nominal load lines.
    y -= x[:, 9]
    n = (len(y) * 9) // 10
    scale = np.maximum(x[:n].std(0), 1.0e-7)
    center = x[:n].mean(0)
    x = np.clip((x - center) / scale, -5.0, 5.0)
    bias = float(y[:n].mean())
    dev = max(1.0, float(y[:n].std()))
    y = (y - bias) / dev
    rng = np.random.RandomState(seed)
    w = [rng.normal(0.0, 0.19, (18, 24)), np.zeros(24), rng.normal(0.0, 0.10, 24), np.zeros(1)]
    mom = [np.zeros_like(a) for a in w]
    sq = [np.zeros_like(a) for a in w]
    for e in range(1, 161):
        idx = rng.randint(n, size=128)
        a = x[idx]
        h = np.tanh(a @ w[0] + w[1])
        err = (h @ w[2] + w[3] - y[idx]) / len(idx)
        dh = (1.0 - h * h) * err[:, None] * w[2]
        for i, g in enumerate((a.T @ dh, dh.sum(0), h.T @ err, np.array([err.sum()]))):
            mom[i] = 0.9 * mom[i] + 0.1 * g
            sq[i] = 0.999 * sq[i] + 0.001 * g * g
            w[i] -= (
                0.009
                * math.sqrt(1.0 - 0.999**e)
                / (1.0 - 0.9**e)
                * mom[i]
                / (np.sqrt(sq[i]) + 1.0e-8)
            )

    def infer(feats):
        a = np.asarray(feats, dtype=np.float64)
        z = np.clip((a - center) / scale, -5.0, 5.0)
        return a[:, 9] + bias + dev * (np.tanh(z @ w[0] + w[1]) @ w[2] + w[3])

    test = np.tanh(x[n:] @ w[0] + w[1]) @ w[2] + w[3]
    stats = dict(
        train=n,
        validation=len(y) - n,
        mae_ps=round(float(np.abs(test - y[n:]).mean()) * dev, 4),
        baseline_mae_ps=round(float(np.abs(y[n:] * dev + bias).mean()), 4),
        digest=hashlib.sha256(
            b"".join(np.round(t, 8).tobytes() for t in [center, scale, np.array([bias, dev]), *w])
        ).hexdigest(),
    )
    return infer, stats


@lru_cache(None)
def models():
    """Stratify data by Boolean function, then vary arrival, slew and drive."""
    rand = random.Random(870037)
    _, _, pins, _, _, _ = tech()
    alts = library()[3]
    funcs = [v[0][1] for _, v in sorted(_catalog().items()) if v[0][1] in alts]
    multi = [k for k in funcs if len(pins[k]) > 1]
    mapping, rewriting = [], []
    for j in range(1600):
        k = rand.choice(funcs)
        plan = {}
        if j % 3:
            low = k
            k = rand.choice(multi)
            plan[7] = low, tuple(range(len(pins[low])))
            args = [7] + list(range(len(pins[low]), len(pins[low]) + len(pins[k]) - 1))
            rand.shuffle(args)
        else:
            args = list(range(len(pins[k])))
        plan[8] = (k, tuple(args))
        state = {i: (-rand.randint(0, 550), rand.randint(40, 420)) for i in range(7)}
        peak = max(state[i][0] for _, q in plan.values() for i in q if i != 7)
        state = {i: (a - peak, s) for i, (a, s) in state.items()}
        c = round(10 ** rand.uniform(3.0, 4.9))
        scores = []
        for new in (plan, {i: (rand.choice(alts[cell]), q) for i, (cell, q) in plan.items()}):
            try:
                f = features(new, state, c)
                y = measure(new, state, c)
            except Skip:
                continue
            mapping.append((f, y))
            scores.append(y)
        if len(scores) == 2:
            rewriting.append((mapping[-2][0], min(scores)))
    r, rs = fit(rewriting, 8701)
    m, ms = fit(mapping, 8702)
    return r, m, dict(rewrite=rs, mapping=ms)


class Ranked(Incremental):
    """Use bounded beam expansion; the learned interface only returns a rank."""

    def __init__(self, g, load, conf, deadline, rewrite, mapping):
        super().__init__(g, load, conf)
        self.rnet, self.mnet, self.training = models() if rewrite or mapping else (None, None, {})
        self.use_rewrite, self.use_map = rewrite, mapping
        self.deadline = round(deadline * 1000)
        self.drives = library()[3]

    def bindings(self, plan):
        # A cut can retain the lower cell but select a new pin order, a
        # different logical phase, or a different drive on either gate.
        yield plan
        for z, (k, q) in plan.items():
            opts = self.drives.get(k, ())
            for alt in (opts if len(opts) <= 4 else opts[:3] + opts[-1:]):
                if alt != k:
                    yield {**plan, z: (alt, q)}

    def offers(self, z, area_only):
        # Enumerate the same logical domain in every ablation. Structures
        # with different ordered leaves or truth functions are distinct.
        bases = {}
        for plan in self.alternatives(z):
            key = tuple((u, k.rsplit("_", 1)[0], args) for u, (k, args) in plan.items())
            bases.setdefault(key, plan)
            if len(bases) >= 36:
                break
        if not bases:
            return
        self.stats["rewrite_options"] += len(bases)
        root_load = self.cap[0][z]
        g = self.g
        state = self.state[0]
        before = state[z][0]
        # Timing mode is stronger when the current worst path misses SDC.
        urgency = min(1.0, max(0.0, (self.score[2] - self.deadline) / max(1, self.score[2])))

        def sorted_plans(proposals, network, label):
            items = []
            for plan in proposals:
                if all(g.nodes[v] == rec for v, rec in plan.items()) and label == "map":
                    continue
                cost = sum(g.area[k] - g.area[g.nodes[u][0]] for u, (k, q) in plan.items())
                if label == "map" and (
                    (area_only and cost >= 0) or self.area + cost > self.start_area + self.headroom
                ):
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
            if network is not None:
                scores = network([a[0] for a in items])
                self.stats[label + "_inferences"] += len(items)
            else:
                scores = [a[0][9] for a in items]
            ranked = []
            for i, ((f, plan, cost, anchor), y) in enumerate(zip(items, scores)):
                if not math.isfinite(y):
                    raise ValueError("non-finite cut score")
                # Compare across different cuts in the same global time frame.
                # An input-load penalty guards against unnecessary high-drive choices.
                delta = anchor + float(y) - before
                pin = (f[6] + f[15]) * 0.004
                score = (
                    cost / 100.0 + 0.45 * delta + pin
                    if area_only
                    else delta + cost / (540.0 + 350.0 * urgency) + pin
                )
                ranked.append((round(score, 4), i, plan))
            return sorted(ranked)

        # Rewriting ranks alternate decompositions before technology expansion.
        first = sorted_plans(bases.values(), self.rnet if self.use_rewrite else None, "rewrite")
        shortlisted = [plan for _, _, plan in first[:3]]
        self.stats["beam"] += len(shortlisted)
        # Mapping ranks the bound cuts after expanding legal drive assignments.
        bound = [p for plan in shortlisted for p in self.bindings(plan)]
        self.stats["map_options"] += len(bound)
        second = sorted_plans(bound, self.mnet if self.use_map else None, "map")
        for _, _, plan in second[:4]:
            if not self.valid(z, plan):
                raise ValueError("mismatched truth word, tap or topological rank")
            self.stats["checked"] += 1
            yield plan


def run(src: Path, d: Path, load: float, deadline: float, rewrite=True, mapping=True):
    src, d = Path(src), Path(d)
    if not math.isfinite(load) or load < 0 or not math.isfinite(deadline):
        raise ValueError("invalid timing request")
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
    conf = conf.get("constraints", conf)
    start = time.monotonic()
    t = Ranked(g, load, conf, deadline, rewrite, mapping)
    base, last = t.score, 0
    result = {}
    for tag, area_only in [("NeuralStep", False), ("NeuralTrim", True)]:
        # Incremental.optimize commits only after all affected cones are
        # re-evaluated at three corners. The trial budget spans both stages.
        t.optimize(area_only)
        if t.stats["committed"] == last:
            continue
        last = t.stats["committed"]
        target = d / tag
        target.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=target) as tmp:
            raw = Path(tmp) / "raw.v"
            g.write(raw)
            sized = size(raw, Path(tmp) / "net.v", load)
            if sized["unresolved"]:
                continue
            (Path(tmp) / "net.v").replace(target / "net.v")
        row = dict(
            kind="neural87",
            stage=tag,
            source=str(src),
            deadline=deadline,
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
