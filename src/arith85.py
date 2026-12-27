"""Bounded, certified arithmetic recovery and joint compressor/carry mapping.

Reuse the original paired SUM/COUT proofs and signed-weight accounting.  The
compression schedule, final carry predecessors and pin phases are chosen
together using characterized arcs and the downstream cost at each export.
No circuit labels or external results participate in the search.
"""

from polish80 import CORNERS
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import math
import arith84 as ar
from pack75 import prefix, tech, V, MASK
from semantic80 import Skip
from speed82 import graph_info, cidx, sidx


@lru_cache(None)
def bindings():
    """All exact two/three-input elementary bindings, including pin order."""
    area, expr, pins, _, outputs, evaluate = tech()
    arcs = ar.db()[1]
    options = defaultdict(list)
    for k in sorted(expr):
        n = len(pins[k])
        if n not in (2, 3) or not k.endswith(("_1", "_2")):
            continue
        if any(s in k for s in ("lpflow", "clk", "probe", "dly", "iso", "delay")):
            continue
        if not all((i, k, outputs[k], p) in arcs for i in range(len(CORNERS)) for p in pins[k]):
            continue
        for perm in permutations(range(n)):
            t = evaluate(expr[k], tuple(V[j] for j in perm)) & MASK[n]
            for phase in (0, 1):
                options[n, t ^ (MASK[n] * phase)].append((k, perm, phase))
    return dict(options)


class Builder(ar.Builder):
    def __init__(self, net, region, first, timing, speed):
        super().__init__(net, region, first, timing)
        self.bindings = bindings()
        self.speed = speed
        self.sum_index = None
        self.tail = [max(t[1].get(z, 0) for t in timing) for z, p in region.boundary]

    def exact(self, f, terms, prefer):
        leaves = tuple(sorted({ar.base(x) for x in terms if x >= 2}))
        n = len(leaves)
        env = dict(zip(leaves, V))
        a, b, *rest = [-x if x < 2 else env[ar.base(x)] ^ (-(x & 1)) for x in terms]
        if f == "xor":
            truth = a ^ b
        elif f == "and":
            truth = a & b
        elif f == "or":
            truth = a | b
        elif f == "merge":
            truth = (a & b) | rest[0]
        elif f == "majority":
            truth = (a & b) | ((a ^ b) & rest[0])
        else:
            raise ValueError(f)
        val = truth & MASK[n]
        if val in (0, MASK[n]):
            return int(bool(val))
        for i, wire in enumerate(leaves):
            if val == V[i] & MASK[n]:
                return wire << 1
            if val == ~V[i] & MASK[n]:
                return (wire << 1) | 1
        options = self.bindings.get((n, val))
        if not options:
            return None
        target = None
        if self.sum_index is not None and f == "xor":
            target, prefer = self.region.boundary[self.sum_index]
        chosen = None
        # Propagate the actual external load at sum outputs. Interior
        # transfers are priced at a two-pin load, then sized after rendering.
        for k, perm, phase in options:
            inputs = tuple(leaves[i] for i in perm)
            worst = 0
            for corner, (arr, _, waves, caps, _) in enumerate(self.timing):
                cap = cidx(caps[target] if target is not None and phase == prefer else 8000)
                for pin, x in zip(self.db[2][k], inputs):
                    wave = self.slews.get(x, waves.get(x, sidx(100)))
                    delay = self.arcs[corner, k, self.db[4][k], pin][cap + wave]
                    worst = max(worst, self.times.get(x, arr[x]) + delay)
            area = self.net.lib[k][0]
            penalty = (
                (self.arc if target is not None else self.arc // 3)
                if prefer is not None and phase != prefer
                else 0
            )
            rank = (worst + penalty + (2 if self.speed else 14) * area, area, k, inputs, phase)
            if chosen is None or rank < chosen:
                chosen = rank
        _, _, k, pins, phase = chosen
        return self.emit(k, pins)[0] ^ phase

    def logic(self, f, *terms, prefer=None):
        result = self.exact(f, terms, prefer)
        if result is not None:
            return result
        return super().logic(f, *terms, prefer=prefer)

    def add(self, terms, final=False):
        # Polarities and equal/opposite literals remain semantic signals.
        # Two equal terms reduce to (0,x), opposite terms to (1,0).
        terms = sorted(terms, key=lambda x: (self.arrival(x), x))
        if len(terms) == 2:
            return self.logic("xor", *terms), self.logic("and", *terms)
        a, b, c = terms
        if not self.speed and self.arrival(c) - self.arrival(a) < self.arc:
            return super().add(terms, final)
        carry = self.exact("majority", terms, None)
        prop = self.logic("xor", a, b, prefer=c & 1)
        if carry is None:
            gen = self.logic("and", a, b, prefer=c & 1)
            carry = self.logic("merge", prop, c, gen)
        else:
            self.stats["direct_majority"] += 1
        return self.logic("xor", prop, c), carry

    def stage(self, kind, start, j, terms, outputs, **fields):
        super().stage(kind, start, j, terms, outputs, **fields)
        if kind == "sum":
            self.sum_index = j + 1 if j + 1 < self.region.width else None

    def prefix(self, lo, hi, block_cap):
        """Choose each carry predecessor from a bounded interval DP.

        The selected low carry already exists. Higher pairs form balanced
        contiguous summaries in parallel and are cached across all outputs.
        Reuse of an existing group costs no additional prefix merge.
        """
        estimates = {}

        def estimate(l, r):
            key = l, r
            if key in self.gp:
                return max(map(self.arrival, self.gp[key])), 0
            if key not in estimates:
                mid = self.split_point(l, r)
                a, u = estimate(l, mid)
                b, v = estimate(mid, r)
                estimates[key] = max(a, b) + self.arc, u + v + 1
            return estimates[key]

        for j in range(lo + 1, hi):
            estimates.clear()
            choices = []
            span = 1
            while span <= min(64, j - lo):
                choices.append(j - span)
                choices.append((j - 1) // span * span)
                span *= 2
            if j <= 64:
                choices.append(lo)
            # Avoid long serial runs; use the low endpoint's real arrival
            # plus the estimated delay of the independent upper transfer.
            critical = max(self.ready[: j + 1]) + self.tail[j]
            floor = max(self.ready) + max(self.tail)
            slack = max(0, floor - critical)

            def rank(k):
                upper, cost = estimate(k, j)
                finish = max(self.arrival(self.carry[k]), upper) + self.arc
                weight = 0.045 if self.speed else 0.24
                return (
                    finish
                    + min(slack, 2 * self.arc) * weight * int(cost > 0)
                    + self.arc * weight * cost,
                    cost,
                    -k,
                )

            best = min(sorted(set(choices)), key=rank)
            self.advance(best, j)
        self.sum_index = 0


def choose(net, region, first, timing, deadline):
    """Score complete alternative words, not independently scored levels."""
    trials = []
    for speed, mode in ((True, "early"), (False, "layer")):
        proposal = Builder(net, region, first, timing, speed).synthesize(mode, 4, "none")
        if proposal.cost > 3.2 * region.area:
            continue
        signals = proposal.notes[-1]["terms"]
        arrivals = []
        for j, (x, (_, flip)) in enumerate(zip(signals, region.boundary)):
            inv = proposal.arc if (x ^ flip) & 1 else 0
            arrivals.append(proposal.arrival(x) + proposal.tail[j] + inv)
        peak = max(arrivals)
        cost = proposal.cost / max(1, region.area)
        proposal.stats["projected_ps"] = peak
        proposal.stats["speed"] = int(speed)
        trials.append(
            (
                (max(0, peak - deadline) + 0.08 * peak + 0.35 * proposal.arc * cost, proposal.cost),
                proposal,
            )
        )
    return min(trials, key=lambda v: v[0])[1] if trials else None


def run(src, root, config, periods):
    start = monotonic()
    src, root = Path(src), Path(root)
    load = config["load"]
    if not math.isfinite(load) or load < 0:
        raise ValueError("invalid load")
    head, inputs, outs, g = ar.c.cone81.parse(src)
    if len(g.edges) > 92000:
        raise Skip("word graph limit")
    pairs, detected = ar.c.extract(g, outs, 320000)
    pairs = ar.c.physical_pairs(pairs)
    if len(pairs) < 3:
        raise Skip("no paired sums and carries")
    chosen, dead = ar.c.select(g, outs, pairs, use_ha=True)
    if len(chosen) < 3 or (len(dead) + 2 * len(chosen)) * 40 < detected["ands"]:
        raise Skip("insufficient counter coverage")
    tiles = ar.c.orient(g, outs, chosen, dead)
    if ar.chain_depth(tiles) < 3:
        raise Skip("short arithmetic dependence")
    root.mkdir(exist_ok=True, parents=True)
    offset = sum(config[k] for k in ("in_max", "out_max", "setup"))
    deadline = max(1, round(1000 * (min(periods) - offset)))
    tag = "WordJoint85"
    with TemporaryDirectory(dir=root) as td:
        tmp = Path(td)
        ar.c.emit(head, inputs, outs, g, tiles, tmp, load, 126)
        baseline = tmp / "baseline.v"
        (tmp / "net.v").replace(baseline)
        net = ar.Image(baseline)
        regions, dropped = ar.plan(net, minimum=3)
        if not regions:
            raise Skip("no closed signed heap")
        timing = graph_info(net, load, config["input_slew"])
        first = max(net.wires) + 1
        builds = []
        for region in regions:
            plan = choose(net, region, first, timing, deadline)
            if plan is not None:
                builds.append(plan)
                first = plan.nxt
        if not builds:
            raise Skip("no bounded word replacement")
        ar.render(net, builds, tmp / "raw.v")
        margin = ar.headroom(tmp / "raw.v", load)
        sized = ar.size(tmp / "raw.v", tmp / "net.v", load)
        sized["headroom_moves"] = margin
        source = ar.sha(src)
        pre = ar.ledger81.verify_counter(src, baseline, tiles)
        ar.dump(
            tmp / "tiles.json",
            dict(source=source, result=ar.sha(baseline), tiles=tiles, verified=pre),
        )
        cert = dict(
            source=source,
            baseline=ar.sha(baseline),
            result=ar.sha(tmp / "net.v"),
            tiles=ar.sha(tmp / "tiles.json"),
            words=[b.certificate() for b in builds],
        )
        proof = ar.checkarith84.verify_words(net, ar.Image(tmp / "net.v"), cert)
        ar.dump(tmp / "certificate.json", cert)
        stats = dict(
            words=len(builds),
            width=max(b.region.width for b in builds),
            old_counters=sum(len(b.region.weights) for b in builds),
            new_counters=sum(b.stats["fa"] + b.stats["ha"] for b in builds),
            compressions=sum(b.stats["compressed"] for b in builds),
            max_span=max(b.stats["max_span"] for b in builds),
            speed_words=sum(b.stats["speed"] for b in builds),
            direct_majority=sum(b.stats["direct_majority"] for b in builds),
            dropped=dropped,
        )
        # "kind" denotes the compatible proof format. Algorithm and
        # candidate tags distinguish the generator unambiguously.
        row = dict(
            kind="arith84",
            algorithm="arith85",
            variant=tag,
            source=str(src),
            load=load,
            seed="H",
            sized=sized,
            stats=stats,
            local_proof=proof,
            certificate=ar.sha(tmp / "certificate.json"),
            seconds=round(monotonic() - start, 5),
        )
        ar.dump(tmp / "done.json", row)
        d = root / tag
        d.mkdir(exist_ok=True)
        for f in ("baseline.v", "tiles.json", "certificate.json", "net.v", "done.json"):
            (tmp / f).replace(d / f)
    return {tag: row}
