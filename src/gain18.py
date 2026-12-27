"""Share-aware cut-cover pricing and project-local, structure-specific calibration.

The word "exact" applies to area accounting for the chosen estimator cover.
The real mapper can choose a different cover. Only measured rows enter the
published frontier. No measurements are taken by this module.
"""
from collections import Counter
import math
from pathlib import Path

import gain17 as prior
import ordered80


class _Cover:
    """Signed literal -> (area, signed fanins). Primary inputs are free."""

    def __init__(self, cells):
        self.cells = cells
        self.refs = {}

    def _change(self, root, step):
        pending = [root]
        costs = []
        while pending:
            v = pending.pop()
            if v not in self.cells:
                continue
            old = self.refs.get(v, 0)
            new = old + step
            if new < 0:
                raise ValueError("unreferenced cover cell")
            if new:
                self.refs[v] = new
            else:
                del self.refs[v]
            if not old or not new:
                area, pins = self.cells[v]
                costs.append(area)
                pending.extend(pins)
        return math.fsum(costs)

    def ref(self, root):
        return self._change(root, 1)

    def deref(self, root):
        return self._change(root, -1)

    def rebuild(self, roots):
        """Independent reachability walk and pin/port census."""
        pending = list(roots)
        seen = set()
        while pending:
            v = pending.pop()
            if v in self.cells and v not in seen:
                seen.add(v)
                pending.extend(self.cells[v][1])
        refs = Counter(v for v in roots if v in seen)
        for v in seen:
            refs.update(u for u in self.cells[v][1] if u in seen)
        return dict(refs), math.fsum(self.cells[v][0] for v in seen)

    def measure(self, roots):
        added = math.fsum(self.ref(v) for v in roots)
        refs, rebuilt = self.rebuild(roots)
        if refs != self.refs or not math.isclose(added, rebuilt, rel_tol=1e-12):
            raise ValueError("incremental cover disagrees with rebuild")
        arity = Counter(len(self.cells[v][1]) for v in refs)
        removed = math.fsum(self.deref(v) for v in reversed(roots))
        if self.refs or not math.isclose(removed, rebuilt, rel_tol=1e-12):
            raise ValueError("cover dereference did not release all cells")
        return dict(exact_area=added, rebuilt_area=rebuilt, deref_area=removed,
                    cover_cells=len(refs), cover_refs=sum(refs.values()),
                    cover_shared=sum(n > 1 for n in refs.values()),
                    phase_inverters=arity[1], cover_compound=arity[3],
                    ref_verified=True)


def _estimate(path, prices, pressure):
    """Use the original dual-phase DP costs, retaining each winning cut.

    A phase obtained through inversion references the actual opposite-phase
    cell, so the cell is charged once even when both phases are live.
    """
    _, _, g, outputs = ordered80.read(path)
    ports = [v for _, v in outputs]
    live = g.live(ports)
    loads = Counter(v >> 1 for v in ports)
    uses = loads.copy()
    for i in live:
        if g.nodes[i]:
            uses.update(pin >> 1 for pin in g.nodes[i])
    k = 3 if len(live) <= 16384 else 2
    depth = max(g.level[v >> 1] for v in ports)
    gates = sum(bool(g.nodes[i]) for i in live)
    unit_area, unit_delay = prices.inverter(0)
    scale = pressure * unit_area * max(gates, 1) / (unit_delay * max(1, depth))
    saved, flow, cells = {}, {0: (0., 0.), 1: (0., 0.)}, {}
    compound = 0
    for i in sorted(live):
        if not i:
            continue
        node = g.nodes[i]
        b = prices.bin(uses[i], loads[i])
        inv_area, inv_time = prices.inverter(b)
        saved[i] = [((i,), 2)]
        if node is None:
            flow[2*i] = (0., 0.)
            flow[2*i+1] = (inv_area / uses[i], inv_time)
            cells[2*i+1] = (inv_area, (2*i,))
            continue
        cuts = prior._cuts(*node, saved, k)
        if k > 2:
            saved[i].extend(cuts[:6])
        best = [None, None]
        choices = [None, None]
        for pins, truth in cuts:
            n = len(pins)
            mask = (1 << (1 << n)) - 1
            for phase in (0, 1):
                f = truth ^ (mask if phase else 0)
                for sign, price, arcs in prices.matches.get((n, f), ()):
                    area, delay = price, 0.
                    for j, pin in enumerate(pins):
                        a, d = flow[2*pin + ((sign >> j) & 1)]
                        area += a
                        delay = max(delay, d + arcs[b][j])
                    score = (area + scale*delay, area, delay, n)
                    if best[phase] is None or score < best[phase]:
                        best[phase] = score
                        choices[phase] = price, tuple(
                            2*p + ((sign >> j) & 1) for j, p in enumerate(pins))
        # Only direct cuts can feed a phase conversion. A positive inverter
        # cost precludes reciprocal selections.
        for phase in (0, 1):
            score = best[phase]
            literal = 2*i + phase
            cell = choices[phase]
            other = best[1-phase]
            if other:
                _, a, d, n = other
                a += inv_area
                d += inv_time
                alt = (a + scale*d, a, d, n)
                if score is None or alt < score:
                    score, cell = alt, (inv_area, (literal ^ 1,))
            _, area, delay, n = score
            cells[literal] = cell
            flow[literal] = area / uses[i], delay
            compound += int(n == 3)
    return dict(area_flow=math.fsum(flow[v][0] for v in ports),
                arrival=max(flow[v][1] for v in ports), depth=depth, gates=gates,
                shared=sum(n > 1 for n in uses.values()), max_fanout=max(uses.values()),
                compound=compound, cut_limit=k, **_Cover(cells).measure(ports))


class Predictor(prior.Predictor):
    """A caller can explicitly share a plain state dictionary across periods."""

    def __init__(self, src, weights, search, *, exact=True, stratified=True, state=None):
        self.exact = bool(exact)
        self.stratified = bool(stratified)
        self.state = state if state is not None else {}
        self.cache = {}
        self.search = search
        self.deadline = float(search.grid[0]) - float(search.offset)
        cfg = search.cfg["constraints"]
        cells, cap, self.pricing = prior._cells(weights, cfg)
        self.prices = prior._Prices(cells, cap, float(cfg["load"]))
        anchor = next((r for r in search.log if r.get("mode") == "Envelope"), None)
        self.anchored = anchor is not None
        if anchor is None:
            anchor = min(search.log, key=lambda q: prior._rank(prior._row(q), self.deadline))
        self.anchor_area, self.anchor_delay = prior._row(anchor)
        self.pressure = min(2., max(.1, self.anchor_delay / max(prior._EPS, self.deadline)))
        self.base = self._features(src)
        self.samples, self.error, self.bias = 0, 0., [0., 0.]

    def _features(self, image):
        path = Path(image)
        st = path.stat()
        key = (path, st.st_size, st.st_mtime_ns)
        if key not in self.cache:
            if len(self.cache) >= 16:
                self.cache.pop(next(iter(self.cache)))
            estimate = _estimate if self.exact else prior._estimate
            self.cache[key] = estimate(path, self.prices, self.pressure)
        return self.cache[key]

    def _select(self, kind):
        if self.stratified:
            data = self.state.get("gain18", {}).get(kind, {})
            self.samples = data.get("count", 0)
            self.error = data.get("error", 0.)
            self.bias = list(data.get("bias", [0., 0.]))

    def predict(self, image, kind="logic"):
        kind = str(kind)
        self._select(kind)
        stats = self._features(image)
        key = "exact_area" if self.exact else "area_flow"
        ratio_a = prior._relative(stats[key], self.base[key])
        ratio_d = prior._relative(stats["arrival"], self.base["arrival"])
        area = self.anchor_area * ratio_a * math.exp(self.bias[0])
        delay = self.anchor_delay * ratio_d * math.exp(self.bias[1])
        pool = [prior._row(q) for q in self.search.log if prior._eligible(q)]
        if not pool:
            pool = [prior._row(q) for q in self.search.log]
        x, y = min(pool, key=lambda p: prior._rank(p, self.deadline))
        if y > self.deadline:
            gain = 1. - prior._relative(delay, y)
        elif delay > self.deadline:
            gain = 1. - prior._relative(delay, self.deadline)
        else:
            gain = 1. - prior._relative(area, x)
        front = min(max(1. - prior._relative(area, a), 1. - prior._relative(delay, d))
                    for a, d in pool)
        delta = abs(math.log(ratio_a)) + abs(math.log(ratio_d))
        trust = (.85 if self.anchored else .5) * (1. if self.pricing == "liberty" else .8)
        confidence = trust / (1. + self.error + .25*delta)
        return dict(gain=gain, front_gain=front, area=area, delay=delay, confidence=confidence,
                    deadline=self.deadline, incumbent_area=x, incumbent_delay=y, pricing=self.pricing,
                    envelope_anchor=self.anchored, calibration_count=self.samples,
                    calibration_error=self.error, features=stats, original=self.base,
                    exact=self.exact, stratified=self.stratified, kind=kind, area_metric=key,
                    calibration_bias=list(self.bias))

    def observe(self, pred, row):
        if not row or not prior._eligible(row):
            return
        kind = pred.get("kind", "logic")
        self._select(kind)
        super().observe(pred, row)
        if self.stratified:
            self.state.setdefault("gain18", {})[kind] = dict(
                count=self.samples, error=self.error, bias=list(self.bias))
