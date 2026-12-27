"""Bounded estimate of post-mapping quality before spending a search action.

The estimates have no authority to validate or publish a netlist. They use
three-leaf cuts, Liberty truth tables and pin prices, then scale to the current
run's measured incumbent and unmodified dual-phase cover. No design history
or external timing oracle is accessed. Each Predictor belongs to one period.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
import math
from statistics import median

import ordered80


# Tables use the low bit as the first input. These are operation semantics,
# never physical library cell names. The abstract fallback is for standalone
# callers without an active technology binding.
_FUNCTIONS = {"not": (1, 1), "nand": (2, 7), "and": (2, 8),
              "or": (2, 14), "xor": (2, 6), "mux": (3, 216)}
_EPS = 1.e-12


def _cells(weights, cfg):
    import techcontext
    if techcontext.active is None:
        rows = []
        for name, default in (("not", (1, 1)), ("nand", (1, 1)), ("and", None),
                              ("or", None), ("xor", None), ("mux", None)):
            pair = weights.get(name, default)
            if pair is not None:
                n, truth = _FUNCTIONS[name]
                area, delay = pair
                rows.append((n, truth, float(area), (float(delay),) * (3*n)))
        return rows, 0.0, "operator"
    import cellcontext
    from timing80 import timed_cells

    names, records, areas, pins, _ = timed_cells(cfg["input_slew"], cfg["load"])
    caps = []
    cells = []
    catalogue = cellcontext.get()
    for name, record in zip(names, records):
        n, _, _, f, *times = map(int, record.split())
        if n <= 3 and areas[name] > 0:
            cells.append((n, f, areas[name] / 10000., tuple(t / 1000. for t in times)))
            for pin in pins[name]:
                cap = catalogue.inputs.get(name, {}).get(pin)
                if cap and cap > 0:
                    caps.append(cap)
    return cells, median(caps) if caps else 0.0, "liberty"


def _table(f, pin_order, phase):
    # For each input pattern of the cut, fetch the bit at the actual gate
    # address, preserving the association between each function and pin arc.
    result = 0
    for pattern in range(1 << len(pin_order)):
        addr = sum((((pattern ^ phase) >> pos) & 1) << i for i, pos in enumerate(pin_order))
        result |= ((f >> addr) & 1) << pattern
    return result


class _Prices:
    def __init__(self, cells, cap, load):
        self.cap = cap
        self.load = load
        # These are the load coordinates exposed by timing80.timed_cells.
        self.bins = (.0035, .010, max(.015, load))
        matches = defaultdict(set)
        for n, f, area, arcs in cells:
            if not (1 <= n <= 3 and len(arcs) == 3*n and
                    all(math.isfinite(v) and v > 0 for v in (area, *arcs))):
                raise ValueError("invalid gain predictor pin prices")
            for perm in permutations(range(n)):
                cost = tuple(tuple(arcs[n*b + perm.index(k)] for k in range(n)) for b in range(3))
                for phase in range(1 if n == 1 else 1 << n):
                    key = n, _table(f, perm, phase)
                    matches[key].add((phase, area, cost))
        self.matches = {key: tuple(sorted(values)) for key, values in matches.items()}
        if (1, 1) not in self.matches or not any((2, t) in self.matches for t in (7, 8)):
            raise ValueError("no complete gate basis for mapped gain estimate")

    def bin(self, sinks, outputs):
        load = self.cap * (sinks - outputs) + outputs * self.load
        if not self.cap and not outputs:
            return min(2, max(0, sinks - 1).bit_length())
        return min(range(3), key=lambda j: abs(self.bins[j] - load))

    def inverter(self, b):
        return min((area, arcs[b][0]) for _, area, arcs in self.matches[1, 1])


@lru_cache(maxsize=4096)
def _expand(table, positions, n):
    result = 0
    for pattern in range(1 << n):
        index = sum(((pattern >> k) & 1) << i for i, k in enumerate(positions))
        result |= ((table >> index) & 1) << pattern
    return result


def _cuts(a, b, saved, k):
    """Ordered union of the two child cuts, including edge polarities."""
    found = {}
    for left, u in saved[a >> 1]:
        for right, v in saved[b >> 1]:
            pins = tuple(sorted(set(left).union(right)))
            n = len(pins)
            if n > k or pins in found:
                continue
            mask = (1 << (1 << n)) - 1
            x = _expand(u, tuple(pins.index(i) for i in left), n)
            y = _expand(v, tuple(pins.index(i) for i in right), n)
            found[pins] = (x ^ (mask if a & 1 else 0)) & (y ^ (mask if b & 1 else 0))
    return list(found.items())


def _estimate(path, prices, pressure):
    """Propagate dual-polarity area flow and max-plus pin arrival times.

    A cone's cost is divided among its live consumers. This intentionally
    estimates sharing; it is not an exact second technology mapping.
    """
    _, _, g, outputs = ordered80.read(path)
    ports = [v for _, v in outputs]
    live = g.live(ports)
    loads = Counter(v >> 1 for v in ports)
    uses = loads.copy()
    for i in live:
        if g.nodes[i]:
            uses.update(x >> 1 for x in g.nodes[i])
    # On large graphs, bound the cost by using primitive two-input cuts.
    k = 3 if len(live) <= 16384 else 2
    saved, flow = {}, {0: (0., 0.), 1: (0., 0.)}
    counts = Counter()
    depth = max(g.level[v >> 1] for v in ports)
    unit_area, unit_delay = prices.inverter(0)
    gates = sum(bool(g.nodes[i]) for i in live)
    # Identical estimates retain the lower area then lower delay. Normalizing
    # makes the trade-off independent of a library's area and time scales.
    scale = pressure * unit_area * max(gates, 1) / (unit_delay * max(1, depth))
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
            continue
        cuts = _cuts(*node, saved, k)
        if k > 2:
            saved[i].extend(cuts[:6])
        options = [[], []]
        for pins, truth in cuts:
            n = len(pins)
            mask = (1 << (1 << n)) - 1
            for phase in (0, 1):
                f = truth ^ (mask if phase else 0)
                for sign, cell_area, arcs in prices.matches.get((n, f), ()):
                    area, delay = cell_area, 0.
                    for j, pin in enumerate(pins):
                        a, d = flow[2*pin + ((sign >> j) & 1)]
                        area += a
                        delay = max(delay, d + arcs[b][j])
                    options[phase].append((area + scale*delay, area, delay, n))
        direct = [min(x) if x else None for x in options]
        for phase in (0, 1):
            other = direct[1-phase]
            if other:
                _, a, d, n = other
                a += inv_area
                d += inv_time
                options[phase].append((a + scale*d, a, d, n))
            _, area, delay, n = min(options[phase])
            flow[2*i + phase] = area / uses[i], delay
            counts[n] += 1
    return dict(area_flow=math.fsum(flow[v][0] for v in ports),
                arrival=max(flow[v][1] for v in ports), depth=depth, gates=gates,
                shared=sum(n > 1 for n in uses.values()), max_fanout=max(uses.values()),
                compound=counts[3], cut_limit=k)


def _row(row):
    return float(row["area"]), float(row["worst"])


def _eligible(row):
    return int(row.get("drc", 0)) == 0 and float(row.get("hold", 0)) >= 0


def _rank(pair, deadline):
    area, delay = pair
    return max(0., delay - deadline), area, delay


def _relative(value, anchor):
    return (value + _EPS) / (anchor + _EPS)


class Predictor:
    """Estimate a proposed NAND image in the units of the current search log."""

    def __init__(self, src, weights, search):
        self.search = search
        self.deadline = float(search.grid[0]) - float(search.offset)
        cfg = search.cfg["constraints"]
        cells, cap, self.pricing = _cells(weights, cfg)
        self.prices = _Prices(cells, cap, float(cfg["load"]))
        # The unmodified input was already mapped by the same dual envelope
        # routine used for challengers. Reuse that measurement, never rerun it.
        anchor = next((q for q in search.log if q.get("mode") == "Envelope"), None)
        if anchor is None:
            anchor = min(search.log, key=lambda q: _rank(_row(q), self.deadline))
            self.anchored = False
        else:
            self.anchored = True
        self.anchor_area, self.anchor_delay = _row(anchor)
        self.pressure = min(2., max(.1, self.anchor_delay / max(_EPS, self.deadline)))
        self.base = _estimate(src, self.prices, self.pressure)
        self.bias = [0., 0.]
        self.error = 0.
        self.samples = 0

    def predict(self, image):
        stats = _estimate(image, self.prices, self.pressure)
        ratio_a = _relative(stats["area_flow"], self.base["area_flow"])
        ratio_d = _relative(stats["arrival"], self.base["arrival"])
        area = self.anchor_area * ratio_a * math.exp(self.bias[0])
        delay = self.anchor_delay * ratio_d * math.exp(self.bias[1])
        pool = [_row(q) for q in self.search.log if _eligible(q)]
        if not pool:
            pool = [_row(q) for q in self.search.log]
        x, y = min(pool, key=lambda p: _rank(p, self.deadline))
        if y > self.deadline:
            gain = 1. - _relative(delay, y)
        elif delay > self.deadline:
            gain = 1. - _relative(delay, self.deadline)
        else:
            gain = 1. - _relative(area, x)
        # A strictly positive margin means no measured competitor dominates
        # the forecast. Negative margins encode distance inside the frontier.
        front = min(max(1. - _relative(area, a), 1. - _relative(delay, d)) for a, d in pool)
        delta = abs(math.log(ratio_a)) + abs(math.log(ratio_d))
        trust = (.85 if self.anchored else .5) * (1. if self.pricing == "liberty" else .8)
        confidence = trust / (1. + self.error + .25*delta)
        return dict(gain=gain, front_gain=front, area=area, delay=delay, confidence=confidence,
                    deadline=self.deadline, incumbent_area=x, incumbent_delay=y, pricing=self.pricing,
                    envelope_anchor=self.anchored, calibration_count=self.samples,
                    calibration_error=self.error, features=stats, original=self.base)

    def observe(self, pred, row):
        """Bound log-error updates to avoid one outlier dominating later offers."""
        if not row or not _eligible(row):
            return
        a, d = _row(row)
        errors = [math.log(_relative(x, pred[key])) for x, key in ((a, "area"), (d, "delay"))]
        self.samples += 1
        rate = 1. / (1. + self.samples)
        self.error += rate * (max(map(abs, errors)) - self.error)
        for i, value in enumerate(errors):
            self.bias[i] = max(-.7, min(.7, self.bias[i] + rate * max(-.7, min(.7, value))))
