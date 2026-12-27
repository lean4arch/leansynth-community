"""Time-driven local multi-output resynthesis on the native NAND DAG.

No global BDD. Use support-bounded topological strata, exact independent
cut truth tables, and shared extraction. The Liberty-based timing screen
is a pre-map proxy only. The ordinary mapper, MCMM scoring and independent
CEC are still required. No reference QoR or design names are inputs.
"""

from pathlib import Path
from collections import Counter
from tempfile import TemporaryDirectory
from functools import lru_cache
from bisect import bisect_left
from heapq import heapify, heappush, heappop
import json
import time
import cone81
import window80 as w
from semantic80 import Skip


@lru_cache(None)
def delay_table(slew, load):
    """Pessimistic pin/corner envelope in ps for a unit AIG stage.

    Estimate external port loads in units of input pins, not fanout 1.
    Use a nondecreasing envelope for extrapolated tabular data.
    """
    from pack75 import prefix
    from timing82 import db

    caps, arcs = db()
    k = prefix + "nand2_1"
    rows = [v for (_, gate, _, _), v in arcs.items() if gate == k]
    pin = max(v for (_, gate, _), v in caps.items() if gate == k)
    speed = bisect_left((65, 170, 445, 1075), round(1000 * slew))
    delay = [0]
    for n in range(1, 65):
        cap = bisect_left((2800, 7000, 17500, 42500, 105000), n * pin)
        delay.append(max(delay[-1], max(row[6 * speed + cap] for row in rows)))
    return tuple(delay), max(1, round(load * 1e6 / pin))


def analyze(g, outs, live, delays, port):
    load = [0] * len(g.edges)
    at = [0] * len(g.edges)
    tail = [0] * len(g.edges)
    for _, lit in outs:
        load[lit >> 1] += port
    for i in live:
        a, b = g.edges[i]
        load[a >> 1] += 1
        load[b >> 1] += 1
    for i in live:
        a, b = g.edges[i]
        at[i] = max(at[a >> 1], at[b >> 1]) + delays[min(64, load[i])]
    for i in reversed(live):
        cost = tail[i] + delays[min(64, load[i])]
        for lit in g.edges[i]:
            j = lit >> 1
            if tail[j] < cost:
                tail[j] = cost
    return at, tail, load, max((at[r >> 1] for _, r in outs), default=0)


def project(g, leaves, roots, arrival):
    """Import the old implementation and retain all correlated alternatives."""
    order, funcs = w.cuts(g, leaves, roots)
    t = w.Graph(len(leaves))
    pins = dict(zip(leaves, range(2, 2 * len(leaves) + 1, 2)))
    for i, a in enumerate(arrival, 1):
        t.depth[i] = a

    def ref(lit):
        return pins[lit >> 1] ^ (lit & 1)

    for i in order:
        a, b = g.edges[i]
        pins[i] = t.join(ref(a), ref(b))
    base = [pins[i] for i in roots]
    return t, base, funcs


def rebalance(t, roots):
    """Balance associative runs with latest arrivals closest to the root."""
    # Retain a second version of exported intermediates if needed. The
    # union cost below charges for both and for their actual fanout.
    frozen = len(t.edges)
    translated = [2 * i for i in range(frozen)]
    for i in range(t.n + 1, frozen):
        q = list(t.edges[i])
        terms = []
        while q:
            z = q.pop()
            if not z & 1 and z >> 1 > t.n and len(q) + len(terms) < 12:
                q.extend(t.edges[z >> 1])
            else:
                lit = translated[z >> 1] ^ (z & 1)
                terms.append((t.depth[lit >> 1], lit))
        heapify(terms)
        while len(terms) > 1:
            v = t.join(heappop(terms)[1], heappop(terms)[1])
            heappush(terms, (t.depth[v >> 1], v))
        translated[i] = terms[0][1]
    return [translated[z >> 1] ^ (z & 1) for z in roots]


def decompose(t, funcs, arrival):
    """Shared Shannon variants; retain competing orders for each output.

    Decompose either phase, favoring canalizing and late variables. The
    recursive subproblem strictly loses one support variable at each step.
    """
    cf = w.Cofactors(t.n, funcs)
    mask = cf.mask
    lut = {0: 0, mask: 1}
    for i, col in enumerate(cf.cols, 1):
        lut[col] = 2 * i
        lut[mask ^ col] = 2 * i + 1
    choices = {}

    def emit(fn):
        if fn in lut:
            return lut[fn]
        q = min(fn, mask ^ fn)
        order = []
        for j, at in enumerate(arrival):
            a, b = cf.split(q, j)
            if a == b:
                continue
            simple = a in (0, mask) or b in (0, mask)
            order.append((not simple, -(int(a in lut) + int(b in lut)), -at, j, a, b))
        # Two different priors: expose a simple divisor vs put the
        # controlling late input directly on the final MUX.
        first = min(order)
        late = min(order, key=lambda r: (r[2], r[0], r[1], r[3]))
        variants = []
        for _, _, _, i, a, b in dict.fromkeys((first, late)):
            lo, hi = emit(a), emit(b)
            z = t.mux(2 * (i + 1), hi, lo)
            if z not in variants:
                variants.append(z)
        best = min(variants, key=lambda z: (t.depth[z >> 1], z))
        lut[q], lut[q ^ mask] = best, best ^ 1
        choices[q] = variants
        choices[q ^ mask] = [z ^ 1 for z in variants]
        return lut[fn]

    for f in funcs:
        emit(f)
    return [choices.get(f, [lut[f]]) for f in funcs]


def verify(t, chosen, expected):
    """Check all assignments on the joint boundary, including output phase."""
    mask, cols = w.columns(t.n)
    values = [0, *cols]

    def get(z):
        return values[z >> 1] ^ (mask if z & 1 else 0)

    for a, b in t.edges[t.n + 1 :]:
        values.append(get(a) & get(b))
    if [get(z) for z in chosen] != expected:
        raise ValueError("non-equivalent cut replacement")
    return 1 << t.n


def choose(t, base, funcs, arrival, tails, loads, delays, headroom, stats):
    """Jointly optimize exported roots, charging shared nodes exactly once."""
    balanced = rebalance(t, base)
    opts = decompose(t, funcs, t.depth[1 : t.n + 1])
    # Cofactors share common selectors and their complements across roots.
    div = w.Cofactors(t.n, funcs).build(t, list(range(2, 2 * t.n + 1, 2)), "share")
    choices = [
        tuple(dict.fromkeys((x, y, z, *other))) for x, y, z, other in zip(base, balanced, div, opts)
    ]
    # Root load on arcs leaving the cut. Internal fanout is recomputed
    # below for each distinct choice; exporting a node doesn't free it.
    outside = list(loads)
    local = Counter()
    for i in t.live(base):
        local.update(x >> 1 for x in t.edges[i])
    for j, z in enumerate(base):
        outside[j] = max(0, outside[j] - local[z >> 1])
    prices = {}

    def price(xs):
        if xs in prices:
            return prices[xs]
        uses = {}
        stack = []
        for z, load in zip(xs, outside):
            i = z >> 1
            if i not in uses and i > t.n:
                stack.append(i)
            uses[i] = uses.get(i, 0) + load
        while stack:
            i = stack.pop()
            for q in t.edges[i]:
                j = q >> 1
                if j not in uses and j > t.n:
                    stack.append(j)
                uses[j] = uses.get(j, 0) + 1
        at = [0, *arrival] + [0] * (len(t.edges) - t.n - 1)
        area = 0
        for i in sorted(uses):
            if i > t.n:
                a, b = t.edges[i]
                area += 1
                at[i] = max(at[a >> 1], at[b >> 1]) + delays[min(64, max(1, uses[i]))]
        late = [at[z >> 1] + suffix for z, suffix in zip(xs, tails)]
        result = max(late), area, sum(late)
        prices[xs] = result
        return result

    orig = tuple(base)
    old_t, old_a, _ = price(orig)

    def score(xs):
        peak, area, total = price(xs)
        over = area > old_a + max(1, old_a // 5) or peak > max(old_t, headroom)
        return over, max(peak, headroom), area, total

    # Joint moves can reduce cost despite no profitable single-root change.
    pool = [
        orig,
        tuple(balanced),
        tuple(div),
        tuple(o[0] for o in opts),
        tuple(o[-1] for o in opts),
    ]
    best = min(pool, key=score)
    for i in sorted(range(len(base)), key=lambda j: -tails[j]):
        best = min([best] + [best[:i] + (x,) + best[i + 1 :] for x in choices[i]], key=score)
    stats["price_calls"] += len(prices)
    if score(best) >= score(orig):
        return orig
    stats["rows_verified"] += verify(t, best, funcs)
    stats["changed"] += 1
    stats["multiroot_changed"] += int(len(base) > 1)
    stats["joint_changes"] += int(sum(u != v for u, v in zip(best, orig)) > 1)
    stats["faster"] += int(price(best)[0] < old_t)
    return best


def rewrite(g, outs, delays, port, support=6, budget=256, speed=True):
    """Optimize only the highest-impact windows; copy the rest unchanged.

    Every exported root of a stratum is defined exactly once. A side
    branch inside the same stratum is rebuilt from its own independent
    cut. A crossing signal is always an explicit root in the earlier band.
    """
    if not 2 <= support <= 8 or budget < 0:
        raise ValueError("invalid support or window budget")
    live = g.live(x for _, x in outs)
    at, tail, loads, critical = analyze(g, outs, live, delays, port)
    blocks = [
        (leaves, group[i : i + 10])
        for leaves, group in w.windows(g, live, outs, support)
        for i in range(0, len(group), 10)
    ]
    stats = Counter(input_ands=len(live), windows=len(blocks), peak_ps=critical)
    unit = max(1, delays[1])

    def priority(j):
        leaves, roots = blocks[j]
        lateness = max(at[i] + tail[i] for i in roots)
        # Give reconvergent windows a lead within a few stages of the
        # critical path. Keep deterministic ordering on equal scores.
        bonus = min(4, len(roots) - 1) * unit
        return -lateness - bonus, -len(leaves), j

    eligible = (
        i
        for i, (leaves, roots) in enumerate(blocks)
        if 3 <= len(leaves) <= support and len(roots) <= 10
    )
    selected = set(sorted(eligible, key=priority)[:budget])
    result = w.Graph(g.n)
    mapped = [2 * i for i in range(g.n + 1)] + [None] * (len(g.edges) - g.n - 1)
    projected = [0] * len(g.edges)
    origins = [0] * (g.n + 1)
    walked = 0
    for j, (leaves, roots) in enumerate(blocks):
        boundary = [mapped[i] for i in leaves]
        if None in boundary:
            raise ValueError("non-topological window input")
        # Window enumeration is linear in the number of DAG nodes. A
        # small support can nonetheless have a large, reconvergent cone.
        # Do not revisit it indefinitely or recurse through the full DAG.
        inside = set()
        stack = roots.copy()
        stop = set(leaves)
        while stack:
            i = stack.pop()
            if i not in stop and i not in inside:
                inside.add(i)
                stack.extend(x >> 1 for x in g.edges[i])
        walked += len(inside)
        if walked > 4 * len(live) + 2048:
            stats["walk_bound"] += 1
            for i in live:
                if mapped[i] is None:
                    a, b = g.edges[i]
                    mapped[i] = result.join(mapped[a >> 1] ^ (a & 1), mapped[b >> 1] ^ (b & 1))
            break
        order = sorted(inside)
        ref = dict(zip(leaves, boundary))
        if j in selected and 2 <= len(order) <= 64:
            arrivals = [projected[i] for i in leaves]
            t, base, funcs = project(g, leaves, roots, [a // unit for a in arrivals])
            stats["tried"] += 1
            stats["multiroot"] += int(len(roots) > 1)
            values = choose(
                t,
                base,
                funcs,
                arrivals,
                [tail[i] for i in roots],
                [loads[i] for i in roots],
                delays,
                0 if speed else critical,
                stats,
            )
            node = [0, *boundary]
            node.extend([None] * (len(t.edges) - len(node)))

            def wire(z):
                return node[z >> 1] ^ (z & 1)

            for i in t.live(values):
                a, b = t.edges[i]
                node[i] = result.join(wire(a), wire(b))
            ids = [wire(z) for z in values]
        else:
            for i in order:
                a, b = g.edges[i]
                ref[i] = result.join(ref[a >> 1] ^ (a & 1), ref[b >> 1] ^ (b & 1))
            ids = [ref[i] for i in roots]
        for i in range(len(origins), len(result.edges)):
            a, b = result.edges[i]
            origins.append(max(origins[a >> 1], origins[b >> 1]) + unit)
        for i, z in zip(roots, ids):
            mapped[i] = z
            projected[i] = origins[z >> 1] + delays[min(64, loads[i])] - unit
    ports = [(name, mapped[x >> 1] ^ (x & 1)) for name, x in outs]
    used = result.live(z for _, z in ports)
    stats["output_ands"] = len(used)
    stats["peak_after_ps"] = analyze(result, ports, used, delays, port)[-1]
    stats["walked"] = walked
    return result, ports, dict(stats)


def run(src, root, config, periods):
    """Emit native mapped candidates; the caller scores all six SDCs."""
    from drive79 import holdfix
    from size75 import size
    from pack75 import pack
    from wide84 import remap

    start = time.monotonic()
    src, root = Path(src), Path(root)
    head, ins, outs, g = cone81.parse(src)
    if not ins or not outs:
        raise Skip("empty interface")
    if len(g.edges) <= g.n + 1:
        return {}
    load, slew = config["load"], config["input_slew"]
    delays, port = delay_table(slew, load)
    delta = sum(config[k] for k in ("in_max", "out_max", "setup"))
    ticks = sorted(max(1, round(1000 * (p - delta))) for p in periods)
    out = {}
    # At most one full remapping on large DAGs. Keep the slow pack pass
    # only for the area alternative on smaller DAGs. Above the V84
    # wavefront envelope use the linear-storage phase79 cover as cone81
    # does, retaining the local timing-driven rewrite and final sizing.
    recipes = [("WindowTime", True, 6, 7, ticks[0])]
    if len(g.edges) <= 26000:
        recipes.append(("WindowArea", False, 5, 14, ticks[-1]))
    for tag, speed, k, fan, tick in recipes:
        t = time.monotonic()
        image, ports, stats = rewrite(g, outs, delays, port, k, 256, speed)
        if not stats.get("changed") or not stats["output_ands"]:
            continue
        dest = root / tag
        dest.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest) as folder:
            tmp = Path(folder)
            w.write_native(tmp / "reference_nand.v", head, ins, ports, image)
            if len(image.edges) > 78000:
                from remap79 import remap as compact_map

                raw = compact_map(tmp / "reference_nand.v", tmp / "raw.v", 103, 12, fan, 7, 0)
                stats["cover"] = "phase79"
            else:
                raw = remap(
                    tmp / "reference_nand.v",
                    tmp / "raw.v",
                    -tick,
                    16 if len(image.edges) < 10000 else 10,
                    fan,
                    7,
                    0,
                    slew,
                    load,
                    3,
                )
                stats["cover"] = "phase84"
            if speed:
                (tmp / "raw.v").replace(tmp / "packed.v")
                packed = dict(skipped=True)
            else:
                packed = pack(tmp / "raw.v", tmp / "packed.v", 3)
            text, pads = holdfix((tmp / "packed.v").read_text())
            if pads:
                (tmp / "packed.v").write_text(text)
            sized = size(tmp / "packed.v", tmp / "net.v", load)
            row = dict(
                kind="window85",
                source=str(src),
                variant=tag,
                support=k,
                stats=stats,
                raw=raw,
                packed=packed,
                hold_pads=pads,
                sized=sized,
                ticks=tick,
                fan=fan,
                seconds=round(time.monotonic() - t, 6),
                elapsed=round(time.monotonic() - start, 6),
            )
            (tmp / "done.json").write_text(json.dumps(row))
            for f in ("net.v", "done.json"):
                (tmp / f).replace(dest / f)
            out[tag] = row
    return out
