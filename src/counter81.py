"""Signed half/full adder extraction from native NANDs, with two-output validation.

The physical SUM and COUT of each compressor are matched jointly. Each choice
is proved by complete cut truth tables before insertion. Non-arithmetic residue
uses the same in-tree single-output technology mapper as a normal netlist.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import time


if __package__:
    from . import cone81
else:
    import cone81
from pack75 import tech, prefix, MASK, V
from semantic79 import Skip
from size75 import size
import cellcontext


def physical_pairs(pairs):
    """Keep only the compressor types that exist as a characterized cell.

    Extraction and selection themselves remain usable on a plain AND graph.
    """
    catalog = cellcontext.get()
    if catalog is None:
        return pairs
    available = {n for n, name in ((2, "ha_1"), (3, "fa_1")) if catalog.has(name)}
    if len(available) == 2:
        return pairs
    return [item for item in pairs if len(item[0]) in available]


@lru_cache(None)
def signatures(n):
    """Return exact input and output polarity options for each SUM/COUT pair."""
    result = defaultdict(list)
    for inputs in range(1 << n):
        terms = [(x if not (inputs >> j) & 1 else ~x) & MASK[n] for j, x in enumerate(V[:n])]
        a, b, c = terms + [0] * (3 - n)
        total = a ^ b ^ c
        carry = (a & b) | (a & c) | (b & c)
        for invs in (0, 1):
            for invc in (0, 1):
                key = total ^ (MASK[n] * invs), carry ^ (MASK[n] * invc)
                result[key].append((inputs, invs, invc))
    return result


def evaluate(g, roots, leaves, bound=None):
    """Treat each cut leaf as an independent variable including reconvergences."""
    n = len(leaves)
    vals = dict(zip(leaves, V))
    stack = list(roots)
    cone = set()
    while stack:
        u = stack.pop()
        if u in vals:
            continue
        if u in cone:
            continue
        if u <= g.n:
            raise ValueError("invalid compressor cut")
        cone.add(u)
        if bound is not None and len(cone) > bound:
            return None
        for x in g.edges[u]:
            if x >> 1 not in cone and x >> 1 not in vals:
                stack.append(x >> 1)
    for u in sorted(cone):
        a, b = g.edges[u]
        vals[u] = (vals[a >> 1] ^ (-(a & 1))) & (vals[b >> 1] ^ (-(b & 1)))
    return tuple(vals[x] & MASK[n] for x in roots), cone


def extract(g, outs, budget=110000):
    """Bounded, support-union enumeration of feasible three-input cuts."""
    cuts = [[(i,)] for i in range(len(g.edges))]
    sums = defaultdict(list)
    carries = defaultdict(list)
    live = g.live(x for _, x in outs)
    valid = {n: ({a for a, b in signatures(n)}, {b for a, b in signatures(n)}) for n in (2, 3)}
    stats = Counter(ands=len(live))
    for i in live:
        a, b = (v >> 1 for v in g.edges[i])
        joined = set()
        for p in cuts[a]:
            for q in cuts[b]:
                leaves = tuple(sorted(set(p).union(q)))
                if len(leaves) in (2, 3):
                    joined.add(leaves)
        for leaves in sorted(joined, key=lambda t: (len(t), t))[:16]:
            if stats["cuts"] >= budget:
                break
            stats["cuts"] += 1
            value = evaluate(g, [i], leaves, 24)
            if value is None:
                continue
            cuts[i].append(leaves)
            (word,), _ = value
            s, c = valid[len(leaves)]
            if word in s:
                sums[leaves].append((i, word))
            elif word in c:
                carries[leaves].append((i, word))
        if stats["cuts"] >= budget:
            stats["bounded"] = 1
            break
    pairs = []
    for leaves, slist in sums.items():
        n = len(leaves)
        for s, st in slist[:4]:
            for c, ct in carries.get(leaves, ())[:5]:
                valid = signatures(n).get((st, ct))
                if not valid or s == c or max(leaves) >= min(s, c):
                    continue
                words, cone = evaluate(g, (s, c), leaves)
                if words != (st, ct):
                    raise ValueError("non-local compressor")
                pairs.append((leaves, s, c, valid, cone))
                stats["fa_matches" if n == 3 else "ha_matches"] += 1
    return pairs, stats


def select(g, outs, pairs, use_ha=False):
    """Reserve live compressors, charging a shared node only at its last user."""
    live = g.live(x for _, x in outs)
    uses = Counter(x >> 1 for _, x in outs)
    for i in live:
        uses.update(x >> 1 for x in g.edges[i])
    occupied = set()
    chosen = []
    dead = set()

    def price(leaves, s, c, cone):
        if cone.intersection(dead) or set(leaves).intersection(dead):
            return
        if s in occupied or c in occupied or not uses[s] or not uses[c]:
            return
        delta = Counter(leaves)
        removed = set()
        todo = [s, c]
        while todo:
            z = todo.pop()
            for child in g.edges[z]:
                a = child >> 1
                delta[a] -= 1
                if uses[a] + delta[a] > 0:
                    continue
                if a == s or a == c or a in occupied or a <= g.n:
                    return
                if a in removed or a not in cone:
                    return
                todo.append(a)
                removed.add(a)
        return 2 + len(removed), delta, removed

    proposals = []
    for leaves, s, c, modes, cone in pairs:
        if not use_ha and len(leaves) == 2:
            continue
        score = price(leaves, s, c, cone)
        if score is None:
            continue
        gain = score[0]
        if gain < (6 if len(leaves) == 3 else 3):
            continue
        proposals.append((-len(leaves), -gain, max(s, c), s, c, leaves, modes, cone))
    for _, _, _, s, c, leaves, modes, cone in sorted(proposals, key=lambda x: x[:6]):
        score = price(leaves, s, c, cone)
        if score is None or score[0] < (6 if len(leaves) == 3 else 3):
            continue
        gain, delta, removed = score
        occupied.update([s, c])
        dead.update(removed)
        uses.update(delta)
        chosen.append((leaves, s, c, modes))
    return sorted(chosen, key=lambda x: (min(x[1:3]), x[1], x[2])), dead


def orient(g, outs, chosen, dead):
    """Pairwise parity constraints and deterministic refinement over the tile DAG.

    A full adder is self-dual. Complementing all three of its inputs inverts
    both physical outputs. Half adders have a fixed orientation.
    """
    count = len(chosen)
    anchor = count
    source = {}
    consumers = defaultdict(list)
    for i, (leaves, s, c, modes) in enumerate(chosen):
        inputs, sm, cm = modes[0]
        flip = i if len(modes) > 1 else anchor
        source[s] = (flip, sm)
        source[c] = (flip, cm)
        for j, x in enumerate(leaves):
            consumers[x].append((flip, (inputs >> j) & 1, 4))
    for _, x in outs:
        consumers[x >> 1].append((anchor, x & 1, 4))
    for z in g.live(x for _, x in outs):
        if z in source or z in dead:
            continue
        for x in g.edges[z]:
            if x >> 1 in source:
                consumers[x >> 1].append((anchor, x & 1, 1))
    eq = Counter()
    for z, users in consumers.items():
        a, u = source.get(z, (anchor, int(z > g.n)))
        for b, v, w in users:
            if a != b:
                price = w if z in source or z <= g.n else 1
                eq[min(a, b), max(a, b), u ^ v] += price
    parent = list(range(count + 1))
    parity = [0] * (count + 1)
    rank = [0] * (count + 1)

    def find(z):
        if z == parent[z]:
            return z, 0
        p, v = find(parent[z])
        parent[z] = p
        parity[z] ^= v
        return p, parity[z]

    adj = defaultdict(list)
    for (a, b, x), weight in sorted(eq.items(), key=lambda item: (-item[1], item[0])):
        adj[a].append((b, x, weight))
        adj[b].append((a, x, weight))
        r, s = find(a)
        t, u = find(b)
        if r == t:
            continue
        if rank[r] > rank[t]:
            r, t = t, r
        parent[r] = t
        parity[r] = s ^ u ^ x
        if rank[r] == rank[t]:
            rank[t] += 1
    anchor_phase = find(anchor)[1]
    flags = [find(i)[1] ^ anchor_phase for i in range(count + 1)]
    for sweep in range(6):
        moved = 0
        for i in (range(count) if sweep % 2 == 0 else reversed(range(count))):
            if len(chosen[i][3]) == 1:
                flags[i] = 0
                continue
            benefit = sum(w if flags[i] ^ flags[j] ^ x else -w for j, x, w in adj[i])
            if benefit > 0:
                flags[i] ^= 1
                moved += 1
        if not moved:
            break
    result = []
    for i, (leaves, s, c, modes) in enumerate(chosen):
        mode = modes[0]
        if len(modes) > 1 and flags[i]:
            mode = mode[0] ^ 7, mode[1] ^ 1, mode[2] ^ 1
        words, _ = evaluate(g, (s, c), leaves)
        if mode not in signatures(len(leaves))[words]:
            raise ValueError("incorrect paired phase")
        inputs, sm, cm = mode
        args = tuple((x << 1) | ((inputs >> j) & 1) for j, x in enumerate(leaves))
        result.append((args, s * 2 + sm, c * 2 + cm))
    return result


def residue(g, outs, tiles):
    """Replace certified outputs with temporary inputs and expose all tile inputs."""
    graph = cone81.w.Graph(g.n + 2 * len(tiles))
    mapping = [2 * i for i in range(g.n + 1)] + [None] * (len(g.edges) - g.n - 1)
    ports = []
    for j, (args, s, c) in enumerate(tiles):
        for k, lit in enumerate((s, c)):
            mapping[lit >> 1] = ((g.n + 1 + j * 2 + k) << 1) ^ (lit & 1)
        ports.extend(args)

    def tr(x):
        return mapping[x >> 1] ^ (x & 1)

    for z in range(g.n + 1, len(g.edges)):
        if mapping[z] is None:
            x, y = g.edges[z]
            mapping[z] = graph.join(tr(x), tr(y))
    outputs = [(p, tr(x)) for p, x in outs]
    inputs = [tr(x) for x in ports]
    return graph, outputs, inputs


def emit(head, inputs, outs, g, tiles, work, load, relax=155):
    if len(physical_pairs(tiles)) != len(tiles):
        raise Skip("no characterized dual-output compressor for this cover")
    graph, po, args = residue(g, outs, tiles)
    prefix_pi = "__counter81pi_"
    prefix_po = "__counter81po_"
    if any(prefix_pi in line or prefix_po in line for line in head):
        raise Skip("reserved temporary port conflict")
    # The mapper reads named assignments only; keep the temporary module
    # syntactically self-contained for independent replay.
    ins = [prefix_pi + str(j) for j in range(2 * len(tiles))]
    obs = [prefix_po + str(j) for j in range(len(args))]
    ports = ["ip" + str(j) for j in range(len(inputs))] + ins
    names = ["op" + str(j) for j in range(len(po))] + obs
    temp = ["module residual(" + ", ".join(ports + names) + ");"]
    temp.extend("  input " + p + ";" for p in ports)
    temp.extend("  output " + p + ";" for p in names)
    combined = list(zip(names, [x for p, x in po] + args))
    native = work / "reference_nand.v"
    cone81.w.write_native(native, temp, ports, combined, graph)
    raw = cone81.w.remap(native, work / "raw.v", relax, 24, 24, 7, 0)
    if raw["cells"]:
        packed = cone81.w.pack(work / "raw.v", work / "packed.v", 3)
        raw["packed"] = packed
        residual = work / "packed.v"
    else:
        residual = work / "raw.v"
    db = tech()
    area = db[0]
    body = []
    drivers = {}
    ports = dict(zip(ports[: len(inputs)], inputs))
    sinks = dict(zip(names[: len(po)], (p for p, x in outs)))
    for line in residual.read_text().splitlines():
        s = line.strip()
        if s.startswith(("module ", "input ", "output ", "endmodule")) or not s:
            continue
        if s.startswith("assign "):
            a, b = s[7:-1].split(" = ")
            if b.startswith(prefix_pi):
                drivers[b] = a
                continue
            if a.startswith(prefix_po):
                drivers[a] = b
                continue
            a = sinks.get(a, a)
            b = ports.get(b, b)
            line = "  assign " + a + " = " + b + ";"
        body.append(line)
    if set(drivers) != set(ins) | set(obs):
        raise ValueError("unfinished counter interface")
    start = 0
    extra = Counter()
    for j, (a, s, c) in enumerate(tiles):
        k = prefix + ("fa_1" if len(a) == 3 else "ha_1")
        pins = [("SUM", drivers[ins[2 * j]]), ("COUT", drivers[ins[2 * j + 1]])]
        pins.extend(zip(("A", "B", "CIN"), [drivers[t] for t in obs[start : start + len(a)]]))
        connect = ", ".join("." + p + "(" + v + ")" for p, v in pins)
        body.append(f"  {k} __leaneda_counter81cell{j} ({connect});")
        start += len(a)
        extra[k] += 1
    if start != len(obs):
        raise ValueError("missing counter input")
    path = work / "joined.v"
    path.write_text("\n".join([*head, *body, "endmodule", ""]))
    sized = size(path, work / "net.v", load)
    expected = (
        raw.get("packed", {}).get("after", raw["area"])
        + sum(area[k] * count for k, count in extra.items()) / 10000
    )
    if abs(sized["before"] - expected) > 1e-3:
        raise ValueError("physical cover mismatch")
    return raw, sized


def _scalar_cover(src, d, head, inputs, outs, g, load, start):
    """Rebuild paired roots as shared Boolean gates when no tile can bind."""
    from logic_seeds import _counter

    candidate = _counter(g, outs, len(g.edges), max(g.depth))
    if candidate is None:
        return {}
    graph, outputs, proof = candidate
    dest = d / "ScalarCounters"
    dest.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=dest) as tmp:
        work = Path(tmp)
        native = work / "reference_nand.v"
        cone81.w.write_native(native, head, inputs, outputs, graph)
        raw = cone81.w.remap(native, work / "raw.v", 126, 24, 24, 7, 0)
        if not raw["cells"]:
            return {}
        raw["packed"] = cone81.w.pack(work / "raw.v", work / "packed.v", 3)
        sized = size(work / "packed.v", work / "net.v", load)
        row = dict(kind="scalar_counters", variant=dest.name, source=str(src),
                   load=load, stats=proof, raw=raw, sized=sized,
                   seconds=round(time.monotonic() - start, 6))
        (work / "done.json").write_text(json.dumps(row, indent=2) + "\n")
        for filename in ("net.v", "done.json"):
            (work / filename).replace(dest / filename)
        return {dest.name: row}


def run(src: Path, d: Path, load: float):
    start = time.monotonic()
    src, d = Path(src), Path(d)
    if src.stat().st_size > int(os.getenv("LS81_COUNT_BYTES", "24000000")):
        raise Skip("counter source bound")
    head, inputs, outs, g = cone81.parse(src)
    if len(g.edges) > int(os.getenv("LS81_COUNT_MAX", "92000")):
        raise Skip("counter graph bound")
    pairs, stats = extract(g, outs, int(os.getenv("LS81_COUNT_CUTS", "320000")))
    usable = physical_pairs(pairs)
    if pairs and not usable:
        return _scalar_cover(src, d, head, inputs, outs, g, load, start)
    results = {}
    prior = None
    for name, half in [("FAChain", False), ("Counters", True)]:
        chosen, dead = select(g, outs, usable, use_ha=half)
        if not chosen or chosen == prior or (len(dead) + 2 * len(chosen)) * 20 < stats["ands"]:
            continue
        prior = chosen
        tiles = orient(g, outs, chosen, dead)
        fa = sum(len(a) == 3 for a, _, _ in tiles)
        ha = len(tiles) - fa
        dest = d / name
        dest.mkdir(exist_ok=True, parents=True)
        with TemporaryDirectory(dir=dest) as tmp:
            work = Path(tmp)
            raw, sized = emit(head, inputs, outs, g, tiles, work, load, 178 if not half else 126)
            row = dict(
                kind="counter81",
                variant=name,
                source=str(src),
                load=load,
                stats=dict(stats, fa=fa, ha=ha, removed=len(dead) + 2 * len(tiles)),
                raw=raw,
                sized=sized,
                seconds=round(time.monotonic() - start, 6),
            )
            (work / "done.json").write_text(json.dumps(row, indent=2) + "\n")
            (work / "net.v").replace(dest / "net.v")
            (work / "done.json").replace(dest / "done.json")
            results[name] = row
    return results
