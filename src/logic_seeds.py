"""Generate library-independent alternatives to a positive-AND mapper image.

The original stays available to the caller. An alternative is built only from
logic functions and topology. The resulting files have the same interface and
literal convention as techmap._image. No mapping, sizing or cell lookup is
performed here.
"""

from __future__ import annotations

import hashlib
import json
import os
import tempfile
from bisect import bisect_left
from pathlib import Path
from random import Random

import cone81
import counter81
from logic81 import BDD, Skip, orderings
from window80 import Graph, columns


# Work limits are counts, not timers, to keep seed selection reproducible.
_MAX_GATES = 300_000
_MAX_PORTS = 100_000
_MAX_BYTES = 32 << 20
_MAX_BDD = 100_000
_MAX_PRODUCT = 256


def _read(src):
    ni, no, ng, nh = map(int, src.readline().split())
    if min(ni, no, nh) < 1 or ng < 0:
        raise ValueError("Invalid logic image counts")
    if ng > _MAX_GATES or ni + no > _MAX_PORTS or nh > _MAX_PORTS + 1:
        return None
    header = [src.readline().rstrip("\r\n") for _ in range(nh + 1)]
    if not all(header) or len(header[-1].split()) != ni:
        raise ValueError("Invalid logic image header")
    outputs = []
    for _ in range(no):
        name, q = src.readline().split()
        outputs.append((name, int(q)))
    if any(q < 0 or q >= 2 * (ni + ng + 1) for _, q in outputs):
        raise ValueError("Invalid output literal")
    graph = Graph(ni)
    for i in range(ni + 1, ni + ng + 1):
        a, b = map(int, src.readline().split())
        if min(a, b) < 2 or max(a, b) >= 2 * i or graph.join(a, b) != i * 2:
            raise ValueError("Expected a structurally hashed, topological AND image")
    if src.read().strip():
        raise ValueError("Trailing logic image data")
    return header, graph, outputs


def _render(header, graph, outputs, live):
    # Compact and number only the selected output cones, keeping input IDs fixed.
    remap = list(range(graph.n + 1)) + [0] * (len(graph.edges) - graph.n - 1)

    def lit(x):
        return 2 * remap[x >> 1] + (x & 1)

    body = []
    for new, old in enumerate(live, graph.n + 1):
        a, b = graph.edges[old]
        body.append(f"{lit(a)} {lit(b)}")
        remap[old] = new
    head = f"{graph.n} {len(outputs)} {len(live)} {len(header)-1}"
    ports = [f"{name} {lit(x)}" for name, x in outputs]
    return ("\n".join([head, *header, *ports, *body]) + "\n").encode("ascii")


def _fingerprint(graph, outputs, live):
    # Stable under topological renumbering, fan-in swaps and unused-node pruning.
    ids = [
        hashlib.blake2b(i.to_bytes(4, "big"), digest_size=16).digest() for i in range(graph.n + 1)
    ]
    ids.extend([None] * (len(graph.edges) - len(ids)))

    def lit(x):
        return ids[x >> 1] + (b"-" if x & 1 else b"+")

    for i in live:
        a, b = graph.edges[i]
        x, y = lit(a), lit(b)
        ids[i] = hashlib.blake2b(x + y if x < y else y + x, digest_size=16).digest()
    return hashlib.sha256(b"".join(lit(x) for _, x in outputs)).hexdigest()


def _simulate(graph, outputs):
    # Additional end-to-end check, independent of the transform's local proof.
    # Exhaust every assignment for small images, use deterministic words otherwise.
    if graph.n <= 10:
        mask, inputs = columns(graph.n)
    else:
        rng = Random(391)
        mask = (1 << 256) - 1
        inputs = [rng.getrandbits(256) for _ in range(graph.n)]
    vals = [0, *inputs]

    def read(x):
        return vals[x >> 1] ^ (mask if x & 1 else 0)

    for a, b in graph.edges[graph.n + 1 :]:
        vals.append(read(a) & read(b))
    return [(name, read(z)) for name, z in outputs]


def _bdd(g, outs, size, depth):
    """Select a shared Boolean or factored Shannon image by exact ROBDD identity."""
    if g.n > 512 or len(g.edges) > 25_512:
        return None
    result = None
    best = (size, depth)
    # First test the native, reverse and dataflow orders. Rank the remaining
    # alternatives only when at least one full ROBDD fit within the node bound.
    feasible = False
    for i, order in enumerate(orderings(g, outs)):
        if i >= 3 and not feasible:
            break
        b = BDD(order, _MAX_BDD)
        try:
            mapping, roots = b.transfer(g, outs)
        except (Skip, RecursionError):
            continue
        feasible = True
        for style in range(3):
            try:
                if style == 0:
                    t, ports = b.recover(g, mapping, outs)
                else:
                    t, ports = b.factor(roots, [name for name, _ in outs], style == 1)
                count = len(t.live(q for _, q in ports))
                levels = max(t.depth[q >> 1] for _, q in ports)
                if (count, levels) >= best:
                    continue
                if b.transfer(t, ports)[1] != roots:
                    raise ValueError("ROBDD roots changed during reconstruction")
                best = count, levels
                result = t, ports, dict(check="shared-robdd", order=i, style=style)
            except (Skip, RecursionError):
                continue
    return result


def _assoc(g, outs, size, depth):
    """Reassociate positive AND chains and share canonical product prefixes.

    Every complement is a boundary. Each expanded product has at most
    _MAX_PRODUCT terms. Sorting, eliminating duplicates and reparenthesizing
    preserve the conjunction with all boundary literals treated independently.
    """
    roots = {q >> 1 for _, q in outs}
    weights = [1] * (g.n + 1)
    for a, b in g.edges[g.n + 1 :]:
        weight = 0
        for x in (a, b):
            if x & 1:
                roots.add(x >> 1)
                weight += 1
            else:
                weight += weights[x >> 1]
        if weight > _MAX_PRODUCT:
            roots.update((a >> 1, b >> 1))
            weight = 2
        weights.append(weight)
    result = Graph(g.n)
    mapped = {i: 2 * i for i in range(g.n + 1)}

    def product(xs):
        if len(xs) == 1:
            return xs[0]
        bit = 1 << ((xs[0] ^ xs[-1]).bit_length() - 1)
        j = bisect_left(xs, xs[-1] & -bit)
        return result.join(product(xs[:j]), product(xs[j:]))

    visits = 0
    for i in sorted(roots):
        if i <= g.n:
            continue
        stack = list(g.edges[i])
        terms = set()
        while stack:
            visits += 1
            if visits > 8 * len(g.edges) + 512:
                return None
            t = stack.pop()
            if t >> 1 in mapped:
                terms.add(mapped[t >> 1] ^ (t & 1))
            elif t & 1:
                raise ValueError("Missing complemented boundary")
            else:
                stack.extend(g.edges[t >> 1])
        mapped[i] = product(sorted(terms))
    ports = [(k, mapped[q >> 1] ^ (q & 1)) for k, q in outs]
    return result, ports, dict(check="and-reassociation", terms=visits)


def _adder(join, neg, args):
    """Build SUM and CARRY using a shared OR/AND implementation of each XOR."""

    def half(a, b):
        carry = join(a, b)
        either = neg(join(neg(a), neg(b)))
        return join(either, neg(carry)), carry

    total, carry = half(*args[:2])
    if len(args) == 3:
        total, second = half(total, args[2])
        carry = neg(join(neg(carry), neg(second)))
    return total, carry


def _counter(g, outs, size, depth):
    if len(g.edges) > 66000:
        return None
    pairs, stats = counter81.extract(g, outs, budget=24000)
    if not pairs:
        return None
    chosen, dead = counter81.select(g, outs, pairs, use_ha=True)
    if not chosen:
        return None
    tiles = counter81.orient(g, outs, chosen, dead)
    schedule = {min(s, c) >> 1: (args, s, c) for args, s, c in tiles}
    result = Graph(g.n)
    mapped = {i: 2 * i for i in range(g.n + 1)}

    def lit(x):
        return mapped[x >> 1] ^ (x & 1)

    for i in range(g.n + 1, len(g.edges)):
        if i in schedule:
            args, s, c = schedule[i]
            # Independent exact comparison of both signed roots before committing.
            leaves = [v >> 1 for v in args]
            expected, _ = counter81.evaluate(g, (s >> 1, c >> 1), leaves)
            mask, bits = columns(len(args))
            signed = [v ^ (mask if x & 1 else 0) for x, v in zip(args, bits)]
            words = _adder(int.__and__, lambda x: x ^ mask, signed)
            if tuple(w ^ (mask if x & 1 else 0) for x, w in zip((s, c), words)) != expected:
                raise ValueError("Signed arithmetic cut mismatch")
            pins = sorted(map(lit, args), key=lambda x: (result.depth[x >> 1], x))
            total, carry = _adder(result.join, lambda x: x ^ 1, pins)
            mapped[s >> 1], mapped[c >> 1] = total ^ (s & 1), carry ^ (c & 1)
        elif i not in mapped:
            a, b = g.edges[i]
            mapped[i] = result.join(lit(a), lit(b))
    ports = [(k, lit(q)) for k, q in outs]
    return result, ports, dict(check="paired-cut-truth", tiles=len(tiles), cuts=stats["cuts"])


def _cone(g, outs, size, depth):
    if len(g.edges) > 70000:
        return None
    t, ports, stats = cone81.rewrite(g, outs, k=8, reach=2, span=9, budget=2600)
    if not stats.get("changed"):
        return None
    return t, ports, dict(check="exhaustive-observable-cut", **stats)


def _write(dst, data):
    # Multiple workers may populate the same directory for identical inputs.
    with tempfile.NamedTemporaryFile(dir=dst.parent, delete=False) as f:
        f.write(data)
        name = f.name
    try:
        os.replace(name, dst)
    finally:
        Path(name).unlink(missing_ok=True)


def generate(image: Path, directory: Path, limit: int = 3) -> list[tuple[str, Path]]:
    """Return distinct additional AND images. Zero disables even input reads."""
    if limit <= 0:
        return []
    image, directory = Path(image), Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    log = dict(schema=1, limit=limit, candidates=[], skipped={})
    seeds = []

    def finish():
        _write(directory / "seeds.json", (json.dumps(log, sort_keys=True) + "\n").encode())
        return seeds

    if image.stat().st_size > _MAX_BYTES:
        log["reason"] = "byte-bound"
        return finish()
    with image.open(encoding="ascii") as src:
        parsed = _read(src)
    if parsed is None:
        log["reason"] = "node-bound"
        return finish()
    header, g, outputs = parsed
    live = g.live(q for _, q in outputs)
    depth = max(g.depth[q >> 1] for _, q in outputs)
    log.update(source=hashlib.sha256(image.read_bytes()).hexdigest(), nodes=len(live), depth=depth)
    if len(live) < 2:
        return finish()
    seen = {_fingerprint(g, outputs, live)}
    expected = None
    for name, fn in (("bdd", _bdd), ("assoc", _assoc), ("counter", _counter), ("cone", _cone)):
        if len(seeds) >= limit:
            break
        candidate = fn(g, outputs, len(live), depth)
        if candidate is None:
            log["skipped"][name] = "no proposal within work limits"
            continue
        t, ports, details = candidate
        nodes = t.live(q for _, q in ports)
        levels = max(t.depth[q >> 1] for _, q in ports)
        if len(nodes) > len(live) * 1.35 and levels >= depth:
            log["skipped"][name] = "expansion bound"
            continue
        key = _fingerprint(t, ports, nodes)
        if key in seen:
            log["skipped"][name] = "duplicate"
            continue
        seen.add(key)
        if expected is None:
            expected = _simulate(g, outputs)
        if t.n != g.n or _simulate(t, ports) != expected:
            raise ValueError(f"Output mismatch after {name}")
        payload = _render(header, t, ports, nodes)
        digest = hashlib.sha256(payload).hexdigest()
        dst = directory / f"{name}-{digest[:16]}.txt"
        _write(dst, payload)
        log["candidates"].append(
            dict(name=name, file=dst.name, sha256=digest, nodes=len(nodes), depth=levels, **details)
        )
        seeds.append((name, dst))
    return finish()
