"""Signed bit heaps, arrival-driven counters and sparse block carry lookahead.

The search uses only native NAND and the selected standard-cell library.
The former local packing is a certified starting net, not a topology constraint.
Contraction, bit arithmetic and the materialized cell connections are replayed
independently by checkarith82.py.
"""

from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import math
import os
import shutil
import time

if __package__:
    from .net82 import Image, Region, signal, base, plan
else:
    from net82 import Image, Region, signal, base, plan
import counter81 as c
import ledger81
from pack75 import tech, prefix, wire, V, MASK
from size75 import size, load as size_tables
from semantic79 import Skip


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def dump(path, data):
    Path(path).write_text(json.dumps(data, separators=(",", ":")) + "\n")


class Builder:
    def __init__(self, net, region, first):
        self.net = net
        self.region = region
        self.start = self.nxt = first
        self.db = tech()
        self.ops = []
        self.notes = []
        self.times = {}
        self.rename = {}
        self.cost = 0
        self.stats = Counter()

    def arrival(self, x):
        w = base(x)
        return self.times.get(w, self.net.delay[w])

    def emit(self, k, pins, target=None):
        if k not in self.db[0]:
            raise Skip("no matching physical arithmetic output driver")
        kind = k[len(prefix) :].rsplit("_", 1)[0]
        count = 2 if kind in ("fa", "ha") else 1
        if target is not None:
            outs = (target,)
        else:
            outs = tuple(range(self.nxt, self.nxt + count))
            self.nxt += count
        self.ops.append((k, tuple(pins), outs))
        self.cost += self.net.lib[k][0]
        for i, z in enumerate(outs):
            delay = (
                (12 if i == 0 else 9)
                if count == 2
                else (
                    6
                    if kind.startswith(("xor", "xnor", "maj"))
                    else 2 if kind in ("inv", "buf") else 4
                )
            )
            self.times[z] = max(self.times.get(x, self.net.delay[x]) for x in pins) + delay
        self.stats[kind] += 1
        return tuple(signal(z) for z in outs)

    def physical(self, x):
        if x <= 1 or not (x & 1):
            return base(x)
        return base(self.emit(prefix + "inv_1", [base(x)])[0])

    def logic(self, f, *terms, prefer=None):
        """Map the exact function on the physical, possibly opposite-phase pins."""
        leaves = tuple(sorted({base(x) for x in terms if x >= 2}))
        n = len(leaves)
        env = {v: V[j] for j, v in enumerate(leaves)}
        data = [(-x if x <= 1 else env[base(x)] ^ (-(x & 1))) for x in terms]
        if f == "and":
            v = data[0] & data[1]
        elif f == "or":
            v = data[0] | data[1]
        elif f == "xor":
            v = data[0] ^ data[1]
        elif f == "merge":
            v = (data[0] & data[1]) | data[2]
        else:
            raise ValueError(f)
        val = v & MASK[n]
        if val in (0, MASK[n]):
            return int(bool(val))
        for i, z in enumerate(leaves):
            for p in (0, 1):
                if val == ((V[i] ^ (-p)) & MASK[n]):
                    return signal(z, p)
        matches = self.db[3]
        options = []
        for p in (0, 1):
            entry = matches.get((n, val ^ (MASK[n] * p)))
            if entry:
                price, k, perm = entry
                options.append(
                    (
                        price + int(prefer is not None and prefer != p) * 100000,
                        p,
                        k,
                        tuple(leaves[i] for i in perm),
                    )
                )
        if options:
            _, p, k, a = min(options)
            return self.emit(k, a)[0] ^ p
        if f == "merge":
            return self.logic("or", self.logic("and", terms[0], terms[1]), terms[2])
        # Materialize an opposite-phase input only if no single cell can
        # absorb it. Positive inputs stop this branch from recurring.
        if any(x >= 2 and x & 1 for x in terms):
            positive = [signal(self.physical(x)) for x in terms]
            return self.logic(f, *positive, prefer=prefer)
        if f == "xor":
            any_bit = self.logic("or", *terms)
            both = self.logic("and", *terms)
            return self.logic("and", any_bit, both ^ 1, prefer=prefer)
        # A NAND-only or NOR-only basis also covers the complementary
        # operation via De Morgan. Demand a physical cover before recursion.
        dual, signature = ("and", 8) if f == "or" else ("or", 14)
        if any((2, signature ^ mask) in matches for mask in (0, 15)):
            priority = None if prefer is None else prefer ^ 1
            return self.logic(dual, *(x ^ 1 for x in terms), prefer=priority) ^ 1
        raise Skip("uncovered binary arithmetic function")

    def add(self, terms, final=False):
        terms = list(terms)
        if not 2 <= len(terms) <= 3:
            raise ValueError("counter arity")
        # Full adders are self-dual. Pick the orientation which minimizes
        # input inversions, with the latest signal on the carry input.
        invert = int(len(terms) == 3 and sum(x & 1 for x in terms if x >= 2) >= 2)
        terms.sort(key=lambda x: (self.arrival(x), x))
        k = prefix + ("fa_1" if len(terms) == 3 else "ha_1")
        if self.split == "all" or self.split == "bits" and final or k not in self.db[0]:
            # The latest input goes on the one-cell carry transfer. Alternate
            # AOI and OAI phases by aligning generate and propagate signs.
            x, y = terms[:2]
            if len(terms) == 2:
                return self.logic("xor", x, y), self.logic("and", x, y)
            z = terms[2]
            polarity = z & 1
            prop = self.logic("xor", x, y, prefer=polarity)
            gen = self.logic("and", x, y, prefer=polarity)
            return self.logic("xor", prop, z), self.logic("merge", prop, z, gen)
        pins = [self.physical(x ^ invert) for x in terms]
        s, t = self.emit(k, pins)
        return s ^ invert, t ^ invert

    def record(self, start, kind, **meta):
        self.notes.append(
            dict(kind=kind, added=[z for k, a, b in self.ops[start:] for z in b], **meta)
        )

    def compressor(self, column, terms):
        start = len(self.ops)
        total, carry = self.add(terms)
        self.record(start, "compress", column=column, terms=terms, outputs=[total, carry])
        return total, carry

    def dadda(self, rows):
        """Reduce a materialized weighted heap to two rows by Dadda heights."""
        target = 2
        thresholds = []
        while target < max(map(len, rows)):
            thresholds.append(target)
            target = target * 3 // 2
        for cap in reversed(thresholds):
            layer = [[] for _ in rows]
            for j, row in enumerate(rows):
                old = sorted(row, key=lambda x: (-self.arrival(x), -x))
                while len(layer[j]) + len(old) > cap:
                    excess = len(layer[j]) + len(old) - cap
                    n = 3 if excess >= 2 else 2
                    if len(old) < n:
                        raise ValueError("infeasible Dadda layer")
                    total, carry = self.compressor(j, [old.pop() for _ in range(n)])
                    layer[j].append(total)
                    if j + 1 < len(rows):
                        layer[j + 1].append(carry)
                layer[j].extend(old)
            rows = layer
        self.stats["layers"] = len(thresholds)
        return rows

    def earliest(self, rows, tolerance):
        """Reduce earliest triples, keeping a late carry for the prefix stage."""
        import heapq

        for j, row in enumerate(rows):
            q = [(self.arrival(x), x) for x in row]
            heapq.heapify(q)
            while len(q) > 2:
                picked = [heapq.heappop(q) for _ in range(2)]
                if len(q) > 1 or q[0][0] - picked[1][0] <= tolerance:
                    picked.append(heapq.heappop(q))
                total, carry = self.compressor(j, [x for t, x in picked])
                heapq.heappush(q, (self.arrival(total), total))
                if j + 1 < len(rows):
                    rows[j + 1].append(carry)
            rows[j] = [x for _, x in sorted(q)]
        return rows

    def group(self, rows):
        if len(rows) == 1:
            a, b = rows[0]
            return self.logic("and", a, b), self.logic("or", a, b)
        mid = len(rows) // 2
        gl, pl = self.group(rows[:mid])
        gh, ph = self.group(rows[mid:])
        return self.logic("merge", gl, ph, gh), self.logic("and", pl, ph)

    def lookahead(self, terms):
        """Compose carry transfers in a tree that shares local XOR terms."""
        if len(terms) == 1:
            return terms[0]
        mid = len(terms) // 2
        gl, pl = self.lookahead(terms[:mid])
        gh, ph = self.lookahead(terms[mid:])
        return self.logic("merge", gl, ph, gh), self.logic("and", pl, ph)

    def block(self, lo, rows, entry, fast):
        start = len(self.ops)
        carry = entry
        sums = []
        if self.split == "tree":
            terms = []
            for j, row in enumerate(rows):
                a, b = row + [0] * (2 - len(row))
                phase = carry & 1
                prop = self.logic("xor", a, b, prefer=phase)
                gen = self.logic("and", a, b, prefer=phase)
                terms.append((gen, prop))
                sums.append(self.logic("xor", prop, carry))
                if j + 1 == len(rows) and fast:
                    g, p = self.lookahead(terms)
                    carry = self.logic("merge", p, entry, g)
                else:
                    carry = self.logic("merge", prop, carry, gen)
            self.record(start, "finish", column=lo, terms=rows, cin=entry, outputs=sums + [carry])
            return sums, carry
        for j, row in enumerate(rows):
            terms = [x for x in row + [carry] if x]
            endpoint = fast and j + 1 == len(rows)
            if endpoint:
                # Precompute a balanced G/P transfer in parallel with the
                # local sum path. It does not depend on the ripple carry.
                s = 0
                for x in sorted(terms, key=lambda x: (self.arrival(x), x)):
                    s = self.logic("xor", s, x)
                gp = [t + [0] * (2 - len(t)) for t in rows]
                g, p = self.group(gp)
                carry = self.logic("merge", p, entry, g)
            elif len(terms) < 2:
                s, carry = (terms[0] if terms else 0), 0
            else:
                s, carry = self.add(terms, final=True)
            sums.append(s)
        self.record(start, "finish", column=lo, terms=rows, cin=entry, outputs=sums + [carry])
        return sums, carry

    def synthesize(self, mode, span, min_prefix, split="none"):
        self.split = split
        rows = [list(self.region.rows[j]) for j in range(self.region.width)]
        entry = 0
        if len(rows[0]) >= 3:
            entry = max(rows[0], key=lambda x: (self.arrival(x), x))
            rows[0].remove(entry)
            self.notes.append(dict(kind="entry", lit=entry))
        if mode == "dadda":
            rows = self.dadda(rows)
        else:
            rows = self.earliest(rows, mode)
        if max(map(len, rows)) > 2:
            raise ValueError("excess final row")
        self.stats["compressed"] = sum(r["kind"] == "compress" for r in self.notes)
        self.stats["input_terms"] = sum(len(x) for x in self.region.rows.values())
        self.stats["width"] = len(rows)
        carry = entry
        values = []
        for j in range(0, len(rows), span):
            block = rows[j : j + span]
            use_prefix = (
                j + span < len(rows)
                and len(rows) >= min_prefix
                and sum(len(r) > 1 for r in block) > 1
            )
            out, carry = self.block(j, block, carry, use_prefix)
            values.extend(out)
        start = len(self.ops)
        for value, (target, flip) in zip(values, self.region.boundary):
            lit = value ^ flip
            z = base(lit)
            if lit >= 2 and lit & 1:
                self.emit(prefix + "inv_1", [z], target=target)
            elif z < self.start or z in self.rename:
                self.emit(prefix + "buf_1", [z], target=target)
            else:
                self.rename[z] = target
        self.record(start, "connect", terms=values)
        self.stats["old_area"] = round(self.region.area, 6)
        self.stats["new_area"] = round(self.cost, 6)
        return self

    def certificate(self):
        return dict(
            weights=sorted((i, w, p) for i, (w, p) in self.region.weights.items()),
            rename=sorted(self.rename.items()),
            steps=self.notes,
            stats=dict(self.stats),
        )

    def render(self):
        for k, a, b in self.ops:
            outpins = ("SUM", "COUT") if len(b) == 2 else (self.db[4][k],)
            pins = [*zip(outpins, b), *zip(self.db[2][k], a)]
            text = ", ".join(f".{p}({wire}{self.rename.get(x,x)})" for p, x in pins)
            yield f"  {k} __leaneda_heap82_{b[0]} ({text});"


def render(net, plans, path):
    removed = {u for plan_ in plans for u in plan_.region.removed}
    fresh = [z for plan_ in plans for z in range(plan_.start, plan_.nxt) if z not in plan_.rename]
    lines = []
    inserted = False
    bodies = False
    for i, line in enumerate(net.lines):
        if i in removed:
            continue
        if not inserted and line.strip().startswith(("wire ", "assign ", prefix)):
            lines.extend(f"  wire {wire}{z};" for z in fresh)
            inserted = True
        if not bodies and line.strip() == "endmodule":
            for plan_ in plans:
                lines.extend(plan_.render())
            bodies = True
        lines.append(line)
    if not inserted or not bodies:
        raise ValueError("incomplete native module")
    path.write_text("\n".join(lines) + "\n")


def policies():
    # (name, compression policy or arrival tolerance, block width,
    # minimum width for lookahead, minimum length for a simple chain,
    # final carry implementation). All choices are independent of runtime.
    return [
        ("HeapDadda", "dadda", 8, 14, 10, "tree"),
        ("HeapPace", 6, 8, 14, 10, "tree"),
        ("HeapPhase", 1000000, 8, 1000000, 8, "all"),
        ("HeapSparse", 5, 8, 18, 12, "none"),
        ("HeapLate", 5, 8, 14, 10, "bits"),
    ]


def headroom(path, load):
    """Avoid drive choices at the raw capacitance boundary of a corner."""
    net = Image(path)
    db, pins, limits, alternatives = size_tables()
    caps = Counter()
    for z in net.outputs.values():
        caps[z] += load
    for k, args, b in net.ops.values():
        for x, p in zip(args, db[k][1]):
            caps[x] += pins[k][p]
    count = 0
    for i in reversed(net.order):
        k, a, b = net.ops[i]
        labels = ("SUM", "COUT") if len(b) == 2 else list(db[k][2])

        def ok(t):
            return all(caps[z] <= limits[t].get(p, 1e6) * 0.90 for z, p in zip(b, labels))

        if ok(k):
            continue
        for t in alternatives.get(k, ()):
            if db[t][0] >= db[k][0] and ok(t):
                net.lines[i] = net.lines[i].replace(k, t, 1)
                for x, p in zip(a, db[k][1]):
                    caps[x] += pins[t][p] - pins[k][p]
                count += 1
                break
    if count:
        path.write_text("\n".join(net.lines) + "\n")
    return count


def candidates(net, regions):
    seen = set()
    for tag, mode, span, threshold, chain, split in policies():
        plans = []
        first = max(net.wires) + 1
        for region in regions:
            if len(region.weights) == region.width - 1 and region.width < chain:
                continue
            build = Builder(net, region, first).synthesize(mode, span, threshold, split)
            if build.cost > region.area * 2.8:
                continue
            if (
                build.cost > region.area
                and threshold > region.width
                and len(region.weights) == region.width - 1
                and split == "none"
            ):
                continue
            plans.append(build)
            first = build.nxt
        if not plans:
            continue
        # A separate subset of the jointly contracted DAG is checked again
        # when verifying each physical candidate.
        digest = hashlib.sha256(repr([p.ops for p in plans]).encode()).digest()
        if digest not in seen:
            seen.add(digest)
            yield tag, plans


def variants(seed, source, net, load, root, baseline, tiles, source_digest, start, verify=False):
    regions, dropped = plan(net)
    if not regions:
        return {}
    coverage = sum(len(r.weights) for r in regions)
    if max(r.width for r in regions) < 14 and coverage * 50 < len(net.ops):
        return {}
    results = {}
    for name, plans in candidates(net, regions):
        tag = name + seed
        dest = root / tag
        dest.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest) as td:
            work = Path(td)
            render(net, plans, work / "raw.v")
            margin = headroom(work / "raw.v", load)
            sized = size(work / "raw.v", work / "net.v", load)
            sized["headroom_moves"] = margin
            for src, file in ((baseline, "baseline.v"), (tiles, "tiles.json")):
                if src is not None:
                    try:
                        os.link(src, work / file)
                    except OSError:
                        shutil.copyfile(src, work / file)
            stats = dict(
                dropped=dropped,
                words=len(plans),
                old_counters=sum(len(p.region.weights) for p in plans),
                new_counters=sum(p.stats["fa"] + p.stats["ha"] for p in plans),
                compressions=sum(p.stats["compressed"] for p in plans),
                width=max(p.region.width for p in plans),
                rows=max(len(row) for p in plans for row in p.region.rows.values()),
            )
            metadata = dict(
                kind="arith82",
                variant=tag,
                source=str(source),
                load=load,
                seed=seed,
                sized=sized,
                stats=stats,
            )
            cert = dict(
                source=source_digest,
                baseline=sha(baseline),
                result=sha(work / "net.v"),
                tiles=sha(tiles) if tiles else None,
                words=[p.certificate() for p in plans],
            )
            dump(work / "certificate.json", cert)
            metadata["certificate"] = sha(work / "certificate.json")
            if verify:
                if __package__:
                    from . import checkarith82 as check
                else:
                    import checkarith82 as check
                metadata["local_proof"] = check.verify_words(net, Image(work / "net.v"), cert)
            metadata["seconds"] = round(time.monotonic() - start, 5)
            dump(work / "done.json", metadata)
            for filename in ("net.v", "baseline.v", "tiles.json", "certificate.json", "done.json"):
                if (work / filename).exists():
                    (work / filename).replace(dest / filename)
            results[tag] = metadata
    return results


def chain_depth(tiles):
    """A short structural pre-screen before invoking the residual mapper."""
    depths = {}
    for args, s, carry in tiles:
        depths[carry >> 1] = 1 + max(depths.get(x >> 1, 0) for x in args)
    return max(depths.values(), default=0)


def run(src: Path, d: Path, load: float):
    start = time.monotonic()
    src, d = Path(src), Path(d)
    if not math.isfinite(load) or load < 0:
        raise ValueError("invalid load")
    if src.stat().st_size > int(os.getenv("LS82_ARITH_BYTES", "24000000")):
        raise Skip("arithmetic source bound")
    head, inputs, outs, g = c.cone81.parse(src)
    if len(g.edges) > int(os.getenv("LS82_ARITH_MAX", "92000")):
        raise Skip("arithmetic graph bound")
    pairs, stats = c.extract(g, outs, int(os.getenv("LS82_ARITH_CUTS", "320000")))
    pairs = c.physical_pairs(pairs)
    if not pairs:
        return {}
    digest = sha(src)
    results = {}
    d.mkdir(exist_ok=True, parents=True)
    prior = None
    for seed, half in (("F", False), ("H", True)):
        chosen, dead = c.select(g, outs, pairs, use_ha=half)
        if len(chosen) < 6 or chosen == prior or (len(dead) + 2 * len(chosen)) * 20 < stats["ands"]:
            continue
        prior = chosen
        tiles = c.orient(g, outs, chosen, dead)
        if chain_depth(tiles) < 6:
            continue
        with TemporaryDirectory(dir=d) as tmp:
            work = Path(tmp)
            c.emit(head, inputs, outs, g, tiles, work, load, 126 if half else 178)
            baseline = work / "net.v"
            net = Image(baseline)
            if not next(net.regions(6), None):
                continue
            record = work / "tiles.json"
            local = ledger81.verify_counter(src, baseline, tiles)
            dump(record, dict(source=digest, result=sha(baseline), tiles=tiles, verified=local))
            results.update(variants(seed, src, net, load, d, baseline, record, digest, start, True))
    return results
