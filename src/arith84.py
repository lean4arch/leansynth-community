"""V84 adaptive signed bit heaps and parallel-prefix carry synthesis.

The counter detector, physical cell emitter and local ALU primitives come
from the V82 package. No external measurements enter candidate generation.
"""

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import math
import os
import shutil
import time
from arith82 import (
    Builder as Base,
    Image,
    plan,
    base,
    dump,
    sha,
    headroom,
    chain_depth,
    c,
    ledger81,
    size,
    render,
    Skip,
)
from speed82 import graph_info, cidx, sidx
from timing82 import db
import checkarith84


class Builder(Base):
    def __init__(self, net, region, first, timing):
        super().__init__(net, region, first)
        self.timing = timing
        self.arcs = db()[1]
        self.slews = {}
        self.gp = {}
        self.carry = {}

    def arrival(self, x):
        w = base(x)
        if w in self.times:
            return self.times[w]
        return max(data[0][w] for data in self.timing)

    def emit(self, k, pins, target=None):
        ans = super().emit(k, pins, target)
        labels = ("SUM", "COUT") if len(ans) == 2 else (self.db[4][k],)
        for z, y in zip(ans, labels):
            w = base(z)
            # Use the existing endpoint's true load for boundary drivers.
            # Before placement of internal consumers, assume two small loads.
            arrival = slew = 0
            for corner, (arr, _, waves, caps, _) in enumerate(self.timing):
                cap = cidx(caps[w] if target is not None else 8000)
                for pin, x in zip(self.db[2][k], pins):
                    arc = self.arcs.get((corner, k, y, pin))
                    if arc is None:
                        continue
                    wave = self.slews[x] if x in self.slews else waves.get(x, sidx(100))
                    arrival = max(arrival, self.times.get(x, arr[x]) + arc[cap + wave])
                    slew = max(slew, arc[cap + wave + 30])
            if arrival == 0:
                raise Skip("unpriced arithmetic arc")
            self.times[w] = arrival
            self.slews[w] = sidx(slew)
        return ans

    def stage(self, kind, start, j, terms, outputs, **fields):
        self.record(start, kind, column=j, terms=list(terms), outputs=list(outputs), **fields)

    def split_point(self, lo, hi):
        # Bound the imbalance so a sequence of late terms cannot induce a
        # linear tree. A late leaf receives a shorter route to the group root.
        width = hi - lo
        target = (lo + hi) // 2
        margin = (width + 2) // 3
        center = min(
            range(lo + margin, hi - margin + 1),
            key=lambda k: (
                max(
                    max(self.ready[lo:k]) + self.arc * (k - lo - 1).bit_length(),
                    max(self.ready[k:hi]) + self.arc * (hi - k - 1).bit_length(),
                ),
                abs(target - k),
                k,
            ),
        )
        return center

    def group84(self, lo, hi):
        if (lo, hi) in self.gp:
            return self.gp[lo, hi]
        mid = self.split_point(lo, hi)
        gl, pl = self.group84(lo, mid)
        gh, ph = self.group84(mid, hi)
        start = len(self.ops)
        gp = (self.logic("merge", ph, gl, gh), self.logic("and", pl, ph))
        self.stage("join", start, lo, [gl, pl, gh, ph], gp, mid=mid, hi=hi)
        self.gp[lo, hi] = gp
        return gp

    def advance(self, lo, hi):
        g, p = self.group84(lo, hi)
        start = len(self.ops)
        x = self.carry[lo]
        self.carry[hi] = self.logic("merge", p, x, g)
        self.stage("carry", start, lo, [g, p, x], [self.carry[hi]], hi=hi)
        self.stats["max_span"] = max(self.stats["max_span"], hi - lo)

    def prefix(self, lo, hi, block_cap):
        # Each branch produces its midpoint carry directly from a transfer.
        # Internal carries of the low branch are independent of this operation.
        # Consume available slack by rippling only short leaf blocks.
        if hi - lo <= 1:
            return
        pivot = self.split_point(lo, hi)
        entry = self.arrival(self.carry[lo])
        t = entry
        for i in range(lo, hi - 1):
            t = max(t, self.ready[i]) + self.arc
        parallel = (
            max(entry, max(self.ready[lo : hi - 1]) + self.arc * (hi - lo - 2).bit_length())
            + self.arc
        )
        if hi - lo <= block_cap and t <= parallel + self.arc * (block_cap // 4):
            self.stats["blocks"] += 1
            self.stats["block_" + str(hi - lo)] += 1
            for col in range(lo, hi - 1):
                self.advance(col, col + 1)
        else:
            self.advance(lo, pivot)
            self.prefix(lo, pivot, block_cap)
            self.prefix(pivot, hi, block_cap)

    def synthesize(self, mode, cap, split):
        self.split = split
        rows = [list(self.region.rows[j]) for j in range(self.region.width)]
        entry = 0
        if len(rows[0]) >= 3:
            entry = max(rows[0], key=lambda x: (self.arrival(x), x))
            rows[0].remove(entry)
            self.notes.append(dict(kind="entry", column=0, lit=entry))
        # Calibrate the estimated prefix step to the library's typical
        # merge arc. Use the slowest characterized corner.
        samples = [arc[8] for (i, k, y, p), arc in step_arcs() if k.endswith("a21oi_1")]
        self.arc = max(samples, default=200)
        if mode == "layer":
            rows = self.dadda(rows)
        elif mode == "early":
            rows = self.earliest(rows, self.arc)
        else:
            rows = self.earliest(rows, 1 << 50)
        if max(map(len, rows)) > 2:
            raise ValueError("invalid compression")
        n = len(rows)
        self.stats["width"] = n
        self.stats["compressed"] = sum(x["kind"] == "compress" for x in self.notes)
        self.stats["input_terms"] = sum(map(len, self.region.rows.values()))
        self.carry[0] = entry
        self.ready = []
        for i, row in enumerate(rows):
            start = len(self.ops)
            a, b = row + [0] * (2 - len(row))
            prop = self.logic("xor", a, b)
            pair = (self.logic("and", a, b), prop) if i < n - 1 else (prop,)
            self.gp[i, i + 1] = pair
            self.ready.append(max(map(self.arrival, pair)))
            self.stage("bit", start, i, row, pair)
        self.prefix(0, n, cap)
        values = []
        for i in range(n):
            start = len(self.ops)
            args = [self.gp[i, i + 1][-1], self.carry[i]]
            values.append(self.logic("xor", *args))
            self.stage("sum", start, i, args, [values[-1]])
        start = len(self.ops)
        for x, (z, p) in zip(values, self.region.boundary):
            x ^= p
            w = base(x)
            if x >= 2 and x & 1:
                self.emit(c.prefix + "inv_1", [w], target=z)
            elif w < self.start or w in self.rename:
                self.emit(c.prefix + "buf_1", [w], target=z)
            else:
                self.rename[w] = z
        self.record(start, "connect", terms=values)
        self.stats["old_area"] = round(self.region.area, 6)
        self.stats["new_area"] = round(self.cost, 6)
        return self


from functools import lru_cache


@lru_cache(None)
def step_arcs():
    return [(key, a) for key, a in db()[1].items() if key[1].endswith("a21oi_1")]


def variants(seed, src, net, load, root, baseline, tiles, digest, start):
    regions, dropped = plan(net)
    if not regions:
        return {}
    timing = graph_info(net, load, 0.1)
    seen = set()
    results = {}
    for tag, mode, cap, split in [
        ("Sparse84", "layer", 8, "none"),
        ("Early84", "early", 4, "none"),
        ("Phase84", "dense", 2, "all"),
    ]:
        builds = []
        first = max(net.wires) + 1
        for region in regions:
            b = Builder(net, region, first, timing).synthesize(mode, cap, split)
            if b.cost > region.area * 3.2:
                continue
            builds.append(b)
            first = b.nxt
        if not builds:
            continue
        fingerprint = hashlib.sha256(repr([b.ops for b in builds]).encode()).digest()
        if fingerprint in seen:
            continue
        seen.add(fingerprint)
        name = tag + seed
        with TemporaryDirectory(dir=root) as td:
            work = Path(td)
            render(net, builds, work / "raw.v")
            margin = headroom(work / "raw.v", load)
            sized = size(work / "raw.v", work / "net.v", load)
            sized["headroom_moves"] = margin
            for source, filename in ((baseline, "baseline.v"), (tiles, "tiles.json")):
                try:
                    os.link(source, work / filename)
                except OSError:
                    shutil.copyfile(source, work / filename)
            cert = dict(
                source=digest,
                baseline=sha(baseline),
                result=sha(work / "net.v"),
                tiles=sha(tiles),
                words=[b.certificate() for b in builds],
            )
            proof = checkarith84.verify_words(net, Image(work / "net.v"), cert)
            dump(work / "certificate.json", cert)
            stats = dict(
                dropped=dropped,
                words=len(builds),
                width=max(b.region.width for b in builds),
                old_counters=sum(len(b.region.weights) for b in builds),
                new_counters=sum(b.stats["fa"] + b.stats["ha"] for b in builds),
                compressions=sum(b.stats["compressed"] for b in builds),
                max_span=max(b.stats["max_span"] for b in builds),
                block_cap=cap,
            )
            data = dict(
                kind="arith84",
                variant=name,
                source=str(src),
                load=load,
                seed=seed,
                sized=sized,
                stats=stats,
                local_proof=proof,
                certificate=sha(work / "certificate.json"),
                seconds=round(time.monotonic() - start, 5),
            )
            dump(work / "done.json", data)
            dest = root / name
            dest.mkdir(parents=True, exist_ok=True)
            for filename in ("net.v", "baseline.v", "tiles.json", "certificate.json", "done.json"):
                (work / filename).replace(dest / filename)
            results[name] = data
    return results


def run(src, d, load):
    start = time.monotonic()
    src, d = Path(src), Path(d)
    if not math.isfinite(load) or load < 0:
        raise ValueError("invalid load")
    if src.stat().st_size > int(os.getenv("LS82_ARITH_BYTES", "24000000")):
        raise Skip("arithmetic input budget")
    head, inputs, outs, g = c.cone81.parse(src)
    if len(g.edges) > int(os.getenv("LS82_ARITH_MAX", "92000")):
        raise Skip("arithmetic graph budget")
    pairs, stats = c.extract(g, outs, int(os.getenv("LS82_ARITH_CUTS", "320000")))
    pairs = c.physical_pairs(pairs)
    if not pairs:
        return {}
    digest = sha(src)
    d.mkdir(exist_ok=True, parents=True)
    result = {}
    prior = None
    for seed, use_ha in [("F", False), ("H", True)]:
        selected, dead = c.select(g, outs, pairs, use_ha=use_ha)
        if (
            len(selected) < 6
            or selected == prior
            or (len(dead) + 2 * len(selected)) * 20 < stats["ands"]
        ):
            continue
        prior = selected
        tiles = c.orient(g, outs, selected, dead)
        if chain_depth(tiles) < 6:
            continue
        with TemporaryDirectory(dir=d) as tmp:
            work = Path(tmp)
            c.emit(head, inputs, outs, g, tiles, work, load, 126 if use_ha else 178)
            baseline = work / "net.v"
            net = Image(baseline)
            if not next(net.regions(6), None):
                continue
            record = work / "tiles.json"
            dump(
                record,
                dict(
                    source=digest,
                    result=sha(baseline),
                    tiles=tiles,
                    verified=ledger81.verify_counter(src, baseline, tiles),
                ),
            )
            result.update(variants(seed, src, net, load, d, baseline, record, digest, start))
    return result
