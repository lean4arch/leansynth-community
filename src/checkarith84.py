"""Independent, bounded symbolic replay for adaptive arithmetic prefixes.

A transfer tagged [lo,hi) implements F(c) = g OR (p AND c). Adjoining
intervals compose in increasing weight order. Input rows are consumed
exactly once. A carry can only be used after its interval was established.
"""

from collections import Counter
from pathlib import Path
import json
import checkarith82 as old
from checkarith82 import Image, Region, need, sha, ledger81, cyclic


class Replay(old.Replay):
    def word(self, region, certificate):
        old.original(self.old, region)
        self.rename = dict(certificate["rename"])
        need(len(self.rename) == len(certificate["rename"]), "duplicate rename")
        need(set(self.rename.values()) <= {z for z, p in region.boundary}, "foreign output")
        need(len(set(self.rename.values())) == len(self.rename), "aliased rename")
        need(all(x > self.last for x in self.rename), "original renamed")
        rows = [Counter(region.rows[j]) for j in range(region.width)]
        gp = {}
        carry = {0: 0}
        sums = {}
        xs = certificate["steps"]
        begun = False
        need(xs and xs[-1]["kind"] == "connect", "missing connection")
        for index, step in enumerate(xs[:-1]):
            kind = step["kind"]
            j = step["column"]
            need(0 <= j < region.width, "weight out of range")
            if kind == "entry":
                x = step["lit"]
                need(index == 0 and j == 0 and rows[0][x] > 0, "entry")
                rows[0][x] -= 1
                carry[0] = x
                continue
            terms, outputs = step["terms"], step["outputs"]
            if kind == "compress":
                need(not begun and len(terms) in (2, 3) and len(outputs) == 2, "compressor shape")
                for x in terms:
                    need(rows[j][x] > 0, "absent term")
                    rows[j][x] -= 1
                val = self.table_step(step, terms)
                a, b, c = [val(t) for t in terms] + [0] * (3 - len(terms))
                need(
                    [val(t) for t in outputs] == [a ^ b ^ c, (a & b) | ((a ^ b) & c)],
                    "compressor truth",
                )
                rows[j][outputs[0]] += 1
                if j + 1 < region.width:
                    rows[j + 1][outputs[1]] += 1
                self.stats["compressions"] += 1
                continue
            begun = True
            if kind == "bit":
                need(
                    (j, j + 1) not in gp and len(terms) <= 2 and Counter(terms) == rows[j],
                    "bit heap",
                )
                val = self.table_step(step, terms)
                a, b = [val(t) for t in terms] + [0] * (2 - len(terms))
                required = [a & b, a ^ b] if j + 1 < region.width else [a ^ b]
                need([val(t) for t in outputs] == required, "bit transfer")
                gp[j, j + 1] = outputs
            elif kind == "join":
                mid, hi = step["mid"], step["hi"]
                need(j < mid < hi < region.width and (j, hi) not in gp, "invalid prefix interval")
                need(terms == gp[j, mid] + gp[mid, hi], "nonadjacent prefix")
                val = self.table_step(step, terms)
                gl, pl, gh, ph = map(val, terms)
                need(list(map(val, outputs)) == [gh | (ph & gl), ph & pl], "prefix truth")
                gp[j, hi] = outputs
            elif kind == "carry":
                hi = step["hi"]
                need(j < hi < region.width and j in carry and hi not in carry, "carry range")
                need(terms == gp[j, hi] + [carry[j]], "wrong carry source")
                val = self.table_step(step, terms)
                g, p, c = map(val, terms)
                need(list(map(val, outputs)) == [g | (p & c)], "carry transfer")
                carry[hi] = outputs[0]
            elif kind == "sum":
                need(j not in sums and terms == [gp[j, j + 1][-1], carry[j]], "sum operands")
                val = self.table_step(step, terms)
                a, b = map(val, terms)
                need(list(map(val, outputs)) == [a ^ b], "sum truth")
                sums[j] = outputs[0]
            else:
                raise ValueError("unknown arithmetic operation")
            self.stats[kind] += 1
        need(len(sums) == region.width, "incomplete prefix")
        self.connect(xs[-1], [sums[i] for i in range(region.width)], region)
        self.stats["words"] += 1
        self.stats["columns"] += region.width


def verify_words(a, b, cert):
    need(a.inputs == b.inputs and a.outputs == b.outputs, "interface")
    need(a.inputs.get(0) == "1'b0" and a.inputs.get(1) == "1'b1", "constants")
    regions = []
    for c in cert["words"]:
        weights = {i: (w, p) for i, w, p in c["weights"]}
        need(len(weights) == len(c["weights"]), "duplicate weights")
        regions.append(Region(a, weights))
    need(regions and not cyclic(a, regions), "cyclic boundary")
    replay = Replay(a, b)
    removed = set().union(*(r.removed for r in regions))
    for i, (k, args, outs) in a.ops.items():
        if i in removed:
            continue
        u = b.driver[outs[0]]
        t, x, y = b.ops[u]
        need((x, y) == (args, outs) and a.lib[k][1:] == b.lib[t][1:], "outside rewiring")
        replay.accounted.add(u)
    for r, c in zip(regions, cert["words"]):
        replay.word(r, c)
    need(replay.accounted == set(b.ops), "unclaimed driver")
    return dict(replay.stats)


def verify(src, d):
    src, d = Path(src), Path(d)
    report = json.loads((d / "done.json").read_text())
    cert = json.loads((d / "certificate.json").read_text())
    need(
        report["kind"] == "arith84" and report["certificate"] == sha(d / "certificate.json"),
        "digest",
    )
    for k, p in [
        ("source", src),
        ("tiles", d / "tiles.json"),
        ("baseline", d / "baseline.v"),
        ("result", d / "net.v"),
    ]:
        need(cert[k] == sha(p), k + " digest")
    tile = json.loads((d / "tiles.json").read_text())
    need(tile["source"] == cert["source"] and tile["result"] == cert["baseline"], "tile digests")
    pre = ledger81.verify_counter(src, d / "baseline.v", tile["tiles"])
    need(pre == tile["verified"], "tile summary")
    need(ledger81.mapped(d / "net.v")[0] == ledger81.mapped(d / "baseline.v")[0], "header mismatch")
    stats = verify_words(Image(d / "baseline.v"), Image(d / "net.v"), cert)
    need(stats == report["local_proof"], "proof summary")
    return dict(
        stats,
        counter_assignments=pre["assignments"],
        counter_cells=pre["mapped_cells"],
        total_assignments=pre["assignments"] + stats["assignments"],
    )
