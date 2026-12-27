"""Proof replay for signed arithmetic reassociation, independent of the mapper.

python3 -B checkarith82.py <native NAND image> <candidate directory>
The supplied NAND is the root of trust. Every loaded intermediate is bound by
SHA256, and its independently recomputed semantics are checked against its
predecessor. Bounded truth tables are used even for unbounded-width words.
"""

from collections import Counter
from functools import lru_cache
from pathlib import Path
import hashlib
import json


if __package__:
    from .net82 import Image, Region, base, signal, cyclic
else:
    from net82 import Image, Region, base, signal, cyclic
from pack75 import tech
from skip81 import vectors
import ledger81
import techlib


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=128)
def _counter_truth(inputs, sum_expr, carry_expr):
    return techlib.logic(sum_expr, inputs), techlib.logic(carry_expr, inputs)


def check_counter(lib, key, arity):
    """Replay both actual equations, independently of drive and family names."""
    need(key in lib and arity in (2, 3), "unavailable counter")
    _, inputs, outputs = lib[key]
    need(len(inputs) == arity and set(outputs) == {"SUM", "COUT"}, "counter interface")
    truth = _counter_truth(tuple(inputs), outputs["SUM"], outputs["COUT"])
    need(truth == ((6, 8) if arity == 2 else (150, 232)), "counter truth mismatch")


def original(net, region):
    """Prove the old heap by integer linear combination of cell identities."""
    form = Counter()

    def credit(lit, coeff):
        if lit <= 1:
            form[0] += lit * coeff
        elif lit & 1:
            form[0] += coeff
            form[base(lit)] -= coeff
        else:
            form[base(lit)] += coeff

    for i, (weight, phase) in region.weights.items():
        k, args, (s, carry) = net.ops[i]
        check_counter(net.lib, k, len(args))
        unit = (-1 if phase else 1) << weight
        for x in args:
            pred = net.pred[i].get(x)
            if pred and pred[0] in region.weights:
                root, j, pol, steps = pred
                term = signal(net.ops[root][2][j], pol)
                for u in steps:
                    link, _, _ = net.ops[u]
                    code = tech()[1][link]
                    need((tech()[5](code, [2]) & 3) == (1 if net.inv[u] else 2), "alias polarity")
            else:
                term = signal(x)
            credit(term, unit)
        credit(signal(s), -unit)
        credit(signal(carry), -2 * unit)
    for j, (z, p) in enumerate(region.boundary):
        for x in region.rows[j]:
            credit(x, -(1 << j))
        credit(signal(z, p), 1 << j)
    need(not any(form.values()), "weighted source equation")


class Replay:
    """Every physical instruction is checked exactly once or is unchanged."""

    def __init__(self, old, new):
        self.old = old
        self.new = new
        self.last = max(old.wires)
        self.accounted = set()
        self.stats = Counter()
        self.expr = tech()[1]
        self.table = tech()[5]

    def wire(self, z):
        return self.rename.get(z, z)

    def gates(self, record):
        seen = set()
        result = []
        listed = [self.wire(x) for x in record["added"]]
        for z in listed:
            index = self.new.driver[z]
            if index in seen:
                continue
            need(index not in self.accounted, "cell claimed twice")
            self.accounted.add(index)
            seen.add(index)
            result.append(self.new.ops[index])
        need([v for k, a, b in result for v in b] == listed, "multi-output list mismatch")
        return result

    def table_step(self, step, inputs):
        leaves = sorted({self.wire(base(x)) for x in inputs if x > 1})
        need(len(leaves) <= 17, "replay support limit")
        mask, cols = vectors(len(leaves))
        values = dict(zip(leaves, cols))
        values.update({0: 0, 1: mask})
        for k, a, b in self.gates(step):
            pins = [values[x] for x in a]
            if len(b) == 2:
                check_counter(self.new.lib, k, len(a))
                u, v, c = pins + [0] * (3 - len(a))
                result = (u ^ v ^ c, (u & v) | ((u ^ v) & c))
            else:
                result = (self.table(self.expr[k], pins) & mask,)
            for z, x in zip(b, result):
                need(z not in values, "recursive primitive")
                values[z] = x

        def val(t):
            return values[t] if t <= 1 else values[self.wire(base(t))] ^ (mask if t & 1 else 0)

        self.stats["assignments"] += 1 << len(leaves)
        return val

    def connect(self, record, outputs, region):
        need(record["terms"] == outputs, "word order")
        gates = {b[0]: (k, a, b) for k, a, b in self.gates(record)}
        for x, (z, p) in zip(outputs, region.boundary):
            t = x ^ p
            source = self.wire(base(t))
            if source == z:
                need(t >= 2 and not t & 1, "unmaterialized complement")
                continue
            k, a, b = gates.pop(z)
            need(a == (source,) and b == (z,), "unverified output driver")
            need(
                (self.table(self.expr[k], [2]) & 3) == (1 if t >= 2 and t & 1 else 2),
                "output polarity",
            )
            self.stats["assignments"] += 2
        need(not gates, "unclaimed output gates")

    def word(self, region, certificate):
        original(self.old, region)
        self.rename = dict(certificate["rename"])
        need(set(self.rename.values()) <= {z for z, p in region.boundary}, "out-of-region rename")
        need(len(self.rename) == len(set(self.rename.values())), "aliased renamed outputs")
        need(all(x > self.last for x in self.rename), "renamed original net")
        current = [Counter(region.rows[w]) for w in range(region.width)]
        result = []
        carry = 0
        connected = False
        for step in certificate["steps"]:
            kind = step["kind"]
            need(not connected, "extra step after outputs")
            if kind == "entry":
                x = step["lit"]
                need(
                    not result and step is certificate["steps"][0] and current[0][x] > 0,
                    "invalid initial carry",
                )
                current[0][x] -= 1
                carry = x
                continue
            if kind == "connect":
                need(len(result) == region.width, "truncated word")
                self.connect(step, result, region)
                connected = True
                continue
            j = step["column"]
            terms = step["terms"]
            outputs = step["outputs"]
            need(0 <= j < region.width, "out-of-word operation")
            if kind == "compress":
                need(not result and len(terms) in (2, 3) and len(outputs) == 2, "compressor shape")
                for x in terms:
                    need(current[j][x] > 0, "missing heap term")
                    current[j][x] -= 1
                val = self.table_step(step, terms)
                a, b, c = [val(x) for x in terms] + [0] * (3 - len(terms))
                need(
                    [val(x) for x in outputs] == [a ^ b ^ c, (a & b) | ((a ^ b) & c)],
                    "compressor truth",
                )
                current[j][outputs[0]] += 1
                if j + 1 < region.width:
                    current[j + 1][outputs[1]] += 1
                self.stats["compressions"] += 1
                continue
            need(
                kind == "finish" and j == len(result) and step["cin"] == carry,
                "wrong prefix position",
            )
            need(1 <= len(terms) <= 8 and len(outputs) == len(terms) + 1, "wrong prefix arity")
            val = self.table_step(step, [carry] + [x for row in terms for x in row])
            co = val(carry)
            for i, row in enumerate(terms):
                need(len(row) <= 2 and Counter(row) == current[j + i], "prefix frontier")
                a, b = [val(x) for x in row] + [0] * (2 - len(row))
                expect = a ^ b ^ co
                co = (a & b) | ((a ^ b) & co)
                need(val(outputs[i]) == expect, "sum mismatch")
            need(val(outputs[-1]) == co, "block carry mismatch")
            self.stats["prefix_blocks"] += 1
            result.extend(outputs[:-1])
            carry = outputs[-1]
        # Equality modulo 2**width proves all observable bits. Overflow is
        # intentionally discarded, just as in the original finite-width word.
        need(connected, "missing output proof")
        self.stats["words"] += 1
        self.stats["columns"] += region.width


def verify_words(old, new, cert):
    need(old.inputs == new.inputs and old.outputs == new.outputs, "interface change")
    need(old.inputs.get(0) == "1'b0" and old.inputs.get(1) == "1'b1", "constant mismatch")
    regions = []
    for entry in cert["words"]:
        weights = {i: (w, p) for i, w, p in entry["weights"]}
        need(len(weights) == len(entry["weights"]), "duplicate counter")
        regions.append(Region(old, weights))
    need(regions and not cyclic(old, regions), "non-compositional word graph")
    replay = Replay(old, new)
    removed = {i for r in regions for i in r.removed}
    for i, (k, a, b) in old.ops.items():
        if i not in removed:
            u = new.driver[b[0]]
            t, x, y = new.ops[u]
            need((x, y) == (a, b) and old.lib[k][1:] == new.lib[t][1:], "outside rewiring")
            replay.accounted.add(u)
    for r, entry in zip(regions, cert["words"]):
        replay.word(r, entry)
    need(replay.accounted == set(new.ops), "uncovered physical driver")
    return dict(replay.stats)


def verify(src: Path, d: Path):
    src, d = Path(src), Path(d)
    report = json.loads((d / "done.json").read_text())
    cert = json.loads((d / "certificate.json").read_text())
    need(
        report["kind"] == "arith82" and report["certificate"] == sha(d / "certificate.json"),
        "certificate digest",
    )
    for key, path in [
        ("source", src),
        ("tiles", d / "tiles.json"),
        ("baseline", d / "baseline.v"),
        ("result", d / "net.v"),
    ]:
        need(cert[key] == sha(path), key + " digest")
    ledger = json.loads((d / "tiles.json").read_text())
    need(
        ledger["source"] == cert["source"] and ledger["result"] == cert["baseline"],
        "counter predecessor",
    )
    pre = ledger81.verify_counter(src, d / "baseline.v", ledger["tiles"])
    need(pre == ledger["verified"], "counter summary")
    need(ledger81.mapped(d / "net.v")[0] == ledger81.mapped(d / "baseline.v")[0], "module header")
    stats = verify_words(Image(d / "baseline.v"), Image(d / "net.v"), cert)
    need(stats == report["local_proof"], "ledger summary")
    return dict(
        stats,
        counter_assignments=pre["assignments"],
        counter_cells=pre["mapped_cells"],
        total_assignments=pre["assignments"] + stats["assignments"],
    )
