"""Re-extract carry runs from mapped full adders and introduce block lookahead.

Run on a mapped LeanSynth scalar netlist. Preserve every existing net and every
pre-existing side tap. New block boundaries are checked on exhaustive local
truth tables and logged with input/output digests for replay.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import os
import re
import time
from pack75 import tech, prefix, wire, cell, pin
from semantic79 import Skip
from size75 import size


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Design:
    def __init__(self, path):
        self.lines = path.read_text().splitlines()
        self.fa = {}
        self.links = {}
        self.origin = {}
        self.wires = set()
        self.cells = 0
        for i, line in enumerate(self.lines):
            self.wires.update(map(int, re.findall(wire + r"(\d+)", line)))
            m = cell.match(line)
            if not m:
                if line.strip().startswith(prefix):
                    raise Skip("unsupported counter cell syntax")
                continue
            self.cells += 1
            k = m[1][len(prefix) :].rsplit("_", 1)[0]
            pins = {p: int(x) for p, x in pin.findall(m[2])}
            if k == "fa":
                if set(pins) != {"A", "B", "CIN", "SUM", "COUT"}:
                    raise Skip("counter pin mismatch")
                self.fa[pins["COUT"]] = (tuple(pins[p] for p in ("A", "B", "CIN")), pins["SUM"])
                self.origin[pins["COUT"]] = i
            elif k in ("buf", "inv"):
                self.links[pins["X" if k == "buf" else "Y"]] = (pins["A"], int(k == "inv"))
        self.next = max(self.wires, default=0) + 1

    def source(self, x):
        phase = 0
        for _ in range(32):
            if x not in self.links:
                return x, phase
            x, e = self.links[x]
            phase ^= e
        return None, 0

    def chains(self):
        fan = defaultdict(list)
        pending = Counter()
        parent = {}
        depth = Counter()
        for z, (args, _) in self.fa.items():
            for j, x in enumerate(args):
                u, p = self.source(x)
                if u in self.fa:
                    fan[u].append((z, j, p))
                    pending[z] += 1
        order = sorted(z for z in self.fa if not pending[z])
        for u in order:
            if not depth[u]:
                depth[u] = 1
            for z, j, p in fan[u]:
                pending[z] -= 1
                if not pending[z]:
                    order.append(z)
                if depth[u] + 1 > depth[z]:
                    depth[z] = depth[u] + 1
                    parent[z] = (u, j, p)
        if len(order) != len(self.fa):
            raise ValueError("cyclic full-adder dataflow")
        seen = set()
        groups = []
        for z in sorted(order, key=lambda u: (-depth[u], u)):
            chain = []
            while z is not None and z not in seen:
                chain.append(z)
                seen.add(z)
                z = parent.get(z, (None,))[0]
            if chain:
                groups.append(chain[::-1])
        self.parent = parent
        return groups

    def terms(self, segment):
        last = segment[-1]
        polarity = 0
        result = []
        for index in range(len(segment) - 1, -1, -1):
            z = segment[index]
            a, s = self.fa[z]
            _, j, inv = self.parent.get(z, (None, 2, 0))
            other = [x for k, x in enumerate(a) if k != j]
            result.append((z, other[0], other[1], a[j], polarity))
            polarity ^= inv
        return result[::-1]


@lru_cache(None)
def vectors(n):
    """Complete assignment bitsets up to seventeen independent cut variables."""
    if n > 17:
        raise ValueError("lookahead truth bound")
    bits = 1 << n
    mask = (1 << bits) - 1
    values = []
    for j in range(n):
        step = 1 << j
        if step <= 4:
            k = (0xAA, 0xCC, 0xF0)[j]
            value = int.from_bytes(bytes([k]) * max(bits // 8, 1), "little") & mask
        else:
            pattern = bytes(step // 8) + b"\xff" * (step // 8)
            value = int.from_bytes(pattern * (bits // (2 * step)), "little")
        values.append(value)
    return mask, tuple(values)


def certify(design, record, logic):
    terms = record["terms"]
    for j, (z, a, b, x, e) in enumerate(terms):
        if sorted(design.fa[z][0]) != sorted((a, b, x)):
            raise ValueError("observed pins differ")
        if j and design.source(x)[0] != terms[j - 1][0]:
            raise ValueError("unrelated carry claimed")
    leaves = sorted({terms[0][3]} | {t[i] for t in terms for i in (1, 2)})
    mask, columns = vectors(len(leaves))
    values = dict(zip(leaves, columns))
    carry = values[terms[0][3]]
    for i, (z, a, b, x, e) in enumerate(terms):
        if i and design.source(x)[1]:
            carry ^= mask
        av, bv = values[a], values[b]
        result = av ^ bv ^ carry
        carry = (av & bv) | ((av ^ bv) & carry)
    last = terms[-1][0]
    sm = design.fa[last][1]
    # The final physical XOR uses the original carry input of the last FA.
    # Its value can be re-derived from the expected sum and the two addends.
    _, a, b, x, _ = terms[-1]
    cin = result ^ values[a] ^ values[b]
    if x in values and values[x] != cin:
        # Repeated support is treated as independent at the direct sum input.
        raise ValueError("ambiguous carry alias")
    values[x] = cin
    _, expr, _, _, _, table = tech()
    for z, k, args in logic:
        if z in values:
            raise ValueError("duplicate lookahead driver")
        values[z] = table(expr[k], [values[x] for x in args]) & mask
    if (values[sm], values[last]) != (result, carry):
        raise ValueError("unproved lookahead")
    return 1 << len(leaves)


class Rewrite:
    def __init__(self, design):
        self.net = design
        self.nxt = design.next
        self.log = []
        self.changes = {}
        self.emitted = []
        self.area, self.expr, self.pins, self.match, self.out, self.table = tech()

    def gate(self, k, *args, target=None):
        if prefix + k + "_1" not in self.expr:
            # Keep the same carry equation and target even when the exact
            # compound or output phase is missing. certify() replays every
            # new primitive, including any explicit phase inverter.
            inverse = {"a21o": "a21oi", "a21oi": "a21o", "o21ai": "o21a",
                       "and2": "nand2", "nand2": "and2", "or2": "nor2",
                       "nor2": "or2", "xor2": "xnor2"}.get(k)
            if inverse and prefix + inverse + "_1" in self.expr:
                return self.gate("inv", self.gate(inverse, *args), target=target)
            dual = {"and2": "nor2", "nand2": "or2", "or2": "nand2", "nor2": "and2"}.get(k)
            if dual and prefix + dual + "_1" in self.expr:
                return self.gate(dual, *(self.gate("inv", x) for x in args), target=target)
            if dual and inverse:
                # Both direct phases are absent. Try the dual of the
                # inverted phase, avoiding recursion without a real cell.
                alternative = {"and2": "or2", "or2": "and2", "nand2": "nor2", "nor2": "nand2"}[k]
                if prefix + alternative + "_1" in self.expr:
                    term = self.gate(alternative, *(self.gate("inv", x) for x in args))
                    return self.gate("inv", term, target=target)
            if k in ("a21o", "a21oi", "o21ai"):
                first, last = {"a21o": ("and2", "or2"), "a21oi": ("and2", "nor2"),
                               "o21ai": ("or2", "nand2")}[k]
                return self.gate(last, self.gate(first, *args[:2]), args[2], target=target)
            if k == "xor2":
                return self.gate("and2", self.gate("or2", *args),
                                 self.gate("nand2", *args), target=target)
            raise Skip("no exact standard-cell decomposition for carry gate " + k)
        if target is None:
            target = self.nxt
            self.nxt += 1
        k = prefix + k + "_1"
        if len(args) != len(self.pins[k]):
            raise ValueError("gate arity mismatch")
        self.emitted.append((target, k, tuple(args)))
        return target

    def segment(self, block):
        g = self.gate
        terms = self.net.terms(block)
        first = len(self.emitted)
        z, a, b, cin, _ = terms[-1]
        sm = self.net.fa[z][1]
        g("xor2", g("xor2", a, b), cin, target=sm)

        def group(lo, hi, invert):
            # Return (G,P) or (~G,~P) together. Complementary phases on
            # adjacent levels allow single-cell AND/OR-invert combinations.
            if hi - lo == 1:
                _, a, b, x, e = terms[lo]
                if invert:
                    return g("or2" if e else "nand2", a, b), g("and2" if e else "nor2", a, b)
                return g("nor2" if e else "and2", a, b), g("nand2" if e else "or2", a, b)
            mid = (hi + lo) // 2
            gl, pl = group(lo, mid, not invert)
            gh, ph = group(mid, hi, not invert)
            if invert:
                return g("a21oi", gl, ph, gh), g("nand2", pl, ph)
            return g("o21ai", gl, ph, gh), g("nor2", pl, ph)

        _, a, b, cin, e = terms[0]
        gh, ph = group(0, len(block), e)
        if e:
            g("o21ai", cin, ph, gh, target=z)
        else:
            g("a21o", cin, ph, gh, target=z)
        logic = self.emitted[first:]
        record = dict(
            terms=terms,
            removed=self.net.lines[self.net.origin[z]],
            sum=sm,
            carry=z,
            added=[q for q, k, x in logic],
        )
        record["assignments"] = certify(self.net, record, logic)
        self.log.append(record)
        self.changes[self.net.origin[z]] = logic

    def write(self, path):
        def emit(z, k, args):
            io = [(self.out[k], z), *zip(self.pins[k], args)]
            conn = ", ".join(f".{p}({wire}{x})" for p, x in io)
            return f"  {k} __leaneda_look{z} ({conn});"

        lines = []
        declared = False
        for i, line in enumerate(self.net.lines):
            if not declared and line.strip().startswith(("wire ", "assign ", prefix)):
                lines.extend(f"  wire {wire}{x};" for x in range(self.net.next, self.nxt))
                declared = True
            if i in self.changes:
                lines.extend(emit(*item) for item in self.changes[i])
            else:
                lines.append(line)
        path.write_text("\n".join(lines) + "\n")


def run(src: Path, d: Path, load: float):
    start = time.monotonic()
    src, d = Path(src), Path(d)
    if src.stat().st_size > int(os.getenv("LS81_SKIP_BYTES", "36000000")):
        raise Skip("lookahead source bound")
    design = Design(src)
    groups = design.chains()
    longest = max(map(len, groups), default=0)
    if longest < 9:
        return {}
    results = {}
    for name, span, threshold in (
        ("Look8", 8, max(15, longest // 2)),
        ("Look6", 6, max(9, longest // 4)),
    ):
        rewrite = Rewrite(design)
        budget = int(os.getenv("LS81_SKIP_LIMIT", "650"))
        for chain in groups:
            if len(chain) < threshold:
                continue
            for i in range(0, len(chain) - span, span):
                if len(rewrite.log) >= budget:
                    break
                block = chain[i : i + span]
                terms = design.terms(block)
                if terms[-1][3] in {terms[0][3]} | {t[k] for t in terms for k in (1, 2)}:
                    continue
                rewrite.segment(block)
        if not rewrite.log:
            continue
        dest = d / name
        dest.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest) as tmp:
            work = Path(tmp)
            rewrite.write(work / "raw.v")
            sized = size(work / "raw.v", work / "net.v", load)
            cert = dict(source=sha(src), result=sha(work / "net.v"), blocks=rewrite.log)
            (work / "certificate.json").write_text(json.dumps(cert) + "\n")
            row = dict(
                kind="skip81",
                variant=name,
                source=str(src),
                load=load,
                stats=dict(
                    longest=longest,
                    span=span,
                    blocks=len(rewrite.log),
                    added=len(rewrite.emitted),
                    threshold=threshold,
                ),
                certificate=sha(work / "certificate.json"),
                sized=sized,
                seconds=round(time.monotonic() - start, 6),
            )
            (work / "done.json").write_text(json.dumps(row, indent=2) + "\n")
            for f in ("net.v", "certificate.json", "done.json"):
                (work / f).replace(dest / f)
            results[name] = row
    return results
