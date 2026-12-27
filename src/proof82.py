"""Bounded cut equivalence from Liberty and raw, isolated Verilog edits."""

from dataclasses import dataclass
from functools import lru_cache
from collections import Counter
import hashlib
import re
import json

CORNERS = ("ss", "tt", "ff")
GATE = re.compile(rb"(?m)^(\w+) u(\d+)\(([^\n]*)\);$")
WIRE = re.compile(rb"(?m)^wire \[(\d+):2\] _ls;$")
NET = re.compile(rb"_ls\[(\d+)(?::(\d+))?\]")
PORT = re.compile(rb"\.(\w+)\((_ls\[\d+\]|1'b[01])\)")
CELL = re.compile(r'(?m)^\s*cell\s*\(\s*"([^"]+)"\s*\)\s*\{')
PIN = re.compile(r'(?m)^\s*pin\s*\(\s*"([^"]+)"\s*\)\s*\{')


def check(cond, detail):
    if not cond:
        raise ValueError(str(detail))


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for part in iter(lambda: f.read(1 << 23), b""):
            h.update(part)
    return h.hexdigest()


def read(path):
    return json.loads(path.read_text())


def save(path, obj):
    temp = path.with_suffix(".part")
    temp.write_text(json.dumps(obj, separators=(",", ":")) + "\n")
    temp.replace(path)


def modules(mm):
    pos = 0
    while pos < len(mm):
        if mm[pos : pos + 7] != b"module ":
            end = mm.find(b"\n", pos) + 1
            check(end > pos and (mm[pos:end].startswith(b"//") or not mm[pos:end].strip()), pos)
            pos = end
            continue
        stop = mm.find(b"endmodule\n", pos) + 10
        check(stop > pos + 9, pos)
        yield mm[pos + 7 : mm.find(b"(", pos)].decode(), pos, stop
        pos = stop


@lru_cache(maxsize=64)
def columns(n):
    check(0 <= n <= 18, ("input count", n))
    mask = (1 << (1 << n)) - 1
    out = []
    for k in range(n):
        run = 1 << k
        out.append((mask // ((1 << (2 * run)) - 1)) * (((1 << run) - 1) << run))
    return mask, tuple(out)


def parse_func(s):
    """Translate only Boolean Liberty &, |, ^, ! and parentheses into postfix."""
    tokens = re.findall(r"[A-Za-z_]\w*|[!()&^|01]", s)
    check("".join(tokens) == "".join(s.split()), s)
    result = []
    ops = []
    rank = {"|": 1, "^": 2, "&": 3, "!": 4, "(": 0}
    for x in tokens:
        if x == ")":
            while ops and ops[-1] != "(":
                result.append(ops.pop())
            check(ops, s)
            ops.pop()
        elif x in ("(", "!"):
            ops.append(x)
        elif x in rank:
            while ops and rank[ops[-1]] >= rank[x]:
                result.append(ops.pop())
            ops.append(x)
        else:
            result.append(x)
    return tuple(result + list(reversed(ops)))


def evaluate(tokens, env, mask):
    stack = []
    for t in tokens:
        if t == "!":
            stack[-1] ^= mask
        elif t in ("&", "|", "^"):
            b = stack.pop()
            a = stack.pop()
            stack.append(a & b if t == "&" else a | b if t == "|" else a ^ b)
        else:
            stack.append(mask if t == "1" else 0 if t == "0" else env[t])
    check(len(stack) == 1, tokens)
    return stack[0]


@dataclass(frozen=True)
class Logic:
    ins: tuple
    out: str
    expr: tuple
    area: float
    table: int


def library(pkg, required):
    common = None
    for c in CORNERS:
        files = list((pkg / "nldm").glob("*__" + c + "*.lib"))
        check(len(files) == 1, c)
        chunks = CELL.split(files[0].read_text())
        db = {}
        for key, body in zip(chunks[1::2], chunks[2::2]):
            if key not in required or re.search(
                r"\b(?:ff|latch|statetable|ff_bank|latch_bank)\s*\(|\bthree_state\s*:", body
            ):
                continue
            ins = []
            out = []
            pins = PIN.split(body)
            for p, s in zip(pins[1::2], pins[2::2]):
                if re.search(r'\bdirection\s*:\s*"input"', s):
                    ins.append(p)
                elif re.search(r'\bdirection\s*:\s*"output"', s):
                    fn = re.search(r'\bfunction\s*:\s*"([^"]+)"', s)
                    out.append((p, fn[1] if fn else ""))
            if len(out) != 1 or not out[0][1] or not 1 <= len(ins) <= 6:
                continue
            ins = tuple(sorted(ins))
            expr = parse_func(out[0][1])
            mask, cols = columns(len(ins))
            tt = evaluate(expr, dict(zip(ins, cols)), mask)
            db[key] = Logic(
                ins, out[0][0], expr, float(re.search(r"\barea\s*:\s*([\d.]+)", body)[1]), tt
            )
        if common is None:
            common = db
        else:
            check(common == db, ("corner functions", c))
    return common


@dataclass(frozen=True)
class Gate:
    serial: int
    cell: str
    args: tuple
    dest: int

    def line(self, db):
        cell = db[self.cell]
        check(len(cell.ins) == len(self.args), self)

        def ref(i):
            return f"_ls[{i}]" if i >= 2 else f"1'b{i}"

        pins = ",".join(
            "." + k + "(" + ref(v) + ")"
            for k, v in zip((*cell.ins, cell.out), (*self.args, self.dest))
        )
        return f"{self.cell} u{self.serial}({pins});".encode()


def parse(m, db):
    cell = m[1].decode()
    if cell not in db:
        return
    logic = db[cell]
    raw = PORT.findall(m[3])
    pins = {p.decode(): int(x[4:-1] if x.startswith(b"_") else x[-1:]) for p, x in raw}
    if (
        len(raw) != len(pins)
        or m[3].count(b".") != len(raw)
        or set(pins) != set(logic.ins) | {logic.out}
        or pins[logic.out] < 2
    ):
        return
    return Gate(int(m[2]), cell, tuple(pins[k] for k in logic.ins), pins[logic.out])


def io(gates):
    outputs = {g.dest for g in gates}
    check(len(gates) == len(outputs) and all(n >= 2 for n in outputs), gates)
    return {x for g in gates for x in g.args if x >= 2} - outputs, outputs


def truth(db, gates, leaves, roots):
    mask, cols = columns(len(leaves))
    env = {0: 0, 1: mask, **dict(zip(leaves, cols))}
    rest = list(gates)
    while rest:
        todo = []
        for g in rest:
            if all(n in env for n in g.args):
                cell = db[g.cell]
                check(len(g.args) == len(cell.ins) and g.dest not in env, g)
                env[g.dest] = evaluate(
                    cell.expr, dict(zip(cell.ins, (env[k] for k in g.args))), mask
                )
            else:
                todo.append(g)
        check(len(todo) < len(rest), "cycle or foreign net in cut")
        rest = todo
    return tuple(env[k] for k in roots)


def prove(db, old, new, roots):
    leaves, outs = io(old)
    other, driven = io(new)
    check(other <= leaves and roots and set(roots) <= outs & driven, "cut boundary")
    inputs = sorted(leaves)
    f = truth(db, old, inputs, roots)
    check(f == truth(db, new, inputs, roots), "truth mismatch")
    return len(inputs), hashlib.sha256(("|".join(format(v, "x") for v in f)).encode()).hexdigest()


def scope(part):
    """Count every scalar reference. Test bus slices by interval inclusion."""
    scalar = Counter()
    intervals = []
    for m in NET.finditer(part):
        n = int(m[1])
        if m[2]:
            k = int(m[2])
            intervals.append((min(n, k), max(n, k)))
        else:
            scalar[n] += 1
    maxwire = int(WIRE.search(part)[1])
    mark = bytearray(maxwire + 2)
    for lo, hi in intervals:
        check(hi <= maxwire, (lo, hi, maxwire))
        mark[lo : hi + 1] = b"\1" * (hi - lo + 1)
    return maxwire, scalar, mark


def isolated(gates, roots, scalar, mark):
    ins = Counter(v for g in gates for v in g.args)
    return all(
        g.dest in roots or (not mark[g.dest] and scalar[g.dest] == 1 + ins[g.dest]) for g in gates
    )


def audit_module(name, part, after, groups, db):
    """Reconstruct output bytes independently of candidate scoring and the emitter."""
    high, scalar, mark = scope(part)
    needed = {g[0] for r in groups for g in r["old"]}
    raw = {}
    largest = 0
    for m in GATE.finditer(part):
        i = int(m[2])
        largest = max(largest, i)
        if i in needed:
            check(i not in raw, (name, i))
            raw[i] = m
    removed = set()
    inserted = set()
    wires = set()
    emitted = {}
    patches = []
    new_high = high
    for r in groups:

        def unpack(v):
            return [Gate(i, c, tuple(a), d) for i, c, a, d in v]

        old, new = unpack(r["old"]), unpack(r["new"])
        roots = r["roots"]
        check(isolated(old, roots, scalar, mark), ("external fanout", name))
        check(all(parse(raw[g.serial], db) == g for g in old), "source mismatch")
        shared = r.get("shared", [])
        check(
            len(set(shared)) == len(shared) and all(k in emitted for k in shared),
            "shared driver missing",
        )
        extra = [emitted[k] for k in shared]
        check(
            prove(db, old, new + extra, roots) == (r["support"], r["truth_sha256"]),
            "certificate mismatch",
        )
        old_ids = {g.serial for g in old}
        old_wires = {g.dest for g in old}
        check(not removed & old_ids and len(old_ids) == len(old), "overlapping old gates")
        removed.update(old_ids)
        for g in new:
            check(
                g.serial not in inserted and (g.serial in old_ids or g.serial > largest),
                "duplicate serial",
            )
            check(g.dest not in wires and (g.dest in old_wires or g.dest > high), "foreign driver")
            wires.add(g.dest)
            emitted[g.dest] = g
            line = g.line(db)
            check(parse(GATE.fullmatch(line), db) == g, "gate round-trip")
            inserted.add(g.serial)
            new_high = max(new_high, g.dest)
        payload = b"".join(g.line(db) + b"\n" for g in new)
        for i, g in enumerate(old):
            m = raw[g.serial]
            patches.append((m.start(), m.end() + 1, payload if i == 0 else b""))
    w = WIRE.search(part)
    patches.append((w.start(1), w.end(1), str(new_high).encode()))
    pos = tgt = 0
    for p, q, b in sorted(patches):
        check(p >= pos and after[tgt : tgt + p - pos] == part[pos:p], ("unrecorded edit", name))
        tgt += p - pos
        check(after[tgt : tgt + len(b)] == b, ("emitted gate", name))
        tgt += len(b)
        pos = q
    check(part[pos:] == after[tgt:], ("tail mismatch", name))
    return len(groups)
