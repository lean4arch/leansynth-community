"""Bounded native block polishing: Liberty-equivalent pin and drive moves.

Prewarm with make prepare. run(src, d, load) emits zero to three
non-dominated neighbors. All corners are rechecked after serialization.
"""

import ast
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, zip_longest
from pathlib import Path
import hashlib
import json
import math
import os
import re
import subprocess
import sys
import time
from techcontext import active

HERE = Path(__file__).resolve().parent
PKG = HERE
TECH = PKG
EXE = "polish80.exe" if os.name == "nt" else "polish80"
BINARY = Path(os.getenv("LS80_CACHE", HERE.parent / "build/cache")).resolve() / EXE
CACHE = BINARY.parent if active is None else active.cache
CORNERS = ("ss", "tt", "ff") if active is None else active.corners
from pack75 import prefix
CELL = re.compile(r"^\s*(" + re.escape(prefix) + r"\w+)\s+\S+\s*\(")
PIN = re.compile(r"\.(\w+)\(([^()]*)\)")


def truth(inputs, outputs):
    """Exhaustively evaluate all output equations with packed input vectors."""
    n = 1 << len(inputs)
    mask = (1 << n) - 1
    values = {p: sum(((k >> j) & 1) << k for k in range(n)) for j, p in enumerate(inputs)}

    def calc(node):
        if isinstance(node, ast.Name):
            return values[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
            return ~calc(node.operand)
        if isinstance(node, ast.BinOp):
            op = {ast.BitAnd: int.__and__, ast.BitOr: int.__or__, ast.BitXor: int.__xor__}[
                type(node.op)
            ]
            return op(calc(node.left), calc(node.right))
        raise ValueError(node)

    return tuple(
        (k, calc(ast.parse(expr.strip(), mode="eval").body) & mask)
        for k, expr in sorted(outputs.items())
    )


def moves_db():
    sys.path.insert(0, str(PKG))
    try:
        from cells75 import library

        db = library(TECH)
    finally:
        sys.path.pop(0)
    groups = defaultdict(list)
    moves = {}
    for k, (a, ins, outs) in sorted(db.items()):
        ins = sorted(ins)
        sig = truth(ins, outs)
        pairs = []
        for i, j in combinations(range(len(ins)), 2):
            alt = ins.copy()
            alt[i], alt[j] = ins[j], ins[i]
            if truth(alt, outs) == sig:
                pairs.append([ins[i], ins[j]])
        groups[k.rsplit("_", 1)[0], tuple(ins), sig].append(k)
        moves[k] = dict(area=a, pins=pairs)
    for group in groups.values():
        group.sort(key=lambda k: (db[k][0], k))
        for k in group:
            moves[k]["sizes"] = [v for v in group if v != k]
    return moves


@lru_cache(None)
def prepare():
    if active is not None:
        import timingcontext
        return timingcontext.prepare(active, moves_db)
    CACHE.mkdir(exist_ok=True, parents=True)
    with (CACHE / "prepare.lock").open("a") as lock:
        if os.name == "posix":
            import fcntl

            fcntl.flock(lock, fcntl.LOCK_EX)
        sources = [
            HERE / "polish80.cpp",
            Path(__file__),
            PKG / "timing/sta71.cpp",
            PKG / "timing/prop71.inc",
            PKG / "timing/lib71.py",
            PKG / "cells75.py",
        ]
        sources += sorted((TECH / "nldm").glob("*.lib"))

        stamp = [[str(p), p.stat().st_mtime_ns, p.stat().st_size] for p in sources]
        target = CACHE / "ready.json"
        files = [EXE, "moves.json", "cells.json"] + [c + ".libdata" for c in CORNERS]
        if (
            target.exists()
            and json.loads(target.read_text()) == stamp
            and all((CACHE / k).is_file() for k in files)
        ):
            return json.loads((CACHE / "moves.json").read_text())
        db = moves_db()
        (CACHE / "moves.json").write_text(json.dumps(db))
        (CACHE / "cells.json").write_text(json.dumps(dict(counts=sorted(db))))
        with (CACHE / "build.log").open("w") as log:

            def build(cmd):
                subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, check=True, cwd=CACHE)

            build([sys.executable, "-B", PKG / "timing/lib71.py", TECH, ".", "cells.json"])
            build(
                [
                    "g++",
                    "-O2",
                    "-std=c++17",
                    *(["-static"] if os.name == "nt" else []),
                    "-I" + os.path.relpath(PKG, CACHE),
                    os.path.relpath(sources[0], CACHE),
                    "-o",
                    EXE,
                ]
            )
        target.write_text(json.dumps(stamp))
        return db


class Timer:
    def __init__(self, src, top, load, count, work):
        env = {k: v for k, v in os.environ.items() if k not in ("LS70_PERIOD_NS", "LS77_TIMING")}
        if (src.parent / "timing.params").exists():
            env["LS77_TIMING"] = os.path.relpath(src.parent / "timing.params", work)
        self.p = subprocess.Popen(
            [BINARY, os.path.relpath(CACHE, work), os.path.relpath(src, work), top, str(load),
             *CORNERS],
            cwd=work,
            env=env,
            text=True,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )
        if self.p.stdout.readline().split() != ["ready", str(count)]:
            self.close()
            raise RuntimeError("native graph mismatch: " + str(src))

    def score(self, ops, full=False, readback=None):
        corners = CORNERS if full else CORNERS[:1]
        cmd = " ".join(f"{i} {a} {b}" for i, a, b in ops)
        count = len(ops) if readback is None else -readback - 1
        self.p.stdin.write(f"{len(corners)} {count} {cmd}\n")
        self.p.stdin.flush()
        r = dict(hold=math.inf, worst=-math.inf, drc=0, extrapolations=0)
        for c in corners:
            line = self.p.stdout.readline().split()
            if len(line) < 5:
                raise RuntimeError("incomplete native score")
            area, delay, hold = map(float, line[:3])
            if not all(map(math.isfinite, (area, delay, hold))):
                raise ValueError(line)
            r["area"] = round(area, 4)
            r[c] = round(delay, 6)
            r[c + "_hold"] = round(hold, 6)
            r["hold"] = min(r["hold"], r[c + "_hold"])
            r["drc"] += int(line[3])
            r["extrapolations"] += int(line[4])
            if r[c] > r["worst"]:
                r["worst"] = r[c]
                r["path"] = [(int(t.split(":")[0]), t.split(":")[1]) for t in line[5:]]
        return r

    def close(self):
        self.p.stdin.close()
        self.p.stdout.close()
        if self.p.wait():
            raise RuntimeError("native timing failed")


def render(lines, loc, ops):
    result = lines.copy()
    for i, a, b in ops:
        line = result[loc[i]]
        if a == "=":
            m = CELL.match(line)
            line = line[: m.start(1)] + b + line[m.end(1) :]
        else:
            nets = dict(PIN.findall(line))
            nets[a], nets[b] = nets[b], nets[a]
            line = PIN.sub(lambda m: "." + m[1] + "(" + nets[m[1]] + ")", line)
        result[loc[i]] = line
    return "\n".join(result) + "\n"


def feasible(r):
    return r["drc"] == 0 and r["hold"] >= 0


def frontier(rows):
    result = []
    for ops, r in sorted(rows.items(), key=lambda kv: (kv[1]["area"], kv[1]["worst"], len(kv[0]))):
        if feasible(r) and (not result or r["worst"] < rows[result[-1]]["worst"]):
            result.append(ops)
    return result


def spread(items, n):
    if len(items) <= n:
        return items
    return [items[round(i * (len(items) - 1) / (n - 1))] for i in range(n)]


def proposals(ops, r, gates, db):
    resized = {i: b for i, a, b in ops if a == "="}
    pins, ups, downs = [], [], []
    critical = {i for i, _ in r["path"]}
    for i, arc in r["path"]:
        k = resized.get(i, gates[i])
        meta = db[k]
        pins.extend((i, a, b) for a, b in meta["pins"] if arc in (a, b))
        more = [q for q in meta["sizes"] if db[q]["area"] >= meta["area"]]
        if more:
            ups.append((i, "=", more[0]))
    # Recover drive cost on branches outside the critical path first.
    for i, old in enumerate(gates):
        k = resized.get(i, old)
        less = [q for q in db[k]["sizes"] if db[q]["area"] < db[k]["area"]]
        if less:
            q = less[-1]
            downs.append((i in critical, db[q]["area"] - db[k]["area"], (i, "=", q)))
    down = [p for _, _, p in sorted(downs)[:32]]
    for group in zip_longest(pins, ups, down):
        for edit in group:
            if edit is not None and (not ops or edit != ops[-1]):
                yield ops + (edit,)


def search(timer, gates, db):
    n = len(gates)
    # Bound total full-graph work, including the cost of rescoring the shortlist.
    budget = min(int(os.getenv("LS80_TRIALS", "320")), max(5, 2400000 // max(1, n)))
    limit = min(10, max(2, budget // 16))
    start = time.monotonic()
    timeout = float(os.getenv("LS80_SECONDS", "8"))
    seed = timer.score((), True)
    rows = {(): dict(seed, worst=seed[CORNERS[0]])}
    cohort = [()]
    tested = set()
    for step in range(10):
        before = len(rows)
        for ops in cohort:
            if ops in tested:
                continue
            tested.add(ops)
            for alt in proposals(ops, rows[ops], gates, db):
                if len(rows) > budget or time.monotonic() - start >= timeout:
                    break
                if alt not in rows:
                    rows[alt] = timer.score(alt)
                if len(rows) - before >= min(50, max(4, budget // 3)):
                    break
            if len(rows) - before >= min(50, max(4, budget // 3)):
                break
        if len(rows) == before or len(rows) > budget:
            break
        cohort = spread([op for op in frontier(rows) if op not in tested], 3)
        # Keep a near-tie for circuits with several co-critical paths.
        extra = [
            op for op, r in rows.items() if feasible(r) and op not in tested and op not in cohort
        ]
        if extra:
            cohort.append(min(extra, key=lambda op: (rows[op][CORNERS[0]], rows[op]["area"])))
        if not cohort:
            break
    full = {(): seed}
    for ops in spread([op for op in frontier(rows) if op], limit):
        r = timer.score(ops, True)
        if r["extrapolations"] <= seed["extrapolations"]:
            full[ops] = r
    chosen = spread([op for op in frontier(full) if op], 3)
    return seed, [(op, full[op]) for op in chosen], len(rows) - 1, len(full) - 1


def run(src: Path, d: Path, load: float):
    db = prepare()
    src, d = Path(src).resolve(), Path(d).resolve()
    if not math.isfinite(load) or load < 0:
        raise ValueError(load)
    t = time.monotonic()
    d.mkdir(parents=True, exist_ok=True)
    data = src.read_bytes()
    lines = data.decode().splitlines()
    (top,) = [line.split("(", 1)[0][7:] for line in lines if line.startswith("module ")]
    loc, gates = [], []
    for i, line in enumerate(lines):
        m = CELL.match(line)
        if m:
            loc.append(i)
            gates.append(m[1])
    if not gates:
        return []
    timer = Timer(src, top, load, len(gates), d)
    try:
        seed, candidates, trials, finalists = search(timer, gates, db)
        return emit(src, d, load, t, data, timer, lines, loc, seed, candidates, trials, finalists)
    finally:
        timer.close()


def emit(src, d, load, t, data, timer, lines, loc, seed, candidates, trials, finalists):
    results = []
    for i, (ops, expected) in enumerate(candidates):
        out = d / ("Polish" + str(i))
        out.mkdir(exist_ok=True)
        net = out / "net.v"
        net.write_bytes(render(lines, loc, ops).encode())
        for meta in ("timing.params", "constraints.json", "applied.sdc", "args77"):
            if (src.parent / meta).exists():
                (out / meta).write_bytes((src.parent / meta).read_bytes())
        actual = timer.score((), True, readback=i)
        if actual != expected:
            raise RuntimeError(f"serialized timing mismatch {expected} {actual}")
        actual.pop("path")
        info = dict(
            kind="polish80",
            source=str(src),
            sized=actual,
            seed={k: v for k, v in seed.items() if k != "path"},
            changes=len(ops),
            edits=ops,
            load=load,
            ss_trials=trials,
            mcmm_trials=finalists,
            sha256=hashlib.sha256(net.read_bytes()).hexdigest(),
            source_sha256=hashlib.sha256(data).hexdigest(),
            area_gain_pct=round(100 * (1 - actual["area"] / seed["area"]), 5),
            delay_gain_pct=round(
                100 * (seed["worst"] - actual["worst"]) / max(abs(seed["worst"]), 1e-9), 5
            ),
            seconds=round(time.monotonic() - t, 6),
        )
        if (out / "constraints.json").exists():
            info["period"] = json.loads((out / "constraints.json").read_text())["period"]
        tmp = out / "done.tmp"
        tmp.write_text(json.dumps(info, indent=2))
        tmp.replace(out / "done.json")
        results.append(out)
    return results
