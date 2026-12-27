"""Library-neutral graph extraction and run-local reward calibration.

Only the Boolean functions, electrical attributes and connectivity are model
inputs. Instance identifiers serve to link pins. No pretrained weights or
reference measurements are loaded. Accepts the emitted flat combinational
netlist before sequential wrapping.
"""

from __future__ import annotations

from collections import Counter, OrderedDict, deque
from functools import lru_cache
import hashlib
import math
from pathlib import Path
import re

import numpy as np

import encoder87
import techlib
import techmap


@lru_cache(maxsize=4096)
def _family(n, words):
    """Classify by truth, invariant to permutations of pins and outputs."""
    count = 1 << n
    mask = (1 << count) - 1
    if n == 1 and words in ((1,), (2,)):
        return int(words[0] == 2)
    if n < 2:
        return 7
    high = 1 << (count - 1)
    parity = sum(1 << i for i in range(count) if i.bit_count() & 1)
    majority = sum(1 << i for i in range(count) if 2 * i.bit_count() > n)
    if len(words) != 1:
        if n in (2, 3) and len(words) == 2:
            if sorted(min(w, w ^ mask) for w in words) == sorted(
                min(w, w ^ mask) for w in (parity, majority)
            ):
                return 6
        return 7
    w = words[0]
    if w in (high, mask ^ 1):
        return 2
    if w in (high ^ mask, 1):
        return 3
    if w in (parity, mask ^ parity):
        return 4
    if n == 3:
        for s, a, b in ((0xAA, 0xCC, 0xF0), (0xCC, 0xAA, 0xF0), (0xF0, 0xAA, 0xCC)):
            for x, y in ((a, b), (b, a)):
                mux = (s & x) | (~s & y)
                if w in (mux, mux ^ mask):
                    return 5
    if n % 2 and w in (majority, majority ^ mask):
        return 6
    return 7


def _drive(cell):
    # For a multi-output cell, use the weakest port over all available views.
    caps = [c for v in cell.views.values() for c in v.max_cap.values() if 0 < c < techlib.LIMIT]
    if caps:
        return min(caps)
    grids = [
        t.y[-1]
        for v in cell.views.values()
        for a in v.arcs
        for t in (a.rise_slew, a.fall_slew)
        if t.y[-1] > 0
    ]
    return min(grids) if grids else None


def _catalog(tech: techlib.Technology):
    cells = {}
    for name, cell in tech.cells.items():
        n = len(cell.inputs)
        family = _family(n, tuple(sorted(cell.outputs.values())))
        cells[name] = ((family, n, len(cell.outputs)), _drive(cell), cell)
    base = {}
    for key, drive, _ in cells.values():
        if drive is not None:
            base[key] = min(base.get(key, drive), drive)
    table = {}
    for name, (key, drive, cell) in cells.items():
        relative = drive / base[key] if drive else 1.0
        # Fixed-point accumulation makes features insensitive to instance order.
        strength = round(32 * min(32.0, relative))
        table[name] = key[0], strength, cell.inputs, tuple(cell.outputs)
    return table


_DECL = re.compile(r"(input|output|wire)\s+(?:\[(\d+):0\]\s+)?(.+);")


def _read(data, table):
    gates, outputs, inputs = [], [], set(techmap.CONST)
    aliases, drivers = {}, {}

    def bind(dst, value, mapping):
        if dst in drivers or dst in inputs or dst in aliases:
            raise ValueError("Multiple drivers in mapped graph")
        mapping[dst] = value

    for raw in data.decode("utf8").splitlines():
        line = raw.split("//", 1)[0].strip()
        if not line or line.startswith(("module ", "wire ")) or line == "endmodule":
            continue
        if decl := _DECL.fullmatch(line):
            direction, width, names = decl.groups()
            if direction == "wire":
                continue
            for name in names.split(","):
                name = name.strip()
                bits = [name] if width is None else [f"{name}[{i}]" for i in range(int(width) + 1)]
                if direction == "output":
                    outputs.extend(bits)
                else:
                    inputs.update(bits)
        elif (assign := techmap.ASSIGN.fullmatch(line)) and assign[2]:
            bind(assign[1], assign[2], aliases)
        elif cell := techmap.CELL.fullmatch(line):
            if cell[1] not in table:
                raise ValueError("Unknown cell in mapped graph")
            family, strength, ins, outs = table[cell[1]]
            ports = {}
            for term in cell[3].split(","):
                pin = techmap.PIN.fullmatch(term.strip())
                if pin is None or pin[1] in ports:
                    raise ValueError("Invalid named pin in mapped graph")
                ports[pin[1]] = pin[2]
            if len(ports) != len(ins) + len(outs) or not all(p in ports for p in (*ins, *outs)):
                raise ValueError("Missing or unknown pin in mapped graph")
            for p in outs:
                bind(ports[p], len(gates), drivers)
            gates.append((family, strength, [ports[p] for p in ins]))
        else:
            raise ValueError("Expected flat combinational netlist")
    if not outputs:
        raise ValueError("Missing graph outputs")

    def source(net):
        if net in aliases:
            seen = set()
            while net in aliases:
                if net in seen:
                    raise ValueError("Alias loop")
                seen.add(net)
                net = aliases[net]
            for alias in seen:
                aliases[alias] = net
        if net in drivers:
            return drivers[net]
        if net not in inputs:
            raise ValueError("Undriven pin in mapped graph")
        return net

    for _, _, args in gates:
        for i, w in enumerate(args):
            args[i] = source(w)
    return gates, [source(w) for w in outputs]


def _coarsen(gates, sinks):
    """Retain the frozen encoder's 16 gate/branch groups and two terminal groups."""
    users = [[] for _ in gates]
    pending = [0] * len(gates)
    level = [1] * len(gates)
    pi = Counter()
    for j, (_, _, args) in enumerate(gates):
        for w in args:
            if isinstance(w, int):
                users[w].append(j)
                pending[j] += 1
            else:
                pi[w] += 1
    ready = deque(i for i, n in enumerate(pending) if not n)
    while ready:
        i = ready.popleft()
        for j in users[i]:
            level[j] = max(level[j], level[i] + 1)
            pending[j] -= 1
            if not pending[j]:
                ready.append(j)
    if any(pending):
        raise ValueError("Combinational loop in mapped graph")
    po = Counter(w for w in sinks if isinstance(w, int))
    pi.update(w for w in sinks if not isinstance(w, int))
    depth = max(level, default=1)
    groups = [2 * f + int(len(users[i]) + po[i] > 1) for i, (f, _, _) in enumerate(gates)]
    x = np.zeros(encoder87.SHAPE, dtype=np.float64)
    e = x[:, encoder87.FEATURES :]
    sums = [[0] * 6 for _ in range(encoder87.NODES)]
    for i, (_, strength, args) in enumerate(gates):
        b = groups[i]
        fan = len(users[i]) + po[i]
        s = sums[b]
        s[0] += 1
        s[1] += strength
        s[2] += len(args)
        s[3] += fan
        s[4] += level[i]
        s[5] = max(s[5], fan)
        e[b, 17] += po[i]
        for w in args:
            e[groups[w] if isinstance(w, int) else 16, b] += 1
    nout = len(sinks)
    e[16, 17] = nout - sum(po.values())
    sums[16] = [len(pi), 0, 0, sum(pi.values()), 0, max(pi.values(), default=0)]
    sums[17] = [nout, 0, nout, 0, nout * depth, 0]
    for b, (n, drive, fanin, fanout, lv, peak) in enumerate(sums):
        if n:
            x[b, b // 2 if b < 16 else b - 8] = 1.0
            x[b, 10 : encoder87.FEATURES] = (
                int(b < 16 and b % 2),
                math.log1p(n) / 12,
                math.sqrt(n / (max(1, len(gates)) + len(pi) + nout)),
                drive / n / (8 * 32),
                fanin / n / 4,
                math.log1p(fanout / n) / 4,
                math.log1p(peak) / 8,
                lv / n / depth * math.log1p(depth) / 6,
            )
    return x


class Calibrator:
    """A bounded, deterministic, per-run learner with no cross-run training data.

    Fit the two message passing layers from the first diverse batch, refreshing
    them after half the replay window changes. Recalibrate a regularized scalar
    head on every changed batch. With no data return zero. With a constant target
    use a shrunk mean.
    """

    def __init__(self, tech: techlib.Technology):
        self._table = _catalog(tech)
        self._cache = OrderedDict()
        self._history = deque(maxlen=32)
        self._dirty = False
        self._model = None
        self._since_fit = 0
        self._head = None
        self._mean = self._scale = 0.0

    def graph(self, net: Path):
        data = Path(net).read_bytes()
        key = hashlib.sha256(data).digest()
        if key not in self._cache:
            x = _coarsen(*_read(data, self._table))
            x.flags.writeable = False
            self._cache[key] = x
            if len(self._cache) > 64:
                self._cache.popitem(last=False)
        self._cache.move_to_end(key)
        return self._cache[key]

    def observe(self, net: Path, reward: float):
        reward = float(reward)
        if not math.isfinite(reward):
            raise ValueError("Expected finite feedback")
        self._history.append((self.graph(net), max(-1.0, min(1.0, reward))))
        self._since_fit += 1
        self._dirty = True

    def _fit(self):
        graphs, targets = zip(*self._history)
        y = np.asarray(targets)
        self._mean = float(y.mean())
        self._scale = float(y.std())
        self._head = None
        if self._scale > 1e-8 and any(not np.array_equal(x, graphs[0]) for x in graphs[1:]):
            target = (y - self._mean) / self._scale
            if self._model is None or self._since_fit >= self._history.maxlen // 2:
                self._model = encoder87.fit(graphs, target)
                self._since_fit = 0
            embeddings = encoder87.encode(graphs, self._model)
            center = embeddings.mean(axis=0)
            x = embeddings - center
            gram = x.T @ x + 1e-3 * np.eye(encoder87.EMBED_DIM)
            self._head = center, np.linalg.solve(gram, x.T @ target)
        self._dirty = False

    def predict(self, net: Path) -> float:
        if not self._history:
            return 0.0
        if self._dirty:
            self._fit()
        answer = self._mean
        if self._head is not None:
            z = encoder87.encode([self.graph(net)], self._model)[0]
            center, head = self._head
            answer += self._scale * float((z - center) @ head)
        n = len(self._history)
        return max(-1.0, min(1.0, answer * n / (n + 1)))
