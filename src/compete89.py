"""Per-search contextual competition for one already budgeted mapping slot.

The two models estimate value for the *same* parent. Only the winning mapper
is invoked, by the caller. Updates are bandit feedback, never synthetic labels
for the unobserved mapper. No state, training files or trial counts cross
searches. The content ID is used exclusively by the caller's duplicate filter.
"""

import math
import re
from collections import Counter
from pathlib import Path
from polish80 import CORNERS
from pack75 import cell, pin, wire
from size75 import load as library

OLD, NEW = "neural87", "neural88"
# Same admission limit as both local mapping engines.
MAX_BYTES = 24_000_000
_OUTPUT = re.compile(wire + r"(\d+)")
FEATURES = (
    "bias",
    "speed",
    "room",
    "pressure",
    "branch",
    "load",
    "drive",
    "wide",
    "spread",
    "spend",
    "recover",
)


def _unit(x):
    return min(1.0, max(0.0, x))


def _shape(path, load):
    """One bounded pass over flat native cells, no timing or mapper trials.

    Estimate conservative pin loading using the largest pin capacitance
    and smallest driver limit across library corners. Count a shared driver
    only once, with distinct loads for each output of multi-output cells.
    """
    counts = Counter()
    caps = Counter()
    outputs = []
    n = wide = driven = 0
    if Path(path).stat().st_size <= MAX_BYTES:
        cells, inputs, limits, alternatives = library()
        with Path(path).open(encoding="utf-8") as f:
            for line in f:
                m = cell.match(line)
                if not m:
                    s = line.lstrip()
                    if load and s.startswith("assign ") and not s.startswith("assign " + wire):
                        for z in _OUTPUT.findall(s):
                            caps[z] += load
                    continue
                k = m[1]
                if k not in cells:
                    continue
                area, ins, outs = cells[k]
                n += 1
                wide += len(ins) >= 3
                alts = alternatives.get(k)
                driven += bool(alts and area > cells[alts[0]][0])
                for port, net in pin.findall(m[2]):
                    if port in ins:
                        counts[net] += 1
                        caps[net] += inputs.get(k, {}).get(port, 0.0)
                    elif port in outs:
                        outputs.append((net, limits.get(k, {}).get(port, 0.0)))
    fraction = sum(counts[z] > 1 for z, _ in outputs) / max(1, len(outputs))
    # RMS emphasizes nearly saturated drivers without depending on graph size.
    stress = math.sqrt(
        sum(_unit(caps[z] / limit) ** 2 for z, limit in outputs if limit > 0) / max(1, len(outputs))
    )
    return dict(
        cells=n, branch=fraction, load=stress, drive=driven / max(1, n), wide=wide / max(1, n)
    )


def _context(q, front, deadlines, load):
    a = max(1e-8, float(q["area"]))
    d = max(1e-8, float(q["worst"]))
    fast = min((r["worst"] for r in front), default=d)
    speed = _unit(fast / d)
    # Room until the next faster Pareto implementation. At the fastest
    # endpoint speed can improve outside existing area caps.
    right = min((r["area"] for r in front if r["worst"] < d - 1e-8), default=None)
    room = 1.0 if right is None else _unit(1.0 - math.exp(-25.0 * max(0.0, right / a - 1.0)))
    goals = [t for t in deadlines if t > 0]
    pressure = sum(_unit(1.0 - t / d) for t in goals) / max(1, len(goals))
    spread = _unit(1.0 - min(float(q.get(c, d)) for c in CORNERS) / d)
    shape = _shape(q["path"], load)
    branch, stress, drive, wide = (shape[k] for k in ("branch", "load", "drive", "wide"))
    spend = room * speed * (0.5 + 0.5 * pressure)
    recover = _unit(5.0 * drive) * (1.0 - room)
    x = [1.0, speed, room, pressure, branch, stress, drive, wide, spread, spend, recover]
    # A physical cold-start preference, then updated from observed errors.
    # The old engine can spend area on unrestricted sizing. The constrained
    # engine can swap drives and recover slack on heavily loaded branches.
    edge = (
        0.085 * spend
        + 0.025 * pressure
        - 0.035 * (1.0 - room)
        - 0.045 * recover
        - 0.05 * branch
        - 0.06 * stress
        - 0.01 * spread
    )
    return dict(
        x=x, cells=shape["cells"], fastest=float(fast), prior87=0.10 + edge, prior88=0.10 - edge
    )


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y))


class _Ridge:
    """Online ridge regression with a contextual prior and confidence radius."""

    def __init__(self):
        n = len(FEATURES)
        self.inv = [[0.5 if i == j else 0.0 for i in range(n)] for j in range(n)]
        self.w = [0.0] * n
        self.count = 0

    def predict(self, x, prior):
        v = [_dot(row, x) for row in self.inv]
        sigma = math.sqrt(max(0.0, _dot(x, v)))
        mean = prior + _dot(x, self.w)
        return mean, sigma, mean + 0.085 * sigma

    def update(self, x, residual):
        v = [_dot(row, x) for row in self.inv]
        scale = 1.0 / (1.0 + _dot(x, v))
        error = residual - _dot(x, self.w)
        for i, a in enumerate(v):
            self.w[i] += scale * a * error
            for j, b in enumerate(v):
                self.inv[i][j] -= scale * a * b
        self.count += 1


class Competition:
    def __init__(self, enabled=True, load=0.0):
        self.enabled = bool(enabled)
        self.load = float(load)
        if not math.isfinite(self.load) or self.load < 0:
            raise ValueError("invalid output capacitance")
        self.models = {OLD: _Ridge(), NEW: _Ridge()}

    def _legal(self, q, tried):
        return [
            arm
            for arm in ((OLD, NEW) if self.enabled else (NEW,))
            if (arm, q["sha256"]) not in tried
        ]

    def available(self, q, tried):
        return bool(self._legal(q, tried)) and Path(q["path"]).stat().st_size <= MAX_BYTES

    def choose(self, q, front, deadlines, tried):
        arms = self._legal(q, tried)
        if not arms:
            return None, dict(reason="exhausted")
        if Path(q["path"]).stat().st_size > MAX_BYTES:
            return None, dict(reason="mapped_file_limit")
        if not self.enabled:
            return NEW, dict(arm=NEW, reason="disabled")
        info = _context(q, front, deadlines, self.load)
        for arm, model in self.models.items():
            v = arm[-2:]
            mu, sigma, score = model.predict(info["x"], info["prior" + v])
            info.update(
                {
                    "mean" + v: mu,
                    "sigma" + v: sigma,
                    "score" + v: score,
                    "count" + v: model.count,
                    "legal" + v: arm in arms,
                }
            )
        # A tie retains the incumbent. Availability only enforces the outer
        # no-duplicate rule, independently from the paired model comparison.
        selected = max(arms, key=lambda arm: (info["score" + arm[-2:]], arm == NEW))
        if len(arms) == 1:
            why = "remaining"
        elif not (info["count87"] + info["count88"]):
            why = "cold_start"
        elif info["mean" + selected[-2:]] < max(info["mean87"], info["mean88"]):
            why = "explore"
        else:
            why = "posterior"
        info.update(arm=selected, reason=why)
        return selected, info

    def feedback(self, info, q, children, reward):
        """Submit exactly one observed action, including failed/empty attempts."""
        if not self.enabled or info.get("arm") is None:
            return {}
        arm = info["arm"]
        if len(children) > 3:
            raise ValueError("parent action exceeds three candidate slots")
        legal = [z for z in children if not z["drc"] and z["hold"] >= 0]
        d, a = float(q["worst"]), float(q["area"])

        def gain(baseline, obj, valid):
            best = min((float(z[obj]) for z in legal if valid(z)), default=baseline)
            return math.tanh(65.0 * max(0.0, baseline - best) / max(1e-8, baseline))

        fixed = gain(d, "worst", lambda z: z["area"] <= a + 1e-8)
        fastest = gain(info["fastest"], "worst", lambda z: True)
        trim = gain(a, "area", lambda z: z["worst"] <= d + 1e-8)
        observed = (
            (0.50 * _unit(float(reward)) + 0.22 * fixed + 0.20 * fastest + 0.08 * trim)
            if legal
            else -0.12
        )
        self.models[arm].update(info["x"], observed - info["prior" + arm[-2:]])
        return dict(observed=observed, fixed=fixed, fast=fastest, trim=trim, eligible=len(legal))

    def seed(self, q, front, deadlines, arm, children, reward):
        """Optional causal update from one earlier, charged mapping action."""
        if not self.enabled or arm not in self.models:
            return {}
        info = _context(q, front, deadlines, self.load)
        info.update(arm=arm, reason="prefix")
        info.update(self.feedback(info, q, children, reward))
        return info
