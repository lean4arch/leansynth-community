"""Design-local, causal prediction calibration for V87 models.

With no model, use a zero prior and online per-arm correction.
The predicted score is advisory; feasibility is decided by actual synthesis.
"""

import math
import os
from functools import lru_cache
from pathlib import Path
import learning87 as ml

HERE = Path(__file__).resolve().parent
LOW = (-0.25, -0.25, 0.0)
HIGH = (0.25, 0.25, 1.0)
CLIP = (0.012, 0.025, 0.22)


def bound(x, lo, hi):
    return min(hi, max(lo, x))


@lru_cache(8)
def load_calibration(path):
    bank = ml.read(path)
    if bank.get("schema") != 1:
        raise ValueError("unknown calibration format")
    return bank["models"], ml.sig(path.read_bytes())


def area_weight(q, limits):
    return 0.52 if q["worst"] <= max(limits) else 0.18


class Calibrator:
    """Create a fresh instance per design and configuration. No cross-job state."""

    def __init__(self, tag, digest=None, path=None):
        if tag == "online":
            self.digest = ml.sig(b"unit-gain-v1")
            table = {
                tag: dict(
                    digest=ml.sig(b"online-v1"),
                    spread=1.0,
                    alpha={a: [1.0, 1.0, 1.0] for a in ml.ARMS},
                )
            }
        else:
            table, self.digest = load_calibration(
                Path(path or Path(os.environ["LEANSYNTH_MODEL"]) / "calibration.json")
            )
        m = table[tag]
        if digest is not None and m["digest"] != digest:
            raise ValueError("calibration/model digest mismatch")
        self.tag = tag
        self.alpha = {a: tuple(m["alpha"][a]) for a in ml.ARMS}
        self.spread = float(m["spread"])
        if not (
            self.spread > 0
            and math.isfinite(self.spread)
            and all(len(z) == 3 and all(0.0 <= t <= 1.0 for t in z) for z in self.alpha.values())
        ):
            raise ValueError("invalid calibration coefficients")
        self.stats = {a: [0.0, 0.0, 0.0, 0] for a in ml.ARMS}

    def predict(self, arm, raw_tuple, area_weight=0.5):
        """Return (log area delta, log delay delta, reward, spread, utility)."""
        if (
            not 0.0 <= area_weight <= 1.0
            or len(raw_tuple) != 5
            or not all(map(math.isfinite, raw_tuple))
        ):
            raise ValueError("invalid prediction input")
        alpha = self.alpha[arm]
        s = self.stats[arm]
        spread = max(0.0, raw_tuple[3])
        trust = min(1.0, 2 * self.spread / max(1e-9, spread))
        # Match the trust transformation used to fit the slopes. Eight null
        # observations regularize the clipped local residual on short traces.
        y = [
            bound(
                trust * alpha[j] * bound(raw_tuple[j], LOW[j], HIGH[j]) + s[j] / (8.0 + s[3]),
                LOW[j],
                HIGH[j],
            )
            for j in range(3)
        ]
        cost = area_weight * y[0] + (1.0 - area_weight) * y[1]
        # Keep model influence bounded when extrapolating. Exploration is
        # handled separately by the synthesis scheduler.
        utility = trust * (-0.18 * math.tanh(cost * 37.0) + 0.22 * math.tanh(5.0 * y[2]))
        return tuple(round(float(t), 10) for t in (*y, spread, utility))

    def feedback(self, arm, pred, observed):
        """Update only after the chosen action's measured outcome is available."""
        if arm not in self.stats or pred is None:
            return
        if (
            len(observed) != 3
            or len(pred) < 3
            or not all(map(math.isfinite, (*pred[:3], *observed)))
        ):
            raise ValueError("invalid feedback")
        s = self.stats[arm]
        for j, c in enumerate(CLIP):
            s[j] += bound(observed[j] - pred[j], -c, c)
        s[3] += 1


class Agent(ml.Agent):
    """Same interface as learning87.Agent. Set calibrate=False for the V87 control."""

    def __init__(self, first, limits, variant, calibrate=True):
        super().__init__(first, limits, variant)
        self.cal = Calibrator(self.tag, self.digest) if calibrate else None
        self.calibration_digest = self.cal.digest if self.cal else ""
        if self.cal and (not self.policy or not self.ppa or not self.online):
            raise ValueError("use full, grouped or transfer models for V88 calibration")

    def raw_predict(self, pairs, step):
        return super().predict(pairs, step)

    def predict(self, pairs, step):
        pred = self.raw_predict(pairs, step)
        if self.cal is None:
            return pred
        return [
            self.cal.predict(a, r, area_weight(q, self.limits)) for (q, a), r in zip(pairs, pred)
        ]

    def feedback(self, a, pred, observed):
        if self.cal is None:
            return super().feedback(a, pred, observed)
        self.cal.feedback(a, pred, observed)
