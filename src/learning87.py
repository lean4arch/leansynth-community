"""Contextual bandit and log(area), log(delay) surrogate for mapped DAG actions.
The learned scorer accepts normalized structural/timing features, never design IDs.
An optional local model can supply a learned prior.
"""

import math
import json
import hashlib
from functools import lru_cache
from pathlib import Path as P
import numpy as np
import encoder87 as enc
from techcontext import features as view_features

ARMS = ("refit", "timing84", "recover", "phasecut81", "share86", "reclaim86")
DIMS = enc.EMBED_DIM


def sig(b):
    return hashlib.sha256(b).hexdigest()


def read(p):
    return json.loads(P(p).read_text())


def save(p, v):
    p = P(p)
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(v, sort_keys=True, separators=(",", ":"), allow_nan=False))
    tmp.replace(p)


def context(r, first, arm, step, limits):
    nominal, fast = view_features(r)
    a, d = map(float, (r["area"], r["worst"]))
    l = max(1.0e-6, float(first["worst"]))
    b = max(1.0e-6, float(first["area"]))
    finite = [v for v in limits if v > 0]
    near = min(finite, key=lambda t: abs(t - d)) if finite else max(d, 0.01)
    return [
        math.log1p(a),
        math.log1p(d),
        math.log(max(0.01, a / b)),
        math.log(max(0.01, d / l)),
        float(nominal) / max(0.01, d),
        float(fast) / max(0.01, d),
        float(r["hold"]) / max(0.01, d),
        float(r["drc"] > 0),
        step / 20.0,
        (near - d) / max(near, d, 0.01),
        sum(d <= v for v in limits) / len(limits),
        *[float(arm == x) for x in ARMS],
    ]


def target(parent, children, reward):
    # One attainable pair, paired objectives are never spliced from different children.
    legal = [r for r in children if not int(r["drc"]) and float(r["hold"]) >= 0]
    if not legal:
        return [0.0, 0.0, 0.0]

    def rel(r):
        return [
            math.log(max(1.0e-8, float(r[k])) / max(1.0e-8, float(parent[k])))
            for k in ("area", "worst")
        ]

    a, d = min((rel(q) for q in legal), key=lambda v: sum(v) + 0.5 * max(0.0, *v))
    return [min(0.25, max(-0.25, a)), min(0.25, max(-0.25, d)), min(1.0, float(reward))]


def norm(x, floor=0.0001):
    a = x.mean(axis=0)
    s = np.maximum(x.std(axis=0), floor)
    return a, s, np.clip((x - a) / s, -5, 5)


def train_head(x, y, seed):
    # Independently regularized bootstrap MLPs. All hidden weights trained by Adam.
    rng = np.random.default_rng(seed)
    xm, xs, x = norm(x, 0.025)
    ym, ys, y = norm(y, 0.001)
    members = []
    for member in range(3):
        idx = rng.integers(0, len(y), size=len(y))
        a, b = x[idx], y[idx]
        W = [
            rng.normal(0, 1 / math.sqrt(a.shape[1]), (a.shape[1], 24)),
            np.zeros(24),
            rng.normal(0, 0.12, (24, b.shape[1])),
            np.zeros(b.shape[1]),
        ]
        m = [np.zeros_like(q) for q in W]
        v = [np.zeros_like(q) for q in W]
        for epoch in range(1, 101):
            h = np.tanh(a @ W[0] + W[1])
            dy = (h @ W[2] + W[3] - b) / len(a)
            dz = (dy @ W[2].T) * (1.0 - h * h)
            grads = (a.T @ dz, dz.sum(axis=0), h.T @ dy, dy.sum(axis=0))
            for i, g in enumerate(grads):
                g = g + 0.003 * W[i]
                m[i] = 0.9 * m[i] + 0.1 * g
                v[i] = 0.999 * v[i] + 0.001 * g * g
                W[i] -= (
                    0.012
                    * math.sqrt(1 - 0.999**epoch)
                    / (1 - 0.9**epoch)
                    * m[i]
                    / (np.sqrt(v[i]) + 1.0e-8)
                )
        members.append([w.tolist() for w in W])
    return dict(xm=xm.tolist(), xs=xs.tolist(), ym=ym.tolist(), ys=ys.tolist(), weights=members)


class Head:
    def __init__(self, h):
        self.xm, self.xs, self.ym, self.ys = [np.asarray(h[k]) for k in ("xm", "xs", "ym", "ys")]
        self.W = [[np.asarray(a) for a in w] for w in h["weights"]]

    def __call__(self, x):
        z = np.clip((x - self.xm) / self.xs, -5.0, 5.0)
        y = np.array([np.tanh(z @ a + b) @ c + d for a, b, c, d in self.W])
        return self.ym + self.ys * y.mean(axis=0), self.ys * y.std(axis=0)


@lru_cache(64)
def features(h, p):
    assert sig(P(p).read_bytes()) == h
    return enc.graph(p)


@lru_cache(48)
def loadmodel(folder, tag, h):
    raw = (folder / (tag + ".json")).read_bytes()
    if sig(raw) != h:
        raise ValueError("model changed during loading")
    return json.loads(raw)


class Agent:
    def __init__(self, first, limits, variant):
        from prior import initialize

        initialize(self, first, limits, variant)
        self.acc = {a: np.zeros(4) for a in ARMS}
        self.online = variant != "no_replay"
        self.identifier = sig(np.round(self.graph, 8).astype("<f8").tobytes())

    def predict(self, pairs, step):
        if not pairs:
            return []
        x = np.array(
            [context(q, self.first, a, step, self.limits) + self.graph.tolist() for q, a in pairs]
        )
        p, ps = self.ppa(x) if self.ppa else (np.zeros((len(pairs), 2)), np.zeros((len(pairs), 2)))
        v, vs = (
            self.policy(x)
            if self.policy
            else (np.zeros((len(pairs), 1)), np.zeros((len(pairs), 1)))
        )
        preds = []
        for i, (q, a) in enumerate(pairs):
            residual = self.acc[a]
            delta = residual[:3] / (residual[3] + 4.0)
            y = [p[i, 0] + delta[0], p[i, 1] + delta[1], v[i, 0] + delta[2]]
            rel = 0.52 if q["worst"] <= max(self.limits) else 0.18
            cost = rel * y[0] + (1 - rel) * y[1]
            uncertainty = ps[i].mean() + 0.08 * vs[i, 0]
            utility = (
                -0.23 * math.tanh(cost * 37.0)
                + 0.12 * math.tanh(uncertainty * 20.0)
                + 0.33 * math.tanh(5 * y[2])
            )
            preds.append(tuple(round(float(t), 10) for t in (*y, uncertainty, utility)))
        return preds

    def feedback(self, a, pred, observed):
        if not self.online or a not in self.acc or not pred:
            return
        # Online residual correction is local to the current synthesis. It is never
        # serialized into a held-out model, nor interpreted as an equivalence proof.
        err = np.clip(np.array(observed) - pred[:3], [-0.08, -0.08, -0.4], [0.08, 0.08, 0.4])
        if not self.ppa:
            err[:2] = 0
        if not self.policy:
            err[2] = 0
        self.acc[a] += np.r_[err, 1.0]
