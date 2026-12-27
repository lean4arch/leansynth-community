"""V87 hierarchical learning from the current control and shared probes only.

Ridge regression models three objectives of a collection of disjoint cuts.
No policy can override raw cut equivalence, timing acceptance or area gates.
"""

import math
import numpy as np
import topology84 as base
from topology86 import bundles
from plan82 import select

FAMILIES = ("balance", "absorb", "priority", "replicate", "lift", "skew")
FEATURES = FAMILIES + (
    "nodes",
    "pins",
    "internal_edges",
    "edge_pairs",
    "support",
    "shared",
    "boundaries",
    "critical",
    "gain",
    "removed",
    "area",
    "area_risk",
)
# Setup, deficit, area, sharing limit, expansion radius (fraction of period),
# fraction of non-saving windows to keep after ranking.
POLICIES = {
    "graph_eco": (0.14, 0.10, 0.76, 6, 0.0, 0.28),
    "graph_wns": (0.78, 0.16, 0.06, 7, None, 0.98),
    "graph_tns": (0.21, 0.72, 0.07, 4, 0.46, 0.83),
    "graph_joint": (0.37, 0.25, 0.38, 5, 0.17, 0.64),
}
LAMBDA = 0.25


def vector(r, reps, low, period):
    """Name-independent one and two-hop messages ending at rewritten cells."""
    cells = {z[3]: z[2] for z in r["new"]}
    degree = sum(map(len, cells.values()))
    edges = [x for args in cells.values() for x in args if x in cells]
    hops = sum(sum(a in cells for a in cells[x]) for x in edges)
    critical = 1.0 / (1.0 + max(0.0, r["slack"] - low) / max(0.001, 0.07 * period))
    gain = critical * max(0.0, r["estimate_ns"])
    area = r["area_um2"]
    raw = [float(r["kind"] == k) for k in FAMILIES] + [
        len(cells),
        degree,
        len(edges),
        hops,
        r["support"],
        len(r.get("shared", ())),
        r["crossing"],
        critical,
        gain,
        len(r["old"]) - len(cells),
        area,
        max(0.0, area),
    ]
    return [v * reps for v in raw]


def features(selection, low, p):
    vals = [vector(r, g["repetitions"], low, p) for g in selection.values() for r in g["records"]]
    return np.asarray(vals, dtype=np.float64).sum(axis=0) if vals else np.zeros(len(FEATURES))


def fit(x, y):
    """Zero intercept fixes control delta to zero. Normalize labels per objective."""
    x = np.asarray(x, dtype=np.float64).reshape((-1, len(FEATURES)))
    y = np.asarray(y, dtype=np.float64).reshape((-1, 3))
    base.check(len(x) == len(y) and len(x) > 0, "no paired graph observations")
    scale = np.maximum(np.abs(x).max(axis=0), 1.0e-6)
    target = np.maximum(np.abs(y).max(axis=0), [1.0e-4, 0.01, 1.0e-7])
    a = x / scale
    weights = (
        np.linalg.solve(a.T @ a + np.eye(a.shape[1]) * LAMBDA, a.T @ (y / target)) / scale[:, None]
    )
    base.check(np.isfinite(weights).all(), "invalid fit")
    return dict(
        coefficients=weights.tolist(),
        target_scale=target.tolist(),
        features=list(FEATURES),
        regularization=LAMBDA,
        examples=len(y),
    )


def learn(plan, runs, observed):
    p = runs["control"]["ss"]["period_ns"]
    low = min((r["slack"] for g in plan["candidates"].values() for r in g["records"]), default=0.0)
    initial = np.array(base.objective(runs["control"]))
    rows = list(observed)
    x = [observed[k] for k in rows]
    y = [np.array(base.objective(runs[k])) - initial for k in rows]
    reg = fit(x, y)
    reg.update(
        critical=low,
        period=p,
        baseline=initial.tolist(),
        training=rows,
        controls=[runs[k]["ss"]["sha256"] for k in rows],
        x=np.asarray(x).tolist(),
        y=np.asarray(y).tolist(),
    )
    return reg


def predict(reg, selection):
    x = features(selection, reg["critical"], reg["period"])
    return (
        x @ np.array(reg["coefficients"]) * np.array(reg["target_scale"])
        + np.array(reg["baseline"])
    ).tolist()


def propose(plan, model, reg, policy, trim=0.0):
    w, t, a, fan, radius, frac = POLICIES[policy]
    p, low = reg["period"], reg["critical"]
    # Atomic bundles avoid disconnecting a shared consumer from its driver.
    chains = base.coalesce(select(plan, ("priority",)), model, limit=fan, internal=True)
    units = []
    for mod, g in plan["candidates"].items():
        reps = g["repetitions"]
        groups = bundles(chains.get(mod, {}).get("records", []))
        groups.extend([r] for r in g["records"] if r["kind"] != "priority")
        for unit in groups:
            price = sum(r["area_um2"] for r in unit) * reps
            slack = min(r["slack"] for r in unit)
            if price > 1.0e-6:
                if radius == 0:
                    continue
                if radius is None:
                    if not all(r["kind"] == "priority" for r in unit):
                        continue
                elif low >= 0.0 or slack > min(0.0, low + radius * p):
                    continue
            gain = max(r["estimate_ns"] for r in unit)
            if price >= -1.0e-6 and gain <= 0.0:
                continue
            vec = tuple(map(sum, zip(*(vector(r, reps, low, p) for r in unit))))
            ids = frozenset(z[0] for r in unit for z in r["old"])
            units.append((mod, unit, price, slack, gain, ids, vec))
    if not units:
        return {}
    # Rank marginal gains using a policy-specific projection of the same three
    # response surfaces. Limit extrapolation outside the measured probes.
    coeff = np.asarray(reg["coefficients"]) @ np.asarray([w, t, a])
    scores = np.asarray([u[-1] for u in units]) @ coeff
    scale = max(1.0e-12, float(np.median(np.abs(scores))))
    ranked = []
    for i, (mod, unit, cost, slack, gain, ids, _) in enumerate(units):
        risk = sum(r["crossing"] for r in unit) / max(1, len(ids))
        near = 1.0 / (1.0 + max(0.0, slack - low) / max(0.001, p * 0.04))
        speed = gain / (gain + 0.06) / (1.0 + risk)
        local = (w + t) * (speed + 0.3) * (0.22 + near) - a * cost / (abs(cost) + 4.0)
        learned = math.tanh(float(scores[i]) / scale)
        merit = local + 0.43 * learned
        ranked.append((-merit, slack, i))
    chosen = {}
    blocked = {}
    optional = sum(u[2] >= -1.0e-6 for u in units)
    quota = math.ceil(optional * max(0.0, frac - trim))
    for _, _, i in sorted(ranked):
        mod, unit, price, _, _, ids, _ = units[i]
        if price >= -1.0e-6:
            if not quota:
                continue
            quota -= 1
        used = blocked.setdefault(mod, set())
        if ids & used:
            continue
        used.update(ids)
        g = chosen.setdefault(
            mod, dict(records=[], repetitions=plan["candidates"][mod]["repetitions"])
        )
        g["records"].extend(unit)
    return chosen


def additions(plan, model, reg, seen):
    for k in POLICIES:
        for trim in (0.0, 0.071, 0.183):
            groups = propose(plan, model, reg, k, trim)
            signature = base.key_of(groups)
            if groups and signature not in seen:
                seen.add(signature)
                yield k, groups, trim
                break
