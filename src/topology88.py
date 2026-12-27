"""Protected hierarchy and predictive, area-bounded bundle recombination.

Only the first 18 observations train the in-design extension. The optional
reference sweeps are disjoint from that selection and never update its model.
"""

from collections import defaultdict
import numpy as np
import topology84 as base
import topology86 as prior
import topology87 as graph

# WNS fraction, cost slack from cheapest to chosen bundle, uncertainty strength,
# optional radius in units of the inherited spread of standard-cell area.
POLICIES = {
    "bounded_wns": (0.95, 1.0, 0.12, 0.0),
    "bounded_tns": (0.18, 1.0, 0.18, 0.0),
    "bounded_knee": (0.58, 0.60, 0.25, 0.0),
    "bounded_relax": (0.70, 1.0, 0.06, 0.35),
}
REF86 = ("sweep86_share", "sweep86_tight", "sweep86_area", "sweep86_slack")
REF87 = ("sweep87_eco", "sweep87_wns", "sweep87_tns", "sweep87_joint")


def calibrate(plan, runs, observed):
    reg = graph.learn(plan, runs, observed)
    x, y = np.array(reg["x"]), np.array(reg["y"])
    scale = np.array(reg["target_scale"])
    # Out-of-sample predictions calibrate bias toward the analytic zero-change
    # estimate. Spread of leave-one-out fits penalizes unsupported extrapolation.
    hats = []
    weights = []
    for i in range(len(x)):
        keep = np.arange(len(x)) != i
        b = graph.fit(x[keep], y[keep])
        coeff = np.array(b["coefficients"]) * np.array(b["target_scale"]) / scale
        weights.append(coeff)
        hats.append(x[i] @ coeff)
    h = np.array(hats)
    labels = y / scale
    trust = np.clip(np.sum(h * labels, axis=0) / (np.sum(h * h, axis=0) + 0.02), 0.0, 1.0)
    residual = np.sqrt(np.mean((h * trust - labels) ** 2, axis=0))
    reg.update(
        shrink=trust.tolist(),
        rmse=residual.tolist(),
        jackknife=np.array(weights).tolist(),
        winner=base.choose(runs)[0],
    )
    return reg


def surface(reg, xx):
    x = np.atleast_2d(xx)
    estimate = x @ np.asarray(reg["coefficients"])
    spread = np.std(x @ np.array(reg["jackknife"]), axis=0)
    return estimate * np.array(reg["shrink"]), spread


def predict(reg, g):
    x = graph.features(g, reg["critical"], reg["period"])
    y, u = surface(reg, x)
    return (np.array(reg["baseline"]) + y[0] * np.array(reg["target_scale"])).tolist(), u[
        0
    ].tolist()


def library(catalog, reg):
    """Retain whole verified producer/consumer closures per module."""
    units = defaultdict(dict)
    for mode, g in catalog.items():
        for mod, part in g.items():
            key = base.key_of(part)
            if key in units[mod]:
                continue
            reps = part["repetitions"]
            vec = graph.features({mod: part}, reg["critical"], reg["period"])
            charge = sum(r["area_um2"] for r in part["records"]) * reps
            units[mod][key] = (part, charge, vec)
    options = []
    for mod, group in units.items():
        choices = [(None, 0.0, np.zeros(len(graph.FEATURES)))] + list(group.values())
        gains, spread = surface(reg, [v[-1] for v in choices])
        records = []
        for (part, cost, vec), g, u in zip(choices, gains, spread):
            risk = vec[12] / max(1.0, vec[6])
            physical = vec[14] / (1.0 + risk)
            records.append((part, cost, g, u, physical))
        options.append((mod, records))
    return options


def propose(options, reg, anchor, policy, disp=0.0):
    w, frac, risk, relax = POLICIES[policy]
    scales = np.asarray(reg["target_scale"])
    costs = [sum(r["area_um2"] for r in v["records"]) * v["repetitions"] for v in anchor.values()]
    cheapest = sum(min(v[1] for v in group) for _, group in options)
    target = sum(costs)
    budget = (
        cheapest
        + max(0.0, (frac - disp) * (target - cheapest))
        + (relax + max(0.0, -disp)) * scales[2] * 1.0e6
    )
    price = 0.0
    incumbent = {}
    upgrades = []
    # Positive area beyond a bound is infeasible. Below the bound, purchase
    # conservative timing benefit instead of rewarding additional unused area.
    for m, (mod, opts) in enumerate(options):
        weights = np.array([w, 1 - w, 0.0])
        local = np.array([v[-1] for v in opts])
        local = local / max(1.0e-8, float(local.max()))
        raw = np.array([g @ weights - risk * (u @ weights) for _, _, g, u, _ in opts])
        # A within-module prior still distinguishes mappings with equal slack
        # labels or when the cross-validated predictor has little confidence.
        gain = raw + 0.05 * max(1.0e-6, float(np.ptp(raw))) * local
        start = min(range(len(opts)), key=lambda j: (opts[j][1], -gain[j], j))
        price += opts[start][1]
        incumbent[m] = (start, opts[start][1], gain[start])
        for j, candidate in enumerate(opts):
            premium = max(0.0, candidate[1] - opts[start][1])
            signal = gain[j] - gain[start]
            if signal > 0:
                upgrades.append((-signal / (premium + 1.0), m, j, float(gain[j])))
    for _, m, j, value in sorted(upgrades):
        idx, old, actual = incumbent[m]
        cost = options[m][1][j][1]
        if value > actual and price + cost - old <= budget + 1.0e-6:
            price += cost - old
            incumbent[m] = (j, cost, value)
    out = {}
    for m, (j, _, _) in incumbent.items():
        mod, opts = options[m]
        if opts[j][0] is not None:
            out[mod] = opts[j][0]
    base.check(price <= budget + 1.0e-5, "estimated area cap")
    return out, float(budget), float(price)


def additions(catalog, reg, seen):
    choices = library(catalog, reg)
    winner = catalog.get(reg["winner"], {})
    for policy in POLICIES:
        for delta in (
            0.0,
            0.023,
            0.075,
            0.169,
            0.338,
            0.473,
            0.566,
            0.711,
            0.895,
            -0.001,
            -0.005,
            -0.02,
            -0.08,
            -0.17,
            -0.28,
            -0.49,
            -0.75,
            -1.1,
        ):
            g, limit, cost = propose(choices, reg, winner, policy, delta)
            key = base.key_of(g)
            if g and key not in seen:
                seen.add(key)
                pred, spread = predict(reg, g)
                yield policy, g, dict(
                    limit_delta_um2=limit,
                    cost_delta_um2=cost,
                    trim=delta,
                    groups=key,
                    objective=pred,
                    spread=spread,
                )
                break


def protected(plan, model, runs, catalog):
    weights, _ = base.feedback(runs, {k: base.hist_of(g) for k, g in catalog.items()})
    seen = {base.key_of(g) for g in catalog.values()}
    for k in prior.POLICIES:
        g = prior.propose(plan, model, weights, k, runs["control"]["ss"]["period_ns"])
        key = base.key_of(g)
        if g and key not in seen:
            seen.add(key)
            yield k, g


def sweeps(plan, model, common, probes, catalog):
    """Evaluation only. Each reference uses its own search and four extra slots."""
    seen = {base.key_of(g) for g in catalog.values()}
    # V86: vary static breadth by retaining a fraction of the least-slack
    # indivisible bundles; no learned filtering or V88 inputs.
    keys = ("share_rebalance", "joint_reclaim", "area_reclaim", "joint_slack")
    for name, key, frac in zip(REF86, keys, (0.96, 0.86, 0.93, 0.74)):
        if key not in catalog:
            continue
        units = []
        for mod, v in catalog[key].items():
            for b in prior.bundles(v["records"]):
                units.append((min(r["slack"] for r in b), mod, b))
        units.sort(key=lambda x: x[0])
        for trim in (0.0, 0.09, 0.18, 0.31):
            out = {}
            for _, mod, unit in units[: max(1, int((frac - trim) * len(units)))]:
                g = out.setdefault(
                    mod, dict(records=[], repetitions=catalog[key][mod]["repetitions"])
                )
                g["records"].extend(unit)
            sig = base.key_of(out)
            if out and sig not in seen:
                seen.add(sig)
                yield name, out
                break
    seen = {base.key_of(g) for g in probes.values()}
    reg = fit_standard(plan, common, probes)
    list(graph.additions(plan, model, reg, seen))
    for name, key in zip(REF87, graph.POLICIES):
        for trim in (0.115, 0.244, 0.058, 0.027, 0.16):
            g = graph.propose(plan, model, reg, key, trim)
            sig = base.key_of(g)
            if g and sig not in seen:
                seen.add(sig)
                yield name, g
                break


def fit_standard(plan, runs, catalog, robust=False):
    period = runs["control"]["ss"]["period_ns"]
    low = min((r["slack"] for g in plan["candidates"].values() for r in g["records"]), default=0.0)
    observed = {k: graph.features(g, low, period) for k, g in catalog.items()}
    return (calibrate if robust else graph.learn)(plan, runs, observed)
