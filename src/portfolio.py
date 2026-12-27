"""Bounded competition between structural alternatives and two independent mappers.

Only the current request and its own candidate measurements are visible here.
The run ledger charges each emitted physical evaluation, including imported
parents. No implementation from another design, technology or period is read.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import tempfile

import techmap
import techsnapshot

MIN_STEPS = 32
MIN_NODES = 12


def _sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _size(path):
    with path.open("rb") as f:
        return int(f.readline().split()[2])


def prepare(image, dest, steps):
    """Create structural proposals once per project before launching period workers."""
    if steps < MIN_STEPS:
        return None
    import logic_seeds

    dest.mkdir(parents=True, exist_ok=True)
    original = dest / "original.txt"
    techmap._image(image, original)
    paths = [("original", original)]
    if _size(original) >= MIN_NODES:
        paths.extend(logic_seeds.generate(original, dest, limit=4))
    record = {"schema": 1, "input": _sha(image),
              "images": [[kind, path.name, _sha(path)] for kind, path in paths]}
    payload = (json.dumps(record, sort_keys=True) + "\n").encode()
    (dest / "portfolio.json").write_bytes(payload)
    return hashlib.sha256(payload).hexdigest()


def restore(image, dest, fingerprint):
    manifest = (dest / "portfolio.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != fingerprint:
        raise ValueError("structural portfolio manifest changed")
    record = json.loads(manifest)
    if record["schema"] != 1 or record["input"] != _sha(image):
        raise ValueError("incompatible structural portfolio")
    graphs = []
    for name, file, expected in record["images"]:
        path = (dest / file).resolve(strict=True)
        if path.parent != dest.resolve() or _sha(path) != expected:
            raise ValueError("structural proposal changed")
        graphs.append((name, path))
    if not graphs or graphs[0][0] != "original":
        raise ValueError("missing original structure")
    return graphs


def constraints(params):
    with Path(params).open() as f:
        numbers = [float(t) for t in next(f).split()]
    keys = "period setup hold clk input_slew load in_min in_max out_min out_max"
    return dict(zip(keys.split(), numbers))


def _learn(rows, deadline):
    """Reuse the fixed-area anchors and clipped hypervolume of the original search."""
    from policy89 import bands, cap_gain, fixed_credit, hv, pareto

    valid = [r for r in rows if r.get("path")]
    front = pareto(valid)
    first = rows[0]
    box = (max(1e-9, first["area"] * 1.5), max(1e-9, first["worst"] * 1.5, deadline))
    caps = bands(front, first, [deadline])
    archive = []
    for r in rows:
        if not r["path"]:
            continue
        updated = pareto(archive + [r])
        delta = max(0., hv(updated, box) - hv(archive, box))
        change = cap_gain(archive, updated, caps, r["area"])
        fast = change[0] if not archive or not updated else max(
            0., math.log(max(archive[-1]["worst"], 1e-9) / max(updated[-1]["worst"], 1e-9)))
        gain = fixed_credit(change, delta, fast)
        r["fixed_gain"] = round(gain, 9)
        archive = updated
    return front


def _parent(rows, c, tech, use_model):
    from policy89 import parents, rank

    deadline = c["period"] - c["setup"] - c["in_max"] - c["out_max"]
    front = _learn(rows, deadline)
    available = [r for r in rows if r["path"]]
    if not front or front[0]["area"] <= 0:
        return min(available, key=rank)
    order, weights = parents(front, [c["period"]], c["period"] - deadline)
    chosen = min(available, key=rank)
    choices = list(order.values())
    if not any(r["sha256"] == chosen["sha256"] for r in choices):
        choices.append(chosen)
    # Keep predictions bounded. A calibrated prior may break a close race but
    # cannot change the hard constraints or the final ranking.
    if use_model and len(choices) >= 2:
        from transfer_graph import Calibrator

        model = Calibrator(tech)
        observed = set()
        for r in [available[0], *sorted(available, key=rank)[:5]]:
            if r["sha256"] in observed:
                continue
            observed.add(r["sha256"])
            da = math.log(max(1e-9, rows[0]["area"]) / max(1e-9, r["area"]))
            dt = math.log(max(1e-9, rows[0]["worst"]) / max(1e-9, r["worst"]))
            target = math.tanh(da + dt + r["fixed_gain"] - math.log1p(r["drc"]))
            model.observe(Path(r["path"]), target)
        for r in sorted(choices, key=lambda x: -weights.get(x["sha256"], 0))[:5]:
            r["prediction"] = round(model.predict(Path(r["path"])), 7)

    def merit(r):
        ready = r["slack"] >= 0
        preferred = r["sha256"] == chosen["sha256"]
        anchor = weights.get(r["sha256"], 0.)
        return (anchor + .25 * preferred + .18 * ready + .25 * r["fixed_gain"]
                + .12 * r.get("prediction", 0.) - .04 * r.get("edit_depth", 0))
    return max(choices, key=merit)


def map_design(image, library, params, out, steps=48, variant="full", seed=0, model=None,
               *, graphs=None, snapshot=None, history=()):
    """Run the main, explicit-Liberty search, retaining the ordinary single-cover API."""
    if not 1 <= steps <= 10000:
        raise ValueError("Invalid search budget")
    image, out = Path(image), Path(out)
    out.mkdir(parents=True, exist_ok=True)
    if steps < MIN_STEPS:
        return techmap.map_design(image, library, params, out, steps, variant, seed, model)
    if graphs is None:
        store = out / "structures"
        graphs = restore(image, store, prepare(image, store, steps))
    n = _size(graphs[0][1])
    if n < MIN_NODES:
        return techmap._run(graphs[0][1], library, params, out, steps, variant, seed,
                            False, model, prebuilt=True)

    import phase_generic
    tech = snapshot or techsnapshot.load(library)
    c = constraints(params)
    rows = []
    compete = variant not in ("no_compete", "no_both")
    routes = graphs[:1] + sorted(graphs[1:], key=lambda t: _size(t[1]))[:min(3, steps // 16)]
    # Save an unmodified prefix irrespective of the measured quality of alternatives.
    reserve = min(10, steps // 6) if compete else 0
    phase_slots = min(3, steps // 16) if n <= 32768 else 1
    phase_steps = 3 if steps >= 40 else 2
    explore = steps - reserve - phase_steps * phase_slots
    side = min(8, (explore - 12) // max(1, len(routes) - 1))

    def admit(dag, tag, size, imported=False, parent=0):
        offset = len(rows)
        batch = techmap._run(dag, library, params, out / f"batch{offset}", size,
                            variant, seed, False, None if imported else model,
                            prebuilt=not imported, refine=imported)
        if len(batch) != size:
            raise ValueError("incomplete search batch")
        for r in batch:
            p = r.get("parent_step", 0)
            r.update(route=tag, step=len(rows)+1, parent_step=offset+p if p else parent)
            if tag != "original":
                r["mode"] = tag + "/" + r["mode"]
            rows.append(r)

    for j, (kind, path) in enumerate(routes):
        admit(path, kind, side if j else explore-side*(len(routes)-1))

    # The phase solver uses a dynamic per-corner waveform envelope. Re-import
    # each result into the common evaluator, including the initial observation.
    variants = [(*routes[0], 0)]
    if len(routes) > 1:
        variants.append((*routes[1], 0))
    variants.extend([(*routes[0], 1), (*routes[0], 2)])
    with tempfile.TemporaryDirectory(dir=out) as temp:
        seen = set()
        for i, (kind, path, mode) in enumerate(variants[:phase_slots]):
            net = Path(temp) / f"phase{i}.v"
            args = dict(c, effort="bounded")
            if phase_generic.map_phase(path, tech, args, net, mode):
                digest = _sha(net)
                if digest not in seen:
                    seen.add(digest)
                    admit(net, f"phase{mode}.{kind}", phase_steps, True)
    remaining = steps - len(rows)
    if remaining:
        if compete:
            parent = _parent(rows, c, tech, n <= 12000)
            # A prior project is admitted only after technology, input, SDC,
            # digest and period checks plus a fresh NLDM evaluation in inherit().
            if history:
                from policy89 import rank
                prior = min(history, key=rank)
                if rank(prior) < rank(parent):
                    parent = prior
            admit(Path(parent["path"]), "refit", remaining, True, parent.get("step", 0))
        else:
            admit(routes[0][1], "fallback", remaining)
    if len(rows) != steps:
        raise ValueError("portfolio exceeded its evaluation budget")
    return rows
