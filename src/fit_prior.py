"""Fit the optional graph prior from local single-block action logs."""

import csv
import json
from pathlib import Path
import numpy as np
import learning87 as ml


def samples(folder):
    """A single seed graph supplies one group, even for multiple actions."""
    folder = folder.resolve(strict=True)
    if not (folder / "summary.json").is_file():
        raise ValueError(f"not a completed public block run: {folder}")
    with (folder / "schedule.csv").open(newline="") as stream:
        rows = [r for r in csv.DictReader(stream) if r.get("context") and r.get("outcome")]
    if not rows or len({r["seed"] for r in rows}) != 1:
        raise ValueError(f"{folder}: expected learned actions from one seed")
    seed = rows[0]["seed"]
    info = json.loads((folder / "summary.json").read_bytes())
    if info.get("controller") == "adaptive":
        payload = (folder / "graph.json").read_bytes()
        if (ml.sig(payload) != info["graph_sha256"] or
                ml.sig((folder / "schedule.csv").read_bytes()) != info["schedule_sha256"]):
            raise ValueError("training record changed")
        record = json.loads(payload)
        g = np.asarray(record["graph"], dtype=float)
        if record["seed"] != seed or g.shape != ml.enc.SHAPE or not np.isfinite(g).all():
            raise ValueError("invalid training graph")
    else:
        with (folder / "points.csv").open(newline="") as stream:
            file = next((Path(r["path"]) for r in csv.DictReader(stream) if r["sha256"] == seed), None)
        if file is None:
            raise ValueError(f"missing seed in {folder}")
        # A copied run can be relocated. Only read its own seed image.
        indices = [i for i, t in enumerate(file.parts) if t == "base81"]
        if not indices:
            raise ValueError(f"unrecognized seed path for {folder}")
        path = folder.joinpath(*file.parts[indices[-1] :]).resolve(strict=True)
        if not path.is_relative_to(folder) or ml.sig(path.read_bytes()) != seed:
            raise ValueError(f"invalid seed for {folder}")
        g = ml.enc.graph(path)
    x = np.asarray([json.loads(r["context"]) for r in rows], dtype=float)
    y = np.asarray([json.loads(r["outcome"]) for r in rows], dtype=float)
    if (
        x.shape != (len(rows), 11 + len(ml.ARMS))
        or y.shape != (len(rows), 3)
        or not np.isfinite(x).all()
        or not np.isfinite(y).all()
    ):
        raise ValueError(f"invalid observations for {folder}")
    arms = [r["arm"] for r in rows]
    for arm, a in zip(arms, x):
        if arm not in ml.ARMS or not np.array_equal(
            a[-len(ml.ARMS) :], [int(z == arm) for z in ml.ARMS]
        ):
            raise ValueError("inconsistent action encoding")
    return g, x, y, arms


def fit(group):
    graphs = np.stack([q[0] for q in group])
    encoder = ml.enc.fit(graphs, np.stack([q[2].mean(axis=0) for q in group]))
    z = ml.enc.encode(graphs, encoder)
    x = np.vstack([features(q[1], h) for q, h in zip(group, z)])
    y = np.vstack([q[2] for q in group])
    return dict(
        tag="deploy",
        encoder=encoder,
        ppa=ml.train_head(x, y[:, :2], 87),
        policy=ml.train_head(x, y[:, 2:], 89),
    )


def features(rows, embedding):
    return np.hstack([rows, np.tile(embedding, (len(rows), 1))])


def calibrate(groups):
    """Learn bounded slopes only on graphs excluded from that fold's fit."""
    folds = min(3, len(groups))
    numerator = {k: np.zeros(3) for k in ml.ARMS}
    denominator = {k: np.zeros(3) for k in ml.ARMS}
    uncertainty = []
    for i in range(folds):
        model = fit([q for j, q in enumerate(groups) if j % folds != i])
        ppa, policy = ml.Head(model["ppa"]), ml.Head(model["policy"])
        for g, x, y, arms in groups[i::folds]:
            h = ml.enc.encode(g[None], model["encoder"])[0]
            z = features(x, h)
            p, ps = ppa(z)
            v, vs = policy(z)
            uncertainty.extend(ps.mean(axis=1) + 0.08 * vs[:, 0])
            for arm, pred, observed in zip(arms, np.hstack([p, v]), y):
                numerator[arm] += pred * observed
                denominator[arm] += pred * pred
    alpha = {k: np.clip(numerator[k] / (denominator[k] + 1e-8), 0, 1).tolist() for k in ml.ARMS}
    return dict(alpha=alpha, spread=max(1e-6, float(np.median(uncertainty))))


def train(out, runs):
    if out.exists() or out.is_symlink():
        raise FileExistsError(f"output already exists: {out}")
    keyed = {}
    for run in runs:
        batch = samples(run)
        key = ml.sig(batch[0].astype("<f8").tobytes())
        if key in keyed:
            raise ValueError("duplicate seed graph, use one run per design")
        keyed[key] = batch
    if len(keyed) < 2:
        raise ValueError("provide at least two distinct seed graphs for calibration")
    groups = [keyed[k] for k in sorted(keyed)]
    calibration = calibrate(groups)
    data = fit(groups)
    out.mkdir(parents=True, exist_ok=False)
    ml.save(out / "deploy.json", data)
    calibration["digest"] = ml.sig((out / "deploy.json").read_bytes())
    ml.save(out / "calibration.json", dict(schema=1, models={"deploy": calibration}))
    print(
        "Trained on", len(groups), "distinct graphs and", sum(len(g[1]) for g in groups), "actions."
    )
