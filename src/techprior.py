"""Train a transferable, bounded initialization for the library-neutral bandit.

Each search log supplies dimensionless rewards from the native mapper.
Center within each run, pool periods before designs, and pool designs before
technologies. Thus a dense sweep of one library cannot dominate the prior.
Identifiers group observations only and are never features in the model.
"""
from __future__ import annotations

from collections import defaultdict
import csv
from hashlib import sha256
import io
import json
import math
from pathlib import Path
import re
from statistics import fmean

ARMS = ("area", "balanced", "speed", "drive", "sharing", "compact")
_SCHEMA = "leansynth.transfer-policy.1"
_HASH = re.compile("[a-f0-9]{64}")


def _canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def _checksum(obj):
    return sha256(_canonical(obj)).hexdigest()


def _hash_file(path):
    h = sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def imported(route):
    """A phase or refit batch evaluates an imported cover, not a bandit action."""
    return route == "refit" or bool(re.fullmatch(r"phase[0-2]\..+", route))


def _run(folder):
    report = json.loads((folder / "summary.json").read_bytes())
    keys = ["technology_sha256", "input_sha256", "output_sha256", "schedule_sha256"]
    if not isinstance(report, dict) or any(not isinstance(report.get(k), str) or
                                           not _HASH.fullmatch(report[k]) for k in keys):
        raise ValueError("expected a complete Liberty mapping run with recorded digests")
    schedule = (folder / "schedule.csv").read_bytes()
    if sha256(schedule).hexdigest() != report["schedule_sha256"]:
        raise ValueError("training schedule digest mismatch")
    if _hash_file(folder / "mapped.v") != report["output_sha256"]:
        raise ValueError("training netlist digest mismatch")
    if folder.parent.name == "runs":
        design = folder.parent.parent / "design"
        from technology import check
        check(design, report)
        if _hash_file(design / "constraints.sdc") != report.get("sdc_sha256"):
            raise ValueError("training constraints digest mismatch")
        images = [p for p in (design / "nand.txt", design / "reference_nand.v") if p.is_file()]
        if len(images) != 1 or _hash_file(images[0]) != report["input_sha256"]:
            raise ValueError("training design digest mismatch")
    period = report.get("period_ns")
    if type(period) not in (int, float) or not math.isfinite(period) or period <= 0:
        raise ValueError("invalid training period")
    identity = report["technology_sha256"], report["input_sha256"], period
    rewards = defaultdict(list)
    rows = csv.DictReader(io.StringIO(schedule.decode("utf-8")))
    if not {"arm", "reward", "step"} <= set(rows.fieldnames or []):
        raise ValueError("missing action observations")
    observed = 0
    for i, row in enumerate(rows, 1):
        observed = i
        arm = row["arm"]
        external = imported(row.get("route") or "")
        if (arm not in ARMS and not (external and arm == "imported")) or row["step"] != str(i):
            raise ValueError("invalid action or step in Liberty training data")
        reward = float(row["reward"] or "nan")
        if not -1.0 <= reward <= 1.0:
            raise ValueError("expected finite normalized rewards in [-1,1]")
        if not external:
            rewards[arm].append(reward)
    if observed != report.get("executed"):
        raise ValueError("training budget and observation count differ")
    if len(rewards) < 2:
        raise ValueError("the training run must explore at least two actions")
    means = {arm: fmean(group) for arm, group in rewards.items()}
    center = fmean(means.values())
    # Bound the influence of near-ties and sparsely explored actions.
    scale = math.sqrt(0.05**2 + fmean((v - center)**2 for v in means.values()))
    bias = {}
    for arm, value in means.items():
        n = len(rewards[arm])
        bias[arm] = math.tanh((value - center) / scale) * n / (n + 1)
    return identity, bias


def _pool(groups):
    """Unobserved arms retain the neutral initial estimate."""
    return {arm: fmean(g.get(arm, 0.0) for g in groups) for arm in ARMS}


def train(out, runs):
    """Write a single self-contained policy from validated engine directories."""
    out = Path(out)
    if out.exists() or out.is_symlink():
        raise FileExistsError(f"output already exists: {out}")
    unique = {}
    for run in runs:
        key, bias = _run(Path(run))
        if key in unique:
            raise ValueError("duplicate technology, input and period in training data")
        unique[key] = bias
    designs = {design for _, design, _ in unique}
    libraries = {lib for lib, _, _ in unique}
    if len(designs) < 2 and len(libraries) < 2:
        raise ValueError("provide at least two distinct input graphs or technologies")
    groups = defaultdict(lambda: defaultdict(list))
    for (lib, design, _), bias in sorted(unique.items()):
        groups[lib][design].append(bias)
    weights = _pool([_pool([_pool(runs) for runs in lib.values()]) for lib in groups.values()])
    body = dict(schema=_SCHEMA, weights=weights, designs=len(designs),
                technologies=len(libraries), runs=len(unique))
    data = _canonical(dict(body, checksum=_checksum(body))) + b"\n"
    out.mkdir(parents=True, exist_ok=False)
    with (out / "policy.json").open("xb") as dst:
        dst.write(data)
    return weights


def digest(out):
    return _hash_file(Path(out) / "policy.json")


def load(out, expected=None):
    raw = (Path(out) / "policy.json").read_bytes()
    if expected is not None and sha256(raw).hexdigest() != expected:
        raise ValueError("model has changed")
    body = json.loads(raw)
    if not isinstance(body, dict) or body.get("schema") != _SCHEMA:
        raise ValueError("unsupported transfer policy")
    expected = body.pop("checksum", None)
    if _checksum(body) != expected:
        raise ValueError("transfer policy checksum mismatch")
    weights = body.get("weights")
    if (not isinstance(weights, dict) or set(weights) != set(ARMS)
            or any(type(v) not in (int, float) or not -1 <= v <= 1 for v in weights.values())):
        raise ValueError("invalid transfer policy weights")
    return weights


def policy(out, arms, expected=None):
    """One pseudo-observation per action in the native scheduler's order."""
    arms = tuple(arms)
    if any(arm not in ARMS for arm in arms):
        raise ValueError("unknown Liberty search arm")
    weights = load(out, expected) if out is not None else {}
    return [weights.get(arm, 0.0) for arm in arms]
