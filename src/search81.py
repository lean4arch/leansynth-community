"""Adaptive, reference-independent search over compatible standard-cell images.
A timing cache is private to a design and its
SDC. Reports, external equivalence checks, and competing tools are never read.
"""

from pathlib import Path as P
import csv
import hashlib
import json
import shutil
from functools import lru_cache
from map80 import prepare, rank, pareto, score, write, GRID
from semantic80 import Skip
from resub80 import resub
from drive79 import holdfix
from size75 import size
import polish80

STAGES = (("phasecut81", 8), ("recover", 8), ("refit", 5), ("phasecut81", 6))


def sha(f):
    return hashlib.sha256(P(f).read_bytes()).hexdigest()


def parse(rows):
    for r in rows:
        for k in (
            "area",
            "slack",
            *(key for c in polish80.CORNERS for key in (c, c + "_hold")),
            "worst",
            "hold",
            "period",
        ):
            r[k] = float(r[k])
        r["drc"] = int(r["drc"])
        if r["period"].is_integer():
            r["period"] = int(r["period"])
        yield r


def load(f):
    with P(f).open() as h:
        return list(parse(csv.DictReader(h)))


def additions(base):
    for meta in sorted(base.glob("*/*/done.json")):
        n = meta.parent
        yield n.name + "_" + n.parent.name, n / "net.v"


def stats(seed):
    return {k: seed[k] for k in ("area", "hold", "drc", "worst", "mode", "sha256", "path")}


class Search:
    def __init__(self, d, suite, name, top, grid, sdc):
        self.root = P(d)
        self.suite = suite
        self.name = name
        self.top = top
        self.grid = grid
        self.cfg = prepare(self.root, sdc, grid[0])
        v = self.cfg["constraints"]
        self.offset = sum(v[k] for k in ("in_max", "out_max", "setup"))
        self.load = v["load"]
        self.cache = {}
        self.log = []
        self.meta = []
        self.tried = set()
        self.fingerprint = sha(self.root / "timing/timing.params")
        from techcontext import active
        if active is not None:
            self.fingerprint = hashlib.sha256(
                (self.fingerprint + active.fingerprint).encode()).hexdigest()

    def candidate(self, mode, net, periods=None, prev=None):
        net = P(net)
        if net.is_absolute() and net.is_relative_to(P.cwd()):
            net = net.relative_to(P.cwd())
        h = sha(net)
        if prev:
            assert h == prev["sha256"]
        if h not in self.cache:
            d = self.root / "scored" / h
            d.mkdir(exist_ok=True, parents=True)
            cache = d / "score.json"
            if prev:
                r = prev
            elif cache.exists():
                rec = json.loads(cache.read_text())
                assert rec["fingerprint"] == self.fingerprint and rec["values"]["sha256"] == h
                r = rec["values"]
            else:
                r = score(d, self.top, self.name, "score", net, self.root / "timing", self.cfg)
                assert h == r["sha256"]
                cache.write_text(json.dumps(dict(fingerprint=self.fingerprint, values=r)))
            self.cache[h] = r
        r = self.cache[h]
        for p in periods or self.grid:
            self.log.append(
                dict(
                    suite=self.suite,
                    name=self.name,
                    period=p,
                    mode=mode,
                    path=str(net),
                    slack=round(p - self.offset - r["worst"], 6),
                    **{
                        k: r[k]
                        for k in (
                            "sha256",
                            "area",
                            *(key for c in polish80.CORNERS for key in (c, c + "_hold")),
                            "worst",
                            "hold",
                            "drc",
                        )
                    },
                )
            )
        return self.log[-1]

    def add(self, mode, path):
        if self.candidate(mode, path)["hold"] < 0:
            txt, pads = holdfix(path.read_text())
            if pads:
                z = self.root / "padded" / mode
                z.mkdir(exist_ok=True, parents=True)
                (z / "orig.v").write_text(txt)
                size(z / "orig.v", z / "net.v", self.load)
                self.candidate(mode + "Pad", z / "net.v")

    def seeds(self, count, near=False):
        # Include extremes, the lowest area legal choice at each deadline,
        # then the largest uncovered rectangles and a diverse near-front.
        ordered = pareto(self.log)
        if not ordered:
            return [min(self.log, key=rank)] if count > 0 else []
        queue = [ordered[0], ordered[-1]]
        for t in self.grid:
            queue.append(min((r for r in self.log if r["period"] == t), key=rank))
        idx = range(1, len(ordered) - 1)
        queue.extend(
            ordered[i]
            for i in sorted(
                idx,
                key=lambda k: -(ordered[k + 1]["area"] - ordered[k]["area"])
                * (ordered[k - 1]["worst"] - ordered[k]["worst"]),
            )
        )
        if near:
            seen = set()
            for r in sorted(self.log, key=rank):
                family = r["mode"].split("_")[0].rstrip("0123456789")
                if (
                    family not in seen
                    and not r["drc"]
                    and r["hold"] >= 0
                    and r["area"] <= 1.22 * ordered[0]["area"]
                ):
                    seen.add(family)
                    queue.append(r)
        return list({r["sha256"]: r for r in queue}.values())[:count]

    def improve(self, phase, effort):
        seeds = self.seeds(effort, True)
        for i, r in enumerate(seeds):
            key = phase, r["sha256"]
            if key in self.tried:
                continue
            self.tried.add(key)
            net = P(r["path"])
            base = self.root / "jobs" / phase / r["sha256"]
            base.mkdir(parents=True, exist_ok=True)
            m = base / "completion.json"
            if not m.is_file():
                results = {}
                if phase == "recover":
                    rec = resub(net, base, self.load)
                    if rec["changes"]:
                        results["Re"] = str(base / "net.v")
                elif phase == "refit":
                    for f in ("timing.params", "constraints.json", "applied.sdc", "args77"):
                        shutil.copyfile(self.root / "timing" / f, base / f)
                    shutil.copyfile(net, base / "in.v")
                    outs = polish80.run(base / "in.v", base, self.load)
                    results = {o.name: str(o / "net.v") for o in outs}
                    rec = {"count": len(outs)}
                else:
                    import importlib

                    try:
                        rec = importlib.import_module(phase).run(net, base, self.load)
                    except Skip as e:
                        rec = {}
                        (base / "skipped").write_text(str(e))
                    results = {k: str(base / k / "net.v") for k in rec}
                m.write_text(json.dumps(dict(seed=stats(r), meta=rec, outputs=results)))
            info = json.loads(m.read_text())
            assert info["seed"]["sha256"] == sha(net)
            for k, q in info["outputs"].items():
                result = self.candidate(k + "_" + phase + "_" + r["sha256"][:12], P(q))
                self.meta.append(dict(parent=stats(r), child=stats(result), stage=phase))

    def finish(self):
        best = []
        for p in self.grid:
            r = min((x for x in self.log if x["period"] == p), key=rank)
            target = self.root / ("p%g" % p) if len(self.grid) > 1 else self.root
            target.mkdir(exist_ok=True)
            shutil.copyfile(r["path"], target / "mapped.v")
            assert sha(target / "mapped.v") == r["sha256"]
            (target / "choice.json").write_text(json.dumps(r, indent=2))
            best.append(r)
        front = pareto(self.log)
        (self.root / "lineage.json").write_text(json.dumps(self.meta))
        for k, rows in zip(("points", "choices", "front"), (self.log, best, front)):
            if rows:
                write(self.root / (k + ".csv"), rows)
        return self.log, best, front
