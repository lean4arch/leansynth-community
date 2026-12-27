"""Private proposal state for optional RTL candidates and protected search slots.

A protected evaluation can use one otherwise vacant child position. It must
not change the controller's parent indices, observation history or reward.
The original and supplemental children are merged at the selection barrier.
"""
import subprocess
from theorem_flow import Portfolio, digest, _prices


def structures(text, top, effort):
    """Match only by RTL semantics. No cell or design names are consulted."""
    from wordstruct17 import rewrite_candidates
    from bitgroup17 import rewrite_candidates as group
    items = rewrite_candidates(text, top, effort=effort)
    if not items:
        items = group(text, top, effort=effort)
    return items[:3]


def score_prediction(pred):
    # Keep frontier improvements even when the selected target is closed.
    merit = max(pred["gain"], .75 * pred["front_gain"])
    return merit + .10 * (1. - pred["confidence"])


def scheduled(step, total, effort):
    if total <= 32:
        return step == total
    return step >= min(total, 33 if effort == "aggressive" else 35)


class GuidedPortfolio(Portfolio):
    def __init__(self, design, cfg, raw, period):
        super().__init__(design, cfg, raw, period)
        self.protect = self.disable not in ("budget", "compete")
        self.structure = []
        self.predictions = []
        self.predictor = None
        self.held = {}
        self.next_step = 0
        self.max_actions = 2 if self.mode == "auto" else 4
        self.terminal = False
        self.total = cfg["steps"]
        self.history = {}

    def _word(self):
        super()._word()
        if (self.disable == "word" or not self.rtl or not self.rtl.is_file()):
            return
        from analysis90 import _verilog
        from proof_sweep import verify_detailed
        from cli import FRONTEND
        if not FRONTEND.is_file():
            return
        text = self.rtl.read_text(encoding="utf8")
        known = {digest(self.src)}
        for i, plan in enumerate(structures(text, self.top, self.mode)):
            label = "rtl" + str(i)
            record = dict(label=label, kind=plan["kind"], evidence=plan["evidence"],
                          source_sha256=digest(self.rtl), status="rejected")
            self.structure.append(record)
            folder = self.root / label
            folder.mkdir()
            rewrite = folder / "candidate.sv"
            rewrite.write_bytes(plan["text"].encode("utf8"))
            record["rewritten_sha256"] = digest(rewrite)
            try:
                job = subprocess.run([FRONTEND, "native-asic", rewrite, "--top", self.top,
                                      "--out-dir", folder / "native", "--nand-only"],
                                     capture_output=True, timeout=90)
            except subprocess.TimeoutExpired:
                record["reason"] = "frontend timeout"
                continue
            image = folder / "native/reference_nand.v"
            if job.returncode or not image.is_file():
                record["reason"] = "frontend rejected"
                continue
            record["image_sha256"] = digest(image)
            if record["image_sha256"] in known:
                record["reason"] = "duplicate"
                continue
            gold, candidate = _verilog(self.src, False), _verilog(image, False)
            if ((gold.name, gold.ports, gold.interface) !=
                    (candidate.name, candidate.ports, candidate.interface)):
                record["reason"] = "interface mismatch"
                continue
            proof = verify_detailed(gold, candidate, timeout=60)
            record["proof"] = proof
            if proof["status"] != "pass":
                record["reason"] = "unproved"
                continue
            known.add(record["image_sha256"])
            record["status"] = "pass"
            self.pending.append((label, image, len(plan["evidence"])))

    def _select(self, search, step):
        if self.terminal or step < self.next_step or len(self.actions) >= self.max_actions:
            return None
        if not self.prepared:
            weights = _prices(search.cfg["constraints"])
            self.prepare(weights)
            if self.pending and self.disable != "predict":
                from gain18 import Predictor
                self.predictor = Predictor(self.src, weights, search, exact=self.disable != "exact",
                                           stratified=self.disable != "calibrate", state=self.history)
        if not self.pending:
            return None
        if self.predictor is None or self.disable == "compete":
            return self.pending.pop(0), None
        forecasts = []
        for index, (name, image, _) in enumerate(self.pending):
            kind = next((r["kind"] for r in self.structure if r["label"] == name), name)
            if name == "word":
                kind = "word/" + "/".join(sorted({r["name"] for r in self.word["edits"]}))
            p = self.predictor.predict(image, kind)
            entry = dict(step=step, label=name, image_sha256=digest(image),
                         forecast=p, priority=score_prediction(p), selected=False)
            self.predictions.append(entry)
            forecasts.append((entry["priority"], -index, entry))
        margin, neg_index, entry = max(forecasts)
        # No new image has yet been measured on the first call. Take one
        # calibration sample before allowing a cold model to prune all images.
        explore = not self.actions
        # A matched modular contraction has an explicit Lean derivation and
        # a freshly checked miter. Give it a first sample if the model abstains.
        if not self.actions and self.pending[0][0] == "word" and margin <= 0.:
            margin, neg_index, entry = forecasts[0]
            explore = True
        if margin <= 0. and not explore:
            self.notes.append(dict(step=step, reason="inside predicted frontier", margin=margin))
            self.terminal = True
            return None
        entry["selected"] = True
        entry["calibration_sample"] = explore
        return self.pending.pop(-neg_index), entry["forecast"]

    def _prepare_offer(self, search, step, displaced):
        chosen = self._select(search, step)
        if not chosen:
            return None
        (label, image, cuts), self.forecast = chosen
        self.current = label, image, cuts, step, displaced
        self.next_step = step + (3 if self.mode == "aggressive" else 5)
        return "theorem_" + label

    def offer(self, search, front, incumbent, step, prefix, count):
        # Single ablation: return to the previous replacement schedule.
        if self.protect:
            return None
        interval = 4 if self.mode == "aggressive" else 8
        if (step-prefix) % interval != min(3, count-prefix-1) and incumbent:
            return None
        if self.actions and self.disable != "compete" and incumbent:
            last = self.actions[-1]
            r = search.schedule_log[last["step"]-1]
            if not last["admitted"] or (r["reward"] <= 0 and self.mode == "auto"):
                return None
        arm = self._prepare_offer(search, step+1, incumbent[1] if incumbent else None)
        if arm:
            from search89 import rank
            return min(front or search.log, key=rank), arm
        return None

    def apply(self, search, q, arm):
        result = super().apply(search, q, arm)
        record = self.actions[-1]
        row = search.log[-1] if record["admitted"] else None
        if self.forecast is not None:
            self.predictor.observe(self.forecast, row)
            record["forecast"] = self.forecast
        if row:
            record.update(drc=int(row["drc"]), hold=float(row["hold"]))
        return result

    def spare(self, search, row, count):
        """Consume a vacant slot now. Isolate results until V89 has finished."""
        step = int(row["step"])
        if (not self.protect or len(search.grid) != 1 or not scheduled(step, count, self.mode)
                or int(row["added"]) >= 3 or step in self.held):
            return
        arm = self._prepare_offer(search, step, None)
        if not arm:
            return
        from search89 import rank
        parent = min(search.log, key=rank)
        before = len(search.log)
        self.apply(search, parent, arm)
        search.tried.discard((arm, parent["sha256"]))
        act = self.actions[-1]
        extra = None
        if act["admitted"]:
            if len(search.log) != before + 1:
                raise ValueError("invalid supplemental child count")
            extra = search.log.pop()
            search.cache.pop(extra["sha256"])
        if len(search.log) != before:
            raise ValueError("supplement changed the native population")
        act.update(slot=int(row["added"])+1, native_arm=row["arm"], native_parent=row["parent"])
        self.held[step] = (extra, act)

    def commit(self, search, initial):
        from search89 import rank
        trace = search.schedule_log
        if self.total == 32 and len(trace) == self.total:
            self.spare(search, trace[-1], self.total)
        self.stats["native_slots"] = sum(int(r["added"]) for r in trace)
        self.stats["vacant_slots"] = len(trace)*3 - self.stats["native_slots"]
        self.stats["protected_steps"] = len(trace)
        if len(search.log) != initial+self.stats["native_slots"]:
            raise ValueError("unaccounted native evaluation")
        self.native_winner = min(search.log, key=rank)["sha256"]
        if not self.held:
            return
        # Preserve the exact original decision order and the checkpoint slices.
        native = search.log
        merged = native[:initial]
        pos = initial
        for step, r in enumerate(trace, 1):
            end = pos+int(r["added"])
            batch = native[pos:end]
            pos = end
            r.update(native_added=r["added"], native_children=r["children"],
                     theorem_arm="", theorem_parent="", theorem_added=0)
            if step in self.held:
                child, act = self.held[step]
                r.update(theorem_arm=act["arm"], theorem_parent=act["parent"])
                if child:
                    batch.append(child)
                    search.cache.setdefault(child["sha256"], child)
                    r.update(added=int(r["added"])+1, theorem_added=1,
                             children=len({a["sha256"] for a in batch}))
                if int(r["native_added"]) >= 3 or int(r["added"]) > 3:
                    raise ValueError("supplemental slot exceeded decision cap")
            merged.extend(batch)
        if pos != len(native) or len(merged) != initial+sum(int(r["added"]) for r in trace):
            raise ValueError("invalid protected trace")
        search.log[:] = merged

    def report(self, schedule, choice):
        result = super().report(schedule, choice)
        result.update(schema=2, protected=self.protect, top=self.top, calibration=self.history,
                      native_winner=getattr(self, "native_winner", None),
                      structures=self.structure, predictions=self.predictions)
        result["stats"].update(
            word_proposals=len(self.structure),
            word_proved=sum(p["status"] == "pass" for p in self.structure),
            word_mapped=sum(a["arm"].startswith("theorem_rtl") for a in self.actions),
            predictions=len(self.predictions),
            predicted_attempts=sum(p["selected"] for p in self.predictions),
            native_preserved=int(self.protect),
        )
        return result
