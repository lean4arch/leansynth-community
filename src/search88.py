"""Uniform 32-action search with a protected checkpoint at action 20.
Controls extend the original V86 and V87 policies without touching their sources.
"""

import search86 as v86
import search87 as v87
from search87 import old, sha, load, write, rank, prior

VARIANTS = (
    "full",
    "no_path",
    "no_reward",
    "no_map_cal",
    "no_mapping",
    "no_calibration",
    "transfer",
    "v86_long",
    "v87_long",
)
CONTROLS = VARIANTS[-2:]
PREFIX = old.STEPS
BUDGET = PREFIX + 12


def families(variant):
    assert variant in VARIANTS
    return prior.families("full")


def protected_steps(rows, grid, offset, variant, count):
    """When timing closure is still needed even at the loosest deadline,
    give native timing repair priority, retaining one complete learned block.
    Only the newly presented design and its SDC are inspected.
    """
    if variant == "no_path" or count <= PREFIX:
        return PREFIX
    if any(v87.eligible(q) and q["worst"] <= max(grid) - offset for q in rows):
        return PREFIX
    return max(PREFIX, count - 4)


class Search(v87.Search):
    def run(self, variant, roots, tags, count):
        assert variant in VARIANTS
        self.variant = "full"
        if variant in CONTROLS:
            # Identical V86 operations and parameters; use V87's extended cache key.
            policy = v86 if variant == "v86_long" else v87
            policy.Search.run(self, "full", roots, tags, count)
        else:
            from policy88 import extend

            init = len(self.log)
            policy = v87 if variant == "no_path" else v86
            protected = protected_steps(self.log, self.grid, self.offset, variant, count)
            native = {"no_sharing": "no_share", "no_recovery": "no_reclaim"}.get(
                getattr(self, "ablation", None), "full")
            policy.Search.run(self, native, roots, tags, protected)
            # The native queue may run out of distinct (action, parent) pairs.
            # A nonempty trace still has a reference for learned continuation.
            assert len(self.schedule_log) <= protected
            self.variant = variant
            if self.schedule_log:
                extend(self, variant, init, count)
        keys = {k: "" for row in self.schedule_log for k in row}
        self.schedule_log = [{**keys, **r} for r in self.schedule_log]
        assert len(self.schedule_log) <= count and all(
            int(q["added"]) <= 3 for q in self.schedule_log
        )
        assert len(set((q["arm"], q["parent"]) for q in self.schedule_log)) == len(
            self.schedule_log
        )
