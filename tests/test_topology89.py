"""Small proof and independence checks for hierarchical mapper competition."""

from copy import deepcopy
from unittest import TestCase
from test_topology86 import example, emit, audit_module
import topology89 as t


def record(idx, a, b):
    return dict(old=[[idx, "gate", [a], b]], roots=[b])


class Core89(TestCase):
    def test_disjoint_chain(self):
        chain = [record(1, 2, 3), record(2, 3, 4), record(3, 4, 5), record(2, 4, 8)]
        # Alternative #3 shares an old gate with #1, so it does not
        # reinforce #1 even though it reads its output.
        edges = t.neighbors(chain)
        self.assertEqual(edges, [([], [1]), ([0], [2]), ([1], []), ([], [])])
        self.assertEqual(t.neighbors([]), [])

    def test_window_truth(self):
        plan, model, part = example()
        initial = deepcopy(plan)
        for critical in (True, False):
            first = t.restructure(plan, model, 12.0, critical)
            renamed = t.restructure(
                {"candidates": {"renamed": plan["candidates"]["anon"]}}, model, 12.0, critical
            )
            self.assertGreaterEqual(len(first), 3)
            for k, g in first.items():
                self.assertEqual(renamed[k]["renamed"], g["anon"])
                records = g["anon"]["records"]
                self.assertEqual(
                    audit_module("test", part, emit(part, records, model.db), records, model.db),
                    len(records),
                )
                if k.startswith("trim_"):
                    self.assertLessEqual(t.charge(g), 1.0e-6)
        self.assertEqual(initial, plan)

    def test_round_robin(self):
        plan, model, part = example()
        # Toy equivalent closures with different modules and no benchmark ID.
        plan = {
            "candidates": {
                "mod" + str(i): dict(p, repetitions=i + 1)
                for i in range(8)
                for p in plan["candidates"].values()
            }
        }
        lib = {k: t.prior.propose(plan, model, {}, k, 12.0) for k in t.prior.POLICIES}
        vec = [t.graph.features(g, 0.0, 12.0) for g in lib.values()]
        reg = t.graph.fit(vec, [[0.8 + i, 0.0, 0.02 * i] for i in range(4)])
        reg.update(
            critical=0.0,
            period=12.0,
            winner="joint_slack",
            baseline=[1.0, 0.0, -1.0],
            shrink=[1.0, 1.0, 1.0],
            jackknife=[reg["coefficients"]] * 2,
        )
        for variant in ("full", "no_critical", "no_compete"):
            original = deepcopy(lib)
            tests = list(t.compete(plan, model, lib, reg, variant))
            seen = {t.base.key_of(g) for g in lib.values()}
            self.assertTrue(0 < len(tests) <= len(t.SLOTS))
            new = t.restructure(plan, model, 12.0, variant != "no_critical")
            for j, g, info in tests:
                self.assertNotIn(t.base.key_of(g), seen)
                seen.add(t.base.key_of(g))
                self.assertAlmostEqual(t.charge(g), info["delta_um2"])
                self.assertLessEqual(info["delta_um2"], info["limit_um2"] + 1.0e-5)
                self.assertEqual(info["inherited_modules"] + info["novel_modules"], len(g))
                for m, section in g.items():
                    if variant == "no_compete":
                        self.assertIn(section, [v[m] for v in new.values() if m in v])
                    rs = section["records"]
                    self.assertEqual(
                        audit_module("test", part, emit(part, rs, model.db), rs, model.db), len(rs)
                    )
            self.assertEqual(original, lib)

    def test_no_edits(self):
        _, model, _ = example()
        self.assertEqual(t.restructure({"candidates": {}}, model, 10.0), {})
