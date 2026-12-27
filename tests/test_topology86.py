"""Structural, proof and cache regressions for the V86 core policies."""

from copy import deepcopy
from tempfile import TemporaryDirectory
from unittest import TestCase
import topology86 as top
from test_topology82 import Gate, cone, materialize, audit_module, emit


def example():
    gates = []
    for b in range(3):
        gates.extend(
            Gate(
                10 * b + i,
                "mux",
                (10 * b + 2 if i == 0 else 10 * b + i + 49, 10 * b + i + 3, 81 + i),
                10 * b + 50 + i,
            )
            for i in range(6)
        )
    gates.extend([Gate(36, "pair", (2, 3), 91), Gate(37, "neg", (91,), 92)])
    w, part = cone(gates)
    nodes, wire = w.maxid + 1, w.high + 1
    rows = []
    for c in [w.priority(gates[i]) for i in (5, 11, 17)] + [w.absorb(gates[-1])]:
        r, nodes, wire = materialize(c, w.db, nodes, wire)
        rows.append(r)
    return {"candidates": {"anon": dict(records=rows, repetitions=7)}}, w.m, part


class Core86(TestCase):
    def test_proofs_and_renaming(self):
        plan, model, part = example()
        original = deepcopy(plan)
        renamed = {"candidates": {"other": plan["candidates"]["anon"]}}
        for name in top.POLICIES:
            x = top.propose(plan, model, {}, name, 20)["anon"]
            self.assertEqual(x, top.propose(renamed, model, {}, name, 20)["other"])
            self.assertEqual(x["repetitions"], 7)
            edits = x["records"]
            self.assertEqual(
                audit_module("test", part, emit(part, edits, model.db), edits, model.db), len(edits)
            )
            if name == "area_reclaim":
                self.assertTrue(all(r["area_um2"] <= 0 for r in edits))
            else:
                self.assertEqual(sum(len(r.get("shared", [])) for r in edits), 2)
                self.assertEqual(sorted(map(len, top.bundles(edits))), [1, 3])
        self.assertEqual(plan, original)

    def test_closed_target_keeps_only_affordable_groups(self):
        plan, model, _ = example()
        for r in plan["candidates"]["anon"]["records"]:
            r["slack"] = 0.3
        for name in ("joint_reclaim", "joint_slack"):
            out = top.propose(plan, model, {}, name, 8)
            self.assertEqual([r["kind"] for r in out["anon"]["records"]], ["absorb"])
        group = top.propose(plan, model, {}, "share_rebalance", 8)["anon"]["records"]
        with self.assertRaises(ValueError):
            top.bundles(group[1:])
