"""Proof-bearing Boolean saturation, online feedback and six toggles."""

import copy
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from . import theorem_graph as g
else:
    import theorem_graph as g


X, Y, Z = "x0", "x1", "x2"
MUX = ("nand", ("nand", X, Y), ("nand", ("nand", X, X), Z))
CHOICE = ("mux", X, Y, Z)
WEIGHTS = {"mux": (0.7, 3.5), "not": (0.6, 0.6), "and": (0.9, 0.9), "or": (1, 1)}


class TheoremGraph(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = g.load_rules()

    def check(self, engine, t):
        out = engine.search(t, weights=WEIGHTS)
        for r in out:
            proof = json.loads(json.dumps(r["certificate"]))
            self.assertTrue(g.replay(t, r["expr"], proof, self.rules))
        return out

    def test_replay_congruence(self):
        engine = g.GraphSearch(self.rules)
        src = ("xor", MUX, "1")
        r = self.check(engine, src)[0]
        self.assertEqual(r["expr"], ("not", CHOICE))
        proof = r["certificate"]
        self.assertTrue(any(s[0] == "@congr" for s in proof["steps"]))
        self.assertFalse(g.replay(src, CHOICE, proof, self.rules))
        self.assertFalse(g.replay(CHOICE, r["expr"], proof, self.rules))
        for key, value in [("target", -1), ("steps", []), ("logic", "unknown")]:
            self.assertFalse(g.replay(src, r["expr"], {**proof, key: value}, self.rules))
        for name in ("unknown_rule", "@congr"):
            altered = copy.deepcopy(proof)
            altered["steps"][0][0] = name
            self.assertFalse(g.replay(src, r["expr"], altered, self.rules))

    def test_ill_formed_input(self):
        for src in [("not", "x6"), ("mux", X, Y), ("unsupported", X), []]:
            with self.assertRaises(ValueError):
                g.GraphSearch(self.rules).search(src)
        with self.assertRaises(ValueError):
            g.GraphSearch(self.rules).search(MUX, {"not": (0, float("nan"))})
        with self.assertRaises(ValueError):
            g.GraphSearch(self.rules, disable="bad")

    def test_reject_invalid_rules(self):
        for rhs in ("a", "c", ["and", "a", "b"]):
            with self.assertRaises(ValueError):
                g.GraphSearch([dict(name="wrong", lhs=["nand", "a", "b"], rhs=rhs)])
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "rules.json"
            path.write_text(json.dumps(dict(rules=[], word_rules=[], payload_sha256="0")))
            with self.assertRaisesRegex(ValueError, "payload"):
                g.load_rules(path)

    def test_no_compiler(self):
        self.assertEqual(self.check(g.GraphSearch(self.rules), MUX)[0]["expr"], CHOICE)
        basic = self.check(g.GraphSearch(self.rules, disable="compiler"), MUX)
        self.assertNotIn(CHOICE, [r["expr"] for r in basic])
        self.assertTrue(basic[0]["certificate"]["basic"])

    def test_commutation_enables_matches_but_is_not_an_output(self):
        machine = g.GraphSearch(self.rules)
        self.assertEqual(machine.search(("nand", X, Y)), [])
        src = ("nand", ("nand", X, Y), ("nand", Z, ("nand", X, X)))
        self.assertIn(CHOICE, [r["expr"] for r in self.check(machine, src)])
        factored = ("nand", ("nand", X, Y), ("nand", X, Z))
        out = machine.search(factored)
        self.assertIn(("and", X, ("or", Y, Z)), [r["expr"] for r in out])

    def test_no_saturation(self):
        src = ("xor", MUX, "1")
        machine = g.GraphSearch(self.rules, disable="egraph")
        self.assertNotIn(("not", CHOICE), [r["expr"] for r in self.check(machine, src)])
        self.assertEqual(machine.stats["rounds"], 1)

    def test_pareto_extract(self):
        frontier = self.check(g.GraphSearch(self.rules), MUX)
        self.assertGreaterEqual(len(frontier), 2)
        for l, r in zip(frontier, frontier[1:]):
            self.assertLess(l["area"], r["area"])
            self.assertGreater(l["depth"], r["depth"])
        cheap = self.check(g.GraphSearch(self.rules, disable="extract"), MUX)
        self.assertEqual(len(cheap), 1)
        self.assertEqual(cheap[0]["expr"], CHOICE)

    def test_repeated_gate_cost(self):
        net = ("nand", X, Y)
        a, d, nodes, size = g._Cost(None)(("xor", net, net))
        self.assertEqual((a, d, len(nodes), size), (5, 4, 2, 3))

    def test_model_and_proof_cache(self):
        for disabled in ("none", "learn", "reuse"):
            machine = g.GraphSearch(self.rules, disable=disabled)
            for _ in range(3):
                self.check(machine, MUX)
            self.assertEqual(machine.stats["updates"] == 0, disabled == "learn")
            self.assertEqual(machine.stats["ranked"] == 0, disabled == "learn")
            self.assertEqual(machine.stats["proof_hits"] == 0, disabled == "reuse")
            self.assertEqual(machine.stats["counterexample_hits"] == 0, disabled == "reuse")
            trained = any(any(w) for w, _ in machine.model.models.values())
            self.assertEqual(trained, disabled != "learn")

    def test_projections(self):
        # No rules. The child X is provably equal to the root by absorption.
        engine = g.GraphSearch([])
        src = ("and", X, ("or", X, Y))
        r = self.check(engine, src)[0]
        self.assertEqual(r["expr"], X)
        self.assertEqual(r["certificate"]["steps"][0][0], "@cec")
        wrong = copy.deepcopy(r["certificate"])
        wrong["target"] = wrong["nodes"].index(Y)
        wrong["steps"][0][2] = wrong["target"]
        self.assertFalse(g.replay(src, Y, wrong, []))

    def test_random_cuts_replay(self):
        rng = random.Random(109)
        cuts = []
        for _ in range(16):
            nodes = list(g.TABLES)
            for _ in range(12):
                v = rng.choice(nodes)
                nodes.append(("nand", v, v if rng.randrange(2) else rng.choice(nodes)))
            cuts.append(nodes[-1])
        for disabled in ("none", "compiler", "egraph", "extract", "learn", "reuse", "compete"):
            machine = g.GraphSearch(self.rules, disable=disabled, effort="aggressive")
            for cut in cuts:
                self.check(machine, cut)
            self.assertEqual(machine.stats["windows"], len(cuts))


if __name__ == "__main__":
    unittest.main()
