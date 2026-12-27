"""Checks for shipped proof output. Re-elaboration is an explicit developer step."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("compile_rules", ROOT / "tools/compile_rules.py")
compiler = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(compiler)


class RuleCompilerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = compiler.check_offline()

    def test_domains_and_orientation(self):
        boolean = {r["name"]: r for r in self.data["rules"]}
        self.assertTrue({"nand_swap", "or_swap", "xor_swap", "and_swap", "nand_xor",
                         "and_factor", "mux_ite", "nand_tree_mux"} <= boolean.keys())
        word = {r["name"]: r for r in self.data["word_rules"]}
        self.assertEqual(word["mul_sub"]["direction"], "reverse")
        self.assertEqual(word["mul_sub"]["rhs"], ["mul", "a", ["sub", "b", "c"]])
        self.assertEqual(word["mul_sub"]["theorem"], "LeanSynth.Rewrites.Modular.mul_sub")

    def test_corrupt_translation(self):
        for domain in compiler.DOMAINS:
            with self.subTest(domain=domain):
                bad = deepcopy(self.data[domain][0])
                bad["rhs"] = "d" if domain == "word_rules" else ["and", "a", "a"]
                with self.assertRaises(ValueError):
                    compiler.validate(bad, domain)

    def test_counterexample(self):
        nand = next(r for r in self.data["rules"] if r["name"] == "nand_not")
        with self.assertRaisesRegex(ValueError, "counterexample"):
            compiler.validate(dict(nand, rhs="a"), "rules")
        with self.assertRaisesRegex(ValueError, "counterexample"):
            add_sub = next(r for r in self.data["word_rules"] if r["name"] == "add_sub_cancel")
            compiler.validate(dict(add_sub, rhs="b"), "word_rules")

    def test_bad_digest_and_order(self):
        with TemporaryDirectory() as temp:
            path = Path(temp) / "rules.json"
            for change in ({"payload_sha256": "0" * 64}, {"source_sha256": "0" * 64},
                           {"rules": self.data["rules"][::-1]}):
                path.write_text(json.dumps({**self.data, **change}), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "digest"):
                    compiler.check_offline(path)

    def test_misbound_name(self):
        rule = dict(self.data["rules"][0], theorem="Other.proof")
        with self.assertRaisesRegex(ValueError, "provenance"):
            compiler.validate(rule, "rules")
