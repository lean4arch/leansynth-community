"""Graph binding, composition and artifact integrity at the NAND boundary."""
import copy
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from replay_theorem import replay_file
from theorem_flow import Portfolio, aig, _rebuild, lower
from analysis90 import _nand, _verilog


class ProofIntegration(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = TemporaryDirectory()
        cls.raw = Path(cls.folder.name)
        cls.design = ROOT / "examples/adder2"
        cls.src = cls.design / "nand.txt"
        cfg = dict(nand=cls.src.name, theorem="auto", top="top")
        q = Portfolio(cls.design, cfg, cls.raw, 16)
        q.prepare({})
        cls.record = json.loads(json.dumps(q.report([], dict(sha256="0"*64, mode="test"))))

    @classmethod
    def tearDownClass(cls):
        cls.folder.cleanup()

    def test_cut_replay_and_full_design(self):
        report = self.record
        self.assertGreater(replay_file(self.src, report), 0)
        gold = _nand(self.src)
        assignments = 1 << len(gold.inputs)
        mask = (1 << assignments) - 1
        columns = {x: sum(1 << i for i in range(assignments) if i & (1 << j))
                   for j, x in enumerate(gold.inputs)}
        self.assertGreater(report["stats"]["distinct_images"], 0)
        for item in report["windows"]:
            if item["status"] == "available":
                model = _verilog(self.raw / "theorem" / (item["goal"] + ".v"), False)
                self.assertEqual(gold.simulate(columns, mask), model.simulate(columns, mask))

    def test_reject_bad_binding(self):
        for field in ("phase", "source", "node"):
            bad = copy.deepcopy(self.record)
            entry = bad["windows"][0]["cuts"][0]
            entry[field] = {"phase": 1-entry["phase"], "source": "0", "node": -3}[field]
            with self.assertRaises(ValueError):
                replay_file(self.src, bad)

    def test_reject_artifact_substitution(self):
        bad = copy.deepcopy(self.record)
        bad["windows"][0]["shape"] = "0"*64
        with self.assertRaises(ValueError):
            replay_file(self.src, bad)
        bad = copy.deepcopy(self.record)
        bad["actions"] = [{"arm": "theorem_delay", "image": "0"*64}]
        with self.assertRaises(ValueError):
            replay_file(self.src, bad)

    def test_reject_cycle(self):
        _, _, g, outputs = aig.read(self.src)
        root = next(i for i, gate in enumerate(g.nodes) if gate)
        with self.assertRaises(ValueError):
            _rebuild(g, outputs, {root: dict(leaves=[2*root], target="x0", phase=0)})

    def test_all_operators(self):
        g = aig.Graph()
        a, b, c = [g.pi() for _ in range(3)]
        funcs = {"xor": lambda x, y: x ^ y, "and": lambda x, y: x & y,
                 "or": lambda x, y: x | y, "nand": lambda x, y: 1 ^ (x & y),
                 "not": lambda x: x ^ 1, "mux": lambda s, t, f: t if s else f}
        for op, fun in funcs.items():
            n = fun.__code__.co_argcount
            term = (op, *(f"x{i}" for i in range(n)))
            root = lower(g, term, [a, b, c])
            for i in range(8):
                values = [0, i & 1, i >> 1 & 1, i >> 2 & 1]
                def bit(lit):
                    return values[lit // 2] ^ (lit & 1)
                for l, r in g.nodes[4:]:
                    values.append(bit(l) & bit(r))
                self.assertEqual(bit(root), fun(*values[1:1+n]))
