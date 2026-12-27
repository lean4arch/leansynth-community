"""Scalar cone reconstruction, including negative-polarity associative edges."""
from itertools import product
from pathlib import Path
from random import Random
import json
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from bitgroup17 import rewrite_candidates
from wordstruct17 import Module

NETWORK = """module comb(a,b,c,d,e,f,y,z);
input a,b,c,d,e,f;
output y,z;
wire t,u,v;
assign t = a & ~b;
assign u = c & t;
assign v = u & d;
assign y = v & e;
assign z = (d & e) & (t & f);
endmodule
"""


def eval_bits(module):
    """All 64 valuations packed as one bit-column per signal."""
    values = {}
    for key, kind in module.kind.items():
        if kind=="input":
            index = len(values)
            values[key] = [sum(((i >> index)&1) << i for i in range(64))]

    def run(x):
        if x.op=="id":
            return values[x.text]
        if x.op=="slice":
            return [values[x.value[0]][x.value[1]]]
        if x.op=="cat":
            return [val for t in reversed(x.args) for val in run(t)]
        if x.op=="u~":
            return [((1 << 64)-1) ^ run(x.args[0])[0]]
        a,b = (run(t)[0] for t in x.args)
        return [{"&":a&b,"|":a|b,"^":a^b}[x.op]]

    for name,d in module.drivers.items():
        values[name] = run(d.expr)
    return {k:values[k] for k,v in module.kind.items() if v=="output"}


class ScalarGrouping(unittest.TestCase):
    def checked(self,text,effort="auto"):
        source = eval_bits(Module(text,"comb"))
        rows = rewrite_candidates(text,"comb",effort=effort)
        for r in rows:
            self.assertEqual(json.loads(json.dumps(r)),r)
            self.assertEqual(eval_bits(Module(r["text"],"comb")),source)
            self.assertNotEqual(r["text"],text)
            for edit in r["evidence"]:
                self.assertGreaterEqual(edit["width"],3)
                self.assertLessEqual(edit["estimated_levels"],edit["before_levels"])
        return rows

    def test_balance_packing(self):
        for op in ("&","|","^"):
            rows = self.checked(NETWORK.replace("&",op))
            self.assertEqual(rows[0]["kind"],"group_balance")
            self.assertIn("wire [",rows[0]["text"])
            self.assertTrue(any(r["kind"]=="group_share" for r in rows))

    def test_demorgan(self):
        variant = NETWORK.replace("a & ~b", "a | ~b").replace("c & t", "c & ~t")
        self.assertTrue(self.checked(variant))

    def test_random_reconvergence(self):
        rng = Random(62117)
        seen = 0
        for i in range(32):
            choices=list("abcdef")
            src="module comb(a,b,c,d,e,f,y); input a,b,c,d,e,f; output y;\n"
            for k in range(20):
                op=rng.choice(("&","|","^"))
                lhs,rhs=rng.sample(choices,2)
                negate=rng.choice(("","~"))
                src+=f"wire n{k} = {lhs} {op} {negate}{rhs};\n"
                choices.append("n"+str(k))
            src+="assign y = n19 | n15; endmodule"
            seen+=len(self.checked(src,"aggressive"))
        self.assertGreater(seen,0)

    def test_fail_closed(self):
        for text in (NETWORK.replace("input ","input [2:0] "),NETWORK+NETWORK,
                     NETWORK.replace("c & t","u & t"), NETWORK.replace("assign y","assign u"),
                     NETWORK.replace("~b","1'bx")):
            self.assertEqual(rewrite_candidates(text,"comb"),[])

    def test_no_churn(self):
        self.assertEqual(rewrite_candidates(
            "module comb(a,b,y); input a,b; output y; assign y = ~a & b; endmodule",
            "comb"),[])
