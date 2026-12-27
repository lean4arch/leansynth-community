"""Unsigned source candidate boundaries. All tests use the shipped rule set."""
import importlib.util
import json
from pathlib import Path
import unittest

SRC = Path(__file__).resolve().parents[1] / "src"
SPEC = importlib.util.spec_from_file_location("theorem_word", SRC / "theorem_word.py")
word = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(word)
RULES = json.loads((SRC / "theorem_rules.json").read_bytes())["word_rules"]


def module(expr="a*b-a*c"):
    return ("module sample1(input logic [7:0] a,b,c, output wire [7:0] y); "
            "assign y = " + expr + "; endmodule")


class WordRulesTests(unittest.TestCase):
    def test_factor(self):
        candidate, trace = word.rewrite(module(), RULES)
        self.assertEqual(candidate, module("(a * (b - c))"))
        self.assertEqual(len(trace), 1)
        self.assertEqual(trace[0]["name"], "mul_sub")
        self.assertEqual(trace[0]["width"], 8)
        self.assertEqual(trace[0]["target"], "y")
        self.assertEqual(trace[0]["path"], [])
        self.assertEqual(trace[0]["bindings"], {"a": "a", "b": "b", "c": "c"})
        self.assertEqual(json.loads(json.dumps(trace)), trace)
        self.assertEqual(word.rewrite(module(), []), (module(), []))

    def test_multiple_nonansi(self):
        original = """module m (a, b, c, d); // Fields
 input [0:31] a,b,c;
 wire [0:31] n;
 output [0:31] d;
 assign n = a*b+a*c;
 assign d = (n-b)+b;
 endmodule"""
        rewritten, trace = word.rewrite(original, RULES)
        self.assertEqual([e["name"] for e in trace], ["mul_add", "sub_add_cancel"])
        self.assertEqual([e["width"] for e in trace], [32, 32])
        self.assertIn("assign n = (a * (b + c));", rewritten)
        self.assertIn("assign d = n;", rewritten)
        self.assertIn("// Fields", rewritten)

    def test_tree_and_precedence(self):
        candidate, trace = word.rewrite(module("a*((b+c)-c)"), RULES)
        self.assertEqual(candidate, module("(a * b)"))
        self.assertEqual(trace[0]["path"], [1])
        self.assertEqual(word.rewrite(module("a*b-a*b"), RULES)[1][0]["name"], "mul_sub")

    def test_decline_unknown_context(self):
        for text in [
            module("b*c-a*c"), module("a*(b-a)*c"), module("a*b - c*d"),
            module("a*b-a*c[2]"), module("a*(b-c)"), module("2*a-2*b"),
            module("a*b-(a*c"), module("a*b-a*c; assign y = c"),
            module("a*b-a*c; assign f = a"), module("a*b-a*c; always @(*) y=c"),
            module("a*b-a*c; assign a = c"), module("a*y-a*c"),
            module() + module(), module() + " unexpected",
            module().replace("logic", "logic signed"), module().replace("wire", "wire signed"),
            module().replace("wire [7:0]", "wire [8:0]"),
            module().replace("a,b,c", "a,b, input [0:0] c"),
            module().replace("[7:0]", "[N-1:0]"),
            module().replace("assign", "// synthesis translate_off\nassign"),
            module().replace("a,b,c", "a,a,c"), module().replace("a,b,c", "a,b,c,"),
            "\x60ifdef FEATURE\n" + module() + "\n\x60endif",
            "module m(input a,b,output y);wire x;assign x=y;assign y=x*a-x*b;endmodule",
            "module m(input a,b,output y);wire x;assign y=x*a-x*b;endmodule",
        ]:
            with self.subTest(text=text):
                self.assertEqual(word.rewrite(text, RULES), (text, []))
