"""Tests of equal-width word alternatives without any design or cell fixtures."""
import json
from pathlib import Path
from random import Random
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from wordstruct17 import Module, rewrite_candidates


def adder(n, cast=True):
    expr = f"{n}'(lhs + rhs)" if cast else "lhs + rhs"
    return (f"module sum(input [{n-1}:0] lhs, rhs, output [{n-1}:0] value);\n"
            f"  assign value = {expr};\nendmodule\n")


def rotate(n):
    f = n // 3
    return f"""module movement(input [{n-1}:0] src, input [1:0] ctrl, output [{n-1}:0] out);
  wire [{n-1}:0] low = ctrl[0] ? {{src[{n-2}:0],src[{n-1}]}} : src;
  assign out = ctrl[1] ? {{low[{n-1-f}:0],low[{n-1}:{n-f}]}} : low;
endmodule
"""


GATE = """module mask(input [7:0] d, input [5:0] cond, input en, output [7:0] y);
  assign y = ~en & ~(|cond) | en & (|cond) ? 8'b0 : d;
endmodule
"""
BARREL = """module barrel(input [12:0] src, input [2:0] c, output [12:0] y);
  wire [12:0] l = c[0] ? {1'h0,src[12:1]} : src;
  wire [12:0] m = c[1] ? {2'h0,l[12:2]} : l;
  assign y = c[2] ? {4'h0,m[12:4]} : m;
endmodule
"""


def run(expr, values):
    op, w = expr.op, expr.width
    mask = (1 << w) - 1
    if op == "lit":
        return expr.value
    if op == "id":
        return values[expr.text]
    if op == "slice":
        name, _, lo = expr.value
        return (values[name] >> lo) & mask
    args = [run(a, values) for a in expr.args]
    if op == "mux":
        return args[1] if args[0] else args[2]
    if op == "u~":
        return mask ^ args[0]
    if op == "u|":
        return int(bool(args[0]))
    if op == "cat":
        y = 0
        for term, val in zip(expr.args, args):
            y = (y << term.width) | val
        return y
    if op == "repeat":
        return sum(args[0] << (i * expr.args[0].width) for i in range(expr.value))
    a, b = args
    return {"&": a & b, "|": a | b, "^": a ^ b, "+": a+b}[op] & mask


def evaluate(mod, inputs):
    values = dict(inputs)
    for name, driver in mod.drivers.items():
        values[name] = run(driver.expr, values)
    return {name: values[name] for name, k in mod.kind.items() if k == "output"}


class WordStructure(unittest.TestCase):
    def compare(self, text, top, expected):
        ps = rewrite_candidates(text, top)
        self.assertEqual({r["kind"] for r in ps}, set(expected))
        self.assertEqual(json.loads(json.dumps(ps)), ps)
        self.assertEqual(ps, rewrite_candidates(text, top))
        source = Module(text, top)
        models = [Module(p["text"], top) for p in ps]
        rng = Random(711)
        widths = {k:w for k,w in source.width.items() if source.kind[k]=="input"}
        bits = sum(widths.values())
        for i in range(1 << bits if bits <= 9 else 72):
            if bits <= 9:
                seed = i
            elif i < 2:
                seed = i * ((1 << bits)-1)
            else:
                seed = rng.getrandbits(bits)
            inputs = {}
            for k,w in widths.items():
                inputs[k] = seed & ((1 << w)-1)
                seed >>= w
            oracle = evaluate(source, inputs)
            for other in models:
                self.assertEqual(oracle, evaluate(other, inputs), inputs)

    def test_arbitrary_modular_widths(self):
        for w in [2,3,4,5,7,9,13,32,47,65]:
            self.compare(adder(w, w%2==0),"sum",["prefix","block"] if w>=5 else ["prefix"])

    def test_slices_rotation_and_shift(self):
        for width in (5,7,11,32):
            self.compare(rotate(width), "movement", ["permute","decode","gate"])
        self.compare(BARREL, "barrel", ["permute","decode","gate"])

    def test_gate_and_old_style(self):
        self.compare(GATE, "mask",["gate","xor_mux"])
        self.compare("""module m(a, b, s, c); input [4:0] a,b; input s;
                     output [4:0] c; assign c = s ? a : b; endmodule""",
                     "m", ["gate","xor_mux"])

    def test_noncommuting_permutations(self):
        # Exchange of different literal permutations can be illegal. One-hot
        # decoding always preserves order even if the two do not commute.
        text = rotate(5).replace("{low[3:0],low[4:4]}","{low[2],low[4:3],low[1:0]}")
        self.compare(text,"movement",["decode","gate","xor_mux"])

    def test_fallback_and_collision(self):
        x = adder(4)
        for bad in (x+x, x+" // synthesis off\n", x.replace("4'(", "3'("),
                    x.replace("input", "input signed"), x.replace("[3:0]", "[0:3]"),
                    x.replace("lhs + rhs", "value + rhs"), x.replace("rhs)", "unknown)"),
                    x.replace("assign", "always_comb"), x.replace("module sum", "module other"),
                    x.replace("lhs + rhs", "lhs[3:1] + rhs"), x.replace("4'(", "x = ("),
                    x + "\n`default_nettype none", x.replace("lhs + rhs", "lhs & ~^rhs")):
            self.assertEqual(rewrite_candidates(bad,"sum"),[],bad)
        self.compare(x.replace("lhs","_lsw1"),"sum",["prefix"])
        self.assertEqual(rewrite_candidates(adder(513),"sum"),[])
        self.assertTrue(rewrite_candidates(adder(513),"sum",effort="aggressive"))

    @unittest.skipUnless(shutil.which("iverilog") and shutil.which("vvp"), "Icarus Verilog unavailable")
    def test_external_verilog_readback(self):
        for top,text in (("sum",adder(11)),("movement",rotate(17)),("mask",GATE),("barrel",BARREL)):
            with self.subTest(top=top), TemporaryDirectory() as root:
                source = Module(text,top)
                candidates = rewrite_candidates(text,top)
                designs = [text] + [c["text"] for c in candidates]
                terms = list(source.kind)
                material = [t.replace("module "+top+"(",f"module variant{i}(") for i,t in enumerate(designs)]
                material.append("module tb; integer batch;")
                for k in terms:
                    if source.kind[k]=="input":
                        material.append(f"reg [{source.width[k]-1}:0] {k};")
                for i in range(len(designs)):
                    ports = []
                    for k in terms:
                        if source.kind[k]=="output":
                            material.append(f"wire [{source.width[k]-1}:0] {k}_{i};")
                            ports.append(f".{k}({k}_{i})")
                        elif source.kind[k]=="input":
                            ports.append(f".{k}({k})")
                    material.append(f"variant{i} inst{i}("+",".join(ports)+");")
                material.append("initial begin for(batch=0; batch<400; batch=batch+1) begin")
                for k in terms:
                    if source.kind[k]=="input":
                        material.append(k+"=$random;")
                material.append("#1;")
                for i in range(1,len(designs)):
                    for k in terms:
                        if source.kind[k]=="output":
                            material.append(f"if({k}_{i} !== {k}_0) $fatal(1);")
                material.append("end end endmodule")
                path = Path(root)/"check.sv"
                path.write_text("\n".join(material),encoding="ascii")
                exe = path.with_suffix(".vvp")
                subprocess.run(["iverilog","-g2012","-s","tb","-o",exe.name,path.name],cwd=root,check=True,timeout=30,capture_output=True,input=b"")
                subprocess.run(["vvp",exe.name],cwd=root,check=True,timeout=30,capture_output=True,input=b"")


if __name__ == "__main__":
    unittest.main()
