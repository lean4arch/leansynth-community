"""Exercise the native timer with user-defined cells, units and view counts."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import cellcontext
import techcontext
import techlib
import timingcontext


ROOT = Path(__file__).resolve().parents[1]
STA = ROOT / "src/timing/sta77"
POLISH = Path(os.getenv("LS80_CACHE", ROOT / "build/cache")) / (
    "polish80.exe" if os.name == "nt" else "polish80"
)


def source(delay):
    return f"""
    library (example) {{
        time_unit: "1ps";
        capacitive_load_unit (1, fF);
        default_max_transition: 200;
        cell (custom) {{
            area: 1.25;
            pin (src) {{direction: input; rise_capacitance: 1; fall_capacitance: 2;}}
            pin (dst) {{
                direction: output; function: "!src"; max_fanout: 1;
                timing () {{
                    related_pin: "src";
                    cell_rise (scalar) {{values("{delay}");}}
                    cell_fall (scalar) {{values("{delay}");}}
                    rise_transition (scalar) {{values("20");}}
                    fall_transition (scalar) {{values("10");}}
                }}
            }}
        }}
    }}
    """


class NativeTiming(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=Path.cwd(), prefix="timing test ")
        self.addCleanup(temp.cleanup)
        self.addCleanup(timingcontext.close)
        self.path = Path(os.path.relpath(temp.name))
        self.params = self.path / "timing.params"
        self.params.write_text("8 0.2 0.05 0.1 0.1 0.02 0 2 0 2 1e9 1e9 1e9\n")

    def context(self, n):
        paths = {}
        for i in range(n):
            lib = self.path / f"corner{i}.lib"
            lib.write_text(source(10 * (i + 1)))
            paths[f"profile_{i}"] = (lib,)
        tech = techlib.load(paths)
        ctx = techcontext.TechContext(tech, paths, self.path / "cache",
                                      techcontext.names(tech.corners), tech.digest)
        cat = cellcontext.Catalog(tech, cellcontext.attributes(ctx))
        return ctx, cat

    def test_constant_dimensions_are_flat(self):
        for t in (techlib.Table((0.,), (0.,), (.2,)),
                  techlib.Table((0.,), (1., 3.), (.2, .3)),
                  techlib.Table((1., 3.), (0.,), (.2, .3))):
            row = timingcontext._table(t).split()
            self.assertEqual(row[:2], ["2", "2"])
            expanded = techlib.Table(*(tuple(map(float, v))
                                       for v in (row[2:4], row[4:6], row[6:])))
            self.assertAlmostEqual(expanded.lookup(2, 2), t.lookup(2, 2))

    def test_edge_loads_rebinding_and_cache_integrity(self):
        ctx, cat = self.context(1)
        self.assertEqual(ctx.corners, ("tt",))
        with patch.object(cellcontext, "get", return_value=cat):
            timingcontext.prepare(ctx, lambda: cat.gates)
            file = ctx.cache / "tt.libdata"
            text = file.read_text()
            self.assertIn("A input 1 0.001 0.002", text)
            self.assertIn("F Y 1.0", text)
            self.assertIn("A 0 Y A -1 2 2", text)
            self.assertNotIn("custom", text)
            timingcontext.prepare(ctx, lambda: self.fail("cache not reused"))
            file.write_text("broken")
            timingcontext.prepare(ctx, lambda: cat.gates)
            self.assertEqual(file.read_text(), text)

    @unittest.skipUnless(STA.is_file() and POLISH.is_file(), "requires make prepare")
    def test_batch_matches_serial_and_resets_timing_state(self):
        ctx, cat = self.context(4)
        with patch.object(cellcontext, "get", return_value=cat):
            timingcontext.prepare(ctx, lambda: cat.gates)
        gate, = cat.gates
        net = self.path / "chain.v"
        net.write_text(f"""module chain(a,y,z);
  input a;
  output y;
  output z;
  wire __leaneda_w2;
  wire __leaneda_w3;
  wire __leaneda_w4;
  wire __leaneda_w5;
  assign __leaneda_w2 = a;
  {gate} __leaneda_wcell0 (.A(__leaneda_w2), .Y(__leaneda_w3));
  {gate} __leaneda_wcell1 (.A(__leaneda_w3), .Y(__leaneda_w4));
  {gate} __leaneda_wcell2 (.A(__leaneda_w3), .Y(__leaneda_w5));
  assign y = __leaneda_w4;
  assign z = __leaneda_w5;
endmodule
""")
        env = dict(os.environ, LS77_TIMING=str(self.params))
        env.pop("LS70_PERIOD_NS", None)
        old, batch = self.path / "serial", self.path / "persistent"
        old.mkdir()
        batch.mkdir()
        subprocess.run([STA, "build", ctx.cache / "view0.libdata", net, "chain", old / "dag"],
                       check=True, env=env, capture_output=True)
        for c in ctx.corners:
            subprocess.run([STA, "check", ctx.cache / f"{c}.libdata", old / "dag", c, old / c],
                           check=True, env=env, capture_output=True)
        for _ in range(2):
            timingcontext.evaluate(ctx, STA, env, net, "chain", batch)
            for f in old.iterdir():
                self.assertEqual(f.read_bytes(), (batch / f.name).read_bytes())
        self.assertIn("fanout 1\n", (batch / "view0.summary").read_text())
        self.assertIn("setup 2 0 0 3.720000", (batch / "view3.summary").read_text())
        self.params.write_text(self.params.read_text().replace("8 ", "9 ", 1))
        timingcontext.evaluate(ctx, STA, env, net, "chain", batch)
        self.assertIn("setup 2 0 0 4.720000", (batch / "view3.summary").read_text())
        replay = subprocess.run([POLISH, ctx.cache, net, "chain", ".02", *ctx.corners],
                                input="4 0\n", capture_output=True, env=env, check=True, text=True)
        header, *scores = replay.stdout.splitlines()
        self.assertEqual(header, "ready 3")
        self.assertEqual(len(scores), len(ctx.corners))
        self.assertAlmostEqual(float(scores[-1].split()[1]), .08, places=6)
        self.assertEqual([s.split()[3] for s in scores], ["1"] * 4)
