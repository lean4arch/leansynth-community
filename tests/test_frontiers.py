"""Small reference examples independent of the published measurement tables."""

import importlib.util
from pathlib import Path
import unittest

MODULE = Path(__file__).resolve().parents[1] / "benchmarks/technology/frontier.py"
SPEC = importlib.util.spec_from_file_location("study_fronts", MODULE)
f = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(f)


def samples(tool, points, design="example"):
    return [dict(suite="epfl", library="sky130hd", design=design, tool=tool,
                 period_ns=p, area=a, delay=d, hold=0)
            for p, (a, d) in zip(f.GRID, points)]


class FrontierChecks(unittest.TestCase):
    def test_steps(self):
        values = samples("full", [(1, 6), (2, 4), (1, 6), (3, 5), (4, 1), (2, 6)])
        curve = f.front(next(iter(f.idx(values).values())))
        self.assertEqual([f.point(r) for r in curve], [(1, 6), (2, 4), (4, 1)])
        self.assertEqual(curve[0]["period_ns"], 8)
        self.assertEqual(f.volume(curve, 5, 7), 4 + 6 + 3)
        self.assertIsNone(f.best(curve, 0.9))
        self.assertEqual(f.best(curve, 2), 4)
        self.assertEqual(f.best(curve, 3.9), 4)
        self.assertEqual(f.best(curve, 4), 1)

    def test_missing_period(self):
        values = samples("full", [(2, 6)]*6) + samples("alternative", [(3, 5)]*5)
        stats, caps, curves = f.compare(values)
        self.assertEqual((stats, caps, len(curves)), ([], [], 1))
        partial = [r for r in f.targets(values) if r["library"] == "sky130hd"
                   and r["suite"] == "epfl" and r["reference"] == "alternative"]
        self.assertEqual([r["matched"] for r in partial], [1, 1, 1, 1, 1, 0])
        with self.assertRaises(ValueError):
            f.idx(values + values[:1])

    def test_common_box_and_weak_dominance(self):
        values = (samples("full", [(2, 4)]*6) + samples("prior", [(3, 5)]*6) +
                  samples("bundled", [(2, 4)]*6) + samples("yosys", [(4, 1)]*6) +
                  samples("alternative", [(1, 6)]*6) + samples("no_compete", [(5, 8)]*6))
        stats, caps, curves = f.compare(values)
        self.assertEqual(len(curves), 6)
        self.assertEqual({(r["area_bound"], r["delay_bound"]) for r in stats}, {(5.5, 8.8)})
        ratios = {r["reference"]: r for r in stats}
        self.assertAlmostEqual(ratios["prior"]["hv_ratio"], (3.5*4.8)/(2.5*3.8))
        self.assertEqual(ratios["prior"]["reference_timing"], 5)
        self.assertEqual(ratios["bundled"]["reached"], 1)
        self.assertEqual(ratios["bundled"]["reverse_reached"], 1)
        self.assertEqual(next(r["full_delay_ns"] for r in caps if r["reference"] == "alternative"), "")
        matched = [r for r in f.common_grid(stats) if r["library"] == r["suite"] == "all"]
        self.assertEqual([r["designs"] for r in matched], [1]*4)
        self.assertEqual(sum(r["designs"] for r in f.common_grid(
            [x for x in stats if x["reference"] != "alternative"])), 0)


if __name__ == "__main__":
    unittest.main()
