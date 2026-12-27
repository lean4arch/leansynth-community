import unittest
import math
import policy88 as p


def point(a, t):
    return {"area": a, "worst": t}


class TestPolicy(unittest.TestCase):
    def test_protection_uses_feasibility(self):
        from search88 import protected_steps

        def boundary(delay, variant="full", hold=0.0, drc=0):
            return protected_steps(
                [dict(worst=delay, hold=hold, drc=drc)], (9.0, 12.0), 2.0, variant, 32
            )

        self.assertEqual(boundary(10.0), 20)
        self.assertEqual(boundary(10.0001), 28)
        self.assertEqual(boundary(11.0, "no_path"), 20)
        self.assertEqual(boundary(10.0, hold=-0.01), 28)
        self.assertEqual(boundary(10.0, drc=1), 28)
        self.assertEqual(boundary(11.0, "transfer"), 28)

    def test_native_queue_exhaustion(self):
        from unittest.mock import patch
        import search88 as s

        x = object.__new__(s.Search)
        x.log = [dict(worst=1.0, hold=0.0, drc=0)]
        x.grid = (10.0,)
        x.offset = 0.0
        with patch.object(s.v86.Search, "run"), patch.object(p, "extend") as continuation:
            x.schedule_log = []
            x.run("full", [], {}, 32)
            continuation.assert_not_called()
            x.schedule_log = [dict(arm="refit", parent="example", added=0)]
            x.run("full", [], {}, 32)
            continuation.assert_called_once_with(x, "full", 1, 32)
            self.assertEqual(len(x.schedule_log), 1)

    def test_slower(self):
        old = [point(10, 5)]
        new = [point(9.5, 6), *old]
        self.assertEqual(p.cap_gain(old, new, [10, 11], 10), (0.0, 0.0, 0.0))

    def test_speed(self):
        old = [point(10, 5)]
        new = [point(10, 4)]
        m = p.cap_gain(old, new, [9, 10, 11], 10)
        self.assertAlmostEqual(m[0], 2 * math.log(1.25) / 3)
        self.assertAlmostEqual(m[2], math.log(1.25))
        self.assertGreater(p.fixed_credit(m, 0.0, 0.0), 0.5)

    def test_feasible(self):
        before = [point(10, 9)]
        self.assertEqual(p.cap_gain(before, [point(9, 10), *before], [9, 10], 9), (0.5, 1.0, 1.0))

    def test_over_limit(self):
        a = [point(5, 1)]
        self.assertEqual(p.cap_gain(a, [*a, point(5.1, 0.1)], [4, 5], 5), (0.0, 0.0, 0.0))

    def test_endpoints(self):
        f = [point(1, 9), point(4, 4), point(7, 3)]
        caps = p.bands(f, point(10, 8), [4, 5])
        self.assertEqual(caps, sorted(set(caps)))
        self.assertTrue({1, 4, 7, 10} <= set(caps))
        self.assertEqual(p.bands([], point(3, 5), [4]), [3])
