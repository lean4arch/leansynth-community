"""Regression checks for exact local identities and the residual ABC boundary."""

from pathlib import Path
from random import Random
import subprocess
from unittest import TestCase, main
from unittest.mock import patch

import analysis90
import proof_sweep as sweep


def network(gates, outputs=("y",), inputs=("a", "b", "c", "d")):
    net = analysis90._Network("unit", list(inputs + outputs))
    for name in inputs:
        net.declare("input", name)
    for name in outputs:
        net.declare("output", name)
    for name, src, table in gates:
        if name not in outputs:
            net.declare("wire", name)
        net.add(name, tuple(src), table)
    return net


def association():
    left = network([("g", "ab", 8), ("y", "gc", 8), ("z", "d", 2)], ("y", "z"))
    right = network([("h", "bc", 8), ("y", "ah", 8), ("z", "d", 2)], ("y", "z"))
    return left, right


class ExactSweep(TestCase):
    def test_pure_local_before_abc(self):
        with patch.object(sweep.shutil, "which") as find:
            report = sweep.verify_detailed(*association())
        find.assert_not_called()
        self.assertEqual(report["status"], "pass")
        self.assertEqual(report["locally_proved_outputs"], 2)
        self.assertEqual(report["unresolved_outputs"], 0)

    def test_constants_repeats_and_opposite_polarity(self):
        gold = network([("x", "a", 1), ("y", "x", 2),
                        ("z", ("1'b1",), 2), ("u", ("1'b0",), 2)], ("y", "z", "u"))
        impl = network([("n", "a", 1), ("y", ("a", "a", "1'b1"), 127),
                        ("z", ("b", "b"), 9), ("u", ("a", "n"), 8)], ("y", "z", "u"))
        self.assertEqual(sweep.verify(gold, impl, timeout=0), "pass")

    def test_pin_permutation_requires_correct_truth(self):
        # a & !b in two pin orders.
        gold = network([("y", "ab", 2)])
        self.assertEqual(sweep.verify(gold, network([("y", "ba", 4)]), timeout=0), "pass")
        wrong = network([("y", "ba", 2)])
        result = sweep.verify_detailed(gold, wrong, timeout=0)
        self.assertEqual(result["status"], "fail")
        vector = result["counterexample"]
        self.assertNotEqual(gold.simulate(vector, 1), wrong.simulate(vector, 1))

    def test_topological_order_and_dangling_logic(self):
        gold = network([("y", "hc", 8), ("h", "ab", 8)])
        impl = network([("p", "bc", 8), ("y", "ap", 8), ("unused", "a", 1)])
        self.assertEqual(sweep.verify(gold, impl, timeout=0), "pass")
        # An unconnected valid gate is harmless. An undriven input, a cycle
        # or an out-of-range table invalidates the entire submitted network.
        for fault in [(("missing",), 2), (("unused",), 1), (("a",), 4)]:
            impl.gates["unused"] = fault
            self.assertEqual(sweep.verify(gold, impl, timeout=0), "unverified")
        self.assertEqual(sweep.verify(gold, network([]), timeout=0), "unverified")

    def test_interface_change(self):
        a, b = association()
        b.ports.reverse()
        self.assertEqual(sweep.verify(a, b), "fail")

    def test_spoofed_wire_hint_and_signature_collision(self):
        # Positive gold literal 10 denotes a & b. The impostor is a & b & (c | d).
        # Force probes to all-zero, one-hot and one-cold codes. The functions
        # agree on those probes and differ at (1, 1, 0, 0).
        g = network([("q", "ab", 8), ("y", "q", 2)])
        d = network([("ls_n10", "abcd", 0x8880), ("y", ("ls_n10",), 2)])
        inputs = dict(a=1, b=1, c=0, d=0)
        self.assertNotEqual(g.simulate(inputs, 1), d.simulate(inputs, 1))
        with patch.object(sweep.Random, "getrandbits", return_value=0), \
                patch.object(sweep, "_equal", wraps=sweep._equal) as check:
            result = sweep.verify_detailed(g, d, timeout=0)
        self.assertTrue(any(call.args[2] == 6 for call in check.call_args_list))
        self.assertEqual(result["unresolved_outputs"], 1)
        self.assertEqual(result["status"], "unverified")

    def test_random_cell_restrictions_against_every_assignment(self):
        rng = Random(71)
        for arity in range(1, 7):
            for _ in range(40):
                pins = tuple(rng.choice((-4, -3, -2, -1, 1, 2, 3, 4)) for _ in range(arity))
                table = rng.getrandbits(1 << arity)
                reduced = sweep._normal(pins, table)
                for row in range(8):
                    def read(pin):
                        val = 1 if abs(pin) == 1 else ((row >> (abs(pin) - 2)) & 1)
                        return val ^ (pin < 0)
                    index = sum(read(pin) << k for k, pin in enumerate(pins))
                    expected = (table >> index) & 1
                    if isinstance(reduced, int):
                        actual = read(reduced)
                    else:
                        phase, args, truth = reduced
                        actual = sweep._word(tuple(map(read, args)), truth, 1) ^ (phase < 0)
                    self.assertEqual(actual, expected)


class ResidualCEC(TestCase):
    def setUp(self):
        # Decline all candidate cut merges to exercise the residual fallback.
        self.g, self.d = association()
        reject = patch.object(sweep, "_equal", return_value=False)
        self.addCleanup(reject.stop)
        reject.start()

    def test_abc_receives_only_residual_outputs_and_all_primary_inputs(self):
        work = []
        def run(cmd, **kw):
            self.assertEqual(cmd[1:], ["-s", "-c", "cec gold.blif mapped.blif"])
            self.assertEqual(kw["timeout"], 17)
            directory = Path(kw["cwd"])
            work.append(directory)
            for name in ("gold.blif", "mapped.blif"):
                text = (directory / name).read_text(encoding="ascii")
                self.assertIn(".inputs w2 w3 w4 w5\n", text)
                self.assertIn(".outputs o0\n", text)
                self.assertNotIn("o1", text)
                self.assertEqual(text.count(".names "), 4)
                self.assertTrue(text.endswith(".end\n"))
            return subprocess.CompletedProcess(cmd, 0, "Networks are equivalent.  Time = 0.01 sec\n")

        with patch.object(sweep.shutil, "which", return_value="yosys-abc"), \
                patch.object(sweep.subprocess, "run", side_effect=run):
            result = sweep.verify_detailed(self.g, self.d, timeout=17)
        self.assertEqual(result["locally_proved_outputs"], 1)
        self.assertEqual(result["unresolved_outputs"], 1)
        self.assertEqual(result["status"], "pass")
        self.assertEqual(len(work), 1)
        self.assertFalse(work[0].exists())

    def test_missing_or_timed_out_abc(self):
        with patch.object(sweep.shutil, "which", return_value=None):
            self.assertEqual(sweep.verify(self.g, self.d), "unverified")
        with patch.object(sweep.shutil, "which", return_value="yosys-abc"), \
                patch.object(sweep.subprocess, "run",
                             side_effect=subprocess.TimeoutExpired("yosys-abc", 120)) as run:
            self.assertEqual(sweep.verify(self.g, self.d), "unverified")
            self.assertEqual(run.call_args.kwargs["timeout"], 120)

    def test_inconclusive_or_conflicting_reports_fail_closed(self):
        ok = "Networks are equivalent after structural hashing.  Time = 0.01 sec\n"
        bad = "Networks are NOT EQUIVALENT.\nVerification failed for 1 output.\n"
        self.assertEqual(sweep._status(0, ok), "pass")
        self.assertEqual(sweep._status(0, bad), "fail")
        for text in ("", ok+bad, ok+ok, "Error: no net\n"+ok, "timeout\n"+ok,
                     "Networks are equivalent under simulation.\n"):
            self.assertEqual(sweep._status(0, text), "unverified")
        self.assertEqual(sweep._status(1, ok), "unverified")


if __name__ == "__main__":
    main()
