"""Boundaries of the public single-clock interface."""

import subprocess
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from calibration88 import Agent, Calibrator
from cli import positive_ns
from sdc77 import compile_sdc
from learning87 import sig


class PublicInterface(unittest.TestCase):
    def test_online_isolation(self):
        row = dict(area=4.0, worst=3.0, tt=2.0, ff=1.0, hold=0.01, drc=0)
        with patch.dict("os.environ", {"LEANSYNTH_MODEL": ""}):
            a = Agent(row, [10.0], "full")
            b = Agent(row, [10.0], "full")
        action = [(row, "refit")]
        start = b.predict(action, 0)[0]
        self.assertEqual(start[:3], (0.0, 0.0, 0.0))
        a.feedback("refit", start, [-0.05, 0.03, 0.7])
        self.assertNotEqual(a.predict(action, 1)[0], start)
        self.assertEqual(b.predict(action, 1)[0], start)

    def test_reject_mismatched_calibration(self):
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "calibration.json"
            file.write_text(json.dumps({"schema": 1, "models": {"deploy": {"digest": sig(b"A")}}}))
            with self.assertRaisesRegex(ValueError, "digest"):
                Calibrator("deploy", sig(b"B"), file)

    def test_period_validation(self):
        from argparse import ArgumentTypeError

        for text in ("nan", "0", "inf", "-0.5"):
            with self.assertRaises(ArgumentTypeError):
                positive_ns(text)
        self.assertEqual(positive_ns("13.25"), 13.25)

    def test_block_constraints(self):
        src = Path(__file__).resolve().parents[1] / "src/block.sdc"
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            result = compile_sdc(src, work / "timing", "16")
            self.assertEqual(result["period"], 16)
            self.assertEqual(result["constraints"]["load"], 0.02)
            bad = work / "bad.sdc"
            bad.write_text(src.read_text() + "\nset_false_path -from [all_inputs]\n")
            with self.assertRaises((ValueError, subprocess.CalledProcessError)) as error:
                compile_sdc(bad, work / "rejected", "16")
            self.assertIn(
                "set_false_path", str(error.exception) + str(getattr(error.exception, "stderr", ""))
            )
