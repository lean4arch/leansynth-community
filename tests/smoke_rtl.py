"""Exercise the Lean RTL frontend and the V89 search as one pipeline."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def main():
    (ROOT / "build").mkdir(exist_ok=True)
    with TemporaryDirectory(prefix="rtl-", dir=ROOT / "build") as tmp:
        nand = Path(tmp) / "nand"
        mapped = Path(tmp) / "cells"
        subprocess.run(
            [
                "lean/.lake/build/bin/leaneda_native_v76",
                "native-asic",
                "lean/examples/selector.sv",
                "--top",
                "selector",
                "--out-dir",
                nand,
                "--nand-only",
            ],
            cwd=ROOT,
            check=True,
            timeout=120,
        )
        subprocess.run(
            [
                sys.executable,
                "-B",
                "src/cli.py",
                "block",
                nand / "reference_nand.v",
                mapped,
                "--period",
                "16",
                "--require-timing",
            ],
            cwd=ROOT,
            check=True,
            timeout=600,
        )
        subprocess.run(
            [sys.executable, "-B", "tests/check_selector.py", mapped / "mapped.v"],
            cwd=ROOT,
            check=True,
        )


if __name__ == "__main__":
    main()
