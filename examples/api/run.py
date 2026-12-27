"""Run the same small design and budget as run.tcl from the project root."""

from pathlib import Path
import sys

from leansynth import Client, LeanSynthError


def main():
    client = Client(progress=lambda line: print(line, file=sys.stderr))
    out = Path("build/api-python")
    try:
        summary = client.synth(
            "examples/xor/nand.txt", output=out, period=16, steps=32, require_timing=True
        )
        client.verify(out)
    except LeanSynthError as exc:
        print(exc, file=sys.stderr)
        return exc.returncode or 1
    print(f"{summary['area_um2']:.4f} um^2   {summary['worst_ns']:.6f} ns")
    print(summary["output_sha256"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
