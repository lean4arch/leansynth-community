"""Check the mapped version of lean/examples/selector.sv for all eight inputs."""

import argparse
from pathlib import Path
import re
from check_mapped import SRC, library, simulate


class SelectorImage:
    """Expose the one-bit ports of the Lean frontend as scalar Verilog."""

    def __init__(self, path):
        self.path = path

    def read_text(self):
        text = self.path.read_text(encoding="utf-8")
        text, count = re.subn(r"(?m)^\s*module\s+selector\s*\(", "module top(", text)
        if count != 1:
            raise ValueError("expected a single selector module")
        # Only the four declared [0:0] ports may be flattened. The shared
        # checker still validates port order, directions and all connections.
        for port, direction in (("a", "input"), ("b", "input"), ("sel", "input"), ("y", "output")):
            decl = rf"(?m)^[ \t]*{direction}\s+\[0:0\]\s+{port}\s*;"
            text, count = re.subn(decl, f"{direction} {port};", text)
            if count != 1:
                raise ValueError(f"expected exactly one {direction} [0:0] {port}")
            text = re.sub(rf"\b{port}\[0\]", port, text)
        return text


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mapped", type=Path)
    args = cli.parse_args()
    # In each truth column, bit k represents the assignment k = a + 2*b + 4*sel.
    inputs = {"a": 0xAA, "b": 0xCC, "sel": 0xF0}
    try:
        result = simulate(SelectorImage(args.mapped), library(SRC), inputs, {"y": None}, 0xFF)
    except (KeyError, ValueError, OSError, SyntaxError, StopIteration) as exc:
        cli.error(str(exc) or "missing cell library")
    for k in range(8):
        a, b, sel = ((column >> k) & 1 for column in inputs.values())
        expected = b if sel else a
        actual = (result["y"] >> k) & 1
        if actual != expected:
            raise SystemExit(f"FAIL a={a} b={b} sel={sel} y: expected {expected}, got {actual}")
    print("PASS selector: 8 input vectors, 1 output")


if __name__ == "__main__":
    main()
