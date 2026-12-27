"""Check every input combination of a small NAND example against mapped.v.

The checker reads Boolean equations from the cell library and independently
interprets the scalar Verilog subset emitted for nand.txt inputs.
"""

import argparse
import ast
from graphlib import TopologicalSorter
import operator
from pathlib import Path
import re
import sys

SRC = Path(__file__).resolve().parents[1] / "src"
sys.path.insert(0, str(SRC))
from cells75 import library


def reference(path):
    """Bit k of each column is its value when input x_i is bit i of k."""
    lines = path.read_text(encoding="ascii").splitlines()
    if len(lines) < 2:
        raise ValueError("missing NAND header or outputs")
    width, count, size = map(int, lines[0].split())
    outputs = list(map(int, lines[1].split()))
    if not 1 <= width <= 12:
        raise ValueError("exhaustive check supports 1 to 12 inputs")
    if count < 1 or count != len(outputs) or size != width + len(lines):
        raise ValueError("NAND counts do not match file")
    mask = (1 << (1 << width)) - 1
    values = [0, mask]
    for i in range(width):
        values.append(sum(1 << k for k in range(1 << width) if k & (1 << i)))
    for row in lines[2:]:
        a, b = map(int, row.split())
        if not 0 <= min(a, b) <= max(a, b) < len(values):
            raise ValueError(f"invalid NAND fanins at node {len(values)}")
        values.append(mask ^ (values[a] & values[b]))
    if any(i < 0 or i >= size for i in outputs):
        raise ValueError("invalid NAND output")
    inputs = {f"x{i}": values[i + 2] for i in range(width)}
    expected = {f"y{i}": values[k] for i, k in enumerate(outputs)}
    return inputs, expected, mask


BINARY = {ast.BitAnd: operator.and_, ast.BitOr: operator.or_, ast.BitXor: operator.xor}


def boolean(node, pins):
    if isinstance(node, ast.Name):
        return pins[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
        return ~boolean(node.operand, pins)
    if isinstance(node, ast.BinOp) and type(node.op) in BINARY:
        return BINARY[type(node.op)](boolean(node.left, pins), boolean(node.right, pins))
    raise ValueError("unsupported Boolean cell expression")


def simulate(path, cells, inputs, expected, mask):
    values = {**inputs, "1'b0": 0, "1'b1": mask}
    drivers = {}
    declarations = {"input": set(), "output": set(), "wire": set()}
    instances = set()

    def drive(dst, sources, expression=None):
        if dst in drivers or dst in values:
            raise ValueError(f"multiple drivers for {dst}")
        drivers[dst] = sources, expression

    lines = [s.split("//", 1)[0].strip() for s in path.read_text().splitlines()]
    lines = [s for s in lines if s]
    head = re.fullmatch(r"module\s+top\s*\(([^)]*)\)\s*;", lines[0] if lines else "")
    if not head or lines[-1] != "endmodule":
        raise ValueError("expected a single top module")
    if [x.strip() for x in head[1].split(",")] != [*inputs, *expected]:
        raise ValueError("mapped port list differs from NAND interface")
    for line in lines[1:-1]:
        decl = re.fullmatch(r"(input|output|wire)\s+(\w+)\s*;", line)
        if decl:
            if any(decl[2] in group for group in declarations.values()):
                raise ValueError(f"duplicate declaration of {decl[2]}")
            declarations[decl[1]].add(decl[2])
            continue
        alias = re.fullmatch(r"assign\s+(\w+)\s*=\s*(\w+|1'b[01])\s*;", line)
        if alias:
            drive(alias[1], {"alias": alias[2]})
            continue
        cell = re.fullmatch(r"(\w+)\s+(\w+)\s*\((.*)\)\s*;", line)
        if not cell or cell[1] not in cells:
            raise ValueError(f"unknown cell or unsupported statement {line!r}")
        if cell[2] in instances:
            raise ValueError(f"duplicate instance {cell[2]}")
        instances.add(cell[2])
        _, fanins, equations = cells[cell[1]]
        pins = {}
        for arg in cell[3].split(","):
            pin = re.fullmatch(r"\.(\w+)\s*\(\s*(\w+|1'b[01])\s*\)", arg.strip())
            if not pin or pin[1] in pins:
                raise ValueError(f"invalid or duplicate connection {arg!r}")
            pins[pin[1]] = pin[2]
        if set(pins) != set(fanins) | set(equations):
            raise ValueError(f"incorrect pin set for {cell[2]}")
        sources = {p: pins[p] for p in fanins}
        for pin, equation in equations.items():
            drive(pins[pin], sources, ast.parse(equation.strip(), mode="eval").body)

    if declarations["input"] != set(inputs) or declarations["output"] != set(expected):
        raise ValueError("wrong input or output declarations")
    if drivers.keys() - declarations["wire"] - expected.keys():
        raise ValueError("undeclared driven net")
    graph = {dst: set(src.values()) for dst, (src, _) in drivers.items()}
    for dst in TopologicalSorter(graph).static_order():
        if dst in values:
            continue
        if dst not in drivers:
            raise ValueError(f"undriven net {dst}")
        sources, expr = drivers[dst]
        pins = {pin: values[name] for pin, name in sources.items()}
        values[dst] = pins["alias"] if expr is None else boolean(expr, pins) & mask
    return {name: values[name] for name in expected}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("nand", type=Path)
    cli.add_argument("mapped", type=Path)
    args = cli.parse_args()
    try:
        inputs, expected, mask = reference(args.nand)
        actual = simulate(args.mapped, library(SRC), inputs, expected, mask)
    except (KeyError, ValueError, OSError, SyntaxError, StopIteration) as exc:
        cli.error(str(exc) or "missing cell library")
    for name, ref in expected.items():
        delta = ref ^ actual[name]
        if delta:
            bit = (delta & -delta).bit_length() - 1
            vector = " ".join(f"{x}={(v >> bit) & 1}" for x, v in inputs.items())
            raise SystemExit(
                f"FAIL {vector} {name}: expected {(ref >> bit) & 1}, "
                f"got {(actual[name] >> bit) & 1}"
            )
    print(f"PASS {1 << len(inputs)} input vectors, {len(expected)} output(s)")


if __name__ == "__main__":
    main()
