# Small combinational examples

Each directory contains a hand-written network of two-input NAND gates. The
filename `nand.txt` selects the native text reader. A top module generated
from this format has scalar inputs `x0`, `x1`, … and outputs `y0`, `y1`, … .

| Directory | Inputs | Outputs | NAND gates | Function |
| --- | ---: | ---: | ---: | --- |
| `xor` | 2 | 1 | 4 | `y0 = x0 XOR x1` |
| `adder2` | 5 | 3 | 18 | `y0 + 2*y1 + 4*y2 = (x0 + 2*x1) + (x2 + 2*x3) + x4` |

## Reading the network

1. The first line lists the input count, output count and total node count.
   The total includes the constants and inputs. Outputs refer to existing nodes.
2. The second line lists one node ID per output in port order.
3. Nodes 0 and 1 are constant zero and one. Node 2 is input `x0`, node 3
   is input `x1`, and so on.
4. Each remaining line gives two earlier node IDs. Its new node is the
   negation of their conjunction. IDs increase by one per line.

For example, in `xor/nand.txt` the first NAND gate creates node 4 from
nodes 2 and 3. The next two gates each use node 4. The last gate combines
their results into node 7, which drives `y0`.

## Checking the mapped circuits

After following the build and synthesis steps in the project README, run
these checks from the repository root. Adjust the output paths if needed.

```sh
python3 tests/check_mapped.py examples/xor/nand.txt build/xor/mapped.v
python3 tests/check_mapped.py examples/adder2/nand.txt build/adder2/mapped.v
```

The checker enumerates all 4 and 32 possible inputs respectively and
compares every output. It evaluates the mapped cell equations from the
configured Liberty file, including both outputs of a full adder. A mismatch
prints a failing input and returns a nonzero exit status. This test covers
Boolean functionality for scalar examples of up to 12 inputs. It does not
check delay, area or electrical constraints.
