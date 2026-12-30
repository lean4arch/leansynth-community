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

## Reproduce a synthesis experiment

From a checkout, use Linux x86-64 with Python 3.10 or newer. No compiler is needed.
The first run fetches the published 1.8.0 binary archive and verifies its pinned SHA-256.
The signed release itself is unchanged. The additional demo commands live on the main branch.

```sh
./demo adder
./demo epfl
./demo pareto
```

- **adder** maps an eight-bit ripple adder at 16 ns. It checks all 131,072 input
  assignments against the source graph and integer addition with carry.
- **epfl** fetches [int2float](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038/random_control)
  under the upstream terms, checks its digest, lowers the RTL and maps at 8 ns.
  It checks the mapped design against the lowered reference for all 2,048 inputs.
- **pareto** explores a six-bit unsigned multiplier at 6, 7, 8, 10, 12 and 16 ns.
  It checks the selected implementation against all 4,096 products. See
  `project/pareto/frontier.csv` for the engine frontier and `project/reports/periods.csv`
  for per-period selections. Verification covers the selected implementation only.

All three runs use bundled SKY130 HD TT, SS and FF views, the release SDC, one
thread and 48 decisions per clock. Theorem mode is auto for epfl and pareto and
off for adder. Functional equivalence and meeting timing are separate checks.

Choose a fresh directory with `--output DIR`. Open `project/reports/index.html`
for the offline report. Only `observation.json` is intended for sharing after review.
Keep the project directory local. It can contain input paths and tool settings.
The temporary tool installation is removed when the run finishes. To run again,
start a new experiment. Keep the archive and, for epfl, int2float.v in the same
cache folder. Use `--cache DIR --offline` to bypass downloads. The default cache
is the leansynth-lab directory under the XDG cache root.

Alternatively, run **Reproduce a synthesis experiment** in the Actions tab of a
fork and download the observation artifact. Running an Action in a public fork
may disclose the triggering account. For a private run, use the local commands.
The original `./demo` command still uses the installed tool for the XOR example.
Use `./demo ./adder` for the original XOR demo with a directory named adder.
