# Validation of LeanSynth 1.8.0

See the [theorem replay protocol](theorem.md) for the optional path. Tables explicitly identified with an earlier version describe those archived measurements.

## Source checks

From a writable checkout on Linux, install the [build dependencies](../README.md#quick-start), Icarus Verilog for adapter simulation and ABC for independent combinational equivalence checks. The last two commands also require the pinned Lean toolchain and Lake dependencies.

```sh
make -j4
make check
python3 -B benchmarks/technology/verify.py
python3 -B benchmarks/rtl/verify.py
make check-lean check-rtl
make check-release
```

The [interface guide](compatibility.md) describes supported commands and project outputs. Regression tests exercise the shared technology settings, candidate extraction, optimization, resume and offline reports. The state tests check cell semantics and polarities. Memory tests cover incompatible contracts, depth and width composition, masks and read behavior. Integration tests cover the RTL boundary and project snapshots.

## Prebuilt installation

Run these checks in the extracted directory. The deployment tests include a register pipeline and a banked SRAM example.

```sh
sha256sum --quiet -c SHA256SUMS
./python3 tools/check_kernel.py
./python3 tools/test_deploy.py .
./python3 benchmarks/rtl/verify.py
./python3 benchmarks/epfl/verify.py
./python3 benchmarks/technology/verify.py
```

## Search validation

The [quality controller](quality.md) has independent tests for cell round trips, single and multiple corners, search initialization, physical netlists and project replay. Record actual candidate counts and the initialization cost alongside the decision limit.

## RTL experiments

The [1.8.0 results](../README.md#rtl-experiments) use XiangShan SystemVerilog modules `AddModule`, `RotateLeftShiftModule` and `ConditionalZeroModule`, and EPFL structural Verilog circuits `priority`, `router` and `int2float`. Each configuration used one single-threaded project per design, 48 decisions per target and the same SDC and SKY130 HD views. See the [multi-period commands](theorem.md#cross-period-comparison). This sample excludes whole-core assembly and external synthesis tools.

The `make check` target runs [the RTL results check](../benchmarks/rtl/verify.py). To check just the two README tables and figures against the measurements, run `python3 -B benchmarks/rtl/verify.py`. Add `--write` to regenerate the SVGs. The CSVs contain measurements for analysis. They do not include the source designs or gate-level netlists.

- [Runs](../benchmarks/rtl/runs.csv) contains one record for each of 30 projects. `full` uses `--theorem auto`, `exact`, `calibrate` and `archive` name the single **disabled** component, and `off` uses the default. CPU time includes initial candidates and export. Each project ran once, so small differences are sensitive to machine load. The number of initial and supplemental mappings can vary under the same decision limit. `identical_to_full` counts byte-identical original netlists. The CSV records counts from the netlist comparison.
- [Predictions](../benchmarks/rtl/predictions.csv) matches the first estimate by design, target and candidate input. Each row has a local identifier and lists the 1.8.0 configurations that actually mapped it in `mapped_by`. The four predictive configurations scored all 61 rows. The original cross-version analysis had 64 matched inputs, including three mapped only by 1.7.0. Excluding those three changes full-mode area MAPE from 10.58% to 10.56% and worst-corner delay MAPE from 8.60% to 8.92%. Compute each percentage as 100 times the mean of `abs(prediction / measurement - 1)`. This sample depends on which candidates reached mapping.
- [Selections](../benchmarks/rtl/selections.csv) pairs each original winner with its cross-period choice. `source_ns` identifies the search that produced that choice. Closure requires nonnegative setup and hold slack and no electrical violations across TT, SS and FF. The setup allowance is the target period less 2 ns each for input and output delay and 0.2 ns for uncertainty. The study rechecked changed netlists for equivalence and timing. The ordinary `retarget.csv` command output alone is a recommendation based on recorded measurements.

For the figure, group by design and retain nondominated pairs of cell area (µm²) and TT delay (ns), including timing misses. Independent OpenSTA measurements used a common 16 ns virtual clock, with TT delay equal to 11.8 ns minus setup slack. The 14 original and 13 reselected points describe the chosen outputs. The internal archive can include many more candidates and scores worst-corner delay.

## Replaying the public study

[Reproduction guide](../benchmarks/rtl/README.md) covers locked input hashes, the six periods and the five configurations. The [five-library archive](../benchmarks/technology/README.md) is an earlier experiment on EPFL with Yosys + ABC. Each reference comparison and its bounding box is recomputed solely from the two documented engines. The [bundled study](../benchmarks/epfl/README.md) uses a separate multi-corner objective.

## Proof and timing boundaries

The [Lean frontend guide](../lean/README.md) describes the circuit representations and transformations that have proofs. The Liberty mapper, state inference, memory contracts and emitted adapters are outside that proof audit. On stateful designs, the runtime check verifies the lowered combinational implementation and wrapper integrity. It does not prove sequential equivalence. Project timing stops at combinational boundaries. Use independent timing analysis with clock, macro and extracted interconnect models before signoff. See the [state guide](state.md) for the reported fields and assumptions.
