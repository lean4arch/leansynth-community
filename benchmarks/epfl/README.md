# EPFL combinational circuits

[中文](README.zh-CN.md) · [Release checks](release_checks.csv) · [Reference runs](runs.csv) · [Per-period Pareto points](frontier.csv) · [Ablation results](ablation_summary.csv)

The [EPFL benchmark snapshot](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038) contains 10 arithmetic and 10 random/control circuits. This package provides measurements, checksums and scripts. Obtain the circuits separately under their original terms.

## What was measured

The 1.0.0 release checks cover ten runs. The single-period results and shared-budget ablations come from separate reference experiments. Each experiment allocates its search budget as follows.

| Dataset | Scope | Search budget |
| --- | --- | --- |
| [1.0.0 release checks](release_checks.csv) | Six periods for `ctrl` in full mode, four strategies at 16 ns for `dec` | 48 decisions per run |
| [Single-period reference](runs.csv) | 20 circuits × six periods | 48 decisions per circuit and period |
| [Shared-budget ablation](ablation.csv) | 20 circuits × four strategies, evaluated at six delay limits | 48 decisions per circuit and strategy, shared across the six periods |

The prebuilt 1.0.0 engine completed all ten release checks. For the seven full-mode runs, netlist hashes, area and timing matched the single-period reference. The wall times in `release_checks.csv` measure these individual runs on the test host. The three other runs exercise the switches that disable optimization features.

## Audit the tables

From the release root, run the following with Python 3.10 or newer. This check uses only the standard library.

```sh
python3 -B benchmarks/epfl/verify.py
```

The verifier checks the grid, identities, process corners, setup and hold slacks, power totals and Pareto order. It recomputes the feasible choices and geometric means in the ablation summary. Independent reproduction of the measured hashes requires the corresponding designs and tools.

## Single-period reference

Each circuit ran separately at 8, 12, 16, 20, 32 and 64 ns using the online prior. Every decision can add up to three candidates. Local search stops after at most 320 trials or 8 seconds. Graph size and host load can affect the number of trials. The 120 runs executed 5,760 decisions and produced 3,064 per-period Pareto points.

| Period (ns) | 8 | 12 | 16 | 20 | 32 | 64 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Closed | 10 | 10 | 13 | 13 | 15 | 16 | 77 / 120 |

The clock period overrides the default in `src/block.sdc`. Input and output delay each consume 2 ns and setup uncertainty consumes 0.2 ns. Hold uncertainty is 0.05 ns, input slew 0.1 ns and output load 0.02 pF. Area is standard-cell area in µm². The internal timing engine uses the bundled SKY130 HD TT, SS and FF timing views. Worst delay is the maximum of the three corners. The [frontier](frontier.csv) minimizes area and delay in each submitted population after rejecting negative hold slack and electrical violations. A frontier point may miss setup. Closure also requires nonnegative setup slack.

## Replay from public inputs

Use Linux x86-64. For a source build, prepare the native helpers and Lean frontend as described in the release guide. A prebuilt installation supplies both. With scripts from the source tree and a separate prebuilt engine, append `--root /path/to/LeanSynth` to each replay command. Use a fresh output directory each time.

```sh
git clone https://github.com/lsils/benchmarks.git build/epfl-src
git -C build/epfl-src checkout --detach 82d8cc6910419298e713a46644ed59fd3df53038
python3 -B benchmarks/epfl/replay.py prepare build/epfl-src build/epfl-inputs --jobs 4
python3 -B benchmarks/epfl/replay.py run build/epfl-inputs build/epfl-one --design ctrl --period 16
python3 -B benchmarks/epfl/replay.py run build/epfl-inputs build/epfl-full --jobs 4
```

The adapter checks the binary AIGER files against [inputs.csv](inputs.csv) and reconstructs scalar RTL in port order. The Lean frontend optimizes the design at 20 ns with area recovery enabled, a work limit of 200,000,000 and the TT, SS and FF libraries in that order. The adapter verifies the digest of the optimized `native/reference_nand.v` before calling `block`. Skipping input optimization changes the reference input. Use trusted files and allow disk space for all intermediate candidates.

Each job writes `<design>/<period>/<variant>/result` and a log. In the output directory, `runs.csv` records the selected design and elapsed time from a local monotonic clock. For full mode, `matches_reference_output` is 1 if the netlist hash matches the single-period reference and 0 otherwise. The field is empty for other strategies.

Use a new output directory and add `--ablate` to `run` to execute four strategies for each circuit and period, up to 480 independent jobs. Each job receives its own 48 decisions. To reproduce the shared-budget comparison below, use `verify.py` to recompute the choices from the supplied joint frontiers.

## Shared-budget ablation

For each circuit the four strategies started from the same candidate pool. Each strategy shared 48 decisions across six periods. Selected netlists underwent equivalence checks and independent three-corner static timing analysis. The [2,374 Pareto points](ablation_frontier.csv) combine the six periods for each circuit and strategy. The `source_period_ns` field identifies the period that produced a point.

For each of the [480 delay-limit queries](ablation.csv), the selected point minimizes area subject to delay ≤ period − 4.2 ns, with 0.000001 ns numerical tolerance. Area, delay and digest are empty when no point satisfies the limit.

| Variant | Disabled feature | Minimum area at the limit | Minimum delay |
| --- | --- | ---: | ---: |
| no_critical | Critical-path restructuring | −0.001546% | −0.465320% |
| no_compete | Adaptive mapper competition | −0.000385% | −0.010573% |
| no_both | Both features | −0.001330% | −0.588991% |

Each change is 100 × (geometric mean of full / disabled − 1). Minimum area uses 77 jointly feasible queries out of 120. Minimum delay uses all 20 designs with no area limit. Negative means smaller. For example, compared with no_critical, the fastest delay improved on 7 designs, tied on 4 and worsened on 9. Ratios within 10⁻⁷ of one count as ties. The sign of an average does not imply improvement on every circuit.

## Optional power check

OpenSTA 3.1.0 measured TT power on the delivered netlists with the full SKY130 HD 25 °C, 1.80 V Liberty file, SHA-256 `ec0e1067a35c8bf20b11e58d1e8ac53326067e4dac84a125cc1b917a3518d0d9`. Supply this file separately. The bundled timing views omit power tables. Use the emitted SDC, input activity 0.1 transitions per cycle, duty 0.5 and virtual clock native_clk. The table retains the warning count for each estimate. Vectorless power excludes routed parasitics and actual application activity. Treat it as a comparative estimate, including for cases that miss timing.

```sh
export DESIGN_DIR="$PWD/build/epfl-one/ctrl/16/full/result"
export TT_LIBERTY=/path/to/tt.lib
export TOP=$(python3 -c 'import json,os; print(json.load(open(os.path.join(os.environ["DESIGN_DIR"],"choice.json")))["name"])')
sta -no_init -exit benchmarks/epfl/power.tcl
```
