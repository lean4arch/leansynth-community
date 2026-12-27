# Command line and projects

Explicit Liberty views default to [adaptive search](quality.md). Choose `--effort quality` for a decision limit or `--effort fast` for an evaluation limit. Use `effort = "quality"` or `effort = "fast"` in the TOML `[search]` section.

For public entry points, JSON fields, exit codes and project checkpoints, see
[the 1.x interface policy](compatibility.md).

Run `./leansynth --help` to list commands or `./leansynth <command> --help` to inspect options. In a source checkout, build native helpers with `make -j4`. Add `make lean` for RTL or structural JSON. The prebuilt package includes both. The Bash launcher locates the installation independently of the current working directory. In a source checkout, set `PYTHON` to choose the interpreter.

## Commands

| Invocation | Purpose |
| --- | --- |
| `doctor [--strict]` | Inspect prerequisites. A missing optional frontend or ABC does not block NAND synthesis. |
| `prepare` | Build the polishing helper and timing tables after `make tools` in a source checkout. The prebuilt package checks its bundled cache. |
| `block INPUT OUT --period 16` | Map a native NAND graph for one clock period. Choose `--steps 32` or `--steps 48`. |
| `synth INPUT... --output OUT` | Map RTL, a native NAND graph or a structural JSON design and publish a project. Add `--top TOP` for RTL. |
| `explore INPUT... --periods 8 12 16 20 32 64 --threads 3 -o OUT` | Run an independent search for each period and merge the measured frontiers. |
| `run [leansynth.toml]` | Load a project and apply explicit command-line overrides. |
| `resume OUT [--budget 30m]` | Validate the checkpoint and run missing periods. Omit the budget to allow all remaining periods to start. |
| `optimize OUT --output NEXT` | Seed a new search with the selected period's candidate population. |
| `candidate OUT SHA --sta --verify` | Check an individual frontier netlist without changing the selected result. |
| `sta OUT` | Recompute every configured timing corner and compare with the selected measurement. |
| `verify OUT` | Check the stored NAND image against mapped cells. See [scope and methods](analysis.md). |
| `report OUT [--embed-netlists] [--open]` | Rebuild the offline report. Embedding includes the netlists themselves, up to 32 MiB. |
| `compare LEFT RIGHT` | Compare constraints, selected metrics, digests and two-way Pareto coverage for block or project directories. |
| `train MODEL OUT1 OUT2 ...` | Fit a graph prior for the dedicated SKY130 HD engine or a [transfer policy](technology.md#compare-runs-and-train-a-prior) for the library-independent mapper. Keep the two training sets separate. |
| `gui [WORKSPACE] [--port 8765] [--no-open]` | Open the [local browser interface](web.md). |

```sh
./leansynth synth lean/examples/selector.sv --top selector --technology sky130hd \
    --sdc src/block.sdc --period 16 --effort high --objective balanced --verify -o build/select
./leansynth synth examples/adder2/nand.txt --period 12 --minimize area -o build/area
./leansynth synth examples/adder2/nand.txt --max-area 45 --minimize delay -o build/fast
./leansynth explore examples/adder2/nand.txt --periods 8 12 16 20 32 64 \
    --budget 30m --objective pareto --threads 3 --max-candidates 144 -o build/front
```

## Input and configuration

See the [runnable TOML example](../examples/leansynth.toml). TOML paths and sorted source globs are relative to the configuration file. CLI paths are relative to the invoking directory. For combinational logic, supply one native `nand.txt` or `reference_nand.v`, or supported Verilog/SystemVerilog sources with `--top`. The [Lean frontend](../lean/README.md) reads the concatenated RTL in list order. For stateful designs, see [registers and SRAMs](#registers-and-srams). Only use trusted projects and artifacts.

* `[design]` accepts `top`, `sources`, `output`, `include` and `define`. For combinational RTL, use arrays such as `include = ["rtl/include"]` and `define = ["ENABLE", "WIDTH=8"]`. The CLI accepts repeated `-I DIR` and `-D MACRO` options on `synth` and `explore` for this input type. The default output is `build/synth`. Each new run needs a new directory.
* `[technology]` selects the bundled `library = "sky130hd"` or [explicit Liberty views](technology.md), including compressed and split files. Use repeated `--corner NAME=FILE` options with the same name to combine split libraries in one corner. Repeating `--liberty FILE` creates separate corners. The library-independent mapper uses the first corner for area.
* `[constraints]` accepts `sdc`, either `period` or `periods` in ns, and optional `max_area` in the library’s area units (µm² for the bundled profile). An explicit period overrides the source clock. Otherwise the SDC defines the period, 20 ns in the bundled [block constraints](../src/block.sdc). At 16 ns the default data allowance is 11.8 ns.
* `[search]` accepts `effort`, `steps`, `max_candidates`, `objective`, `threads`, `budget`, `model` and `variant`. The default variant is `full`.
* `[verification]` supports booleans `equivalence` and `require_timing`. They correspond to `--verify` and `--require-timing`.

## Select a search variant

Use `--variant` with `synth`, `explore` or `block`. For `run`, set `variant` in the project's `[search]` table. Both `resume` and `optimize` keep the project's variant. Start a new project to compare variants.

* Both engines accept `no_critical` to disable critical-path rewrites, `no_compete` to disable adaptive competition and `no_both` to disable both. In the [dedicated SKY130 HD engine](architecture.md#budget-and-candidate-selection), competition selects between neural mappers.
* With explicit Liberty views or a stateful design, `no_sharing` disables paired rewrites of shared logic and `no_recovery` disables [area recovery](recovery.md). In this flow, `no_compete` uses the balanced mapping policy, a fixed operation schedule and the most recent ordinary cover as the parent for edits.

For example, the following command disables sharing rewrites while keeping the same library views for both periods.

```sh
./leansynth explore examples/adder2/nand.txt --periods 12 16 --steps 48 \
    --corner tt=src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib \
    --variant no_sharing --verify -o build/no-sharing
```

See [the search guide](search.md) for a controlled comparison with `full` and all four individual ablations. Measurement procedures and experimental results are in [the technology benchmarks](../benchmarks/technology/README.md).

## Registers and SRAMs

Use one preprocessed ANSI-style RTL module with `--top`, or one structural JSON file with a `top` field. The [state frontend](state.md) recognizes a restricted set of flip-flop, latch and synchronous memory patterns. Use JSON for integrated clock gates, masked writes or multiple memory ports. The library-independent mapper handles the combinational portion. It defaults to the bundled SKY130 HD views. Supply compatible state cells in every corner when using other views.

```sh
./leansynth synth examples/state/pipeline.json --period 16 --verify -o build/pipeline
./leansynth synth examples/state/scratchpad.json --period 16 \
    --macro examples/state/demo_banked_macro.json --verify -o build/banked
./leansynth --json sta build/banked
./leansynth --json verify build/banked
```

For SRAMs, supply one or more `--macro FILE` options on `synth`, `explore` or `run`. Each file describes candidate macros in JSON or a [compatible Liberty memory view](state.md#describe-an-sram). An explicit list replaces the configured list. Use `-D` only for combinational RTL preprocessor definitions.

To reproduce the banked example through `run`, save the following as `ram.toml` in the package root and execute `./leansynth run ram.toml`.

```toml
[design]
sources = ["examples/state/scratchpad.json"]
output = "build/banked-project"

[technology]
library = "sky130hd"
macros = ["examples/state/demo_banked_macro.json"]

[constraints]
period = 16

[verification]
equivalence = true
```

Read `reports/binding.json` alongside `netlist/mapped.v`. The wrapper can include adapter expressions and bank selection logic. See [state and memory checks](analysis.md#state-and-memory-checks) for what the reported area covers. The SRAM contract defines expected behavior and ports. Simulation and implementation require matching models and physical views.

**Timing covers only the combinational boundaries.** Inspect `boundary_constraints_met` for these checks. When `timing_applicable` is false, there are no active combinational endpoints and `boundary_constraints_met` is null. The summary sets `full_timing_checked` and `meets_constraints` to false. Use an independent sequential timing check for closure. A passing `verify` confirms the boundary logic and wrapper integrity, with `sequential_equivalence = false`.

## What a budget means

Each period has its own action budget. The default limit is 48. Legacy `standard` and `high` select 32 and 48 steps, respectively. For explicit views both legacy settings select fast search. An explicit `--steps` from 32 through 48 overrides the project effort. The project driver limits the number of decisions to the smaller of the requested steps and the integer part of `max_candidates / 3`. At least 96 slots are required. For example, `--steps 48 --max-candidates 120` allows up to 40 decisions per period.

The quality controller and the dedicated engine generate initial structures and mappings before counting decisions. Each decision can submit up to three candidates, and the search may exhaust legal actions early. In fast mode, each step scores a cover, a local edit or an imported implementation of the combinational graph. A failed edit can trigger a fresh cover or a repeat measurement of an imported parent. The binding stays fixed across the search. See [candidate order and budget](search.md#candidate-order-and-budget).

Use `--threads` to limit how many periods run concurrently. Decisions within one period run in sequence. A time budget in seconds, minutes or hours controls when new periods can start. The scheduler starts the initial group, then estimates the cost of another period from completed jobs. A running period may finish after the budget expires. A partial result lists the clocks that finished.

Use `resume` to keep validated periods and restart incomplete ones in new attempt directories. The checkpoint records progress at period boundaries. Keep the same model and environment overrides. Incremental runs need access to their parent project until they finish.

## Choosing an implementation

An objective and area cap select among retained candidates after search. They leave the search reward unchanged. With no area cap, `balanced` and `pareto` keep the engine's choice for each period. An area cap or an explicit `area` or `delay` objective makes the driver rank the candidates in each period's `points.csv`.

The driver first minimizes electrical violations, then hold shortfall, then excess area above the optional cap. It breaks remaining ties according to the objective.

* `delay` favors the lowest worst-case delay, then area.
* `area`, `balanced` and `pareto` favor the smallest setup shortfall, then area, then worst-case delay.

The driver applies this ranking across the per-period choices in `reports/periods.csv` to select the top-level netlist. Check the selected period, `area_met` and `meets_constraints` before using the result.

The published Pareto frontier combines submitted candidates from all completed periods. It contains nondominated area–delay points that pass hold and electrical checks. A frontier point can still miss setup or exceed the requested area cap.

## Analyze another frontier point

Choose an entry by its full lowercase SHA-256 in `pareto/frontier.csv`.
This example takes the first published point of the bundled adder sweep.

```sh
./leansynth run examples/leansynth.toml -o build/grid
key=$(awk -F, 'NR==1 {split($0,h,",")} NR==2 {for (i in h) if (h[i]=="candidate") print $i}' build/grid/pareto/frontier.csv)
./leansynth --json candidate build/grid "$key" --sta --verify
./leansynth optimize build/grid --candidate "$key" -o build/refined --steps 32 --verify
```

Choose at least one of `--sta` and `--verify` for `candidate`. The command
checks the original project and period checkpoint, verifies membership of
the submitted population, and checks the hash of the exported netlist.
Results go to `reports/candidates/<sha256>/timing.json` and
`reports/candidates/<sha256>/verification.json` for the requested checks.
The original selection and its results remain unchanged.

With `optimize --candidate`, the requested point seeds a new single-period
search in a separate directory. Its summary records `seed_sha256`.
Keep that directory intact. Resume checks the saved seed's netlist,
summary and population digests.

## Output and automation

```text
design/          stored NAND, SDC and optional RTL lowering
runs/            native block output for each period
netlist/mapped.v exported selected netlist
reports/         index.html, summary.json, timing.json, timing.rpt, area.rpt, periods.csv
pareto/          frontier.csv and candidates/<sha256>.v
verification/    result.json
checkpoints/     project settings, period digests and selected engine
logs/            frontend and per-period progress
```

The project root also holds `mapped.v`, `choice.json`, `summary.json`, `points.csv`, `pareto.csv` and `schedule.csv`. The `block` command writes a flat directory with the built-in profile and a project with explicit libraries. Keep complete output directories for training or refinement. To change a library, corner set or macro binding, start a new project. Both `resume` and `optimize` use the saved design and technology.

The `compare` command computes right minus left, flags differences in source images, constraints, variants and budget metadata, and counts how many points each frontier weakly dominates on the other. In an ablation, expect `checks.variant` and `matched` to be false. Inspect all other comparison fields. Overlapping periods can execute concurrently, so summed engine seconds can exceed elapsed wall time. Timings in the summary stop before HTML rendering. Measure total CLI latency externally to include launch and report generation.

Use `--json` for one JSON result on stdout. Progress and diagnostics go to stderr. Use `--quiet`, `--verbose`, `--log-level debug|info|warning|error` and `--no-color` for terminal control. Help and version are informational. See [Python and Tcl](api.md) for structured errors.

| Exit code | Meaning |
| ---: | --- |
| 0 | Command completed. Inspect constraint status even on success. |
| 2 | Invalid inputs, prerequisites or execution failure. Check the diagnostic and period log. |
| 3 | Missed explicit area cap or required timing/electrical checks. Boundary-only timing cannot satisfy `--require-timing`. |
| 4 | Requested equivalence failed or could not be established. |
| 5 | Time admission stopped before all periods completed. |
| 130 | Interrupted. Use `resume` if the project checkpoint exists. |

A failed verification takes priority over limits, and limits take priority over partial completion. Read the result's `status`, `periods`, `area_met`, `meets_constraints` and `verification` together. Independent signoff and power estimates are outside this flow.
