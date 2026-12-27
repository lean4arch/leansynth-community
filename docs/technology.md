# Mapping with Liberty libraries

Explicit Liberty views default to [adaptive search](quality.md). Choose `--effort quality` for a decision limit or `--effort fast` for an evaluation limit. Stored projects include decompressed Liberty views under `design/characterization`. Check library redistribution terms before sharing projects.

LeanSynth can map one design into different standard-cell libraries without rebuilding the tool. Supply the Liberty timing and logic views for the target cells. The mapper reads the cell functions, pin names, area, timing tables and electrical limits from these files. It needs no PDK installation or process-specific cell-name dictionary.

## Try an explicit library

Run these commands from the package root. The prebuilt package is ready to use. In a source checkout, run `make` first. For explicit Liberty targets alone, `make generic` builds just the independent mapper. RTL input also requires the RTL frontend, built with `make lean`. This example uses a supplied NAND graph and the included SKY130 HD views.

Save the following as `technology.toml` at the package root.

```toml
[technology]
name = "hd_demo"

[[technology.corners]]
name = "tt"
liberty = "src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib"

[[technology.corners]]
name = "ss"
liberty = "src/nldm/sky130_fd_sc_hd__ss_100C_1v60.lib"

[[technology.corners]]
name = "ff"
liberty = "src/nldm/sky130_fd_sc_hd__ff_n40C_1v95.lib"
```

```sh
./leansynth synth examples/adder2/nand.txt --technology technology.toml \
    --period 16 --verify -o build/adder
./leansynth --json sta build/adder
./leansynth --json verify build/adder
```

Use a fresh output directory for each synthesis run. Open `build/adder/reports/index.html` and check the three corner names, setup and hold slack, electrical violations and equivalence status. A completed search can still miss its constraints. Use `--require-timing` when a timing miss must fail a batch job.

## Choose a profile or supply files

For a combinational design with no technology selection, LeanSynth uses the bundled `sky130hd` profile and its dedicated search engine. **Explicit Liberty files select the library-independent mapper**, including when the files describe SKY130 HD. The two engines have different search spaces and can produce different netlists.

Supported stateful designs always use the library-independent mapper for their combinational logic. If you omit the technology selection, LeanSynth supplies the three bundled SKY130 HD views. Memory instances also need compatible [macro descriptions](#registers-and-memories).

Choose one form on `synth`, `explore`, `block` or `run`.

| Selection | Interpretation |
| --- | --- |
| `--technology sky130hd` | Built-in profile with three SKY130 HD views |
| `--technology technology.toml` | File defining explicit views. Only `sky130hd` is a built-in name |
| `--liberty a.lib --liberty b.lib.gz` | Two corners, `corner1` and `corner2`, with one file each |
| `--corner tt=a.lib --corner tt=b.lib.gz` | Two parts of a single corner named `tt` |
| `--corner tt=a.lib --corner ss=b.lib.gz` | Two distinct corners named `tt` and `ss` |

The optional `--technology-name` labels a `--liberty` or `--corner` selection. It defaults to `custom` and has no effect on the mapping algorithm. Use names of 1–96 ASCII letters, digits, underscores, periods, plus signs or hyphens. Start with a letter, digit or underscore.

Command-line paths resolve from the working directory. TOML paths resolve from the file that contains them. A standalone technology file contains only `[technology]` and its views. For a [project](projects.md), embed the same table in `leansynth.toml` or reference a standalone file with `library = "technology.toml"` under `[technology]`. A standalone file must define its views directly. A command-line technology selection on `run` overrides the project's selection.

**Corner grouping matters.** A top-level `liberty = ["a.lib", "b.lib"]` under `[technology]` creates two corners. The same list inside one `[[technology.corners]]` joins two disjoint sets of cells. Within each corner, supply matching process, voltage, temperature and cell-family revisions. LeanSynth uses your grouping and checks duplicate cell names. It does not infer operating conditions from filenames.

Across corners the mapper keeps only common cell names with the same input pins, output pins and Boolean functions. Pin declaration order may differ. Each retained cell has a separate timing and load model in every corner. The first corner supplies area, so put the nominal view first and check that all views describe the same physical cells.

The [Python and Tcl APIs](api.md#select-a-technology) accept the same profile, file lists and named groups. The [Web GUI](web.md#select-library-files) accepts workspace-relative paths under **New run → Technology library**. For split files, enter one `NAME=FILE` per line under **Named corners**. Use the CLI for external paths, custom constraints or a trained model.

## Five public library examples

The following examples use one nominal corner per target. Place the indicated public Liberty files in the illustrated `lib/` subdirectories or substitute your own paths. Obtain the files under their respective licenses. LeanSynth does not download libraries. The bundled SKY130 HD example above can be used independently.

### SKY130 HD and SKY130 HS

Each command selects its own 1.8 V, 25 °C view. Keep the high-density and high-speed cell families in separate runs.

```sh
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --technology-name sky130hd --corner tt=lib/sky130hd/sky130_fd_sc_hd__tt_025C_1v80.lib \
    -o build/hd
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --technology-name sky130hs --corner tt=lib/sky130hs/sky130_fd_sc_hs__tt_025C_1v80.lib \
    -o build/hs
```

For a second HS temperature, add `--corner tt100=lib/sky130hs/sky130_fd_sc_hs__tt_100C_1v80.lib` to the HS command. Both temperatures use typical process.

### GF180MCU

This example targets the 9-track, 5 V standard-cell family. Gzip files can be used directly.

```sh
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --technology-name gf180 --corner tt=lib/gf180/gf180mcu_fd_sc_mcu9t5v0__tt_025C_5v00.lib.gz \
    -o build/gf180
```

For a three-corner run, append both `--corner ss=lib/gf180/gf180mcu_fd_sc_mcu9t5v0__ss_125C_4v50.lib.gz` and `--corner ff=lib/gf180/gf180mcu_fd_sc_mcu9t5v0__ff_n40C_5v50.lib.gz`. Keep the same cell family throughout.

### Nangate45

The typical view is a single file. Only this operating point is measured.

```sh
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --technology-name nangate45 --corner tt=lib/nangate45/NangateOpenCellLibrary_typical.lib \
    -o build/nangate45
```

### ASAP7

The RVT library distributes combinational cells across four files. Save the following as `asap7.toml` at the package root. The four paths belong to **one** corner.

```toml
[technology]
name = "asap7"

[[technology.corners]]
name = "tt"
liberty = [
  "lib/asap7/asap7sc7p5t_AO_RVT_TT_nldm_211120.lib.gz",
  "lib/asap7/asap7sc7p5t_INVBUF_RVT_TT_nldm_220122.lib.gz",
  "lib/asap7/asap7sc7p5t_OA_RVT_TT_nldm_211120.lib.gz",
  "lib/asap7/asap7sc7p5t_SIMPLE_RVT_TT_nldm_211120.lib.gz",
]
```

```sh
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --technology asap7.toml -o build/asap7
```

To add SS or FF, append one `[[technology.corners]]` table per corner with the matching AO, INVBUF, OA and SIMPLE files. Select exactly one compatible revision for each part. Supplying each part as an independent corner can leave the mapper with no common cells.

## Which cells can the mapper use?

The generic mapper accepts combinational cells with **one to six scalar inputs and one or more nonconstant outputs**. A six-input function occupies 64 truth-table rows. The reader can parse Boolean expressions with up to 12 inputs, so the common database can include cells outside the mapping range. Zero-input cells, cells with any constant output and cells wider than six inputs stay out of the native cut library.

Use simple identifiers for cells and pins. The Boolean reader supports parentheses, constants, prefix and postfix inversion, AND including implicit conjunction, OR and XOR. The mapper needs an inverter or a gate that inverts with tied inputs, plus enough logic to cover the design. An inverter and a two-input NAND are a useful minimum.

Matching uses functions and connectivity. For example, a pair of three-input cuts with functions `A ^ B ^ C` and `(A & B) | (A & C) | (B & C)` can share one physical cell if both match under the **same** input permutation and polarities. A half adder needs the two-input XOR and AND functions. Cell names, design names and output pin names play no role in recognizing these patterns. Search keeps a bounded set of cuts, so the presence of an eligible cell does not guarantee selection.

Every emitted instance connects its named input and output pins. A single used output of a multi-output cell is legal. The other outputs connect to distinct, declared wires with no consumers. The mapper charges the full cell area and each physical input capacitance once. Each used output has its own load, timing arcs, transition and fanout limits. For example, a two-output cell driving two independent nets contributes one instance and two driven outputs.

## Search with library cells

The [library-independent search](search.md) builds ordinary mappings and evaluates changes to measured implementations. Critical-path restructuring and paired sharing rewrites use the available cell functions, pin assignments and measured input arrivals. [Area recovery](recovery.md) accounts for the references and loads that survive each local replacement. The scheduler adapts its choices using measured results across the configured corners.

Use `--variant full` for the complete search. For one change at a time, use `no_critical`, `no_sharing`, `no_recovery` or `no_compete`. The combined `no_both` option disables critical-path rewrites and competition. A sharing ablation still permits multi-output cell matches during ordinary mapping. See [candidate order and budget](search.md#candidate-order-and-budget) for the scheduling rules.

## Interpret timing and area

| Quantity | Interpretation |
| --- | --- |
| Time and transition | Normalized to ns from Liberty `time_unit`. The default is 1 ns |
| Load and pin capacitance | Normalized to pF from `capacitive_load_unit`. The default is 1 pF. The larger rise or fall input capacitance is used |
| Area | Sum of physical instance areas in the first corner's native units. Interpret `area_um2` in µm² only if the library uses those units |
| Electrical violations | Output capacitance, transition and fanout checks across corners, using the tighter applicable design and library limits |

Each output needs timing arcs from every input on which its Boolean function depends. Each combinational arc needs `cell_rise`, `cell_fall`, `rise_transition` and `fall_transition` tables. The reader accepts scalar and one- or two-dimensional NLDM data with slew and load axes. Timing uses interpolation within the characterized range and linear extrapolation outside it, with negative results clamped to zero. Conditional arcs are evaluated without path sensitization.

Inspect `reports/timing.json` to see how a cover was measured. Each row in `corners` describes the combinational subnetwork at that operating point.

| Field | Interpretation |
| --- | --- |
| `logic` | Physical combinational instances |
| `driven_outputs` | Used cell outputs, excluding open wires and primary inputs |
| `multi_output_cells` | Instances that have multiple available output pins, even if only one is used |
| `wide_cells` | Instances with five or six physical inputs |
| `extrapolations` | Table lookups outside the characterized range. Inspect extreme loads and slews |

The `critical_path` and `hold_path` records identify the instance and `output_pin` for each cell stage. The two paths can use different pins and corners. The combinational reader excludes state elements, bus or three-state cells, `dont_use` entries and cells with missing area, unsupported functions or incomplete timing. See `design/technology.json` for common database counts and rejection reasons. Separate readers handle supported state and memory elements.

## Registers and memories

For supported stateful RTL, provide `--top`. A structural JSON design supplies its own `top`. Use `--macro FILE` once per memory description or list files under `[technology].macros`. The list accepts JSON contracts and compatible Liberty files, including `.lib.gz`. Explicit macro arguments replace the configured list. See [state binding](state.md) for supported structures and [Python and Tcl examples](api.md#bind-memory-macros) for reusable configurations.

The summary adds `state_area` and `macro_area` from `state_summary` to the mapped combinational area. Supply consistent area units for the standard cells and macro contracts. Inspect `residual_adapters` and `selector_register_bits` for implementation work outside the characterized cell totals. Timing covers **combinational boundaries only**. The reported setup and hold margins do not establish register or SRAM timing closure.

All timing estimates use ideal interconnect. The analysis excludes parasitic extraction, CCS and statistical timing, power analysis and physical signoff.

## Compare runs and train a prior

Use a common input, SDC, period grid, search budget and verification protocol. For example, this sweep gives each period 48 actions and schedules up to two periods concurrently.

```sh
./leansynth explore examples/adder2/nand.txt --technology asap7.toml \
    --periods 8 12 16 20 32 64 --steps 48 --threads 2 --verify \
    -o build/asap7-sweep
```

Repeat with the other explicit nominal views in separate output directories. For a custom SDC, pass the same `--sdc` file each time. Compare mapper changes **within** a fixed technology and corner set. Raw delay and area across different libraries also reflect cell geometry, operating conditions and characterization. Check feasibility separately from the [area–delay frontier](search.md#read-the-results). See the [technology benchmarks](../benchmarks/technology/README.md) for the experimental setup and results.

The generic mapper learns online among six ordinary mapping policies, `area`, `balanced`, `speed`, `drive`, `sharing` and `compact`. It starts with equal estimates unless given a transfer policy. Rewards use relative area and delay, timing and electrical penalties, and improvements over reference covers when competition is enabled. To initialize a future search from the first example and a second input, run the following commands.

```sh
./leansynth synth examples/xor/nand.txt --technology technology.toml \
    --period 16 --verify -o build/xor
./leansynth train build/policy build/adder build/xor
./leansynth optimize build/adder --model build/policy --verify -o build/refined
```

Training checks saved digests and needs at least two distinct input graphs or two distinct technology digests. Each run must record at least two distinct mapping policies in the `arm` column of `schedule.csv`. Runs with `no_compete` or `no_both` use only the balanced policy and cannot supply this diversity. A project contributes its selected period. To include more periods, supply individual engine directories under `runs/`. Include each technology, input and period combination only once.

The trainer groups recorded rewards by mapping policy. An edited candidate carries its parent's policy label. The trainer normalizes rewards within each run, then averages periods per input, inputs per technology and technologies equally. The resulting `policy.json` stores six bounded initial estimates, counts and a checksum. Design and process identifiers are used only for grouping. The mapper still explores each policy when competition is enabled. The refinement above demonstrates usage on training data. Evaluate generalization on held-out designs or technologies with the same search budget.

Pass the **directory** containing `policy.json` to `--model` on a new explicit-library run to transfer the policy. The built-in SKY130 HD engine uses a separate graph prior with `deploy.json` and `calibration.json`. Keep training runs and model directories separate for the two engines.

## Replay and storage

The explicit-library project records the compiled tables in `design/library.db`, logic in `design/logic.json` and provenance in `design/technology.json`. Its `technology_sha256` depends on the reader schema, ordered corner names and ordered file hashes. Moving identical files preserves the digest. Reordering corners or recompressing a library can change it.

`sta` reads the selected netlist back and checks every named pin of each emitted cell, including unused outputs. It recomputes timing and area against the saved tables and constraints and checks the recorded metrics. `resume` and `optimize` retain the saved technology. To change files or corners, start a new synthesis or sweep.

`verify` checks the mapped combinational logic against the lowered NAND graph. A proof by [cut composition](architecture.md#checking-an-emitted-cover) checks every used output independently. The number of checked cuts can exceed the physical instance count. The verifier can also use `yosys-abc` or `berkeley-abc` on larger graphs. An `unverified` result is inconclusive.

For repeated runs, set `LEANSYNTH_TECH_CACHE` to a private, writable directory to reuse parsed libraries. The cache is optional. Both the cache and project outputs can contain characterized library data. Observe the library's redistribution terms when sharing results.
