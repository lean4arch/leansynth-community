# Adaptive search with explicit Liberty views

[Theorem options and replay](theorem.md)

[简体中文](quality.zh-CN.md) · [Projects](projects.md) · [Libraries](technology.md)

When you supply Liberty views, the default combinational search uses **quality**. Each period runs in a separate process. The controller uses the input graph, constraints, library data and optional local prior. Library labels are metadata. Archived benchmark results, reference netlists and external STA observations are kept outside the search.

## Select the search mode

```sh
make -j4 generic
./leansynth synth examples/adder2/nand.txt --period 16 \
  --liberty "$LIB" --effort quality --steps 48 --verify -o build/quality
./leansynth synth examples/adder2/nand.txt --period 16 \
  --liberty "$LIB" --effort fast --steps 48 --verify -o build/fast
./leansynth sta build/quality
```

| Mode | Unit | Default limit | Initial candidates |
|---|---|---:|---|
| `quality` | One decision, producing zero to three children | 48 | Generated before the first decision and included in runtime |
| `fast` | One evaluated implementation | 48 | Counted against the evaluation limit |

For explicit libraries, `standard` and `high` retain their original fast budgets of 32 and 48 evaluations. Existing commands using the bundled technology continue to work. If the graph lacks binary cuts or the technology lacks a usable basis of inverter, buffer and binary logic, check `direct_cover` for the reason the general cover mapper was selected. Report CPU and elapsed time, hardware, concurrency, cache state and actual evaluations alongside step counts.

Use the Web search mode, TOML `search.effort`, Python `effort="quality"` or Tcl `--effort quality` for the same behavior. Legacy `policy.json` models use fast search. Adaptive priors use `deploy.json` and `calibration.json`. Incremental optimization inherits the parent's search mode, validates technology, constraints and input identities and retimes the parent.

## Inspect a run

1. The [technology snapshot](../src/techcontext.py) binds the libraries before loading search modules. Keep project directories private when sharing is restricted. `design/characterization` contains decompressed copies of input Liberty data.
2. The [cell catalog](../src/cellcontext.py) uses output truth tables and input permutations to associate physical cells and pins with logical roles. An unavailable complex gate may be decomposed or skipped.
3. [Initialization](../src/lean89.py) explores covers, cuts, arithmetic and sharing before the [controller](../src/search89.py) starts. Nondominated candidates and period winners at decisions 20 and 32 remain eligible for submission. Decisions 33 through 48 use measured gains to choose structural edits and mapping actions.
4. The [timing backend](../src/timingcontext.py) retains rise and fall capacitances, timing arcs and NLDM tables. The three-lane phase mapper duplicates lanes for fewer views and uses conservative groups for more. Scoring and independent replay use all actual corners. Sequential cells, SRAM and combinational boundaries retain their binding contracts. Full-chip timing requires separate STA.
5. Inspect `points.csv`, `schedule.csv`, `early.csv`, `checkpoint.csv`, `submitted.csv` and `complete89.json` in `runs/p0/quality/`. Use `runs/p0/mapped.v` and the top-level `mapped.v` for the physical netlists. The search may end early if all eligible action and parent pairs are exhausted.

## Single removals

| `--variant` | Mechanism removed |
|---|---|
| `no_seeds` | Expanded initial pool. The basic cover and subsequent structural edits remain. |
| `no_path` | Protected early search policy |
| `no_reward` | Late fixed-area reward. Basic area and timing gains remain. |
| `no_critical` | Late critical-path restructuring and follow-up actions |
| `no_sharing` | Dedicated shared-logic actions |
| `no_recovery` | Dedicated area recovery under a delay limit |
| `no_compete` | Online competition between mappers |

The controller can spend the released decisions on other actions. A removal measures the net effect on the complete search. Cell identity, timing and export are checked separately through renaming, corner-count and netlist round-trip tests.

## Read an area–delay comparison

Hold the input, constraints, libraries and target periods fixed. Use one selected netlist per period and an independent typical-corner observer. Pair hypervolumes only when all six periods have measurements. A reference point is covered if at least one measured implementation satisfies both its area and delay limits simultaneously. Report timeouts and missing results separately.
