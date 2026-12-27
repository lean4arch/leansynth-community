# Checking a synthesis result

Use a fresh directory for the first command. The other commands operate on the same saved project.

```sh
./leansynth synth examples/xor/nand.txt --period 16 --output build/check-xor
./leansynth sta build/check-xor
./leansynth verify build/check-xor
./leansynth report build/check-xor --open
```

Use `--verify` on a synthesis command or enable `equivalence = true` under `[verification]` in a project to request the Boolean check automatically.

For a design with registers, latches, clock gates or memories, start with [the scope of boundary checks](#state-and-memory-checks). A passing Boolean check and a positive setup margin apply to the mapped combinational logic.

## Timing

The default report uses measurements collected during synthesis for the selected candidate. When the search cache contains the matching traces, the report can show the critical path without a second timing run. A compacted project may contain only the per-corner values.

`sta` checks the saved SDC and netlist digests, reapplies the selected clock period and rebuilds the timing graph. It recomputes the selected measurement at each corner. A mismatch raises an error. Inspect `reports/timing.json` for the results.

* The dedicated SKY130 HD engine uses the bundled SS, TT and FF NLDM tables. After `sta`, `reports/sta/` holds corner summaries, paths and electrical checks.
* The library-independent mapper reads the saved tables for all [configured views](technology.md). It checks the emitted cell and pin connections before replay. Inspect `corners` for each view's `wide_cells`, `multi_output_cells` and `extrapolations`. Extrapolations count table lookups outside the characterized range. Inspect the loads and slews on these paths.

### Reading the measurements

* Time is in ns and capacitive load is in pF. Check `area_unit` in the project summary. Explicit libraries supply their own area units. A cell driving several outputs contributes its area once. Each driven output has its own load and timing arcs.
* Setup and hold select their worst corners independently. Inspect `critical_path` and `hold_path` separately. For a library-independent mapping, `output_pin` distinguishes the paths through a multi-output instance. For a dedicated SKY130 HD trace, the first arrival includes input delay. Subsequent increments are differences between consecutive arrivals at the precision of the trace.
* To compute effective delay, subtract global input delay, output delay, setup uncertainty and worst setup slack from the period. Per-port overrides affect slack, so effective delay can differ from the sum of the gate increments.
* `electrical_violations` sums capacitance, slew and fanout violations across corners. A pin that fails in several corners can contribute several counts.

The model assumes ideal interconnect. The measurements are internal estimates and do not cover routed parasitics, power or physical signoff.

## Functional equivalence

`verify` compares the stored `design/nand.txt` or `design/reference_nand.v` with the combinational logic in the selected `mapped.v`. The checker validates file digests, the interface, unique drivers, pin directions and connectivity. It uses `design/logic.json` for library-independent mappings and the bundled typical-corner Liberty functions for the dedicated engine. Vector bits remain distinct. Every output of a multi-output cell gets its own function.

For up to 12 input bits, the checker evaluates every assignment. Larger designs receive 256 deterministic test vectors and, if those agree, exact local or ABC combinational equivalence checks. For the latter, put `yosys-abc` or `berkeley-abc` on `PATH`. ABC runs on a pair of temporary BLIF networks with matching port identifiers and a 120-second timeout. It is optional and does not participate in synthesis.

When `design/logic.json` supplies the functions, LeanSynth first tries an independent [cut check](../src/cutcheck.py). Wire indices suggest a correspondence to NAND graph literals. In topological order the checker proves each used cell output over all assignments to previously established cut inputs, including complements and tied pins. It then verifies every design output against its reference literal. A multi-output cell can contribute more than one check to `checked_cells`. When direct correspondences fail, [exact sweeping](../src/proof_sweep.py) proposes equivalent nodes using structural hints and simulation, then proves the proposed identities by truth-table enumeration. Only unresolved outputs are passed to ABC. Their logic is traced back to the original primary inputs. The count in `unresolved_outputs` refers to the state before ABC, and `status` gives the final decision.

Read `verification/result.json` before relying on a check.

| Status | Meaning |
| --- | --- |
| `pass` | Input enumeration, exhaustive cut composition or ABC established equivalence. |
| `fail` | An integrity or interface check failed, an output differed, or ABC found inequivalence. A simulated mismatch includes a counterexample. |
| `unverified` | No conclusive result. Examples include an unsupported statement, a missing ABC installation or a solver timeout. Agreement on sampled vectors alone leaves this status unchanged. |

The scope is two-state combinational behavior from the lowered NAND image to the selected cells. RTL elaboration, sequential behavior and timing have separate validation requirements. See the [Lean frontend guide](../lean/README.md) for the proof boundary.

## State and memory checks

This example binds the scratchpad to a banked SRAM and checks the emitted design. The macro description supplies a port contract and illustrative area. Provide matching implementation views and functional models for physical design or simulation.

```sh
./leansynth synth examples/state/scratchpad.json --period 16 \
    --macro examples/state/demo_banked_macro.json -o build/check-ram
./leansynth --json sta build/check-ram
./leansynth --json verify build/check-ram
```

1. Inspect `reports/binding.json` and `netlist/mapped.v`. The binding step checks local state transitions against Liberty and validates macro port assignments, width lanes, depth banks, mask boundaries and wiring against the supplied contract. Replay checks the saved binding digest and matches the wrapper against the emitted netlist.
2. Read `timing_scope` and `boundary_constraints_met` in `summary.json`. The timing graph ends at the combinational boundaries. Clock-to-Q, sequential setup and hold arcs, SRAM access time, clock trees and wrapper logic need separate timing analysis. If `state_summary.no_combinational_outputs` is true, a zero boundary delay conveys no memory timing information. Both `full_timing_checked` and `meets_constraints` remain false.
3. Read `scope` in `verification/result.json`. A pass establishes equivalence of the boundary NAND graph to the mapped combinational network and confirms wrapper integrity. The result records `sequential_equivalence = false`. Check sequential behavior, initialization and the actual SRAM independently.
4. Review the area estimate. It includes mapped combinational cells, bound state cells, mapped adapters and declared macro area. Residual expressions, memory decoders, output multiplexers and bank-select registers can add implementation cost. See [state mapping and SRAM binding](state.md#what-the-checks-establish).
