# Area recovery at a fixed period

The [Liberty flow](technology.md) can spend a search step reducing the area of a previously measured implementation. It restores a measured cover and keeps the same clock, port delays, output loads and library corners. The recovery pass produces at most one candidate per step. A failed edit can transfer the step to a fresh mapping. Imported batches can instead remeasure the input cover.

## A local area calculation

Suppose two two-input gates each have area 1.0, and a three-input gate with area 1.5 implements the entire cone. Replacing both gates saves 0.5 if the intermediate signal has no other consumers. If a second output still uses that signal, the first gate must stay. The replacement would cost 0.5 more and is rejected. In the source edition, `tests/test_techrecover.py` exercises both cases with the same truth tables.

The implementation uses the following procedure.

1. Reconstruct fanout counts and capacitive loads from the current mapped graph. Count each packed multi-output instance's input capacitance once.
2. Estimate early and late arrivals in topological order. Set each output's latest arrival to the requested period minus setup uncertainty and its maximum output delay. Its earliest arrival is hold uncertainty minus its minimum output delay. Propagate both requirements backward and intersect the windows at every shared signal.
3. Visit gates from outputs to inputs. Try smaller drives with identical functions, proven symmetric pin assignments and reuse of the opposite phase through an inverter. The larger search effort also tests alternative cut covers using live signals that already precede the gate.
4. For each proposal, add the new fanin references before releasing the old ones. Credit a gate's area only if its last reference disappears. A failed timing, electrical or sharing check rolls back the temporary reference and load changes. Packed outputs stay together. An edit that would strand one of them is rejected.
5. Commit a positive area saving and propagate any tighter requirements toward the inputs. Remove newly unreachable logic and submit the resulting cover to the ordinary timing and frontier evaluation.

The pass uses a compact, per-pin load and slew grid derived from the supplied timing tables. It aggregates edge and corner estimates and rechecks affected drivers locally. This approximation screens edits cheaply. It cannot certify the final period. Full NLDM evaluation determines the reported setup slack, hold slack and electrical violations. For a [stateful design](state.md), these measurements cover the combinational boundary.

## Inspect or disable recovery

The following pair of runs uses one explicit nominal library and an identical search budget. Run from the package root after preparing the native tools.

```sh
lib=src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib
./leansynth synth examples/adder2/nand.txt --corner tt="$lib" --period 16 \
    --steps 48 --variant full --verify -o build/recover
./leansynth synth examples/adder2/nand.txt --corner tt="$lib" --period 16 \
    --steps 48 --variant no_recovery --verify -o build/without-recovery
```

In `schedule.csv`, `attempt` records the requested operation and `operator` records the candidate actually evaluated. For `operator=recovery`, `parent_step` points to the source mapping in the same period and `edits` counts accepted local replacements. A proposal with no edits can appear as `attempt=recovery` and `operator=cover`. A small design may have no profitable recovery opportunity.

For an area comparison, retain only implementations satisfying the chosen period, hold and electrical constraints, then compare the minimum area. The area–delay frontier can include points that miss the requested setup deadline. A smaller parent-to-child area alone is insufficient evidence of a fixed-period improvement.
