# LeanSynth native frontend

The LeanSynth frontend elaborates the supported RTL subset, lowers combinational
logic to NAND gates and can map the result to library cells. For an end-to-end
synthesis example, follow the [quick start](../README.md). The commands below
are for working directly with the frontend in a source checkout.

## Build and test

Run these commands from the `lean/` directory with Make, Git, Elan and Python 3.10 or
later on Linux. The toolchain file selects Lean 4.19.0. The committed Lake
manifest pins mathlib and its transitive dependencies. The first build needs
access to those dependencies unless they are already available locally.

```sh
make -C .. lean
python3 -B test_frontend.py
```

The smoke test builds a two-input selector from RTL and evaluates all eight
input combinations on the emitted NAND assignments. It also checks that a
request with missing or conflicting library options fails and an existing
nonempty output directory is left alone. The evaluator only handles the
example's scalar combinational assignments.

## Emit NAND without a cell library

Use a fresh output directory for each run. The build exposes the native
frontend as `leansynth-frontend` in the Lake output directory.

```sh
./.lake/build/bin/leansynth-frontend native-asic examples/selector.sv \
  --top selector --out-dir build/demo --nand-only
```

This writes `reference_nand.v`, `state_manifest.json` and `report.json`.
The NAND-only path stops after frontend lowering and checked emission.
Its reference precedes any mapper-specific optimization. Inspect
`frontend_warnings` before using the result.

Once the [LeanSynth backend](../README.md) is ready, map the emitted
NAND graph from the repository root in a subshell.

```sh
(cd .. && ./leansynth block lean/build/demo/reference_nand.v build/selector --period 16)
```

## Map with an external Liberty library

From the Lean package directory, provide a compatible Liberty library that
you are authorized to use. To evaluate additional corners, repeat
`--liberty` with compatible views of the same cells and pins. The first
library drives mapping. The SKY130 HD views included in the source tree are in `../src/nldm/`.

```sh
./.lake/build/bin/leansynth-frontend native-asic examples/selector.sv \
  --top selector --out-dir build/native \
  --liberty ../src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib \
  --clock-period-ns 16
```

Inspect `mapped.v`, `constraints.sdc`, `physical_certificate.json`,
`report.json` and the per-corner `timing_*.json` files. Check the skipped
cells and `all_corner_constraints_met_in_model` separately from the process
exit status. For a model of a specific technology, confirm units, timing
arcs and sequential cell support before interpreting results.

## Scope of the checks

To rebuild the Lean library and audit the axioms used by its theorems,
run the following from this directory.

```sh
make -C .. check-lean
```

[CheckAxioms.lean](CheckAxioms.lean) checks that the LeanSynth frontend
imports every top-level library module. It then follows the dependencies
of the library's theorem constants, including generated helper theorems.
The audit fails if a proof depends on any axiom outside `propext`,
`Classical.choice` and `Quot.sound`. The count includes compiler-generated
proofs, so it is larger than the source-level theorem count.

* `CheckedEmission.lean` ties emitted NAND text
  to the live circuit projection parsed from that text. This check applies
  in both modes.
* `Lut6Proofs.lean` proves properties of certified
  LUT circuits, including output agreement and the modeled event trace.
* The physical mapping proofs establish conditional
  output and event agreement for certified mapped designs, given the
  formal model of cell behavior.

These results do not establish full SystemVerilog frontend correctness,
the validity of external Liberty characterization, the correctness of the
parent project's search implementation or physical timing closure. Use
independent RTL equivalence and timing checks before relying on a result.

## Source layout

The [Lake configuration](lakefile.lean) defines the LeanSynth frontend
library and its native executable. The library root imports the public
modules. `NetlistReadback.lean` documents the identifier keyword checks.
