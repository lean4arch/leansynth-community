# Proof coverage

| Boundary | Evidence | Reproduce |
| --- | --- | --- |
| Frontend, supported circuit models | Lean 4.19.0, locked mathlib revision, frontend test, umbrella module audit | `make check-lean` |
| Rule export | Lean 4.30.0 elaborates [the source](../lean/TheoremRules.lean) and checks 70 Boolean and 7 modular rules against the shipped representation | `make check-theorems` |
| RTL through technology mapping | Integration test of the example and independent equivalence checks | `make check-rtl` |
| Optional rewrite path | Re-elaboration, arithmetic rewrite, certificates, mapping and resume | `make check-theorem-rtl` |

The [axiom audit](../lean/CheckAxioms.lean) walks transitive theorem dependencies and checks module coverage. The permitted Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. The fast offline rule check reads existing data. Recompilation runs in the dedicated proof workflow.

A theorem applies to its stated model and preconditions. Arbitrary RTL parsing, heuristic scheduling, prediction, mapped timing, state inference and physical implementation have no end-to-end proof. Runtime verification can establish combinational equivalence for a particular result. Sampled matches stay unverified. See [validation](validation.md).

## Stable interfaces and internal identifiers

Use `leansynth synth`, `explore`, `sta` and `verify` or the Tcl and Python APIs. Use the `leansynth-frontend` executable alias produced by `make lean` for direct frontend access. Frozen internal modules, Lake targets, numeric protocol versions and executable paths retain their compatibility names. These identifiers do not denote the installed product version.

| Function | Source |
| --- | --- |
| Shared-cell cost and calibration | [gain estimator](../src/gain18.py) |
| Cross-period selection | [Pareto archive](../src/archive18.py) |
| Search control | [quality controller](../src/quality.py) |
| Equivalent expressions | [local e-graph](../src/theorem_graph.py) |
| Technology mapping | [Liberty mapper](../src/techmap.cpp) |
