# Changelog

## 1.8.0

- Added [shared-logic cover accounting and calibration by structure class](src/gain18.py) to the optional predictor. Area accounting is exact for its chosen cover. Final area and delay still come from mapping and timing.
- Extended the cross-period frontier to consider all scored candidates. Preserved the original per-period selections and added a comparison at each target plus a shortlist of additional nondominated candidates.
- Added [`exact`, `calibrate` and `archive` ablations](docs/theorem.md) to the CLI, Web GUI, Python, Tcl and project configuration. New projects still default to `--theorem off`.

## 1.7.0

- Added [post-mapping gain prediction, protected search and word-level restructuring](docs/theorem.md) to the optional theorem controller. The default remains `--theorem off`.
- In the full configuration, `auto` and `aggressive` can use one vacant child position per eligible late decision, with at most two or four attempts per period respectively. The first eligible sample has no score threshold. Later attempts require a positive priority score. Supplemental results are kept separate until final selection.
- Added [scalar reduction regrouping](src/bitgroup17.py) when the word-level pass produces no plan. Both structural passes are disabled by the `word` ablation.
- Added reversible escaped identifier conversion for combinational RTL staged without include directories or macro definitions. It also runs with `--theorem off`. The project saves a name map when conversion is needed.
- Exposed `predict`, `budget` and `word` through the existing ablation option in the CLI, Web GUI, Python, Tcl and project files.

## 1.6.0

- Added optional [theorem-guided synthesis](docs/theorem.md) and six single-component ablations. Existing projects retain the original search path.
- Compiled Lean equalities to portable patterns. Replay verifies cut bindings, derivations and emitted graphs. Equal-width, unsigned RTL expressions also support modular arithmetic rewrites with a separate frontend pass and miter.
- Added a bounded equality graph, local cost models, online rule ranking and proof reuse to the adaptive controller. The normal mapping, timing, constraints and decision limit still apply.

## 1.5.0

- Added [adaptive search](docs/quality.md) with structural seeds, stage checkpoints, fixed-area reward and online mapper selection for explicit Liberty inputs.
- Bound logical roles to physical cells and pins and moved characterization into isolated project snapshots. Preserved full-corner scoring and physical netlist replay.
- Exposed quality and fast modes and single-mechanism ablations across CLI, Web, Python and Tcl. Retained the previous evaluation budget through fast mode and legacy effort flags.

## 1.4.0

- Search alternative logic graphs and compare two mappers using the supplied Liberty views. Charge imported solutions and refinement steps to the same period budget.
- Rank parents using fixed-area progress and measured timing. Reuse local graph features on small inputs. Separate imported candidates from ordinary arm training.
- Resolve cell ordering with Boolean and electrical data. Check reconvergent cuts against all matching certificates. Reject incompatible explicit-library resume checkpoints.
- Keep the existing bundled profile, register and memory binding, CLI, Web GUI, Python and Tcl commands.

## 1.3.0

- Rebuild critical cuts, share logic between cones and reclaim area against the current delay limit when mapping with explicit Liberty views.
- Allocate a fixed trial budget across complete covers and edits of measured candidates. Record attempts, applied edits and parent steps in the schedule.
- Add independent switches for sharing and area recovery. Keep existing commands and the bundled multi-corner search.
- Check auxiliary signals through the truth function of their consuming cut. Publish five-library ablations and six-period comparisons with a common timing observer.

## 1.2.0

- Match joint Liberty output functions with shared inputs, check each output and charge each physical instance once.
- Map flip-flops, latches and clock gates from cell semantics. Add a restricted stateful RTL frontend and an explicit JSON design format.
- Bind synchronous SRAMs from declared contracts and generate width, depth and control adapters. Allow macro selection in the CLI, Web GUI, Python and Tcl.
- Record state and macro bindings in project snapshots. Report combinational boundary timing separately and keep strict whole-design timing checks conservative.
- Add five-library measurements, whole-core binding coverage and common-observer comparisons with Yosys + ABC.

## 1.1.0

- Supply standard cells from Liberty files, including compressed files, multiple corners and split libraries. The CLI, Web GUI, Tcl and Python clients share these settings.
- Map Boolean functions by truth table, evaluate timing at the supplied NLDM corners and transfer a search policy trained on normalized rewards.
- Bind replay, equivalence checking and comparison to the measured library snapshot. Add exact local cut checks for explicit libraries.
- Keep the bundled profile and existing commands. Add a standalone build for external libraries.
- Include a five-library study of 20 EPFL designs and 13 XiangShan blocks, with a separate partition experiment and reproducible figures.

## 1.0.0

First public release of LeanSynth.

### Synthesis

- Map combinational NAND graphs and supported RTL designs to SKY130 HD standard cells.
- Explore clock periods with separate search budgets. Compare nondominated area and delay points and inspect setup, hold and electrical results across three timing corners.
- Apply critical-path restructuring, adaptive mapper selection and optional local learning. Resume saved project work or optimize from a selected frontier implementation.

### Interfaces

- Use the command line, local Web GUI, Python client or Tcl commands. Read offline HTML reports and inspect timing paths, search decisions and verification results.
- Keep existing `prepare`, `block` and `train` workflows. Read docs/compatibility.md for the scripting contract and project format boundaries.
- Analyze a candidate by its full SHA-256 identifier without replacing the selected mapped netlist.

### Distribution

- Download the source as a ZIP or compressed tar archive. Both include the synthesis engine checksum manifest and build and test instructions.
- Run the Linux x86-64 deployment without a local compiler. Use `./demo` to synthesize, check and inspect a small design.
- Check the per-file manifests and SHA-256 digests before deploying. Each package includes its applicable license terms and notices.

See [the release notes](RELEASE_NOTES.md) for installation instructions and limitations.
