# ![LeanSynth 1.8.0 · Lean 4 · Liberty](docs/assets/leansynth.svg)

**[Project website](https://lean4arch.github.io/leansynth-community/) · [90-second demo](https://lean4arch.github.io/leansynth-community/#demo) · [Interactive lab](https://lean4arch.github.io/leansynth-community/#experiments) · [Pareto explorer](https://lean4arch.github.io/leansynth-community/#frontier)** · [Discussions](https://github.com/lean4arch/leansynth-community/discussions)

[简体中文](README.zh-CN.md) · **[Paper](https://openreview.net/forum?id=PnXhgZlxBZ "LeanSynth on OpenReview")** · [BibTeX](#citation-and-license) · [Quick start](#quick-start) · [Web GUI](#web-gui) · [1.8.0 results](#rtl-experiments) · [Frontiers](#area-and-delay-frontiers) · [Ablations](#ablations) · [Documentation](#documentation) · [Apache-2.0](LICENSE)

<!-- adp-summary -->
![LeanSynth vs. Synopsys Design Compiler on SKY130 HD. Geometric-mean area–delay product was 25.4% lower than DC-SS on 119 jointly feasible targets. XiangShan saw a 27.5% reduction with 43 wins out of 52, and EPFL a 23.7% reduction with 48 wins out of 67.](docs/assets/adp.svg)

<details>
<summary><strong>Research benchmark · LeanSynth had lower ADP than DC-SS on 91 of 119 paired targets.</strong> See conditions and results.</summary>

This study used the paper’s research flow, which differs from the community edition’s default configuration. Each tool returned one netlist per target (a design and clock period). On the 119 targets that both tools met across 24 designs, LeanSynth’s geometric-mean area–delay product (ADP) was **25.4% lower**.

- **Scope.** We tested 13 XiangShan modules and 20 EPFL circuits at 8, 12, 16, 20, 32 and 64 ns. We compared the 186 of 198 targets with results from both tools. LeanSynth shared 48 search decisions across the six periods of each design. DC-SS used Synopsys Design Compiler L-2016.03-SP1 with `compile -map_effort medium` at the slow corner. The tools ran without a matched time budget.
- **Constraints.** Both tools used SKY130 HD, ideal interconnect, a 0.1 ns input transition, a 0.02 pF output load and a setup budget of T − 4.2 ns. Each netlist had to pass equivalence checking and meet setup, hold, slew and capacitance limits at all three corners (SS, TT, FF).
- **Metric.** ADP is cell area times the largest delay across the three corners. We took the geometric mean of the LeanSynth/DC ADP ratios, weighting each jointly feasible target equally. A win means strictly lower ADP.

| Output selection | LeanSynth feasible | DC feasible | Lower ADP / jointly feasible | ADP reduction |
| --- | ---: | ---: | ---: | ---: |
| **One per target (DC-SS)** | **152** | **122** | **91 / 119** | **25.4%** |
| Six reusable outputs per tool (DC-SS) | 152 | 141 | 101 / 134 | 23.2% |
| Full LeanSynth archive vs. pooled DC flows | 152 | 161 | 100 / 151 | 12.2% |

With reuse, each tool selects its smallest feasible netlist for each target. Pooling DC flows gives DC more feasible targets than LeanSynth. Each row compares ADP on its own paired set.

</details>
<!-- /adp-summary -->

**Community edition · 1.8.0**　[Verify and install](docs/distribution.md) · [Reproduce experiments](docs/reproduction.md) · [Proof coverage](docs/proofs.md) · [Contribute](CONTRIBUTING.md)

**LeanSynth is a logic synthesis framework with optional proof-guided learning.** It maps supported RTL, NAND graphs and structured JSON to standard cells from a Liberty library. Explore the area–delay Pareto frontier and inspect the selected netlist through the CLI, Web GUI, Python or Tcl.

- **[Theorem-guided search](docs/theorem.md)** uses equivalence checks to guide local rewrites and predicted area and delay to prioritize mapping trials. Enable it with `--theorem auto` or `--theorem aggressive`. The default is `--theorem off`.
- **[Adaptive search](docs/quality.md)** matches cells by function and pin semantics. It retains strong candidates across stages and uses fixed-area gains to schedule critical-path edits, sharing, area recovery and two competing mappers.
- **Multi-input, multi-output mapping** matches several functions over shared inputs, checks every output and counts the physical cell once.
- **Sequential mapping** selects flip-flops, latches and integrated clock gates by clock edge, reset, preset and enable semantics.
- **SRAM binding** matches declared ports, latency, read/write behavior and masks. The mapper can combine macros across width and depth and emit the required control logic.

## Quick start

**Prebuilt package.** Download the [Linux x86-64 archive](https://github.com/lean4arch/leansynth-community/releases/download/v1.8.0/LeanSynth-1.8.0-linux-x86_64.tar.gz) and its [SHA-256 checksum](https://github.com/lean4arch/leansynth-community/releases/download/v1.8.0/LeanSynth-1.8.0-linux-x86_64.tar.gz.sha256). Follow the [installation guide](tools/portable/USAGE.md) and run `./demo` in the extracted directory. It checks the environment, maps XOR and writes an offline report without a local compiler. The [1.8.0 release](https://github.com/lean4arch/leansynth-community/releases/tag/v1.8.0) also includes both source formats.

### Three experiments without a compiler

Use the browser links to check every input of a saved, selected netlist. To synthesize from scratch, run a command below at the root of the community repository on `main` with Linux x86-64 and Python 3.10+. The first run downloads and verifies the pinned v1.8.0 release archive (about 87 MB).

| Circuit | Fresh synthesis | Browser check |
| --- | --- | --- |
| 8-bit ripple-carry adder | `./demo adder` | [131,072 inputs](https://lean4arch.github.io/leansynth-community/#adder) |
| EPFL int2float RTL | `./demo epfl` | [2,048 inputs](https://lean4arch.github.io/leansynth-community/#epfl) |
| 6 × 6 multiplier at six clock periods | `./demo pareto` | [4,096 inputs](https://lean4arch.github.io/leansynth-community/#pareto) |

These commands use the [runner on main](examples/lab.py). The signed archive retains its original `./demo` XOR example. You can also [download the runner](https://lean4arch.github.io/leansynth-community/lab.py) and run `python3 lab.py adder`, `python3 lab.py epfl` or `python3 lab.py pareto` without a checkout. See the [instructions](examples/README.md#reproduce-a-synthesis-experiment) and [recorded runs](https://github.com/lean4arch/leansynth-community/actions/runs/52724596874).

### More installation options

**From source.** Use a writable checkout on Linux x86-64. On Ubuntu 22.04, run these commands from the repository root to synthesize the four-NAND XOR shown in the banner.

```sh
sudo apt-get install -y g++ make tcl python3 python3-numpy python3-tomli
chmod +x leansynth
make -j4
./leansynth doctor --strict
./leansynth synth examples/xor/nand.txt --period 16 --verify -o build/xor
./leansynth report build/xor --open
```

The check covers all four input assignments. Find the mapped cells in `build/xor/netlist/mapped.v` and the report in `build/xor/reports/index.html`. On a server, omit `--open` and copy the whole output directory to view the report locally. Use a new output directory for each synthesis run.

**Installation options.** For a source build, see the [Linux dependency lock](requirements-linux.lock). For a local install or Docker, first [verify the release](docs/distribution.md), then choose one of these options in the extracted Linux package.

```sh
./python3 tools/install.py --prefix "$HOME/.local/opt"
docker build --network=none -t leansynth:1.8.0 .
docker run --rm --network=none leansynth:1.8.0 --version
```

## Choose a library

This example activates the general mapper with a file included in the package. Replace the path with a target library to switch technologies. A source build for explicit libraries alone needs only `make generic`.

```sh
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --corner tt=src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib -o build/liberty
./leansynth sta build/liberty
```

Repeat `--corner` with a new name for another operating point or reuse a name to combine files at one corner. The [technology guide](docs/technology.md) includes examples for five libraries. The [Web GUI](docs/web.md), [Python and Tcl](docs/api.md) also accept named corners and saved TOML profiles.

Explicit Liberty views default to `--effort quality`. Each period starts with an initial candidate pool followed by up to 48 decisions. Use `--effort fast` for an evaluation limit. See [search modes and single removals](docs/quality.md).

### Optional theorem-guided search

**How proof-guided learning works.** The [Lean 4 rule exporter](lean/TheoremRules.lean) produces 70 Boolean rules and 7 modular arithmetic rules from proved identities. Within small Boolean windows, the [e-graph](src/theorem_graph.py) merges expressions after checking equivalence. An online model uses verification outcomes, successful merges and local circuit costs to rank subsequent rewrites. A separate predictor estimates which alternatives merit a mapping trial.

For supported combinational RTL, use explicit Liberty views, `--effort quality` and `--theorem auto`. The search tries alternative carry, selection and gating structures. If that pass produces no plan in a purely scalar module, [bit grouping](src/bitgroup17.py) can regroup AND, OR or XOR reductions for balance or sharing. The frontend must accept a rewrite and a combinational equivalence check must pass before mapping.

The [predictor](src/gain18.py) counts each shared cell once in its selected cover. Its area remains an estimate until mapping. It calibrates area and delay by structural class using eligible measurements from the same project.

With the standard 48-decision limit, `auto` can try up to two supplemental mappings from step 35. `aggressive` can try up to four from step 33. A trial needs a vacant child slot and an eligible proposal. The first trial has no score threshold. Later trials require a positive [priority score](docs/theorem.md).

With `explore`, the project selects the final netlist from the period winners in `reports/periods.csv`. When theorem search is on, at least two targets are configured and `archive` is enabled, `pareto/frontier.csv` draws from all scored candidates. The project also writes recommendations to `reports/retarget.csv` and additional trade-offs to `pareto/representatives.csv`. Otherwise the frontier uses the submitted subset from each period. See [cross-period comparison](docs/theorem.md#cross-period-comparison).

The [escaped identifier adapter](src/rtl_names17.py) also runs with theorem search off. It covers combinational RTL staged without `-I` or `-D`. If names change, see `design/identifier_map.json` for the correspondence between original and internal names.

## Registers and SRAM

Use the prebuilt package or run `make generic` and `make lean` first. The second command maps an 8-word, 8-bit memory onto four example 4-word, 4-bit macros in two width lanes and two depth banks.

```sh
./leansynth synth examples/state/pipeline.json --period 16 -o build/pipeline
./leansynth synth examples/state/scratchpad.json --period 16 \
    --macro examples/state/demo_banked_macro.json -o build/banked
./leansynth --json verify build/banked
```

The [state and macro guide](docs/state.md) lists the supported single-module RTL subset, contracts and adapter limits. The example contracts need matching models for simulation or implementation. Project timing covers combinational paths between state boundaries. Whole-core timing requires separate static timing analysis.

## Web GUI

The [two-bit adder project](examples/leansynth.toml) uses the bundled SKY130 HD library at SS, TT and FF corners for targets of 8, 16 and 20 ns. Run the project and open it in the Web GUI.

```sh
./leansynth run examples/leansynth.toml
./leansynth gui build/project
```

![LeanSynth 1.8.0 adder report with the SKY130 HD area–delay frontier and three timing corners](docs/assets/workspace.png)

*Figure 1. Offline report generated by LeanSynth 1.8.0.* Open `build/project/reports/index.html` to inspect the same overview. The run used 144 steps across three periods. At the 8 ns target, the selected netlist had **40.0384 µm²** of cell area, **2.1942 ns** worst-corner delay and **+1.6058 ns** setup slack.

Choose **Pareto Explorer** to inspect alternatives or **Timing** to trace the critical path. Stop the local server with Ctrl-C. To search further under a 45 µm² area cap and compare the result with the original project, run the following commands.

```sh
./leansynth optimize build/project --max-area 45 --minimize delay -o build/next
./leansynth compare build/project build/next
```

The new run inherits measured candidates and adds search steps. Its total search budget is larger.

## Architecture

![Logic mapping with multi-corner timing feedback](docs/assets/architecture.svg)

*Figure 2. Each target has its own search budget.* The CLI, Web GUI, Python and Tcl share this flow. Optional theorem-guided search uses spare mapping slots, and the cross-period archive lets other targets reuse measured netlists. See the [architecture guide](docs/architecture.md) for the graph prior, mapping and candidate selection.

To start from RTL, install Git and Elan, then build the optional frontend. The first build may download [pinned dependencies](lean/lake-manifest.json).

```sh
make lean
./leansynth synth lean/examples/selector.sv --top selector --period 16 --verify -o build/rtl
```

<details>
<summary>Run the Python and Tcl examples or train a local search prior</summary>

In a source checkout, both clients map the same XOR graph with a 32-step budget.

```sh
PYTHONPATH=python python3 -B examples/api/run.py
tclsh examples/api/run.tcl
```

The default prior starts neutral and adapts online. To try training, first run the XOR quick start above, then map a second graph. This example exercises the training interface. Use held-out designs to evaluate generalization.

```sh
./leansynth block examples/adder2/nand.txt build/adder --period 16 --require-timing
python3 -B tests/check_mapped.py examples/adder2/nand.txt build/adder/mapped.v
./leansynth train build/model build/xor build/adder
./leansynth block examples/adder2/nand.txt build/learned --period 12 --model build/model
```

</details>

## RTL experiments

**All five LeanSynth 1.8.0 configurations selected identical netlists for the 36 original targets.** When the full configuration reused candidates across periods, six targets switched netlists and the number meeting all three corners rose from **35/36 to 36/36**. The project keeps these recommendations separate from its original output.

### Area and delay frontiers

![Original and reselected TT frontiers for three XiangShan modules and three EPFL circuits](docs/assets/rtl.svg)

*Figure 3. Original period winners and cross-period selections.* OpenSTA measured each output at the typical corner (TT). Across the six designs, the original selections produced 14 distinct Pareto points and the reselected outputs produced 13. A blue circle marks a point present in both sets. The curves include timing misses. Closure is checked separately at TT, SS and FF.

For the **8 ns target on `AddModule`**, reusing a candidate from the 12 ns search raised cell area from 2,583.73 to 2,627.52 µm² (+1.69%). Worst-corner delay fell from 3.9176 to 3.7612 ns. With 4.2 ns reserved for I/O delays and setup uncertainty, the setup slack improved from **−0.1176 to +0.0388 ns**.

### Ablations

We used the original RTL of three XiangShan modules and three EPFL circuits. Each design and configuration ran one single-threaded `explore` project on SKY130 HD with the same constraints and `--effort quality`. Targets ran in order at 8, 12, 16, 20, 32 and 64 ns with 48 decisions per target. The first four rows use `--theorem auto`. To repeat an ablation, pass the option in parentheses to [`--theorem-disable`](docs/theorem.md#single-component-experiments).

| Configuration | Area MAPE | Worst-corner delay MAPE | Supplemental mappings | CPU (s) |
| --- | ---: | ---: | ---: | ---: |
| **Full** | **10.56%** | **8.92%** | 39 | 2,248.51 |
| Area flow instead of exact cover cost (`exact`) | 43.38% | 8.65% | 44 | 2,245.19 |
| No class calibration (`calibrate`) | 14.43% | 10.48% | 41 | 2,248.01 |
| No cross-period archive (`archive`) | 10.56% | 8.92% | 39 | 2,239.33 |
| Default (`--theorem off`) | — | — | 0 | 2,166.05 |

Mean absolute percentage error (MAPE) uses the first prediction for each of **61 proposals** scored by all four predictive configurations and mapped by at least one of them. CPU time sums six projects run once each. The full configuration used 3.81% more CPU time than the default. Of its 39 supplemental mappings, 33 were dominated by the original search in area and worst-corner delay. None won its original target.

This experiment covers one library and six designs. It includes no whole-core run or external synthesis comparison.

[Period selections](benchmarks/rtl/selections.csv) · [Matched predictions](benchmarks/rtl/predictions.csv) · [Run totals](benchmarks/rtl/runs.csv) · [Method and checks](docs/validation.md#rtl-experiments)

### Reproduction and historical comparison

Run `python3 -B benchmarks/rtl/verify.py` to check the tables and figures. For a fresh run, build the frontend and install Berkeley ABC for large-circuit equivalence checks. Then `make reproduce REPLAY_ARGS=--require-abc` fetches three pinned EPFL inputs and starts synthesis. Replaying all six designs also requires the matching XiangShan modules. The [reproduction guide](docs/reproduction.md) covers the input hashes, offline mode and exact commands.

The [historical five-library study](benchmarks/technology/README.md) compares LeanSynth 1.3.0 and Yosys + ABC. Eighty design–library pairs cover all six periods. Of the 480 paired targets, LeanSynth met timing on 303 and Yosys on 295. Relative to Yosys, geometric mean delay decreased 9.95% while geometric mean area increased 37.60%. The search budgets differ. These results do not measure 1.8.0.

## Verification and limits

`make check-lean` checks the 110 modules of the [LeanSynth frontend](lean/README.md) and traces the axioms used by their theorems. Separately, `make check-theorems` recompiles and checks 70 Boolean and 7 modular arithmetic rules. These proofs cover specific circuit representations and transformations under stated assumptions. Arbitrary RTL elaboration, mapping and the entire search engine have no end-to-end proof.

At runtime, `--verify` checks the mapped netlist against the lowered NAND graph. Exhaustive input or cut checks or a successful ABC equivalence check yields `pass`. Sampling alone leaves the result `unverified`. Timing uses ideal interconnect. Routed timing, power and physical signoff require independent analysis. Structural rewriting can change internal node correspondences. Install ABC for outputs beyond the scope of local proofs.

## Documentation

| Task | Guide |
| --- | --- |
| Configure a run, resume a search or train a prior | [CLI and projects](docs/projects.md) · [NAND format](examples/README.md) · [Search architecture](docs/architecture.md) |
| Automate synthesis | [Python and Tcl](docs/api.md) · [Python example](examples/api/run.py) · [Tcl example](examples/api/run.tcl) |
| Inspect or reproduce results | [Web GUI](docs/web.md) · [Timing and equivalence](docs/analysis.md) · [Validation record](docs/validation.md) |
| Build and contribute | [Release notes](RELEASE_NOTES.md) · [Compatibility](docs/compatibility.md) · [Contributing](CONTRIBUTING.md) · [Logo](docs/assets/logo.svg) |

Run `make check-kernel` to verify the engine manifest and `make check` for backend and interface tests. With the Lean toolchain installed, run `make check-lean check-rtl check-theorems` for the proof audit, frontend example and rule checks.

## Citation and license

For the synthesis method and benchmark results, cite the [LeanSynth preprint on OpenReview](https://openreview.net/forum?id=PnXhgZlxBZ). We recommend the following team attribution.

```bibtex
@misc{leansynth2026,
  author       = {{leansynth team}},
  title        = {{LeanSynth: An AI-Generated Logic Synthesizer
                  Competitive with Synopsys Design Compiler}},
  year         = {2026},
  howpublished = {OpenReview, Anonymous Preprint Server},
  url          = {https://openreview.net/forum?id=PnXhgZlxBZ}
}
```

[Software citation](CITATION.cff) · [Governance](GOVERNANCE.md) · [Data inventory](docs/privacy.md)

LeanSynth contributors. *[LeanSynth](https://github.com/lean4arch/leansynth-community)*, version 1.8.0. Software. For reproducible experiments, also report the commit, constraints, library corners and search budget.

LeanSynth code is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and [third-party terms](THIRD_PARTY.md) for the bundled materials.
