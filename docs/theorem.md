# Theorem-guided synthesis

[中文](theorem.zh-CN.md) · [Quality search](quality.md) · [API](api.md)

New projects default to `--theorem off`. With explicit Liberty views and `--effort quality`, choose `--theorem auto` or `--theorem aggressive`. These modes require structural mapping and the adaptive controller. Direct-cover projects cannot use them. Use a fresh project directory for each comparison.

```sh
./leansynth synth examples/adder2/nand.txt --liberty "$LIB" --period 16 \
  --steps 48 --effort quality --theorem auto --verify -o build/proved
python3 -B tools/replay_theorem.py build/proved --period-index 0 --verify
```

The Web search panel exposes both controls. Python accepts `theorem="auto", theorem_disable="none"`. Tcl accepts the CLI flags. TOML uses the two Python names in `[search]`. Incremental optimization inherits the parent settings unless overridden. Turning the mode off clears the ablation. Older projects default to off. Resume with the original engine version.

## Comparing RTL structures

To test word-level alternatives, use the original RTL with a top module. Build the source frontend with `make lean` or use the bundled frontend. The commands below assume that `RTL`, `TOP`, `LIB` and `SDC` refer to one design, its module, a Liberty file and the matching constraints. Use a fresh output directory for each run.

```sh
for remove in none predict budget word
do
    ./leansynth synth "$RTL" --top "$TOP" --liberty "$LIB" --sdc "$SDC" \
        --period 16 --steps 48 --effort quality --theorem auto \
        --theorem-disable "$remove" --verify -o "build/rtl-$remove"
done
```

The [modular arithmetic pass](../src/theorem_word.py) handles equal-width identities such as `a*b-a*c` and `a*(b-c)` modulo the output width. A separate [word restructuring pass](../src/wordstruct17.py) recognizes a subset of unsigned, two-state combinational RTL. It can propose prefix or grouped carry generation, selection networks for bit permutations and alternative gating logic.

If the structural pass produces no plan and every signal in the parsed module is one bit wide, [bit grouping](../src/bitgroup17.py) looks for associative AND, OR and XOR trees. It assembles their operands into a vector and builds a new tree using estimated logic levels. A second strategy favors operand pairs that recur across reductions. `auto` considers groups of 3–10 operands and `aggressive` allows 3–16. A gate-level description may contain no eligible reduction. Direct NAND input bypasses RTL rewriting.

At most three extended RTL plans are considered per period. Each proposed RTL image must pass the Lean frontend again and a separate combinational equivalence check against the original NAND image before mapping. A timeout or inconclusive result rejects that proposal. Passing the check does not guarantee a mapping attempt or a better result.

### Escaped identifiers

The [identifier adapter](../src/rtl_names17.py) runs during project setup even with `--theorem off`. It processes staged combinational `.v` and `.sv` inputs when neither `-I/--include` nor `-D/--define` is supplied. Stateful projects, structural JSON and direct NAND inputs bypass this conversion. The top module passed to `--top` still needs an ordinary identifier.

The adapter leaves comments and quoted strings intact. It assigns unused names such as `lsid_0` to escaped identifiers and checks that reversing the substitutions restores the staged text. Mixed plain and escaped forms of the same simple name require preprocessing. If any names change, `design/source.original.sv` contains the staged text before conversion, `design/source.sv` is the frontend input and `design/identifier_map.json` maps original names to internal names. Use that map for renamed ports. The source files supplied on the command line remain unchanged.

## Predicting area and delay

The [predictor](../src/gain18.py) uses area flow and library timing arcs to choose cuts for both signal polarities. To estimate shared area, it traces each output through the chosen two- or three-leaf cuts. A live cell contributes once, including inverters used to realize the other polarity. The implementation checks the sum by rebuilding the cover and releasing its references. The sum is exact for that cover. The final mapper can choose different cuts, cells and pin assignments.

Calibration uses the log errors between predicted and measured area and delay. Measurements with electrical violations or negative hold slack are excluded. Each structure class has its own history within this project. With `--threads 1` the next period can use feedback from earlier periods. Parallel runs use fixed batches. Searches in a batch read the history available before the batch began. Keep clock order and thread count fixed when comparing runs. Running separate `synth` projects for each clock loses that shared history.

## Cross-period comparison

The [archive](../src/archive18.py) is active when theorem search is enabled, at least two target periods are configured and `--theorem-disable archive` is absent. Run one `explore` project per configuration to compare the full controller and the three individual ablations. Adapt the target periods in nanoseconds to the design and keep the list identical for each run.

```sh
for remove in none exact calibrate archive
do
    ./leansynth explore "$RTL" --top "$TOP" --liberty "$LIB" --sdc "$SDC" \
        --periods 8 12 16 20 32 64 --threads 1 --steps 48 --effort quality \
        --theorem auto --theorem-disable "$remove" --verify -o "build/sweep-$remove"
done
```

| Output | What it measures |
|---|---|
| `reports/periods.csv` | Original selection for each target, before any cross-period reselection |
| `pareto/frontier.csv` | Nondominated area and worst-corner delay from the complete scored population across completed periods |
| `reports/retarget.csv` | Reselection among the original winner and the shared frontier, with `source_period`, `changed` and slack recomputed for the target |
| `pareto/representatives.csv` | Additional frontier netlists distinct from the original selections, capped at the total number of completed periods |

The frontier excludes electrical violations and negative hold slack. It can include setup misses. Original selections passing the same electrical and hold checks serve as anchors. Each additional representative maximizes its minimum distance to those anchors and previously chosen representatives in normalized log area–delay space. There may be fewer distinct trade-offs than completed periods. Retargeting reuses measured results. Recomputed slack is a derived value, without another mapping run or independent timing analysis.

`--verify` checks the selected project netlist. Additional archived netlists need separate equivalence checks. Compare original period selections first. For a separate frontier study with additional candidates, keep the external verification and timing budgets equal and report the number actually tested. An extra archived point may improve coverage without changing any original winner. The `archive` ablation returns to merging the per-period `submitted.csv` subsets. It retains the ordinary project frontier and omits `retarget.csv` and `representatives.csv`.

## Single-component experiments

Pass one value to `--theorem-disable`. Use `none` for the complete path. Keep source contents, top, constraints, library views, target periods and decision limits identical across runs.

| Option | Enabled mechanism | Ablation |
|---|---|---|
| `exact` | Charge each shared cell once in the chosen prediction cover | Estimate area with area flow and keep the predictor enabled |
| `calibrate` | Calibrate predictions by structure class with project-local feedback | Share one calibration across classes within each period and reset it at the next period |
| `archive` | Build a cross-period frontier from all scored candidates | Use the original submitted subsets for the project frontier |
| `predict` | Estimate mapped area and delay from local cuts, loads, shared logic and measurements | Use proposal order without prediction or its score threshold |
| `budget` | Preserve the original decisions and allocate unused candidate slots to alternatives | Let alternative structures compete for ordinary decisions during search |
| `word` | Restructure word operators or recover scalar reductions | Skip both extended passes and retain the modular arithmetic rules and Boolean search |
| `compiler` | [Lean exporter](../lean/TheoremRules.lean) compiles proved equalities into 70 Boolean and 7 modular word rules | Four basic Boolean rewrites and no generated modular rules |
| `egraph` | [Equality graph](../src/theorem_graph.py) saturates bounded windows with replayable congruences | One round of single-step substitutions with the same proof obligation |
| `extract` | Extract by area, depth and DAG sharing, using cell truth tables and arc prices when available | Area-only extraction |
| `compete` | Rank alternative images and isolate supplemental results | Use scheduled replacement opportunities and proposal order |
| `learn` | Online estimators rank local rewrites and learn from verification feedback | Fixed rule ranking without model updates |
| `reuse` | Cache proved local equalities and test speculative projections against known counterexamples | Recheck without reuse |

## Accounting for search effort

With `--theorem-disable none`, the [scheduler](../src/guided17.py) checks each eligible decision after the original action finishes. In a single-period search, if that action added fewer than three children, at most one remaining slot may be used for an alternative. The controller continues with its original parent population and rewards. Only after this search ends do supplemental results join the final selection. Each target period has its own decision budget. Calibration history can be shared across periods.

Let `N` be the effective decision limit, from 32 to 48. When set, `--max-candidates` can lower it to `floor(max_candidates / 3)`. Initial candidates precede the decision budget. Steps are numbered from one.

| Mode | First eligible step | Minimum step difference between attempts | Maximum attempts per period |
|---|---:|---:|---:|
| `auto` | `min(N, 35)` | 5 | 2 |
| `aggressive` | `min(N, 33)` | 3 | 4 |

At `N = 32` only the last step qualifies. Early termination, full steps or a lack of verified proposals can leave all slots unused. A duplicate attempt still counts against the attempt limit. The `budget` and `compete` ablations switch to replacement scheduling, so this table describes the full configuration.

The first eligible attempt supplies a calibration sample, even when every predicted score is nonpositive. The scheduler picks the highest score, except that it prefers a verified modular arithmetic rewrite at the head of the queue if no score is positive. Later attempts require the best score to exceed zero. The score is `max(gain, 0.75 × front_gain) + 0.10 × (1 − confidence)`. Its last term favors exploration when confidence is low. If all remaining scores are nonpositive after calibration, the scheduler stops for this period. Actual mapping and timing determine the winner.

`auto` examines up to 64 Boolean windows with up to 20 proposals per window. `aggressive` raises these limits to 144 and 48. The Boolean path exhaustively checks cuts of at most six independent inputs, confirms the binding against the source graph and composes replacements in topological order.

Record the executed decisions, number of extra mappings, total evaluated candidates, CPU time and wall time. Include frontend work, prediction, online learning and in-search proofs in command time. Measure independent equivalence and timing separately. Work may vary across runs with equal decision budgets.

## Replay and scope

For the first period, `runs/p0/theorem.json` records rule digests, bindings, structural proposals, predictions and attempted actions. The `calibration` field holds the structural statistics. Each prediction includes its `kind`, `area_metric` and `calibration_count` inside `forecast`. Check `stats.native_slots` and `stats.vacant_slots` for native occupancy before supplemental evaluations. `stats.actions` counts attempts and `stats.admitted` counts accepted additions. The replay tool checks local cuts and reconstructs the recorded rewrites. With `--verify` it also checks the selected netlist. Choose the corresponding period index for a multi-period project. Install ABC for larger miters. These checks do not establish general RTL parser correctness, X/Z semantics, state equivalence or physical sign-off.

Normal synthesis uses the shipped rule file. The standalone exporter was tested with Lean 4.30, independently of the 4.19 frontend. Run `make check-theorems` to re-elaborate the proofs. The command `python3 -B tools/compile_rules.py --offline` checks the shipped translation and digest only. Run `make check-theorem-rtl` for the arithmetic integration and tamper test.
