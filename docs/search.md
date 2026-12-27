# Search with explicit Liberty views

Explicit Liberty views default to [adaptive search](quality.md). Choose `--effort quality` for a decision limit or `--effort fast` for an evaluation limit. The remainder of this guide describes **fast mode**.

For [explicit Liberty views](technology.md) and [designs with state](state.md), LeanSynth searches over alternative logic graphs and cell mappings. A **cover** is a complete implementation of a combinational graph. Each period has its own budget for measuring covers and their descendants. The same nonlinear delay model (NLDM) evaluator scores candidates across the configured corners.

For a combinational design with the built-in `sky130hd` profile, see the [dedicated engine](architecture.md#budget-and-candidate-selection). Passing the bundled Liberty files explicitly selects the library-independent flow described here.

## Run a controlled comparison

Start at the package root with the prebuilt edition or run `make generic` in the source edition. The commands below select one supplied corner and give each run the same period and action budget. Use a fresh output directory for each run.

```sh
lib=src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib
for variant in full no_critical no_sharing no_recovery no_compete
do
    ./leansynth synth examples/adder2/nand.txt --corner tt="$lib" \
        --period 16 --effort fast --steps 48 --variant "$variant" --verify \
        -o "build/search-$variant" || exit 1
done
./leansynth --json compare build/search-full build/search-no_recovery
```

| Variant | Change from `full` |
| --- | --- |
| `full` | Enable all four mechanisms. This is the default. |
| `no_critical` | Skip critical-path restructuring. |
| `no_sharing` | Skip paired rewrites that introduce a shared calculation. Ordinary mapping can still share logic and pack multi-output cells. |
| `no_recovery` | Skip the fixed-period area recovery pass. Ordinary mapping can still select small cells. |
| `no_compete` | Use the balanced mapping policy, fixed operation schedules and the latest base cover. Disable edit chaining and the final adaptive refinement batch. Structural alternatives and phase mapping remain enabled. |
| `no_both` | Combine `no_critical` and `no_compete`. Sharing rewrites and area recovery remain available. |

The last option tests two changes together. For individual ablations compare each of the four single changes against `full`. Use `--variant` on `synth`, `explore` or `block`, or set `variant` under `[search]` in a project TOML file. The [Web GUI](web.md#compare-search-variants) and [Python and Tcl bindings](api.md#compare-search-variants) expose the same choices.

## Structural alternatives and mapping

The [project scheduler](../src/portfolio.py) keeps the original structurally hashed AND graph with complemented edges. At 32 or more steps and 12 or more original AND nodes, it can also use the following [library-independent transformations](../src/logic_seeds.py).

| Route | Construction |
| --- | --- |
| `bdd` | Merge equal or complementary functions and try factored Shannon decompositions. Check output identities with a shared reduced ordered binary decision diagram. |
| `assoc` | Reassociate conjunctions and share products. Complemented edges delimit products. |
| `counter` | Identify paired sum and carry functions, check both signed truth tables and rebuild the arithmetic cones. |
| `cone` | Rewrite bounded windows while checking their observable outputs. |

The project prepares these graphs once for all periods. It checks the input, manifest and graph hashes before reuse. See `design/structures/portfolio.json` for the staged graphs and `seeds.json` in the same directory for proposal and skip details when generation runs.

Structural fingerprints suppress duplicates. The generator rejects a graph if it increases the live node count by more than 35% without reducing depth. It compares outputs exhaustively for up to ten input bits and on 256 deterministic assignments otherwise. Sampled comparisons alone cannot establish equivalence.

Two mappers operate on these graphs.

* The [ordinary cut mapper](../src/techmap.cpp) explores cell covers under several cost policies. It supports [joint output matching](architecture.md#joint-output-matching) and edits to measured implementations.
* The [dual-phase mapper](../src/phase_generic.py) tracks positive and negative functions, arrival times and output slews at each corner. It samples the library tables on a grid of five slew and six load values. In the project's bounded mode the [native solver](../src/native/phase_generic.cpp) retains up to four area–time states per load context, with a second context for selected load-sensitive internal signals. It uses single-output cells and requires a characterized inverter. Each emitted gate must match a retained cut identity or an exact polarity conversion. The ordinary evaluator then measures the imported netlist using the full tables.

The phase solver uses the global delay budget (period less setup uncertainty and maximum input and output delays), input slew and output load. The common evaluator also applies the configured port overrides. Both mapping paths can try a bounded chain of buffers or inverter pairs to repair hold on a direct primary-input to primary-output connection. This repair covers only those bypasses.

## Four mechanisms

### Critical-path restructuring

The [rewrite pass](../src/techrewrite.h) starts from the worst setup path of a measured cover. It visits the path from the output toward the inputs and considers windows of two or three single-output gates. An intermediate result with an external consumer stays available at the edge of the window. The pass reconstructs the target function from the original graph on up to six distinct inputs.

It tries a single matching library cell, factorizations of the form `H(G(X), Y)` with either intermediate polarity and, where space permits, two branches feeding one final gate. It estimates local speed using the parent's measured input arrivals and library delay estimates. Added area reduces the score. A full timing evaluation then accounts for changed loads and slews outside the window.

### Shared logic

The same pass examines neighboring cones fed by signals on or near the critical path. Two disjoint replacements can share an intermediate gate when its cell and ordered input signals match. The search counts the common gate once, requires an estimated area saving and penalizes estimated slowdown. It places the shared gate before its earliest consumer. The two output functions are checked independently with the shared gate included in each function.

This mechanism can pair two distinct roots that use a common expression. [Joint output matching](architecture.md#joint-output-matching) instead uses different pins of one physical multi-output cell during ordinary mapping. That capability remains available in the sharing ablation.

### Area recovery at a fixed period

The [area recovery pass](recovery.md) propagates setup and hold requirements backward. It examines drive sizes and symmetric pin assignments. Ordinary graph mappings also support opposite polarities and alternative cuts. A gate contributes an area saving only when its final consumer releases it. Local timing and electrical estimates screen proposals. The complete candidate receives the same multi-corner measurement as an ordinary cover.

### Adaptive competition

The [mapper](../src/techmap.cpp) chooses among six ordinary mapping policies named `area`, `balanced`, `speed`, `drive`, `sharing` and `compact`. It tries each unvisited policy before using measured rewards and an exploration bonus. A [transfer policy](technology.md#compare-runs-and-train-a-prior) can initialize the estimates.

Within each batch the [scheduler](../src/techsearch.h) tracks outcomes for ordinary mapping and the three edit families. It protects the latest base cover, a fast cover, a small cover and one ranked by setup feasibility and area. The ranked choices favor fewer electrical violations and less hold shortfall first. A preferred parent can still miss its constraints.

With competition enabled, a separate descendant can seed a different edit family for up to four successive generations. An edit qualifies only if electrical violation count, hold shortfall and setup shortfall do not increase relative to its parent. Recovery must also reduce area. Edits undergo local function checks against the batch input before reuse. If an extension produces no change, the scheduler retries from a base cover.

The improvement score first compares electrical violations, hold shortfall and setup feasibility. It then rewards area savings at the deadline and delay reductions within a reference area. A design that still misses setup can earn credit for reducing the delay. These references come from measured covers. A user-specified `--max-area` applies during [output selection](projects.md#choosing-an-implementation).

## Candidate order and budget

One step counts one scored implementation, including the first measurement of an imported candidate. The [effective project budget](projects.md#what-a-budget-means) applies separately to each period. The scheduler uses a single ordinary batch for fewer than 32 steps or fewer than 12 original AND nodes. Otherwise it divides the budget among batches.

1. **Allocate slots.** For a budget of `B` steps, competition reserves `min(10, floor(B/6))` for final refinement. The phase mapper gets up to `min(3, floor(B/16))` attempts, reduced to one above 32,768 original AND nodes. Each attempt reserves two steps below 40 total steps and three otherwise.
2. **Map the original and alternatives.** The remaining steps fund ordinary batches. Choose up to `min(3, floor(B/16))` alternatives in ascending node count. Divide the steps above the original graph's first twelve equally among them, rounding down and capping each alternative at eight. Assign the balance to the original graph, which runs first.
3. **Import phase candidates.** Try the original at the requested deadline, then the smallest alternative if available, then the original for speed and finally for area. Stop at the attempt limit. A missing cover or repeated phase netlist leaves its evaluation slots available. Deduplication here compares netlist digests within the phase attempts.
4. **Use the balance.** With competition enabled, select one retained parent and refine it using all remaining steps. Otherwise spend unused slots on ordinary mapping of the original graph.

For example, a 48-step run with three alternatives, three distinct phase candidates and competition enabled can allocate 13 steps to the original, six to each alternative, three to each phase batch and eight to final refinement.

### Within a batch

Each ordinary batch restarts the operation schedule. Its first eight steps and subsequent odd steps generate covers. Even steps from ten cycle through critical restructuring, recovery, sharing, recovery, sharing, critical restructuring, recovery and ordinary mapping. Starting at local step 32, every eighth step can select a different enabled operation using measured gain and an exploration bonus. A disabled or unsuccessful edit returns its slot to ordinary mapping.

An imported batch starts by measuring the supplied cover. Later steps cycle through recovery, critical restructuring, sharing, recovery, sharing and critical restructuring, advancing to an enabled operation when necessary. If the edit fails, the evaluator measures the base cover again. A single measured edit can change several local windows.

### Choosing a refinement parent

The scheduler scores retained candidates by improvement at fixed area, clipped area–delay hypervolume and progress at the fast end of the frontier. Parent selection also considers setup feasibility, the native ranking and edit depth. For graphs with at most 12,000 original AND nodes and multiple parent choices, a [graph model](../src/transfer_graph.py) learns from the current period's measured netlists. Its features include Boolean function classes, relative drive strength, connectivity and logic depth. Its bounded predictions influence parent selection only. The optional mapping-policy prior is separate.

An incremental run checks the parent population, input, technology, constraints and period before remeasuring inherited netlists. A better-ranked inherited netlist can replace the refinement parent for a combinational design without a fixed wrapper.

The budget counts evaluations, including repeated implementations. Graph construction, internal mapping alternatives, timing replay, inherited population checks, verification and export can consume additional time. Equal step counts do not guarantee equal runtime or equal numbers of distinct netlists. Keep the parent, prior, corner order and effective constraints fixed when comparing runs.

For low-level callers, `techmap.map_design` retains its single-graph interface and `techmap.retime` replays a supplied mapping. The [explicit-library project flow](../src/techflow.py) calls `portfolio.map_design` to coordinate batches.

## Read the results

Open `schedule.csv` to inspect all trials. Use `period` and `step` together to identify an action.

| Field | Interpretation |
| --- | --- |
| `route`, `decision` | Source graph or refinement batch and the recorded mapping decision. Step numbers span all batches in a period. |
| `attempt`, `operator` | The scheduled operation and the one actually measured. For example, `attempt=critical` with `operator=cover` records a fallback. |
| `parent_step`, `edits`, `edit_depth` | Source step when available, number of local changes and depth of the edit chain in the batch. |
| `arm` | Ordinary mapping policy, inherited by edits. Imported batches use the `imported` label, consume the same budget and are excluded from ordinary arm training. Use `route` to identify the mapper. The `sharing` policy and the `sharing` operator have different roles. |
| `reward`, `added` | Normalized score and whether the batch retained a netlist for that trial. |
| `fixed_gain`, `prediction` | Credit computed during parent selection and the graph estimate when evaluated. A blank prediction indicates no estimate. |
| `hold_pads` | Number of delay cells added to direct bypass paths in the batch. |

Each batch favors fewer electrical violations and then less hold shortfall. For equal feasibility on those checks, it retains area–delay trade-offs. The period's `points.csv` combines retained and inherited netlists by digest. The published `pareto/frontier.csv` merges hold- and electrical-clean points across completed periods. A point can still miss setup or exceed an area cap. To assess fixed-period area, compare only points that meet the same period and constraints. To assess delay at a fixed area, apply the same area cap to both sets.

`compare` records the intended difference in `checks.variant`, so the overall `matched` flag is false for two different variants. Check the other fields individually before interpreting differences. The [technology benchmarks](../benchmarks/technology/README.md) document the measurement protocol and experimental results.

## Limits

Structural generation skips images above 32 MiB, 300,000 AND nodes or 100,000 input and output bits combined. Individual transforms impose additional work limits. The mappers bound cut counts, states and rewrite windows. Estimates and pruning can exclude better implementations. Use [verification and timing replay](analysis.md) on the exported result in addition to [local function checks](architecture.md#checking-an-emitted-cover).

For a stateful design the wrapper stays fixed and timing covers only the combinational boundaries. If `timing_applicable` is false, there is no active timing endpoint to compare.
