# Synthesis architecture

The [command line](projects.md), [Web GUI](web.md), and [Python and Tcl bindings](api.md) use a common project driver. A project supplies a design, timing constraints, a technology selection and a search budget. Each clock period gets its own search. LeanSynth merges the measured results, selects an implementation and publishes a report.

## Explicit libraries

Explicit [Liberty views](technology.md) select the library-independent mapper. Run `make generic` to build it for NAND inputs. Supported RTL inputs also require the [Lean frontend](../lean/README.md). A saved project includes the library functions, normalized timing tables, source fingerprints and effective constraints. Replay and incremental optimization use these snapshots.

| Stage | Operation |
| --- | --- |
| Library import | [The Liberty reader](../src/techlib.py) intersects cells by name, pin set and function across corners. It preserves the input order of each truth table and stores separate output timing views for each physical cell. |
| Graph construction | [The graph reader](../src/techmap.py) represents NAND logic as two-input ANDs with complemented edges. It folds constants and duplicate literals and merges structurally identical ANDs. |
| Structural alternatives | The [portfolio](../src/portfolio.py) retains the original graph and can generate alternatives using decision diagrams, associative rebalancing, arithmetic cuts and window rewriting. |
| Phase mapping | A [second mapper](../src/phase_generic.py) compares input polarities, characterizes drive and load from the supplied library and emits covers for evaluation in the common timing model. |
| Cut enumeration | [The native mapper](../src/techmap.cpp) keeps up to eight candidate boundaries per node, including the node itself. It preserves short cuts and alternatives at wider supports. A usable cell has one to six scalar inputs and one or more nonconstant outputs. |
| Cover selection | A dynamic program evaluates both polarities using estimated delay and area shared among users. A reverse traversal follows the demanded outputs and sizes independent gates using the estimated live loads. |
| Search | The [scheduler](search.md) measures ordinary mappings, imported covers and local edits. It tracks six mapping policies separately from the operations that modify a cover. |
| Measurement | Each step evaluates one candidate. NLDM analysis measures worst delay, setup and hold slack and electrical violations across the selected corners. The search uses these results together with physical cell area to update its estimates. |

For `N` cut inputs the mapper stores all `2^N` Boolean values in one 64-bit word. It evaluates each cut from the original graph, stopping at the same leaf set on both branches of a reconvergent node. The function index includes permutations of the cell inputs and complemented phases. The bounded cut set and heuristic costs can omit a feasible implementation.

### Joint output matching

Two or more live roots can share a cell when their cuts have a common leaf set and their functions agree with distinct cell outputs under one input assignment. For instance, a candidate matching XOR on one output and AND on the other may replace separate sum and carry logic. The same matching rule applies to any supported output tuple. Each shared input must precede every replaced root. This preserves a topological order even when one output has consumers earlier than the other output's original position.

The full search estimates the change in shared area and arrival times, ranks joint proposals by estimated gain and resolves collisions before the final demand traversal. The compact action uses fewer cuts and can retain separate implementations. Physical cell names are used to identify the chosen library views and serialize the netlist.

The exporter emits a single named instance at the first use of a group in topological order. Each physical input pin contributes its capacitance once per corner. Tying two different pins to one signal contributes both capacitances. Each live output drives a distinct net with its own per-corner load and timing arcs. Open outputs receive unique dangling wires. They have no timing endpoints. Replay checks the complete named pin set, charges area once per instance and propagates arrival time and slew separately for each driven output. See [timing fields](technology.md#interpret-timing-and-area) for the difference between instance and output counts.

### Editing a measured cover

The mapper saves ordinary covers and their measured arrivals. A [critical-path rewrite](search.md#critical-path-restructuring) can collapse a short chain, refactor a Boolean function or balance two branches. A [sharing rewrite](search.md#shared-logic) looks for two cones that can reuse a common intermediate result. [Area recovery](recovery.md) traces required times and live references backward to find less expensive cells or cuts. A measured edit can seed another operation for up to four generations. The search keeps original parents available and also refines imported covers.

The [adaptive scheduler](search.md#adaptive-competition) chooses among enabled operations in designated slots and varies the parent cover. A failed edit triggers another mapping in an ordinary batch, or a repeated evaluation in an imported batch. The [project options](projects.md#select-a-search-variant) let users disable each mechanism independently.

### Checking an emitted cover

Before writing a retained candidate, the native mapper checks each live output function against the current batch input and validates phase conversions. When a rewrite introduces an auxiliary gate, the checker composes its function into each consuming root before checking that root. The helper cannot directly drive a primary output. The separate `verify` command reads the emitted netlist and saved Boolean models, checks the interface and simulates the two networks. It enumerates all assignments for up to 12 primary inputs. For larger inputs the sampled vectors can expose a mismatch. A passing proof requires an additional equivalence check.

For Liberty-backed designs, [cut composition](../src/cutcheck.py) can establish equivalence from the stored NAND image. It reconstructs reference literals from the NAND graph. A generated net name proposes a correspondence. The checker exhausts all assignments to its distinct predecessor variables and accepts the correspondence only after the local truth tables agree. Previously proved signals become symbolic inputs to later cuts. Each live output of a shared cell is checked independently. Dangling wires establish no facts and every primary output must match. If direct correspondences fail, [exact sweeping](../src/proof_sweep.py) checks proposed local equivalences. ABC can verify any residual outputs from the original inputs. If the proof cannot be completed, the result remains `unverified`.

## State and memory boundaries

The [stateful input path](state.md) uses a supported RTL subset or a structural JSON description. It binds state elements against the common Liberty views and memory requests against separately supplied macro descriptions. A stateful run without explicit standard-cell files uses the bundled SKY130 HD views through the generic mapper.

The lowerer exposes state outputs to a combinational submodule, maps the logic between boundaries and reconnects the state and memory instances through named ports. The project saves `design/boundary.sv` and a checked wrapper in `design/binding.json`. A digest binds the wrapper to the project. A replay checks the wrapper before extracting the combinational netlist. Total area includes the fixed state and macro costs. Inspect `state_summary` for the counts, residual adapters and selector register bits.

The timing scope is `combinational boundaries only`. These measurements exclude full sequential timing checks, and the NAND equivalence result describes the mapped combinational logic. Validate register behavior, memory behavior and sequential timing independently for signoff.

## Dedicated SKY130 HD engine

The following sections describe the default search for combinational inputs using the bundled SKY130 HD profile.

| Stage | What happens |
| --- | --- |
| Input preparation | The [Lean frontend](../lean/README.md) elaborates supported combinational RTL and emits a reference NAND graph. A project can also supply a [native NAND image](../examples/README.md) directly. |
| Structural exploration | The engine generates candidate decompositions, carry networks, covers and patterns of shared logic. |
| Cell mapping | The [native mappers](../src/native/) enumerate cuts, track polarity and select library cells. They account for shared cones and loads outside a rewrite. |
| Measurement | The [timing engine](../src/timing/) evaluates the selected library's nonlinear delay tables at three process corners. Timing and electrical checks guide pin reassignment and cell sizing. |
| Search | The scheduler ranks candidate netlists and actions using timing, area and measured outcomes. Each new implementation enters the same measurement flow. |
| Publication | The project driver saves per-period results, checks candidate digests and publishes the selected netlist and area–delay frontier. The [analysis commands](analysis.md) rerun timing or functional verification on saved results. |

## Budget and candidate selection

The following schedule applies to the dedicated engine. Explicit views and stateful designs use the [library-independent schedule](search.md#candidate-order-and-budget).

1. Initial generation and mapping seed the candidate pool before the action counter starts. A search action can submit at most three candidates. Duplicate or empty actions still consume a decision.
2. The full schedule starts with a 32-decision phase. The initial policy gets up to 20 decisions when the seed pool contains a feasible implementation, or 28 when timing repair needs more work. A learned policy uses the remaining decisions in this phase to seek improvements under area limits.
3. In a 48-decision search, actions 33, 37, 41 and 45 offer structural rewrites on critical paths. For cuts with up to eight inputs the engine considers arrival order, factoring, polarity, compound gates and Shannon decomposition. It checks the complete local truth table and preserves external loads on shared signals.
4. Actions 35, 39, 43 and 47 offer a choice between neural mappers. Both estimators evaluate the same parent. A contextual ridge estimate and a confidence term determine which eligible mapper runs. Its measured outcome updates the model. Other slots allow timing repair and area recovery.
5. When no eligible parent exists, the scheduler returns the slot to the ranked queue. Search stops early if the queue is exhausted. The engine keeps useful points from the 20- and 32-decision checkpoints alongside the final frontier.

The search derives its reward thresholds from the measured candidates. A user-supplied area cap applies when selecting the output. For example, `--max-area 45 --minimize delay` requests the shortest measured delay at or below 45 µm². Check `area_met` and the violation counts before accepting the result. The [project guide](projects.md#choosing-an-implementation) explains how the driver handles infeasible points and compares clock periods.

## Learning from completed searches

The graph prior predicts zero initial changes by default. Online updates use outcomes from the current run. The two mapper networks train on synthetic cuts using the local cell library, independently of the optional graph prior.

To fit a graph prior with `./leansynth train`, provide complete block output directories for at least two distinct training graphs. Keep each directory intact, including its seed netlists, `summary.json`, `points.csv` and `schedule.csv`. The trainer verifies seed digests, rejects duplicate graph encodings and extracts graph features and actions with observed outcomes. Up to three grouped folds calibrate per-action slopes before the final fit on all supplied runs.

Keep the generated `deploy.json` and `calibration.json` together. The loader checks their digests. Use separate designs for evaluation and restrict access to training runs, weights and netlists.

## Integrating hierarchical operators

A host application supplies a module plan, connection records, area units, observed trial data and a way to measure the assembled design. The hierarchy operators `neighbors`, `restructure` and `compete` score adjacent cuts and select compatible substitutions. Keep each replacement group intact, including all users of shared logic. Verify the serialized module and measure the assembled design before accepting a proposal. The host supplies clock constraints and macro bindings for the design.

## Validation boundaries

Both engines assume ideal interconnect. The dedicated SKY130 HD engine uses three process corners. The generic mapper evaluates each supplied corner. Keep the library, effective SDC, cache state and action limit consistent when reporting changes. Clock time can affect a bounded polishing pass. Report candidate counts and misses alongside area or delay. See [the technology benchmarks](../benchmarks/technology/README.md) for the experimental setup and reported results.

Use trusted local inputs and a dedicated working directory. Keep Python assertions enabled. The included smoke checks exhaust the examples' small truth tables. For a larger circuit, use independent gate-level equivalence and timing checks appropriate to its library, constraints and state elements.
