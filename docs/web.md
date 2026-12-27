# Browser workspace and offline reports

Explicit Liberty views default to [adaptive search](quality.md). Choose `--effort quality` for a decision limit or `--effort fast` for an evaluation limit. The Web search mode sets the corresponding CLI option. The [variant list](quality.md#single-removals) describes quality-mode ablations.

Every project includes `reports/index.html`. The default offline view links to the project netlists. Some browsers open local links in a new page. For a portable file with direct downloads, use `./leansynth report build/project --embed-netlists`. This embeds the selected netlist and all frontier netlists after checking their hashes, up to 32 MiB total. The file will contain your design. Only share it with authorized readers. Repeating `report` without the flag restores the linked view.

The prebuilt package includes the NAND engine and RTL frontend. In a source checkout, run `make` before submitting a NAND job and `make lean` for RTL. To inspect a saved standalone report, open its `reports/index.html` in a modern browser.

```sh
./leansynth gui .
```

The GUI listens on the loopback interface and opens the session URL in the default browser. Use `--no-open` to print the URL only, or `--port 8765` to choose a port. Keep the URL private. Its fragment contains a random token that allows local synthesis jobs in this workspace. The UI stores the token in the current tab's session storage, then removes it from the address bar. Stop the session with Ctrl-C in the terminal.

## Submit a run

1. Choose **New run**. Enter `examples/adder2/nand.txt`, leave **Top module** blank and use a new directory such as `build/demo`. For RTL, use `lean/examples/selector.sv` with top module `selector`.
2. Choose **Technology library**. The default uses bundled SKY130 HD. For your own libraries, choose a technology file, individual Liberty files or named corners as described below.
3. Enter a period of `16` ns for synthesis or several values such as `8, 12, 16` for a sweep. The web form accepts up to 32 distinct periods. Each period receives a budget of 32–48 steps. Threads control how many periods run concurrently, up to 32 in the GUI.
4. Set an objective and an optional area cap. Use µm² for the bundled profile or the area units of the selected Liberty library for custom runs. Choose **Check equivalence** to compare the mapped cells with the lowered NAND image.
5. Leave **Search variant** at **Full search** for a normal run or choose [an ablation](#compare-search-variants). Select **Run synthesis** and expand **Show log** for the latest messages. The run opens automatically when ready. Check the constraint and verification results separately.

The local server submits one job at a time through the same CLI as a terminal run. It accepts a single trusted source and uses the bundled block constraints. Use the CLI for custom SDC, multiple source files, project settings, trained priors or resumption. Open the resulting directory in the GUI. Only use a workspace and designs you trust. This is a local development tool. Avoid reverse proxies, remote exposure and workspaces writable by other users.

For stateful RTL, enter the top module name. A single structural JSON design
can supply its own `top`. If the design contains memory, enter the macro
descriptions in **Macro files (optional)**. This field accepts one
workspace-relative `.json`, `.lib` or `.lib.gz` path per line. An explicit
list replaces the technology file's `macros` list. Leave the field blank to
use the configured list. See the [macro configuration examples](api.md#bind-memory-macros).

## Compare search variants

For a reproducible comparison, choose **Liberty files** and enter
`src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib` from the package root.
Start with **Full search** (`full`). Then repeat the run in a fresh directory
for each of the four individual changes listed below. Keep the input, views,
periods, objective, area cap and steps unchanged.

| Search variant | Recorded value |
| --- | --- |
| Skip critical-path rewrites | `no_critical` |
| Skip sharing rewrites | `no_sharing` |
| Skip area recovery | `no_recovery` |
| Disable adaptive competition | `no_compete` |

**Skip critical rewrites and competition** (`no_both`) combines the first
and fourth changes. The sharing and area recovery options require explicit
Liberty files, named corners, a technology file or a design with state.

Check **Design → Search settings** for the recorded variant. For the
library-independent mapper, **AI Search → Action log** shows the attempted
and executed operators, the number of edits and the parent step. A rewrite
with no edits yields its slot to a new mapping (`cover`). The mapping policy
is shown separately. For scripted comparisons, see the
[Python and Tcl examples](api.md#compare-search-variants).

## Select library files

All files must already exist on the machine running the server. For **Technology file (.toml)** supply the workspace-relative path to a [technology TOML file](api.md#select-a-technology). Each library path inside the file is relative to its containing directory. For **Liberty files**, enter one workspace-relative `.lib` or `.lib.gz` file per line. Each file defines one corner.

To choose corner labels or use split libraries, select **Named corners** and enter one name and path per line. For example, these three files define two corners.

```text
slow=lib/slow-logic.lib
slow=lib/slow-buffers.lib
fast=lib/fast.lib.gz
```

Absolute paths, parent traversal, hidden components, options and symlinks are rejected, including paths inside technology files. Use the CLI if trusted libraries must remain outside the workspace. Check the **Design** page for the selected technology, its digest when available, and the measured corner names. Keep all technology-dependent outputs private if the library terms require it.

## Inspect a run

Use **Open run** with a project directory such as `build/demo`. Launching `./leansynth gui build/demo` loads that project automatically. The browser follows the system language and has an English/中文 switch. The header shows the renderer version. Regenerating a report preserves the synthesis version recorded in the project summary. See [saved projects and checkpoints](compatibility.md#existing-results-and-checkpoints).

| View | What to check |
| --- | --- |
| Overview | The selected implementation, area, worst delay, setup and hold slack, electrical violations and corner delays |
| Design | Top module, sources, technology, period set, search settings and SHA-256 digests |
| Pareto Explorer | Gray evaluated points, blue submitted frontier, green mapped point and the currently selected candidate with a dashed outline |
| Timing | Measurements for each configured corner, setup and hold paths where trace files are available |
| AI Search | Per-step reward magnitudes and the underlying recorded actions. Select a bar or row for details |
| Verification | Coverage, method, pass/fail/unverified status and any reported counterexample |

For a stateful design, **Overview** and **Design** also display register,
memory and macro instance counts, state area and macro area. The **Timing
scope** banner applies to every view, including offline reports.
`combinational boundaries only` means the displayed slack covers the
combinational paths between boundaries. Register and memory timing checks
are outside this scope. The **Timing** view identifies the output pin on
each traced cell when available, so paths through different outputs of the
same physical instance can be distinguished.

Click a frontier point or table row and use **Netlist** to download that implementation. The **Mapped netlist** button always exports the original synthesis choice. Selecting a different point changes only the view. **Export CSV** includes the full candidate digests. The browser server checks the digest of each netlist download.

To verify or time a particular candidate, pass the digest to the
[`candidate` command](projects.md#analyze-another-frontier-point). Candidate reports stay separate from the original mapping.

## Read offline

```sh
./leansynth report build/demo --open
```

Open `build/demo/reports/index.html` directly to inspect the same views without a server. The HTML embeds the data and chart code. To keep Verilog download links working, preserve the relative locations of `netlist/mapped.v` and `pareto/candidates/` beside `reports/`. Offline links read those files directly. The report may contain private design names, timing paths and metrics. Review it before sharing.

When timing traces are missing, run `./leansynth sta build/demo`. For a separate check of the lowered NAND image against the mapped cells, run `./leansynth verify build/demo`. Reopen the run to see updated reports. A sampled check alone leaves equivalence unverified. The equivalence scope excludes RTL elaboration, and the timing values are internal STA measurements.
