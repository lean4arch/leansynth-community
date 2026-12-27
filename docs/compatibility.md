# LeanSynth 1.x public interfaces

Read the product version from the root `VERSION` file or the command line.
Use `doctor` to check whether the current installation can synthesize designs.

```sh
./leansynth --version
./leansynth --json --version
./leansynth --json doctor
```

In the JSON response, `version` is the public release (`1.8.0`). The `kernel`
field is an internal engine identifier for tracing synthesis results. Use
`version` to select the public interface.

In Python, read `leansynth.__version__` or `leansynth.doctor()["version"]`.
In Tcl, use `package require leansynth 1.8.0` and read `$::leansynth::version`.

The default library is SKY130 HD. Combinational designs use its dedicated
engine unless you supply explicit [Liberty views](technology.md). Designs
with state or memories use the library-independent mapper, even when they
use the bundled views. Use `synth`, `explore` or `run` for these designs.
Supply SRAM descriptions with repeated `--macro FILE` arguments or the
`macros` key under `[technology]`. See [the project examples](projects.md#registers-and-srams)
and the [Python and Tcl bindings](api.md#bind-memory-macros).

## Stability policy

Within 1.x the following interfaces retain their existing names, inputs and
meanings. Consumers should accept extra JSON fields and CSV columns, and read
CSV columns by header. A future incompatible change to these interfaces
requires a new major version. Bug fixes and changes to runtime, selected
netlists or numerical results do not by themselves change the API.

| Surface | Public contract |
| --- | --- |
| [Command line](projects.md) | Documented arguments of `doctor`, `prepare`, `block`, `synth`, `explore`, `run`, `resume`, `optimize`, `candidate`, `sta`, `verify`, `report`, `compare`, `train` and `gui`. Use `--json` for automation. |
| [Project configuration](projects.md#input-and-configuration) | TOML sections, keys, units and resolution of relative paths. Command-line options take precedence over project settings. |
| [Python](api.md) | Module functions, `Client`, its documented methods, the progress callback and `LeanSynthError` fields. |
| [Tcl](api.md#tcl-86) | The `::leansynth` procedures for the same commands as Python, `call`, `json`, `decode`, and structured exit errors. |
| [Web GUI](web.md) | `gui` launches the loopback workspace and `report` rebuilds the standalone HTML. Use the CLI or language bindings for scripted access. |
| [Results](projects.md#output-and-automation) | Selected netlist and published project paths, output units and the fields below. |

Diagnostic wording, progress messages, help formatting, internal module names,
the browser's session protocol, intermediate files in `runs/`, model internals
and individual search events can change. Treat project checkpoints as opaque
files managed by the CLI.

## Machine-readable results

When a command completes with `--json`, read one JSON object from standard
output and diagnostics from standard error. The GUI starts a session and
returns its response after the session ends. Help is plain text.

* `doctor` returns `version`, `kernel`, `ready`, `checks`, `rtl` and `abc`.
  Individual check names vary between the source and prebuilt packages.
* With the built-in profile, `block` writes a flat output directory.
  With explicit Liberty views, it writes a project. Its summary includes
  `input_sha256`, `sdc_sha256`, `output_sha256`, `period_ns`, `area_um2`,
  `worst_ns`, `setup_slack_ns`, `hold_slack_ns`, `electrical_violations`,
  `meets_constraints`, `variant`, `budget`, `executed` and `pareto_points`.
* `synth`, `explore`, `run`, `resume` and `optimize` return project summaries.
  In addition to the metric names above, these include `version`, `kernel`,
  `top`, `technology`, `nand_sha256`, `periods`, `requested_periods`,
  `status`, `area_met`, `verification`, `elapsed_s` and `report`.
  For RTL, the source digest and the lowered NAND digest describe different
  representations. `budget` is per period and `executed` counts actions
  across completed periods.
* Projects using the library-independent mapper include `corner_order`,
  `technology_sha256`, `library_sha256` and `logic_sha256`. Keep the
  compiled tables and logic definitions with the project for replay.
* `status` in a project summary is `complete` or `partial`.
  `verification` in that summary, and `status` in a verification result,
  are `pass`, `fail` or `unverified`. See [verification scope](analysis.md).
* `candidate` identifies a point with `candidate` (the full SHA-256 digest)
  and `period` in ns. It returns `timing` or `verification` for each requested
  analysis. It preserves the original project selection.
* `compare` reports `matched`, `checks`, `timing_comparable`,
  `identical_netlist` and `right_minus_left`. Check the flags before
  interpreting a delta. Execution conditions outside the recorded inputs,
  such as system load, may differ even when the metadata matches.

Time and slack fields ending in `_ns` use nanoseconds. Wall times ending
in `_s` use seconds. Read `area_unit` in the project summary before using
`area_um2` or `max_area_um2`. The dedicated SKY130 HD engine reports µm².
The library-independent mapper uses area values from the first corner.
Supply macro areas in the same units. Check the
[exit status](projects.md#output-and-automation) as well as the result.
Exit 2 normally returns an `error` string. Exits 3, 4 and 5 can carry
useful measurements even when a limit, check or time budget failed.
An interrupted process can exit before emitting a response.

## Projects with state or memories

A project with a `binding_sha256` includes a checked wrapper in its netlist.
The following fields define the scope of its results.

| Field | How to use it |
| --- | --- |
| `state_summary` | Read the cell counts and the contributions `state_area` and `macro_area` to the reported total. Check `residual_adapters` and `selector_register_bits` for logic outside this estimate. |
| `timing_scope` | The value `combinational boundaries only` applies to delays and slacks. |
| `boundary_constraints_met` | The selected boundary logic passes setup, hold and electrical checks and the reported area satisfies any cap. |
| `full_timing_checked`, `meets_constraints` | Both are false. A request for `--require-timing` cannot succeed on boundary timing alone. |
| `sequential_equivalence` | A passing `verify` result sets this to false. The check establishes combinational agreement and the integrity of the binding. |

Use [the state and memory guide](state.md#what-the-checks-establish) to
interpret the binding report and plan independent timing and functional checks.

## Existing results and checkpoints

* Use `compare` to read complete native block or project outputs. Project
  operations such as `resume` require a project directory.
* Use `gui` or `report` on existing project results. A report rebuild keeps
  the recorded solver version and renders the current interface. Back up
  archived outputs before regenerating files in place.
* Keep the design, constraints, checkpoints and period directories together.
  Retain access to the same parent run, model and search overrides.
  Use `resume` to validate completed periods and run missing ones. The new
  summary records the current product version. Explicit-library projects must
  resume under their recorded search version with unchanged structural proposals.
  For earlier projects, use the original release to finish missing periods.
  For a completed project, use `optimize` with a new output directory to
  remeasure the inherited candidates. Never edit recorded hashes
  to bypass a validation failure.
* A frontier analysis or seeded refinement requires an exported candidate
  and its original submitted-population checkpoint. If a run lacks
  either, keep the original directory and start a fresh project.
