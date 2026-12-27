# Python and Tcl APIs

[Theorem options and replay](theorem.md)

Explicit Liberty views default to [adaptive search](quality.md). Choose `--effort quality` for a decision limit or `--effort fast` for an evaluation limit. In Python set `effort="quality"` or `effort="fast"`. The Tcl wrapper accepts the CLI flags.

The [1.x interface policy](compatibility.md) covers public entry points,
result fields and project checkpoints. The release identity comes from the root
`VERSION` file. Keep it with the CLI and both bindings.

Both bindings launch one CLI process per call, using an argument vector and
the `--json` flag. Each successful call returns a dictionary
decoded from the CLI response. Synthesis parameters, artifacts, defaults and
validation are shared with the CLI. Use a fresh output directory per new run.
Only pass trusted designs, constraints, project files, models and run directories.

## Try the same design in both languages

The two examples synthesize the included XOR graph at 16 ns with a 32-action budget,
require timing closure and invoke verification. Compare the area, delay and
netlist SHA-256 printed by each program.

From the root of a source checkout on Linux, build and run the examples.

```sh
make -j4
PYTHONPATH=python python3 -B examples/api/run.py
tclsh examples/api/run.tcl
```

In the prebuilt package, run `./python3 examples/api/run.py` and
`./tclsh examples/api/run.tcl` from the extracted package directory.

The [Python example](../examples/api/run.py) writes `build/api-python`.
The [Tcl example](../examples/api/run.tcl) writes `build/api-tcl`.

## Select a technology

Omitting technology options uses the bundled SKY130 HD library. For other
libraries, provide compatible Liberty files for your process. Each example
below assumes you have placed those files in `lib/`. Keep pin meanings and
cell functions consistent across corners. Use matching clock and I/O
constraints for comparisons. The first corner supplies cell areas.
For explicit libraries the `area_um2` and `max_area_um2` fields retain
their API names and use the library's native area units. Check the
library documentation before comparing areas across processes.

For example, in `technology.toml` give each corner a name and a file path
relative to that TOML file. To join multiple parts of a library at one
corner, give `liberty` a list of paths instead.

```toml
[technology]
name = "example_cells"

[[technology.corners]]
name = "slow"
liberty = "lib/slow.lib"

[[technology.corners]]
name = "fast"
liberty = "lib/fast.lib.gz"
```

Pass a single selection to `synth`, `explore` or `block`. Both bindings
also accept a project file through `run`. In a project file the
`[technology]` table can supply the same corner definitions.

```python
import leansynth

tech = leansynth.Technology.from_file("technology.toml")
result = leansynth.synth(
    "examples/adder2/nand.txt", period=16, technology=tech,
    output="build/python-cells", verify=True,
)
print(result["technology"], result["technology_sha256"])
```

The Tcl helper returns a list of CLI arguments. Expand it using `{*}`.

```tcl
lappend auto_path [file normalize tcl]
package require leansynth 1.8.0
set tech [::leansynth::technology from_file technology.toml]
set result [::leansynth::synth examples/adder2/nand.txt --period 16 \
    --output build/tcl-cells --verify {*}$tech]
puts [dict get $result technology_sha256]
```

You can also select files directly. Choose **one** of these forms per
invocation. Paths supplied as arguments resolve from the process working
directory. A repeated corner name joins files for that corner.

| Input | Python keyword | Tcl arguments |
| --- | --- | --- |
| Technology file | `technology="technology.toml"` | `--technology technology.toml` |
| One file per corner | `liberty=["a.lib", "b.lib.gz"]` | `--liberty a.lib --liberty b.lib.gz` |
| Named corners | `corners={"slow": "a.lib", "fast": "b.lib"}` | `--corner slow=a.lib --corner fast=b.lib` |
| Split files at one corner | `corners={"slow": ["a.lib", "b.lib"]}` | `--corner slow=a.lib --corner slow=b.lib` |

For reuse in Python, pass `technology=Technology.from_liberty(["a.lib", "b.lib"])`
or `technology=Technology.from_corners({"slow": ["a.lib", "b.lib"]})` after
`from leansynth import Technology`. In Tcl use
`::leansynth::technology from_liberty a.lib b.lib` or
`::leansynth::technology from_corners slow a.lib slow b.lib`. For explicit
files use `technology_name="example_cells"` or `--technology-name example_cells`
to set the display name. Configuration files take that name from the table.

## Compare search variants

For the three structural ablations, leave `variant="full"` and set
`theorem="auto"`. The independent `theorem_disable` option accepts
`none`, `predict`, `budget` or `word` as well as the existing
[theorem ablations](theorem.md). Tcl forwards the corresponding
`--theorem` and `--theorem-disable` flags. Both options use the same
names with underscores under `[search]` in TOML.

Use an unsigned combinational RTL source to exercise word reconstruction.
The default `off` retains the original controller.

```python
import leansynth

for disable in ("none", "predict", "budget", "word"):
    result = leansynth.synth(
        "block.sv", top="block", liberty="cells.lib", period=16, steps=48,
        effort="quality", theorem="auto", theorem_disable=disable,
        output=f"build/rtl-{disable}", verify=True,
    )
    print(disable, result["area_um2"], result["worst_ns"])
```

### Controller ablations

Pass `variant=` in Python or `--variant` in Tcl to `synth`, `explore` or
`block`. The default is `full`. For `run`, set `variant` under `[search]`
in the project TOML. Both `resume` and `optimize` inherit the saved variant.

| Value | What the search skips |
| --- | --- |
| `no_critical` | Critical-path rewrites |
| `no_sharing` | Rewrites of shared logic cones |
| `no_recovery` | Area recovery |
| `no_compete` | Adaptive competition between search policies |
| `no_both` | Both critical-path rewrites and adaptive competition |

`no_sharing` and `no_recovery` require explicit Liberty views or a design
with state. These examples select the included nominal view explicitly.
Keep the same library, period, objective and budget in the `full` run and
each ablation. Use separate output directories for each result.

```python
import leansynth

lib = "src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib"
for variant in ("full", "no_critical", "no_sharing", "no_recovery", "no_compete"):
    result = leansynth.synth(
        "examples/adder2/nand.txt", liberty=lib, variant=variant,
        period=16, steps=48, output=f"build/py-{variant}",
    )
    print(result["variant"], result["area_um2"], result["worst_ns"])
```

```tcl
lappend auto_path [file normalize tcl]
package require leansynth 1.8.0
set lib src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib
foreach variant {full no_critical no_sharing no_recovery no_compete} {
    set result [::leansynth::synth examples/adder2/nand.txt --liberty $lib \
        --variant $variant --period 16 --steps 48 --output build/tcl-$variant]
    puts [list [dict get $result variant] [dict get $result area_um2] [dict get $result worst_ns]]
}
```

Read `schedule.csv` or the [Web action log](web.md#compare-search-variants)
to distinguish attempted rewrites from the operations that ran.

## Bind memory macros

For a stateful RTL design with inferred memory, supply the top module and
the memory descriptions. You can also pass a single structural JSON design
that declares its own `top`. The examples assume you have the design and
matching cell and memory libraries locally.

```python
import leansynth

cells = leansynth.Technology.from_liberty("lib/cells.lib")
memory = ["lib/sram.json", "lib/cache.lib.gz"]
result = leansynth.synth(
    "rtl/buffer.sv", top="buffer", output="build/python-buffer",
    technology=cells, macros=memory, period=16,
)
print(result["state_summary"], result["timing_scope"])
```

The Python keywords `macro` and `macros` both accept one path or an iterable.
Use one keyword per invocation. To reuse a configuration, pass
`technology=cells.with_macros(memory)` and omit the separate keyword.
The Tcl helper expands to one `--macro FILE` argument pair per file.

```tcl
lappend auto_path [file normalize tcl]
package require leansynth 1.8.0
set cells [::leansynth::technology from_liberty lib/cells.lib]
set memory [::leansynth::technology from_macros lib/sram.json lib/cache.lib.gz]
set result [::leansynth::synth rtl/buffer.sv --top buffer --period 16 \
    --output build/tcl-buffer {*}$cells {*}$memory]
puts [dict get $result state_summary]
puts [dict get $result timing_scope]
```

You can keep the selection in the project's `[technology]` table or in
a technology file. Paths resolve relative to the TOML file. An explicit
macro list supplied at invocation replaces the configured list.

```toml
[technology]
liberty = "lib/cells.lib"
macros = ["lib/sram.json", "lib/cache.lib.gz"]
```

Stateful summaries include `registers`, `memories`, `macro_instances`,
`state_area` and `macro_area` under `state_summary`. Check `timing_scope`
before interpreting delay or slack. The scope `combinational boundaries only`
excludes register and memory timing checks. A passing run does not establish
sequential timing closure.

Check `timing_applicable` in the stateful summary and the `sta` response
before reading timing values. When no combinational endpoint is active,
this flag is false and `boundary_constraints_met` in the summary is null.
Delay and slack retain their numeric types for compatibility. They carry
no timing measurement in this case and `compare` omits their differences.

## Python 3.10+

Add the checkout's `python` directory to `PYTHONPATH`. The source edition uses
the current Python executable. The prebuilt edition calls the packaged launcher. Pass a project directory
to `Client(cwd=...)` to resolve relative paths there. The optional progress
callback receives each stderr line without its trailing newline. Module-level
functions such as `leansynth.synth` use the current directory and no callback.

```python
from pathlib import Path
import sys
from leansynth import Client, LeanSynthError, __version__

ls = Client(cwd=Path.cwd(), progress=lambda line: print(line, file=sys.stderr))
print(__version__, ls.doctor()["checks"])
try:
    report = ls.synth(
        "examples/adder2/nand.txt",
        output="build/adder-api",
        period=16,
        steps=48,
        require_timing=True,
    )
    print(report["area_um2"], report["worst_ns"])
    print(ls.verify("build/adder-api"))
except LeanSynthError as err:
    print(err.returncode, err.result, file=sys.stderr)
    raise
```

Use keyword arguments for CLI options. For example, `max_area=50000` becomes
`--max-area 50000`. A value of `True` enables a flag, `False` or `None` omits
it, and a list or tuple supplies multiple values. A source can be a path or
a sequence of paths. Supply individual file names for multiple RTL inputs.
`include=["rtl/common", "rtl/include"]` and `define=["SYNTH", "WIDTH=8"]`
repeat the corresponding CLI option for each item, in order.

| Python call | CLI entry point |
| --- | --- |
| `ls.doctor(strict=True)` | `doctor --strict` |
| `ls.prepare()` | `prepare` |
| `ls.synth(src, output=out, period=16)` | `synth SRC --output OUT --period 16` |
| `ls.explore(src, output=out, periods=[8, 12], budget="30m")` | `explore SRC --periods 8 12 --output OUT --budget 30m` |
| `ls.run("leansynth.toml")` | `run leansynth.toml` |
| `ls.optimize(parent, output=out)` | `optimize PARENT --output OUT` |
| `ls.resume(out)` | `resume OUT` |
| `ls.report(out, open=True)` | `report OUT --open` |
| `ls.sta(out)` | `sta OUT` |
| `ls.verify(out)` | `verify OUT` |
| `ls.candidate(out, sha)` | `candidate OUT SHA --sta --verify` |
| `ls.compare(left, right)` | `compare LEFT RIGHT` |
| `ls.block(src, out, period=16)` | `block SRC OUT --period 16` |
| `ls.train(model, [a, b])` | `train MODEL A B` |

For exact argv control use `ls.call("synth", src, "--output", out, "--period", "16")`.
On a nonzero exit the raised `LeanSynthError` contains `returncode`, decoded
`result` if available, raw `stdout` and the last 80 stderr lines in
`diagnostics`. For example, status 3 from a required timing check can still
carry the run metrics. Successful processes with malformed JSON also raise this
exception. Local launch errors propagate as Python exceptions.

## Tcl 8.6

Add the `tcl` directory to `auto_path`. The prebuilt edition uses the bundled
launcher. The source edition uses the executable in `env(PYTHON)` or defaults
to `python3`. To override that setting in the source edition, set
`::leansynth::python` after loading the package.
Progress goes to `stderr`. Set `::leansynth::diagnostics` to an open writable
file channel to keep a log instead.

Use `package require leansynth 1.8.0` to select the public scripting interface.
Read `$::leansynth::version` for the product release.

```tcl
lappend auto_path [file normalize tcl]
package require leansynth 1.8.0
puts $::leansynth::version
set out build/adder-tcl
set opts [list --output $out --period 16 --steps 48 --require-timing]
try {
    set r [::leansynth::synth examples/adder2/nand.txt {*}$opts]
    puts [dict get $r area_um2]
    puts [::leansynth::verify $out]
} trap {LEANSYNTH EXIT} {message details} {
    puts stderr $message
    if {[dict exists $details -leansynth-result]} {
        puts stderr [dict get $details -leansynth-result]
    }
    exit [lindex [dict get $details -errorcode] 2]
}
```

Each CLI command in the table has a matching Tcl procedure with the same
arguments as the CLI. For example, `::leansynth::compare $a $b` and
`::leansynth::call compare $a $b` are equivalent. Pass options as separate
words and use `{*}` to expand a list. Prefix file names beginning with pipeline
or redirection symbols with `./` so Tcl treats them as paths.

Objects decode to dictionaries, arrays to lists, booleans to 1 or 0 and null
to the empty string. To keep JSON types distinct, request the original JSON
text with `::leansynth::json compare $a $b`. Convert a response later with
`::leansynth::decode $text`. A nonzero CLI exit raises a Tcl error with
`-errorcode` equal to `{LEANSYNTH EXIT status}`. The options dictionary
includes `-leansynth-json` for captured stdout and `-leansynth-result` when it
contains a valid JSON object.

## Frontier analysis

In Python use `leansynth.candidate(run, digest, sta=True, verify=True)` or
`leansynth.optimize(run, candidate=digest, output=new_directory)`. In Tcl use
`::leansynth::candidate $run $digest --sta --verify` or
`::leansynth::optimize $run --candidate $digest -o $new_directory`.
Use the full SHA-256 from the current published frontier. See
[candidate reports](projects.md#analyze-another-frontier-point) and
[the limits of equivalence checks](analysis.md).
