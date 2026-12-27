# LeanSynth 1.8.0 for Linux x86-64

The prebuilt edition includes the Lean frontend, both synthesis engines, SKY130 HD libraries, private Python and Tcl runtimes, examples and a local browser interface. Use Linux x86-64 with glibc 2.35 or newer, libstdc++ providing GLIBCXX_3.4.29, Bash and readlink. Ubuntu 22.04 is the reference environment. Keep the extracted directory intact on a filesystem that permits execution and avoid colons in the installation path.

## First design

Use the archive and the matching checksum file from the same release. No compiler, package manager or network connection is needed to run these commands.

```sh
sha256sum -c LeanSynth-1.8.0-linux-x86_64.tar.gz.sha256
tar -xzf LeanSynth-1.8.0-linux-x86_64.tar.gz
cd LeanSynth-1.8.0-linux-x86_64
./demo
```

The demo checks the engine, synthesizes XOR with a 16 ns period, tests four assignments and prints the report and mapped netlist locations. It creates a unique directory under the current working directory. Choose your own new directory with `./demo my-run`. For a read-only installation, invoke the launchers by absolute path from a writable directory.

## Browser, CLI and scripts

```sh
./leansynth gui .
./leansynth synth lean/examples/selector.sv --top selector --period 16 --verify -o build/rtl
./leansynth run examples/leansynth.toml
./leansynth --json sta build/project
./python3 examples/api/run.py
./tclsh examples/api/run.tcl
```

The Web GUI listens on loopback. If there is no browser, use `--no-open` and forward the port over SSH. Keep the printed session token private. Stop the server with Ctrl+C before continuing in the same terminal. Only run trusted projects. Each synthesis job needs its own fresh output directory. The project example runs a multi-period sweep and creates build/project/reports/index.html.

The bundled Python and Tcl launchers are intended for LeanSynth scripts. With an existing Python 3.10+ interpreter, add the python directory to the module path. In Tcl 8.6 add the tcl directory to auto_path. Load the Tcl API with `package require leansynth 1.8.0`.

## Libraries, registers and SRAMs

Use `--technology FILE.toml` or repeated `--corner NAME=FILE` options for your own Liberty views. Repeat a corner name to combine split libraries. The library-independent mapper supports cells with up to six scalar inputs and can share one cell across multiple outputs. It uses the area units of the first view. See `docs/technology.md` for the supported subset.

The following examples use the bundled libraries. They map a register pipeline and bind a scratchpad to SRAM instances arranged in width lanes and depth banks.

```sh
./leansynth synth examples/state/pipeline.json --period 16 --verify -o build/pipeline
./leansynth synth examples/state/scratchpad.json --period 16 --verify \
    --macro examples/state/demo_banked_macro.json -o build/banked
./leansynth --json sta build/banked
./leansynth --json verify build/banked
```

Use a supported preprocessed RTL module with `--top` or a structural JSON design. Repeat `--macro FILE` for several JSON contracts or compatible Liberty memory descriptions. See `docs/state.md` for flip-flop, latch, clock gate and memory rules. The example SRAM contract supplies an interface. Simulation and implementation require matching models and views.

Review `build/banked/reports/binding.json` and `build/banked/summary.json`. Area includes the mapped logic, bound cells and declared macro area. Residual logic and bank-selection circuitry can add cost. **Timing covers the combinational boundaries only.** Check `boundary_constraints_met`. Full timing remains unchecked, so `--require-timing` cannot pass on these designs. Verification checks boundary equivalence and the saved wrapper. Validate sequential behavior and SRAM timing separately.

## Validation

```sh
sha256sum --quiet -c SHA256SUMS
./python3 tools/check_kernel.py
./python3 tools/test_deploy.py .
./python3 benchmarks/rtl/verify.py
./python3 benchmarks/epfl/verify.py
```

The deployment test exercises NAND and RTL synthesis, register mapping, banked SRAM binding, verification, timing, the Python and Tcl APIs and authenticated local Web requests. `SOURCE_MANIFEST.sha256` refers to the accompanying source release before packaging. Use `SHA256SUMS` for the extracted binary distribution.

Larger combinational equivalence checks may require an external `yosys-abc` or `berkeley-abc` installation. The library-independent mapper can also prove a cover by exhaustive cut composition. Sampled tests alone leave the status unverified. See `docs/analysis.md` for the scope of each check. Power analysis and physical signoff require separate tools.

See the included `LICENSE`, `NOTICE`, `THIRD_PARTY.md` and `runtime/components.tsv` for component records. Build instructions are in the accompanying source release.


See [verification and installation](../../docs/distribution.md) for signatures, the installer and Docker. See [the experiment protocol](../../docs/reproduction.md) for input acquisition and replay.
