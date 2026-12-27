# Building the Linux x86-64 distribution

Users of the prebuilt distribution can follow [the installation guide](USAGE.md) or [中文说明](README.zh-CN.md). The following instructions are for release maintainers.

Include both synthesis engines, the Lean frontend, the bundled SKY130 HD views and the [state and SRAM examples](../../docs/state.md). Structural JSON uses the frontend to lower the logic between state boundaries. Custom [Liberty views](../../docs/technology.md) are runtime inputs. A packaged demonstration SRAM contract describes an interface and supplies no simulation or physical implementation.

Start with a clean Ubuntu 22.04 x86-64 build system, GNU binutils, make, g++, CPython 3.10 from Ubuntu, NumPy from Ubuntu, Tomli 2.4.1, Tcl 8.6, Git and Lean 4.19.0. See the explicit shared library list in [build.py](build.py). The packer reads Ubuntu package manifests and installed license files, so use the distribution paths and Python environment, with Tomli available to that interpreter. Install the Lean toolchain selected by lean/lean-toolchain. Work from the root of the source release. A clean first Lake build may download dependencies.

```sh
chmod +x leansynth demo
make -j4 prepare
make check
make lean
make check-lean check-rtl
make check-release
make dist
lean_home=$(cd lean && lean --print-prefix)
python3 -B tools/portable/build.py . "$lean_home" lean/.lake/packages
```

Extract the new archive into a clean temporary directory. Run the commands below, then repeat the tests in a compatible environment without compiler tools or network access. Use a fresh destination for each run.

```sh
cd dist
sha256sum -c LeanSynth-1.8.0-linux-x86_64.tar.gz.sha256
where=$(mktemp -d)
tar xzf LeanSynth-1.8.0-linux-x86_64.tar.gz -C "$where"
cd "$where/LeanSynth-1.8.0-linux-x86_64"
sha256sum --quiet -c SHA256SUMS
./python3 tools/check_kernel.py
./python3 tools/test_deploy.py .
./python3 benchmarks/rtl/verify.py
./demo
```

The deployment test exercises the register and banked SRAM examples with an explicit Liberty corner. To inspect a binding with all bundled views, use a fresh output directory in the extracted package.

```sh
./leansynth synth examples/state/scratchpad.json --period 16 --verify \
    --macro examples/state/demo_banked_macro.json -o build/check-banks
./leansynth --json sta build/check-banks
./leansynth --json verify build/check-banks
```

Inspect `build/check-banks/reports/binding.json`. Confirm that timing reports `full_timing_checked = false` and verification reports `sequential_equivalence = false`. These checks cover the combinational boundary and wrapper integrity. The deployment test does not validate the internal behavior of an SRAM.

The packer adapts launchers and interface code for the private runtime and relocatable caches. It checks the interpreter and shared-library inventory at packaging time and preserves the source manifest as `SOURCE_MANIFEST.sha256`. The launchers are in [launch.sh](launch.sh). See [third.md](third.md) for source records. Review the release archive, license notices and the versioned records in `runtime/components.tsv` before distributing a build on any new host.
