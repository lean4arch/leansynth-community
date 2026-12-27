## Prebuilt edition

The release includes a separate corresponding-source archive for the GCC runtime and XZ Utils. See [the distribution guide](../../docs/distribution.md) for component records, rebuild instructions and compatible library replacement.

This archive includes the Linux interface adapters and the synthesis engine. The engine checksums are listed in `tools/kernel.sha256`. The separate LeanSynth-1.8.0.tar.gz source edition contains the full build recipes, tests and unmodified source interfaces. SOURCE_MANIFEST.sha256 records the companion source manifest, before runtime adaptations. Run make prepare and make lean there to reproduce the native components and timing cache from source. The packaged Lean executable has been stripped of debugging information.

The Lean frontend uses [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) and dependencies pinned in [lake-manifest.json](../../lean/lake-manifest.json). License copies, including the Lean toolchain runtime notices, are in LICENSES/lean. To rebuild with a different runtime, use the Lean toolchain sources at that tag, select the replacement libraries when building the toolchain, link it as the project's local toolchain, and run `make lean` from the source package root.

The private runtime contains a subset of CPython 3.10, NumPy, Tomli, Tcl 8.6 and their shared libraries. See versioned source package records in `runtime/components.tsv` and LICENSES/runtime for copyright and licensing details. The Ubuntu 22.04 binary components are distributed as separate files. The corresponding Ubuntu source packages can also be retrieved with apt source PACKAGE=VERSION using the source names and versions in the component list and appropriate Ubuntu source repositories. The dynamic libraries can be replaced with compatible versions in runtime/lib. Third-party components retain their own licenses.

No benchmark RTL, vendor SRAM models, proprietary tools or experiment-specific weights are included. The examples are small original circuits.
