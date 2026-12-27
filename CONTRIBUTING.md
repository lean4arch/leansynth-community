# Contributing to LeanSynth

## Report a problem

Use a small design you may share publicly. Include the product version, kernel identifier, platform, exact command or API call and expected result. For suspected vulnerabilities follow [SECURITY.md](SECURITY.md). See [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) for community expectations.

## Prepare a change

Work from the source edition in a separate branch. Explain the user-visible behavior and add a test that reproduces the original problem. Review the [architecture](docs/architecture.md) and [compatibility contract](docs/compatibility.md) before changing an interface.

- Use `make check-kernel` to verify the synthesis engine against the release manifest before submitting a change.
- Keep search decisions independent of file names, benchmark identities and reference results. For future rewrites, include negative tests such as a tapped fanout or a mismatched pin. Test the serialized netlist whenever the emitter changes.
- Compare revisions using identical inputs, SDC, cell libraries, corners and search limits. Record the work actually completed, failed runs, infeasible results and host conditions. Keep training and evaluation designs disjoint for generalization claims.
- Follow the root Black and clang-format settings. Preserve LF endings and the executable bits on `leansynth` and `demo`. Update `tools/source-files.txt` when changing the files that ship.
- Submit only material you are authorized to contribute under Apache-2.0. Preserve third-party attribution. Keep credentials, private paths and designs, training records, proprietary libraries, tool binaries and generated runs out of submissions.

## Test locally

Follow the source README for dependencies. From a clean checkout on Linux, run the commands below. The CI job also compares the Tcl and Python example netlists.

```sh
make check-kernel
make -j2
make check
PYTHONPATH=python python3 -B examples/api/run.py
tclsh examples/api/run.tcl
cmp build/api-python/mapped.v build/api-tcl/mapped.v
make dist
(cd dist && sha256sum -c SHA256SUMS)
```

With the pinned Lean toolchain and Lake dependencies available, run `make check-lean check-rtl` and `make check-release`. These checks cover the RTL frontend, candidate operations and benchmark tables. Document unavailable tools and skipped checks in your pull request.

## Community review

Use your preferred public Git attribution or a GitHub privacy address. Project release credentials are unnecessary for a pull request. Run the checks in [the privacy guide](docs/privacy.md), add a focused regression and review [the governance policy](GOVERNANCE.md). Start with a task from [the roadmap](ROADMAP.md) and describe it in an issue before a large change.

## Assemble a release

1. Review code ownership, dependency revisions, data scope, license notices, new screenshots and public signatures. Update the allowlist and hash ledgers deliberately. A different upstream file requires a fresh review.
2. Run the backend CI, both Lean jobs, package validation, offline installation and container smoke test on the intended revision. Build instructions are in [the packaging guide](tools/portable/README.md).
3. Verify the detached release signatures, inventory and tag according to [the distribution guide](docs/distribution.md). The release signing key stays offline. Never move a published tag. If any content changes after publication, use a new version.
4. A maintainer stages the signed assets in a separate, unpublished incoming draft. The manual workflow checks every asset before creating a bot-owned release. The release job refuses to change repository visibility or overwrite an existing release.
