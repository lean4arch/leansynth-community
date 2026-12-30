# LeanSynth Community website

[English](https://lean4arch.github.io/leansynth-community/) · [简体中文](https://lean4arch.github.io/leansynth-community/zh/)

Run `python3 -B site/check.py` and `python3 -B site/build.py` from a fresh checkout.
Use `--out NAME` to build again into a different directory under `build`.
Preview locally with `python3 -m http.server 8000 --bind 127.0.0.1 --directory build/pages`.
The browser checks need HTTPS or localhost for the Web Crypto API. No analytics, external fonts,
remote scripts or uploaded circuits are used. The hosting platform handles normal web requests.

The template contains paired English and Chinese strings. The builder reads the paper title,
citation and approved summary from the public source tree. Inspect both languages when changing it.
The Pages workflow uploads a fresh directory with an explicit list of files. Keep private paths,
project directories, runner logs, credentials and unapproved benchmarks out of this tree.

## Evidence

The three records come from [experiment run 52724596874](https://github.com/lean4arch/leansynth-community/actions/runs/52724596874)
using the released Linux 1.8.0 binary. Each contains a compact truth-table representation of
the selected mapped cells, the reference output digest, source and netlist digests and numeric
candidate rows. A row records period, cell area, maximum corner delay, setup slack, hold slack
and electrical violations, in that order. Times are nanoseconds. Identical rows are coalesced.
The graph computes a frontier of these distinct measurements with nonnegative hold slack and
zero electrical violations. The browser never claims to rerun synthesis or validate all candidates.

[Reproduce locally](../examples/README.md#reproduce-a-synthesis-experiment) or run the workflow
from a fork. Review any updated observations and check the scope before publishing them.
The 90-second film uses this interactive page, a CLI summary, the published Web GUI example,
and synthetic English narration. Captions are also available as UTF-8 WebVTT in `media`.
The reviewed data, media and locally bundled [Pretext](https://github.com/chenglou/pretext)
layout module are pinned in `reviewed.sha256`. Preserve [all upstream license notices](vendor/pretext.LICENSE).
