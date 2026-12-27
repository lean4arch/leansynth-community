# Reproduce the 1.8.0 experiments

## Validate the archived measurements locally

Run `python3 -B benchmarks/rtl/verify.py`, `python3 -B benchmarks/epfl/verify.py` and `python3 -B benchmarks/technology/verify.py` from the source root. The prebuilt edition provides `./python3`. These checks recompute the archived statistics. They do not rerun synthesis.

## Start fresh synthesis projects

Use `make -j2 prepare` and `make lean` in a source checkout, or run the Python command below with the bundled interpreter in a Linux deployment. Install ABC for the larger combinational equivalence checks. Each project runs one design and one configuration. Use a new output directory to prevent inadvertent reuse.

```sh
make reproduce
# Equivalent in the extracted Linux deployment
./python3 benchmarks/rtl/reproduce.py --output build/reproduction
```

By default the driver fetches three Verilog files from the [pinned EPFL source](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038/random_control). The design files remain subject to their original terms. To run all six designs, provide the three matching generated XiangShan files with `--xiangshan-dir`. The input manifest records exact file digests. For a local mirror, pass `--epfl-dir` containing the three flat Verilog files. No RTL is uploaded. In an offline environment, use both input directories and `--offline`.

```sh
python3 -B benchmarks/rtl/reproduce.py --output build/six \
  --epfl-dir "$EPFL_RTL" --xiangshan-dir "$XIANGSHAN_RTL" --offline --prepare-only
python3 -B benchmarks/rtl/reproduce.py --output build/six \
  --epfl-dir "$EPFL_RTL" --xiangshan-dir "$XIANGSHAN_RTL" --offline
```

The [manifest](../benchmarks/rtl/inputs.json) identifies the three XiangShan modules generated with CIRCT firtool 1.149.0. This distribution does not assert that a particular upstream checkout regenerates those exact bytes. A hash mismatch stops the study before synthesis. Use `--design priority --mode full` for a smaller run.

All five configurations use one thread, 48 decisions per period, periods 8, 12, 16, 20, 32 and 64 ns in that order, the same SDC and three SKY130 HD corners. The output directories contain period selections and any cross-period recommendations. Hardware, load, tool versions and time-bounded polishing may affect results. Independent OpenSTA measurements in the published tables require a separate observer. Record its version, constraints, equivalence result and delay convention before comparing numbers. See [validation](validation.md).

## 中文使用说明

源码环境先运行 `make -j2 prepare` 和 `make lean`。默认 `make reproduce` 自动获取三份 EPFL 输入。六设计实验需另行提供与清单摘要一致的香山 RTL。加 `--prepare-only` 只校验输入，全量运行时去掉该选项。免编译版用 `./python3` 执行同一脚本。脚本生成新工程，记录复核和独立 OpenSTA 复测需分开进行。
