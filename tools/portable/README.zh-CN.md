# LeanSynth 1.8.0 免编译版

适用于 Linux x86-64。推荐 Ubuntu 22.04 或更新版本，需要 Bash、readlink、glibc 2.35+ 和支持 GLIBCXX_3.4.29 的 libstdc++，以及可写的工作目录。无需管理员权限、联网、Make、编译器、Lean 工具链或单独安装 Python、NumPy、Tcl。保留整个目录结构，放在允许执行程序的文件系统上，安装路径不要含英文冒号。

## 快速运行

从存放压缩包和校验文件的目录执行以下命令。

```sh
sha256sum -c LeanSynth-1.8.0-linux-x86_64.tar.gz.sha256
tar -xzf LeanSynth-1.8.0-linux-x86_64.tar.gz
cd LeanSynth-1.8.0-linux-x86_64
./demo
./leansynth gui .
```

`./demo` 在当前目录创建唯一的结果目录，完成 XOR 综合和四组输入的等价检查，然后显示离线报告与网表路径。可使用 `./demo 新目录` 指定结果位置。

Web 界面只监听本机。若浏览器没有自动打开，复制终端输出的完整地址，保留 # 后的会话令牌。可从页面新建任务或打开已有结果。按 Ctrl+C 关闭服务。建议用单独的设计目录作为工作区，例如 `./leansynth gui "$HOME/my-design"`，目录需已存在。请仅运行可信的 RTL、约束及脚本。

## 命令行与示例

```sh
./leansynth synth examples/xor/nand.txt --period 16 --verify -o build/xor
./leansynth synth lean/examples/selector.sv --top selector --period 16 --verify -o build/rtl
./leansynth run examples/leansynth.toml
./leansynth report build/rtl --embed-netlists
./leansynth sta build/rtl --json
./python3 examples/api/run.py
./tclsh examples/api/run.tcl
```

请为新任务指定未使用的输出目录。报告可从输出目录的 `reports/index.html` 离线打开。安装目录只读时，从可写目录使用绝对路径调用工具和示例输入。使用 `block` 映射 NAND 图，使用 `train` 训练搜索模型。`prepare` 校验内置缓存，无需编译。Python 和 Tcl 入口仅为 LeanSynth 脚本提供运行环境。使用自己的 Python 3.10+ 可把安装目录下的 `python` 加入模块路径，Tcl 8.6 可把 `tcl` 目录加入 `auto_path` 并执行 `package require leansynth 1.8.0`。

## 工艺库、寄存器和 SRAM

部署包内置 SKY130 HD 工艺库。可通过 `--technology FILE.toml` 或多次指定 `--corner NAME=FILE` 载入自己的 [Liberty 工艺库](../../docs/technology.md)。同一工艺角的分库使用相同的名称。通用映射器支持最多六个标量输入的组合单元，可将多个逻辑输出映射到同一物理单元。面积取自第一个工艺角，单位以库文件为准。

以下示例使用内置工艺库。第一个设计包含寄存器流水级，第二个设计通过位宽拼接和深度分组绑定 SRAM。

```sh
./leansynth synth examples/state/pipeline.json --period 16 --verify -o build/pipeline
./leansynth synth examples/state/scratchpad.json --period 16 --verify \
    --macro examples/state/demo_banked_macro.json -o build/banked
./leansynth --json sta build/banked
./leansynth --json verify build/banked
```

可输入预处理后的单个 RTL 模块并指定 `--top`，也可使用包含顶层名称的结构化 JSON。触发器、锁存器、门控时钟和存储器的支持范围见[时序单元与 SRAM 绑定说明](../../docs/state.md)。重复使用 `--macro FILE` 可提供多份 JSON 宏描述或符合要求的 Liberty 存储器视图。示例描述定义了端口和行为，仿真及物理实现仍需配套的功能模型和物理视图。

查看 `build/banked/reports/binding.json` 和 `build/banked/summary.json`。面积包含已映射逻辑、绑定的时序单元和宏声明面积。剩余适配逻辑、存储器译码及选组电路可能带来额外开销。**时序分析仅覆盖组合逻辑边界**，请看 `boundary_constraints_met`。完整时序尚未验证，因此此类设计无法通过 `--require-timing`。等价检查覆盖组合部分及封装连线的完整性，仍需单独验证时序行为和 SRAM 访问时间。

## 自检与边界

```sh
sha256sum --quiet -c SHA256SUMS
./python3 tools/check_kernel.py
./python3 tools/test_deploy.py .
./python3 benchmarks/rtl/verify.py
```

运行 `./python3 benchmarks/epfl/verify.py` 可核验 EPFL 表格与前沿记录。部署版的 SOURCE_MANIFEST.sha256 对应未适配的源码包，在源码目录核验。当前部署包请用 SHA256SUMS。

部署测试在临时目录执行 NAND 和 SystemVerilog 综合、寄存器映射、分组 SRAM 绑定、时序分析、等价检查、Tcl 和 Python 调用、Web 查询及网表下载。若文件损坏，请重新解压到空目录。重新构建请使用独立的 1.8.0 源码包。

组合 RTL 的支持范围见 [Lean 前端](../../lean/README.md)。超过 12 个输入位的组合等价检查可使用外部 `yosys-abc` 或 `berkeley-abc`。当 ABC 未给出结论时，通用映射器还可以逐个穷举逻辑割并组合证明。仅抽样通过时，结果仍为 `unverified`。详见[分析与验证说明](../../docs/analysis.md)。功耗与物理签核需要独立评估。

部署包内含综合引擎的 SHA-256 校验清单。开源版不含内部设计、私有模型或商业工具。参见[许可证](../../LICENSE)、[第三方声明](../../THIRD_PARTY.md)、`runtime/components.tsv` 中的运行组件清单及[源码版说明](../../README.zh-CN.md)。


先阅读[签名与安装说明](../../docs/distribution.md)。可运行 `./python3 tools/install.py` 或从解压目录构建 Docker 镜像。
