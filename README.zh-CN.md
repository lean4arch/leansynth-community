# ![LeanSynth 1.8.0 · Lean 4 · Liberty](docs/assets/leansynth.svg)

**[独立官网](https://lean4arch.github.io/leansynth-community/zh/) · [90 秒演示](https://lean4arch.github.io/leansynth-community/zh/#demo) · [在线实验](https://lean4arch.github.io/leansynth-community/zh/#experiments) · [交互式帕累托前沿](https://lean4arch.github.io/leansynth-community/zh/#frontier)** · [讨论区](https://github.com/lean4arch/leansynth-community/discussions)

[English](README.md) · **[论文](https://openreview.net/forum?id=PnXhgZlxBZ "OpenReview 上的 LeanSynth 论文")** · [BibTeX](#引用与许可) · [快速开始](#快速开始) · [图形界面](#图形界面) · [1.8.0 实验](#rtl-实验) · [帕累托前沿](#面积与延迟帕累托前沿) · [逐项消融](#逐项消融) · [使用文档](#使用文档) · [Apache-2.0](LICENSE)

<!-- adp-summary -->
![LeanSynth 与 Synopsys Design Compiler 在 SKY130 HD 上的对比。119 个共同达标目标中，LeanSynth 的面积延迟积几何均值比 DC-SS 低 25.4%。香山降低 27.5%，52 个目标中胜出 43 个。EPFL 降低 23.7%，67 个目标中胜出 48 个。](docs/assets/adp.zh-CN.svg)

<details>
<summary><strong>论文实验 · 双方共同达标 119 个目标，LeanSynth 在其中 91 个目标上的 ADP 低于 DC-SS。</strong> 展开查看条件和结果</summary>

图中采用论文的研究流程，与社区版默认配置有别。每个设计在每个时钟周期下对应一个目标，两种工具为每个目标各输出一份网表。在双方共同达标的 119 个目标上（覆盖 24 个设计），LeanSynth 的面积延迟积（ADP）几何均值**低 25.4%**。

- **实验范围。** 13 个香山模块和 20 个 EPFL 电路分别测试 8、12、16、20、32、64 ns 六个周期。共 198 个目标，其中 186 个有双方的结果。LeanSynth 在每个设计的六个周期间共享 48 次搜索决策。DC-SS 使用 Synopsys Design Compiler L-2016.03-SP1，在慢角执行 `compile -map_effort medium`。双方的运行时间预算未做统一限制。
- **约束条件。** 双方均使用 SKY130 HD 和理想互连，输入转换时间为 0.1 ns，输出负载为 0.02 pF，建立时间预算为 T − 4.2 ns。网表须通过等价性检查，并在 SS、TT、FF 三个工艺角均满足建立时间、保持时间、转换时间和电容约束。
- **统计方法。** ADP 为标准单元面积乘以三个工艺角中的最大延迟。对双方共同达标的每个目标计算 LeanSynth 与 DC 的 ADP 比值，再等权取几何均值。仅在 LeanSynth 的 ADP 严格更低时计为胜出。

| 可选网表范围 | LeanSynth 达标数 | DC 达标数 | 胜出数 / 共同达标数 | ADP 降幅 |
| --- | ---: | ---: | ---: | ---: |
| **每个目标各一份（DC-SS）** | **152** | **122** | **91 / 119** | **25.4%** |
| 各自复用同一设计的六份网表（DC-SS） | 152 | 141 | 101 / 134 | 23.2% |
| LeanSynth 全部候选与 DC 多种流程合并结果对比 | 152 | 161 | 100 / 151 | 12.2% |

允许复用时，双方分别为每个目标选择面积最小的达标网表。合并多种 DC 流程后，DC 的达标数超过 LeanSynth。表中各行的 ADP 降幅分别按该行共同达标的目标计算。

</details>
<!-- /adp-summary -->

**社区发行版 · 1.8.0**　[验证签名与安装](docs/distribution.md) · [复现实验](docs/reproduction.md) · [证明范围](docs/proofs.md) · [参与开发](CONTRIBUTING.md)

**LeanSynth 是支持证明引导学习的逻辑综合框架。** 它将受支持的 RTL、NAND 图或结构化 JSON 映射到 Liberty 工艺库中的标准单元。通过 CLI、Web GUI、Python 或 Tcl，可以探索面积与延迟的帕累托前沿，查看最终选中的网表。

- **[定理驱动搜索](docs/theorem.zh-CN.md)** 根据等价检查结果调整局部改写顺序，再按预测的面积和延迟分配映射机会。使用 `--theorem auto` 或 `--theorem aggressive` 启用，默认关闭（`--theorem off`）。
- **[自适应多库搜索](docs/quality.zh-CN.md)** 按逻辑功能和引脚关系匹配单元，保留关键阶段的优选网表，并根据固定面积下的收益调度关键路径重构、共享优化、面积回收与两种映射器。
- **多输入多输出映射**在同一组输入上联合匹配多个输出函数，逐输出检查真值，同一物理单元的面积只计算一次。
- **时序单元映射**依据时钟边沿、复位、置位和使能语义选择触发器、锁存器及集成时钟门控单元。
- **SRAM 自动适配**依据显式声明的端口、延迟、读写行为和掩码约束选择宏，按需拆分位宽、扩展深度并生成适配逻辑。

## 快速开始

**使用免编译包。** 下载 [Linux x86-64 免编译包](https://github.com/lean4arch/leansynth-community/releases/download/v1.8.0/LeanSynth-1.8.0-linux-x86_64.tar.gz)和 [SHA-256 校验文件](https://github.com/lean4arch/leansynth-community/releases/download/v1.8.0/LeanSynth-1.8.0-linux-x86_64.tar.gz.sha256)，按[安装指南](tools/portable/README.zh-CN.md)校验并解压，然后运行 `./demo`。脚本会检查环境、综合异或电路并生成离线报告，无需本地编译器。[1.8.0 发布页](https://github.com/lean4arch/leansynth-community/releases/tag/v1.8.0)还提供两种格式的源码包。

### 三项免编译实验

在浏览器中点击复核，即可枚举已选网表的全部输入。重新综合时，在社区仓库的 `main` 分支根目录使用 Linux x86-64 和 Python 3.10+ 运行下表命令。首次运行下载并校验约 87 MB 的 v1.8.0 免编译包。

| 电路 | 从头综合 | 在线复核 |
| --- | --- | --- |
| 8 位行波进位加法器 | `./demo adder` | [131,072 组输入](https://lean4arch.github.io/leansynth-community/zh/#adder) |
| EPFL int2float 原始 RTL | `./demo epfl` | [2,048 组输入](https://lean4arch.github.io/leansynth-community/zh/#epfl) |
| 6 × 6 乘法器，六种时钟周期 | `./demo pareto` | [4,096 组输入](https://lean4arch.github.io/leansynth-community/zh/#pareto) |

新命令由主分支的 [实验脚本](examples/lab.py) 提供。已签名的发行包仍使用原有的 `./demo` 异或示例。无需克隆即可[单独下载脚本](https://lean4arch.github.io/leansynth-community/lab.py)，运行 `python3 lab.py adder`、`python3 lab.py epfl` 或 `python3 lab.py pareto`。参阅[运行说明](examples/README.md#reproduce-a-synthesis-experiment)及[公开复现记录](https://github.com/lean4arch/leansynth-community/actions/runs/52724596874)。

### 其他安装方式

**从源码运行。** 在 Linux x86-64 上使用可写的源码目录。以 Ubuntu 22.04 为例，在仓库根目录执行以下命令，即可综合页首所示的异或电路。该电路由四个与非门组成。

```sh
sudo apt-get install -y g++ make tcl python3 python3-numpy python3-tomli
chmod +x leansynth
make -j4
./leansynth doctor --strict
./leansynth synth examples/xor/nand.txt --period 16 --verify -o build/xor
./leansynth report build/xor --open
```

等价检查会穷举全部四种输入组合。映射网表位于 `build/xor/netlist/mapped.v`，离线报告位于 `build/xor/reports/index.html`。在无桌面的服务器上，省略 `--open`，将完整输出目录复制到本地后打开报告。每次综合请指定新的输出目录。

**安装选项。** 源码开发可使用 [Linux 依赖锁](requirements-linux.lock)。免编译包支持无管理员权限安装和 Docker。下载后先按[发布校验指南](docs/distribution.md)核实签名与摘要，再在解压目录选择一种方式。

```sh
./python3 tools/install.py --prefix "$HOME/.local/opt"
docker build --network=none -t leansynth:1.8.0 .
docker run --rm --network=none leansynth:1.8.0 --version
```

## 选择工艺库

下面用随包附带的文件启动通用映射器。替换文件路径即可更换工艺库。只使用外部库时，源码版可用 `make generic` 单独构建映射器。

```sh
./leansynth synth examples/adder2/nand.txt --period 16 --verify \
    --corner tt=src/nldm/sky130_fd_sc_hd__tt_025C_1v80.lib -o build/liberty
./leansynth sta build/liberty
```

为 `--corner` 指定不同名称可增加工艺角，重复同一名称可合并该角的多个分库。[工艺库指南](docs/technology.md)给出了五套库的配置示例。[Web GUI](docs/web.md)、[Python 和 Tcl](docs/api.md) 均可配置具名工艺角或加载 TOML。

显式指定 Liberty 时默认使用 `--effort quality`。每个周期先生成初始候选，再执行最多 48 次决策。选择 `--effort fast` 可按直接评估次数控制开销。详见[搜索模式与逐项消融](docs/quality.zh-CN.md)。

### 可选的定理驱动搜索

**证明如何引导学习？** [Lean 4 规则导出器](lean/TheoremRules.lean)从已证明的恒等式生成 70 条布尔规则和 7 条模运算规则。在局部布尔窗口内，[等价图（e-graph）](src/theorem_graph.py)合并通过等价检查的表达式。在线模型根据验证结果、是否产生新合并和局部电路代价，更新后续改写的优先级。另一个预测器负责估计哪些候选值得实际映射。

对受支持的组合 RTL，显式指定 Liberty 库并使用 `--effort quality --theorem auto`，可尝试不同的进位、选择和门控结构。若没有产生结构方案且模块中所有信号均为单比特，[位分组](src/bitgroup17.py)还可以重组与、或、异或归约树，尝试平衡深度或共享子表达式。改写后的 RTL 必须通过前端和组合等价检查才能参与映射。

[预测器](src/gain18.py)在选定的覆盖方案内对每个共享单元只计价一次。实际映射前，面积仍为估算值。预测器使用同一工程中符合条件的测量结果，按结构类别校准面积与延迟。

以 48 次决策上限为例，`auto` 从第 35 步起最多尝试两次补充映射，`aggressive` 从第 33 步起最多尝试四次。只有存在空余子代名额和符合条件的候选时才会尝试。首次尝试不设预测分数门槛，后续尝试要求[优先级分数](docs/theorem.zh-CN.md)为正。

使用 `explore` 比较多个周期时，`reports/periods.csv` 保存各周期优选，最终网表从这些优选中产生。启用定理搜索、指定至少两个目标周期且未关闭 `archive` 时，工程会用所有已评分候选构建 `pareto/frontier.csv`，并将重选建议和额外折中网表分别列在 `reports/retarget.csv` 和 `pareto/representatives.csv`。其他情况下，前沿只合并各周期提交的候选子集。详见[跨周期对比](docs/theorem.zh-CN.md#跨周期对比)。

关闭定理搜索时，[转义标识符转换](src/rtl_names17.py)仍然生效。适用范围为未指定 `-I` 或 `-D` 的组合 RTL。若发生转换，可在 `design/identifier_map.json` 中查看原名与内部名称的对应关系。

## 寄存器与 SRAM

使用免编译包，或先执行 `make generic` 和 `make lean`。第二条命令将 8 字 × 8 位存储器映射为四个 4 字 × 4 位示例宏，在位宽和深度上各扩展两倍。

```sh
./leansynth synth examples/state/pipeline.json --period 16 -o build/pipeline
./leansynth synth examples/state/scratchpad.json --period 16 \
    --macro examples/state/demo_banked_macro.json -o build/banked
./leansynth --json verify build/banked
```

[状态与宏指南](docs/state.md)列出支持的单模块 RTL 子集、宏契约和适配限制。示例仅提供宏接口描述，仿真或实现时需另配真实模型。含状态项目的时序分析覆盖组合边界间的路径，整核时序需另做静态时序分析。

## 图形界面

[两位加法器工程](examples/leansynth.toml)使用随附的 SKY130 HD 工艺库，在 SS、TT、FF 三个角上搜索 8、16、20 ns 三个目标周期。运行以下命令生成工程并在 Web GUI 中打开。

```sh
./leansynth run examples/leansynth.toml
./leansynth gui build/project
```

![LeanSynth 1.8.0 两位加法器的 SKY130 HD 面积与延迟前沿及三个工艺角的时序](docs/assets/workspace.zh-CN.png)

*图 1　LeanSynth 1.8.0 生成的离线报告。* 打开 `build/project/reports/index.html` 可查看相同的概览。三个周期共执行 144 步。本次示例中，8 ns 目标的优选网表面积为 **40.0384 µm²**，最坏角延迟为 **2.1942 ns**，建立裕量为 **+1.6058 ns**。

选择「帕累托探索」可比较不同网表，选择「时序」可查看关键路径。按 Ctrl-C 停止本地服务后，可以把面积上限设为 45 µm²，继续优化延迟，再与原工程比较。

```sh
./leansynth optimize build/project --max-area 45 --minimize delay -o build/next
./leansynth compare build/project build/next
```

增量优化会继承已有候选，并追加搜索步数。比较结果时，请留意两次运行的总预算不同。

## 综合流程

![多角时序反馈驱动的逻辑映射](docs/assets/architecture.zh-CN.svg)

*图 2　每个周期有独立的搜索预算。* 命令行、Web GUI、Python 和 Tcl 共用这套流程。可选的定理驱动搜索在空余名额内评估补充候选，跨周期归档可复用已测量的网表。[架构说明](docs/architecture.md)介绍了图结构先验、映射和网表选择。

如果输入是 RTL，请先安装 Git 和 Elan，再构建可选的 Lean 前端。首次构建可能需要下载[已锁定版本的依赖](lean/lake-manifest.json)。

```sh
make lean
./leansynth synth lean/examples/selector.sv --top selector --period 16 --verify -o build/rtl
```

<details>
<summary>运行 Python 和 Tcl 示例，或训练本地搜索先验模型</summary>

在源码目录运行以下两条命令。两种接口都使用 32 步的搜索预算，映射同一个异或电路。

```sh
PYTHONPATH=python python3 -B examples/api/run.py
tclsh examples/api/run.tcl
```

默认先验从中性状态开始，随搜索结果在线更新。完成上面的异或电路示例后，可再映射一张图，用两个设计试运行训练接口。评估泛化能力时应使用未参与训练的电路。

```sh
./leansynth block examples/adder2/nand.txt build/adder --period 16 --require-timing
python3 -B tests/check_mapped.py examples/adder2/nand.txt build/adder/mapped.v
./leansynth train build/model build/xor build/adder
./leansynth block examples/adder2/nand.txt build/learned --period 12 --model build/model
```

</details>

## RTL 实验

**LeanSynth 1.8.0 的五种配置在 36 个目标上选出的原始网表逐一相同。** 完整配置跨周期复用候选后，6 个目标换用了其他网表，满足三个工艺角全部约束的目标从 **35/36 增至 36/36**。工程会另存重选建议，保留原始输出。

### 面积与延迟帕累托前沿

![香山三个模块与 EPFL 三个电路的原始优选和跨周期重选典型角前沿](docs/assets/rtl.zh-CN.svg)

*图 3　原始周期优选与跨周期重选。* 用 OpenSTA 在典型角（TT）独立复测，按设计分别构建前沿。六个设计的原始优选共有 14 个不同的帕累托点，重选后有 13 个。蓝色圆点表示两组共有的点。图中保留未达时序要求的网表，是否满足约束另按 TT、SS、FF 三个工艺角判定。

以 **`AddModule` 的 8 ns 目标**为例，复用 12 ns 搜索中的候选后，单元面积从 2,583.73 增至 2,627.52 µm²（+1.69%），最坏角延迟从 3.9176 降至 3.7612 ns。扣除输入输出延迟和建立不确定性共 4.2 ns，建立裕量从 **−0.1176 改善到 +0.0388 ns**。

### 逐项消融

实验使用三个香山模块和三个 EPFL 电路的原始 RTL。每个设计的每种配置运行一个单线程 `explore` 工程，统一采用 SKY130 HD、相同的时序约束和 `--effort quality`。目标周期依次为 8、12、16、20、32、64 ns，每个目标 48 次决策。前四组均启用 `--theorem auto`，逐项消融时将括号内的选项传给 [`--theorem-disable`](docs/theorem.zh-CN.md#逐项消融)。

| 配置 | 面积 MAPE | 最坏角延迟 MAPE | 补充映射次数 | 累计 CPU 时间（秒） |
| --- | ---: | ---: | ---: | ---: |
| **完整配置** | **10.56%** | **8.92%** | 39 | 2,248.51 |
| 改用面积流估算（`exact`） | 43.38% | 8.65% | 44 | 2,245.19 |
| 关闭分类校准（`calibrate`） | 14.43% | 10.48% | 41 | 2,248.01 |
| 关闭跨周期归档（`archive`） | 10.56% | 8.92% | 39 | 2,239.33 |
| 默认配置（`--theorem off`） | — | — | 0 | 2,166.05 |

平均绝对百分比误差（MAPE）采用 **61 个候选**的首次预测值。前四组都预测过这些候选，且其中至少一组实际映射过。CPU 时间为六个工程各运行一次的总和，完整配置比默认配置多用 3.81%。完整配置的 39 次补充映射中，33 次在面积和最坏角延迟上被原搜索候选支配，没有一次成为原周期优选。

本次实验仅覆盖一个工艺库和六个设计，未运行香山整核，也未将外部工具纳入这组实验。

[逐周期选择](benchmarks/rtl/selections.csv) · [匹配预测](benchmarks/rtl/predictions.csv) · [各工程统计](benchmarks/rtl/runs.csv) · [实验方法与校验](docs/validation.md#rtl-experiments)

### 复现与历史对比

运行 `python3 -B benchmarks/rtl/verify.py` 可复核以上表格与图形。重新综合时，先构建前端并安装 Berkeley ABC 以检查较大电路的等价性。运行 `make reproduce REPLAY_ARGS=--require-abc` 检查依赖、获取三份固定版本的 EPFL 输入并开始综合。六设计复现需要另行提供三份与摘要匹配的香山模块。[复现指南](docs/reproduction.md)给出了离线模式、输入清单及完整命令。

[五库历史实验](benchmarks/technology/README.md)保留 LeanSynth 1.3.0 与 Yosys + ABC 的独立观测。80 组设计与工艺库组合具有六个周期的完整配对结果。在这 480 个目标上，两者分别有 303 个和 295 个满足时序。相对 Yosys，LeanSynth 的延迟几何平均值降低 9.95%，面积几何平均值增加 37.60%。两种工具的内部搜索预算不同，该结果不能外推至 1.8.0。

## 验证范围

`make check-lean` 检查 [LeanSynth 前端](lean/README.md)的 110 个模块，并追踪定理依赖的公理。`make check-theorems` 独立重编译并核对 70 条布尔规则和 7 条模运算规则。证明覆盖特定模型下的电路表示和变换。任意 RTL 展开、映射和整个搜索引擎尚无端到端正确性证明。

运行时，`--verify` 比较转换后的 NAND 图与映射网表。全输入穷举、逐割穷举组合证明或 ABC 证明等价时，状态为 `pass`。只有抽样一致时，状态为 `unverified`。时序分析采用理想互连模型，布线后时序、功耗和物理签核需独立评估。结构重构可能改变内部节点的对应关系，建议安装 ABC 处理局部证明无法覆盖的输出。

## 使用文档

| 任务 | 文档 |
| --- | --- |
| 配置工程、恢复搜索、训练先验模型 | [命令行与工程](docs/projects.md) · [NAND 格式](examples/README.md) · [搜索架构](docs/architecture.md) |
| 编写自动化脚本 | [Python 与 Tcl 接口](docs/api.md) · [Python 示例](examples/api/run.py) · [Tcl 示例](examples/api/run.tcl) |
| 分析与复现实验 | [Web 界面](docs/web.md) · [时序与等价检查](docs/analysis.md) · [验证记录](docs/validation.md) |
| 构建与贡献 | [发布说明](RELEASE_NOTES.md) · [兼容性约定](docs/compatibility.md) · [贡献指南](CONTRIBUTING.md) · [项目标识](docs/assets/logo.svg) |

运行 `make check-kernel` 校验内核清单，运行 `make check` 执行后端及接口测试。安装 Lean 工具链后，运行 `make check-lean check-rtl check-theorems` 审计公理依赖、测试前端并核对规则。

## 引用与许可

引用 [OpenReview 上的 LeanSynth 预印本](https://openreview.net/forum?id=PnXhgZlxBZ) 中的综合方法或实验结果时，建议使用以下团队署名格式。

```bibtex
@misc{leansynth2026,
  author       = {{leansynth team}},
  title        = {{LeanSynth: An AI-Generated Logic Synthesizer
                  Competitive with Synopsys Design Compiler}},
  year         = {2026},
  howpublished = {OpenReview, Anonymous Preprint Server},
  url          = {https://openreview.net/forum?id=PnXhgZlxBZ}
}
```

[软件引用](CITATION.cff) · [社区治理](GOVERNANCE.md) · [数据范围](docs/privacy.md)

LeanSynth contributors. *[LeanSynth](https://github.com/lean4arch/leansynth-community)*, version 1.8.0. Software. 为便于复现实验，请同时记录提交号、时序约束、工艺角和搜索预算。

LeanSynth 代码采用 [Apache-2.0](LICENSE) 许可证。随附材料的归属与许可条件见 [NOTICE](NOTICE) 和[第三方声明](THIRD_PARTY.md)。
