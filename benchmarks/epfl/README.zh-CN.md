# EPFL 组合电路实验

[English](README.md) · [封版核验](release_checks.csv) · [分周期参考数据](runs.csv) · [分周期帕累托前沿](frontier.csv) · [消融汇总](ablation_summary.csv)

[EPFL 固定快照](https://github.com/lsils/benchmarks/tree/82d8cc6910419298e713a46644ed59fd3df53038) 包含 10 个算术电路和 10 个随机与控制电路。发布包提供测量数据、摘要和复现脚本，电路请按原项目许可单独获取。

## 实验范围

1.0.0 封版核验包含十次实测。分周期结果和共享预算消融来自两组独立的参考实验。各组的搜索预算如下。

| 数据集 | 覆盖范围 | 搜索预算 |
| --- | --- | --- |
| [1.0.0 封版核验](release_checks.csv) | `ctrl` 在六个周期下运行完整策略，`dec` 在 16 ns 下运行四种策略 | 每次运行 48 步 |
| [分周期参考实验](runs.csv) | 20 个电路 × 六个周期 | 每个电路、每个周期各 48 步 |
| [共享预算消融](ablation.csv) | 20 个电路 × 四种策略，在六档延迟上限下评估 | 每个电路、每种策略跨六个周期共用 48 步 |

1.0.0 免编译引擎完成了全部十项核验。其中七次完整策略的网表摘要、面积和时序均与分周期参考数据一致。`release_checks.csv` 中的墙钟时间记录各次任务在测试机上的实际耗时。其余三次用于验证关闭优化功能的选项。

## 核验数据

在发布包根目录用 Python 3.10 或更高版本运行以下命令，只需标准库。

```sh
python3 -B benchmarks/epfl/verify.py
```

核验脚本检查工况是否齐全，核对标识、三个工艺角、建立与保持裕量、功耗分量以及前沿支配关系，并从联合前沿重新计算消融表的可行解及几何均值。复现网表摘要还需取得对应设计与工具。

## 分周期参考实验

每个电路在 8、12、16、20、32、64 ns 下分别运行，采用在线先验，每步至多新增三个候选。局部搜索最多试探 320 次，时间上限 8 秒。实际试探数受图规模和机器负载影响。120 个工况共执行 5,760 步，得到 3,064 个分周期帕累托点。

| 周期 ns | 8 | 12 | 16 | 20 | 32 | 64 | 合计 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 达标数 | 10 | 10 | 13 | 13 | 15 | 16 | 77 / 120 |

命令中的周期覆盖 `src/block.sdc` 默认周期。输入和输出延迟各占 2 ns，建立及保持不确定度分别为 0.2 和 0.05 ns，输入转换时间 0.1 ns，输出负载 0.02 pF。面积为标准单元面积，单位 µm²。内部计时采用包内 SKY130 HD 的 TT、SS、FF 时序视图，延迟取最坏角。[分周期前沿](frontier.csv) 从各次提交的候选中排除负保持裕量和电气违规后，按面积与延迟两项最小化。前沿允许建立时序未闭合的点，达标还要求建立裕量非负。

## 用公开输入重跑

使用 Linux x86-64。若使用源码，请先按主手册准备原生程序和 Lean 前端。免编译包已带这两部分。若用源码包内脚本调用另行解压的免编译包，请在每条 replay.py 命令末尾加 `--root /path/to/LeanSynth`，指向引擎根目录。每次使用新的输出目录。

```sh
git clone https://github.com/lsils/benchmarks.git build/epfl-src
git -C build/epfl-src checkout --detach 82d8cc6910419298e713a46644ed59fd3df53038
python3 -B benchmarks/epfl/replay.py prepare build/epfl-src build/epfl-inputs --jobs 4
python3 -B benchmarks/epfl/replay.py run build/epfl-inputs build/epfl-one --design ctrl --period 16
python3 -B benchmarks/epfl/replay.py run build/epfl-inputs build/epfl-full --jobs 4
```

脚本先按 [inputs.csv](inputs.csv) 校验原始 AIGER 二进制文件，按端口顺序生成标量 RTL。Lean 前端在 20 ns 下优化设计，开启面积回收，工作量上限为 200,000,000，依次加载 TT、SS、FF 库。脚本在调用 `block` 前核验优化后的 `native/reference_nand.v` 摘要。跳过这一步优化会改变参考输入。请使用可信文件，并为中间候选留足磁盘空间。

单次结果写入 `<设计>/<周期>/<策略>/result`，同级保留日志。输出目录中的 `runs.csv` 记录选中方案和本机单调时钟测得的耗时。对完整策略，`matches_reference_output` 为 1 表示网表摘要与分周期参考数据一致，0 表示不同。其他策略下该字段留空。

指定新输出目录并在 `run` 命令中加入 `--ablate`，即可为每个电路和周期运行四种策略，最多 480 次独立运行，每次各有 48 步。要复算下文的共享预算消融结果，请使用 `verify.py` 从所附联合前沿重新选点。

## 共享预算消融

同一电路的四种策略从相同的候选池开始，每种策略跨六个周期共用 48 步。选中网表经过等价性检查和独立的三角静态时序复测。[2,374 个帕累托点](ablation_frontier.csv) 按电路和策略合并六个周期，`source_period_ns` 记录每个点的来源周期。

[480 条延迟上限查询](ablation.csv) 分别从联合前沿中选取延迟不超过“周期减 4.2 ns”的最小面积方案，数值容差为 0.000001 ns。没有可行解时面积、延迟和网表摘要留空。

| 策略 | 关闭功能 | 限时下的最小面积 | 不限面积的最小延迟 |
| --- | --- | ---: | ---: |
| no_critical | 关键路径结构重构 | −0.001546% | −0.465320% |
| no_compete | 映射器自适应竞争 | −0.000385% | −0.010573% |
| no_both | 同时关闭两项 | −0.001330% | −0.588991% |

变化率按完整策略与关闭策略之比的几何均值减一，再乘 100% 计算。面积采用 120 个工况中双方均有可行解的 77 个，最快延迟按 20 个设计等权计算。负值表示完整策略的指标更小。例如与关闭关键路径重构相比，完整策略在 7 个设计上最快延迟更小、4 个持平、9 个更大。比值与 1 相差不超过 10⁻⁷ 时计为持平。

## 可选功耗复测

OpenSTA 3.1.0 使用完整的 SKY130 HD 25 °C、1.80 V TT Liberty 对交付网表测量功耗，库文件 SHA-256 为 `ec0e1067a35c8bf20b11e58d1e8ac53326067e4dac84a125cc1b917a3518d0d9`，需单独取得。内置时序视图不含功耗表。使用实际输出的 SDC，以虚拟时钟 native_clk 设置输入每周期 0.1 次翻转、高电平概率 0.5。表中保留每次估算的警告数。无向量估算不含布线寄生与真实活动，包含时序未闭合的工况，仅用于比较。

```sh
export DESIGN_DIR="$PWD/build/epfl-one/ctrl/16/full/result"
export TT_LIBERTY=/path/to/tt.lib
export TOP=$(python3 -c 'import json,os; print(json.load(open(os.path.join(os.environ["DESIGN_DIR"],"choice.json")))["name"])')
sta -no_init -exit benchmarks/epfl/power.tcl
```
