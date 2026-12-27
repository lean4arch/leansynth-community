# 自适应多工艺库搜索

[定理驱动选项与证明复核](theorem.zh-CN.md)

[English](quality.md) · [项目文件](projects.md) · [工艺配置](technology.md)

指定 Liberty 的组合综合默认采用 `quality`。每个周期由独立进程运行，所有设计使用同一个控制器。库名只用于显示和记录。搜索只读本次工程的输入、约束、单元数据和可选的本地先验。参照网表、实验对照表和外部 STA 都不参与决策。

## 两种工作方式

```sh
make -j4 generic
./leansynth synth examples/adder2/nand.txt --period 16 \
  --liberty "$LIB" --effort quality --steps 48 --verify -o build/quality
./leansynth synth examples/adder2/nand.txt --period 16 \
  --liberty "$LIB" --effort fast --steps 48 --verify -o build/fast
./leansynth sta build/quality
```

| 模式 | 计数单位 | 默认预算 | 初始候选 |
|---|---|---:|---|
| `quality` | 一次搜索决策，可产生 0 至 3 个子代 | 48 | 在决策前生成，耗时计入综合时间 |
| `fast` | 一次落地评估 | 48 | 计入评估预算 |

旧的显式工艺库参数 `standard` 和 `high` 分别使用 32 和 48 次快速评估。未指定显式工艺库的旧命令仍可直接使用随包引擎。没有可优化的二输入切分、或库不具备独立反相器、缓冲器与二输入逻辑基元时，显式流程使用通用切分映射器，摘要的 `direct_cover` 字段记录原因。两个路径的步数不能直接当作相同计算量。计时实验请同时记录 CPU 时间、实际经过时间、硬件、并发和是否复用缓存。

Web 表单的搜索模式、TOML 的 `search.effort`、Python 关键字 `effort="quality"` 和 Tcl 的 `--effort quality` 使用同一设置。旧版 `policy.json` 适用于快速模式。自适应路径的训练使用 `deploy.json` 和 `calibration.json`。增量优化沿用父工程的搜索模式，重新核验约束、库和输入指纹，并重新计时父代。

## 实现与复核

1. [工艺快照](../src/techcontext.py)在导入搜索模块前绑定库，校验原始表征数据、逻辑和时序数据库。工程的 `design/characterization` 含解压后的输入 Liberty。请按工艺库的使用范围保存工程，避免直接发布工艺文件。
2. [功能目录](../src/cellcontext.py)按各输出真值和输入置换确定逻辑角色，保留物理单元和引脚的双向映射。不存在对应复合门时，可用基础门实现或跳过该候选。
3. [结构初始化](../src/lean89.py)保留直接覆盖、切分、算术与共享变换，之后进入[搜索调度器](../src/search89.py)。第 20 和 32 轮的非支配候选与逐周期优选结果保留到提交集。第 33 至 48 轮根据实测收益选择结构重构与映射动作。
4. [时序后端](../src/timingcontext.py)保留上升与下降电容、时序弧和完整 NLDM 表。三通道相位映射器在工艺角不足时复用已有通道，超过三个时分组取保守包络。候选评分与独立重放均使用所有实际工艺角。时序单元、SRAM 宏和组合边界延续原有绑定契约，组合时序不能代替整核 STA。
5. 查看 `runs/p0/quality/` 下的 `points.csv`、`schedule.csv`、`early.csv`、`checkpoint.csv`、`submitted.csv` 和 `complete89.json` 可复核内部搜索。物理网表以 `runs/p0/mapped.v` 和顶层 `mapped.v` 为准。若无合格且尚未尝试的动作与父代组合，实际决策数可能小于上限。

## 单项消融

| `--variant` | 移除的内容 |
|---|---|
| `no_seeds` | 扩展初始候选池，保留基础覆盖和后续结构动作 |
| `no_path` | 前段受保护的搜索策略 |
| `no_reward` | 后段固定面积奖励，保留面积与时序的基础收益 |
| `no_critical` | 后段关键路径结构重构及其后续动作 |
| `no_sharing` | 专用共享逻辑优化动作 |
| `no_recovery` | 专用固定时限面积回收动作 |
| `no_compete` | 新旧映射器的在线竞争 |

移除专用动作后，调度器可将空出的机会分配给其他动作。一次消融反映该机制对整个流程的净贡献。单元解析、计时和导出属于正确性前提，分别用改名、角数和网表往返测试验证。

## 面积与延迟前沿

同一设计使用相同输入、SDC、工艺文件和目标周期。每个周期只取一份优选网表，使用独立典型角复测。仅在六个周期均有测量时计算成对超体积。给定参考面积和延迟，若存在一份实测输出同时满足两项上限，就记该点可达。缺失测量与超时单列，未获得网表的任务不计作对手的胜利。
