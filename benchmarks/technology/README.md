# EPFL timing archive

This is the historical LeanSynth 1.3.0 experiment with Yosys 0.64 and ABC. It does not measure 1.8.0. We retain 600 LeanSynth and 485 Yosys period winners on SKY130 HD, SKY130 HS, GF180, Nangate45 and ASAP7. Each design and library has six possible targets at 8, 12, 16, 20, 32 and 64 ns. Only 80 design–library pairs have complete data for both engines. Missing periods do not count as losses.

LeanSynth used 48 evaluations per target. Yosys used `synth -flatten -noabc` and restored the intermediate circuit for `abc -liberty` with a picosecond budget of the target minus 4.2 ns. Search work and CPU budgets differ. OpenSTA measured typical-corner delay from setup slack with 11.8 ns of available data time on a 16 ns virtual clock. Timing counts require nonnegative setup and hold slack.

Run `python3 -B benchmarks/technology/verify.py` at the project root to rebuild [paired metrics](paired.csv), [area caps](caps.csv) and the [Pareto envelopes](pareto.csv) from the retained [measurements](sta_epfl.csv). We recompute each reference box from just these two engines. Within the 480 paired targets, 303 LeanSynth outputs and 295 Yosys outputs passed timing. Geometric mean delay changed by −9.95% and area by +37.60% relative to Yosys. These trade-offs are specific to this archive.

## 口径说明

以上为历史五库实验。每组须有两种工具各六个周期的完整结果才参与配对统计。缺测不计胜负，搜索预算及耗时不等同。两种工具的面积上限、前沿与超体积均从本目录的原始测量重新计算。当前版本的数据见[六设计实验](../rtl/README.md)。
