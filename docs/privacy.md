# What ships in LeanSynth 1.8.0

The standalone distribution contains source, small examples, two checked report screenshots and 14 measurement tables. It starts from a release snapshot with its own Git history. The tables contain no benchmark source files or experiment netlists. Design names, measurement fields and digests can still identify a design.

| Group | Tables | Rows | Scope |
| --- | ---: | ---: | --- |
| EPFL | 7 | 6,074 | Historical sweeps and ablation records |
| RTL | 3 | 127 | Representative RTL studies, predictions and selections |
| Technology | 4 | 1,498 | Five-library EPFL observations and regenerated comparisons with Yosys + ABC |

The maintainers confirmed authority to license original software under Apache-2.0 and disclose the included measurements. Third-party materials remain subject to their original licenses. See [distribution records](distribution.md). Do not assume this approval extends to future submissions or external design files.

The bilingual README comparison has separate approval for aggregate research results, sample sizes and test conditions only. The privacy check pins the two figures and the marked README sections by path and SHA-256. It checks the preprint’s BibTeX entry separately because the title names the baseline. Changes to the summaries or citation require review. Individual comparison records, reports and logs remain private.

## Checks

Run `python3 -B tools/privacy.py --source --history` in a full Git checkout. The distribution inventory pins every table, technology view, screenshot and license record. Package scans check archive metadata, names, common secrets, local paths, email addresses, network addresses and native strings. Reviewed upstream examples are bound to an exact file path and digest. Optional project-specific denylist terms come from the newline-separated local environment variable `LEANSYNTH_PRIVATE_TERMS`. Keep it out of logs.

Git authors can use their chosen attribution and GitHub privacy addresses. The strict release identity applies only to the signed release tag. Run `python3 -B tools/privacy.py --release-tag v1.8.0` from that checkout. Actions events can identify the operator, so inspect workflow logs and repository activity before changing access. Automated checks cannot establish legal rights or guarantee anonymity.

## 发布范围

本发行版独立维护，包含 14 张表共 7,699 行。实验记录仅覆盖文档列明的研究范围。第三方源码、原始基准 RTL 和网表均不随项目源码包分发。运行库对应源码另附。社区提交可使用公开署名或 GitHub 隐私邮箱。维护者应逐项检查新增数据、截图、许可证和发布日志。

中英文 README 的对比实验另获授权，仅公开汇总指标、样本量和测试条件。隐私检查按路径和 SHA-256 校验两张图和两段标记的说明。预印本题名提及对比工具，检查程序单独校验这条 BibTeX 引用。修改上述内容时须重新审查。逐项对比数据、报告和日志仍保留在私有环境中。
