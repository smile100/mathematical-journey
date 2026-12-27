# 数学之行 · Mathematical Journey

**让读者从一道问题出发，追到它的证明，复现它的实验，也能找到它失效的地方。**

[English](docs/English.md) · [复现说明](docs/Reproduction.md) · [审查与 AI 参与](01-robust-oscillators/Audit.md) · [记录规范](docs/Protocol.md) · [引用信息](CITATION.cff)

## 01　两种振子，读一次位置

一根弹簧有两种可能的刚度。你可以控制推力，却无法保证实际推力始终跟指令一致。如果只允许在最后读一次位置，怎样推，才能让两种弹簧的响应尽可能分开？

[研究问题与结论](01-robust-oscillators/README.md)　·　[英文论文](01-robust-oscillators/theory/DriveLab-07.pdf)　·　[补充证明](01-robust-oscillators/theory/DriveLab-07-Supplement.pdf)　·　[Lean 代码](01-robust-oscillators/theory/lean)　·　[中文仿真报告](01-robust-oscillators/spring/SpringLab-01.pdf)

![三种最优脉冲示例。前两种先正推再反推，第三种正推后直接停手。](01-robust-oscillators/theory/fig/pulses.svg)

*横轴为无量纲时间。绿色表示正向驱动，橙色表示反向驱动。C 例说明最优指令也可以完全不反向。*

在论文规定的短时间窗和增益漂移约束下，**总能选到一条至多反向一次、随后停手的最优指令**。在达到最大最坏分离距离的所有指令中，还能让这条指令的平方积分最小。[主定理对应的 Lean 声明](01-robust-oscillators/theory/lean/Energy.lean)

| 在同一批弹簧仿真工况中 | 数量 |
| --- | ---: |
| 满足保守行程筛选条件 | 30,371,712 |
| 五个单读数对照都未通过，论文指令通过 | 44,466 |
| 再允许恒力对照从五种双读数方案中择优，论文指令仍独自通过 | 2,013 |
| 上一行中，同时比判别门槛高出至少 20% | 0 |

这些是既定网格中的计数。双读数方案多获得一次测量，指令平方积分也可能更大。详见[单读数汇总](01-robust-oscillators/spring/data/counts.csv)与[双读数汇总](01-robust-oscillators/spring/data/counts_two.csv)。

## 完整数据

[下载研究快照](study-01.tar.xz)（约 14 MB）。仓库列出全部证明、程序、汇总表和复核记录。快照还保留了 6 份体积较大的弹簧明细表。快照的 SHA-256 为 `9bba92491a748dfd86cd5ec77f92580e31df5ea15da5c970501d32a61860e863`。

## 怎么检查这项工作

在仓库根目录用 Python 3.12 运行以下命令，无需联网。

```bash
python3 tools/check.py
```

首次运行时，它从快照提取缺少的六份 CSV，校验其哈希，核对归档的 Lean 日志，并从结果表复算关键数字。要重新编译证明或重跑仿真，请读[复现说明](docs/Reproduction.md)。

**版本 0.1.0 · 2026-12-27**　AI 辅助研究草稿，尚无外部同行评审或台架实验。匿名稿保留原始声明。项目名用于标识研究资料，论文作者及机构未列出。当前没有额外授予开放许可。

欢迎在 Issues 中提供反例、早期文献、形式化表述偏差或复现失败记录。请附上所用版本、具体命题和最小例子。
