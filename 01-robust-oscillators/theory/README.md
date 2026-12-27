# DriveLab 07 · Robust terminal discrimination

2026-12-25. Independent research draft. No previous DriveLab folder is needed.

## 阅读路径

1. [公开核查说明](../Audit.md) 记录证据范围和局限。SearchQueries.tsv 给出公开检索的代表性关键词，含全文检索。论文中的引用提供核查入口。书目信息及摘要检索不能排除未索引先例。
2. DriveLab-07.pdf 是 10 页英文研究稿。DriveLab-07-Supplement.pdf 是 6 页补充材料，包含完整的临界层估计、特定三帧适用条件、仿真协议和 Lean 索引。源文件为同名 .tex 文件、style.tex、References.tex 和 fig/ 中的 PDF 图。
3. 本包只包含已经完成的形式化结果与数值对照。没有宣称一般信息论定律、任意无标签点集恢复、外层唯一解、精确三次首项系数或物理设备上的收益。未经过外部同行评审，未添加作者身份、单位或未经确认的声明。

## Scope of the proofs

Theorem 1 is for two specified undamped oscillator frequencies with 0 < w < z ≤ 1, 0 < T ≤ 0.8, 0 ≤ ρ < 1 and L ≥ 0. Each model can explain the data using its own unknown Lipschitz gain. Commands are peak bounded. Integrated squared command is minimized only among exact maximizers of the worst absolute terminal forced displacement gap. No claim of minimum actuator work or minimum command energy for a smaller requested gap is made. The raw three-frame interpretation has its own fixed prefix and hypotheses in S2.

Start with lean/RateBase.lean, Threshold.lean, Optimal.lean, Saturation.lean and Energy.lean. New results beyond the previous draft include NullBound.lean for the positive neighborhood excluding the entire nominal high-response nullspace, Saturation.lean and Energy.lean for secondary minimality, and Hold.lean for the pointwise clipped-ramp comparison used by the held-command numerical diagnostic. The previously private integration lemma Formula.pulse_int is exposed for reuse. The full index is in S5. The mapping from physical ODE to convolution, literature, numerical implementations and typeset prose are outside the kernel check.

## Quick check

Run inside the extracted folder, before generating any outputs.

```bash
sha256sum --quiet -c SHA256SUMS
bash reproduce.sh check
```

These checks use Python 3.12's standard library. They read the shipped proof log and recompute summaries from the CSVs. They do not re-run Lean or solve the programs. Do not disable Python assertions.

## Full reproduction

Linux Bash, Python 3.12, a TeX Live installation with pdfLaTeX, and an elan-managed Lean 4.19.0 toolchain are used. Packages for the English documents include lmodern, microtype, amsmath, amsthm, amssymb, mathtools, booktabs, array, geometry, xcolor, fancyhdr, graphicx and hyperref. Build logs, PDF metadata, cache versions, rendering and numerical tolerances may differ on a different system. Shipped PDFs are ready to read.

```bash
python3 -m pip install -r requirements.txt
bash reproduce.sh proof
bash reproduce.sh experiments
bash reproduce.sh check
bash reproduce.sh paper
```

The proof command uses Git, Lake and the Mathlib v4.19.0 cache, requiring access to these resources. With an already installed Lean and matching Mathlib olean paths in LEAN_PATH, use `bash reproduce.sh proof local`. The actual log was made with local dependencies and 52 source modules in dependency order, with the four new modules compiled after the original 48. There are 184 explicit axiom checks, including auxiliary declarations. The script rejects sorry, admit, local axiom declarations, native_decide and unsafe in the project sources. The only printed dependencies are propext, Classical.choice and Quot.sound. No third-party build caches are shipped.

Use `bash reproduce.sh all` or `bash reproduce.sh all local` to run the chain. Reproduction replaces the corresponding local outputs. Work in a separate copy if the original checksums must be preserved. There is no GPU requirement. Numerical scripts use SciPy HiGHS, mpmath and NumPy. Two studies use three worker processes. Table entries are curated from the logs, not regenerated as LaTeX.

## Inputs and outputs

- src/compare.py gives the 27-case trapezoidal check and 105 unrestricted LPs in results/comparison.csv. It is reused from round 06. Its arguments are squared frequencies, duration, radius, and rate relative to L_R. At radius zero only, the last argument is an absolute rate. s,b,c,e are remaining times, switch_elapsed and stop_elapsed are elapsed times. Blank relative errors denote zero continuous scores.
- src/challenge.py produces results/challenge.csv, 84 cases at each of 256 and 1024 cells. src/randomized.py adds 96 parameter sets in results/randomized.csv at 512 cells, seed 20261225. The column free is the unrestricted grid optimum. null enforces zero high-frequency nominal response, without limiting switches. menu is the best guarantee among null, constant, reference, unipolar and frozen. These are purpose-built comparators. sample uses nearest transitions. average implements cell averages. The clip and reference pulses use the same clock and peak. score always denotes the continuous theoretical value evaluated in floating point. Physical gain choices are reoptimized per command.
- src/refine.py performs a post hoc refinement of the worst cell-average example at five resolutions in results/refine.csv. src/clock.py repeats these five and adds a distinct near-critical stress panel of 48 cases in results/clock.csv, seed 20261226. corrected uses a weighted mass allocation. The algorithm is exploratory. The explicit choice of near-critical parameters means these results cannot be extrapolated to an application distribution.
- src/hold.py reads results/clock.csv and writes results/hold.csv. It switches from the grid game to a continuous adversary against zero-order-held commands. It integrates on the intervals of affine gains and optimizes the gain at the switch numerically, with the pointwise comparison in Hold.lean. The guarantee ratios in this file are divided by continuous score. A nonnegative constant_slack column indicates overlap for some choice of two constant gains. None of the numbers are interval certificates.
- src/figures.py builds the figures. src/check.py and src/audit.py audit the shipped data. results/*.log preserve the run summaries. Relative performance is only reported on positive cases. The primary analytic construction, the extra experiments, and the post hoc clock rule should not be conflated.

## Publication status

The English manuscript and supplement are anonymous review drafts. External peer review and an exhaustive priority search remain open. Substantial AI assistance is explicitly identified. Authors must check the primary sources, take responsibility for the results and supply accurate affiliations, contributions, competing interests, funding and venue-specific disclosures before any submission. This public draft excludes private submission planning.
