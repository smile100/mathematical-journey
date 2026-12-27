# Reproduction · 复现说明

[项目首页](../README.md) · [证据范围](../01-robust-oscillators/Audit.md) · [理论计算](../01-robust-oscillators/theory/README.md) · [工程模型](../01-robust-oscillators/spring/README.md)

## 1　快速核对归档

从仓库根目录运行。使用 Python 3.12，标准库即可。校验不会覆盖数据。首次执行会从研究快照补齐缺失的六份大表。

```bash
python3 tools/check.py
```

它检查文件哈希、Lean 模块顺序、归档的公理输出和实验表。会从 44,466 行单读数优势记录逐行重新判断双读数对照的结果。预期剩下 2,013 行，其中 0 行达到额外 20% 的余量。若要确认完整参数网格，继续运行第 3 步。

## 2　独立编译 Lean

需要 Linux、Git、Bash、[elan](https://github.com/leanprover/elan) 和可访问 Mathlib 缓存的网络。使用 Lean 4.19.0 与 Mathlib v4.19.0。以下命令在新目录编译，不写回原日志。

```bash
set -euo pipefail
build=$(mktemp -d)
cp -R 01-robust-oscillators/theory/lean "$build/lean"
bash "$build/lean/verify.sh" | tee "$build/lean.log"
python3 tools/check.py --lean-log "$build/lean.log"
```

验证脚本编译全部 52 个模块。日志检查期望得到 184 条公理报告。若网络或缓存下载失败，请单独报告失败阶段。运行时请确认源文件、依赖、实际编译目标及声明与论文的对应关系。[GitHub Actions 配置](../.github/workflows/verify.yml)将归档检查与重新编译分成两个任务。只有实际运行记录才能说明远端检查状态。

## 3　重跑数值计算

在 Linux 上准备 Python 3.12、g++ 与 OpenMP。仓库内保留原始参考表。以下命令创建副本，重新计算并与参考表比较。为避免误用旧结果，先在副本中移除原有 CSV。

```bash
set -euo pipefail
src="$PWD/01-robust-oscillators"
run=$(mktemp -d)
cp -R "$src" "$run/study"
find "$run/study" -type f -name '*.csv' -delete
python3 -m venv "$run/env"
source "$run/env/bin/activate"
python3 -m pip install -r "$src/theory/requirements.txt" -r "$src/spring/requirements.txt"
bash "$run/study/theory/reproduce.sh" experiments
bash "$run/study/theory/reproduce.sh" check
bash "$run/study/spring/run.sh"
python3 tools/compare.py "$run/study"
```

运行完整流程会求解多个线性规划并编译 C++。同一工具链的参考结果为 6 份理论 CSV 和 27 份弹簧 CSV。跨平台浮点差异可能改变尾数。比较工具报告差异文件，出现差异时请检查求解容差和阈值附近的行。

只复算弹簧示例 B 时，安装弹簧目录的依赖后运行 `python3 01-robust-oscillators/spring/query.py`。论文指令、最佳单读数对照和 0.70T 加终点的恒力双读数对照的最坏距离分别约为 2.719628、1.217303、3.449154 μm。

## 4　复核论文排版

在安装好 TeX Live 和相应宏包后，使用副本中的 `bash reproduce.sh paper`。正文 10 页，补充材料 6 页。中文工程报告采用独立的 WeasyPrint 环境，详见[工程说明](../01-robust-oscillators/spring/README.md)。文稿中的解释与表格需要人逐项核实。
