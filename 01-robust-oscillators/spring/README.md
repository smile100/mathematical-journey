# SpringLab 01　弹簧质量系统数值研究
2026-12-27　配套于同名 PDF。只包含本次数值研究、代码与数据。原始依据为 [DriveLab-07](../theory/DriveLab-07.pdf)（2026 年 12 月 25 日版）。没有采集硬件数据。

## 怎么读
先看 data/example.csv 的 id 为 -1、11482 两行及 data/stress.csv。全网格的条件汇总在 data/counts.csv、data/counts_two.csv 和 data/by_*.csv。单读数新增通过的 44,466 行按工况直接列在 data/wins.csv 中。CSV 采用 UTF-8 与小数点，1e-4 表示 0.0001。输出采用未四舍五入的双精度值。网格按研究需要取点，不带任何现场概率权重。

## 复算一组
在 Linux 上需要 Python 3、g++（OpenMP）、numpy、pandas，完整实验还需 scipy。建议在副本或空目录解压运行。程序自动生成 model.so。首次运行前安装对应依赖。参考运行环境为 Python 3.12、NumPy 2.3.5、pandas 2.2.3、SciPy 1.17.0。

```bash
python3 -m pip install -r requirements.txt
python3 query.py
python3 query.py --mass 1 --soft 50 --hard 60.5 --ms 80 --force 1 --rho 0.02 --rate 0.108629005131195 --error 0.1
python3 query.py --mass 2 --soft 250 --hard 325 --ms 60 --force 2 --rho .015 --rate .2 --error 1
```

默认是报告 B，另两行分别为 A、C。输入依次为 kg、N/m、N/m、ms、峰值 N、增益相对偏差、每秒增益变化上限、μm 单边绝对误差。--stroke 只检查观测窗内保守单边行程，单位 mm。每个候选的初态为零。误差按两边都能独立出现的有界偏差处理。输出不是给硬件下发的命令。接近阈值时应使用更高精度并核对实物误差。

## 重跑全流程
```bash
bash run.sh
```

run.sh 在当前解压目录内重算 CSV 和日志，覆盖同名结果。OMP_NUM_THREADS 可调。数值计算无需联网。报告图表源为 report.py，仅在需要重新排版时执行 python3 report.py，需要另装 WeasyPrint 70 与系统 Noto Sans CJK SC 字体。报告内叙述和统计文字对应本次固定网格，改变参数后不应直接复用这些文字。

## 物理量与表连接
1. physical.csv 每行是 (id, m, k, ms, rate)。其中 k 为较小刚度，rate 为物理 L（每秒）。以 id 连接 shapes.csv、two.csv、schedules.csv。physical 的 id 可重复，另三张表每 id 一行。键是圆整后的无量纲四元组 p=T√(k₂/m)、delta=k₂/k₁−1、rho、ell=L·T。T 单位秒，p 保留 13 位小数、ell 保留 14 位。窗口条件 p≤0.8。361,344 组物理参数包含 158,604 个不同归一化问题。
2. 将每行与 sweep.py 的 F、ERR 两个数组做笛卡尔积。位移放大系数 u=F·ms²/m，单位 μm。行程保留条件 (1+rho)u/2 ≤ 5000 μm，超出者是保守筛掉，不能据此判定不可用。归一化分离距离乘 u 即物理距离。通过判据为距离 > 2·eta + 1e-9 μm。没有额外采样噪声平均。误差临界点附近不用表中四舍五入值决定通过。
3. shapes 中 dc=d(1)，lc=(1−rho)d′(1)/(1−dc)，R 与 lr 见正文式 (10) 前。lc、lr 除以 T 才是物理量。s、b、median、bfull 以剩余时间占比表示。反向与停手为 (1−b)ms、(1−s)ms。s=b 时只有正推和停止。paper、step、mono、balance、frozen、full、best 都是单位峰值下的无量纲最坏距离。best 是五种单读数对照的最大值。meanA、radA 等是原论文脉冲在各模型下的中心位移与增益不确定半宽，未加 η。rr=rho/dc，ll=ell/lr（lr=0 时缺失），scale=ms²/m。
4. two 中 two、lambda 是中间时刻 h=0.5 的恒力双读数距离与权重。schedules 中 q0.6 等对应另四种 h。maxpair 为五时刻择优，ref 为 max(maxpair,best)。每个 h 使用分数 (1−λ)x(T)−λx(hT)。权重非负且绝对值之和为 1。每个假设在两个时刻使用同一条增益路径。选择 h 和 λ 在读数前完成。额外信息和更高指令平方积分使其与单终端问题不同。结果只覆盖这组基线。
5. counts.csv 按 F 与 eta 列出统计，eligible 为过行程筛选，paper 是论文通过，best 为五种单读数对照至少一种通过，win 是论文过线且五种都不过线，solid 还要求论文距离达到 1.2 倍判别门槛。mono_win 是论文过线且最佳单向不过线。two、win_vs_two 等在 counts 和 by_*.csv 中只用固定半程读数。counts_two.csv 则汇总五个双读时刻择优，step2_only、paper_only 是论文与双读数的两两比较，win 要求论文过线且单读数和双读数两组对照均不过线。by_relative_rate 的第一个负区间专指 lr=0 的占位值。
6. wins.csv 中 e_low、e_high 是两种单终点方法的误差上限（μm）。e_low ≤ η < e_high 是过线优势区。v 为论文物理距离，two_um 与 two_60、two_65、two_70、two_75 都是 μm。t_reverse、t_stop 为实际 ms。双次基线在相同指令平方积分下按 √(1−s) 缩小恒力，见 two_energy.csv。指令平方积分不代表耗电或机械功。
7. stress.csv 按测试列出保留数与报告 B 的距离。仅回放上述 win 子集。mode=0 是连续，1 表示最近时钟取整，2 表示周期平均并保持常数。延迟仅平移力，超过截止时间的部分丢弃。zeta 是软侧阻尼比，两种解释用相同 c。retimed=1 用阻尼后的高频响应核重新平衡正负权重的相对比例，停止时刻不变。stress_values.csv 是部分场景的逐行 μm 数值，win_row 对应 wins.csv 从零起的数据行。paper_example_sensitivity.csv 对应报告 A。uncertainty.csv 中 lag 和 zeta 从零到指定端点，zeta_5 从列中值到 0.05。unknown_pass 只是可能通过数的上界，取两个端点输出区间的凸包用于筛除，不能保证区间内部有效。known_pass 只在指定单端点评估。
8. rate_curve.csv、bench_map.csv 是图表底表。bench_map 的 M/B/T/D/- 代表单向可行、其他单读数对照可行、论文和双读数均可行、仅双读数可行、均无保证。P 预留给仅论文可行。example.csv 的 step50 等和 bestpair 是 μm，paper、best 和 two 仍为无量纲。审查日志见 data/ 下各 .log。

## 方法与独立核验
model.cpp 按原文的平衡和接触条件求解。固定输入的最坏增益用斜率受限截断直线求支持值。响应核用 20 阶 Taylor 系数积分，适用于本次 p≤0.8 及阻尼扫描范围。单向对照利用常值增益达到两端极限。全程一次反向对照为数值搜索，包含加权平衡尖点和冻结解，额外用 1,001 点搜索检查 240 个案例。双读数采用单调核比，权重为一正一负，等价核至多一次变号。对 λ 在 [0,1] 的凹目标做黄金分割，并显式检查静态增益平衡点和 λ=0。这里报告的是该读数规则可达到的距离，不对全部多观测实验作全局最优承诺。

validation/check.py 不使用切换结构约束求 LP 上界对应的离散最优值，并独立求固定输入的 LP 最坏值。trace.py 以多次观测的无穷范数距离求解恒力基准。physical.py 对 B、C 的五组非等间距双读数与等间距 8、32 读数复核。cases.csv 中 id=-1 为原文缩放例。results.csv 和 trace.csv 为无量纲，physical_checks.csv 为 μm。grid 与连续数值存在微小差异。复核不涉及原文 Lean，也没有对仿真与真实台架的一致性作背书。
