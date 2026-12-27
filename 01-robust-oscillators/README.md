# 01　振子模型的鲁棒判别与最优驱动设计

[返回研究目录](../README.md) · [论文](theory/DriveLab-07.pdf) · [补充材料](theory/DriveLab-07-Supplement.pdf) · [验证记录](Audit.md) · [实验](spring/README.md)

## 怎样让一次读数尽可能有用？

如果推力的实际增益会变，软弹簧加上较小的增益，可能与硬弹簧加上较大的增益产生相同的终点。对一条给定指令，我们让两个模型各自在允许的增益范围内尽量“靠近”。两者还能保持的距离，才是这条指令保证提供的判别能力。

设剩余时间为 $r=T-t$，两种频率分别是 $w,z$。驱动满足 $|u|\le 1/2$，每条增益都在 $[1-\rho,1+\rho]$ 内且 Lipschitz 常数至多为 $L$。要最大化的量是

$$
V=\sup_u \min_{f,g} \left| \int_0^T
\left(\frac{\sin(wr)}{w} f(r)-\frac{\sin(zr)}{z} g(r)\right)u(r)\,dr\right|.
$$

这里 $0<w<z\le 1$，$0<T\le 4/5$，$0\le \rho<1$，$L\ge 0$。系统无阻尼，比较受迫响应，自由响应必须相同或已经扣除。两种假设可以各用一条不同的增益曲线。

## 主定理说了什么

存在 $0\le s\le b\le T$，使得下列指令按实际时间执行时达到最优值。零时长的阶段可以省略。

| 时刻（实际时间） | 指令 |
| --- | ---: |
| 从起点至 $T-b$ 之前 | $+1/2$ |
| 从 $T-b$ 至 $T-s$ 之前 | $-1/2$ |
| 从 $T-s$ 至终点 | $0$ |

同一条指令可以在所有达到 $V$ 的指令中使平方积分最小，最小值为 $(T-s)/4$。这个量衡量控制指令的大小。设备耗电、机械功和达到较低指定目标的最小代价另需建模。

证明构造一对最不利增益，让任意驱动受到同一个上界约束，再用一条脉冲达到该界。要检查能量结论，还需验证最优指令在有效区间上的幅值必须饱和。

## 从结论走到代码

| 数学问题 | Lean 声明与文件 |
| --- | --- |
| 假设和可行指令如何定义？ | [Rate.Window、Rate.Law、Rate.legal](theory/lean/RateBase.lean) |
| 最不利增益与鞍点如何构造？ | [Witness.exists_pair](theory/lean/Witness.lean) · [Saddle.optimal](theory/lean/Saddle.lean) |
| 为什么至多一次反向足够？ | [Optimal.one_switch、Optimal.scalar](theory/lean/Optimal.lean) |
| 平方积分为何也最小？ | [Saturation.minimal](theory/lean/Saturation.lean) · [Energy.minimum](theory/lean/Energy.lean) |
| 何时完全不能区分？ | [Rate.value_zero、Rate.cubic](theory/lean/Threshold.lean) |
| 令高频名义响应为零总是最优吗？ | [NullBound.interval](theory/lean/NullBound.lean) |

[形式化元数据](../formalization.yaml) · [归档日志](theory/results/lean.log) · [实验协议](theory/README.md)

## 工程检验与未解问题

把两种频率映射到两种刚度后，[SpringLab](spring/SpringLab-01.pdf)考察了读数误差、时钟分辨率、延迟和阻尼。一个值得优先做的对照是让恒力驱动多读一次位置。它在 44,466 个单读数优势工况中又通过了 42,453 个。这个变化说明测量次数也值得纳入实验设计。

接下来有三道可以独立检验的问题。

1. 若两种假设共用同一条增益曲线，最优结构还需要哪些条件？
2. 对有限压摆率或已知阻尼，能否给出切换次数上界，或者给出破坏上界的反例？
3. 在相同指令平方积分、相同测量成本模型下，如何联合选择激励和读数时刻？
