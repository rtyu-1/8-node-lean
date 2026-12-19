# 无向多单播网络中编码增益的图子式刻画

[![k33-e 分支 Lean 完整核验](https://github.com/rtyu-1/8-node-lean/actions/workflows/verify.yml/badge.svg?branch=k33-e)](https://github.com/rtyu-1/8-node-lean/actions/runs/50450039055)

[English](README.md) · **简体中文** · [Hexagon 2612.04200](https://hexagonmath.org/2612.04200v1) · [英文论文（PDF）](paper/minor.pdf) · [核验证明](#核验证明)

本分支收录 **Sirui Liu、Zongpeng Li 和 Baochun Li** 的英文论文及定理 1–3 的 Lean 4 形式化证明。

- **必要子式。** 若图不含 $K_{3,3}-e$ 子式，则对任意非负边容量和任意有限组单播会话，网络编码与分数路由的可达速率区域相同。
- **子式单调性。** 若 $H$ 是 $G$ 的子式，且 $H$ 允许编码增益，则 $G$ 也允许编码增益。分数路由匹配网络编码所需的最坏容量放大倍数满足 $\gamma(H)\le\gamma(G)$。
- **线性时间判定。** 在下文列出的五项外部结论下，存在一个确定性算法，可在 $O(n)$ 时间内判定 $n$ 个顶点的简单无向图是否允许编码增益。对任意给定的严格正容量，只要允许重新选择会话，同一算法仍然适用。

若能选取边容量和会话，使某个速率向量可由网络编码实现、却无法通过分数路由实现，就称该图允许编码增益。每条物理边的两个方向共享容量。

## 核验证明

安装 [elan](https://github.com/leanprover/elan) 后，在 `k33-e` 分支的根目录运行以下命令。Lean 和 mathlib 均固定为 4.28.0。第一条命令下载本工程所用 mathlib 模块的缓存。

```bash
lake exe cache get $(grep -rh '^import Mathlib' K33e | cut -d' ' -f2 | sort -u)
./verify.sh
```

[verify.sh](verify.sh) 依次构建工程、运行 [Audit.lean](Audit.lean)，并用 `leanchecker` 在 Lean 内核中重放声明。脚本会对照源码目录检查重放清单，漏掉模块时即报错。在 Lean 中写入 `import K33e` 即可使用全部定理。

## 论文与 Lean 定理对照

下表采用[英文论文](paper/minor.pdf)中的编号。最后一列省略了共同的命名空间 `K33e`。

| 论文 | 结论 | Lean 声明 |
|---|---|---|
| 定理 1 | 网络编码与分数路由的速率区域相同 | [`c26`](K33e/Main.lean) |
| 定理 1 | 允许编码增益的图必含 $K_{3,3}-e$ 子式 | [`necessary_minor`](K33e.lean) |
| 定理 2 | 编码增益从子式传递到原图 | [`minor_monotonicity`](K33e/Monotonicity/Gain.lean) |
| 定理 2 的证明 | 最坏容量放大倍数 $\gamma$ 的单调性 | [`minor_gamma`](K33e/Monotonicity/Factor.lean) |
| 推论 1 | 任意给定严格正容量下的编码增益 | [`Recognition.gain_iff_positive`](K33e/Recognition/Positive.lean) |
| 定理 3 | 有限极小障碍集 | [`Recognition.finite_basis`](K33e/Recognition/External.lean) |
| 定理 3 | 线性时间判定 | [`Recognition.linear_time`](K33e/Recognition/External.lean) |
| 定理 3 与推论 1 | 任意给定严格正容量下的线性时间判定 | [`Recognition.positive_time`](K33e/Recognition/External.lean) |
| 式 (8) | 顶点集上的通信序列不等式 | [`Transcript.records_on_set`](K33e/Information/RecordsOnSet.lean) |
| 引理 5 | 通信成本下界 | [`Transcript.communication_cost`](K33e/Information/CommunicationCost.lean) |
| 引理 7 | 轮图距离分解 | [`Wheel.pure_expansion`](K33e/Wheel/WheelDecomposition.lean) |
| 引理 8 的轮图情形 | 所有轮缘边上的同时稳定性 | [`Wheel.certify`](K33e/Wheel/WheelComplete.lean) |

## 证明路线

**通信成本。** [Records.lean](K33e/Information/Records.lean) 收录了 [8-node-lean 中的通信序列不等式](https://github.com/rtyu-1/8-node-lean/blob/702febbdd09f2b211e54f209ded3d36ccd50b64f/lean/Records.lean#L1-L232)、完整证明和原 MIT 许可声明。对顶点集 $S$，只把两端都在 $S$ 内的传输计入求和，但每次接收都会更新本地记录。[Transcript.lean](K33e/Information/Transcript.lean) 对各集合的不等式加权，得到势函数的上界。依次披露独立消息，得到同一势函数的下界。零错误译码直接给出通信成本引理。证明速率区域相同时，在共同的互信息界上应用 Fano 不等式，允许译码错误概率趋零，也允许使用[独立随机种子](K33e/Protocol/GeneralSeed.lean)。

**从图结构到分数路由。** [分块归纳](K33e/Decomposition/BlockTree.lean)把可行权重的构造归结为[小图](K33e/Small/SmallMetric.lean)、[三棱柱](K33e/Small/Prism.lean)和[轮图](K33e/Wheel/WheelComplete.lean)。[合并权重](K33e/Weights/AugmentJoin.lean)后得到价格不等式，再由[流对偶](K33e/Routing/FlowDual.lean)推出分数路由可行。[反向包含](K33e/Routing/Achievability.lean)通过对各条路径上的流量取整来构造转发协议。

**从子式提升编码增益。** [子式模型](K33e/Graph/Minor.lean)使用两两不交的连通分支集。在原图中[逐次转发子式协议的符号](K33e/Monotonicity/Replay.lean)可保持速率。将[严格分离的伪度量](K33e/Monotonicity/Gap.lean)沿分支集投影拉回原图，可以证明分数路由仍不可行。这个结论对每个非负容量倍数都成立。若把单个编码可达速率向量所需的容量倍数取上确界，记为 $\rho$，则 [`gamma_eq`](K33e/Monotonicity/Factor.lean) 证明了覆盖整个编码区域且至少为 1 的最坏倍数为 $\gamma=\max\{1,\rho\}$。

## 线性时间判定

[有限障碍集证明](K33e/Recognition/Obstructions.lean)把图子式定理用于已证明的子式单调性。在允许增益的子式极小图中，将互为子式的图归为一类，每类选一个代表，得到有限反链 $\mathcal F$。图允许编码增益，当且仅当它含有 $\mathcal F$ 中的某张图作为子式。由平面反例和[排除平面子式的树宽界](K33e/Recognition/Width.lean)，存在常数 $w$，使树宽超过 $w$ 的图都允许编码增益。

[判定程序](K33e/Recognition/Program.lean)接收顶点数 $n$ 和任意顺序的邻接记录。输入约定为合法的简单无向图，每条边对应互为反向的两条记录。

1. 最多探查 $2wn+1$ 次。如果记录数超过 $2wn$，直接返回“有增益”。Lean 已证明，树宽至多 $w$ 时边数至多为 $wn$。
2. 否则将记录复制到数组，检查树宽是否至多为 $w$。若超过，返回“有增益”。
3. 在树宽至多为 $w$ 的分支，依次检验 $\mathcal F$ 中的固定子式。找到一个即返回“有增益”，全部未命中才返回“无增益”。

[计算模型](K33e/Recognition/Machine.lean)使用固定的有限指令程序和 $O(\log(n+2))$ 位的机器字。计时包括探查、复制、控制分支和 RAM 指令。[正确性定理](K33e/Recognition/Correctness.lean)保证对每个合法输入都返回正确的布尔值，超时单独记为 `none`。程序和常数 $C$ 在读取输入前已固定。步数对所有输入至多为 $C(n+1)$，当 $n\ge 1$ 时至多为 $Cn$。这里的步数按上述模型计算。

**给定严格正容量。** [`gain_iff_positive`](K33e/Recognition/Positive.lean) 从容量 $b$ 下的增益出发，对给定的 $c>0$ 选取 $a>0$ 使 $ab\le c$。[缩放原协议](K33e/Capacity/Scaling.lean)后，[并行加入](K33e/Capacity/Parallel.lean)每条边上速率为 $c_e-ab_e$ 的独立单跳会话。分离不等式两边的差变为原差的 $a$ 倍，仍严格为正。算法只读拓扑，会话可以随容量变化。

**构造性范围。** 论文证明的是算法的存在性。极小障碍的完整列表尚未知，两个图算法子程序的具体指令也由外部结论保证存在。工程给出了可执行的控制流程和证明，尚不能直接输入任意图来得到实际判定结果。

## 公理与证明依赖

审计覆盖本工程的全部声明。除 [External.lean](K33e/Recognition/External.lean) 外，所有模块至多使用下表三项 Lean 标准公理，包括以五项外部结论为参数的 [`linear_time_of`](K33e/Recognition/Correctness.lean) 和严格正容量等价性证明。审计还检查通信成本引理和速率区域定理确实调用了通信序列不等式，并检查子式单调性独立于速率区域定理。

| Lean 名称 | 含义 |
|---|---|
| `propext` | 命题外延性。逻辑等价的两个命题相等。 |
| `Classical.choice` | 经典选择公理。给定类型非空的证明，可以选出该类型的一个元素。 |
| `Quot.sound` | 商类型公理。满足给定关系的两个代表元，在商类型中对应同一个元素。 |

[External.lean](K33e/Recognition/External.lean) 集中声明以下五项外部结论。`finite_basis` 只额外使用第一项，`linear_time` 和 `positive_time` 额外使用全部五项。[审计](Audit.lean)逐项核对这些依赖，并检查七个程序执行样例。

| 外部公理 | 在本工程中的表述 | 来源 |
|---|---|---|
| `graphMinorTheorem` | 子式关系在有限简单图上构成良拟序 | [Robertson 与 Seymour，Graph Minors XX](https://doi.org/10.1016/j.jctb.2004.08.001) |
| `planarWitness` | 存在一张允许编码增益的平面图 | [Zhang 的 25 顶点平面反例](https://github.com/iQua/li-li-conjecture/tree/5b38943bacc4a9255f885e5bab9dc8f78f037aa5/lean/planar) |
| `excludedPlanar` | 排除任一固定平面子式的图具有有界树宽 | [Bodlaender，1997，定理 5.3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-1997/1997-31.pdf) |
| `widthTests` | 对固定 $w$，在 $m\le wn$ 的图上线性时间判定树宽是否至多为 $w$ | [Bodlaender，1996](https://doi.org/10.1137/S0097539793251219) |
| `minorTests` | 在有界树宽图上线性时间检验一个固定子式 | [Bodlaender，1997，定理 5.4 前的讨论](https://ics-archive.science.uu.nl/research/techreps/repo/CS-1997/1997-31.pdf) |

[Width.lean](K33e/Recognition/Width.lean) 用排除 $K_5$ 和 $K_{3,3}$ 子式刻画平面性，用弦图补全及其完美消去序刻画树宽。平面反例公理包含将该例转写到本工程的图、编码和路由定义这一步。最后两项包含在本工程输入格式和 RAM 模型下实现相应算法的假设。导入 `K33e.Recognition.Positive` 即可使用不引入这五项公理的参数化证明。

五点证书由 Lean 内核检验。若要独立复算，可用 Python 3.10 或更高版本运行 `python3 scripts/make_five.py`，将结果与[已收录的证书](K33e/Small/FiveData.lean)逐项比对。正常核验只需 Lean 工程。

## 许可与版权

[MIT 许可证](LICENSE)仅适用于本分支中的代码，包括 Lean 证明、Python 证书生成程序和核验脚本。

[英文论文](paper/minor.pdf)的版权归 Sirui Liu、Zongpeng Li 和 Baochun Li 所有。© 2026，保留所有权利。论文及其他非代码材料均不适用 MIT 许可证，详见[版权声明](paper/NOTICE.md)。
