# 无向多单播网络的通信序列不等式与收缩界

[![main 分支 Lean 完整核验](https://github.com/rtyu-1/8-node-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/rtyu-1/8-node-lean/actions/runs/50298774767)

[English](README.md) · [Hexagon 2612.03864](https://hexagonmath.org/2612.03864) · [英文论文（PDF）](paper/8nodes.pdf) · [主定理](reports/AllSites.txt) · [定理与公理依赖](reports/audit.txt) · [逐例索引](reports/results.tsv) · [Γ₃,₃](gamma33/lean/Gamma/Cost.lean) · [**图子式**](https://github.com/rtyu-1/8-node-lean/tree/k33-e)

本仓库收录了 **Sirui Liu、Zongpeng Li 和 Baochun Li** 合著论文《无向多单播网络的通信序列不等式与收缩界》附录 E 所述的 Lean 4 证明，覆盖引理 4 和定理 1、11、14。仓库还提供附录 D 的有理数证书和独立的 Python 核验程序。

**定理 1**　考虑有限无向网络中的有限组独立单播会话。若编码节点至多有八个，则网络编码与分数路由的容量区域相同。所有源点、宿点以及其他允许编码或解码的节点都计入编码节点。网络中还可以有任意多个仅转发节点，每次转发哪个已接收的符号由协议预先指定，转发时不改变也不复制符号。

Lean 中的最终定理 `routing_iff_positive` 证明，[零错误编码可达速率集合的闭包](lean/Routing/Physical.lean)等于[沿简单路径进行分数路由的可达速率集合](lean/Routing/PathWeights.lean)。每条无向边的两个方向共享容量。边容量可以为零。

## 相关工作

我们在后续论文[《无向多单播网络中编码增益的图子式刻画》](https://github.com/rtyu-1/8-node-lean/blob/k33-e/paper/minor.pdf)中，利用本文提出的通信序列不等式，证明了在所有不含 $K_{3,3}-e$ 子式的无向图上，网络编码与分数路由的容量区域相同。我们进一步给出了有限禁子式刻画，并证明了存在一个确定性线性时间算法，可以判定一个图是否允许编码增益。

论文及三个主要定理的 Lean 4 形式化证明见 [**k33-e 分支**](https://github.com/rtyu-1/8-node-lean/tree/k33-e)。

## 核验 Lean 证明

在 Linux 上安装 Git、[Elan](https://github.com/leanprover/elan) 和带有标准库 `lzma` 模块的 Python 3.11 或更高版本。Elan 用来安装和选择 Lean 版本。本仓库固定了 [Lean 4.24.0](lean-toolchain) 和 [Mathlib 数学库的版本](lake-manifest.json)。首次运行需要联网获取这些依赖。所有证书均已随仓库提供。

在新下载的仓库根目录运行

```sh
python3 verify.py --prepare --jobs 2
```

完整核验通过后，终端最后一行显示 **`PASS routing_iff_positive`**。Lean 内核分 409 组检查两张表中的证明，再在 `build/complete/AllSites.lean` 中合并这些证明。这一步可能需要数小时。内存有限时可使用 `--jobs 1`。如果核验中断，在同一目录重新执行原命令即可续跑。要独立复核全部结果，可重新下载仓库，在新目录运行。

可单独选择核验范围。完整运行包括以下各项。

| 命令 | 核验范围 |
| --- | --- |
| `python3 verify.py --prepare --stage gamma33` | 从附录 D 的证书出发，核验定理 14 及其归一化推论，并检查公理依赖。 |
| `python3 verify.py --prepare --stage core` | 编译一般证明，输出定理陈述并检查公理依赖。此时八节点定理仍需要七点和八点两张表中各项成本下界的证明。 |
| `python3 verify.py --prepare --stage replay` | 在上一步基础上，用 Python 核对几何条件及证书的有理数加权和，用 Lean 检查程序逐例核对代表元，并测试检查程序能否拒绝被改动的输入。 |

首次运行后可省略 `--prepare`。加上 `--fresh` 会忽略已保存的分组记录，重新核验全部代表元。[核验脚本](verify.py)使用 Lean 自带的构建工具 Lake。单独编译一般证明时可运行 `lake build`。

## 论文与形式化证明的对应关系

| 论文中的结果 | Lean 声明 | 证明内容 |
| --- | --- | --- |
| 引理 4，式 (1) | [`PaperTools.communication_sequence`](lean/Records.lean) | 对任意共同条件和满足恢复条件的任意传输集合证明通信序列不等式。接收方的本地记录包括此前未入选的传输。 |
| 定理 11，式 (12) | [`PaperTools.Positive.contraction_entropy`](lean/PositiveContraction.lean) | 由各收缩图上有限零错误协议的成本下界，推出原网络各边双向通信序列联合熵的加权和的下界。 |
| 定理 11 的速率形式 | [`PaperTools.Positive.contraction_capacity`](lean/PositiveContraction.lean) | 将成本下界推广到可达速率。 |
| 定理 14 | [`PaperTools.Net.Gamma.cost_lower_bound`](gamma33/lean/Gamma/Cost.lean) | 对 Γ₃,₃ 上任意有限组独立单播需求，给出原协议各无向边双向通信序列联合熵之和的下界。 |
| 定理 1 的归纳证明 | [`PaperTools.Positive.eight_physical`](lean/PositiveEight.lean) | 利用七点和八点两张表的成本下界，推出原网络的两个容量区域相等。 |
| 定理 1 的最终结论 | [`routing_iff_positive`](kernel/Conclusion.lean.in) | [生成程序](scripts/complete.py)将这一声明接在两张表的证明之后。可在[定理陈述](reports/AllSites.txt)中查看所用的外部数学结果。 |

第 VII-A 节按字母表大小逐跳计算每个符号的负载，由此控制编码节点完全图上按最短路距离计价的负载，再应用式（18）的通信序列熵下界。附录 A-B 说明如何满足 Langberg 和 Effros 所用模型的逐轮容量约束。

### 表 I 中的有限情形

每个代表元对应一个重标号等价类。每个代表元只计入一种证明方法。

| 编码节点数 | [收缩界](lean/Metrics/Merger.lean) | [两跳下界](lean/Metrics/HopReal.lean) | [熵证书](lean/RayProof.lean) | 合计 |
| --- | ---: | ---: | ---: | ---: |
| 7 | 37 | 3 | 6 | 46 |
| 8 | 1,394 | 207 | 2,317 | 3,918 |
| **合计** | **1,431** | **210** | **2,323** | **3,964** |

2,323 份熵证书共 **2,648,491 行**。[归一化证明](lean/Metrics/Normalize.lean)为每次传输引入一个新符号，其秩等于该次传输在给定接收方此前全部本地信息时的条件熵。Lean 证明了各份证书所用的不等式和恢复等式。通分后，内核用精确整数运算核验式 (38) 中的加权和。

以 [catalog.json](data/catalog.json) 中七点表的第 22 个代表元为例。两张表都从 1 开始编号。完整运行后，`build/data/p7_22.json` 保存原始证书，`build/packets/7_22` 保存展开后的各条等式和不等式。对应的定理 `seven22_done` 位于 `build/complete/Seven.lean`。所有代表元的证明依赖见[逐例核验记录](reports/cases.txt)。

### 外部数学结果

八节点定理 `routing_iff_positive` 将以下四项已有结果作为显式参数。定理 14 的证明不依赖这四项结果。

- [`Through 6`](lean/Routing/CapacityInput.lean) 是归纳起点。由 [Yin 等人的推论 2 和推论 4](https://doi.org/10.1109/TIT.2017.2771738)，至多六个编码节点且允许任意多个仅转发节点时，分数路由是最优的。
- [`PaperTools.Positive.LangbergEffros`](lean/PositiveContraction.lean) 是 [Langberg 和 Effros 的推论 2](https://doi.org/10.1109/ISIT45174.2021.9518243) 的一个方向在本文协议模型中的表述。固定一组严格为正的边容量，平均错误概率趋于零时可达的速率向量属于相同容量下的零错误容量区域。在定理 11 的证明中，Lean 先给每条边增加正的容量余量，再令增加的成本趋于零。定理名称中的 `positive` 指这一步使用的严格正容量。
- [`Classification 7 sevenList` 和 `Classification 8 eightList`](lean/Metrics/PathLiftCone.lean) 分别给出七点和八点的度量分类。对应度量锥中的每个半度量均可表示为表中代表元经重标号后的非负线性组合。相关文献见 [Deza、Deza 和 Fukuda](https://doi.org/10.1007/3-540-61576-8_78)、[Deza 等人](https://doi.org/10.1007/978-3-540-44400-8_12)以及 [Deza 和 Dutour Sikirić](https://doi.org/10.1016/j.jsc.2016.01.009) 的工作。[独立的几何核验程序](scripts/geometry.py)检查极射线性质、重标号下的非等价性及轨道大小之和。

这四个参数可以直接在定理陈述中看到。Lean 的 `#print axioms` 列出证明所用的逻辑公理。[最终核验记录](reports/AllSites.txt)中只有 `propext`、`Classical.choice` 和 `Quot.sound` 三项标准基础公理。

## 比对 Lean 核验结果

```sh
cmp build/complete/cases.txt reports/cases.txt
cmp build/complete/results.tsv reports/results.tsv
cmp build/complete/AllSites.log reports/AllSites.txt
cmp build/Gamma33.txt reports/Gamma33.txt
```

[逐例索引](reports/results.tsv)列出了各组的代表元编号、生成的 Lean 源文件和核验日志的 SHA-256 摘要。[核验记录](reports/replay.txt)还包括错误输入测试。其中一项测试在八点第 684 个代表元的证书副本中改动一个条件互信息系数，要求 Lean 内核拒绝这份证明。

## Γ₃,₃ 的成本下界（定理 14 和附录 D）

在仓库根目录运行以下命令可单独核验定理 14。

```sh
python3 verify.py --prepare --stage gamma33
```

[定理声明与公理依赖](reports/Gamma33.txt)中有两个结论。[主结论](gamma33/lean/Gamma/Cost.lean) `cost_lower_bound` 对任意独立单播需求和有限零错误协议证明

$$
\sum_e H(T_e^{\mathrm{old}}) \ge \sum_i d_{\Gamma_{3,3}}(s_i,t_i) H(M_i).
$$

这里，$T_e^{\mathrm{old}}$ 表示原协议在无向边 $e$ 上两个方向的全部通信记录。每条边只计一次联合熵。推论 `cost_24` 处理六个极大需求对上的双向会话。若源消息总熵为 6，则成本至少为 24，各会话的熵可以不同。

[图与距离](gamma33/lean/Gamma/Metric.lean)给出 16 个顶点、27 条单位价边和六个距离为 4 的极大需求对。[归约证明](gamma33/lean/Gamma/Joint.lean)把一般情形归结为归一化协议。[对称化](gamma33/lean/Gamma/Symmetry.lean)对重标号后的协议求和，每份协议的成本与目标下界之差保持不变。[条件独立关系](gamma33/lean/Gamma/Rectangle.lean)由消息独立性和编码因果性推出。

[展开程序](gamma33/expand.py)把证书转换为 3,197 条指令。Lean 内核检查割、置换、[各条约束的推导](gamma33/lean/Gamma/Certificate.lean)和[通分后的整数加权和](gamma33/lean/Gamma/Sum.lean)。无需把展开程序的正确性作为证明前提。核验通过后显示 `PASS PaperTools.Net.Gamma.cost_lower_bound`。

### 独立的 Python 核验

定理 14 的[核验程序](gamma33/verify_pair22_end_to_end.py)读取[精确有理数证书](gamma33/pair22_cost24_exact_certificate.json)，重新构造图、72 个对称变换、信息恢复关系及加权和所用的不等式。也可以只用 Python 标准库单独运行这项检查。请保留断言，在仓库根目录运行

```sh
python3 gamma33/verify_pair22_end_to_end.py
```

程序以精确分数逐项核验 2,196 个熵坐标和 4 个有向通信序列坐标。当源消息总熵归一化为 6 时，核验得到 **$18(a+b)+9(c+d)\ge 24$**。输出中的 `b0`、`b1`、`b2`、`b3` 依次对应附录 D 中的 $a,b,c,d$。这份证书用于定理 14，未计入表 I 中的 2,323 份熵证书。

运行 `python3 scripts/check_contraction.py` 可用[收缩界示例核验程序](scripts/check_contraction.py)分别检查四节点路径图和菱形图上的全部 12 个有序点对。两项独立核验均无需安装 Lean。

## 许可与版权

本仓库的代码（包括 Lean 证明和 Python 核验脚本）采用 [MIT 许可证](LICENSE)。

[论文版权](paper/NOTICE.md)归 Sirui Liu、Zongpeng Li 和 Baochun Li 所有。MIT 许可证不适用于论文。
