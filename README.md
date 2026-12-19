# A Graph Minor Characterization of Coding Advantage in Undirected Multiple-Unicast Networks

[![Full Lean verification on k33-e](https://github.com/rtyu-1/8-node-lean/actions/workflows/verify.yml/badge.svg?branch=k33-e)](https://github.com/rtyu-1/8-node-lean/actions/runs/50450039055)

**English** · [简体中文](README.zh-CN.md) · [Hexagon 2612.04200](https://hexagonmath.org/2612.04200v1) · [Paper (PDF)](paper/minor.pdf) · [Verify the proofs](#verify-the-proofs)

This branch contains the paper by **Sirui Liu, Zongpeng Li, and Baochun Li** and the Lean 4 formalization of Theorems 1–3.

- **Necessary minor.** If a graph excludes $K_{3,3}-e$ as a minor, network coding and fractional routing have the same achievable rate region for every choice of capacities and sessions.
- **Minor monotonicity.** If a minor $H$ of $G$ admits a coding advantage, then $G$ admits one too. The worst-case capacity multiplier needed for routing to match coding satisfies $\gamma(H)\le\gamma(G)$.
- **Linear-time recognition.** Given the five external results listed below, a deterministic algorithm decides in $O(n)$ time whether a simple undirected graph on $n$ vertices admits a coding advantage. By Corollary 1, the same algorithm works for any fixed strictly positive capacities when the sessions can vary.

A graph admits a coding advantage if some choice of capacities and sessions has a coding-achievable rate vector that cannot be routed. Both directions of each physical edge share a single capacity budget.

## Verify the proofs

With [elan](https://github.com/leanprover/elan) installed, run these commands from the root of the `k33-e` branch. Lean and mathlib are pinned to 4.28.0. The first command downloads the mathlib cache for the imports used here.

```bash
lake exe cache get $(grep -rh '^import Mathlib' K33e | cut -d' ' -f2 | sort -u)
./verify.sh
```

[verify.sh](verify.sh) builds the library, runs [Audit.lean](Audit.lean), then uses `leanchecker` to replay the declarations in the Lean kernel. It compares the replay log with the source tree so that a missing import fails the check. To use the library, write `import K33e`.

## From the paper to Lean

The references below follow the [English paper](paper/minor.pdf). All declarations are in the `K33e` namespace.

| Paper | Result | Lean declaration |
|---|---|---|
| Theorem 1 | Equality of the coding and fractional routing regions | [`c26`](K33e/Main.lean) |
| Theorem 1 | A coding advantage requires a $K_{3,3}-e$ minor | [`necessary_minor`](K33e.lean) |
| Theorem 2 | Lifting a coding advantage from a minor | [`minor_monotonicity`](K33e/Monotonicity/Gain.lean) |
| Proof of Theorem 2 | Monotonicity of the worst-case routing factor $\gamma$ | [`minor_gamma`](K33e/Monotonicity/Factor.lean) |
| Corollary 1 | A coding advantage at any fixed strictly positive capacities | [`Recognition.gain_iff_positive`](K33e/Recognition/Positive.lean) |
| Theorem 3 | A finite family of minimal obstructions | [`Recognition.finite_basis`](K33e/Recognition/External.lean) |
| Theorem 3 | Linear-time recognition | [`Recognition.linear_time`](K33e/Recognition/External.lean) |
| Theorem 3 and Corollary 1 | Linear-time recognition at fixed strictly positive capacities | [`Recognition.positive_time`](K33e/Recognition/External.lean) |
| Equation (8) | Transcript inequality on a vertex set | [`Transcript.records_on_set`](K33e/Information/RecordsOnSet.lean) |
| Lemma 5 | Communication cost | [`Transcript.communication_cost`](K33e/Information/CommunicationCost.lean) |
| Lemma 7 | Decomposition of wheel distances | [`Wheel.pure_expansion`](K33e/Wheel/WheelDecomposition.lean) |
| Lemma 8, wheel case | Simultaneous stability on the rim | [`Wheel.certify`](K33e/Wheel/WheelComplete.lean) |

## Reading the proof

**Communication cost.** [Records.lean](K33e/Information/Records.lean) contains the general [transcript inequality from 8-node-lean](https://github.com/rtyu-1/8-node-lean/blob/702febbdd09f2b211e54f209ded3d36ccd50b64f/lean/Records.lean#L1-L232) with its proof and MIT notice. For a vertex set $S$, only transmissions internal to $S$ contribute to the selected sum. Every reception still updates the local history. [Transcript.lean](K33e/Information/Transcript.lean) weights the resulting inequalities. Disclosing the independent messages in order gives a lower bound on the same potential. Exact decoding gives the cost lemma. The region proof applies Fano’s inequality to the common information bound to handle vanishing error and [independent randomness](K33e/Protocol/GeneralSeed.lean).

**From the graph to routing.** [Block decomposition](K33e/Decomposition/BlockTree.lean) reduces the construction of feasible weights to [small graphs](K33e/Small/SmallMetric.lean), [the prism](K33e/Small/Prism.lean) and [wheels](K33e/Wheel/WheelComplete.lean). [Combining the weights](K33e/Weights/AugmentJoin.lean) yields the price inequalities used in [flow duality](K33e/Routing/FlowDual.lean). The [reverse inclusion](K33e/Routing/Achievability.lean) rounds path flows to construct forwarding protocols.

**Lifting a coding advantage.** The [minor model](K33e/Graph/Minor.lean) uses disjoint connected branch sets. [Protocol replay](K33e/Monotonicity/Replay.lean) preserves rates, and a [separating pseudometric](K33e/Monotonicity/Gap.lean) certifies that routing remains impossible. The proof works at each nonnegative multiplier. [`gamma_eq`](K33e/Monotonicity/Factor.lean) shows that the worst factor for the entire coding region, with a lower bound of one, equals $\max\{1,\rho\}$, where $\rho$ is the supremum of the factors required for individual achievable vectors.

## Linear-time recognition

The [finite basis proof](K33e/Recognition/Obstructions.lean) applies the graph minor theorem to minor monotonicity. Taking one representative per mutual-minor class gives a finite antichain $\mathcal F$ of minor-minimal graphs admitting a coding advantage. A graph admits a coding advantage exactly when it contains a member of $\mathcal F$ as a minor. A planar example and the [width bound for graphs excluding a planar minor](K33e/Recognition/Width.lean) give a constant $w$ such that every graph of treewidth greater than $w$ admits a coding advantage.

The [program](K33e/Recognition/Program.lean) reads the vertex count $n$ and a stream of adjacency records in arbitrary order. The input is promised to encode a simple undirected graph, with one record in each direction per edge.

1. Probe at most $2wn+1$ times. If the stream has more than $2wn$ records, return true. Lean proves that a graph of treewidth at most $w$ has at most $wn$ edges.
2. Otherwise copy the records into an array and test whether treewidth is at most $w$. If it exceeds $w$, return true.
3. On graphs of treewidth at most $w$, test the fixed minors in $\mathcal F$ in sequence. Return true at the first match and false if all tests fail.

The [machine model](K33e/Recognition/Machine.lean) uses fixed finite code and $O(\log(n+2))$-bit words. The cost counts probes, records copied, control flow and RAM instructions. [Correctness](K33e/Recognition/Correctness.lean) guarantees a Boolean answer on every valid input. A timeout has the separate value `none`. The program and constant $C$ are fixed before reading the graph. The step count in this model is at most $C(n+1)$ on every input and at most $Cn$ for $n\ge 1$.

**Fixed positive capacities.** [`gain_iff_positive`](K33e/Recognition/Positive.lean) starts with a coding advantage at capacities $b$. For any $c>0$, choose $a>0$ with $ab\le c$. [Scale the protocol](K33e/Capacity/Scaling.lean) by $a$ and [run it in parallel](K33e/Capacity/Parallel.lean) with independent one-hop sessions at rates $c_e-ab_e$ on the edges. The strict separation from the routing bound is multiplied by $a$ and stays positive. Only the topology enters the program. The witnessing sessions may depend on $c$.

**What can be run.** The theorem proves existence. The full list of minimal obstructions remains unknown and two external results supply the existence of graph subroutines. The control flow is executable given these parameters. A stand-alone recognizer for arbitrary graphs would require the list and concrete implementations.

## Proof dependencies

The audit checks every project declaration. Outside [External.lean](K33e/Recognition/External.lean) it permits only the three standard Lean principles below. This covers both [`linear_time_of`](K33e/Recognition/Correctness.lean), which takes the five results as hypotheses, and the positive-capacity equivalence. The audit also checks that the cost lemma and region theorem use the transcript inequality, and that minor monotonicity is independent of the region theorem.

| Lean name | Meaning |
|---|---|
| `propext` | Logically equivalent propositions are equal. |
| `Classical.choice` | A nonempty type has a chosen element. |
| `Quot.sound` | Related representatives have equal images in the quotient. |

[External.lean](K33e/Recognition/External.lean) declares the following five external results. Only the first is needed for `finite_basis`. Both `linear_time` and `positive_time` use all five. The [audit](Audit.lean) checks these dependencies and seven examples of program execution.

| External axiom | Statement used here | Source |
|---|---|---|
| `graphMinorTheorem` | Finite simple graphs are well-quasi-ordered by minors. | [Robertson and Seymour, Graph Minors XX](https://doi.org/10.1016/j.jctb.2004.08.001) |
| `planarWitness` | Some planar graph admits a coding advantage. | [Zhang’s 25-vertex planar example](https://github.com/iQua/li-li-conjecture/tree/5b38943bacc4a9255f885e5bab9dc8f78f037aa5/lean/planar) |
| `excludedPlanar` | Excluding a fixed planar minor bounds treewidth. | [Bodlaender, 1997, Theorem 5.3](https://ics-archive.science.uu.nl/research/techreps/repo/CS-1997/1997-31.pdf) |
| `widthTests` | For fixed $w$, testing treewidth at most $w$ takes linear time when $m\le wn$. | [Bodlaender, 1996](https://doi.org/10.1137/S0097539793251219) |
| `minorTests` | Testing a fixed minor on graphs of bounded treewidth takes linear time. | [Bodlaender, 1997, discussion before Theorem 5.4](https://ics-archive.science.uu.nl/research/techreps/repo/CS-1997/1997-31.pdf) |

[Width.lean](K33e/Recognition/Width.lean) expresses planarity by excluding $K_5$ and $K_{3,3}$ minors and treewidth by a chordal completion with a perfect elimination order. The planar witness assumption includes the translation to this project's graph, coding and routing definitions. The last two assumptions include realizations in this RAM model with the stated input convention. Import `K33e.Recognition.Positive` to use the parameterized proofs without importing any of these five axioms.

The five-point certificates are checked by the kernel. Optionally, `python3 scripts/make_five.py` (Python 3.10+) compares the [generated witnesses](K33e/Small/FiveData.lean) with a fresh computation. Verification requires only the Lean project.

## License and copyright

Only the code in this branch, including the Lean proofs, the Python generator, and the verification script, is licensed under the [MIT License](LICENSE).

[Paper](paper/minor.pdf) © 2026 Sirui Liu, Zongpeng Li, and Baochun Li. All rights reserved. The authors retain copyright in the paper. The MIT License excludes the paper and all other non-code materials. See the [copyright notice](paper/NOTICE.md).
