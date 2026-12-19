# A Transcript Inequality and a Contraction Bound for Undirected Multiple-Unicast Networks

[![Full Lean verification on main](https://github.com/rtyu-1/8-node-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/rtyu-1/8-node-lean/actions/runs/50298774767)

[中文](README.zh.md) · [Hexagon 2612.03864](https://hexagonmath.org/2612.03864) · [Paper (PDF)](paper/8nodes.pdf) · [Main theorem](reports/AllSites.txt) · [Proof audit](reports/audit.txt) · [Case index](reports/results.tsv) · [Γ₃,₃](gamma33/lean/Gamma/Cost.lean) · [**Graph Minors**](https://github.com/rtyu-1/8-node-lean/tree/k33-e)

This repository contains the Lean 4 proofs described in Appendix E of the paper by **Sirui Liu, Zongpeng Li, and Baochun Li**. They cover Lemma 4 and Theorems 1, 11, and 14. The repository also includes the rational certificate from Appendix D and an independent Python checker.

**Theorem 1.** Consider a finite undirected network with a finite collection of independent unicast sessions. If the network has at most eight coding nodes, network coding and fractional routing have the same capacity region. The coding nodes include all sources and destinations and any other nodes allowed to encode or decode. There may be arbitrarily many forwarding nodes. Each forwarding node relays the symbol specified in advance for that step, unchanged and without copying it.

In Lean, the conclusion of `routing_iff_positive` relates the [closure of zero-error achievable rates](lean/Routing/Physical.lean) to [fractional routing on simple paths](lean/Routing/PathWeights.lean). The two directions of each edge share its capacity, which may be zero.

## Related Work

Our subsequent paper, [*A Graph Minor Characterization of Coding Advantage in Undirected Multiple-Unicast Networks*](https://github.com/rtyu-1/8-node-lean/blob/k33-e/paper/minor.pdf), uses the transcript inequality developed in this work to prove that network coding and fractional routing have the same capacity region on every undirected graph excluding $K_{3,3}-e$ as a minor. We also establish a finite forbidden-minor characterization and prove the existence of a deterministic linear-time algorithm for deciding whether a graph admits a coding advantage.

The paper and the Lean 4 formalization of all three main theorems are available on the [**k33-e branch**](https://github.com/rtyu-1/8-node-lean/tree/k33-e).

## Check the Lean proofs

Use Linux with Git, [Elan](https://github.com/leanprover/elan), and Python 3.11 or later with the standard `lzma` module. The repository pins [Lean 4.24.0](lean-toolchain) and [Mathlib](lake-manifest.json). The first run needs network access for these dependencies. All certificates are included.

From the root of a fresh checkout, run

```sh
python3 verify.py --prepare --jobs 2
```

A complete run ends with **`PASS routing_iff_positive`**. The kernel checks the two tables in 409 groups and combines the resulting proofs in `build/complete/AllSites.lean`. This step can take several hours. Use `--jobs 1` to reduce memory use. To resume an interrupted run in your own checkout, repeat the command. For an independent run, use a fresh checkout.

The full run includes all of the following checks. To select a particular check, use the corresponding command.

| Command | What it checks |
| --- | --- |
| `python3 verify.py --prepare --stage gamma33` | Checks Theorem 14 and its normalized corollary from the Appendix D certificate and audits the axiom dependencies. |
| `python3 verify.py --prepare --stage core` | Builds the general proofs, prints the theorem statements and checks their axiom dependencies. The eight-node theorem at this stage takes two tables of proved inequalities as arguments. |
| `python3 verify.py --prepare --stage replay` | Also checks the geometry and rational certificate sums in Python, runs the Lean checker on each representative and tests rejection of altered inputs. |

After the first run, you may omit `--prepare`. Use `--fresh` to ignore saved kernel checkpoints. The [driver](verify.py) uses Lake for the Lean library. Run `lake build` to work on that library alone.

## From the paper to Lean

| Paper | Lean declaration | Role |
| --- | --- | --- |
| Lemma 4, (1) | [`PaperTools.communication_sequence`](lean/Records.lean) | Proves the transcript inequality for an arbitrary common condition and any selection satisfying the recovery hypotheses. Each receiver retains its full local history. |
| Theorem 11, (12) | [`PaperTools.Positive.contraction_entropy`](lean/PositiveContraction.lean) | Lower-bounds the weighted sum of the joint entropies of the two-way transcripts on the original edges, using cost bounds for finite zero-error protocols on the contracted graphs. |
| Theorem 11, rate form | [`PaperTools.Positive.contraction_capacity`](lean/PositiveContraction.lean) | Passes the bound to achievable rates. |
| Theorem 14 | [`PaperTools.Net.Gamma.cost_lower_bound`](gamma33/lean/Gamma/Cost.lean) | Bounds the sum of the joint entropies of the original undirected edge transcripts for arbitrary independent demands on Γ₃,₃. |
| Theorem 1, induction | [`PaperTools.Positive.eight_physical`](lean/PositiveEight.lean) | Uses the seven- and eight-node tables to derive the capacity equality in the original network. |
| Theorem 1, complete tables | [`routing_iff_positive`](kernel/Conclusion.lean.in) | The [generator](scripts/complete.py) inserts this declaration after the proofs of both tables. Its [type](reports/AllSites.txt) shows the remaining mathematical inputs. |

Section VII-A charges each symbol on every physical hop according to its alphabet size. This bounds the load at shortest-path prices on the complete graph of coding nodes, where (18) gives the transcript entropy bound. Appendix A-B explains how to meet the per-round capacities in the result of Langberg and Effros.

### The finite cases in Table I

Each row counts representatives up to relabeling. Each representative uses one proof method.

| Coding nodes | [Contraction](lean/Metrics/Merger.lean) | [Two-hop bound](lean/Metrics/HopReal.lean) | [Entropy certificates](lean/RayProof.lean) | Total |
| --- | ---: | ---: | ---: | ---: |
| 7 | 37 | 3 | 6 | 46 |
| 8 | 1,394 | 207 | 2,317 | 3,918 |
| **Total** | **1,431** | **210** | **2,323** | **3,964** |

The 2,323 entropy certificates contain **2,648,491 rows**. For each transmission, [normalization](lean/Metrics/Normalize.lean) introduces a new symbol whose rank equals the conditional entropy of the transmission given the receiver’s prior view. Lean proves the inequalities and recovery identities used in each certificate. After denominators are cleared, the kernel checks the sum in (38) by exact integer arithmetic.

To inspect an example, take representative 22 in the seven-node list of [catalog.json](data/catalog.json). The lists are numbered from 1. A full run writes its certificate to `build/data/p7_22.json`, its expanded facts to `build/packets/7_22`, and the proof of `seven22_done` to `build/complete/Seven.lean`. The [case log](reports/cases.txt) records the dependencies of every such proof.

### External mathematical inputs

The eight-node theorem `routing_iff_positive` has four explicit parameters for results used from the literature. Theorem 14 is independent of all four.

- [`Through 6`](lean/Routing/CapacityInput.lean) supplies the induction base for at most six coding nodes with arbitrary forwarding nodes, following [Yin et al., Corollaries 2 and 4](https://doi.org/10.1109/TIT.2017.2771738).
- [`PaperTools.Positive.LangbergEffros`](lean/PositiveContraction.lean) expresses one direction of [Langberg and Effros, Corollary 2](https://doi.org/10.1109/ISIT45174.2021.9518243) in the paper's protocol model. At fixed strictly positive capacities, rates achievable with vanishing average error belong to the zero-error capacity region. In Theorem 11, Lean adds a positive slack to each link budget and then lets the extra cost tend to zero. This is the meaning of `positive` in the theorem name.
- [`Classification 7 sevenList` and `Classification 8 eightList`](lean/Metrics/PathLiftCone.lean) state that relabelings of the listed representatives generate the two semimetric cones by nonnegative linear combinations. See [Deza, Deza and Fukuda](https://doi.org/10.1007/3-540-61576-8_78), [Deza et al.](https://doi.org/10.1007/978-3-540-44400-8_12) and [Deza and Dutour Sikirić](https://doi.org/10.1016/j.jsc.2016.01.009). The [independent geometry check](scripts/geometry.py) verifies extremality, distinctness up to relabeling and the orbit totals.

These parameters appear in the statement of the theorem. Lean's `#print axioms` reports a different dependency list, namely the logical axioms used in the proof. The [final report](reports/AllSites.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.

## Compare a local Lean run with the recorded results

```sh
cmp build/complete/cases.txt reports/cases.txt
cmp build/complete/results.tsv reports/results.tsv
cmp build/complete/AllSites.log reports/AllSites.txt
cmp build/Gamma33.txt reports/Gamma33.txt
```

The [manifest](reports/results.tsv) gives the representative numbers and SHA-256 hashes of each generated Lean file and its log. The [verification log](reports/replay.txt) includes the rejection tests. One test changes a conditional mutual information coefficient in a copy of eight-node case 684 and requires the Lean kernel to reject the proof.

## The Γ₃,₃ cost bound (Theorem 14 and Appendix D)

To check Theorem 14 on its own, run the following command from the repository root.

```sh
python3 verify.py --prepare --stage gamma33
```

The [theorem and axiom report](reports/Gamma33.txt) lists two conclusions. For any independent demands and any finite zero-error protocol, [`cost_lower_bound`](gamma33/lean/Gamma/Cost.lean) proves

$$
\sum_e H(T_e^{\mathrm{old}}) \ge \sum_i d_{\Gamma_{3,3}}(s_i,t_i) H(M_i).
$$

Here $T_e^{\mathrm{old}}$ is the transcript of all transmissions in both directions on edge $e$ in the original protocol. Each undirected edge contributes one joint entropy. The corollary `cost_24` allows sessions in either direction on the six maximal pairs. When total source entropy is six, the cost is at least 24, even if the individual entropies differ.

The [metric proof](gamma33/lean/Gamma/Metric.lean) checks the 16 vertices, 27 unit-price edges and six maximal pairs at distance four. The [reduction](gamma33/lean/Gamma/Joint.lean) passes to normalized protocols. [Symmetrization](gamma33/lean/Gamma/Symmetry.lean) sums over relabeled protocols, each with the same difference between the cost and the claimed bound. The [conditional independence step](gamma33/lean/Gamma/Rectangle.lean) follows from source independence and causality.

The [expander](gamma33/expand.py) produces 3,197 instructions. The Lean kernel checks cuts, permutations, [the derivation of each constraint](gamma33/lean/Gamma/Certificate.lean) and [the integer sum after clearing denominators](gamma33/lean/Gamma/Sum.lean). The proof does not assume the correctness of the expander. The check ends with `PASS PaperTools.Net.Gamma.cost_lower_bound`.

### Independent Python check

For Theorem 14, the [checker](gamma33/verify_pair22_end_to_end.py) reads the [exact rational certificate](gamma33/pair22_cost24_exact_certificate.json) and reconstructs the graph, its 72 symmetries, the recovery relations and the inequalities used in the sum. To run just this check, use the Python standard library with assertions enabled from the repository root.

```sh
python3 gamma33/verify_pair22_end_to_end.py
```

The checker verifies 2,196 entropy coordinates and four directed transcript coordinates using exact fractions. With total source entropy normalized to six, it certifies **$18(a+b)+9(c+d)\ge 24$**. The variables `b0`, `b1`, `b2`, `b3` in the output correspond to $a,b,c,d$ in Appendix D. This certificate is separate from the 2,323 Lean-checked certificates in Table I.

The [contraction example checker](scripts/check_contraction.py) verifies all 12 ordered pairs on each of the four-node path and the diamond. Run it with `python3 scripts/check_contraction.py`. Both independent checks work without Lean.

## License and copyright

The code in this repository, including the Lean proofs and Python verification scripts, is available under the [MIT License](LICENSE).

Sirui Liu, Zongpeng Li, and Baochun Li retain [copyright in the paper](paper/NOTICE.md). The MIT License does not apply to the paper.
