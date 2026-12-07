# A $D$-Competitive Algorithm for the Multilevel Aggregation Problem with Deadlines (`arXiv:2108.04422`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A $D$-competitive algorithm for the Multilevel Aggregation Problem with Deadlines*
- **Author(s)**: Jeremy McMahan
- **Copyright**: Copyright © 2021 Jeremy McMahan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04422 (`arXiv:2108.04422v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all algorithms, structural lemmas, and competitive-ratio theorems of Jeremy
McMahan's paper on the **Multilevel Aggregation Problem with Deadlines (MLAPD)** (`arXiv:2108.04422`):

1. **Section 3.1 (Increasing & $L$-Increasing Trees)**: the `Noadd` algorithm is $D$-competitive on
   increasing trees of depth $D$ (Theorem 3.1) and $\frac{L}{L-1}$-competitive on $L$-increasing
   trees for $L > 1$ (Corollary 3.1.1).
2. **Section 3.2 & Appendix A (Paths)**: Algorithm 1 (`Double`) is $(4 - 2^{1 - D/2})$-competitive
   and $(4 - 2^{-D})$-competitive (and strictly $< 4$-competitive) on rooted path trees of depth $D$
   (Theorem 3.2, Appendix A improved bound, and Corollary 3.3.1).
3. **Section 4 (General Trees)**: Algorithms 2–4 (`Initialization`, `Waterfall`, and `v-fall`) form
   a $D$-competitive online algorithm on every finite node-weighted rooted tree of depth $D$
   (Theorem 4.1).

Every theorem is proved against **all** feasible schedules `opt` (in particular, against every
optimal schedule), without assuming deadline alignment of `opt`.

## Upstream Dependencies

- **`PaperLib.Combinatorics.SimpleGraph.RootedTree`**: canonical rooted tree API
  (`SimpleGraph.IsTree.IsAncestor`, `IsChild`, `treeParent`, `ancestorFinset`, `card_ancestorFinset`,
  `vertexLength`, `uniquePath`).
- **`Mathlib.Combinatorics.SimpleGraph.Hasse`** & **`Mathlib.Combinatorics.SimpleGraph.Acyclic`**:
  `SimpleGraph.pathGraph` and `SimpleGraph.isTree_iff_connected_and_card`.

## Module Layout

| Module | Contents |
|---|---|
| `Papers/arxiv_2108_04422/Defs.lean` | `WeightedRootedTree`, `Request`, `Service`, `Schedule`, `MLAPDInstance`, `sortedReqs`, active requests `T_v^t`, `nodeDeadline`, `nos`, `pos`, `IsLate`, `IsCriticallyOverdue` (Section 2). |
| `Papers/arxiv_2108_04422/IncreasingTrees.lean` | `WeightedRootedTree.IsIncreasing`, `WeightedRootedTree.IsLIncreasing`, `noaddSchedule`, Theorem 3.1, Corollary 3.1.1, and depth-3 witness. |
| `Papers/arxiv_2108_04422/PathsDefs.lean` | `WeightedRootedTree.IsRootedPath`, `WeightedRootedTree.isRootedPath_iff_iso_pathGraph`, Algorithm 1 (`Double`), feasibility, and execution trace. |
| `Papers/arxiv_2108_04422/Paths.lean` | Repaired Lemma 3.3, counterexample to literal Lemma 3.3, Appendix A improved bound, Theorem 3.2, and Corollary 3.3.1. |
| `Papers/arxiv_2108_04422/WaterfallDefs.lean` | Algorithms 2–4 (`waterfallInitPrice`, `vfall`, `waterfallService`, `waterfallRun`, `waterfallSchedule`), loop invariants, and feasibility. |
| `Papers/arxiv_2108_04422/WaterfallInv.lean` | `WaterfallPair`, `waterfallDirectInv`, `waterfallTotalInv` ($I_p(q)$), `waterfallTotalInvestedIn` ($I(q)$), `waterfallTotalInvestmentMade` ($IM(p)$), and stopped charging weights `waterfallStoppedLateInv`, `waterfallStoppedEarlyInv`. |
| `Papers/arxiv_2108_04422/WaterfallAnalysis.lean` | Phase monotonicity, Lemmas 4.2–4.5, repaired Lemma 4.6, Lemma 4.7, and Theorem 4.1 (`waterfall_isCompetitive`). |
| `Papers/arxiv_2108_04422/WaterfallWitness.lean` | Counterexample to literal Lemma 4.6 (`lemma_construction_counterexample`) and branching-tree non-vacuity witness (`waterfall_nonvacuity_witness`). |
| `Papers/arxiv_2108_04422.lean` | Umbrella module re-exporting all submodules. |

## Main Results

All declarations live in `namespace Papers.arxiv_2108_04422`:

| Paper Reference (`main.tex`) | Lean Declaration |
|---|---|
| Theorem 3.1 (`main.tex:121-123`) | `noadd_isCompetitive_increasing` |
| Corollary 3.1.1 (`main.tex:134-136`) | `noadd_isCompetitive_lIncreasing` |
| Algorithm 1 (`Double`, `main.tex:154-168`) | `doubleSchedule`, `doubleSchedule_isFeasible` |
| Lemma 3.3 (`main.tex:195-198`, sharp repairs) | `double_small_services_sum_lt_of_larger`, `double_small_services_sum_lt` |
| Appendix A Improved Bound (`main.tex:199, 535-540`) | `double_isCompetitive_improved` ($4 - 2^{1 - D/2}$) |
| Theorem 3.2 (`main.tex:170-172`) | `double_isCompetitive` ($4 - 2^{-D}$) |
| Corollary 3.3.1 (`main.tex:201-204`) | `double_competitive_ratio_lt_four` |
| Algorithms 2–4 (`Waterfall`, `main.tex:249-305`) | `waterfallInitPrice`, `vfall`, `waterfallService`, `waterfallSchedule`, `waterfallSchedule_isFeasible` |
| Lemma 4.2 (`main.tex:329-331`) | `waterfall_isLate_of_mem_path_earliest`, `waterfall_isCriticallyOverdue_of_early_mem_vfall` |
| Lemma 4.3 (`main.tex:347-349`) | `waterfall_directInvOut_le`, `waterfall_directInvOut_lt_imp_all_satisfied`, `waterfall_directInvIn_le`, `waterfall_directInvIn_lt_iff` |
| Lemma 4.4 (`main.tex:367-369`) | `waterfall_totalInvestedIn_le` |
| Lemma 4.5 (`main.tex:390-392`) | `waterfall_totalInvestmentMade_le` |
| Lemma 4.6 (`main.tex:417-419`, sharp repair) | `waterfall_exists_criticallyOverdue_charge` |
| Lemma 4.7 (`main.tex:444-446`) | `waterfall_charging_covers_service` |
| Theorem 4.1 (`main.tex:308-310`) | `waterfall_isCompetitive` |

## Formalization Notes

All headline results of `arXiv:2108.04422` (Theorem 3.1, Corollary 3.1.1, Theorem 3.2, the improved
Appendix A bound $4 - 2^{1 - D/2}$, Corollary 3.3.1, and Theorem 4.1) hold unconditionally as
stated. During formalization we noted three subtle points in intermediate definitions and lemmas,
all cleanly resolved without affecting any headline theorem:

1. **Lemma 3.3 (`lemma: doubling`, `main.tex:195-198`, proof `main.tex:516-532`)**:
   In the proof at `main.tex:523`, the final inequality $c(P_{\rho_k}) \le \frac{1}{2} c(O)$ assumes
   that a request $\gamma$ at the furthest node of $O$ remains active when `Double` builds $S_k$.
   However, an earlier service of `Double` may already have satisfied $\gamma$, in which case $S_k$
   can have cost arbitrarily close to $c(O)$ and two smaller services charged to $O$ can sum to more
   than $(2 - 2^{-k}) c(O)$.
   - **Verified counterexample**: `Papers.arxiv_2108_04422.lemma_doubling_counterexample` constructs
     a 4-node rooted path with costs $(49, 49, 1, 1)$ and 5 requests where a unique deadline-aligned
     optimal schedule contains $O = (\{0,1,2,3\}, 4)$ of cost $100$ satisfying $\rho_1, \rho_2$, yet
     the triggered `Double` services $S_1 = (\{0,1\}, 4)$ ($c = 98$) and $S_2 = (\{0,1,2\}, 8)$
     ($c = 99$) satisfy $c(S_1) + c(S_2) = 197 \ge 175 = (2 - 2^{-2}) c(O)$.
   - **Sharp repair**: If a larger service $S_{\mathrm{big}}$ ($c(S_{\mathrm{big}}) \ge c(O)$) is
     also charged to $O$, its trigger $\rho_{\mathrm{big}}$ arrives by $t_O$ and has deadline
     strictly after $\rho_k$, restoring $2 c(P_{\rho_k}) < c(P_{\rho_{\mathrm{big}}}) \le c(O)$
     and yielding the bound $\sum_{i=1}^k c(S_i) < (2 - 2^{-k}) c(O)$
     (`double_small_services_sum_lt_of_larger`). Unconditionally (when no larger service is charged
     to $O$), the doubling recurrence yields $\sum_{i=1}^k c(S_i) < (3 - 2^{2-k}) c(O) < 3 c(O)$
     (`double_small_services_sum_lt`), which is already below $(4 - 2^{1 - D/2}) c(O)$ for every
     $D \ge 2$ (and $S_{\mathrm{small}} = \emptyset$ when $D = 1$). Both Theorem 3.2
     (`double_isCompetitive`) and the Appendix A bound (`double_isCompetitive_improved`) follow
     unconditionally.

2. **Same-service overflow target and Lemma 4.6 (`lemma: construction`, `main.tex:345, 361, 417-438`)**:
   - At `main.tex:345`, an overflow node $w$ of a $v$-fall $F_v^t$ is described as receiving its
     investment at the next time *after* $t$ that $w$ is included; however, a descendant $u \in F_v^t$
     dequeued later during the *same* service $(S, t)$ can accept $w$ into $S$ at time $t$ itself.
     Directing the overflow investment of $(v, t)$ to the next inclusion of $w$ (either later within
     the same service $(S, t)$ or in the earliest subsequent service $(S', t')$ with $t' > t$)
     preserves exact price conservation in Lemma 4.3 (`waterfall_directInvIn_le`,
     `waterfall_directInvIn_lt_iff`).
   - Because $F_v^t$ can both accept a node $x$ and overflow onto a descendant $y$ of $x$ that $F_x^t$
     subsequently accepts, multiple paths in the investment DAG can connect $(v, t)$ to $(y, t)$.
     Under the canonical path-sum investment $I_p(q)$ satisfying the recursive identities of
     `main.tex:361, 363, 388`, taking $U_v^t = \bigcup_i U_{w_i}^{t_i}$ at `main.tex:430-435` can
     double-count shared critically overdue descendants, so exact subset-sum equality
     $I_v^t(U_v^t) = c(v)$ does not hold in general.
   - **Verified counterexample**: `Papers.arxiv_2108_04422.lemma_construction_counterexample`
     exhibits a 4-node depth-3 branching tree (`r(10), x(7), y(5), z(100)`) with 4 requests and
     globally optimal schedule $[(\{r,x,y,z\}, 1)]$ ($c = 122$) where $(r, 1)$ is late in service 0
     ($(\{r,x,y\}, 1)$), its only critically overdue descendants with positive path-sum investment
     are $(x, 1)$ ($I_{(r,1)}(x,1) = 7$) and $(y, 1)$ ($I_{(r,1)}(y,1) = 3 + \frac{7}{7} \cdot 2 = 5$),
     and the possible subset sums $\{0, 5, 7, 12\}$ never equal $c(r) = 10$.
   - **Sharp repair**: Defining stopped late and early investment weights `waterfallStoppedLateInv`
     ($J_{\mathrm{late}}(p, q)$) and `waterfallStoppedEarlyInv` ($J_{\mathrm{early}}(q, e)$) that
     stop upon reaching any critically overdue pair satisfies $0 \le J_{\mathrm{late}}(p, q) \le
     I_p(q)$, $0 \le J_{\mathrm{early}}(q, e) \le I_q(e)$, $\sum_{q \in U_p} J_{\mathrm{late}}(p, q)
     = c(p)$ (hence $\sum_{q \in U_p} I_p(q) \ge c(p)$, `waterfall_exists_criticallyOverdue_charge`),
     and $\sum_q J_{\mathrm{early}}(q, e) = c(e)$ (`waterfall_charging_covers_service`), completing
     the exact $D$-competitiveness proof of Theorem 4.1 (`waterfall_isCompetitive`).

3. **Critically overdue phrasing (`main.tex:111` vs. `main.tex:325`)**:
   The informal preliminary mention at `main.tex:111` omits the condition "at which $v$ is late" on
   the later service at $t' \in (t, \mathrm{nos}_v^t)$, whereas the formal phase definition at
   `main.tex:325` includes it and is the definition used throughout Section 4; `IsCriticallyOverdue`
   in `Defs.lean` follows `main.tex:325`.
