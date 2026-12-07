# Hardness of the Generalized Coloring Numbers

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hardness of the Generalized Coloring Numbers** by Michael Breen-McKay,
Brian Lavallee, and Blair D. Sullivan (`arXiv:2112.10562`,
[European Journal of Combinatorics (2025)](https://doi.org/10.1016/j.ejc.2023.103709)), verified
under standard Lean axioms with no external megatheorem axioms or unproved assumptions.

## Source & Attribution

- **Title**: *Hardness of the Generalized Coloring Numbers*
- **Author(s)**: Michael Breen-McKay, Brian Lavallee, Blair D. Sullivan
- **Copyright**: Copyright © 2021 Michael Breen-McKay, Brian Lavallee, Blair D. Sullivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10562 (`arXiv:2112.10562v3`); DOI: https://doi.org/10.1016/j.ejc.2023.103709
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

The entry point `Papers/arxiv_2112_10562.lean` re-exports five modules inside
`namespace Papers.arxiv_2112_10562`, built on canonical `Mathlib` simple graphs
(`SimpleGraph`), multi-tape Turing machine polynomial-time, `NP`, promise, and parameterized
complexity classes from `CslibFrontier` (`Cslib.Complexity`), and reusable `PaperLib` modules on
`para-NP`, exact $k$-SAT, `2C-3SAT`, prefix orders, and Dvořák's bounds:

- `Papers/arxiv_2112_10562/Preliminaries.lean` (**Section 2**):
  - Definition 2.1 (`IsPrefixOrder`, `IsLiteralPrefixOrder`, `IsOrdered`, `IsUnordered`,
    `isLiteralPrefixOrder_of_isPrefixOrder`).
  - Definition 2.2 (`IsQualifyingPath`, `IsWeakQualifyingPath`, `reachSet`, `weakReachSet`,
    `isWeakQualifyingPath_of_isQualifyingPath`, `exists_counterexample_qualifying_not_weak_literal`).
  - Figure 1 (`fig1Graph`, `fig1_reach_and_weakReach`).
  - Definition 2.3 (`orderedCol`, `orderedWcol`, `col`, `wcol`, `col_eq_sInf_orderedCol`,
    `wcol_eq_sInf_orderedWcol`, `col_one_eq_degeneracy`, `wcol_one_eq_degeneracy`).
  - Problems `ROrderable`, `WeakROrderable`, `minROrderability`, `minWeakROrderability` (with
    `rOrderable_mem_NP`, `weakROrderable_mem_NP`, `rOrderable_mem_ParaNP`,
    `weakROrderable_mem_ParaNP`), `ExactRSAT` (`exactRSAT_npComplete` for $r \ge 3$), and
    `TwoClause3SAT` / `AtMostThreeTwoClause3SAT` (`twoClausePaddingGadget`,
    `twoClause3SAT_npComplete`, `atMostThreeTwoClause3SAT_npComplete`).
- `Papers/arxiv_2112_10562/Weak2Hardness.lean` (**Section 3.1**):
  - Definition 3.1 (`Wcol2Vert`, `wcol2Graph`, `toWeak2Graph`, `computableInPolyTime_toWeak2Graph`,
    `wcol2GraphIso`, `toWeak2Graph_gap`).
  - Lemmas 3.2 and 3.3 (`sat_imp_wcol2_le_five`, `wcol2_le_five_imp_sat`, `wcol2_le_five_iff_sat`).
  - Theorem 3.4 (`weak2Orderable_slice_five_npComplete`, `weak2Orderable_paraNPHard`,
    `weak2Orderable_paraNPComplete`).
  - Corollary 3.5 (`gapMin_minWeak2Orderability_npHard`,
    `not_isStrictPolyTimeMinApprox_minWeak2Orderability`,
    `not_isPolyTimeMinApprox_minWeak2Orderability`).
  - Corollary 3.6 (`weak2Orderable_notMem_XP`, `weak2Orderable_mem_XP_iff_pEqNP`) and witness
    `wcol2_reduction_witnesses`.
- `Papers/arxiv_2112_10562/WeakHardness.lean` (**Section 3.2**):
  - Definition 3.7 (`WcolVert`, `wcolGraph`, `toWeakRGraph`, `computableInPolyTime_toWeakRGraph`,
    `wcolGraphIso`, `toWeakRGraph_gap`).
  - Lemmas 3.8 and 3.9 (`sat_imp_wcol_le`, `wcol_le_imp_sat`, `wcol_le_iff_sat` for $r \ge 3$).
  - Theorem 3.10 (`weakROrderable_slice_npComplete` for $r \ge 3$; `weakROrderable_paraNPHard`
    and `weakROrderable_paraNPComplete` for all $r \ge 2$).
  - Corollary 3.11 (`gapMin_minWeakROrderability_npHard`,
    `not_isStrictPolyTimeMinApprox_minWeakROrderability`,
    `not_isPolyTimeMinApprox_minWeakROrderability` for $r \ge 3$).
  - Corollary 3.12 (`weakROrderable_notMem_XP`, `weakROrderable_mem_XP_iff_pEqNP` for all
    $r \ge 2$) and witness `wcol_reduction_witnesses`.
- `Papers/arxiv_2112_10562/StrongHardness.lean` (**Section 3.3**):
  - Definition 3.13 (`ColVert`, `colGraph`, `toStrongRGraph`,
    `computableInPolyTime_toStrongRGraph`, `colGraphIso`, `toStrongRGraph_gap`).
  - Lemmas 3.14 and 3.15 (`sat_imp_col_le_six`, `col_le_six_imp_sat`, `col_le_six_iff_sat` for
    $r \ge 2$).
  - Theorem 3.16 (`rOrderable_slice_six_npComplete`, `rOrderable_paraNPHard`,
    `rOrderable_paraNPComplete` for all $r \ge 2$).
  - Corollary 3.17 (`gapMin_minROrderability_npHard`,
    `not_isStrictPolyTimeMinApprox_minROrderability`,
    `not_isPolyTimeMinApprox_minROrderability` for all $r \ge 2$).
  - Corollary 3.18 (`rOrderable_notMem_XP`, `rOrderable_mem_XP_iff_pEqNP` for all $r \ge 2$) and
    witness `col_reduction_witnesses`.
- `Papers/arxiv_2112_10562/Algorithm.lean` (**Section 4**):
  - Definition 4.1 (`backconnectivity`, `orderedAdm`, `adm`, `adm_eq_sInf_orderedAdm`,
    `orderedAdm_le_orderedCol`, `orderedCol_le_orderedWcol`, `adm_le_col_and_col_le_wcol`).
  - Lemma 4.2 (`dvorak_adm_col_wcol`, `dvorak_adm_col_wcol_all`,
    `exists_counterexample_lem_adm_col_k_eq_one`).
  - Definition 4.3 (`IsShortestQualifyingPath`, `est`, `reachDist`, `est_le_backconnectivity`).
  - Algorithm 1 (`BoundedColoringState`, `boundedColoringInit`, `boundedColoringStep`,
    `boundedColoringRun`, `boundedColoringOrder`, `boundedColoringOrder_lt_eq`,
    `boundedColoringOrder_est_le_adm`).
  - Lemmas 4.4, 4.5, Observation 4.6, and Lemma 4.7 (`exists_unordered_backconnectivity_le_adm`,
    `exists_counterexample_lem_bc_noninc_literal`, `sum_pow_reachSet_le`,
    `weakReachSet_eq_biUnion`, `ncard_weakReachSet_le`,
    `exists_counterexample_lem_wcol_bound_k_eq_one`).
  - Theorem 4.8 (`boundedColoring_correct`, `boundedColoring_correct_all`,
    `boundedColoring_approx_factors`) and witness `boundedColoring_witness`.

## Formalization Notes

1. **Prefix-order characterization (Definition 2.1, `sections/preliminaries.tex:7-28`;
   Definition 2.2, `sections/preliminaries.tex:40`; Lemma 4.4, `sections/algorithm.tex:67-69`,
   `arXiv:2112.10562`).** The four axioms itemized in Definition 2.1 (irreflexivity, asymmetry,
   transitivity, and downward totality, formalized as
   `Papers.arxiv_2112_10562.IsLiteralPrefixOrder`) also admit disjoint-chain strict partial
   orders that are not initial segments of a single total order. On the 3-vertex path $0 - 1 - 2$
   with sole comparison $1 <_\sigma 0$, the walk $(0, 1, 2)$ is $2$-qualifying but not weak
   $2$-qualifying (`Papers.arxiv_2112_10562.exists_counterexample_qualifying_not_weak_literal`);
   and on a 5-vertex tree $T$ with $\mathrm{adm}_1(T) = 1$ and downward-total strict partial order
   $1 <_\sigma 2$, $3 <_\sigma 4 <_\sigma 0$, every unordered vertex has $1$-backconnectivity
   $2 > 1$ (`Papers.arxiv_2112_10562.exists_counterexample_lem_bc_noninc_literal`). Strengthening
   Definition 2.1 to match the paper's prose characterization at `sections/preliminaries.tex:30`—a
   linearly ordered initial segment strictly preceding all unordered vertices
   (`Papers.arxiv_2112_10562.IsPrefixOrder`, satisfied by all total orders and every intermediate
   prefix constructed by Algorithm 1)—restores qualifying-path inclusion
   (`Papers.arxiv_2112_10562.isWeakQualifyingPath_of_isQualifyingPath`), the hierarchy
   $\mathrm{adm}_r(G_\sigma) \le \mathrm{col}_r(G_\sigma) \le \mathrm{wcol}_r(G_\sigma)$
   (`Papers.arxiv_2112_10562.orderedCol_le_orderedWcol`), and Lemma 4.4
   (`Papers.arxiv_2112_10562.exists_unordered_backconnectivity_le_adm`) without affecting any
   total-order statement or hardness theorem.
2. **Degenerate $k = 1$ boundary in Dvořák's closed-form bounds (Lemma 4.2,
   `sections/algorithm.tex:19-21`; Algorithm 1, `sections/algorithm.tex:42`; Lemma 4.7,
   `sections/algorithm.tex:127-130`; Theorem 4.8, `sections/algorithm.tex:151-153`,
   `arXiv:2112.10562`).** At $k = 1$ and any $r \ge 2$, the single-edge graph $K_2$ satisfies
   $\mathrm{adm}_r(K_2) = 1$ while $\mathrm{col}_r((K_2)_\sigma) = 1 > 0 = 1 \cdot (1 - 1)^{r - 1}$
   and the fraction $(k^{r+1} - 1)/(k - 1)$ has zero denominator
   (`Papers.arxiv_2112_10562.exists_counterexample_lem_adm_col_k_eq_one`); likewise, in
   Lemma 4.7 at $k = 1, r = 2$, $K_4$ satisfies $\sum_{v \in R_2(u)} (1 - 1)^{2 - d_v} = 0 \le 0$
   for all $u$ while $|W_2(0)| = 3 > 2 = \sum_{j=1}^2 1^j$
   (`Papers.arxiv_2112_10562.exists_counterexample_lem_wcol_bound_k_eq_one`). For all $k \ge 2$
   and $r \ge 1$, the stated closed-form bounds hold verbatim
   (`Papers.arxiv_2112_10562.dvorak_adm_col_wcol`,
   `Papers.arxiv_2112_10562.ncard_weakReachSet_le`,
   `Papers.arxiv_2112_10562.boundedColoring_correct`), and the companion theorems
   `Papers.arxiv_2112_10562.dvorak_adm_col_wcol_all` and
   `Papers.arxiv_2112_10562.boundedColoring_correct_all` cover every $k \in \mathbb{N}$
   (giving $\mathrm{col}_r(G_\sigma) \le 1$ and $\mathrm{wcol}_r(G_\sigma) \le r$ when $k = 1$, and
   $\mathrm{col}_r(G_\sigma) = \mathrm{wcol}_r(G_\sigma) = 0$ when $k = 0$). Lemma 4.5
   (`Papers.arxiv_2112_10562.sum_pow_reachSet_le`) and Observation 4.6
   (`Papers.arxiv_2112_10562.weakReachSet_eq_biUnion`) hold for all $k \in \mathbb{N}$ without
   restriction.
