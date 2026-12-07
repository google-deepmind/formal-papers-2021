# Formalization of *On percolation in a generalized backbend process* (`arXiv:2108.10025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On percolation in a generalized backbend process*
- **Author(s)**: Pinaki Mandal, Souvik Roy
- **Copyright**: Copyright © 2021 Pinaki Mandal, Souvik Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10025 (`arXiv:2108.10025v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"* (`arXiv:2108.10025v1`, English LaTeX source `percolation_generalized_backbend.tex`) in Lean 4 (`v4.36.0`, `module` system), strictly inside `namespace Papers.arxiv_2108_10025` and built on canonical shared objects from `Mathlib`, `TauCeti`, and `PaperLib` (`intLatticeGraph`, `bondMeasure`, `bondOpenGraph`, `bernoulliHomMeasure`, `bernoulliProdMeasure`, Harris–FKG correlation inequalities, oriented-contour Peierls bounds, disjoint-block independence, cylinder approximation, and zero–one tail laws).

All theorems compile with zero `sorry`s and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero `RH`/`GRH` axioms. Notice two structural notes:
- Source conventions write $\mathbb{N} = \{1, 2, \dots\}$ (`0 < k`, `1 ≤ l`) and $\mathbb{Z}_+ = \{0, 1, \dots\}$ (`ℕ` in Lean).
- In **Examples 3.1 and 3.2**, the paper invokes the three-dimensional slab vs. oriented half-space critical probability separation $p_c(\mathbb{S}_3) < p^0_c(\mathbb{H})$ (citing classical percolation bounds). Here the structural upper bound $p^{\tilde{\beta}}_c(\mathbb{H}) \le p_c(\mathbb{S}_3)$ (`bccCritProb_ex31Seq_le_ordinaryCritProb_slab_three`) and the half-slab limit $p^{\tilde{\beta}}_c(\mathbb{Q}_l^2) \to p^0_c(\mathbb{H})$ (`tendsto_bccCritProb_ex31Seq_halfSlab_two`) are proved with no extra assumptions, while the strict-inequality and non-convergence deductions (`bccCritProb_ex31Seq_lt_orientedCritProb_of_sep`, `not_tendsto_bccCritProb_ex31Seq_halfSlab_two_of_sep`) take `hsep : bccOrdinaryCritProb 3 (bccSlab 3 3) < bccOrientedCritProb 3 (bccHalfSpace 3)` as an explicit hypothesis rather than axiomatizing it.
- Standing hypotheses (`2 ≤ d`, `3 ≤ d`, `2 ≤ e`, `IsKCyclic`, `HasStepBound`, `ConvergesFromBelowToKCyclic`, `IsKCyclicInLimitFromBelow`, and `ConvergesToKCyclic` without from-below convergence) are jointly instantiated by `nonvacuity_witness`.

## Formalization Notes

- **Claim A.5 ambient box and height-partition conditioning**: In the display statement of Claim A.5 in the source preprint, step-2 paths are confined to $B([-l^*, l^*]^{d-1} \times [0, s^*]) + \zeta$, whereas the local oriented-box shifts applied in the proof to vertices $y \in T^u + \zeta$ by $[-r^*, r^*]^{d-2} \times [-2r^*, 0]$ or $[-r^*, r^*]^{d-1}$ can exit $[-l^*, l^*]^{d-1} + \zeta$ near the lateral boundary. In `CouplingTransition.lean` (`claim_translation_prob_case1_fixed`, `claim_translation_prob_case1`), step-2 paths are confined to the uniform centered ambient box $B([-2l^*, 2l^*]^{d-2} \times [-l^*, 3l^*] \times [w_d, w_d + s^*])$, which covers both $\hat{S}_2$ and $\bar{S}_2$ and directly feeds the target cylinder of Lemma A.2. Reachability is simultaneously strengthened to strict-top backbend clusters (`bccStrictTopCluster`), and the step-1 conditioning is organized via a deterministic height-ascending first-match partition (`measureReal_gt_of_firstHeightPartition`). This adjustment preserves Lemma A.2 and all downstream results in full strength.
- **Coordinate-block ordering for $\alpha^*$ in Appendix A**: In the definitions of $\alpha^*$ for Cases 1 and 2 in Appendix A, the preprint writes $[0, 2r^*] \times [-r^*, r^*]^{d-2}$, whereas the subsequent coupling constructions (Claim A.4 and Lemma A.7) apply the lateral shift in the penultimate coordinate $d - 1$ (0-based index $d - 2$ in Lean). The formalization (`case1Alpha` and `case2Alpha` in `CouplingTransitionBase.lean`) consistently uses the block ordering $[-r^*, r^*]^{d-2} \times [0, 2r^*]$ to match the coupling geometry.
- **Explicit $k$-cyclic step-bound convention on Claim 3.1**: In Section 3.2, Claim 3.1 is stated inside the proof of Theorem 3.3 and inherits its standing assumptions that $\beta$ is $k$-cyclic and satisfies $\beta_{i+1} \le \beta_i + 1$ for $i \in \{0, \dots, k - 1\}$ (with cyclic wrap-around $\beta_0 \le \beta_{k-1} + 1$). In `CriticalPercolation.lean`, `bccTheta_halfSpace_pos_of_fullSpace_pos` states these hypotheses (`IsKCyclic k β` and `HasStepBound k β`) explicitly and proves the implication for all $d \ge 1$.

## Module Architecture

| Module | Contents |
| --- | --- |
| `Defs.lean` | $d$-dimensional BCC lattice $(\mathbb{V}, \mathbb{E})$, spatial symmetries, $L^\infty$ greedy packing, half-spaces, slabs, half-slabs, boxes, cylinder boxes, and boundary orthants. |
| `BackbendPaths.lean` | Self-avoiding BCC paths, record levels $h^i(\pi)$, bond configurations and shifts, $\beta$-backbend sequences/paths, $k$-cyclicity and convergence modes, path surgery, and strict-top backbend paths. |
| `Cluster.lean` | Open $\beta$-backbend clusters $C^\beta_{\widehat{\mathbb{V}}}(D)$, $\theta^\beta_{\widehat{\mathbb{V}}}(p)$, $p^\beta_c(\widehat{\mathbb{V}})$, Kőnig ray equivalence, and $p^\beta_c(\mathbb{H}) < 1$ (Remark 3.2). |
| `ClusterProps.lean` | Remark A.1 conditional probability inequality, edge-set measurability/independence, strict-top clusters, horizontal-shift 0–1 seed-box survival limit, and unified 1D cylinder cut extinction ($p < 1$). |
| `EnoughVerticesBase.lean` | FKG orthant splitting, stopping-time cut-extinction machinery, and Claim A.1 (`claim_survives_prob_zero_case1`). |
| `EnoughVertices.lean` | Claims A.2–A.3, edge-disjoint top lifts, and finite-box boundary vertex estimates Lemma A.1 (`lemma_enough_vertices_case1`) and Lemma A.6 (`lemma_enough_vertices_case2`). |
| `CouplingTransitionBase.lean` | Axis-aligned box geometry, penultimate reflection, edge-disjointness, local oriented coupling constants, and independent-trial / first-match partition lemmas. |
| `CouplingTransition.lean` | Claims A.4–A.5, Lemma A.2, Lemma A.7, and parametrized two-step slab transition Lemma A.3 (`transition_of_coupling_strictTop`, `transition_of_coupling`). |
| `HalfSlabBounds.lean` | Theorem 3.1, Corollary 3.1, Note 3.1, Example 3.1, Theorem 3.4, Corollary 3.2, Appendix B Claim B.1, Proposition 3.2, and Proposition 3.3 / Remark 3.1. |
| `SlabRenormalizationBase.lean` | Boxes $B_i^\pm$, wedges $\mathcal{R}^\pm(z)$, strips $\mathcal{S}^+(z)$, events $G_i^\pm(x)$, and iterated transition Lemma A.4 (`lemma_iteration_case1`, strict-top forms). |
| `SlabRenormalizationBlockBase.lean` | Macro-grid $\mathbb{N}^2 \to \mathbb{Q}_{2l^*}^2$, causal bounding regions, deterministic height-minimal anchor selector `seedSite`, `goodSite`, and wet-cluster ray extraction. |
| `SlabRenormalizationBlock.lean` | 16-color macro-lattice pigeonhole, monochrome strong induction, dual-contour Peierls union bound ($1/2$ lower bound), and positive half-slab survival (Lemma A.5). |
| `SlabRenormalization.lean` | **Proposition 3.1** (`prop_percolation_at_smaller_probability`) combining Cases 1 & 2, plus half-slab survival corollaries (`exists_halfSlab_two_theta_pos_lt`, `exists_bccCritProb_halfSlab_two_lt`). |
| `CriticalPercolation.lean` | Theorem 3.2, Claim 3.1, Theorem 3.3(i)–(ii), Theorem 3.5, Note 3.2, Example 3.2, and joint standing-hypothesis witness `nonvacuity_witness`. |

## Source Correspondence

| Source Item (`arXiv:2108.10025v1`) | Lean Declaration(s) | Module |
| --- | --- | --- |
| Section 2 (Model) | `bccSubgroup`, `BCCVertex`, `bccGraph`, `intLatticeTwoIsoBCC`, `bccTheta`, `bccCritProb`, `bccOrientedCritProb`, `bccOrdinaryCritProb` | `Defs.lean`, `Cluster.lean` |
| Definition 2.1 | `IsBackbendPathFromTo`, `IsOpenBackbendPathFromTo`, `bccBackbendCluster` | `BackbendPaths.lean`, `Cluster.lean` |
| Proposition 3.1 | `prop_percolation_at_smaller_probability` | `SlabRenormalization.lean` |
| Theorem 3.1 | `bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSpace` | `HalfSlabBounds.lean` |
| Corollary 3.1 | `bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSpace` | `HalfSlabBounds.lean` |
| Note 3.1 | `bccCritProb_le_of_convergesToKCyclic_halfSpace` | `HalfSlabBounds.lean` |
| Example 3.1 | `ex31Seq`, `convergesToKCyclic_ex31Seq`, `bccCritProb_ex31Seq_le_ordinaryCritProb_slab_three`, `bccCritProb_ex31Seq_lt_orientedCritProb_of_sep` | `HalfSlabBounds.lean` |
| Remark 3.1 & Proposition 3.3 | `bccCritProb_eq_of_convergesToKCyclic_two_dim` | `HalfSlabBounds.lean` |
| Theorem 3.2 | `bccTheta_critProb_halfSpace_eq_zero` | `CriticalPercolation.lean` |
| Remark 3.2 | `bccCritProb_halfSlab_two_one_lt_one`, `bccCritProb_halfSpace_lt_one` | `Cluster.lean` |
| Claim 3.1 | `bccTheta_halfSpace_pos_of_fullSpace_pos` | `CriticalPercolation.lean` |
| Theorem 3.3(i)–(ii) | `bccCritProb_eq_of_convergesFromBelowToKCyclic_full_halfSpace`, `bccTheta_critProb_fullSpace_eq_zero` | `CriticalPercolation.lean` |
| Theorem 3.4 | `bccTheta_pos_iff_of_convergesFromBelowToKCyclic_halfSlab` | `HalfSlabBounds.lean` |
| Corollary 3.2 | `bccCritProb_eq_of_convergesFromBelowToKCyclic_halfSlab` | `HalfSlabBounds.lean` |
| Theorem 3.5 | `tendsto_bccCritProb_halfSlab_halfSpace` | `CriticalPercolation.lean` |
| Note 3.2 | `tendsto_bccCritProb_halfSlab_two_of_convergesToKCyclic` | `CriticalPercolation.lean` |
| Proposition 3.2 & Appendix B | `bccCritProb_halfSlab_two_bounds`, `bccTheta_pos_halfSlab_two_mul_of_convergesToKCyclic` | `HalfSlabBounds.lean` |
| Example 3.2 | `tendsto_bccCritProb_ex31Seq_halfSlab_two`, `not_tendsto_bccCritProb_ex31Seq_halfSlab_two_of_sep` | `CriticalPercolation.lean` |
| Remark A.1 | `cond_real_union_lt`, `cond_real_union_gt`, `cond_real_union_eq` | `ClusterProps.lean` |
| Claim A.1 | `claim_survives_prob_zero_case1` | `EnoughVerticesBase.lean` |
| Claims A.2 & A.3 | `claim_enough_vertices_box_seq`, `claim_topOrthant_lift` | `EnoughVertices.lean` |
| Lemmas A.1 & A.6 | `lemma_enough_vertices_case1`, `lemma_enough_vertices_case2` | `EnoughVertices.lean` |
| Claims A.4 & A.5 | `claim_tau_le_sStar_prob`, `claim_translation_prob_case1_fixed`, `claim_translation_prob_case1` | `CouplingTransition.lean` |
| Lemmas A.2 & A.7 | `exists_delta_coupling_case1_strictTop`, `exists_delta_coupling_case1`, `exists_delta_coupling_case2_strictTop`, `exists_delta_coupling_case2` | `CouplingTransition.lean` |
| Lemma A.3 | `transition_of_coupling_strictTop`, `transition_of_coupling` | `CouplingTransition.lean` |
| Lemma A.4 | `lemma_iteration_case1`, `prob_bccGPlusStrictAbove_gt_of_coupling`, `prob_bccGMinusStrictAbove_gt_of_coupling` | `SlabRenormalizationBase.lean` |
| Lemma A.5 | `prob_goodSite_orientedInfEvent_ge_half`, `bccHalfSlab_two_survival_pos_of_coupling` | `SlabRenormalizationBlock.lean` |
| Claim B.1 | `bccHalfSlabBoundedHitEvent_subset_backbendCluster` | `HalfSlabBounds.lean` |
| Standing-hypothesis consistency | `nonvacuity_witness` | `CriticalPercolation.lean` |
