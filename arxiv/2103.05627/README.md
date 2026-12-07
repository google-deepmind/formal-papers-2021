# Survival functions versus conditional aggregation-based survival functions on discrete space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Survival functions versus conditional aggregation-based survival functions on discrete space*
- **Author(s)**: Stanislav Basarik, Jana Borzová, Lenka Halčinová
- **Copyright**: Copyright © 2021 Stanislav Basarik, Jana Borzová, Lenka Halčinová (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05627v2 (`arXiv:2103.05627v2`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, construction, lemma, proposition, theorem, corollary, remark, and concrete example in `main_rev_clear.tex` (`arXiv:2103.05627v2`, Sections 1–4 and Appendix).

Shared discrete nonadditive measure theory (`PaperLib.MeasureTheory.MonotoneMeasure`, survival functions, essential supremum, order statistics, and Choquet/Shilkret/Sugeno integrals) is developed in `PaperLib.MeasureTheory.Capacity.Nonadditive.Basic` and `PaperLib.MeasureTheory.Capacity.Nonadditive.Integrals`. All paper-specific definitions, theorems, and examples live strictly inside `namespace Papers.arxiv_2103_05627`.

## Section-to-Module Map

| Paper section / items | Lean module | Key declarations |
| --- | --- | --- |
| Preliminaries (monotone measures, survival functions, discrete integrals) | `PaperLib.MeasureTheory.Capacity.Nonadditive.Basic`, `PaperLib.MeasureTheory.Capacity.Nonadditive.Integrals` | `PaperLib.MeasureTheory.MonotoneMeasure`, `MonotoneMeasure.survivalFun`, `MonotoneMeasure.essSup`, `choquetIntegral`, `shilkretIntegral`, `sugenoIntegral`, `PaperLib.MeasureTheory.ordStat`, `PaperLib.MeasureTheory.upperTailSet` |
| Section 2 (Definitions 2.1 & 2.3, FCAs, set-monotonicity, size operators) & Section 4 disjunctiveness | `Papers.arxiv_2103_05627.Defs` | `IsCondAggregationOp`, `IsDisjunctiveOn`, `IsSizeOp`, `CondAggregationFamily`, `CondAggregationFamily.IsSetMonotone`, `CondAggregationFamily.genSurvivalFun` |
| Section 2 (Example 2.2 i–iii): Maximum, essential supremum, Choquet, Shilkret, Sugeno, and weighted-maximum FCAs | `Papers.arxiv_2103_05627.AggregationFamilies` | `CondAggregationFamily.max`, `essSup`, `choquet`, `shilkret`, `sugeno`, `weightedMax`, `genSurvivalFun_max`, `genSurvivalFun_essSup_self` |
| Section 1 (Table 1) & Section 2 (Example 2.2 iv–v): Power-mean, sum, size-based, and hybrid FCAs | `Papers.arxiv_2103_05627.MeanAndSizeFamilies` | `CondAggregationFamily.pMean`, `pMean_one_op_of_nonempty`, `sum`, `size`, `hybridMaxSum`, `genSurvivalFun_sum_weakest`, `tableZeroMeasure_survivalFun_five_halves` |
| Section 3: Jump index set $\Psi_{\mathbf{x}}$ and step-function properties (Proposition 3.1, Proposition 3.2 i) | `Papers.arxiv_2103_05627.JumpSystems` | `psiSet`, `permPsiSet`, `permPsiSet_eq_of_monotone`, `exists_mem_psiSet_erase_zero_ordStat_eq`, `ordStat_min'_psiSet_eq_zero`, `biUnion_psiSet_ordInterval`, `survivalFun_eq_sum_psiSet` |
| Section 3: Reduced jump set $\Psi^*_{\mathbf{x}}$, block endpoints, and comparison predicates (Proposition 3.13, Proposition 3.14 i) | `Papers.arxiv_2103_05627.ReducedJumpSystems` | `psiStarSet`, `psiBlockStart`, `psiBlockEnd`, `psiStarInterval`, `psiSet_eq_psiStarSet_of_isStrictlyMonotoneOn`, `survivalFun_eq_sum_psiStarSet`, `condC1`, `condC2`, `condC3`, `condC4`, `permCondC1Tilde`, `permCondC2Tilde`, `permCondC3Tilde`, `condC1Star`, `condC2Star`, `condC3Star`, `condC4Star` |
| Section 3 & Appendix Table 2: Pointwise comparison via `(C1)`–`(C4)` and `(\widetilde{C}1)`–`(\widetilde{C}3)`, boundary remark counterexamples & repair (Proposition 3.2 ii, Example 3.4, Remark 3.5, Proposition 3.6, Corollary 3.7, Example 3.8, Example 3.9, Proposition 3.10, Corollary 3.11, Remark 3.12) | `Papers.arxiv_2103_05627.PointwiseComparison` | `genSurvivalFun_maxOn_eq_survivalFun`, `survivalFun_eq_sInf_psiSet`, `condC2_at_top`, `condC1_at_min_psiSet_of_pos`, `not_condC1_at_min_psiSet_trivial`, `condC2_iff_survivalFun_le_genSurvivalFun`, `condC3_iff_genSurvivalFun_le_survivalFun`, `condC2_and_condC4_iff_genSurvivalFun_eq_survivalFun`, `genSurvivalFun_eq_survivalFun_of_condC1Tilde_of_condC2Tilde`, `permCondC2Tilde_and_permCondC3Tilde_iff_genSurvivalFun_eq_survivalFun`, `not_exists_unreduced_condC4_maxOn_pair_ones` |
| Section 3 & Appendix: Reduced equivalences for `(C1*)`–`(C4*)` and exact coincidence (Proposition 3.14 ii, Proposition 3.15, Theorem 3.17, Corollary 3.18, Corollary 5.2) | `Papers.arxiv_2103_05627.ReducedComparison` | `survivalFun_eq_sInf_compl_psiStarSet`, `genSurvivalFun_maxOn_eq_survivalFun_of_psiStarSet`, `condC1Star_and_condC2Star_iff_genSurvivalFun_eq_survivalFun`, `condC1_and_condC2_iff_genSurvivalFun_eq_survivalFun_of_isStrictlyMonotoneOn`, `tfae_condC1Star_condC3Star_condC4Star_of_condC2Star`, `exists_condC4Star_and_not_condC1Star` |
| Section 4 & Appendix: Full equivalence chain, fixed-vector characterization, set-monotone collapse, and global characterization of $\mathcal{A}^{\max}$ (Corollary 5.1, Theorem 4.2, Lemma 4.5, Theorem 4.6, Theorem 4.7) | `Papers.arxiv_2103_05627.Characterization` | `tfae_survivalFun_coincidence_conditions`, `rankTailMeasure`, `IsMaxOnJumpChain`, `tfae_characterization`, `op_eq_setMax_of_isSetMonotone`, `forall_genSurvivalFun_eq_survivalFun_iff_of_isSetMonotone`, `eq_max_iff_forall_genSurvivalFun_eq_survivalFun` |
| Section 4: Measure-sensitivity and weighted-maximum examples (Example 4.1, Example 4.4 and follow-up vector) | `Papers.arxiv_2103_05627.CharacterizationExamples` | `example41MeasureMu`, `example41MeasureNu`, `example41_mu_coincide`, `example41_nu_not_coincide`, `example44Family`, `isMaxOnJumpChain_example44`, `example44_coincide`, `example44_ne_max`, `example44_fail_vec_ne`, `example44_fail_vec_not_forall_coincide` |
| Umbrella export | `Papers.arxiv_2103_05627` | Re-exports all paper modules above |

## Formalization Notes

One minor repairable source inaccuracy in `main_rev_clear.tex:478` (`arXiv:2103.05627v2`) — claiming that `(C1)` holds trivially at $k = \min \Psi_{\mathbf{x}}$ with $G_{\min \Psi_{\mathbf{x}}} = \emptyset$, which fails when $\mathbf{x}$ has a zero coordinate ($\min \Psi_{\mathbf{x}} > 0$) and holds sharply when `∀ i, 0 < x i` — is refuted by explicit counterexamples (`not_condC1_at_min_psiSet_empty_witness`, `not_condC1_at_min_psiSet_trivial`) and repaired (`condC1_at_min_psiSet_of_pos`) with zero impact on downstream theorems.

Source: Stanislav Basarik, Jana Borzová, Lenka Halčinová, *"Survival functions versus conditional aggregation-based survival functions on discrete space"*, `arXiv:2103.05627v2` (`main_rev_clear.tex`).

### Note 1: Clarified Boundary Hypothesis on (C1) at $k = \min \Psi_{\mathbf{x}}$ (`main_rev_clear.tex:478`, `arXiv:2103.05627v2`)

- **Compiled source claim (`main_rev_clear.tex:478`):**
  > *"Let us remark that for $k=n$ (C2) holds trivially. Also, for $k=\min\Psi_{\mathbf{x}}$ (C1) holds trivially with $G_{\min\Psi_{\mathbf{x}}}=\emptyset$."*
- **Issue:** While the first statement ($k = n$ in `(C2)`) holds unconditionally (`Papers.arxiv_2103_05627.condC2_at_top`), the second statement is false under the standing hypotheses of Section 2 ($\mathbf{x} \in [0, \infty)^{[n]}$, $\mu \in \mathbf{M}$) whenever $\mathbf{x}$ has at least one zero coordinate. In that case, $x_{(\min \Psi_{\mathbf{x}})} = 0$ (Proposition 3.1 iii)), while $\min \Psi_{\mathbf{x}} \ge 1 > 0$, so $E_{(\min \Psi_{\mathbf{x}} + 1)}$ is a proper subset of $[n]$. Consequently, $\mu(\emptyset^c) = \mu([n])$ need not equal $\mu(E_{(\min \Psi_{\mathbf{x}} + 1)})$ (for instance, on $[2]$ with $\mathbf{x} = (0, 1)$ and normalized strictly monotone measure `MonotoneMeasure.normalizedBinary 2`, $\mu(\emptyset^c) = 1 \neq \mu(\{2\}) = 2/3$), and an arbitrary FCA $\mathscr{A}$ (such as $\mathcal{A}^{\max, \{\emptyset, [2]\}}$) need not admit any witness $G \in \mathcal{E}$ for `(C1)` at $k = \min \Psi_{\mathbf{x}}$.
- **Formalized counterexamples and sharp repair (`Papers/arxiv-2103.05627/PointwiseComparison.lean`):**
  - `Papers.arxiv_2103_05627.not_condC1_at_min_psiSet_empty_witness`: proves $\mu(\emptyset^c) \neq \mu(E_{(\min \Psi_{\mathbf{x}} + 1)})$ on `Fin 2` for $\mathbf{x} = (0, 1)$ and `MonotoneMeasure.normalizedBinary 2`.
  - `Papers.arxiv_2103_05627.not_condC1_at_min_psiSet_trivial`: proves that `(C1)` fails at $k = \min \Psi_{\mathbf{x}}$ on `Fin 2` for $\mathbf{x} = (0, 1)$, `MonotoneMeasure.normalizedBinary 2`, and `CondAggregationFamily.maxOn {∅, Set.univ}`.
  - `Papers.arxiv_2103_05627.condC1_at_min_psiSet_empty_iff`: proves that $G = \emptyset$ witnesses `(C1)` at $k = \min \Psi_{\mathbf{x}}$ if and only if $\mu([n]) = \mu(E_{(\min \Psi_{\mathbf{x}} + 1)})$.
  - `Papers.arxiv_2103_05627.condC1_at_min_psiSet_of_pos`: sharp repair showing that the remark holds unconditionally for every FCA $\mathscr{A}$ and monotone measure $\mu$ whenever $\mathbf{x}$ has strictly positive coordinates (`∀ i, 0 < x i`, equivalently $\min \Psi_{\mathbf{x}} = 0$).
- **Downstream impact:** None. All downstream theorems and corollaries in Sections 3–4 and the Appendix hold unconditionally without relying on this remark and are formalized in full.
