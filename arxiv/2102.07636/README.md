# Formalized Haar Measure (`arXiv:2102.07636v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalized Haar Measure*
- **Author(s)**: Floris van Doorn
- **Copyright**: `\Copyright{Floris van Doorn}` (Copyright © 2021 Floris van Doorn)
- **Source**: https://arxiv.org/abs/2102.07636 (`arXiv:2102.07636v1`); arXiv cs.LO / math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Upstream Mathlib4 alignment (`haar.tex:161-168`, Sections 2–7)**: `arXiv:2102.07636v1` itself documents the measure theory, product measure, and Haar measure formalization that was incorporated into `mathlib` (`haar.tex:167`). Accordingly, the declarations across Sections 2–6 (including `chaar`, `haarOuterMeasure`, `haarMeasure`, `invMeasure`, and Theorems 2–3, 6–8, 12 and Lemmas 1, 4–5, 9–11) as well as `measurePi` and `lintegrateAway` in Section 7 (`haar.tex:1161-1170`) faithfully alias and delegate to the corresponding kernel-checked declarations in Mathlib4 under `namespace Papers.arxiv_2102_07636`. By contrast, `integrateAway` and its lemmas in Section 7 (`haar.tex:1180-1195`), which were described as an unmerged experiment at the time of writing (`haar.tex:1188-1189`), are implemented directly.
- **Section 7 abbreviated display snippets (`haar.tex:270, 434-435, 443, 1184-1195`)**: As noted at `haar.tex:270`, code snippets in the manuscript omit routine implicit arguments for readability. In Section 7 (`haar.tex:1184-1195`):
  - `Papers.arxiv_2102_07636.integrateAway_union` explicitly includes `[∀ i, SigmaFinite (μ i)]` and the slice Bochner-integrability hypothesis `hf` over `I ∪ J`. Theorem `Papers.arxiv_2102_07636.integrateAway_union_counterexample_without_integrable` witnesses on `Fin 2 → ℝ` with Lebesgue measure that `integrateAway_union` fails if `hf` is omitted.
  - `Papers.arxiv_2102_07636.integrateAway_empty` explicitly includes `[CompleteSpace E]`, matching Section 3's standing assumption (`haar.tex:434-435, 443`) that the target space $E$ is a Banach space (since Mathlib4 totalizes the Bochner integral to `0` on incomplete normed spaces).

## Mathematical Scope

This directory contains a formalization of `arXiv:2102.07636v1` in Lean 4, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in
`namespace Papers.arxiv_2102_07636` across the four concrete leaf modules
`Papers/arxiv_2102_07636/PreliminariesAndIntegration.lean`,
`Papers/arxiv_2102_07636/ProductMeasures.lean`, `Papers/arxiv_2102_07636/HaarExistence.lean`, and
`Papers/arxiv_2102_07636/HaarUniqueness.lean`.

The formalization covers all sections of the paper:

1. **Topological, Algebraic, and Measure-Theoretic Preliminaries (Sections 2–3)**:
   Hausdorff separation, filter compactness and its equivalence with finite open subcovers,
   locally compact spaces, second-countable topologies, Cauchy-filter completeness, topological
   groups, infinite series via directed finite partial sums, normed spaces over $\mathbb{R}$,
   $\sigma$-algebras, outer measures, trimmed measures, pushforward measures, simple functions,
   the lower Lebesgue integral and monotone convergence theorem, Borel $\sigma$-algebras,
   $\mu$-almost-everywhere equivalence classes $X \to_\mu E$, $L^1(X,\mu;E)$, the Bochner integral,
   and the dominated convergence theorem.
2. **Products of Measures, Tonelli's Theorem, and Fubini's Theorem (Section 4)**:
   $\sigma$-finite measures, measurability of pointwise suprema, infima, and limits of measurable
   sequences into $[0,\infty]$ and metric spaces (Lemma 1), measurability of slice measures
   $x \mapsto \nu(A_x)$, construction and coordinate-swap symmetry of the product measure
   $\mu \times \nu$ (Eq. (1)), Tonelli's theorem for the lower Lebesgue integral on product spaces
   (Theorem 2), and Fubini's theorem for the Bochner integral into Banach spaces (Theorem 3 and
   Eq. (2)), including measurability of slice integrals, the slice-integrability characterization,
   and iterated integral equalities.
3. **Existence and Properties of the Haar Measure (Section 5)**:
   Left-invariant and regular measures, the covering index $(K : V)$ (`index`) and weighted
   pre-Haar ratio $h_U(K) = (K : U)/(K_0 : U)$ (`prehaar`) with its algebraic and subadditivity
   properties (Lemma 4), compactness of the Tychonoff product space $\prod_K [0, (K : K_0)]$
   (`haarProduct`), nonemptiness of the intersection of neighborhood closures
   (`nonempty_Inter_cl_prehaar`), the compact content $h = \mathrm{chaar}\; K_0$ (Lemma 5),
   extension via inner content (`innerContent`) and outer measure (`haarOuterMeasure`) to the
   normalized left Haar measure `haarMeasure` (Theorem 6), positivity of nonzero left-invariant
   regular measures on nonempty open sets and nonzero nonnegative continuous functions (Theorem 7),
   and the involutive inversion map $\mu \mapsto \check{\mu}$ (`invMeasure`) yielding right Haar
   measures (Theorem 8).
4. **Uniqueness of the Haar Measure and Finitary Product Integrals (Sections 6–7)**:
   Coincidence of the product and Borel $\sigma$-algebras on $G \times G$ and $\sigma$-finiteness
   of regular measures on second-countable locally compact groups, measure preservation of
   $\mu \times \nu$ under $S(x,y) = (x,xy)$ (`shearS`) and $T(x,y) = (yx, x^{-1})$ (`shearT`)
   (Lemma 9), positivity and measurability of right translations $x \mapsto \mu(Ax)$ (Lemma 10),
   Halmos's integral reciprocity identity (Lemma 11), uniqueness of left-invariant regular and
   $\sigma$-finite measures up to a scalar multiple of the Haar measure (Theorem 12), finitary
   product measures (`measurePi`), marginal integration over a finite subset of coordinates
   (`lintegrateAway` and `integrateAway`) together with Fubini's theorem for disjoint coordinate
   unions (`lintegrateAway_union` and `integrateAway_union`, with `[∀ i, SigmaFinite (μ i)]`,
   slice Bochner-integrability `hf`, and `[CompleteSpace E]` in `integrateAway_empty` made
   explicit), and concrete intended-domain witnesses on `Circle` (`circle_haarMeasure_witness`)
   and the non-abelian group `Equiv.Perm (Fin 3)` (`permFin3_nonabelian_haar_witness`).

## Section-to-Module Mapping

| Paper Section / Result | Source Span | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 2 (Preliminaries) | `haar.tex:225-344` | `Papers/arxiv_2102_07636/PreliminariesAndIntegration.lean` | `t2_separation`, `isCompact_iff_filter`, `isCompact_iff_finite_subcover`, `exists_compact_nhds`, `exists_countable_basis`, `complete_cauchy`, `continuous_mul_pair`, `continuous_inv_map`, `hasSum_iff_tendsto`, `dist_eq_norm_sub`, `norm_smul_eq` |
| Section 3 (Measure Theory in mathlib) | `haar.tex:345-514` | `Papers/arxiv_2102_07636/PreliminariesAndIntegration.lean` | `measurable_iff_preimage`, `measure_iUnion_disjoint`, `measure_ext_of_measurableSet`, `pushforwardMeasure`, `simpleFunc_lintegral_eq_sum`, `lintegral_supr`, `aeEq_iff_measure_ne_zero`, `integrable_iff_aemeasurable_and_lintegral_lt_top`, `L1_norm_eq_lintegral`, `simpleFunc_integral_eq_sum`, `lintegral_ofReal_eq_ofReal_integral`, `nonIntegrable_lintegral_top_and_integral_zero`, `tendsto_integral_of_dominated_convergence` |
| Section 4, Lemma 1 (measurable sup, inf, and limits) | `haar.tex:544-574` | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `measurable_iSup_ennreal`, `measurable_iInf_ennreal`, `measurable_iSup_and_iInf_ennreal`, `measurable_of_tendsto_ennreal_nat`, `measurable_of_tendsto_metric_nat` |
| Section 4, Eq. (1) (product measure definition) | `haar.tex:575-616` | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `prodSliceLeft`, `prodSliceRight`, `measurable_measure_prod_mk_left`, `prod_apply_prodMk`, `prod_apply_sliceLeft`, `prod_rect_eq_mul`, `prod_sigmaFinite`, `map_swap_prod`, `prod_apply_sliceRight` |
| Section 4, Theorem 2 (Tonelli's theorem) | `haar.tex:617-649` | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `lintegralSlice`, `lintegralSliceSymm`, `measurable_lintegralSlice`, `tonelli_lintegral_prod`, `tonelli_lintegral_prod_symm`, `tonelli_lintegral_swap`, `tonelli_theorem`, `ennreal_measurable_induction` |
| Section 4, Theorem 3 & Eq. (2) (Fubini's theorem) | `haar.tex:655-759` | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `integralSlice`, `integralSliceSymm`, `measurable_integralSlice`, `aemeasurable_integralSlice`, `fubini_integrable_iff`, `fubini_integrable_iff_symm`, `fubini_integral_prod`, `fubini_integral_prod_symm`, `fubini_integral_swap`, `fubini_theorem`, `integrable_induction` |
| Section 5, Lemma 4 (pre-Haar properties) | `haar.tex:826-845` | `Papers/arxiv_2102_07636/HaarExistence.lean` | `index`, `prehaar`, `translateCompact`, `index_le_mul`, `prehaar_nonneg`, `prehaar_le_index`, `prehaar_self`, `prehaar_translate`, `prehaar_mono`, `prehaar_sup_le`, `prehaar_sup_eq` |
| Section 5, Lemma 5 (compact Haar content) | `haar.tex:846-905` | `Papers/arxiv_2102_07636/HaarExistence.lean` | `haarProduct`, `clPrehaar`, `nonempty_Inter_cl_prehaar`, `chaar`, `chaar_nonneg`, `chaar_empty`, `chaar_self`, `chaar_translate`, `chaar_mono`, `chaar_sup_le`, `chaar_sup_eq` |
| Section 5, Theorem 6 (existence of left Haar measure) | `haar.tex:906-950` | `Papers/arxiv_2102_07636/HaarExistence.lean` | `innerContent`, `haarOuterMeasure`, `haarMeasure`, `haarMeasure_isMulLeftInvariant`, `haarMeasure_isLeftInvariant`, `haarMeasure_regular`, `haarMeasure_self`, `haarMeasure_isLeftInvariant_regular_and_normalized` |
| Section 5, Theorem 7 (positivity of regular left-invariant measures) | `haar.tex:955-962` | `Papers/arxiv_2102_07636/HaarExistence.lean` | `regular_leftInvariant_measure_pos_of_isOpen`, `regular_leftInvariant_lintegral_pos_of_continuous` |
| Section 5, Theorem 8 (inverted measure and right Haar measure) | `haar.tex:964-975` | `Papers/arxiv_2102_07636/HaarExistence.lean` | `invMeasure`, `invMeasure_invMeasure`, `invMeasure_involutive`, `isMulRightInvariant_invMeasure_iff`, `regular_invMeasure_iff`, `invMeasure_haarMeasure_isRightHaar` |
| Section 6, Lemma 9 (measure-preserving shear maps) | `haar.tex:998-1020` | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `shearS`, `shearSInv`, `swapR`, `shearT`, `measurePreserving_shearS_regular`, `measurePreserving_shearT_regular`, `shearS_and_shearT_preserve_prod_regular` |
| Section 6, Lemma 10 (right translations) | `haar.tex:1025-1049` | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `measure_inv_pos_of_pos`, `measure_mul_right_singleton_pos`, `measure_preimage_mul_right_pos`, `measurable_measure_mul_right_singleton`, `measurable_measure_preimage_mul_right` |
| Section 6, Lemma 11 (left-invariant integral identity) | `haar.tex:1053-1073` | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `measure_mul_right_compact_pos_and_lt_top`, `left_invariant_lintegral_div_measure`, `left_invariant_lintegral_div_preimage_measure` |
| Section 6, Theorem 12 (uniqueness of Haar measure) | `haar.tex:1077-1098` | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `haar_unique_of_regular`, `haar_unique_of_regular_eq_one`, `haar_measure_unique`, `haarMeasure_unique`, `circle_haarMeasure_witness`, `permFin3_nonabelian_haar_witness` |
| Section 7 (Finitary product measures and `integrateAway`) | `haar.tex:1161-1196` | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `measurePi`, `lintegrateAway`, `lintegrateAway_union`, `integrateAway`, `integrateAway_empty`, `integrateAway_union`, `integrateAway_union_counterexample_without_integrable` |
