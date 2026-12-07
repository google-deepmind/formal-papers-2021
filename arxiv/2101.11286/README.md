# A Note on the Representation Power of GHHs (`arXiv:2101.11286v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, theorems,
and corollaries in:

- **Author**: Zhou Lu (Princeton University)
- **Title**: *"A Note on the Representation Power of GHHs"*
- **arXiv Identifier**: `arXiv:2101.11286v1` (January 2021)

All declarations live in `namespace Papers.arxiv_2101_11286` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or megatheorems.

## Source & Attribution

- **Title**: "A Note on the Representation Power of GHHs"
- **Author**: Zhou Lu
- **Source**: [https://arxiv.org/abs/2101.11286](https://arxiv.org/abs/2101.11286) (`arXiv:2101.11286v1`)
- **Copyright**: Copyright (c) 2021 Zhou Lu (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) |
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The work is provided as-is without warranties of any kind; see
  Section 5 of the CC BY 4.0 legal code.
- **Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2101_11286/*.lean`) and
  accompanying documentation (`README.md`) are an AI-generated formalization adapted from the
  above source preprint. Changes were made to express the mathematical definitions, theorem
  statements, and proofs in Lean 4.
- **Non-Endorsement**: Neither the original author nor any attribution party endorses this
  adaptation or the formalization repository.

## Mathematical Overview and Scope

The paper studies the exact representation of continuous piecewise linear (CPWL) functions on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) by generalized hinging hyperplane (GHH) models and
analyzes global $L^1(\mathbb{R}^n)$ approximation limits for one-hidden-layer artificial neural
networks (ANNs) over the entire Euclidean space $\mathbb{R}^n$.

1. **CPWL Functions and $k$-Order Hinging Hyperplanes (Section 1)**:
   - A function $f : \mathbb{R}^n \to \mathbb{R}$ is CPWL (`IsCPWL`, Definition 1.1) if
     $\mathbb{R}^n$ is covered by finitely many convex polyhedral regions on each of which $f$
     restricts to a continuous affine map (`TauCeti.IsPiecewiseAffineOn f Set.univ`).
   - A $k$-order hinge (`IsOrderHinge k`, Definition 1.2) has the form
     $\pm \max_{1 \le i \le k+1} (\langle w_i, x\rangle + b_i)$ (`± hingeMax k w b`), and a
     $k$-order hinging hyperplane ($k$-HH) model (`IsOrderHH k`) is a finite linear combination of
     $k$-order hinges.
   - Theorem 1.3 (Theorem 1 of Wang & Sun 2005) establishes that for every dimension
     $n \in \mathbb{N}$ (in particular every positive integer $n \ge 1$), every CPWL function
     $f : \mathbb{R}^n \to \mathbb{R}$ can be represented by an $n$-order hinging hyperplane model
     (`IsCPWL.isOrderHH`, `exists_orderHH_eq_of_isCPWL`, `isOrderHH_self_iff_isCPWL`).

2. **Low-Dimensional/Periodic Functions and Sums of Periodic Functions (Section 2)**:
   - Definition 2.1 defines line-invariant vectors (`IsLineInvariantVector`), low-dimensional
     functions (`IsLowDimensional`), and periodic functions with nonzero period
     (`IsPeriodicWithNonzeroPeriod`).
   - By orthogonality in `EuclideanSpace ℝ (Fin n)` (`exists_ne_zero_forall_inner_eq_zero`), for
     $n \ge 2$ every $(n - 2)$-order hinge depends on at most $n - 1$ affine inner products and is
     therefore low-dimensional (`IsOrderHinge.isLowDimensional_sub_two`) and periodic with a nonzero
     period (`IsOrderHinge.isPeriodicWithNonzeroPeriod_sub_two`).
   - Lemma 2.2 proves by induction on $m$ using the translation difference
     $g(x) = F(x + v_m) - F(x)$ and orthogonal slab decomposition across
     $H_v = \{x \in \mathbb{R}^n \mid \langle x, v\rangle = 0\}$ that any finite sum
     $F = \sum_{i=1}^m f_i$ of periodic functions $f_i : \mathbb{R}^n \to \mathbb{R}$ with nonzero
     periods $v_i \neq 0$ is either non-integrable ($\int_{\mathbb{R}^n} |F| = \infty$) or zero
     almost everywhere (`ae_eq_zero_of_integrable_sum_periodic`,
     `not_integrable_or_ae_eq_zero_of_sum_periodic`, `lintegral_sum_periodic_eq_top_or_ae_eq_zero`,
     `lintegral_sum_eq_top_or_ae_eq_zero_of_forall_isPeriodicWithNonzeroPeriod`), and pointwise
     everywhere zero for continuous sums (`lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`,
     `lintegral_sum_eq_top_or_eq_zero_of_continuous_of_forall_isPeriodicWithNonzeroPeriod`,
     `eq_zero_of_integrable_of_continuous_sum_periodic`). Sharpness counterexamples are provided in
     `not_forall_integrable_sum_periodic_eq_zero` and
     `exists_sum_periodic_lintegral_ne_top_ne_zero_R2`.

3. **Sharp Representation Lower Bound for GHHs (Section 2, Theorem 2.3)**:
   - Using the compactly supported CPWL pyramid function
     $g(x) = \max\{0, 1 - \|x\|_\infty\}$ (`pyramidHat`), which is CPWL (`isCPWL_pyramidHat`) with
     an explicit affine cover of $4n \le 2^{n+1}$ convex polyhedral regions for $n \ge 2$
     (`exists_polyhedral_cover_pyramidHat_card_le`) and Lebesgue integrable (`integrable_pyramidHat`)
     with strictly positive integral (`integral_pyramidHat_pos`), Theorem 2.3
     proves that for every $n \ge 2$, no $(n - 2)$-HH model can represent $g$
     (`not_isOrderHH_sub_two_pyramidHat`, `exists_isCPWL_not_isOrderHH_sub_two`), so universal
     representation of CPWL functions on $\mathbb{R}^n$ requires order at least $n - 1$
     (`sub_one_le_of_forall_isCPWL_isOrderHH`).

4. **Implications for One-Hidden-Layer Neural Networks (Section 3, Corollary 3.1)**:
   - Modeled on `ShallowNetwork.Params n m`, `ShallowNetwork.eval σ θ`, and
     `ShallowNetwork.hypothesisSpace n σ`, every single-hidden-layer ridge unit
     $x \mapsto \sigma(\langle w, x\rangle + b)$ on $\mathbb{R}^n$ ($n \ge 2$) is low-dimensional
     (`isLowDimensional_ridgeAtom`).
   - Corollary 3.1 proves that for any $n \ge 2$, any integrable function
     $f : \mathbb{R}^n \to \mathbb{R}$, and any one-hidden-layer neural network $g$ (including with
     an explicit additive output bias $c_0 \in \mathbb{R}$), either $\int_{\mathbb{R}^n} |f - g| = \infty$
     (i.e., $f - g$ is non-integrable) or $g = 0$ almost everywhere and
     $\int_{\mathbb{R}^n} |f - g| = \int_{\mathbb{R}^n} |f|$
     (`not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`,
     `not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork`,
     `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`,
     `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`,
     `lintegral_sub_shallowNetwork_eq_top_or_eq`,
     `lintegral_sub_add_const_mem_hypothesisSpace_eq_top_or_eq`), with a sharpness counterexample for
     non-measurable activations in the `lintegral` form
     (`exists_nonmeasurable_shallowNetwork_lintegral_sub_ne_top_ne`).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1.1, Definition 1.1 | `Papers/arxiv_2101_11286/Defs.lean` | `IsCPWL`, `isCPWL_iff_isPiecewiseAffineOn`, `IsCPWL.continuous`, `isCPWL_iff_exists_polyhedral_cover_and_continuous` |
| Section 1.2, Definition 1.2 ($k$-order hinge & $k$-HH) | `Papers/arxiv_2101_11286/Defs.lean` | `hingeMax`, `IsOrderHinge`, `IsOrderHH`, `isOrderHH_iff_exists_sum_orderHinge`, `isOrderHH_iff_exists_linear_comb_hingeMax`, `IsOrderHinge.mono`, `IsOrderHH.mono` |
| Section 1.2, Theorem 1.3 (Wang & Sun 2005 Thm. 1) | `Papers/arxiv_2101_11286/UpperBound.lean` | `isOrderHH_finset_sup'_affine`, `isOrderHH_finset_inf'_affine`, `isOrderHH_finset_sup'_inf'_affine`, `IsCPWL.exists_max_min_affine`, `IsCPWL.isOrderHH`, `exists_orderHH_eq_of_isCPWL`, `isOrderHH_self_iff_isCPWL` |
| Section 2, Definition 2.1 (Low-dimensional & periodic functions) | `Papers/arxiv_2101_11286/Defs.lean` | `IsLineInvariantVector`, `IsLowDimensional`, `IsPeriodicWithNonzeroPeriod`, `IsLowDimensional.isPeriodicWithNonzeroPeriod`, `isLowDimensional_const`, `IsOrderHinge.isLowDimensional_sub_two`, `IsOrderHH.exists_sum_isLowDimensional_sub_two`, `IsOrderHH.exists_sum_periodic_sub_two` |
| Section 2, Lemma 2.2 (Sum of periodic functions) | `Papers/arxiv_2101_11286/PeriodicSum.lean` | `orthogonalHyperplane`, `periodicSlab`, `lintegral_eq_top_or_eq_zero_of_ae_periodic`, `ae_eq_zero_of_integrable_sum_periodic`, `not_integrable_or_ae_eq_zero_of_sum_periodic`, `lintegral_sum_periodic_eq_top_or_ae_eq_zero`, `lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`, `lintegral_sum_eq_top_or_ae_eq_zero_of_forall_isPeriodicWithNonzeroPeriod`, `lintegral_sum_eq_top_or_eq_zero_of_continuous_of_forall_isPeriodicWithNonzeroPeriod`, `exists_periodic_sum_lintegral_eq_top_R2`, `not_forall_integrable_sum_periodic_eq_zero`, `exists_sum_periodic_lintegral_ne_top_ne_zero_R2` |
| Section 2, Theorem 2.3 (Representation lower bound) | `Papers/arxiv_2101_11286/MainResults.lean` | `linfNorm`, `pyramidHat`, `isCPWL_pyramidHat`, `exists_polyhedral_cover_pyramidHat_card_le`, `integrable_pyramidHat`, `integral_pyramidHat_pos`, `not_isOrderHH_sub_two_pyramidHat`, `exists_isCPWL_not_isOrderHH_sub_two`, `sub_one_le_of_forall_isCPWL_isOrderHH` |
| Section 3, Corollary 3.1 (Shallow ANN limitation) | `Papers/arxiv_2101_11286/MainResults.lean` | `isLowDimensional_ridgeAtom`, `exists_sum_isLowDimensional_shallowNetwork`, `not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`, `not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork`, `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`, `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`, `lintegral_sub_shallowNetwork_eq_top_or_eq`, `lintegral_sub_add_const_mem_hypothesisSpace_eq_top_or_eq`, `lintegral_le_lintegral_sub_of_mem_hypothesisSpace`, `exists_nonmeasurable_shallowNetwork_lintegral_sub_ne_top_ne` |

## Formalization Notes

- **Lemma 2.2 (Pointwise vs. almost-everywhere vanishing, and measurability in `lintegral`)**:
  `main.tex:123-128` states Lemma 2.2 with the pointwise conclusion $f \equiv 0$ whenever
  $f = \sum_{i=1}^m f_i$ is integrable (and without explicit measurability assumptions). Two sharp
  nuances arise when formalizing this in standard measure theory:
  1. *Discontinuous null-supported periodic functions*: Without continuity, an integrable periodic
     function need not vanish at every point. For instance, on $\mathbb{R}^n$ ($n \ge 1$),
     $f(x) = \mathbf{1}_{x_0 \in \mathbb{Z}}$ (`intSliceIndicator`) is periodic with invariant vector
     $e_0 \neq 0$, Lebesgue integrable ($\int |f| = 0$), and yet $f(0) = 1 \neq 0$
     (`exists_isPeriodicWithNonzeroPeriod_integrable_ne_zero`,
     `not_forall_integrable_sum_periodic_eq_zero`). Accordingly, the general formalization concludes
     $f = 0$ almost everywhere (`ae_eq_zero_of_integrable_sum_periodic`,
     `not_integrable_or_ae_eq_zero_of_sum_periodic`), and recovers pointwise vanishing
     $\forall x, \sum_i f_i(x) = 0$ under continuity
     (`lintegral_sum_periodic_eq_top_or_eq_zero_of_continuous`,
     `eq_zero_of_integrable_of_continuous_sum_periodic`), which covers all CPWL applications in
     Theorem 2.3.
  2. *Measurability for $m \ge 2$ in the extended-real lower Lebesgue integral (`lintegral`)*: While
     for $m = 1$ the `lintegral` dichotomy holds unconditionally without measurability
     (`lintegral_eq_top_or_eq_zero_of_ae_periodic`,
     `lintegral_eq_top_or_eq_zero_of_isPeriodicWithNonzeroPeriod`), for $m \ge 2$ the lower Lebesgue
     integral `∫⁻` requires `AEMeasurable` on the sum
     (`lintegral_sum_periodic_eq_top_or_ae_eq_zero`, `lintegral_sum_periodic_eq_top_or_eq_zero`):
     `exists_sum_periodic_lintegral_ne_top_ne_zero_R2` constructs a 1-dimensional Bernstein set
     $B \subset \mathbb{R}$ (`exists_bernstein_set_real`) and two periodic functions $f_0, f_1$ on
     $\mathbb{R}^2$ whose sum has $\int^- |f_0 + f_1| = 1 \notin \{0, \infty\}$.
- **Corollary 3.1 (Measurability conventions)**:
  `main.tex:154-159` omits measurability hypotheses on $\sigma$ and $g$. In the formalization:
  - The Bochner-integrability forms
    (`not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`,
    `not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork`) require **no** measurability
    assumptions on the activation $\sigma$ or network $g$ (if $g$ is non-measurable, $f - g$ is not
    Bochner-integrable whenever $f$ is integrable).
  - The extended-real `lintegral` forms
    (`lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`,
    `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`,
    `lintegral_sub_shallowNetwork_eq_top_or_eq`) assume `AEMeasurable g` or `Measurable σ`, which is
    strictly necessary for `∫⁻`: `exists_nonmeasurable_shallowNetwork_lintegral_sub_ne_top_ne` proves
    for every $n \ge 2$ that taking $\sigma = \mathbf{1}_B$ (where $B \subset \mathbb{R}$ is a
    Bernstein set), $f = \mathbf{1}_{[0,1)^n}$, and $g(x) = \sigma(x_0)$ gives
    $g \in \mathrm{ShallowNetwork.hypothesisSpace}\,n\,\sigma$, `Integrable f volume`, and
    $\int^- |f - g| = 0 \notin \{\infty, \int^- |f| = 1\}$.
