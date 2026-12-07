module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Lingying Huang, Lidong He,
   Subhrakanti Dey, Ling Shi, "A Differential Private Method for Distributed Optimization in
   Directed Networks via State Decomposition", arXiv:2107.04370 (v2),
   https://arxiv.org/abs/2107.04370. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04370.Witnesses

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lemma 9 Row 0 Witness (`c₃`, Eq. `(39)`) and Shared Witness Helpers

Provides shared Euclidean operator-norm, variance-centering, step-size polynomial, and
horizon-1 Laplace expectation lemmas together with the 1-agent witness
`erratum_lemma9_row0_paper_false`, which documents why Lemma 9 (Eqs. `(13)`–`(15)`) Row 0
requires the covariance cross-term adjustment in `c₃` relative to the printed formula
`c₃ = 2 p (uᵀ T v)² / n³` in Appendix A Eq. `(39)` under all standing, Lemma 9, and Theorem 1
hypotheses.

## Main declarations

* `Papers.arxiv_2107_04370.inducedOpNorm₂_l2_le_of_sq`,
  `Papers.arxiv_2107_04370.sum_sub_avg_sq_eq`,
  `Papers.arxiv_2107_04370.sum_sub_avg_sq_le`,
  `Papers.arxiv_2107_04370.sum_avg_sq_le`: Euclidean operator-norm and centering bounds.
* `Papers.arxiv_2107_04370.lt_sdStepBound_of_poly`: derives `η < sdStepBound` and
  `η ≤ sdStepBound465` from the explicit polynomial step-size inequalities.
* `Papers.arxiv_2107_04370.ridgeCost_zero_isStrongConvexSmooth`,
  `Papers.arxiv_2107_04370.ridgeCost_zero_optimalPoint`: strongly convex objective
  `f_i(x) = (1/2)‖x‖²` (`μ = L = 1`, `x⋆ = 0`).
* `Papers.arxiv_2107_04370.integrable_noiseHorizon1_eval`,
  `Papers.arxiv_2107_04370.integral_noiseHorizon1_eval`,
  `Papers.arxiv_2107_04370.integrable_noiseHorizon1_inner_linComb`,
  `Papers.arxiv_2107_04370.integral_noiseHorizon1_inner_linComb_zero`: horizon-1 Laplace
  marginal and cross-step inner-product expectations.
* `Papers.arxiv_2107_04370.erratum_lemma9_row0_paper_false`: concrete 1-agent witness
  illustrating the Lemma 9 Row 0 adjustment for `c₃` (Eq. `(39)`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2107_04370

/-! ### 1. Shared Norm, Centering, Step-Size, and Horizon-1 Expectation Helpers -/

section ErrataHelpers

/-- Bound the `l2`-to-`l2` induced operator norm of `W` from `‖W *ᵥ x‖₂² ≤ B² ‖x‖₂²`. -/
theorem inducedOpNorm₂_l2_le_of_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix ι κ ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hsq : ∀ x : κ → ℝ, (l2VecNorm (W.mulVec x)) ^ 2 ≤ B ^ 2 * (l2VecNorm x) ^ 2) :
    inducedOpNorm₂ l2VecNorm l2VecNorm W ≤ B := by
  refine inducedOpNorm₂_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm W fun x hx ↦ ?_
  have h1 := (hsq x).trans (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (l2VecNorm_nonneg x) hx) (sq_nonneg B))
  nlinarith [l2VecNorm_nonneg (W.mulVec x)]

/-- Variance-centering identity `∑ (xᵢ - x̄)² = ∑ xᵢ² - (∑ xᵢ)² / N`. -/
theorem sum_sub_avg_sq_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i : ι, (x i - (∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 =
      ∑ i : ι, (x i) ^ 2 - (∑ j : ι, x j) ^ 2 / (Fintype.card ι : ℝ) := by
  by_cases hc : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp hc; simp
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    set S := ∑ j : ι, x j
    set N := (Fintype.card ι : ℝ)
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ∑ i : ι, 2 * x i * (S / N) = 2 * (S / N) * S by
        rw [← Finset.sum_mul]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        ring]
    field_simp [hN]
    ring

/-- Variance-centering inequality `∑ (xᵢ - x̄)² ≤ ∑ xᵢ²`. -/
theorem sum_sub_avg_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i : ι, (x i - (∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 ≤ ∑ i : ι, (x i) ^ 2 := by
  rw [sum_sub_avg_sq_eq]
  have : 0 ≤ (∑ j : ι, x j) ^ 2 / (Fintype.card ι : ℝ) := by positivity
  linarith

/-- Averaging projection inequality `N * x̄² ≤ ∑ xᵢ²`. -/
theorem sum_avg_sq_le {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (Fintype.card ι : ℝ) * ((∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 ≤ ∑ i : ι, (x i) ^ 2 := by
  by_cases hc : Fintype.card ι = 0
  · have := Fintype.card_eq_zero_iff.mp hc; simp
  · have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have hnn : 0 ≤ ∑ i : ι, (x i - (∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [sum_sub_avg_sq_eq] at hnn
    have heq : (Fintype.card ι : ℝ) * ((∑ j : ι, x j) / (Fintype.card ι : ℝ)) ^ 2 =
        (∑ j : ι, x j) ^ 2 / (Fintype.card ι : ℝ) := by field_simp [hN]
    linarith

/-- Derive `η < sdStepBound` and `η ≤ sdStepBound465` from the explicit polynomial and spectral
step-size inequalities. -/
theorem lt_sdStepBound_of_poly {n : ℕ} [NeZero n] {μ L η σ_R σ_C δ_R2 δ_RC δ_C2 : ℝ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hσR0 : 0 ≤ σ_R) (hσR1 : σ_R < 1) (hσC0 : 0 ≤ σ_C) (hσC1 : σ_C < 1)
    (hδRC : 0 ≤ δ_RC)
    (R : Matrix (Fin n) (Fin n) ℝ)
    (normR' : (Fin n → ℝ) → ℝ) (normC' : (Fin n ⊕ Fin n → ℝ) → ℝ)
    (u : Fin n → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (huTv : 0 < ∑ i : Fin n, u i * v (Sum.inl i))
    (hη_eff : effStepSize η u v < 1 / (μ + L))
    (hc5_pos : 0 < sdConst5 L σ_R δ_R2 normR' v)
    (hc10_pos : 0 < sdConst10 L σ_C δ_C2 R v)
    (hd2_pos : 0 < sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v)
    (hηR : 6 * sdConst5 L σ_R δ_R2 normR' v * η ^ 2 < 1 - σ_R ^ 2)
    (hηC : 6 * sdConst10 L σ_C δ_C2 R v * η ^ 2 < 1 - σ_C ^ 2)
    (hηPoly : sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v * η ^ 4 +
      sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v * η ^ 2 <
      sdStepBoundD3 μ σ_R σ_C u v) :
    η < sdStepBound μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v ∧
    η ≤ sdStepBound465 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1mR : 0 < 1 - σ_R ^ 2 := by
    rw [show (1 : ℝ) - σ_R ^ 2 = (1 - σ_R) * (1 + σ_R) by ring]
    exact mul_pos (sub_pos.mpr hσR1) (add_pos_of_pos_of_nonneg zero_lt_one hσR0)
  have h1mC : 0 < 1 - σ_C ^ 2 := by
    rw [show (1 : ℝ) - σ_C ^ 2 = (1 - σ_C) * (1 + σ_C) by ring]
    exact mul_pos (sub_pos.mpr hσC1) (add_pos_of_pos_of_nonneg zero_lt_one hσC0)
  set d₁ := sdStepBoundD1 μ L σ_R σ_C δ_RC δ_C2 R normR' normC' u v
  set d₂ := sdStepBoundD2 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v
  set d₃ := sdStepBoundD3 μ σ_R σ_C u v
  have hd₁ : 0 ≤ d₁ := by
    rw [show d₁ = _ from sdStepBoundD1_def ..]
    simp only [sdConst1_def, sdConst6_def, sdConst8_def]
    positivity
  have hd₃ : 0 < d₃ := by rw [show d₃ = _ from sdStepBoundD3_def ..]; positivity
  have h1 : η < (n : ℝ) / ((∑ i : Fin n, u i * v (Sum.inl i)) * (μ + L)) := by
    rw [effStepSize_def] at hη_eff
    rw [lt_div_iff₀ (mul_pos huTv (add_pos hμ hL))]
    have h2 : (η / (n : ℝ)) * (∑ i : Fin n, u i * v (Sum.inl i)) * (μ + L) < 1 :=
      (lt_div_iff₀ (add_pos hμ hL)).mp hη_eff
    calc
      η * ((∑ i : Fin n, u i * v (Sum.inl i)) * (μ + L))
          = (n : ℝ) * ((η / (n : ℝ)) * (∑ i : Fin n, u i * v (Sum.inl i)) * (μ + L)) := by
            field_simp [hn_pos.ne']
      _ < (n : ℝ) * 1 := mul_lt_mul_of_pos_left h2 hn_pos
      _ = (n : ℝ) := mul_one _
  have h2 : η < Real.sqrt ((1 - σ_R ^ 2) / (6 * sdConst5 L σ_R δ_R2 normR' v)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀' (by positivity)]
    linarith
  have h3 : η < Real.sqrt ((1 - σ_C ^ 2) / (6 * sdConst10 L σ_C δ_C2 R v)) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [lt_div_iff₀' (by positivity)]
    linarith
  have h4 : η < Real.sqrt (2 * d₃ / (d₂ + Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃))) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    set S := Real.sqrt (d₂ ^ 2 + 4 * d₁ * d₃)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    have hS_sq : S ^ 2 = d₂ ^ 2 + 4 * d₁ * d₃ := Real.sq_sqrt (by positivity)
    set r := 2 * d₃ / (d₂ + S)
    have hquad : d₁ * r ^ 2 + d₂ * r = d₃ := by
      have hden : d₂ + S ≠ 0 := (by positivity : 0 < d₂ + S).ne'
      dsimp [r]
      field_simp [hden]
      nlinarith [hS_sq]
    by_contra! hr_le
    have hη4 : r ^ 2 ≤ η ^ 4 := by
      have hr0 : 0 ≤ r := div_nonneg (by positivity) (by positivity)
      nlinarith [show η ^ 4 = (η ^ 2) ^ 2 by ring]
    have hpoly_ge : d₃ ≤ d₁ * η ^ 4 + d₂ * η ^ 2 := by
      calc
        d₃ = d₁ * r ^ 2 + d₂ * r := hquad.symm
        _ ≤ d₁ * η ^ 4 + d₂ * η ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_left hη4 hd₁) (mul_le_mul_of_nonneg_left hr_le hd2_pos.le)
    linarith
  have h465 : η < sdStepBound465 μ L σ_R σ_C δ_R2 δ_RC δ_C2 R normR' normC' u v := by
    rw [sdStepBound465_def]
    exact lt_min h2 (lt_min h3 h4)
  exact ⟨by rw [sdStepBound_def]; exact lt_min h1 (lt_min h2 (lt_min h3 h4)), h465.le⟩

/-- The zero-feature ridge objective `(1/2)‖x‖²` satisfies `IsStrongConvexSmoothCost 1 1`. -/
theorem ridgeCost_zero_isStrongConvexSmooth (n : ℕ) [NeZero n] :
    IsStrongConvexSmoothCost 1 1
      (ridgeCostObj (n := n) (p := 1) 0 0 (1 / 2))
      (ridgeCostGrad (n := n) (p := 1) 0 0 (1 / 2)) := by
  have hraw := ridgeCost_isStrongConvexSmooth (n := n) (p := 1) 0 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hUmax : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ ‖(0 : Fin n → EuclideanSpace ℝ (Fin 1)) i‖) = 0 := by simp
  dsimp only at hraw
  rw [hUmax] at hraw
  have h1a : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have h1b : (2 : ℝ) * 0 ^ 2 + 2 * (1 / 2) = 1 := by norm_num
  rwa [h1b, h1a] at hraw

/-- Unique optimal point of the zero-feature ridge objective `(1/2)‖x‖²` is `0`. -/
theorem ridgeCost_zero_optimalPoint {n : ℕ} [NeZero n]
    (hCost : IsStrongConvexSmoothCost 1 1
      (ridgeCostObj (n := n) (p := 1) 0 0 (1 / 2))
      (ridgeCostGrad (n := n) (p := 1) 0 0 (1 / 2))) :
    optimalPoint hCost = 0 := by
  refine (optimalPoint_unique hCost fun z _ ↦ ?_).symm
  simp only [globalObj_def, ridgeCostObj_def, Pi.zero_apply, inner_zero_left, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, mul_zero, add_zero,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Coordinate-projection integrability for `noiseHorizonMeasure θ 1`. -/
theorem integrable_noiseHorizon1_eval {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (t : Fin 2)
    {F : StepVec n p → ℝ} (hF : Integrable F (noiseStepMeasure (p := p) θ)) :
    Integrable (fun ξ : Fin 2 → StepVec n p ↦ F (ξ t)) (noiseHorizonMeasure (p := p) θ 1) := by
  let S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  change Integrable (fun ξ : Fin 2 → StepVec n p ↦ F (ξ t)) (Measure.pi fun _ : Fin 2 ↦ S)
  have hmap : Integrable F ((Measure.pi fun _ : Fin 2 ↦ S).map (Function.eval t)) := by
    rwa [(measurePreserving_eval (fun _ : Fin 2 ↦ S) t).map_eq]
  exact (integrable_map_measure hmap.aestronglyMeasurable
    (measurable_pi_apply t).aemeasurable).mp hmap

/-- Marginal expectation identity for coordinate `t : Fin 2` under `noiseHorizonMeasure θ 1`. -/
theorem integral_noiseHorizon1_eval {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (t : Fin 2)
    {F : StepVec n p → ℝ} (hF : Integrable F (noiseStepMeasure (p := p) θ)) :
    ∫ ξ : Fin 2 → StepVec n p, F (ξ t) ∂(noiseHorizonMeasure (p := p) θ 1) =
      ∫ w : StepVec n p, F w ∂(noiseStepMeasure (p := p) θ) := by
  let S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  change ∫ ξ : Fin 2 → StepVec n p, F (ξ t) ∂(Measure.pi fun _ : Fin 2 ↦ S) = ∫ w, F w ∂S
  have haes : AEStronglyMeasurable F ((Measure.pi fun _ : Fin 2 ↦ S).map (Function.eval t)) := by
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ S) t).map_eq]
    exact hF.aestronglyMeasurable
  conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ S) t).map_eq]
  rw [integral_map (measurable_pi_apply t).aemeasurable haes]

/-- Integrability of the step-0 / step-1 Laplace linear-combination inner product over horizon 1. -/
theorem integrable_noiseHorizon1_inner_linComb {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (c₀ c₁ : Fin n → ℝ) :
    Integrable (fun ξ : Fin 2 → StepVec n p ↦
      ⟪∑ j : Fin n, c₀ j • ξ 0 j, ∑ j : Fin n, c₁ j • ξ 1 j⟫_ℝ)
      (noiseHorizonMeasure (p := p) θ 1) := by
  have hi0 := integrable_noiseHorizon1_eval hθ 0
    (integrable_linComb_norm_sq_noiseStepMeasure (p := p) hθ c₀)
  have hi1 := integrable_noiseHorizon1_eval hθ 1
    (integrable_linComb_norm_sq_noiseStepMeasure (p := p) hθ c₁)
  refine (hi0.add hi1).mono' (by fun_prop) (ae_of_all _ fun ξ ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (∑ j : Fin n, c₀ j • ξ 0 j) (∑ j : Fin n, c₁ j • ξ 1 j)
  nlinarith [sq_nonneg (‖∑ j : Fin n, c₀ j • ξ 0 j‖ - ‖∑ j : Fin n, c₁ j • ξ 1 j‖)]

/-- Independence of step-0 and step-1 centered Laplace noise yields zero cross inner product. -/
theorem integral_noiseHorizon1_inner_linComb_zero {n p : ℕ} {θ : Fin n → ℝ}
    (hθ : ∀ i : Fin n, 0 < θ i) (c₀ c₁ : Fin n → ℝ) :
    ∫ ξ : Fin 2 → StepVec n p,
      ⟪∑ j : Fin n, c₀ j • ξ 0 j, ∑ j : Fin n, c₁ j • ξ 1 j⟫_ℝ ∂
      (noiseHorizonMeasure (p := p) θ 1) = 0 := by
  let S := noiseStepMeasure (p := p) θ
  have _ := isProbabilityMeasure_noiseStepMeasure (p := p) hθ
  let P : Measure (Fin 2 → StepVec n p) := Measure.pi (fun _ : Fin 2 ↦ S)
  let P₁ : Measure (Fin 1 → StepVec n p) := Measure.pi (fun _ : Fin 1 ↦ S)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ StepVec n p) (1 : Fin 2)
  have hmp : MeasurePreserving e P (S.prod P₁) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ S) (1 : Fin 2)
  let F : (Fin 2 → StepVec n p) → ℝ :=
    fun ξ ↦ ⟪∑ j : Fin n, c₀ j • ξ 0 j, ∑ j : Fin n, c₁ j • ξ 1 j⟫_ℝ
  have hintP : Integrable F P := integrable_noiseHorizon1_inner_linComb hθ c₀ c₁
  have hint_prod : Integrable (fun q : StepVec n p × (Fin 1 → StepVec n p) ↦ F (e.symm q))
      (S.prod P₁) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hintP
  have hrew : ∫ ξ : Fin 2 → StepVec n p, F ξ ∂P =
      ∫ q : StepVec n p × (Fin 1 → StepVec n p), F (e.symm q) ∂(S.prod P₁) :=
    (hmp.symm.integral_comp' F).symm
  change ∫ ξ : Fin 2 → StepVec n p, F ξ ∂P = 0
  rw [hrew, MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (ae_of_all P₁ fun ξ' ↦ ?_)
  have heq : ∀ w₁ : StepVec n p,
      F (e.symm (w₁, ξ')) = ⟪∑ j : Fin n, c₀ j • ξ' 0 j, ∑ j : Fin n, c₁ j • w₁ j⟫_ℝ := by
    intro w₁
    have h1 : e.symm (w₁, ξ') (1 : Fin 2) = w₁ :=
      Fin.insertNth_apply_same (α := fun _ ↦ StepVec n p) 1 w₁ ξ'
    have h0 : e.symm (w₁, ξ') (0 : Fin 2) = ξ' 0 :=
      Fin.insertNth_apply_succAbove (α := fun _ ↦ StepVec n p) 1 w₁ ξ' 0
    simp only [F, h0, h1]
  simp_rw [heq]
  exact integral_inner_linComb_noiseStepMeasure hθ (∑ j : Fin n, c₀ j • ξ' 0 j) c₁

end ErrataHelpers

/-! ### 2. Lemma 9 Row 0 Counterexample (`c₃`, Eq. `(39)`, `\label{c1}`) -/

section Row0Counterexample

/-- 1-agent witness showing that Lemma 9 (Eqs. `(13)`–`(15)`) Row 0 does not hold with
the printed constant `c₃ = 2 p (uᵀ T v)² / n³` from Appendix A Eq. `(39)` (requiring the
covariance cross-term adjustment in `sdConst3Rep`): on the valid 1-agent network
(`n = 1, p = 1, R = [1], α = [10⁻⁴], C̃ = [9999/10000], β = [1/2]`), ridge objective
`f(x) = (1/2)‖x‖²` (`μ = L = 1`), contraction bounds `σ_R = 1/2, σ_C = 3/4`, unit norms
`l2VecNorm`, `θ = [1]`, `x₀ = y₀^α = y₀^β = 0`, and step size `η = 1/400` (satisfying
`0 < η < 1/L`, `effStepSize η u v < 1/(μ+L)`, `η ≤ sdStepBound465`, and `η < sdStepBound`),
the one-step expectation satisfies `V 1 0 = 2 η² > (A *ᵥ V 0 + b_paper) 0`. -/
theorem erratum_lemma9_row0_paper_false :
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ctilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 9999 / 10000
    let α : Fin 1 → ℝ := fun _ ↦ 1 / 10000
    let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := ridgeCostObj 0 0 (1 / 2)
    let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := ridgeCostGrad 0 0 (1 / 2)
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 5000 / 5001) (fun _ ↦ 1 / 5001)
    let σ_R : ℝ := 1 / 2
    let σ_C : ℝ := 3 / 4
    let η : ℝ := 1 / 400
    let θ : Fin 1 → ℝ := fun _ ↦ 1
    IsStrongConvexSmoothCost 1 1 f g ∧
    IsValidWeightMatrices R Ctilde α β ∧
    CommonSpanningRoot R (stateDecompMatrix Ctilde α β) ∧
    (∀ i : Fin 1, 0 ≤ u i) ∧
    (∀ j : Fin 1, ∑ i : Fin 1, u i * R i j = u j) ∧
    (∑ i : Fin 1, u i = (1 : ℝ)) ∧
    (∀ a : Fin 1 ⊕ Fin 1, 0 ≤ v a) ∧
    (∀ a : Fin 1 ⊕ Fin 1, ∑ b : Fin 1 ⊕ Fin 1, stateDecompMatrix Ctilde α β a b * v b = v a) ∧
    (∑ a : Fin 1 ⊕ Fin 1, v a = (1 : ℝ)) ∧
    0 < ∑ i : Fin 1, u i * v (Sum.inl i) ∧
    IsVectorNorm (l2VecNorm : (Fin 1 → ℝ) → ℝ) ∧
    IsVectorNorm (l2VecNorm : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ) ∧
    (∀ x : Fin 1 → ℝ,
      l2VecNorm ((R - (1 / (1 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        σ_R * l2VecNorm x) ∧
    (∀ y : Fin 1 ⊕ Fin 1 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤
        σ_C * l2VecNorm y) ∧
    (∀ y : Fin 1 ⊕ Fin 1 → ℝ, l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ 1 * l2VecNorm y) ∧
    (∀ i : Fin 1, 0 < θ i) ∧
    0 < η ∧ η < 1 / (1 : ℝ) ∧ effStepSize η u v < 1 / ((1 : ℝ) + 1) ∧
    η ≤ sdStepBound465 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v ∧
    η < sdStepBound 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v ∧
    ∀ (hCost : IsStrongConvexSmoothCost 1 1 f g),
      let P := noiseHorizonMeasure (p := 1) θ 1
      let V (m : ℕ) (j : Fin 3) : ℝ :=
        ∫ ξ, sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
          (extendHorizonNoise ξ) m j ∂P
      let A := sdTransitionMatrix 1 1 η σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v
      let θbar := Finset.univ.sup' Finset.univ_nonempty θ
      ((A.mulVec (V 0)) 0 + sdConst3 1 1 u v * η ^ 2 * θbar ^ 2 < V 1 0 ∧
       ¬ (V 1 0 ≤ (A.mulVec (V 0)) 0 + sdConst3 1 1 u v * η ^ 2 * θbar ^ 2)) := by
  dsimp only
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Ctilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 9999 / 10000
  let α : Fin 1 → ℝ := fun _ ↦ 1 / 10000
  let β : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := ridgeCostObj 0 0 (1 / 2)
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := ridgeCostGrad 0 0 (1 / 2)
  let u : Fin 1 → ℝ := fun _ ↦ 1
  let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 5000 / 5001) (fun _ ↦ 1 / 5001)
  let σ_R : ℝ := 1 / 2
  let σ_C : ℝ := 3 / 4
  let η : ℝ := 1 / 400
  let θ : Fin 1 → ℝ := fun _ ↦ 1
  have hCost0 : IsStrongConvexSmoothCost 1 1 f g := ridgeCost_zero_isStrongConvexSmooth 1
  have hValid : IsValidWeightMatrices R Ctilde α β := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; fin_cases j; simp [R]
      · fin_cases i; simp [R]
    · intro i; fin_cases i; simp [R]
    · intro i j; simp [Ctilde]; norm_num
    · intro i; simp [Ctilde]
    · intro i; dsimp [α]; norm_num
    · intro i; dsimp [β]; norm_num
    · intro i; simp [Ctilde, α]; norm_num
  have hRoot : CommonSpanningRoot R (stateDecompMatrix Ctilde α β) := by
    refine ⟨0, fun j ↦ ?_, fun b ↦ ?_⟩
    · fin_cases j; exact Relation.ReflTransGen.refl
    · cases b with
      | inl j => fin_cases j; exact Relation.ReflTransGen.refl
      | inr j =>
        fin_cases j
        refine Relation.ReflTransGen.single ?_
        simp [β]; norm_num
  have hcontrR : ∀ x : Fin 1 → ℝ,
      l2VecNorm ((R - (1 / (1 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x) ≤
        σ_R * l2VecNorm x := by
    intro x
    have h0 : (R - (1 / (1 : ℝ)) • Matrix.vecMulVec (fun _ ↦ 1) u).mulVec x = 0 := by
      ext i; fin_cases i; simp [R, u, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [h0, IsVectorNorm.l2VecNorm.zero]
    exact mul_nonneg (by norm_num [σ_R]) (l2VecNorm_nonneg x)
  have hcontrC : ∀ y : Fin 1 ⊕ Fin 1 → ℝ,
      l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) ≤ σ_C * l2VecNorm y := by
    intro y
    have hsq : (l2VecNorm ((stateDecompMatrix Ctilde α β -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y)) ^ 2 ≤
        σ_C ^ 2 * (l2VecNorm y) ^ 2 := by
      let a := y (Sum.inl 0)
      let b := y (Sum.inr 0)
      have h0 : ((stateDecompMatrix Ctilde α β -
          (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) (Sum.inl 0) =
          (4999 / 50010000 : ℝ) * a - (4999 / 10002 : ℝ) * b := by
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, stateDecompMatrix_inl_inl,
          stateDecompMatrix_inl_inr, Matrix.diagonal_apply_eq, Ctilde, β, v,
          Fintype.sum_sum_type, a, b]
        ring
      have h1 : ((stateDecompMatrix Ctilde α β -
          (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) (Sum.inr 0) =
          -((4999 / 50010000 : ℝ) * a - (4999 / 10002 : ℝ) * b) := by
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, stateDecompMatrix_inr_inl,
          stateDecompMatrix_inr_inr, Matrix.diagonal_apply_eq, α, β, v,
          Fintype.sum_sum_type, a, b]
        ring
      have hcs : ((4999 / 50010000 : ℝ) * a - (4999 / 10002 : ℝ) * b) ^ 2 ≤
          ((4999 / 50010000 : ℝ) ^ 2 + (4999 / 10002 : ℝ) ^ 2) * (a ^ 2 + b ^ 2) := by
        linarith [sq_nonneg ((4999 / 10002 : ℝ) * a + (4999 / 50010000 : ℝ) * b)]
      have hc : 2 * ((4999 / 50010000 : ℝ) ^ 2 + (4999 / 10002 : ℝ) ^ 2) ≤ (3 / 4 : ℝ) ^ 2 := by
        norm_num
      have hsum_nn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      rw [l2VecNorm_sq, l2VecNorm_sq]
      simp_rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      rw [h0, h1]
      calc
        ((4999 / 50010000 : ℝ) * a - (4999 / 10002 : ℝ) * b) ^ 2 +
            (-((4999 / 50010000 : ℝ) * a - (4999 / 10002 : ℝ) * b)) ^ 2
            = 2 * ((4999 / 50010000 : ℝ) * a - (4999 / 10002 : ℝ) * b) ^ 2 := by ring
        _ ≤ 2 * (((4999 / 50010000 : ℝ) ^ 2 + (4999 / 10002 : ℝ) ^ 2) * (a ^ 2 + b ^ 2)) := by
            gcongr
        _ = 2 * ((4999 / 50010000 : ℝ) ^ 2 + (4999 / 10002 : ℝ) ^ 2) * (a ^ 2 + b ^ 2) := by
            ring
        _ ≤ σ_C ^ 2 * (a ^ 2 + b ^ 2) := by dsimp only [σ_C]; gcongr
    have hnn := l2VecNorm_nonneg ((stateDecompMatrix Ctilde α β -
      (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y)
    nlinarith [hnn, l2VecNorm_nonneg y]
  have hproj : ∀ y : Fin 1 ⊕ Fin 1 → ℝ, l2VecNorm (fun i ↦ y (Sum.inl i)) ≤ 1 * l2VecNorm y := by
    intro y
    have hsq : (l2VecNorm (fun i ↦ y (Sum.inl i))) ^ 2 ≤ (l2VecNorm y) ^ 2 := by
      rw [l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (y (Sum.inr i)))]
    rw [one_mul]; nlinarith [l2VecNorm_nonneg (fun i ↦ y (Sum.inl i)), l2VecNorm_nonneg y]
  have hv_inl_l2 : l2VecNorm (fun i : Fin 1 ↦ v (Sum.inl i)) = 5000 / 5001 := by
    rw [l2VecNorm_def, Fin.sum_univ_one]
    simp only [v, Sum.elim_inl]
    rw [Real.sqrt_sq (by norm_num)]
  have hv_l2_sq : (l2VecNorm v) ^ 2 ≤ 1 := by
    rw [l2VecNorm_sq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [v]; norm_num
  have hT_le1 : sdOpNormT (n := 1) l2VecNorm l2VecNorm ≤ 1 := by
    rw [sdOpNormT_def]
    refine inducedOpNorm₂_l2_le_of_sq _ zero_le_one fun y ↦ ?_
    have hmul : (stateProjMatrix 1).mulVec y = fun i ↦ y (Sum.inl i) := by
      ext i; fin_cases i
      simp [stateProjMatrix_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hmul, one_pow, one_mul, l2VecNorm_sq, l2VecNorm_sq, Fintype.sum_sum_type]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (y (Sum.inr i)))]
  have hT_pos : 0 < sdOpNormT (n := 1) l2VecNorm l2VecNorm :=
    sdOpNormT_pos (n := 1) IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm
  have hQC_le : inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
      (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) ≤ 3 / 2 := by
    refine inducedOpNorm₂_l2_le_of_sq _ (by norm_num) fun y ↦ ?_
    let a := y (Sum.inl 0)
    let b := y (Sum.inr 0)
    have h0 : (((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) (Sum.inl 0) =
        (1 / 5001 : ℝ) * a - (5000 / 5001 : ℝ) * b := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, v,
        Fintype.sum_sum_type, a, b]
      ring
    have h1 : (((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)).mulVec y) (Sum.inr 0) =
        -((1 / 5001 : ℝ) * a - (5000 / 5001 : ℝ) * b) := by
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Matrix.one_apply, v,
        Fintype.sum_sum_type, a, b]
      ring
    have hcs : ((1 / 5001 : ℝ) * a - (5000 / 5001 : ℝ) * b) ^ 2 ≤
        ((1 / 5001 : ℝ) ^ 2 + (5000 / 5001 : ℝ) ^ 2) * (a ^ 2 + b ^ 2) := by
      linarith [sq_nonneg ((5000 / 5001 : ℝ) * a + (1 / 5001 : ℝ) * b)]
    have hc : 2 * ((1 / 5001 : ℝ) ^ 2 + (5000 / 5001 : ℝ) ^ 2) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    have hsum_nn : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    rw [l2VecNorm_sq, l2VecNorm_sq]
    simp_rw [Fintype.sum_sum_type, Fin.sum_univ_one]
    rw [h0, h1]
    calc
      ((1 / 5001 : ℝ) * a - (5000 / 5001 : ℝ) * b) ^ 2 +
          (-((1 / 5001 : ℝ) * a - (5000 / 5001 : ℝ) * b)) ^ 2
          = 2 * ((1 / 5001 : ℝ) * a - (5000 / 5001 : ℝ) * b) ^ 2 := by ring
      _ ≤ 2 * (((1 / 5001 : ℝ) ^ 2 + (5000 / 5001 : ℝ) ^ 2) * (a ^ 2 + b ^ 2)) := by gcongr
      _ = 2 * ((1 / 5001 : ℝ) ^ 2 + (5000 / 5001 : ℝ) ^ 2) * (a ^ 2 + b ^ 2) := by ring
      _ ≤ (3 / 2 : ℝ) ^ 2 * (a ^ 2 + b ^ 2) := by gcongr
  have hRT_le : inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1) ≤ 1 := by
    rw [show R * stateProjMatrix 1 = stateProjMatrix 1 by simp [R]]
    rwa [sdOpNormT_def] at hT_le1
  have hR1_eq0 : inducedOpNorm l2VecNorm (R - 1) = 0 := by
    have h0 : R - 1 = 0 := by simp [R]
    rw [h0]
    refine le_antisymm (inducedOpNorm₂_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm 0
      fun x _ ↦ by simp [IsVectorNorm.l2VecNorm.zero])
      (inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm 0)
  have huTv_val : ∑ i : Fin 1, u i * v (Sum.inl i) = 5000 / 5001 := by simp [u, v]
  have huTv_pos : 0 < ∑ i : Fin 1, u i * v (Sum.inl i) := by rw [huTv_val]; norm_num
  have hQC_nn : 0 ≤ inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
      (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) :=
    inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm _
  have hRT_nn : 0 ≤ inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1) :=
    inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm _
  have hQC_pos : 0 < inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
      (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)) := by
    let Q_C : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      1 - (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1)
    let e2 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    have he2 : l2VecNorm e2 = Real.sqrt 2 := by
      simp [l2VecNorm_def, e2, Fintype.sum_sum_type]; norm_num
    have hQe2 : Q_C.mulVec e2 = e2 := by
      ext a; cases a with
      | inl i =>
        fin_cases i
        simp [Q_C, e2, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
          Matrix.one_apply]
      | inr i =>
        fin_cases i
        simp [Q_C, e2, v, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.vecMulVec_apply,
          Matrix.one_apply]
        norm_num
    have hle := inducedOpNorm₂_mulVec_le IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm Q_C e2
    rw [hQe2, he2] at hle
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    change 0 < inducedOpNorm₂ l2VecNorm l2VecNorm Q_C
    by_contra! h0
    have hle0 := le_antisymm h0 hQC_nn
    rw [hle0, zero_mul] at hle
    linarith
  have hRT_pos : 0 < inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1) := by
    rw [show R * stateProjMatrix 1 = stateProjMatrix 1 by simp [R]]
    rwa [← sdOpNormT_def]
  have h1mR_val : (1 - σ_R ^ 2 : ℝ) = 3 / 4 := by dsimp [σ_R]; norm_num
  have h1mC_val : (1 - σ_C ^ 2 : ℝ) = 7 / 16 := by dsimp [σ_C]; norm_num
  have hc1_le : sdConst1 1 1 u v ≤ 2 := by rw [sdConst1_def, huTv_val]; norm_num
  have hc2_le : sdConst2 1 u v ≤ 3 := by rw [sdConst2_def, huTv_val]; simp [u]; norm_num
  have hc4_le : sdConst4 1 σ_R 1 l2VecNorm v ≤ 8 / 3 := by
    rw [sdConst4_def, hv_inl_l2]; dsimp only [σ_R]; norm_num
  have hc5_le : sdConst5 1 σ_R 1 l2VecNorm v ≤ 8 / 3 := by
    rw [sdConst5_def, hv_inl_l2]; dsimp only [σ_R]; norm_num
  have hc5_pos : 0 < sdConst5 1 σ_R 1 l2VecNorm v := by
    rw [sdConst5_def, hv_inl_l2]; dsimp only [σ_R]; norm_num
  have hc6_le : sdConst6 σ_R 1 (l2VecNorm : (Fin 1 → ℝ) → ℝ) l2VecNorm ≤ 4 / 3 := by
    rw [sdConst6_def]
    have hsq : (sdOpNormT (n := 1) l2VecNorm l2VecNorm) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hT_pos.le hT_le1 2).trans_eq (one_pow 2)
    have h4 : 4 * σ_R ^ 2 * 1 / (1 - σ_R ^ 2) = 4 / 3 := by dsimp [σ_R]; norm_num
    calc
      4 * σ_R ^ 2 * 1 * (sdOpNormT (n := 1) l2VecNorm l2VecNorm) ^ 2 / (1 - σ_R ^ 2)
          = (4 * σ_R ^ 2 * 1 / (1 - σ_R ^ 2)) *
              (sdOpNormT (n := 1) l2VecNorm l2VecNorm) ^ 2 := by ring
      _ ≤ (4 / 3) * 1 := by rw [h4]; gcongr
      _ = 4 / 3 := mul_one _
  have hc8_le : sdConst8 1 σ_C 1 R v ≤ 432 / 7 := by
    rw [sdConst8_def, Nat.cast_one]
    have h1 : (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hQC_nn hQC_le 2
    have h2 : (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hRT_nn hRT_le 2).trans_eq (one_pow 2)
    rw [h1mC_val]
    calc
      12 * 1 ^ 2 * 1 ^ 4 * (inducedOpNorm l2VecNorm _) ^ 2 *
          (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 *
          (l2VecNorm v) ^ 2 / (7 / 16)
          ≤ 12 * 1 ^ 2 * 1 ^ 4 * (3 / 2 : ℝ) ^ 2 * 1 * 1 / (7 / 16) := by gcongr
      _ = 432 / 7 := by norm_num
  have hc9_le : sdConst9 1 σ_C 1 R v ≤ 432 / 7 := by
    rw [sdConst9_def, Nat.cast_one, hR1_eq0]
    have h1 : (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hQC_nn hQC_le 2
    have h2 : (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hRT_nn hRT_le 2).trans_eq (one_pow 2)
    have hmul : (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 *
        (l2VecNorm v) ^ 2 ≤ 1 := by
      simpa using mul_le_mul h2 hv_l2_sq (sq_nonneg _) zero_le_one
    have hbr_nn : 0 ≤ 3 * (1 : ℝ) ^ 2 * 0 ^ 2 + 6 * 1 ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 *
        (l2VecNorm v) ^ 2 / 1 := by positivity
    have hbr_le : 3 * (1 : ℝ) ^ 2 * 0 ^ 2 + 6 * 1 ^ 2 *
        (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 *
        (l2VecNorm v) ^ 2 / 1 ≤ 6 := by linarith
    rw [h1mC_val]
    calc
      2 * 1 ^ 2 * (inducedOpNorm l2VecNorm _) ^ 2 / (7 / 16) * _
          ≤ 2 * 1 ^ 2 * (3 / 2 : ℝ) ^ 2 / (7 / 16) * 6 := by gcongr
      _ = 432 / 7 := by norm_num
  have hc10_le : sdConst10 1 σ_C 1 R v ≤ 216 / 7 := by
    rw [sdConst10_def, Nat.cast_one]
    have h1 : (inducedOpNorm l2VecNorm ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) -
        (1 / (1 : ℝ)) • Matrix.vecMulVec v (fun _ ↦ 1))) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hQC_nn hQC_le 2
    have h2 : (inducedOpNorm₂ l2VecNorm l2VecNorm (R * stateProjMatrix 1)) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hRT_nn hRT_le 2).trans_eq (one_pow 2)
    rw [h1mC_val]
    calc
      6 * 1 ^ 2 * 1 ^ 2 * (inducedOpNorm l2VecNorm _) ^ 2 *
          (inducedOpNorm₂ l2VecNorm l2VecNorm _) ^ 2 / (7 / 16)
          ≤ 6 * 1 ^ 2 * 1 ^ 2 * (3 / 2 : ℝ) ^ 2 * 1 / (7 / 16) := by gcongr
      _ = 216 / 7 := by norm_num
  have hc10_pos : 0 < sdConst10 1 σ_C 1 R v := by
    rw [sdConst10_def, Nat.cast_one, h1mC_val]; positivity
  have hc1_nn : 0 ≤ sdConst1 1 1 u v := by simp only [sdConst1_def]; positivity
  have hc2_nn : 0 ≤ sdConst2 1 u v := by simp only [sdConst2_def]; positivity
  have hc4_nn : 0 ≤ sdConst4 1 σ_R 1 l2VecNorm v := by simp only [sdConst4_def]; positivity
  have hc6_pos : 0 < sdConst6 σ_R 1 (l2VecNorm : (Fin 1 → ℝ) → ℝ) l2VecNorm := by
    rw [sdConst6_def, h1mR_val]; positivity
  have hc8_nn : 0 ≤ sdConst8 1 σ_C 1 R v := by simp only [sdConst8_def, h1mC_val]; positivity
  have hc9_pos : 0 < sdConst9 1 σ_C 1 R v := by
    have hv_pos : 0 < l2VecNorm v := IsVectorNorm.l2VecNorm.pos_of_ne_zero fun h0 ↦ by
      have := congrFun h0 (Sum.inl 0); simp [v] at this
    have hR1_nn : 0 ≤ inducedOpNorm l2VecNorm (R - 1) :=
      inducedOpNorm₂_nonneg IsVectorNorm.l2VecNorm IsVectorNorm.l2VecNorm _
    rw [sdConst9_def, Nat.cast_one, h1mC_val]
    positivity
  have hd2_pos : 0 < sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v := by
    rw [sdStepBoundD2_def, Nat.cast_one, h1mR_val, h1mC_val]
    positivity
  have hd1_le : sdStepBoundD1 1 1 σ_R σ_C 1 1 R l2VecNorm l2VecNorm u v ≤ 166 := by
    rw [sdStepBoundD1_def]
    have h1 : sdConst1 1 1 u v * sdConst6 σ_R 1 (l2VecNorm : (Fin 1 → ℝ) → ℝ) l2VecNorm *
        sdConst8 1 σ_C 1 R v ≤ 2 * (4 / 3) * (432 / 7) := by
      have hc6_nn := hc6_pos.le
      gcongr
    linarith
  have hd2_le : sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v ≤ 720 := by
    rw [sdStepBoundD2_def, Nat.cast_one, huTv_val]
    have h1mR_half : (1 - σ_R ^ 2) / 2 = 3 / 8 := by rw [h1mR_val]; norm_num
    have h1mC_half : (1 - σ_C ^ 2) / 2 = 7 / 32 := by rw [h1mC_val]; norm_num
    rw [h1mR_half, h1mC_half]
    have hc6_nn := hc6_pos.le
    have hc9_nn := hc9_pos.le
    have hterm1 : sdConst2 1 u v * sdConst4 1 σ_R 1 l2VecNorm v * sdConst9 1 σ_C 1 R v ≤
        3 * (8 / 3) * (432 / 7) := by gcongr
    have hterm2 : (3 / 8 : ℝ) * sdConst2 1 u v * sdConst8 1 σ_C 1 R v ≤
        (3 / 8) * 3 * (432 / 7) := by gcongr
    have hterm3 : (7 / 32 : ℝ) * sdConst1 1 1 u v * sdConst4 1 σ_R 1 l2VecNorm v ≤
        (7 / 32) * 2 * (8 / 3) := by gcongr
    have hterm4 : (5000 / 5001 : ℝ) * 1 *
        sdConst6 σ_R 1 (l2VecNorm : (Fin 1 → ℝ) → ℝ) l2VecNorm *
        sdConst9 1 σ_C 1 R v / 1 ≤ 1 * 1 * (4 / 3) * (432 / 7) / 1 := by
      gcongr; norm_num
    linarith
  have hd3_val : sdStepBoundD3 1 σ_R σ_C u v = (5000 / 5001 : ℝ) * 1 / 18 * (3 / 4) * (7 / 16) := by
    rw [sdStepBoundD3_def, Nat.cast_one, huTv_val, h1mR_val, h1mC_val]; norm_num
  have hη_eff : effStepSize η u v < 1 / ((1 : ℝ) + 1) := by
    rw [effStepSize_def, Nat.cast_one, huTv_val]; dsimp [η]; norm_num
  have hηR : 6 * sdConst5 1 σ_R 1 l2VecNorm v * η ^ 2 < 1 - σ_R ^ 2 := by
    have h1 : 6 * sdConst5 1 σ_R 1 l2VecNorm v * η ^ 2 ≤ 6 * (8 / 3) * (1 / 400) ^ 2 := by
      dsimp [η]; gcongr
    rw [h1mR_val]; linarith
  have hηC : 6 * sdConst10 1 σ_C 1 R v * η ^ 2 < 1 - σ_C ^ 2 := by
    have h1 : 6 * sdConst10 1 σ_C 1 R v * η ^ 2 ≤ 6 * (216 / 7) * (1 / 400) ^ 2 := by
      dsimp [η]; gcongr
    rw [h1mC_val]; linarith
  have hηPoly : sdStepBoundD1 1 1 σ_R σ_C 1 1 R l2VecNorm l2VecNorm u v * η ^ 4 +
      sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v * η ^ 2 <
      sdStepBoundD3 1 σ_R σ_C u v := by
    have hlt1 : sdStepBoundD1 1 1 σ_R σ_C 1 1 R l2VecNorm l2VecNorm u v * η ^ 4 +
        sdStepBoundD2 1 1 σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v * η ^ 2 ≤
        166 * (1 / 400) ^ 4 + 720 * (1 / 400) ^ 2 := by dsimp [η]; gcongr
    rw [hd3_val]; linarith
  obtain ⟨hη_sb, hη_465⟩ := lt_sdStepBound_of_poly zero_lt_one zero_lt_one (by norm_num [σ_R])
    (by norm_num [σ_R]) (by norm_num [σ_C]) (by norm_num [σ_C]) zero_le_one R
    (l2VecNorm : (Fin 1 → ℝ) → ℝ) (l2VecNorm : (Fin 1 ⊕ Fin 1 → ℝ) → ℝ) u v huTv_pos
    hη_eff hc5_pos hc10_pos hd2_pos hηR hηC hηPoly
  refine ⟨hCost0, hValid, hRoot, fun _ ↦ zero_le_one,
    fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp,
    by simp, fun a ↦ by cases a <;> norm_num [v], fun a ↦ ?_,
    by simp [Fintype.sum_sum_type]; norm_num, huTv_pos,
    IsVectorNorm.l2VecNorm, IsVectorNorm.l2VecNorm, hcontrR, hcontrC, hproj,
    fun _ ↦ zero_lt_one, by norm_num [η], by norm_num [η], hη_eff, hη_465, hη_sb, ?_⟩
  · cases a with
    | inl i => fin_cases i; simp [Fintype.sum_sum_type]; norm_num
    | inr i => fin_cases i; simp [Fintype.sum_sum_type]; norm_num
  · intro hCost
    have hopt0 : optimalPoint hCost = 0 := ridgeCost_zero_optimalPoint hCost
    have hθ_pos : ∀ i : Fin 1, 0 < θ i := fun _ ↦ zero_lt_one
    have _ := isProbabilityMeasure_noiseHorizonMeasure (p := 1) hθ_pos 1
    have hV00 : ∫ ξ : Fin 2 → StepVec 1 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 0 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 0 := by
      have h0 (ξ : Fin 2 → StepVec 1 1) : sdLyapVec hCost R Ctilde α β η 0 0 0
          l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 0 = 0 := by
        rw [sdLyapVec_def, hopt0]
        simp [sdPushPullTraj_zero, weightedAvgX_def]
      simp_rw [h0, integral_zero]
    have hV01 : ∫ ξ : Fin 2 → StepVec 1 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 1 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 0 := by
      have h0 (ξ : Fin 2 → StepVec 1 1) : sdLyapVec hCost R Ctilde α β η 0 0 0
          l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 1 = 0 := by
        rw [sdLyapVec_def]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sdPushPullTraj_zero,
          weightedAvgX_def]
        simp [inducedMatNorm_def, l2VecNorm_def]
      simp_rw [h0, integral_zero]
    have hyt0 (ξ : Fin 2 → StepVec 1 1) :
        gradDiffTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 0 =
          Sum.elim (ξ 0) (fun _ ↦ 0) := by
      ext a r
      cases a with
      | inl i =>
        fin_cases i
        simp [gradDiffTraj_def, stackedY_def, sdPushPullTraj_succ, sdPushPullTraj_zero,
          sdPushPullStep_def, extendHorizonNoise_def]
      | inr i =>
        fin_cases i
        simp [gradDiffTraj_def, stackedY_def, sdPushPullTraj_succ, sdPushPullTraj_zero,
          sdPushPullStep_def, g, ridgeCostGrad_def]
    have hV02 : ∫ ξ : Fin 2 → StepVec 1 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 0 2 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 4 / 5001 ^ 2 := by
      have hfn (ξ : Fin 2 → StepVec 1 1) :
          sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
            (extendHorizonNoise ξ) 0 2 =
          (2 / 5001 ^ 2 : ℝ) * ‖∑ j : Fin 1, (1 : ℝ) • ξ 0 j‖ ^ 2 := by
        rw [sdLyapVec_def]
        simp only [Matrix.cons_val_two]
        change (inducedMatNorm l2VecNorm (fun a ↦ gradDiffTraj R Ctilde α β g η 0 0 0
          (extendHorizonNoise ξ) 0 a - v a • avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
            (extendHorizonNoise ξ) 0))) ^ 2 = _
        rw [inducedMatNorm_l2_sq, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
        have hybar : avgGradTrack (gradDiffTraj R Ctilde α β g η 0 0 0
            (extendHorizonNoise ξ) 0) = ξ 0 0 := by
          rw [avgGradTrack_def, hyt0]
          simp [Fintype.sum_sum_type]
        rw [hybar, hyt0]
        simp only [v, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_one, one_smul, zero_sub]
        have hsub : ξ 0 0 - (5000 / 5001 : ℝ) • ξ 0 0 = (1 / 5001 : ℝ) • ξ 0 0 := by
          rw [show (1 / 5001 : ℝ) = 1 - 5000 / 5001 by norm_num, sub_smul, one_smul]
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5001)]
        ring
      simp_rw [hfn]
      rw [integral_const_mul, integral_noiseHorizon1_eval (p := 1) hθ_pos 0
        (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (fun _ ↦ 1)),
        integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (fun _ ↦ 1)]
      simp [θ]; norm_num
    have hV10 : ∫ ξ : Fin 2 → StepVec 1 1, sdLyapVec hCost R Ctilde α β η 0 0 0
        l2VecNorm l2VecNorm u v (extendHorizonNoise ξ) 1 0 ∂
        (noiseHorizonMeasure (p := 1) θ 1) = 2 * η ^ 2 := by
      have hfn (ξ : Fin 2 → StepVec 1 1) :
          sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
            (extendHorizonNoise ξ) 1 0 =
          η ^ 2 * ‖∑ j : Fin 1, (1 : ℝ) • ξ 0 j‖ ^ 2 := by
        have hx1 : (sdPushPullTraj R Ctilde α β g η 0 0 0 (extendHorizonNoise ξ) 1).1 0 =
            (-η) • ξ 0 0 := by
          ext r
          simp [sdPushPullTraj_succ, sdPushPullTraj_zero, sdPushPullStep_def,
            extendHorizonNoise_def, R, Matrix.one_apply]
        dsimp only [g] at hx1
        rw [sdLyapVec_def, hopt0]
        simp only [Matrix.cons_val_zero, weightedAvgX_def, sub_zero, Nat.cast_one,
          Fin.sum_univ_one, u]
        rw [hx1]
        simp only [one_div, inv_one, one_smul]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num [η]), mul_pow]
      simp_rw [hfn]
      rw [integral_const_mul, integral_noiseHorizon1_eval (p := 1) hθ_pos 0
        (integrable_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (fun _ ↦ 1)),
        integral_linComb_norm_sq_noiseStepMeasure (p := 1) hθ_pos (fun _ ↦ 1)]
      simp [θ]; ring
    have hrhs_eq :
        ((sdTransitionMatrix 1 1 η σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v).mulVec
          (fun j ↦ ∫ ξ, sdLyapVec hCost R Ctilde α β η 0 0 0 l2VecNorm l2VecNorm u v
            (extendHorizonNoise ξ) 0 j ∂(noiseHorizonMeasure (p := 1) θ 1))) 0 +
          sdConst3 1 1 u v * η ^ 2 * (Finset.univ.sup' Finset.univ_nonempty θ) ^ 2 =
        (5001 / 2500 : ℝ) * η * (4 / 5001 ^ 2) + 2 * (5000 / 5001 : ℝ) ^ 2 * η ^ 2 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hV00, hV01, hV02]
      have h02 : sdTransitionMatrix 1 1 η σ_R σ_C 1 1 1 R l2VecNorm l2VecNorm u v 0 2 =
          sdConst2 1 u v * η := by simp [sdTransitionMatrix_def]
      rw [h02, sdConst2_def, sdConst3_def, huTv_val]
      simp only [u, θ, Nat.cast_one, Fin.sum_univ_one, Finset.sup'_const]
      norm_num
    have hlt : (5001 / 2500 : ℝ) * η * (4 / 5001 ^ 2) + 2 * (5000 / 5001 : ℝ) ^ 2 * η ^ 2 <
        2 * η ^ 2 := by dsimp [η]; norm_num
    rw [hV10, hrhs_eq]
    exact ⟨hlt, not_le_of_gt hlt⟩

end Row0Counterexample

end Papers.arxiv_2107_04370
