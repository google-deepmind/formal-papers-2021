module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Papers.arxiv_2106_10022.Algorithm
public import Papers.arxiv_2106_10022.UnboundedOracle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2106_10022.Convergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Homogeneous Gaussian-Oracle Convergence Bounds for LocalAdaSEG

This module formalizes the unbounded light-tailed stochastic gradient oracle extension (Remark 2)
for `LocalAdaSEG` from Luofeng Liao, Li Shen, Jia Duan, Mladen Kolar, and Dacheng Tao, *"Local
AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization"* (`arXiv:2106.10022v2`), under
standard Lean axioms:

1. **Threshold scaling (`add_unboundedGradThreshold_le_two_mul`)**: proves
   `G_inf + G_{T,δ} ≤ 2 * G_{T,δ}` for `M > 0`, `T > 0`, `0 < δ < 1`.
2. **Nonsmooth unbounded-oracle bounds**: `remark_unbounded_nonsmooth_setIntegral` and
   `remark_unbounded_nonsmooth_cond` bound the set integral and conditional expectation `μ[|E]`
   over `unboundedGoodEvent` (`μ.real E ≥ 1 - δ`) for `α = 1`.
3. **Smooth unbounded-oracle bounds**: `remark_unbounded_smooth_setIntegral` and
   `remark_unbounded_smooth_cond` bound the set integral and conditional expectation `μ[|E]` over
   `unboundedGoodEvent` (`μ.real E ≥ 1 - δ`) for `α = (√M)⁻¹` without polynomial `γ` on `σ`.

## Main declarations

- `add_unboundedGradThreshold_le_two_mul`
- `remark_unbounded_nonsmooth_setIntegral`, `remark_unbounded_nonsmooth_cond`
- `remark_unbounded_smooth_setIntegral`, `remark_unbounded_smooth_cond`

## Source correspondence

Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):

- Section 3.3, Remark 2 and Appendix B.1.

## Formalization Notes

Inherits the verified nonsmooth and smooth rate repairs from `Convergence.lean` and the exact
Gaussian concentration bound from `UnboundedOracle.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2106_10022

section Remark2UnboundedOracle

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ G_inf σ δ L : ℝ} {K R M : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}

/-- Comparison bound `G_inf + G_{T, δ} ≤ 2 * G_{T, δ}` showing the effective trajectory gradient
bound on `unboundedGoodEvent` is at most twice `unboundedGradThreshold`. -/
theorem add_unboundedGradThreshold_le_two_mul {T : ℕ}
    (hG_inf : 0 ≤ G_inf) (hM : 0 < M) (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    G_inf + unboundedGradThreshold G_inf M T δ ≤ 2 * unboundedGradThreshold G_inf M T δ := by
  have h1MT : (1 : ℝ) ≤ (M : ℝ) * (T : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM) (by exact_mod_cast hT)
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog4 : 1 < Real.log (4 * (M * T : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hsqrt1 : 1 ≤ Real.sqrt (2 * Real.log (4 * (M * T : ℝ))) :=
    Real.one_le_sqrt.mpr (by linarith)
  have h2δ : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hsqrt2_nn : 0 ≤ Real.sqrt (2 * Real.log (2 / δ)) := Real.sqrt_nonneg _
  have hle : G_inf ≤ unboundedGradThreshold G_inf M T δ := by
    rw [unboundedGradThreshold_def]
    calc G_inf = G_inf * 1 := (mul_one G_inf).symm
      _ ≤ G_inf *
          (Real.sqrt (2 * Real.log (4 * (M * T : ℝ))) + Real.sqrt (2 * Real.log (2 / δ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hG_inf
  linarith

variable [BorelSpace X] [BorelSpace Y]

/-- **Remark 2 (Unbounded Nonsmooth Set-Integral Bound)**: on `unboundedGoodEvent`, `LocalAdaSEG`
with `α = 1` satisfies the nonsmooth duality-gap bound with `G` replaced by
`G_eff = G_inf + unboundedGradThreshold G_inf M T δ`. -/
theorem remark_unbounded_nonsmooth_setIntegral
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG_inf : 0 < G_inf) (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (hσ : O.HasBoundedVariance σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (hErrIndep : iIndepFun
      (fun q : ↥((Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ 1 K R G_inf ξ q.1) μ)
    (hErrLaw : ∀ q ∈ (Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ 1 K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ) :
    let T : ℕ := K * R
    let G_eff : ℝ := G_inf + unboundedGradThreshold G_inf M T δ
    let γ : ℝ := guessRatio G_eff G₀
    let D : ℝ := P.domRadius
    let E : Set Ω := unboundedGoodEvent P O G₀ 1 K R G_inf T δ ξ
    ∫ ω in E, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ ≤
      (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) +
        5 * γ * G_eff * D / T +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          G_eff * D / Real.sqrt T := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set T : ℕ := K * R
  set G_eff : ℝ := G_inf + unboundedGradThreshold G_inf M T δ
  set E : Set Ω := unboundedGoodEvent P O G₀ 1 K R G_inf T δ ξ
  have hE_meas : MeasurableSet E := measurableSet_unboundedGoodEvent P O G₀ 1 K R G_inf T δ hMeas
  have hE_prob := probReal_unboundedGoodEvent_ge P O G₀ 1 K R hG_inf hM hT hδ0 hδ1 hErrIndep hErrLaw
  have hEc_le : μ.real Eᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hE_meas]
    linarith
  have hGeff_pos : 0 < G_eff :=
    add_pos hG_inf (unboundedGradThreshold_pos hG_inf hM hT hδ0 hδ1)
  have hAE : ∀ᵐ ω ∂μ, ω ∈ E → ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖ ≤ G_eff ∧
        ‖extGrad P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖ ≤ G_eff :=
    Filter.Eventually.of_forall fun ω hω t ht m ↦
      norm_grads_le_of_mem_unboundedGoodEvent P O G₀ 1 K R hG₀ one_pos hGradOp hω ht m
  have hcore := setIntegral_dualGap_nonsmooth_le (P := P) (O := O) (G₀ := G₀) (K := K) (R := R)
    hG₀ hK hR hM hGeff_pos hσ hMeas hIndep hLaw hE_meas hEc_le hAE
  dsimp only at hcore ⊢
  have h1γ := one_le_guessRatio hGeff_pos hG₀
  have hdet_nn : 0 ≤ 5 * guessRatio G_eff G₀ * G_eff * P.domRadius / T +
      (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * guessRatio G_eff G₀ ^ 2 +
        2 * Real.log (1 + guessRatio G_eff G₀ ^ 2 * T))) * G_eff * P.domRadius / Real.sqrt T := by
    have := P.domRadius_pos
    have hlog_nn : 0 ≤ Real.log (1 + guessRatio G_eff G₀ ^ 2 * T) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    positivity
  have hμE_le : μ.real E ≤ 1 :=
    (measureReal_mono (μ := μ) (Set.subset_univ E)).trans_eq (by simp)
  have hmul : μ.real E * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hμE_le hdet_nn
  linarith

/-- **Remark 2 (Unbounded Nonsmooth Conditional Expectation Bound)**: conditional expected duality
gap `∫ ω, P.dualGap (...) ∂μ[|E]` on `E = unboundedGoodEvent ...` (`μ.real E ≥ 1 - δ`). -/
theorem remark_unbounded_nonsmooth_cond
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG_inf : 0 < G_inf) (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (hσ : O.HasBoundedVariance σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (hErrIndep : iIndepFun
      (fun q : ↥((Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ 1 K R G_inf ξ q.1) μ)
    (hErrLaw : ∀ q ∈ (Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ 1 K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ) :
    let T : ℕ := K * R
    let G_eff : ℝ := G_inf + unboundedGradThreshold G_inf M T δ
    let γ : ℝ := guessRatio G_eff G₀
    let D : ℝ := P.domRadius
    let E : Set Ω := unboundedGoodEvent P O G₀ 1 K R G_inf T δ ξ
    ∫ ω, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ[|E] ≤
      (1 - δ)⁻¹ * ((1 + Real.sqrt δ) * Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) +
        5 * γ * G_eff * D / T +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          G_eff * D / Real.sqrt T) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set E : Set Ω := unboundedGoodEvent P O G₀ 1 K R G_inf (K * R) δ ξ
  have hE_prob := probReal_unboundedGoodEvent_ge P O G₀ 1 K R hG_inf hM hT hδ0 hδ1 hErrIndep hErrLaw
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hinv_le : (μ.real E)⁻¹ ≤ (1 - δ)⁻¹ := inv_anti₀ h1δ_pos hE_prob
  have hset := remark_unbounded_nonsmooth_setIntegral hG₀ hK hR hM hG_inf hGradOp hσ hδ0 hδ1
    hMeas hIndep hLaw hErrIndep hErrLaw
  dsimp only at hset ⊢
  have hcond_eq : ∫ ω, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ[|E] =
      (μ.real E)⁻¹ * ∫ ω in E, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      Measure.real_def]
  have hint_nn : 0 ≤ ∫ ω in E, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ :=
    setIntegral_nonneg (measurableSet_unboundedGoodEvent P O G₀ 1 K R G_inf (K * R) δ hMeas)
      fun ω _ ↦ P.dualGap_nonneg (localAdaSEG_mem_domZ P O G₀ 1 hK hR hM _)
  rw [hcond_eq]
  exact mul_le_mul hinv_le hset hint_nn (inv_nonneg.mpr h1δ_pos.le)

/-- **Remark 2 (Unbounded Smooth Set-Integral Bound)**: on `unboundedGoodEvent`, `LocalAdaSEG`
with `α = (√M)⁻¹` satisfies the smooth duality-gap bound with `G` replaced by
`G_eff = G_inf + unboundedGradThreshold G_inf M T δ`. -/
theorem remark_unbounded_smooth_setIntegral
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG_inf : 0 < G_inf) (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (hErrIndep : iIndepFun
      (fun q : ↥((Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ (Real.sqrt M)⁻¹ K R G_inf ξ q.1) μ)
    (hErrLaw : ∀ q ∈ (Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ (Real.sqrt M)⁻¹ K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ) :
    let T : ℕ := K * R
    let G_eff : ℝ := G_inf + unboundedGradThreshold G_inf M T δ
    let γ : ℝ := guessRatio G_eff G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (Real.sqrt M)⁻¹
    let E : Set Ω := unboundedGoodEvent P O G₀ α K R G_inf T δ ξ
    ∫ ω in E, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      ((1 + Real.sqrt δ) * Real.sqrt 2 +
          2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        σ * D / Real.sqrt ((M : ℝ) * T) +
        12 * D * Real.sqrt M * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩ / T +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * L / (Real.sqrt M * G₀)))) +
        (37 * γ * Real.sqrt M + 8 * Real.sqrt 2 * (1 + 3 * Real.log γ)) * G_eff * D / T := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set T : ℕ := K * R
  set G_eff : ℝ := G_inf + unboundedGradThreshold G_inf M T δ
  set α : ℝ := (Real.sqrt M)⁻¹
  set E : Set Ω := unboundedGoodEvent P O G₀ α K R G_inf T δ ξ
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hα_pos : 0 < α := inv_pos.mpr hsqrtM_pos
  have hE_meas : MeasurableSet E := measurableSet_unboundedGoodEvent P O G₀ α K R G_inf T δ hMeas
  have hE_prob := probReal_unboundedGoodEvent_ge P O G₀ α K R hG_inf hM hT hδ0 hδ1 hErrIndep hErrLaw
  have hEc_le : μ.real Eᶜ ≤ δ := by
    rw [probReal_compl_eq_one_sub hE_meas]
    linarith
  have hthr_nn : 0 ≤ unboundedGradThreshold G_inf M T δ :=
    unboundedGradThreshold_nonneg hG_inf.le M T δ
  have hGeff_pos : 0 < G_eff :=
    add_pos hG_inf (unboundedGradThreshold_pos hG_inf hM hT hδ0 hδ1)
  have hGradOp' : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_eff := fun z hz ↦
    (hGradOp z hz).trans (le_add_of_nonneg_right hthr_nn)
  have hAE : ∀ᵐ ω ∂μ, ω ∈ E → ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G_eff ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G_eff :=
    Filter.Eventually.of_forall fun ω hω t ht m ↦
      norm_grads_le_of_mem_unboundedGoodEvent P O G₀ α K R hG₀ hα_pos hGradOp hω ht m
  have hcore := setIntegral_dualGap_smooth_le (P := P) (O := O) (G₀ := G₀) (K := K) (R := R)
    hG₀ hK hR hM hGeff_pos hσ hsm hMeas hIndep hLaw hE_meas hEc_le hGradOp' hAE
  dsimp only at hcore ⊢
  have hL_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  have h1γ := one_le_guessRatio hGeff_pos hG₀
  have hdet_nn : 0 ≤ (5 * L * P.domRadius ^ 2 / (2 * ((M : ℝ) * T))) *
        (6 * guessRatio G_eff G₀ ^ 2 +
          4 * Real.log (max 1 (2 * P.domRadius * L / (Real.sqrt M * G₀)))) +
      37 * guessRatio G_eff G₀ * Real.sqrt M * G_eff * P.domRadius / T := by
    have := P.domRadius_pos
    have hlog_nn : 0 ≤ Real.log (max 1 (2 * P.domRadius * L / (Real.sqrt M * G₀))) :=
      Real.log_nonneg (le_max_left _ _)
    positivity
  have hμE_le : μ.real E ≤ 1 :=
    (measureReal_mono (μ := μ) (Set.subset_univ E)).trans_eq (by simp)
  have hmul : μ.real E * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hμE_le hdet_nn
  have hcomb :
      37 * guessRatio G_eff G₀ * Real.sqrt M * G_eff * P.domRadius / (T : ℝ) +
        8 * Real.sqrt 2 * (1 + 3 * Real.log (guessRatio G_eff G₀)) * G_eff * P.domRadius /
          (T : ℝ) =
      (37 * guessRatio G_eff G₀ * Real.sqrt M +
          8 * Real.sqrt 2 * (1 + 3 * Real.log (guessRatio G_eff G₀))) *
        G_eff * P.domRadius / (T : ℝ) := by
    ring
  linarith

/-- **Remark 2 (Unbounded Smooth Conditional Expectation Bound)**: conditional expected duality gap
`∫ ω, P.dualGap (...) ∂μ[|E]` on `E = unboundedGoodEvent ...` (`μ.real E ≥ 1 - δ`). -/
theorem remark_unbounded_smooth_cond
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG_inf : 0 < G_inf) (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G_inf)
    (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (hErrIndep : iIndepFun
      (fun q : ↥((Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool)) ↦
        normalizedIterGradErr P O G₀ (Real.sqrt M)⁻¹ K R G_inf ξ q.1) μ)
    (hErrLaw : ∀ q ∈ (Finset.range (K * R) ×ˢ (Finset.univ : Finset (Fin M))) ×ˢ
        (Finset.univ : Finset Bool),
      HasLaw (normalizedIterGradErr P O G₀ (Real.sqrt M)⁻¹ K R G_inf ξ q)
        ((gaussianReal 0 1).map abs) μ) :
    let T : ℕ := K * R
    let G_eff : ℝ := G_inf + unboundedGradThreshold G_inf M T δ
    let γ : ℝ := guessRatio G_eff G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (Real.sqrt M)⁻¹
    let E : Set Ω := unboundedGoodEvent P O G₀ α K R G_inf T δ ξ
    ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ[|E] ≤
      (1 - δ)⁻¹ * (((1 + Real.sqrt δ) * Real.sqrt 2 +
            2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
          σ * D / Real.sqrt ((M : ℝ) * T) +
        12 * D * Real.sqrt M * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩ / T +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * L / (Real.sqrt M * G₀)))) +
        (37 * γ * Real.sqrt M + 8 * Real.sqrt 2 * (1 + 3 * Real.log γ)) * G_eff * D / T) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set α : ℝ := (Real.sqrt M)⁻¹
  set E : Set Ω := unboundedGoodEvent P O G₀ α K R G_inf (K * R) δ ξ
  have hE_prob := probReal_unboundedGoodEvent_ge P O G₀ α K R hG_inf hM hT hδ0 hδ1 hErrIndep hErrLaw
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hinv_le : (μ.real E)⁻¹ ≤ (1 - δ)⁻¹ := inv_anti₀ h1δ_pos hE_prob
  have hset := remark_unbounded_smooth_setIntegral hG₀ hK hR hM hG_inf hGradOp hσ hsm hδ0 hδ1
    hMeas hIndep hLaw hErrIndep hErrLaw
  dsimp only at hset ⊢
  have hcond_eq : ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ[|E] =
      (μ.real E)⁻¹ * ∫ ω in E, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      Measure.real_def]
  have hint_nn : 0 ≤ ∫ ω in E, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ :=
    setIntegral_nonneg (measurableSet_unboundedGoodEvent P O G₀ α K R G_inf (K * R) δ hMeas)
      fun ω _ ↦ P.dualGap_nonneg (localAdaSEG_mem_domZ P O G₀ α hK hR hM _)
  rw [hcond_eq]
  exact mul_le_mul hinv_le hset hint_nn (inv_nonneg.mpr h1δ_pos.le)

end Remark2UnboundedOracle

end Papers.arxiv_2106_10022
