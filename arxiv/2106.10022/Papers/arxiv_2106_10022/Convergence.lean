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
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2106_10022.StepBounds
import Papers.arxiv_2106_10022.StochasticAnalysis
import Papers.arxiv_2106_10022.StochasticRepairedNoise
import Papers.arxiv_2106_10022.DoublingNoiseBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Duality-Gap Convergence Theorems for LocalAdaSEG

This module proves the nonsmooth and smooth expected duality-gap convergence theorems and the
slow-gradient-growth corollary for `LocalAdaSEG` from Luofeng Liao, Li Shen, Jia Duan, Mladen
Kolar, and Dacheng Tao, *"Local AdaGrad-Type Algorithm for Stochastic Convex-Concave Optimization"*
(`arXiv:2106.10022v2`), under standard Lean axioms:

1. **Event-restricted & full nonsmooth convergence (Theorem 1)**: `setIntegral_dualGap_nonsmooth_le`
   bounds the set integral of `dualGap` over any measurable event on which pathwise stochastic
   gradients satisfy `≤ G`, and `theorem_nonsmooth` / `theorem_nonsmooth_rate` deduce the full
   expectation bound `O(σ D / √(M T) + γ G D √(log(1 + γ² T)) / √T)` for `α = 1`.
2. **Event-restricted and full smooth convergence (Theorem 2)**: `setIntegral_dualGap_smooth_le` and
   `theorem_smooth` assemble the smooth convergence rate with `α = (√M)⁻¹`, eliminating any
   polynomial `γ` factor on the stochastic variance term `σ`.
3. **Slow gradient growth (Remark 1)**: `remark_slow_gradient_growth` and
   `theorem_smooth_slow_gradient_growth` specialize Theorem 2 under `cumGradNorm ≤ C_V T^b`
   (`0 < b < 1 / 2`).

## Main declarations

- `ae_midGrad_extGrad_norm_le`, `setIntegral_step1_noise_le`
- `setIntegral_dualGap_nonsmooth_le`, `theorem_nonsmooth`, `theorem_nonsmooth_rate`
- `setIntegral_dualGap_smooth_le`, `theorem_smooth`
- `remark_slow_gradient_growth`, `theorem_smooth_slow_gradient_growth`

## Source correspondence

Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):

- Section 3.3: Theorem 1, Theorem 2
  (`\label{thm:smooth}`, `\eqref{eq:bound2}`), and Remark 1.
- Appendix C.1 and Appendix C.2.

## Formalization Notes

Incorporates the verified repairs from `StepBounds.lean` and `DoublingNoiseBounds.lean`: factor
`4 D²` in Step 3 telescoping, stopping-time threshold `1 / (2 L) ≤ η`, sign-repaired
`repairedSmoothNoiseTerm`, doubling split eliminating polynomial `γ` on `σ`, and `max 1 (...)`
in `termCHead`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2106_10022

section SharedHelpers

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ α : ℝ} {K R M : ℕ}

private def horizonCoords_conv (M T : ℕ) : Finset (ℕ × Fin M × Bool) :=
  Finset.range T ×ˢ ((Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset Bool))

/-- Almost-sure pathwise gradient bound up to horizon `T`: if `O.IsBounded G` and every oracle
coordinate `ξ q` has law `O.law`, then a.e. every `midGrad` and `extGrad` for `t < T` has norm at
most `G`. -/
theorem ae_midGrad_extGrad_norm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ × Fin M × Bool → Ω → Ξ} (hG₀ : 0 < G₀) (hα : 0 < α)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {G : ℝ} (hG : O.IsBounded G) (T : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t < T, ∀ m : Fin M,
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
  obtain ⟨_, hG_ae⟩ := (O.isBounded_iff G).mp hG
  have hae : ∀ᵐ ω ∂μ,
      ∀ q ∈ horizonCoords_conv M T, ∀ z ∈ P.domZ, ‖O.eval z (ξ q ω)‖ ≤ G :=
    (ae_ball_iff (horizonCoords_conv M T).countable_toSet).mpr fun q _ ↦
      ae_of_ae_map (hLaw q).aemeasurable (by rw [(hLaw q).map_eq]; exact hG_ae)
  filter_upwards [hae] with ω hω t ht m
  have hmem : ∀ b : Bool, (t, m, b) ∈ horizonCoords_conv M T := fun b ↦ by
    simp [horizonCoords_conv, ht]
  refine ⟨?_, ?_⟩
  · simpa [midGrad_def] using hω (t, m, false) (hmem false) _
      (syncAnchor_mem_domZ P O hG₀ hα K R _ t m)
  · simpa [extGrad_def] using hω (t, m, true) (hmem true) _
      (midIter_mem_domZ P O G₀ α K R _ t m)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Combined event-restricted Step-1 martingale and gradient-noise norm expectation bound: under
`O.HasBoundedVariance σ` and `μ.real Eᶜ ≤ δ`, the set integral over `E` of the martingale inner
product sum plus `√2 * D * ‖∑ gradNoise‖` is integrable and bounded by
`(1 + √δ) * √2 * σ * D * √(T * M)`. -/
theorem setIntegral_step1_noise_le [BorelSpace X] [BorelSpace Y]
    {σ δ : ℝ} (T : ℕ) (hσ : O.HasBoundedVariance σ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {E : Set Ω} (hE : MeasurableSet E)
    (hδ : μ.real Eᶜ ≤ δ) :
    let S₁ : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
      inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
        (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)
    let S₂ : Ω → ℝ := fun ω ↦ Real.sqrt 2 * P.domRadius *
      ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖
    Integrable (fun ω ↦ S₁ ω + S₂ ω) μ ∧
      ∫ ω in E, (S₁ ω + S₂ ω) ∂μ ≤
        (1 + Real.sqrt δ) * Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M) := by
  intro S₁ S₂
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hS1_zero : S₁ = 0 := funext fun _ ↦ by simp [S₁]
    have hS2_zero : S₂ = 0 := funext fun _ ↦ by simp [S₂]
    rw [hS1_zero, hS2_zero]
    simp
  · have : IsProbabilityMeasure O.law := O.isProb
    have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
    obtain ⟨hσ_nn, _⟩ := (O.hasBoundedVariance_iff σ).mp hσ
    have hS1_int : Integrable S₁ μ :=
      integrable_sum_inner_midIter_gradNoise hσ T hMeas hIndep hLaw
    have hS2_base_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range T, ∑ m : Fin M,
        gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖) μ :=
      (integrable_finsetSum (Finset.range T) fun t _ ↦ integrable_finsetSum Finset.univ fun m _ ↦
        integrable_gradNoise hσ hMeas hIndep hLaw t m).norm
    have hS2_int : Integrable S₂ μ := hS2_base_int.const_mul _
    refine ⟨hS1_int.add hS2_int, ?_⟩
    rw [integral_add hS1_int.integrableOn hS2_int.integrableOn]
    have hS1_bd := setIntegral_sum_inner_midIter_gradNoise_le (P := P) (O := O) (G₀ := G₀)
      (α := α) (K := K) (R := R) hσ T hMeas hIndep hLaw hE
    have hS2_bd : ∫ ω in E, S₂ ω ∂μ ≤ Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M) := by
      dsimp only [S₂]
      rw [integral_const_mul]
      have hdr : 0 ≤ Real.sqrt 2 * P.domRadius := by have := P.domRadius_pos; positivity
      exact (mul_le_mul_of_nonneg_left
        (integral_norm_sum_gradNoise_set_le hσ T hMeas hIndep hLaw E) hdr).trans_eq (by ring)
    have hsqrt_le : Real.sqrt (μ.real Eᶜ) ≤ Real.sqrt δ := Real.sqrt_le_sqrt hδ
    have hcoef_nn : 0 ≤ Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M) := by
      have := P.domRadius_pos; positivity
    have hS1_bd' : ∫ ω in E, S₁ ω ∂μ ≤
        Real.sqrt δ * (Real.sqrt 2 * σ * P.domRadius * Real.sqrt (T * M)) :=
      hS1_bd.trans (mul_le_mul_of_nonneg_right hsqrt_le hcoef_nn)
    linarith

end SharedHelpers

section NonsmoothTheorem

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ G σ : ℝ} {K R M : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}

/-- Event-restricted nonsmooth duality-gap bound for `LocalAdaSEG` (`α = 1`): on any measurable
event `E` with `μ.real Eᶜ ≤ δ` where a.e. pathwise stochastic gradients up to step `K * R` have
norm at most `G`, `∫ ω in E, P.dualGap (localAdaSEG ...)` satisfies the nonsmooth convergence rate.
-/
theorem setIntegral_dualGap_nonsmooth_le (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG : 0 < G) (hσ : O.HasBoundedVariance σ)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {E : Set Ω} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : μ.real Eᶜ ≤ δ)
    (hAE : ∀ᵐ ω ∂μ, ω ∈ E → ∀ t < K * R, ∀ m : Fin M,
      ‖midGrad P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖ ≤ G) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    ∫ ω in E, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ ≤
      (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) +
        μ.real E * (5 * γ * G * D / T +
          (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
            G * D / Real.sqrt T) := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set T : ℕ := K * R
  set γ : ℝ := guessRatio G G₀
  set D : ℝ := P.domRadius
  have hD_pos : 0 < D := P.domRadius_pos
  have h1γ := one_le_guessRatio hG hG₀
  have hG₀_le : G₀ ≤ γ * G :=
    (le_guessRatio_mul (G := G₀) (G₀ := G) hG).trans_eq (by rw [guessRatio_symm])
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hTM_pos : (0 : ℝ) < (T * M : ℝ) := mul_pos hT_pos hM_pos
  let S₁ : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
    inner ℝ (midIter P O G₀ 1 K R (fun q ↦ ξ q ω) t m)
      (gradNoise P O G₀ 1 K R (fun q ↦ ξ q ω) t m)
  let S₂ : Ω → ℝ := fun ω ↦ Real.sqrt 2 * D *
    ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖
  let Bdet : ℝ := 5 * (M : ℝ) * γ * G * D +
    (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
      (M : ℝ) * G * D * Real.sqrt T
  obtain ⟨hS_int, hS_bd⟩ := setIntegral_step1_noise_le (P := P) (O := O) (G₀ := G₀) (α := 1)
    (K := K) (R := R) (M := M) T hσ hMeas hIndep hLaw hE hδ
  have hgap_int : Integrable (fun ω ↦ (T * M : ℝ) *
      P.dualGap (localAdaSEGHorizon P O G₀ 1 K R T (fun q ↦ ξ q ω))) μ :=
    (integrable_dualGap_localAdaSEGHorizon T hT hM hMeas).const_mul _
  have hrhs_int : Integrable (fun ω ↦ (S₁ ω + S₂ ω) + Bdet) μ :=
    hS_int.add (integrable_const Bdet)
  have hae_E : ∀ᵐ ω ∂(μ.restrict E), (T * M : ℝ) *
      P.dualGap (localAdaSEGHorizon P O G₀ 1 K R T (fun q ↦ ξ q ω)) ≤
      (S₁ ω + S₂ ω) + Bdet := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hAE] with ω hω hωE
    have hGrad := hω hωE
    refine (dualGap_localAdaSEGHorizon_le_of_step1 (P := P) (O := O) (G₀ := G₀) (α := 1)
      (K := K) (R := R) (T := T) (M := M) (ξ := fun q ↦ ξ q ω) hG₀ one_pos hT hM Bdet
      ?_).trans_eq (by ring)
    intro z hz
    have hII := termII_le (P := P) (O := O) (G₀ := G₀) (α := 1) (K := K) (R := R)
      (T := T) (M := M) (ξ := fun q ↦ ξ q ω) hG₀ one_pos hM hT hz
    have hII_m : ∀ m : Fin M,
        D ^ 2 / stepSize P O G₀ 1 K R (fun q ↦ ξ q ω) 0 m +
          4 * D ^ 2 / stepSize P O G₀ 1 K R (fun q ↦ ξ q ω) T m ≤
        5 * γ * G * D + 4 * G * D * Real.sqrt T := fun m ↦ by
      have h0 : D ^ 2 / stepSize P O G₀ 1 K R (fun q ↦ ξ q ω) 0 m = D * G₀ := by
        dsimp only [D]
        rw [stepSize_zero P O G₀ 1 K R _ hG₀, mul_one]; have hDn := hD_pos.ne'; field_simp
      have hsum_nn : 0 ≤ ∑ τ ∈ Finset.range T,
          gradProxySq P O G₀ 1 K R (fun q ↦ ξ q ω) τ m :=
        Finset.sum_nonneg fun τ _ ↦ gradProxySq_nonneg P O G₀ 1 K R _ τ m
      have hsum_le : ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R (fun q ↦ ξ q ω) τ m ≤
          G ^ 2 * T :=
        (Finset.sum_le_sum fun τ hτ ↦ gradProxySq_le_sq hG₀ one_pos
          (hGrad τ (Finset.mem_range.mp hτ) m).1
          (hGrad τ (Finset.mem_range.mp hτ) m).2).trans_eq
          (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm])
      have hT_sqrt : Real.sqrt (G₀ ^ 2 +
          ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R (fun q ↦ ξ q ω) τ m) ≤
          G₀ + G * Real.sqrt T := Real.sqrt_le_iff.mpr ⟨by positivity, by
        rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
        nlinarith [mul_nonneg hG₀.le (mul_nonneg hG.le (Real.sqrt_nonneg T))]⟩
      have hT_term : 4 * D ^ 2 / stepSize P O G₀ 1 K R (fun q ↦ ξ q ω) T m ≤
          4 * D * (G₀ + G * Real.sqrt T) := by
        dsimp only [D]
        rw [stepSize_eq_div_sqrt_sum, mul_one]; have hDn := hD_pos.ne'
        have hsqrt_pos : 0 < Real.sqrt (G₀ ^ 2 +
            ∑ τ ∈ Finset.range T, gradProxySq P O G₀ 1 K R (fun q ↦ ξ q ω) τ m) :=
          Real.sqrt_pos.mpr (by positivity)
        exact (mul_le_mul_of_nonneg_left hT_sqrt (by positivity)).trans_eq' (by field_simp)
      have h0_le : D ^ 2 / stepSize P O G₀ 1 K R (fun q ↦ ξ q ω) 0 m +
            4 * D ^ 2 / stepSize P O G₀ 1 K R (fun q ↦ ξ q ω) T m ≤
          5 * D * G₀ + 4 * G * D * Real.sqrt T := by linarith
      have h5_le : 5 * D * G₀ ≤ 5 * γ * G * D := by nlinarith
      linarith
    have hII_all : termII P O G₀ 1 K R T (fun q ↦ ξ q ω) z ≤
        5 * (M : ℝ) * γ * G * D + 4 * (M : ℝ) * G * D * Real.sqrt T :=
      hII.trans ((Finset.sum_le_sum fun m _ ↦ hII_m m).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    have hIII := termIII_nonpos (P := P) (O := O) (G₀ := G₀) (α := 1)
      (K := K) (R := R) (T := T) (ξ := fun q ↦ ξ q ω) hG₀ one_pos
    have hIV := termIV_nonsmooth_le (P := P) (O := O) (G₀ := G₀) (K := K) (R := R)
      (T := T) (M := M) (ξ := fun q ↦ ξ q ω) hG₀ hG hGrad
    dsimp only [Bdet, γ, D]
    linarith
  have hmono := integral_mono_ae hgap_int.integrableOn hrhs_int.integrableOn hae_E
  rw [integral_const_mul, integral_add hS_int.integrableOn (integrable_const Bdet).integrableOn,
    setIntegral_const, smul_eq_mul] at hmono
  have htot :
      (T * M : ℝ) * ∫ ω in E, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ ≤
      (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) + μ.real E * Bdet := by
    have hbound := hmono.trans (add_le_add hS_bd le_rfl)
    simpa only [localAdaSEG_def, show T = K * R from rfl, show D = P.domRadius from rfl] using
      hbound
  have hdiv : ∫ ω in E, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ ≤
      ((1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) + μ.real E * Bdet) /
        (T * M : ℝ) :=
    (le_div_iff₀ hTM_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  have hsqrtTM : Real.sqrt ((M : ℝ) * T) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrtT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hTM_ne : (T * M : ℝ) ≠ 0 := hTM_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hdiv_TM : Real.sqrt ((T : ℝ) * M) / (T * M : ℝ) = 1 / Real.sqrt ((M : ℝ) * T) := by
    rw [div_eq_div_iff hTM_ne hsqrtTM, one_mul, mul_comm (T : ℝ) (M : ℝ),
      Real.mul_self_sqrt (by positivity)]
  have hdiv_T : Real.sqrt T / (T : ℝ) = 1 / Real.sqrt T := by
    rw [div_eq_div_iff hT_ne hsqrtT, one_mul, Real.mul_self_sqrt hT_pos.le]
  dsimp only [Bdet]
  have h1 : (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) / (T * M : ℝ) =
      (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) := by
    rw [mul_div_assoc, hdiv_TM, mul_one_div]
  have h2 : (5 * (M : ℝ) * γ * G * D +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          (M : ℝ) * G * D * Real.sqrt T) / (T * M : ℝ) =
      5 * γ * G * D / T +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          G * D / Real.sqrt T := by
    set C : ℝ := 4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))
    calc (5 * (M : ℝ) * γ * G * D + C * (M : ℝ) * G * D * Real.sqrt T) / (T * M : ℝ)
        = 5 * γ * G * D / T + C * G * D * (Real.sqrt T / T) := by field_simp
      _ = 5 * γ * G * D / T + C * G * D / Real.sqrt T := by rw [hdiv_T, mul_one_div]
  rw [add_div, mul_div_assoc (μ.real E) _ (T * M : ℝ), h1, h2]

/-- **Theorem 1 (Nonsmooth Convergence)**: expected duality gap rate of `LocalAdaSEG` with base
learning rate `α = 1` under bounded domain, bounded stochastic gradients `G`, and bounded variance
`σ`. -/
theorem theorem_nonsmooth (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    ∫ ω, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ ≤
      Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) +
        5 * γ * G * D / T +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          G * D / Real.sqrt T := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  have hAE : ∀ᵐ ω ∂μ, ω ∈ (Set.univ : Set Ω) → ∀ t < K * R, ∀ m : Fin M,
      ‖midGrad P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ 1 K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
    filter_upwards [ae_midGrad_extGrad_norm_le hG₀ one_pos hLaw hG (K * R)] with ω hω _
    exact hω
  have hcore := setIntegral_dualGap_nonsmooth_le (P := P) (O := O) (G₀ := G₀) (K := K) (R := R)
    (δ := 0) hG₀ hK hR hM ((O.isBounded_iff G).mp hG).1 hσ hMeas hIndep hLaw MeasurableSet.univ
    (by simp) hAE
  simp only [setIntegral_univ, Real.sqrt_zero, add_zero, one_mul, probReal_univ] at hcore
  linarith

/-- Simplified `√T`-denominator rate corollary for Theorem 1 (`LocalAdaSEG` in the nonsmooth
regime). -/
theorem theorem_nonsmooth_rate (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    ∫ ω, P.dualGap (localAdaSEG P O G₀ 1 K R (fun q ↦ ξ q ω)) ∂μ ≤
      Real.sqrt 2 * σ * D / Real.sqrt ((M : ℝ) * T) +
        ((9 + 2 * Real.sqrt 30) * γ + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
          G * D / Real.sqrt T := by
  have hbase := theorem_nonsmooth (P := P) (O := O) hG₀ hK hR hM hG hσ hMeas hIndep hLaw
  dsimp only at hbase ⊢
  set T : ℕ := K * R
  set γ : ℝ := guessRatio G G₀
  set D : ℝ := P.domRadius
  have hG_pos : 0 < G := ((O.isBounded_iff G).mp hG).1
  have h1γ : 1 ≤ γ := one_le_guessRatio hG_pos hG₀
  have hD_nn : 0 ≤ D := P.domRadius_pos.le
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (Nat.mul_pos hK hR)
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
  have hsqrtT_ge1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT_ge1
  have hsqrtT_le_T : Real.sqrt T ≤ T := by
    nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ T)]
  have h5_le : 5 * γ * G * D / T ≤ 5 * γ * G * D / Real.sqrt T :=
    div_le_div_of_nonneg_left (by positivity) hsqrtT_pos hsqrtT_le_T
  have h4γ : (4 : ℝ) ≤ 4 * γ := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + γ ^ 2 * T) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h2_le : (2 : ℝ) ≤ 2 * γ ^ 2 := by nlinarith
  have hsqrt_log : Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T)) ≤
      Real.sqrt 6 * γ + Real.sqrt 2 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) := by
    have h1 : Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T)) ≤
        Real.sqrt (6 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T)) :=
      Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (6 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T)) ≤
        Real.sqrt (6 * γ ^ 2) + Real.sqrt (2 * Real.log (1 + γ ^ 2 * T)) :=
      sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)
    have h3 : Real.sqrt (6 * γ ^ 2) = Real.sqrt 6 * γ := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by linarith)]
    have h4 : Real.sqrt (2 * Real.log (1 + γ ^ 2 * T)) =
        Real.sqrt 2 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) :=
      Real.sqrt_mul (by norm_num) _
    linarith
  have h56 : Real.sqrt 5 * Real.sqrt 6 = Real.sqrt 30 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h52 : Real.sqrt 5 * Real.sqrt 2 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hIV_le : (4 + 2 * Real.sqrt 5 *
        Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) * G * D / Real.sqrt T ≤
      (4 * γ + 2 * Real.sqrt 30 * γ +
        2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) * G * D / Real.sqrt T := by
    have hcoef : 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T)) ≤
        2 * Real.sqrt 30 * γ + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) := by
      calc 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))
          ≤ 2 * Real.sqrt 5 *
              (Real.sqrt 6 * γ + Real.sqrt 2 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) :=
            mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
        _ = 2 * (Real.sqrt 5 * Real.sqrt 6) * γ +
              2 * (Real.sqrt 5 * Real.sqrt 2) * Real.sqrt (Real.log (1 + γ ^ 2 * T)) := by ring
        _ = 2 * Real.sqrt 30 * γ + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) := by
            rw [h56, h52]
    have hnum : (4 + 2 * Real.sqrt 5 *
          Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) * G * D ≤
        (4 * γ + 2 * Real.sqrt 30 * γ +
          2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) * G * D := by
      have hsum : 4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T)) ≤
          4 * γ + 2 * Real.sqrt 30 * γ +
            2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) := by linarith [h4γ, hcoef]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hG_pos.le) hD_nn
    exact div_le_div_of_nonneg_right hnum hsqrtT_pos.le
  have hcomb : 5 * γ * G * D / Real.sqrt T +
      (4 * γ + 2 * Real.sqrt 30 * γ +
        2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) * G * D / Real.sqrt T =
      ((9 + 2 * Real.sqrt 30) * γ + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        G * D / Real.sqrt T := by
    ring
  linarith

end NonsmoothTheorem

section SmoothTheoremAndRemark1

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  {P : ConvexConcaveProblem X Y} {Ξ : Type*} [MeasurableSpace Ξ]
  {O : StochasticGradientOracle P Ξ} {G₀ G σ L : ℝ} {K R M : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ × Fin M × Bool → Ω → Ξ}

/-- Event-restricted smooth duality-gap bound for `LocalAdaSEG` with base learning rate
`α = (√M)⁻¹`: on any measurable event `E` with `μ.real Eᶜ ≤ δ` where `‖P.gradOp z‖ ≤ G` on
`P.domZ` and a.e. pathwise stochastic gradients up to `K * R` have norm at most `G`, the set
integral over `E` avoids any polynomial `γ` factor on the stochastic variance `σ`. -/
theorem setIntegral_dualGap_smooth_le [BorelSpace X] [BorelSpace Y]
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG : 0 < G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) {E : Set Ω} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : μ.real Eᶜ ≤ δ)
    (hGradOp : ∀ z ∈ P.domZ, ‖P.gradOp z‖ ≤ G)
    (hAE : ∀ᵐ ω ∂μ, ω ∈ E → ∀ t < K * R, ∀ m : Fin M,
      ‖midGrad P O G₀ (Real.sqrt M)⁻¹ K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ (Real.sqrt M)⁻¹ K R (fun q ↦ ξ q ω) t m‖ ≤ G) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (Real.sqrt M)⁻¹
    ∫ ω in E, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      ((1 + Real.sqrt δ) * Real.sqrt 2 +
          2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        σ * D / Real.sqrt ((M : ℝ) * T) +
        12 * D * Real.sqrt M * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩ / T +
        μ.real E * ((5 * L * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * L / (Real.sqrt M * G₀)))) +
          37 * γ * Real.sqrt M * G * D / T) +
        8 * Real.sqrt 2 * (1 + 3 * Real.log γ) * G * D / T := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  have hT : 0 < K * R := Nat.mul_pos hK hR
  set T : ℕ := K * R
  set γ : ℝ := guessRatio G G₀
  set D : ℝ := P.domRadius
  set α : ℝ := (Real.sqrt M)⁻¹
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTM_pos : (0 : ℝ) < (T * M : ℝ) := mul_pos hT_pos hM_pos
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hα_pos : 0 < α := inv_pos.mpr hsqrtM_pos
  have hL_nn : 0 ≤ L := ((ConvexConcaveProblem.isSmooth_iff P L).mp hsm).1
  have h1γ := one_le_guessRatio hG hG₀
  let S₁ : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, ∑ m : Fin M,
    inner ℝ (midIter P O G₀ α K R (fun q ↦ ξ q ω) t m)
      (gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m)
  let S₂ : Ω → ℝ := fun ω ↦ Real.sqrt 2 * D *
    ‖∑ t ∈ Finset.range T, ∑ m : Fin M, gradNoise P O G₀ α K R (fun q ↦ ξ q ω) t m‖
  let Gsum : Ω → ℝ := fun ω ↦ ∑ m : Fin M, Real.sqrt (∑ t ∈ Finset.range T,
    (‖extGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2 +
      ‖midGrad P O G₀ α K R (fun q ↦ ξ q ω) t m‖ ^ 2))
  let Cterm : ℝ := (5 * α ^ 2 * D ^ 2 * L * (M : ℝ) / 2) *
    (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * α * D * L / G₀))) +
    37 * (M : ℝ) * γ * G * D / α
  obtain ⟨hS_int, hS_bd⟩ := setIntegral_step1_noise_le (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) (M := M) T hσ hMeas hIndep hLaw hE hδ
  have hGsum_int : Integrable (fun ω ↦ (12 * D / α) * Gsum ω) μ :=
    (integrable_finsetSum Finset.univ fun m _ ↦
      integrable_sqrt_sum_grad_norm_sq hG₀ hα_pos hσ hGradOp T hMeas hIndep hLaw m).const_mul _
  have hV_int : Integrable (fun ω ↦ repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) μ :=
    integrable_repairedSmoothNoiseTerm hG₀ hα_pos hσ T hMeas hIndep hLaw
  have hgap_int : Integrable (fun ω ↦ (T * M : ℝ) *
      P.dualGap (localAdaSEGHorizon P O G₀ α K R T (fun q ↦ ξ q ω))) μ :=
    (integrable_dualGap_localAdaSEGHorizon T hT hM hMeas).const_mul _
  have hS_Gsum_int : Integrable (fun ω ↦ (S₁ ω + S₂ ω) + (12 * D / α) * Gsum ω) μ :=
    hS_int.add hGsum_int
  have hC_V_int : Integrable
      (fun ω ↦ Cterm + repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) μ :=
    (integrable_const Cterm).add hV_int
  have hrhs_int : Integrable (fun ω ↦
      ((S₁ ω + S₂ ω) + (12 * D / α) * Gsum ω) +
        (Cterm + repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω))) μ :=
    hS_Gsum_int.add hC_V_int
  have hae_E : ∀ᵐ ω ∂(μ.restrict E), (T * M : ℝ) *
      P.dualGap (localAdaSEGHorizon P O G₀ α K R T (fun q ↦ ξ q ω)) ≤
      ((S₁ ω + S₂ ω) + (12 * D / α) * Gsum ω) +
        (Cterm + repairedSmoothNoiseTerm P O G₀ α K R T (fun q ↦ ξ q ω)) := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hAE] with ω hω hωE
    exact (dualGap_localAdaSEGHorizon_smooth_pathwise hG₀ hα_pos hG hT hM hsm (hω hωE)).trans_eq
      (by dsimp only [S₁, S₂, Gsum, Cterm, γ, D]; ring)
  have hmono := integral_mono_ae hgap_int.integrableOn hrhs_int.integrableOn hae_E
  rw [integral_const_mul, integral_add hS_Gsum_int.integrableOn hC_V_int.integrableOn,
    integral_add hS_int.integrableOn hGsum_int.integrableOn,
    integral_add (integrable_const Cterm).integrableOn hV_int.integrableOn,
    setIntegral_const, smul_eq_mul] at hmono
  have hGsum_bd : ∫ ω in E, (12 * D / α) * Gsum ω ∂μ ≤
      (12 * D / α) * ((M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_sum_sqrt_grad_le_cumGradNorm hG₀ hα_pos hσ hGradOp T hMeas hIndep hLaw
        ⟨0, hM⟩ E) (by have := P.domRadius_pos; positivity)
  have hV_bd := setIntegral_repairedSmoothNoiseTerm_le_det (P := P) (O := O) (G₀ := G₀) (α := α)
    (K := K) (R := R) hG₀ hα_pos hG hσ T hMeas hIndep hLaw hE hGradOp hAE
  have htot :
      (T * M : ℝ) * ∫ ω in E, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) +
      (12 * D / α) * ((M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩) +
      μ.real E * Cterm +
      (2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) +
        8 * Real.sqrt 2 * (M : ℝ) * G * D * (1 + 3 * Real.log γ)) := by
    have hbound := hmono.trans (add_le_add (add_le_add hS_bd hGsum_bd) (add_le_add le_rfl hV_bd))
    have hbound' : (T * M : ℝ) *
          ∫ ω in E, P.dualGap (localAdaSEGHorizon P O G₀ α K R T (fun q ↦ ξ q ω)) ∂μ ≤
        (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) +
          (12 * D / α) * ((M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩) +
          μ.real E * Cterm +
          (2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) +
            8 * Real.sqrt 2 * (M : ℝ) * G * D * (1 + 3 * Real.log γ)) :=
      hbound.trans_eq (add_assoc _ _ _).symm
    simpa only [localAdaSEG_def, show T = K * R from rfl, show D = P.domRadius from rfl,
      show γ = guessRatio G G₀ from rfl] using hbound'
  have hdiv : ∫ ω in E, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      ((1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) +
        (12 * D / α) * ((M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩) +
        μ.real E * Cterm +
        (2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) +
          8 * Real.sqrt 2 * (M : ℝ) * G * D * (1 + 3 * Real.log γ))) / (T * M : ℝ) :=
    (le_div_iff₀ hTM_pos).mpr (by linarith)
  refine hdiv.trans_eq ?_
  have hTM_ne : (T * M : ℝ) ≠ 0 := hTM_pos.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hsqrtM_ne : Real.sqrt M ≠ 0 := hsqrtM_pos.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hsqrtMT_ne : Real.sqrt ((M : ℝ) * T) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrtMT_eq : Real.sqrt ((M : ℝ) * T) = Real.sqrt M * Real.sqrt T :=
    Real.sqrt_mul hM_pos.le T
  have hsqrtT_log : Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) =
      Real.sqrt T * Real.sqrt (Real.log (1 + γ ^ 2 * T)) := Real.sqrt_mul hT_pos.le _
  have hdiv_TM : Real.sqrt (T * M) / (T * M : ℝ) = 1 / Real.sqrt ((M : ℝ) * T) := by
    rw [div_eq_div_iff hTM_ne hsqrtMT_ne, one_mul, mul_comm (T : ℝ) (M : ℝ),
      Real.mul_self_sqrt (by positivity)]
  have hdiv_TM2 : (Real.sqrt M)⁻¹ * (M : ℝ) * Real.sqrt T / (T * M : ℝ) =
      1 / Real.sqrt ((M : ℝ) * T) := by
    rw [div_eq_div_iff hTM_ne hsqrtMT_ne, one_mul, hsqrtMT_eq]
    calc (Real.sqrt M)⁻¹ * (M : ℝ) * Real.sqrt T * (Real.sqrt M * Real.sqrt T)
        = ((Real.sqrt M)⁻¹ * Real.sqrt M) * (M : ℝ) * (Real.sqrt T * Real.sqrt T) := by ring
      _ = 1 * (M : ℝ) * (T : ℝ) := by
          rw [inv_mul_cancel₀ hsqrtM_ne, Real.mul_self_sqrt hT_pos.le]
      _ = (T * M : ℝ) := by ring
  have h1 : (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) / (T * M : ℝ) +
      2 * Real.sqrt 10 * σ * D * α * (M : ℝ) * Real.sqrt (T * Real.log (1 + γ ^ 2 * T)) /
        (T * M : ℝ) =
      ((1 + Real.sqrt δ) * Real.sqrt 2 +
          2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        σ * D / Real.sqrt ((M : ℝ) * T) := by
    set Lterm : ℝ := Real.sqrt (Real.log (1 + γ ^ 2 * T))
    rw [hsqrtT_log]
    dsimp only [α]
    calc (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * Real.sqrt (T * M) / (T * M : ℝ) +
          2 * Real.sqrt 10 * σ * D * (Real.sqrt M)⁻¹ * (M : ℝ) * (Real.sqrt T * Lterm) /
            (T * M : ℝ)
        = (1 + Real.sqrt δ) * Real.sqrt 2 * σ * D * (Real.sqrt (T * M) / (T * M : ℝ)) +
            2 * Real.sqrt 10 * Lterm * σ * D *
              ((Real.sqrt M)⁻¹ * (M : ℝ) * Real.sqrt T / (T * M : ℝ)) := by ring
      _ = ((1 + Real.sqrt δ) * Real.sqrt 2 + 2 * Real.sqrt 10 * Lterm) *
            σ * D / Real.sqrt ((M : ℝ) * T) := by
          rw [hdiv_TM, hdiv_TM2]; ring
  have h2 : (12 * D / α) * ((M : ℝ) * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩) / (T * M : ℝ) =
      12 * D * Real.sqrt M * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩ / T := by
    dsimp only [α]; field_simp
  have h3 : (μ.real E * Cterm) / (T * M : ℝ) =
      μ.real E * ((5 * L * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * L / (Real.sqrt M * G₀)))) +
        37 * γ * Real.sqrt M * G * D / T) := by
    dsimp only [Cterm, α]
    rw [inv_pow, Real.sq_sqrt hM_pos.le,
      show 2 * (Real.sqrt M)⁻¹ * D * L / G₀ = 2 * D * L / (Real.sqrt M * G₀) by field_simp]
    field_simp
  have h4 : (8 * Real.sqrt 2 * (M : ℝ) * G * D * (1 + 3 * Real.log γ)) / (T * M : ℝ) =
      8 * Real.sqrt 2 * (1 + 3 * Real.log γ) * G * D / T := by
    field_simp
  rw [add_div, add_div, add_div, add_div]
  linarith

/-- **Theorem 2 (Smooth Case)**: expected duality gap rate of `LocalAdaSEG` with base learning rate
`α = (√M)⁻¹`, eliminating any polynomial `γ` dependence on the variance term `σ`. -/
theorem theorem_smooth [BorelSpace X] [BorelSpace Y]
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (Real.sqrt M)⁻¹
    ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        σ * D / Real.sqrt ((M : ℝ) * T) +
        12 * D * Real.sqrt M * cumGradNorm P O G₀ α K R T μ ξ ⟨0, hM⟩ / T +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * L / (Real.sqrt M * G₀)))) +
        (37 * γ * Real.sqrt M + 8 * Real.sqrt 2 * (1 + 3 * Real.log γ)) * G * D / T := by
  have : IsProbabilityMeasure O.law := O.isProb
  have : IsProbabilityMeasure μ := (hLaw (0, ⟨0, hM⟩, false)).isProbabilityMeasure
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have hAE : ∀ᵐ ω ∂μ, ω ∈ (Set.univ : Set Ω) → ∀ t < K * R, ∀ m : Fin M,
      ‖midGrad P O G₀ (Real.sqrt M)⁻¹ K R (fun q ↦ ξ q ω) t m‖ ≤ G ∧
        ‖extGrad P O G₀ (Real.sqrt M)⁻¹ K R (fun q ↦ ξ q ω) t m‖ ≤ G := by
    filter_upwards [ae_midGrad_extGrad_norm_le hG₀ (inv_pos.mpr hsqrtM_pos) hLaw hG (K * R)] with
      ω hω _
    exact hω
  have hcore := setIntegral_dualGap_smooth_le (P := P) (O := O) (G₀ := G₀) (K := K) (R := R)
    (δ := 0) hG₀ hK hR hM ((O.isBounded_iff G).mp hG).1 hσ hsm hMeas hIndep hLaw MeasurableSet.univ
    (by simp) (fun z hz ↦ O.norm_gradOp_le_of_isBounded hG hz) hAE
  simp only [setIntegral_univ, Real.sqrt_zero, add_zero, one_mul, probReal_univ] at hcore
  have hcomb :
      37 * guessRatio G G₀ * Real.sqrt M * G * P.domRadius / ((K * R : ℕ) : ℝ) +
        8 * Real.sqrt 2 * (1 + 3 * Real.log (guessRatio G G₀)) * G * P.domRadius /
          ((K * R : ℕ) : ℝ) =
      (37 * guessRatio G G₀ * Real.sqrt M +
          8 * Real.sqrt 2 * (1 + 3 * Real.log (guessRatio G G₀))) *
        G * P.domRadius / ((K * R : ℕ) : ℝ) := by
    ring
  linarith

/-- **Remark 1 (Slow Gradient Growth Bound)**: under `cumGradNorm ... ≤ C_V * T ^ b`, the
cumulative gradient rate term `D * √M * cumGradNorm / T` is bounded by `C_V * D * √M / T ^ (1 - b)`
and `C_V * D * M ^ (3 / 2) / T ^ (1 - b)`; when `1 < T` and `0 < b < 1 / 2`, `1 / T < 1 / T^(1-b)`
and `1 / T^(1-b) < 1 / √T`. -/
theorem remark_slow_gradient_growth {C_V b : ℝ} {T : ℕ}
    (hM : 0 < M) (hT : 1 < T) (hb0 : 0 < b) (hb1 : b < 1 / 2) (hC : 0 ≤ C_V)
    (hV : cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R T μ ξ ⟨0, hM⟩ ≤ C_V * (T : ℝ) ^ b) :
    let D : ℝ := P.domRadius
    D * Real.sqrt M * cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R T μ ξ ⟨0, hM⟩ / T ≤
      C_V * D * Real.sqrt M / (T : ℝ) ^ (1 - b) ∧
    C_V * D * Real.sqrt M / (T : ℝ) ^ (1 - b) ≤
      C_V * D * (M : ℝ) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 - b) ∧
    1 / (T : ℝ) < 1 / (T : ℝ) ^ (1 - b) ∧
    1 / (T : ℝ) ^ (1 - b) < 1 / Real.sqrt T := by
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hT_gt1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < T := by linarith
  have hD_nn : 0 ≤ P.domRadius := P.domRadius_pos.le
  have hT1b_pos : 0 < (T : ℝ) ^ (1 - b) := Real.rpow_pos_of_pos hT_pos (1 - b)
  have hsqrt_le : Real.sqrt M ≤ (M : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
  have h1 : P.domRadius * Real.sqrt M * cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R T μ ξ ⟨0, hM⟩ / T ≤
      C_V * P.domRadius * Real.sqrt M / (T : ℝ) ^ (1 - b) := by
    have hmul : P.domRadius * Real.sqrt M *
          cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R T μ ξ ⟨0, hM⟩ ≤
        C_V * P.domRadius * Real.sqrt M * (T : ℝ) ^ b := by
      have := mul_le_mul_of_nonneg_left hV (mul_nonneg hD_nn (Real.sqrt_nonneg M))
      exact this.trans_eq (by ring)
    refine (div_le_div_of_nonneg_right hmul hT_pos.le).trans_eq ?_
    have hpow : (T : ℝ) ^ b * (T : ℝ) ^ (1 - b) = (T : ℝ) := by
      rw [← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]
    rw [div_eq_div_iff hT_pos.ne' hT1b_pos.ne', mul_assoc, hpow]
  have h2 : C_V * P.domRadius * Real.sqrt M / (T : ℝ) ^ (1 - b) ≤
      C_V * P.domRadius * (M : ℝ) ^ (3 / 2 : ℝ) / (T : ℝ) ^ (1 - b) := by
    gcongr
  have h3 : 1 / (T : ℝ) < 1 / (T : ℝ) ^ (1 - b) := by
    have hpow : (T : ℝ) ^ (1 - b) < (T : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hT_gt1 (by linarith : 1 - b < 1)
    exact div_lt_div_of_pos_left one_pos hT1b_pos hpow
  have h4 : 1 / (T : ℝ) ^ (1 - b) < 1 / Real.sqrt T := by
    have hpow : Real.sqrt T < (T : ℝ) ^ (1 - b) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_lt_rpow_of_exponent_lt hT_gt1 (by linarith : (1 / 2 : ℝ) < 1 - b)
    exact div_lt_div_of_pos_left one_pos (Real.sqrt_pos.mpr hT_pos) hpow
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem 2 under slow gradient growth**: plugs `cumGradNorm ... ≤ C_V * T ^ b` into
`theorem_smooth` to obtain the `C_V * D * √M / T ^ (1 - b)` rate term. -/
theorem theorem_smooth_slow_gradient_growth [BorelSpace X] [BorelSpace Y]
    {C_V b : ℝ}
    (hG₀ : 0 < G₀) (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hG : O.IsBounded G) (hσ : O.HasBoundedVariance σ) (hsm : P.IsSmooth L)
    (hMeas : ∀ q, Measurable (ξ q)) (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ q, HasLaw (ξ q) O.law μ)
    (hV : cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R (K * R) μ ξ ⟨0, hM⟩ ≤
      C_V * ((K * R : ℕ) : ℝ) ^ b) :
    let T : ℕ := K * R
    let γ : ℝ := guessRatio G G₀
    let D : ℝ := P.domRadius
    let α : ℝ := (Real.sqrt M)⁻¹
    ∫ ω, P.dualGap (localAdaSEG P O G₀ α K R (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        σ * D / Real.sqrt ((M : ℝ) * T) +
        12 * C_V * D * Real.sqrt M / (T : ℝ) ^ (1 - b) +
        (5 * L * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * L / (Real.sqrt M * G₀)))) +
        (37 * γ * Real.sqrt M + 8 * Real.sqrt 2 * (1 + 3 * Real.log γ)) * G * D / T := by
  have hbase := theorem_smooth (P := P) (O := O) hG₀ hK hR hM hG hσ hsm hMeas hIndep hLaw
  dsimp only at hbase ⊢
  have hT_pos : (0 : ℝ) < (K * R : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hK hR)
  have hD_nn : 0 ≤ P.domRadius := P.domRadius_pos.le
  have hpow : ((K * R : ℕ) : ℝ) ^ b * ((K * R : ℕ) : ℝ) ^ (1 - b) = ((K * R : ℕ) : ℝ) := by
    rw [← Real.rpow_add hT_pos, add_sub_cancel, Real.rpow_one]
  have h12 : 12 * P.domRadius * Real.sqrt M *
        cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R (K * R) μ ξ ⟨0, hM⟩ / ((K * R : ℕ) : ℝ) ≤
      12 * C_V * P.domRadius * Real.sqrt M / ((K * R : ℕ) : ℝ) ^ (1 - b) := by
    have hmul : 12 * P.domRadius * Real.sqrt M *
          cumGradNorm P O G₀ (Real.sqrt M)⁻¹ K R (K * R) μ ξ ⟨0, hM⟩ ≤
        12 * C_V * P.domRadius * Real.sqrt M * ((K * R : ℕ) : ℝ) ^ b := by
      have := mul_le_mul_of_nonneg_left hV (show 0 ≤ 12 * P.domRadius * Real.sqrt M by positivity)
      exact this.trans_eq (by ring)
    refine (div_le_div_of_nonneg_right hmul hT_pos.le).trans_eq ?_
    have hT1b_ne := (Real.rpow_pos_of_pos hT_pos (1 - b)).ne'
    rw [div_eq_div_iff hT_pos.ne' hT1b_ne, mul_assoc, hpow]
  linarith

end SmoothTheoremAndRemark1

end Papers.arxiv_2106_10022
