module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.ShiftedODEProcess

import TauCeti.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Shifted ODE Grönwall Stability, Adaptedness, and `L_p` Moments

Proves parameter stability (`dist_arcFlowFrom_le`, `continuous_arcFlowFrom_params`), linear
growth (`norm_arcFlowFrom_le`), filtration adaptedness, joint strong measurability, and finite `L_p`
moments (`1 ≤ p < ∞`) for `shiftedApprox`, `primeApprox`, `hatFlow`, `arcFlow`, `yErr`,
`yTildeErr`, and `yPrimeErr`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section StabilityMeasurabilityAndMoments

/-- Grönwall stability of `arcFlowFrom` with respect to initial state `z`, Brownian increments
`(W_n, H_n, K_n)`, and time `τ`. -/
theorem dist_arcFlowFrom_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {h : ℝ} (_hh : h ≠ 0) (W₁ H₁ K₁ W₂ H₂ K₂ : Euc d) (z₁ z₂ : Euc2 d) (τ : ℝ) :
    ‖arcFlowFrom hf γ u h W₁ H₁ K₁ z₁ τ - arcFlowFrom hf γ u h W₂ H₂ K₂ z₂ τ‖ ≤
      (‖z₁ - z₂‖ + |τ| * ((1 + |γ|) * sigmaVal γ u * (‖H₁ - H₂‖ + 6 * ‖K₁ - K₂‖) +
        (|sigmaVal γ u / h|) * (‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖))) *
        Real.exp ((1 + |γ| + |u| * M) * |τ|) := by
  let L : ℝ := 1 + |γ| + |u| * M
  have hL_nn : 0 ≤ L := by have := hf.hM; positivity
  let Δ := (1 + |γ|) * sigmaVal γ u * (‖H₁ - H₂‖ + 6 * ‖K₁ - K₂‖) +
    (|sigmaVal γ u / h|) * (‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖)
  have hΔ_nn : 0 ≤ Δ := by have := sigmaVal_nonneg γ u; positivity
  have hdiff_field : ∀ z : Euc2 d,
      ‖shiftedOdeField γ u h f W₁ H₁ K₁ z - shiftedOdeField γ u h f W₂ H₂ K₂ z‖ ≤ Δ := by
    intro z
    let sh₁ : Euc d := sigmaVal γ u • (H₁ + (6 : ℝ) • K₁)
    let sh₂ : Euc d := sigmaVal γ u • (H₂ + (6 : ℝ) • K₂)
    have hsh : ‖sh₁ - sh₂‖ ≤ sigmaVal γ u * (‖H₁ - H₂‖ + 6 * ‖K₁ - K₂‖) := by
      have heq : sh₁ - sh₂ = sigmaVal γ u • ((H₁ - H₂) + (6 : ℝ) • (K₁ - K₂)) := by
        dsimp [sh₁, sh₂]; module
      rw [heq, norm_smul, Real.norm_of_nonneg (sigmaVal_nonneg γ u)]
      refine mul_le_mul_of_nonneg_left ?_ (sigmaVal_nonneg γ u)
      calc ‖(H₁ - H₂) + (6 : ℝ) • (K₁ - K₂)‖ ≤ ‖H₁ - H₂‖ + ‖(6 : ℝ) • (K₁ - K₂)‖ :=
            norm_add_le _ _
        _ = ‖H₁ - H₂‖ + 6 * ‖K₁ - K₂‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hfor : ‖(sigmaVal γ u / h) • (W₁ - (12 : ℝ) • K₁) -
        (sigmaVal γ u / h) • (W₂ - (12 : ℝ) • K₂)‖ ≤
        (|sigmaVal γ u / h|) * (‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖) := by
      have heq : (sigmaVal γ u / h) • (W₁ - (12 : ℝ) • K₁) -
          (sigmaVal γ u / h) • (W₂ - (12 : ℝ) • K₂) =
          (sigmaVal γ u / h) • ((W₁ - W₂) - (12 : ℝ) • (K₁ - K₂)) := by module
      rw [heq, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc ‖(W₁ - W₂) - (12 : ℝ) • (K₁ - K₂)‖ ≤ ‖W₁ - W₂‖ + ‖(12 : ℝ) • (K₁ - K₂)‖ :=
            norm_sub_le _ _
        _ = ‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hvec : shiftedOdeField γ u h f W₁ H₁ K₁ z - shiftedOdeField γ u h f W₂ H₂ K₂ z =
        vec2 (sh₁ - sh₂) (-γ • (sh₁ - sh₂) +
          ((sigmaVal γ u / h) • (W₁ - (12 : ℝ) • K₁) -
            (sigmaVal γ u / h) • (W₂ - (12 : ℝ) • K₂))) := by
      apply vec2_ext
      · simp [shiftedOdeField_def, sh₁, sh₂]
      · simp [shiftedOdeField_def, sh₁, sh₂]; module
    have hnorm_vec : ∀ a b : Euc d, ‖vec2 a b‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
      have hsq : ‖vec2 a b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
        rw [norm_vec2_sq]; nlinarith [norm_nonneg a, norm_nonneg b]
      exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg a) (norm_nonneg b))
    rw [hvec]
    refine (hnorm_vec _ _).trans ?_
    have h1 : ‖-γ • (sh₁ - sh₂) + ((sigmaVal γ u / h) • (W₁ - (12 : ℝ) • K₁) -
        (sigmaVal γ u / h) • (W₂ - (12 : ℝ) • K₂))‖ ≤
        |γ| * ‖sh₁ - sh₂‖ + (|sigmaVal γ u / h|) * (‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖) := by
      calc _ ≤ ‖-γ • (sh₁ - sh₂)‖ + ‖(sigmaVal γ u / h) • (W₁ - (12 : ℝ) • K₁) -
            (sigmaVal γ u / h) • (W₂ - (12 : ℝ) • K₂)‖ := norm_add_le _ _
        _ = |γ| * ‖sh₁ - sh₂‖ + ‖(sigmaVal γ u / h) • (W₁ - (12 : ℝ) • K₁) -
            (sigmaVal γ u / h) • (W₂ - (12 : ℝ) • K₂)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg]
        _ ≤ _ := add_le_add le_rfl hfor
    calc ‖sh₁ - sh₂‖ + _ ≤ (1 + |γ|) * ‖sh₁ - sh₂‖ +
          (|sigmaVal γ u / h|) * (‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖) := by linarith [h1]
      _ ≤ (1 + |γ|) * (sigmaVal γ u * (‖H₁ - H₂‖ + 6 * ‖K₁ - K₂‖)) +
          (|sigmaVal γ u / h|) * (‖W₁ - W₂‖ + 12 * ‖K₁ - K₂‖) := by gcongr
      _ = Δ := by ring
  have h_pos_bound : ∀ {T : ℝ} (hT : 0 ≤ T)
      (g₁ g₂ : ℝ → Euc2 d)
      (hg₁ : ∀ s, g₁ s = z₁ + ∫ r in (0 : ℝ)..s, shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r))
      (hg₂ : ∀ s, g₂ s = z₂ + ∫ r in (0 : ℝ)..s, shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r))
      (hc₁ : Continuous g₁) (hc₂ : Continuous g₂),
      ‖g₁ T - g₂ T‖ ≤ (‖z₁ - z₂‖ + T * Δ) * Real.exp (L * T) := by
    intro T hT g₁ g₂ hg₁ hg₂ hc₁ hc₂
    let φ : ℝ → ℝ := fun s ↦ ‖g₁ s - g₂ s‖
    have hφ_cont : ContinuousOn φ (Icc 0 T) := (hc₁.sub hc₂).norm.continuousOn
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := T)
      (c := ‖z₁ - z₂‖ + T * Δ) (K := L) hφ_cont hL_nn (fun s hs ↦ ?_) T ⟨hT, le_rfl⟩
    · simpa [φ] using hgr
    · have hsub : g₁ s - g₂ s = (z₁ - z₂) + ∫ r in (0 : ℝ)..s,
          (shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
            shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)) := by
        have hi₁ : IntervalIntegrable (fun r ↦ shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r))
            volume 0 s :=
          ((lipschitzWith_shiftedOdeField hf γ u h W₁ H₁ K₁).continuous.comp
            hc₁).intervalIntegrable 0 s
        have hi₂ : IntervalIntegrable (fun r ↦ shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r))
            volume 0 s :=
          ((lipschitzWith_shiftedOdeField hf γ u h W₂ H₂ K₂).continuous.comp
            hc₂).intervalIntegrable 0 s
        rw [hg₁ s, hg₂ s, intervalIntegral.integral_sub hi₁ hi₂]; abel
      rw [show φ s = ‖g₁ s - g₂ s‖ from rfl, hsub]
      have hi_bd : IntervalIntegrable (fun r ↦ L * ‖g₁ r - g₂ r‖ + Δ) volume 0 s :=
        (((hc₁.sub hc₂).norm.const_mul L).add continuous_const).intervalIntegrable 0 s
      have hint_le : ‖∫ r in (0 : ℝ)..s, (shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
          shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r))‖ ≤
          (L * ∫ r in (0 : ℝ)..s, φ r) + Δ * s := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun r _ ↦ by
          calc ‖shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) - shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)‖
              ≤ ‖shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
                    shiftedOdeField γ u h f W₁ H₁ K₁ (g₂ r)‖ +
                  ‖shiftedOdeField γ u h f W₁ H₁ K₁ (g₂ r) -
                    shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)‖ :=
                  norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ L * ‖g₁ r - g₂ r‖ + Δ := by
                have hL_lip := (lipschitzWith_shiftedOdeField hf γ u h W₁ H₁ K₁).dist_le_mul
                  (g₁ r) (g₂ r)
                rw [dist_eq_norm, dist_eq_norm] at hL_lip
                exact add_le_add hL_lip (hdiff_field (g₂ r)))
          hi_bd
        have hiφ : IntervalIntegrable (fun r ↦ L * ‖g₁ r - g₂ r‖) volume 0 s :=
          ((hc₁.sub hc₂).norm.const_mul L).intervalIntegrable 0 s
        rw [intervalIntegral.integral_add hiφ intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith
      have hds : Δ * s ≤ Δ * T := mul_le_mul_of_nonneg_left hs.2 hΔ_nn
      exact (norm_add_le _ _).trans (by linarith)
  rcases le_total 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    exact h_pos_bound hτ _ _
      (arcFlowFrom_eq_integral hf γ u h W₁ H₁ K₁ z₁)
      (arcFlowFrom_eq_integral hf γ u h W₂ H₂ K₂ z₂)
      (continuous_arcFlowFrom hf γ u h W₁ H₁ K₁ z₁)
      (continuous_arcFlowFrom hf γ u h W₂ H₂ K₂ z₂)
  · rw [abs_of_nonpos hτ]
    let g₁ : ℝ → Euc2 d := fun r ↦ arcFlowFrom hf γ u h W₁ H₁ K₁ z₁ (-r)
    let g₂ : ℝ → Euc2 d := fun r ↦ arcFlowFrom hf γ u h W₂ H₂ K₂ z₂ (-r)
    have hneg_lip₁ : LipschitzWith ⟨L, hL_nn⟩ fun z ↦ -shiftedOdeField γ u h f W₁ H₁ K₁ z :=
      (lipschitzWith_shiftedOdeField hf γ u h W₁ H₁ K₁).neg
    have hneg_lip₂ : LipschitzWith ⟨L, hL_nn⟩ fun z ↦ -shiftedOdeField γ u h f W₂ H₂ K₂ z :=
      (lipschitzWith_shiftedOdeField hf γ u h W₂ H₂ K₂).neg
    have hg₁_eq : g₁ = ODE.globalSolution _ hneg_lip₁ z₁ := by
      have hsol := ODE.eq_globalSolution _ hneg_lip₁ fun r ↦
        ((hasDerivAt_arcFlowFrom hf γ u h W₁ H₁ K₁ z₁ (-r)).scomp r
          (hasDerivAt_neg r)).congr_deriv (by simp)
      funext r
      simpa [g₁] using congrFun hsol r
    have hg₂_eq : g₂ = ODE.globalSolution _ hneg_lip₂ z₂ := by
      have hsol := ODE.eq_globalSolution _ hneg_lip₂ fun r ↦
        ((hasDerivAt_arcFlowFrom hf γ u h W₂ H₂ K₂ z₂ (-r)).scomp r
          (hasDerivAt_neg r)).congr_deriv (by simp)
      funext r
      simpa [g₂] using congrFun hsol r
    have hg₁_int : ∀ s, g₁ s = z₁ + ∫ r in (0 : ℝ)..s, (-shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r)) :=
      fun s ↦ by rw [hg₁_eq]; exact ODE.globalSolution_eq_integral _ _ _ _
    have hg₂_int : ∀ s, g₂ s = z₂ + ∫ r in (0 : ℝ)..s, (-shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)) :=
      fun s ↦ by rw [hg₂_eq]; exact ODE.globalSolution_eq_integral _ _ _ _
    -- Direct application of `le_mul_exp_of_le_add_mul_integral` to negated fields:
    let φ : ℝ → ℝ := fun s ↦ ‖g₁ s - g₂ s‖
    have hc₁ : Continuous g₁ := (continuous_arcFlowFrom hf γ u h W₁ H₁ K₁ z₁).comp continuous_neg
    have hc₂ : Continuous g₂ := (continuous_arcFlowFrom hf γ u h W₂ H₂ K₂ z₂).comp continuous_neg
    have hφ_cont : ContinuousOn φ (Icc 0 (-τ)) := (hc₁.sub hc₂).norm.continuousOn
    have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := -τ)
      (c := ‖z₁ - z₂‖ + (-τ) * Δ) (K := L) hφ_cont hL_nn (fun s hs ↦ ?_) (-τ)
      ⟨by linarith, le_rfl⟩
    · have hfinal : ‖g₁ (-τ) - g₂ (-τ)‖ ≤ (‖z₁ - z₂‖ + (-τ) * Δ) * Real.exp (L * (-τ)) := by
        simpa [φ] using hgr
      simpa [g₁, g₂, neg_neg] using hfinal
    · have hsub : g₁ s - g₂ s = (z₁ - z₂) + ∫ r in (0 : ℝ)..s,
          (-shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
            -shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)) := by
        have hi₁ : IntervalIntegrable (fun r ↦ -shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r))
            volume 0 s :=
          ((lipschitzWith_shiftedOdeField hf γ u h W₁ H₁ K₁).continuous.neg.comp
            hc₁).intervalIntegrable 0 s
        have hi₂ : IntervalIntegrable (fun r ↦ -shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r))
            volume 0 s :=
          ((lipschitzWith_shiftedOdeField hf γ u h W₂ H₂ K₂).continuous.neg.comp
            hc₂).intervalIntegrable 0 s
        rw [hg₁_int s, hg₂_int s, intervalIntegral.integral_sub hi₁ hi₂]; abel
      rw [show φ s = ‖g₁ s - g₂ s‖ from rfl, hsub]
      have hi_bd : IntervalIntegrable (fun r ↦ L * ‖g₁ r - g₂ r‖ + Δ) volume 0 s :=
        (((hc₁.sub hc₂).norm.const_mul L).add continuous_const).intervalIntegrable 0 s
      have hint_le : ‖∫ r in (0 : ℝ)..s, (-shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
          -shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r))‖ ≤
          (L * ∫ r in (0 : ℝ)..s, φ r) + Δ * s := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun r _ ↦ by
          have hnorm_neg : ∀ x y : Euc2 d, ‖(-x) - (-y)‖ = ‖x - y‖ := fun x y ↦ by
            rw [show (-x) - (-y) = -(x - y) by abel, norm_neg]
          rw [hnorm_neg]
          calc ‖shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
                  shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)‖
              ≤ ‖shiftedOdeField γ u h f W₁ H₁ K₁ (g₁ r) -
                    shiftedOdeField γ u h f W₁ H₁ K₁ (g₂ r)‖ +
                  ‖shiftedOdeField γ u h f W₁ H₁ K₁ (g₂ r) -
                    shiftedOdeField γ u h f W₂ H₂ K₂ (g₂ r)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ L * ‖g₁ r - g₂ r‖ + Δ := by
                have hL_lip := (lipschitzWith_shiftedOdeField hf γ u h W₁ H₁ K₁).dist_le_mul
                  (g₁ r) (g₂ r)
                rw [dist_eq_norm, dist_eq_norm] at hL_lip
                exact add_le_add hL_lip (hdiff_field (g₂ r)))
          hi_bd
        have hiφ : IntervalIntegrable (fun r ↦ L * ‖g₁ r - g₂ r‖) volume 0 s :=
          ((hc₁.sub hc₂).norm.const_mul L).intervalIntegrable 0 s
        rw [intervalIntegral.integral_add hiφ intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
        linarith
      have hds : Δ * s ≤ Δ * (-τ) := mul_le_mul_of_nonneg_left hs.2 hΔ_nn
      exact (norm_add_le _ _).trans (by linarith)

lemma continuous_arcFlowFrom_params {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Continuous (fun p : (Euc d × Euc d × Euc d × Euc2 d) × ℝ ↦
      arcFlowFrom hf γ u h p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨W₀, H₀, K₀, z₀⟩, τ₀⟩
  let Φ : (Euc d × Euc d × Euc d × Euc2 d) × ℝ → Euc2 d :=
    fun p ↦ arcFlowFrom hf γ u h p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  let bound : (Euc d × Euc d × Euc d × Euc2 d) × ℝ → ℝ :=
    fun p ↦ (‖p.1.2.2.2 - z₀‖ + |p.2| * ((1 + |γ|) * sigmaVal γ u *
      (‖p.1.2.1 - H₀‖ + 6 * ‖p.1.2.2.1 - K₀‖) +
      (|sigmaVal γ u / h|) * (‖p.1.1 - W₀‖ + 12 * ‖p.1.2.2.1 - K₀‖))) *
      Real.exp ((1 + |γ| + |u| * M) * |p.2|)
  have hbd_cont : Continuous bound := by
    dsimp [bound]
    fun_prop
  have hbd_zero : bound ((W₀, H₀, K₀, z₀), τ₀) = 0 := by simp [bound]
  have htend : Tendsto bound (𝓝 ((W₀, H₀, K₀, z₀), τ₀)) (𝓝 0) := by
    simpa [hbd_zero] using (hbd_cont.continuousAt (x := ((W₀, H₀, K₀, z₀), τ₀))).tendsto
  refine ((continuous_arcFlowFrom hf γ u h W₀ H₀ K₀ z₀).continuousAt.comp
    continuous_snd.continuousAt).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) htend)
  rw [dist_comm, dist_eq_norm]
  exact dist_arcFlowFrom_le hf γ u hh p.1.1 p.1.2.1 p.1.2.2.1 W₀ H₀ K₀ p.1.2.2.2 z₀ p.2

lemma continuous_arcFlowFrom_fixed_time {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) (τ : ℝ) :
    Continuous (fun p : Euc d × Euc d × Euc d × Euc2 d ↦
      arcFlowFrom hf γ u h p.1 p.2.1 p.2.2.1 p.2.2.2 τ) :=
  show Continuous ((fun q : (Euc d × Euc d × Euc d × Euc2 d) × ℝ ↦
      arcFlowFrom hf γ u h q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) ∘ fun p ↦ (p, τ)) from
    (continuous_arcFlowFrom_params hf γ u hh).comp
      (continuous_id.prodMk (continuous_const (y := τ)))

lemma continuous_shiftedStepMap_params {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) :
    Continuous (fun p : Euc d × Euc d × Euc d × Euc2 d ↦
      shiftedStepMap hf γ u h p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (continuous_arcFlowFrom_fixed_time hf γ u hh h).add
    (continuous_vec2.comp ((continuous_const (y := (0 : Euc d))).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).const_smul
        ((12 : ℝ) * sigmaVal γ u))))

/-- Linear growth bound for `arcFlowFrom`. -/
lemma norm_arcFlowFrom_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) (W_n H_n K_n : Euc d) (z : Euc2 d) (τ : ℝ) :
    ‖arcFlowFrom hf γ u h W_n H_n K_n z τ‖ ≤
      Real.exp ((1 + |γ| + |u| * M) * |τ|) *
        (‖z‖ + |τ| * (‖uldDrift γ u f 0‖ + (1 + |γ|) * sigmaVal γ u * (‖H_n‖ + 6 * ‖K_n‖) +
          (|sigmaVal γ u / h|) * (‖W_n‖ + 12 * ‖K_n‖))) := by
  have hbase : ∀ τ', ‖arcFlowFrom hf γ u h 0 0 0 0 τ'‖ ≤
      |τ'| * ‖uldDrift γ u f 0‖ * Real.exp ((1 + |γ| + |u| * M) * |τ'|) := by
    intro τ'
    have hL : 0 ≤ 1 + |γ| + |u| * M := by have := hf.hM; positivity
    let g : ℝ → Euc2 d := arcFlowFrom hf γ u h 0 0 0 0
    have hc : Continuous g := continuous_arcFlowFrom hf γ u h 0 0 0 0
    have hfield_0 : shiftedOdeField γ u h f 0 0 0 0 = uldDrift γ u f 0 := by
      apply vec2_ext <;> simp [shiftedOdeField_def, uldDrift_def]
    have hbound_pos : ∀ (t' : ℝ) (ht' : 0 ≤ t') (G : ℝ → Euc2 d) (hGc : Continuous G)
        (hGeq : ∀ s, G s = ∫ r in (0 : ℝ)..s, shiftedOdeField γ u h f 0 0 0 (G r)),
        ‖G t'‖ ≤ (t' * ‖uldDrift γ u f 0‖) * Real.exp ((1 + |γ| + |u| * M) * t') := by
      intro t' ht' G hGc hGeq
      have hbd := TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := t')
        (c := t' * ‖uldDrift γ u f 0‖) (K := 1 + |γ| + |u| * M)
        hGc.norm.continuousOn hL (fun s hs ↦ ?_) t' ⟨ht', le_rfl⟩
      · simpa using hbd
      · rw [hGeq s]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun r _ ↦ by
          calc ‖shiftedOdeField γ u h f 0 0 0 (G r)‖
              ≤ ‖shiftedOdeField γ u h f 0 0 0 (G r) - shiftedOdeField γ u h f 0 0 0 0‖ +
                  ‖shiftedOdeField γ u h f 0 0 0 0‖ := norm_le_norm_sub_add _ _
            _ ≤ (1 + |γ| + |u| * M) * ‖G r‖ + ‖uldDrift γ u f 0‖ := by
                have hL_lip := (lipschitzWith_shiftedOdeField hf γ u h 0 0 0).dist_le_mul (G r) 0
                rw [dist_eq_norm, dist_eq_norm, sub_zero] at hL_lip
                rw [← hfield_0]
                exact add_le_add hL_lip le_rfl)
          ((show Continuous fun r ↦ (1 + |γ| + |u| * M) * ‖G r‖ + ‖uldDrift γ u f 0‖ from
            (hGc.norm.const_mul _).add continuous_const).intervalIntegrable (μ := volume) 0 s)
        rw [intervalIntegral.integral_add
          ((hGc.norm.const_mul (1 + |γ| + |u| * M)).intervalIntegrable (μ := volume) 0 s)
          (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at h1
        have hs_le : s * ‖uldDrift γ u f 0‖ ≤ t' * ‖uldDrift γ u f 0‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        linarith
    rcases le_total 0 τ' with hτ | hτ
    · rw [abs_of_nonneg hτ]
      exact hbound_pos τ' hτ g hc fun s ↦ by
        simpa [g] using arcFlowFrom_eq_integral hf γ u h 0 0 0 0 s
    · rw [abs_of_nonpos hτ]
      have hneg_lip : LipschitzWith ⟨1 + |γ| + |u| * M, hL⟩
          (fun z ↦ -shiftedOdeField γ u h f 0 0 0 z) :=
        (lipschitzWith_shiftedOdeField hf γ u h 0 0 0).neg
      let gneg : ℝ → Euc2 d := fun r ↦ g (-r)
      have hgneg_eq : gneg = ODE.globalSolution _ hneg_lip 0 := by
        have hsol := ODE.eq_globalSolution _ hneg_lip fun r ↦
          ((hasDerivAt_arcFlowFrom hf γ u h 0 0 0 0 (-r)).scomp r
            (hasDerivAt_neg r)).congr_deriv (by simp)
        funext r
        simpa [gneg, g] using congrFun hsol r
      have hgneg_int : ∀ s, gneg s = ∫ r in (0 : ℝ)..s, -shiftedOdeField γ u h f 0 0 0 (gneg r) :=
        fun s ↦ by rw [hgneg_eq]; simpa using ODE.globalSolution_eq_integral _ hneg_lip 0 s
      have hc_neg : Continuous gneg := hc.comp continuous_neg
      have hbd := TauCeti.le_mul_exp_of_le_add_mul_integral (a := 0) (b := -τ')
        (c := (-τ') * ‖uldDrift γ u f 0‖) (K := 1 + |γ| + |u| * M)
        hc_neg.norm.continuousOn hL (fun s hs ↦ ?_) (-τ') ⟨by linarith, le_rfl⟩
      · simpa [gneg, g, neg_neg] using hbd
      · rw [hgneg_int s]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hs.1 (.of_forall fun r _ ↦ by
          calc ‖-shiftedOdeField γ u h f 0 0 0 (gneg r)‖
              = ‖shiftedOdeField γ u h f 0 0 0 (gneg r)‖ := norm_neg _
            _ ≤ ‖shiftedOdeField γ u h f 0 0 0 (gneg r) - shiftedOdeField γ u h f 0 0 0 0‖ +
                  ‖shiftedOdeField γ u h f 0 0 0 0‖ := norm_le_norm_sub_add _ _
            _ ≤ (1 + |γ| + |u| * M) * ‖gneg r‖ + ‖uldDrift γ u f 0‖ := by
                have hL_lip := (lipschitzWith_shiftedOdeField hf γ u h 0 0 0).dist_le_mul (gneg r) 0
                rw [dist_eq_norm, dist_eq_norm, sub_zero] at hL_lip
                rw [← hfield_0]
                exact add_le_add hL_lip le_rfl)
          ((show Continuous fun r ↦ (1 + |γ| + |u| * M) * ‖gneg r‖ + ‖uldDrift γ u f 0‖ from
            (hc_neg.norm.const_mul _).add continuous_const).intervalIntegrable
              (μ := volume) 0 s)
        rw [intervalIntegral.integral_add
          ((hc_neg.norm.const_mul (1 + |γ| + |u| * M)).intervalIntegrable (μ := volume) 0 s)
          (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at h1
        have hs_le : s * ‖uldDrift γ u f 0‖ ≤ (-τ') * ‖uldDrift γ u f 0‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        linarith
  have hdist := dist_arcFlowFrom_le hf γ u hh W_n H_n K_n 0 0 0 z 0 τ
  simp only [sub_zero] at hdist
  have htri : ‖arcFlowFrom hf γ u h W_n H_n K_n z τ‖ ≤
      ‖arcFlowFrom hf γ u h W_n H_n K_n z τ - arcFlowFrom hf γ u h 0 0 0 0 τ‖ +
        ‖arcFlowFrom hf γ u h 0 0 0 0 τ‖ := norm_le_norm_sub_add _ _
  have hadd := add_le_add hdist (hbase τ)
  linarith [htri, hadd]

private lemma stronglyMeasurable_finset_sum {Ω E α : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] {s : Finset α} {f : α → Ω → E}
    (hf : ∀ k ∈ s, StronglyMeasurable[m] (f k)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ k ∈ s, f k ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using stronglyMeasurable_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma stronglyMeasurable_brownianH {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ brownianH (fun r ↦ W r ω) s t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [brownianH_self]; exact stronglyMeasurable_const
  · have hcont_i : ∀ ω, ContinuousOn (fun r ↦ (W r ω - W s ω) -
        ((r - s) / (t - s)) • (W t ω - W s ω)) (Icc s t) := fun ω ↦
      (((hW.continuous_path ω).sub continuous_const).sub
        (((continuous_id.sub continuous_const).div_const _).smul continuous_const)).continuousOn
    let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
    let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t - s)) •
      (((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
        ((W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)))
    have hr_le : ∀ N, ∀ k ∈ Finset.range (N + 1), rPt N k ≤ t := fun N k hk ↦ by
      have hk' : (k : ℝ) ≤ N + 1 := by exact_mod_cast (Finset.mem_range.1 hk).le
      have hlen : 0 < t - s := sub_pos.mpr hlt
      calc s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
          ≤ s + (N + 1 : ℝ) * ((t - s) / (N + 1 : ℝ)) := by gcongr
        _ = t := by field_simp; ring
    have hr_nn : ∀ N, ∀ k ∈ Finset.range (N + 1), 0 ≤ rPt N k := fun N k _ ↦ by
      have hlen : 0 < t - s := sub_pos.mpr hlt
      have : 0 ≤ (k : ℝ) * ((t - s) / (N + 1 : ℝ)) := by positivity
      linarith
    have hSm : ∀ N, StronglyMeasurable[ℱ t.toNNReal] (S N) := fun N ↦ by
      have hw_t : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ W t ω) := by
        simpa [Real.coe_toNNReal t (hs.trans hst)] using hW.adapted t.toNNReal
      have hw_s : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ W s ω) := by
        have hle : s.toNNReal ≤ t.toNNReal := by exact_mod_cast Real.toNNReal_le_toNNReal hst
        simpa [Real.coe_toNNReal s hs] using (hW.adapted s.toNNReal).mono (ℱ.mono hle)
      have hterm : ∀ k ∈ Finset.range (N + 1), StronglyMeasurable[ℱ t.toNNReal]
          (fun ω ↦ (W (rPt N k) ω - W s ω) -
            ((rPt N k - s) / (t - s)) • (W t ω - W s ω)) := fun k hk ↦ by
        have hk_le : (rPt N k).toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal (hr_le N k hk)
        have hwk : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ W (rPt N k) ω) := by
          simpa [Real.coe_toNNReal _ (hr_nn N k hk)] using
            (hW.adapted (rPt N k).toNNReal).mono (ℱ.mono hk_le)
        exact (hwk.sub hw_s).sub ((hw_t.sub hw_s).const_smul ((rPt N k - s) / (t - s)))
      exact ((stronglyMeasurable_finset_sum hterm).const_smul ((t - s) / (N + 1 : ℝ))).const_smul
        (1 / (t - s))
    refine stronglyMeasurable_of_tendsto atTop hSm (tendsto_pi_nhds.2 fun ω ↦ ?_)
    have htend := tendsto_riemannSum_integral hlt (hcont_i ω)
    simpa only [S, brownianH_def, rPt, smul_eq_mul] using htend.const_smul (1 / (t - s))

private lemma stronglyMeasurable_brownianK {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ brownianK (fun r ↦ W r ω) s t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp only [brownianK_self]; exact stronglyMeasurable_const
  · have hcont_i : ∀ ω, ContinuousOn (fun r ↦ ((1 / 2 : ℝ) * (t - s) - (r - s)) •
        ((W r ω - W s ω) - ((r - s) / (t - s)) • (W t ω - W s ω))) (Icc s t) := fun ω ↦
      ((continuous_const.sub (continuous_id.sub continuous_const)).smul
        (((hW.continuous_path ω).sub continuous_const).sub
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const))).continuousOn
    let rPt : ℕ → ℕ → ℝ := fun N k ↦ s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
    let S : ℕ → Ω → Euc d := fun N ω ↦ (1 / (t - s) ^ 2) •
      (((t - s) / (N + 1 : ℝ)) • ∑ k ∈ Finset.range (N + 1),
        ((1 / 2 : ℝ) * (t - s) - (rPt N k - s)) •
          ((W (rPt N k) ω - W s ω) - ((rPt N k - s) / (t - s)) • (W t ω - W s ω)))
    have hr_le : ∀ N, ∀ k ∈ Finset.range (N + 1), rPt N k ≤ t := fun N k hk ↦ by
      have hk' : (k : ℝ) ≤ N + 1 := by exact_mod_cast (Finset.mem_range.1 hk).le
      have hlen : 0 < t - s := sub_pos.mpr hlt
      calc s + (k : ℝ) * ((t - s) / (N + 1 : ℝ))
          ≤ s + (N + 1 : ℝ) * ((t - s) / (N + 1 : ℝ)) := by gcongr
        _ = t := by field_simp; ring
    have hr_nn : ∀ N, ∀ k ∈ Finset.range (N + 1), 0 ≤ rPt N k := fun N k _ ↦ by
      have hlen : 0 < t - s := sub_pos.mpr hlt
      have : 0 ≤ (k : ℝ) * ((t - s) / (N + 1 : ℝ)) := by positivity
      linarith
    have hSm : ∀ N, StronglyMeasurable[ℱ t.toNNReal] (S N) := fun N ↦ by
      have hw_t : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ W t ω) := by
        simpa [Real.coe_toNNReal t (hs.trans hst)] using hW.adapted t.toNNReal
      have hw_s : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ W s ω) := by
        have hle : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hst
        simpa [Real.coe_toNNReal s hs] using (hW.adapted s.toNNReal).mono (ℱ.mono hle)
      have hterm : ∀ k ∈ Finset.range (N + 1), StronglyMeasurable[ℱ t.toNNReal]
          (fun ω ↦ ((1 / 2 : ℝ) * (t - s) - (rPt N k - s)) •
            ((W (rPt N k) ω - W s ω) -
              ((rPt N k - s) / (t - s)) • (W t ω - W s ω))) := fun k hk ↦ by
        have hk_le : (rPt N k).toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal (hr_le N k hk)
        have hwk : StronglyMeasurable[ℱ t.toNNReal] (fun ω ↦ W (rPt N k) ω) := by
          simpa [Real.coe_toNNReal _ (hr_nn N k hk)] using
            (hW.adapted (rPt N k).toNNReal).mono (ℱ.mono hk_le)
        exact ((hwk.sub hw_s).sub
          ((hw_t.sub hw_s).const_smul ((rPt N k - s) / (t - s)))).const_smul
            ((1 / 2 : ℝ) * (t - s) - (rPt N k - s))
      exact ((stronglyMeasurable_finset_sum hterm).const_smul ((t - s) / (N + 1 : ℝ))).const_smul
        (1 / (t - s) ^ 2)
    refine stronglyMeasurable_of_tendsto atTop hSm (tendsto_pi_nhds.2 fun ω ↦ ?_)
    have htend := tendsto_riemannSum_integral hlt (hcont_i ω)
    simpa only [S, brownianK_def, rPt] using htend.const_smul (1 / (t - s) ^ 2)

private lemma stronglyMeasurable_arcFlowFrom_apply {d : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {h : ℝ} (hh : h ≠ 0) (τ : ℝ)
    {W_n H_n K_n : Ω → Euc d} {z : Ω → Euc2 d}
    (hW : StronglyMeasurable[m0] W_n) (hH : StronglyMeasurable[m0] H_n)
    (hK : StronglyMeasurable[m0] K_n) (hz : StronglyMeasurable[m0] z) :
    StronglyMeasurable[m0] (fun ω ↦ arcFlowFrom hf γ u h (W_n ω) (H_n ω) (K_n ω) (z ω) τ) :=
  Continuous.comp_stronglyMeasurable (f := fun ω ↦ (W_n ω, H_n ω, K_n ω, z ω))
    (g := fun p : Euc d × Euc d × Euc d × Euc2 d ↦
      arcFlowFrom hf γ u h p.1 p.2.1 p.2.2.1 p.2.2.2 τ)
    (continuous_arcFlowFrom_fixed_time hf γ u hh τ) (hW.prodMk (hH.prodMk (hK.prodMk hz)))

private lemma stronglyMeasurable_shiftedStepMap_apply {d : ℕ} {Ω : Type*}
    {m0 : MeasurableSpace Ω} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {h : ℝ} (hh : h ≠ 0)
    {W_n H_n K_n : Ω → Euc d} {z : Ω → Euc2 d}
    (hW : StronglyMeasurable[m0] W_n) (hH : StronglyMeasurable[m0] H_n)
    (hK : StronglyMeasurable[m0] K_n) (hz : StronglyMeasurable[m0] z) :
    StronglyMeasurable[m0] (fun ω ↦ shiftedStepMap hf γ u h (W_n ω) (H_n ω) (K_n ω) (z ω)) :=
  Continuous.comp_stronglyMeasurable (f := fun ω ↦ (W_n ω, H_n ω, K_n ω, z ω))
    (g := fun p : Euc d × Euc d × Euc d × Euc2 d ↦
      shiftedStepMap hf γ u h p.1 p.2.1 p.2.2.1 p.2.2.2)
    (continuous_shiftedStepMap_params hf γ u hh) (hW.prodMk (hH.prodMk (hK.prodMk hz)))

private lemma stronglyMeasurable_step_increments {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {t : ℕ → ℝ} (ht : IsTimeGrid t) (n : ℕ) :
    StronglyMeasurable[ℱ (t (n + 1)).toNNReal] (fun ω ↦ W (t (n + 1)) ω - W (t n) ω) ∧
      StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
        (fun ω ↦ brownianH (fun r ↦ W r ω) (t n) (t (n + 1))) ∧
      StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
        (fun ω ↦ brownianK (fun r ↦ W r ω) (t n) (t (n + 1))) := by
  have hw1 : StronglyMeasurable[ℱ (t (n + 1)).toNNReal] (fun ω ↦ W (t (n + 1)) ω) := by
    simpa [Real.coe_toNNReal _ (ht.nonneg (n + 1))] using hW.adapted (t (n + 1)).toNNReal
  have hw0 : StronglyMeasurable[ℱ (t (n + 1)).toNNReal] (fun ω ↦ W (t n) ω) := by
    simpa [Real.coe_toNNReal _ (ht.nonneg n)] using
      (hW.adapted (t n).toNNReal).mono (ℱ.mono (Real.toNNReal_le_toNNReal (ht.le_succ n)))
  exact ⟨hw1.sub hw0, stronglyMeasurable_brownianH hW (ht.nonneg n) (ht.le_succ n),
    stronglyMeasurable_brownianK hW (ht.nonneg n) (ht.le_succ n)⟩

lemma stronglyMeasurable_shiftedApprox {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {zTilde₀ : Ω → Euc2 d}
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀) :
    ∀ n : ℕ, StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ shiftedApprox hf γ u t (fun r ↦ W r ω) (zTilde₀ ω) n)
  | 0 => hzTilde₀.mono (ℱ.mono bot_le)
  | n + 1 => by
      have ih := (stronglyMeasurable_shiftedApprox hW hf γ u ht hzTilde₀ n).mono
        (ℱ.mono (Real.toNNReal_le_toNNReal (ht.le_succ n)))
      obtain ⟨hWn, hHn, hKn⟩ := stronglyMeasurable_step_increments hW ht n
      simp_rw [shiftedApprox_succ_step]
      exact stronglyMeasurable_shiftedStepMap_apply hf γ u (ht.stepSize_pos n).ne' hWn hHn hKn ih

lemma stronglyMeasurable_arcFlow {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (n : ℕ) (s : ℝ) :
    StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
      (fun ω ↦ arcFlow hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) := by
  have hz_n : StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
      (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) (t n)) := by
    have h1 := stronglyMeasurable_uldFlow hW hf γ u hz₀ (t n).toNNReal
    rw [Real.coe_toNNReal _ (ht.nonneg n)] at h1
    exact h1.mono (ℱ.mono (Real.toNNReal_le_toNNReal (ht.le_succ n)))
  obtain ⟨hWn, hHn, hKn⟩ := stronglyMeasurable_step_increments hW ht n
  simp_rw [arcFlow_def]
  exact stronglyMeasurable_arcFlowFrom_apply hf γ u (ht.stepSize_pos n).ne' (s - t n)
    hWn hHn hKn hz_n

lemma stronglyMeasurable_hatFlow {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {zTilde₀ : Ω → Euc2 d}
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀) (n : ℕ) (s : ℝ) :
    StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
      (fun ω ↦ hatFlow hf γ u t (fun r ↦ W r ω) (zTilde₀ ω) n s) := by
  have hz_n : StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
      (fun ω ↦ shiftedApprox hf γ u t (fun r ↦ W r ω) (zTilde₀ ω) n) :=
    (stronglyMeasurable_shiftedApprox hW hf γ u ht hzTilde₀ n).mono
      (ℱ.mono (Real.toNNReal_le_toNNReal (ht.le_succ n)))
  obtain ⟨hWn, hHn, hKn⟩ := stronglyMeasurable_step_increments hW ht n
  simp_rw [hatFlow_def]
  exact stronglyMeasurable_arcFlowFrom_apply hf γ u (ht.stepSize_pos n).ne' (s - t n)
    hWn hHn hKn hz_n

lemma stronglyMeasurable_primeApprox {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) :
    ∀ n : ℕ, StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ primeApprox hf γ u t (fun r ↦ W r ω) (z₀ ω) n)
  | 0 => hz₀.mono (ℱ.mono bot_le)
  | n + 1 => by
      have ha := stronglyMeasurable_arcFlow hW hf γ u ht hz₀ n (t (n + 1))
      have hKn := stronglyMeasurable_brownianK hW (ht.nonneg n) (ht.le_succ n)
      have hc : StronglyMeasurable[ℱ (t (n + 1)).toNNReal]
          (fun ω ↦ vec2 (0 : Euc d)
            (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))) :=
        continuous_vec2.comp_stronglyMeasurable
          ((stronglyMeasurable_const (b := (0 : Euc d))).prodMk
            (hKn.const_smul ((12 : ℝ) * sigmaVal γ u)))
      have hsum : StronglyMeasurable[ℱ (t (n + 1)).toNNReal] (fun ω ↦
          arcFlow hf γ u t (fun r ↦ W r ω) (z₀ ω) n (t (n + 1)) +
          vec2 (0 : Euc d)
            (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))) :=
        ha.add hc
      simp_rw [primeApprox_succ]
      exact hsum

lemma stronglyMeasurable_yErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (lam : ℝ) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀) (n : ℕ) :
    StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) := by
  have h1 := stronglyMeasurable_shiftedApprox hW hf γ u ht hzTilde₀ n
  have h2 : StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) (t n)) := by
    simpa [Real.coe_toNNReal _ (ht.nonneg n)] using
      stronglyMeasurable_uldFlow hW hf γ u hz₀ (t n).toNNReal
  exact (continuous_coordTransform γ lam).comp_stronglyMeasurable (h1.sub h2)

lemma stronglyMeasurable_yTildeErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (lam : ℝ) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀) (n : ℕ) :
    StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ yTildeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) :=
  (continuous_coordTransform γ lam).comp_stronglyMeasurable
    ((stronglyMeasurable_shiftedApprox hW hf γ u ht hzTilde₀ n).sub
      (stronglyMeasurable_primeApprox hW hf γ u ht hz₀ n))

lemma stronglyMeasurable_yPrimeErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (lam : ℝ) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (n : ℕ) :
    StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ yPrimeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) n) := by
  have h1 := stronglyMeasurable_primeApprox hW hf γ u ht hz₀ n
  have h2 : StronglyMeasurable[ℱ (t n).toNNReal]
      (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) (t n)) := by
    simpa [Real.coe_toNNReal _ (ht.nonneg n)] using
      stronglyMeasurable_uldFlow hW hf γ u hz₀ (t n).toNNReal
  exact (continuous_coordTransform γ lam).comp_stronglyMeasurable (h1.sub h2)

lemma stronglyMeasurable_uncurry_arcFlow {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (n : ℕ) :
    StronglyMeasurable (Function.uncurry fun s ω ↦
      arcFlow hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) :=
  stronglyMeasurable_uncurry_of_continuous
    (fun ω ↦ continuous_arcFlow hf γ u t (fun r ↦ W r ω) (z₀ ω) n)
    (fun s ↦ (stronglyMeasurable_arcFlow hW hf γ u ht hz₀ n s).mono (ℱ.le _))

lemma memLp_arcFlowFrom {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (n : ℕ) {z : Ω → Euc2 d}
    (hz_m : StronglyMeasurable z) {p : ℝ} (hp : 1 ≤ p)
    (hz_mem : MemLp z (ENNReal.ofReal p) P) (s : ℝ) :
    MemLp (fun ω ↦ arcFlowFrom hf γ u (stepSize t n)
      (W (t (n + 1)) ω - W (t n) ω)
      (brownianH (fun r ↦ W r ω) (t n) (t (n + 1)))
      (brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))
      (z ω) (s - t n)) (ENNReal.ofReal p) P := by
  have hP := hW.isProbabilityMeasure
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  obtain ⟨hW_law, hH_law, hK_law, _⟩ :=
    hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) (ht.le_succ n)
  have hW_mem : MemLp (fun ω ↦ W (t (n + 1)) ω - W (t n) ω) (ENNReal.ofReal p) P :=
    hW_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hH_mem : MemLp (fun ω ↦ brownianH (fun r ↦ W r ω) (t n) (t (n + 1))) (ENNReal.ofReal p) P :=
    hH_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hK_mem : MemLp (fun ω ↦ brownianK (fun r ↦ W r ω) (t n) (t (n + 1))) (ENNReal.ofReal p) P :=
    hK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
  have hm : StronglyMeasurable (fun ω ↦ arcFlowFrom hf γ u (stepSize t n)
      (W (t (n + 1)) ω - W (t n) ω) (brownianH (fun r ↦ W r ω) (t n) (t (n + 1)))
      (brownianK (fun r ↦ W r ω) (t n) (t (n + 1))) (z ω) (s - t n)) := by
    have hw1 : StronglyMeasurable (fun ω ↦ W (t (n + 1)) ω) :=
      (hW.adapted (t (n + 1)).toNNReal).mono (ℱ.le _) |> fun h ↦ by
        simpa [Real.coe_toNNReal _ (ht.nonneg (n + 1))] using h
    have hw0 : StronglyMeasurable (fun ω ↦ W (t n) ω) :=
      (hW.adapted (t n).toNNReal).mono (ℱ.le _) |> fun h ↦ by
        simpa [Real.coe_toNNReal _ (ht.nonneg n)] using h
    have hWn : StronglyMeasurable (fun ω ↦ W (t (n + 1)) ω - W (t n) ω) := hw1.sub hw0
    have hH_m := (stronglyMeasurable_brownianH hW (ht.nonneg n) (ht.le_succ n)).mono (ℱ.le _)
    have hK_m := (stronglyMeasurable_brownianK hW (ht.nonneg n) (ht.le_succ n)).mono (ℱ.le _)
    exact stronglyMeasurable_arcFlowFrom_apply hf γ u (ht.stepSize_pos n).ne' (s - t n)
      hWn hH_m hK_m hz_m
  let cτ : ℝ := Real.exp ((1 + |γ| + |u| * M) * |s - t n|)
  let env : Ω → ℝ := fun ω ↦ cτ * (‖z ω‖ + |s - t n| * (‖uldDrift γ u f 0‖ +
    (1 + |γ|) * sigmaVal γ u *
      (‖brownianH (fun r ↦ W r ω) (t n) (t (n + 1))‖ +
        6 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖) +
    (|sigmaVal γ u / stepSize t n|) *
      (‖W (t (n + 1)) ω - W (t n) ω‖ +
        12 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)))
  have henv : MemLp env (ENNReal.ofReal p) P := by
    have hHK : MemLp (fun ω ↦ (1 + |γ|) * sigmaVal γ u *
        (‖brownianH (fun r ↦ W r ω) (t n) (t (n + 1))‖ +
          6 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)) (ENNReal.ofReal p) P :=
      (hH_mem.norm.add (hK_mem.norm.const_mul 6)).const_mul _
    have hWK : MemLp (fun ω ↦ (|sigmaVal γ u / stepSize t n|) *
        (‖W (t (n + 1)) ω - W (t n) ω‖ +
          12 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)) (ENNReal.ofReal p) P :=
      (hW_mem.norm.add (hK_mem.norm.const_mul 12)).const_mul _
    have hsum : MemLp (fun ω ↦ ‖uldDrift γ u f 0‖ +
        (1 + |γ|) * sigmaVal γ u *
          (‖brownianH (fun r ↦ W r ω) (t n) (t (n + 1))‖ +
            6 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖) +
        (|sigmaVal γ u / stepSize t n|) *
          (‖W (t (n + 1)) ω - W (t n) ω‖ +
            12 * ‖brownianK (fun r ↦ W r ω) (t n) (t (n + 1))‖)) (ENNReal.ofReal p) P :=
      ((memLp_const _).add hHK).add hWK
    exact (hz_mem.norm.add (hsum.const_mul |s - t n|)).const_mul cτ
  exact henv.mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦
    norm_arcFlowFrom_le hf γ u (ht.stepSize_pos n).ne' _ _ _ (z ω) (s - t n))

lemma memLp_shiftedApprox {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {zTilde₀ : Ω → Euc2 d}
    (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀) {p : ℝ} (hp : 1 ≤ p)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal p) P) :
    ∀ n : ℕ, MemLp (fun ω ↦ shiftedApprox hf γ u t (fun r ↦ W r ω) (zTilde₀ ω) n)
      (ENNReal.ofReal p) P
  | 0 => hzTilde₀_mem
  | n + 1 => by
      have ih := memLp_shiftedApprox hW hf γ u ht hzTilde₀ hp hzTilde₀_mem n
      have hzm := (stronglyMeasurable_shiftedApprox hW hf γ u ht hzTilde₀ n).mono (ℱ.le _)
      have harc := memLp_arcFlowFrom hW hf γ u ht n hzm hp ih (t (n + 1))
      have hP := hW.isProbabilityMeasure
      obtain ⟨_, _, hK_law, _⟩ :=
        hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) (ht.le_succ n)
      have hK_mem : MemLp (fun ω ↦ brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))
          (ENNReal.ofReal p) P := hK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
      have hK_vec_m : StronglyMeasurable (fun ω ↦ vec2 (0 : Euc d)
          (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))) :=
        continuous_vec2.comp_stronglyMeasurable
          ((stronglyMeasurable_const (b := (0 : Euc d))).prodMk
            (((stronglyMeasurable_brownianK hW (ht.nonneg n) (ht.le_succ n)).mono
              (ℱ.le _)).const_smul ((12 : ℝ) * sigmaVal γ u)))
      have hK_vec : MemLp (fun ω ↦ vec2 (0 : Euc d)
          (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1))))
          (ENNReal.ofReal p) P := by
        refine (hK_mem.norm.const_mul |(12 : ℝ) * sigmaVal γ u|).mono'
          hK_vec_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
        rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, Real.norm_eq_abs,
          Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      have hsum : MemLp (fun ω ↦
          arcFlowFrom hf γ u (stepSize t n)
            (W (t (n + 1)) ω - W (t n) ω)
            (brownianH (fun r ↦ W r ω) (t n) (t (n + 1)))
            (brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))
            (shiftedApprox hf γ u t (fun r ↦ W r ω) (zTilde₀ ω) n) (t (n + 1) - t n) +
          vec2 (0 : Euc d)
            (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1))))
          (ENNReal.ofReal p) P := harc.add hK_vec
      simp_rw [shiftedApprox_succ, hatFlow_def]
      exact hsum

lemma memLp_arcFlow {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℝ} (hp : 1 ≤ p)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) (s : ℝ) :
    MemLp (fun ω ↦ arcFlow hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) (ENNReal.ofReal p) P := by
  have hz_n_m : StronglyMeasurable (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) (t n)) :=
    stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ (ht.nonneg n)
  have hz_n_mem : MemLp (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) (t n))
      (ENNReal.ofReal p) P :=
    memLp_uldFlow_of_memLp_init hW hf γ u hz₀ hp (ht.nonneg n) ⟨ht.nonneg n, le_rfl⟩ hz₀_mem
  exact memLp_arcFlowFrom hW hf γ u ht n hz_n_m hp hz_n_mem s

lemma memLp_arcX {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℝ} (hp : 1 ≤ p)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) (s : ℝ) :
    MemLp (fun ω ↦ arcX hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) (ENNReal.ofReal p) P := by
  have h := memLp_arcFlow hW hf γ u ht hz₀ hp hz₀_mem n s
  have hm : AEStronglyMeasurable (fun ω ↦ arcX hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) P :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
      ((stronglyMeasurable_arcFlow hW hf γ u ht hz₀ n s).mono (ℱ.le _))).aestronglyMeasurable
  exact h.norm.mono' hm (ae_of_all P fun ω ↦ norm_fst_le_vec2 _)

lemma memLp_arcV {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℝ} (hp : 1 ≤ p)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) (s : ℝ) :
    MemLp (fun ω ↦ arcV hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) (ENNReal.ofReal p) P := by
  have h := memLp_arcFlow hW hf γ u ht hz₀ hp hz₀_mem n s
  have hm : AEStronglyMeasurable (fun ω ↦ arcV hf γ u t (fun r ↦ W r ω) (z₀ ω) n s) P :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
      ((stronglyMeasurable_arcFlow hW hf γ u ht hz₀ n s).mono (ℱ.le _))).aestronglyMeasurable
  exact h.norm.mono' hm (ae_of_all P fun ω ↦ norm_snd_le_vec2 _)

lemma memLp_primeApprox {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℝ} (hp : 1 ≤ p)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) :
    ∀ n : ℕ, MemLp (fun ω ↦ primeApprox hf γ u t (fun r ↦ W r ω) (z₀ ω) n)
      (ENNReal.ofReal p) P
  | 0 => hz₀_mem
  | n + 1 => by
      have harc := memLp_arcFlow hW hf γ u ht hz₀ hp hz₀_mem n (t (n + 1))
      have hP := hW.isProbabilityMeasure
      obtain ⟨_, _, hK_law, _⟩ :=
        hk_st_laws_and_indep hW.toIsStandardBrownianVec (ht.nonneg n) (ht.le_succ n)
      have hK_mem : MemLp (fun ω ↦ brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))
          (ENNReal.ofReal p) P := hK_law.hasGaussianLaw.memLp (p := ENNReal.ofReal p) (by simp)
      have hK_vec_m : StronglyMeasurable (fun ω ↦ vec2 (0 : Euc d)
          (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1)))) :=
        continuous_vec2.comp_stronglyMeasurable
          ((stronglyMeasurable_const (b := (0 : Euc d))).prodMk
            (((stronglyMeasurable_brownianK hW (ht.nonneg n) (ht.le_succ n)).mono
              (ℱ.le _)).const_smul ((12 : ℝ) * sigmaVal γ u)))
      have hK_vec : MemLp (fun ω ↦ vec2 (0 : Euc d)
          (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1))))
          (ENNReal.ofReal p) P := by
        refine (hK_mem.norm.const_mul |(12 : ℝ) * sigmaVal γ u|).mono'
          hK_vec_m.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
        rw [norm_vec2_eq, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul, Real.norm_eq_abs,
          Real.sqrt_sq (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
      have hsum : MemLp (fun ω ↦
          arcFlow hf γ u t (fun r ↦ W r ω) (z₀ ω) n (t (n + 1)) +
          vec2 (0 : Euc d)
            (((12 : ℝ) * sigmaVal γ u) • brownianK (fun r ↦ W r ω) (t n) (t (n + 1))))
          (ENNReal.ofReal p) P := harc.add hK_vec
      simp_rw [primeApprox_succ]
      exact hsum

lemma memLp_coordTransform {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ lam : ℝ) {p : ℝ} {Z : Ω → Euc2 d} (hZ : MemLp Z (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ coordTransform γ lam (Z ω)) (ENNReal.ofReal p) P :=
  (hZ.norm.const_mul (|lam| + |etaVal γ lam| + 2)).mono'
    ((continuous_coordTransform γ lam).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ norm_coordTransform_le γ lam (Z ω))

lemma memLp_yErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (lam : ℝ) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    {p : ℝ} (hp : 1 ≤ p) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal p) P) (n : ℕ) :
    MemLp (fun ω ↦ yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n)
      (ENNReal.ofReal p) P := by
  have h1 := memLp_shiftedApprox hW hf γ u ht hzTilde₀ hp hzTilde₀_mem n
  have h2 := memLp_uldFlow_of_memLp_init hW hf γ u hz₀ hp (ht.nonneg n) ⟨ht.nonneg n, le_rfl⟩
    hz₀_mem
  exact memLp_coordTransform γ lam (h1.sub h2)

lemma memLp_yTildeErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (lam : ℝ) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    {p : ℝ} (hp : 1 ≤ p) (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal p) P) (n : ℕ) :
    MemLp (fun ω ↦ yTildeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n)
      (ENNReal.ofReal p) P :=
  memLp_coordTransform γ lam ((memLp_shiftedApprox hW hf γ u ht hzTilde₀ hp hzTilde₀_mem n).sub
    (memLp_primeApprox hW hf γ u ht hz₀ hp hz₀_mem n))

lemma memLp_yPrimeErr {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {t : ℕ → ℝ} (ht : IsTimeGrid t) (lam : ℝ) {z₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) {p : ℝ} (hp : 1 ≤ p)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) (n : ℕ) :
    MemLp (fun ω ↦ yPrimeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) n) (ENNReal.ofReal p) P := by
  have h1 := memLp_primeApprox hW hf γ u ht hz₀ hp hz₀_mem n
  have h2 := memLp_uldFlow_of_memLp_init hW hf γ u hz₀ hp (ht.nonneg n) ⟨ht.nonneg n, le_rfl⟩
    hz₀_mem
  exact memLp_coordTransform γ lam (h1.sub h2)

end StabilityMeasurabilityAndMoments

end Papers.arxiv_2101_03446
