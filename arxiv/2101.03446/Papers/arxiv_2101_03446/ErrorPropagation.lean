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

public import Papers.arxiv_2101_03446.DimensionFree

import TauCeti.MeasureTheory.Function.L2Space
import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Flow and Global Error Propagation (Appendix B, Part 2)

Formalizes the second half of Appendix B of Foster–Lyons–Oberhauser (`arXiv:2101.03446`):

* `constC1Rep`, `norm_coordTransform_arcFlowFrom_diff_le`, `norm_yTildeErr_succ_sub_yErr_le`,
  `norm_yTildeErr_succ_sub_yErr_le_of_eq_pos`, `condLpNorm_yTildeErr_succ_sub_yErr_le`,
  `lpNorm_yTildeErr_succ_sub_yErr_le` (`thm:error_flow`): sharp repaired dimension-free
  `C_1^{rep} h_n` bound on `\widetilde{y}_{n+1} - y_n` (accounting for the nonzero initial position
  discrepancy `\widetilde{x}_n - x_{t_n}` omitted between `L1482` and `L1484`, `L1496` and `L1497`,
  and recovering the literal `constC1` when `\widetilde{x}_n = x_{t_n}`).
* `lpNorm_sub_condExp_le`: conditional-expectation Pythagorean contraction in `L_2`.
* `lpNorm_yErr_succ_sq_le` (`thm:error_propagation`): global one-step `L_2` error recursion
  for `y_{n+1} = y'_{n+1} + \widetilde{y}_{n+1}`, plus `lpNorm_geometric_step_bound` for solving
  constant-step recursions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ErrorFlowAndPropagation

/-- Repaired dimension-free constant `C_1^{rep}` for `thm:error_flow` (`L1475`), adding the initial
position discrepancy term `(2 * u * M / (η - lam)) * (1 + (1 / 2) * (γ + u * M * h) * h * exp(...))`
to `constC1` (in `L1483–1484` and `L1496–1497`, `∇f(\widehat{x}_r) - ∇f(\wx_r)` was bounded by
`M ∫_{t_n}^r ‖\widehat{v}_w - \wv_w‖ dw`, omitting `M ‖\widetilde{x}_n - x_{t_n}‖`). -/
noncomputable def constC1Rep (γ u M lam h : ℝ) : ℝ :=
  constC1 γ u M lam h +
    (2 * u * M / (etaVal γ lam - lam)) *
      (1 + (1 / 2) * (γ + u * M * h) * h * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2))

lemma constC1Rep_def (γ u M lam h : ℝ) :
    constC1Rep γ u M lam h =
      constC1 γ u M lam h +
        (2 * u * M / (etaVal γ lam - lam)) *
          (1 + (1 / 2) * (γ + u * M * h) * h * Real.exp (γ * h + (1 / 2) * u * M * h ^ 2)) :=
  rfl

lemma constC1_nonneg {γ u M lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hlam : 2 * lam < γ) (hh : 0 ≤ h) :
    0 ≤ constC1 γ u M lam h := by
  rw [constC1_def]
  have hη : 0 ≤ etaVal γ lam := by rw [etaVal_def]; linarith
  have hsub : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
  positivity

lemma constC1_le_constC1Rep {γ u M lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hlam : 2 * lam < γ) (hh : 0 ≤ h) :
    constC1 γ u M lam h ≤ constC1Rep γ u M lam h := by
  unfold constC1Rep
  have hsub : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
  exact le_add_of_nonneg_right (by positivity)

lemma constC1Rep_nonneg {γ u M lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hM : 0 ≤ M)
    (hlam : 2 * lam < γ) (hh : 0 ≤ h) :
    0 ≤ constC1Rep γ u M lam h :=
  (constC1_nonneg hγ hu hM hlam hh).trans (constC1_le_constC1Rep hγ hu hM hlam hh)

private lemma sq_add_sq_le_add_sqrt2 {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (A + C) ^ 2 + (B + C) ^ 2 ≤ (A + B + √2 * C) ^ 2 := by
  have hsqrt : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq2 : (√2 * C) ^ 2 = 2 * C ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 : 0 ≤ (√2 - 1) * (2 * C * (A + B)) := mul_nonneg (by linarith) (by positivity)
  nlinarith [mul_nonneg hA hB]

/-- Pathwise deterministic bound for `thm:error_flow` (`L1479–1512`, repaired):
`‖\widetilde{y}_{n+1} - y_n‖ ≤ constC1Rep γ u M lam h_n * h_n * ‖y_n‖`.
Moreover, whenever `\widetilde{x}_n = x_{t_n}` (`z₁ 0 = z₂ 0`), the literal `constC1` holds. -/
theorem norm_coordTransform_arcFlowFrom_diff_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam h : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ) (hh : 0 ≤ h)
    (W_n H_n K_n : Euc d) (z₁ z₂ : Euc2 d) :
    ‖coordTransform γ lam (arcFlowFrom hf γ u h W_n H_n K_n z₁ h -
        arcFlowFrom hf γ u h W_n H_n K_n z₂ h) -
      coordTransform γ lam (z₁ - z₂)‖ ≤
      Real.exp (γ * h + (1 / 2) * u * M * h ^ 2) * (γ + u * M * h) * h *
        (‖z₁ 1 - z₂ 1‖ + (1 / 2) * u * M * h * ‖z₁ 0 - z₂ 0‖) +
      √2 * u * M * h * ‖z₁ 0 - z₂ 0‖ := by
  have hM : 0 ≤ M := hf.hM
  let η := etaVal γ lam
  have hη_nn : 0 ≤ η := by simp only [η, etaVal_def]; linarith
  let g₁ := arcFlowFrom hf γ u h W_n H_n K_n z₁
  let g₂ := arcFlowFrom hf γ u h W_n H_n K_n z₂
  let φ : ℝ → ℝ := fun s ↦ ‖g₁ s 1 - g₂ s 1‖
  have hφ_cont : Continuous φ :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp
      (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₁)).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp
        (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₂))).norm
  have hdiff_int : ∀ s : ℝ, g₁ s - g₂ s = (z₁ - z₂) +
      ∫ r in (0 : ℝ)..s, (uldDrift γ u f (g₁ r) - uldDrift γ u f (g₂ r)) := fun s ↦ by
    dsimp only [g₁, g₂]
    have hi₁ : IntervalIntegrable
        (fun r ↦ shiftedOdeField γ u h f W_n H_n K_n (arcFlowFrom hf γ u h W_n H_n K_n z₁ r))
        volume 0 s :=
      ((lipschitzWith_shiftedOdeField hf γ u h W_n H_n K_n).continuous.comp
        (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₁)).intervalIntegrable (μ := volume) 0 s
    have hi₂ : IntervalIntegrable
        (fun r ↦ shiftedOdeField γ u h f W_n H_n K_n (arcFlowFrom hf γ u h W_n H_n K_n z₂ r))
        volume 0 s :=
      ((lipschitzWith_shiftedOdeField hf γ u h W_n H_n K_n).continuous.comp
        (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₂)).intervalIntegrable (μ := volume) 0 s
    rw [arcFlowFrom_eq_integral hf γ u h W_n H_n K_n z₁ s,
      arcFlowFrom_eq_integral hf γ u h W_n H_n K_n z₂ s]
    have hsub := intervalIntegral.integral_sub hi₁ hi₂
    have hcongr : ∫ r in (0 : ℝ)..s,
          (shiftedOdeField γ u h f W_n H_n K_n (g₁ r) -
            shiftedOdeField γ u h f W_n H_n K_n (g₂ r)) =
        ∫ r in (0 : ℝ)..s, (uldDrift γ u f (g₁ r) - uldDrift γ u f (g₂ r)) :=
      intervalIntegral.integral_congr fun r _ ↦
        shiftedOdeField_sub_eq_uldDrift_sub γ u h f W_n H_n K_n (g₁ r) (g₂ r)
    dsimp only [g₁, g₂] at hcongr
    rw [← hcongr, hsub]
    abel
  let p0 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 0
  let p1 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 1
  have hdr_c : Continuous fun r ↦ uldDrift γ u f (g₁ r) - uldDrift γ u f (g₂ r) :=
    ((lipschitzWith_uldDrift hf γ u).continuous.comp
      (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₁)).sub
      ((lipschitzWith_uldDrift hf γ u).continuous.comp
        (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₂))
  have hx_diff : ∀ s : ℝ, g₁ s 0 - g₂ s 0 = (z₁ 0 - z₂ 0) +
      ∫ r in (0 : ℝ)..s, (g₁ r 1 - g₂ r 1) := fun s ↦ by
    have h0 := congrArg p0 (hdiff_int s)
    simp only [map_add] at h0
    rw [← p0.intervalIntegral_comp_comm (hdr_c.intervalIntegrable (μ := volume) 0 s)] at h0
    simp only [p0, PiLp.proj_apply, PiLp.sub_apply, uldDrift_def, vec2_zero] at h0
    exact h0
  have hv_diff : ∀ s : ℝ, g₁ s 1 - g₂ s 1 = (z₁ 1 - z₂ 1) +
      ∫ r in (0 : ℝ)..s,
        (-γ • (g₁ r 1 - g₂ r 1) - u • (gradient f (g₁ r 0) - gradient f (g₂ r 0))) :=
    fun s ↦ by
      have h1 := congrArg p1 (hdiff_int s)
      simp only [map_add] at h1
      rw [← p1.intervalIntegral_comp_comm (hdr_c.intervalIntegrable (μ := volume) 0 s)] at h1
      simp only [p1, PiLp.proj_apply, PiLp.sub_apply] at h1
      rw [h1]
      congr 1
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [uldDrift_def, smul_sub]
      abel
  have hx_norm : ∀ s : ℝ, 0 ≤ s → ‖g₁ s 0 - g₂ s 0‖ ≤ ‖z₁ 0 - z₂ 0‖ + ∫ r in (0 : ℝ)..s, φ r :=
    fun s hs ↦ by
      rw [hx_diff s]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs))
  have hgrad_norm : ∀ s : ℝ, 0 ≤ s → ‖gradient f (g₁ s 0) - gradient f (g₂ s 0)‖ ≤
      M * ‖z₁ 0 - z₂ 0‖ + M * ∫ r in (0 : ℝ)..s, φ r := fun s hs ↦ by
    calc ‖gradient f (g₁ s 0) - gradient f (g₂ s 0)‖
        ≤ M * ‖g₁ s 0 - g₂ s 0‖ := hf.norm_gradient_sub_le _ _
      _ ≤ M * (‖z₁ 0 - z₂ 0‖ + ∫ r in (0 : ℝ)..s, φ r) :=
          mul_le_mul_of_nonneg_left (hx_norm s hs) hM
      _ = M * ‖z₁ 0 - z₂ 0‖ + M * ∫ r in (0 : ℝ)..s, φ r := by ring
  let Φ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, φ r
  have hΦ_cont : Continuous Φ := continuous_iterated_one hφ_cont 0
  have hφ_le : ∀ s : ℝ, 0 ≤ s →
      φ s ≤ ‖z₁ 1 - z₂ 1‖ + u * M * ‖z₁ 0 - z₂ 0‖ * s + γ * Φ s +
        u * M * ∫ r in (0 : ℝ)..s, Φ r := fun s hs ↦ by
    dsimp [φ]
    rw [hv_diff s]
    have hbd_c : Continuous fun r ↦ γ * φ r + u * M * ‖z₁ 0 - z₂ 0‖ + u * M * Φ r :=
      ((hφ_cont.const_mul γ).add continuous_const).add (hΦ_cont.const_mul (u * M))
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le hs (.of_forall fun r hr ↦ by
      calc ‖-γ • (g₁ r 1 - g₂ r 1) - u • (gradient f (g₁ r 0) - gradient f (g₂ r 0))‖
          ≤ ‖-γ • (g₁ r 1 - g₂ r 1)‖ + ‖u • (gradient f (g₁ r 0) - gradient f (g₂ r 0))‖ :=
            norm_sub_le _ _
        _ = γ * φ r + u * ‖gradient f (g₁ r 0) - gradient f (g₂ r 0)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hγ,
              Real.norm_of_nonneg hu]
        _ ≤ γ * φ r + u * (M * ‖z₁ 0 - z₂ 0‖ + M * Φ r) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgrad_norm r hr.1.le) hu)
        _ = γ * φ r + u * M * ‖z₁ 0 - z₂ 0‖ + u * M * Φ r := by ring)
      (hbd_c.intervalIntegrable (μ := volume) 0 s)
    have h12_i : IntervalIntegrable (fun r ↦ γ * φ r + u * M * ‖z₁ 0 - z₂ 0‖) volume 0 s :=
      ((hφ_cont.const_mul γ).add continuous_const).intervalIntegrable (μ := volume) 0 s
    have h3_i : IntervalIntegrable (fun r ↦ u * M * Φ r) volume 0 s :=
      (hΦ_cont.const_mul (u * M)).intervalIntegrable (μ := volume) 0 s
    have h1_i : IntervalIntegrable (fun r ↦ γ * φ r) volume 0 s :=
      (hφ_cont.const_mul γ).intervalIntegrable (μ := volume) 0 s
    rw [intervalIntegral.integral_add h12_i h3_i,
      intervalIntegral.integral_add h1_i (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul] at hint_le
    exact (norm_add_le _ _).trans (by dsimp [Φ] at hint_le ⊢; linarith)
  let V0 := ‖z₁ 1 - z₂ 1‖ + (1 / 2) * u * M * h * ‖z₁ 0 - z₂ 0‖
  have hV0_nn : 0 ≤ V0 := by positivity
  have hΦ_bound : ∀ t ∈ Icc (0 : ℝ) h,
      ∫ s in (0 : ℝ)..t, φ s ≤ V0 * (t - 0) ^ (1 : ℝ) +
        ∫ s in (0 : ℝ)..t, (γ + u * M * (s - 0)) * ∫ r in (0 : ℝ)..s, φ r := fun t ht ↦ by
    let ψ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, Φ r
    have hψ_cont : Continuous ψ := continuous_iterated_one hΦ_cont 0
    have h123_c : Continuous fun s ↦ ‖z₁ 1 - z₂ 1‖ + u * M * ‖z₁ 0 - z₂ 0‖ * s + γ * Φ s :=
      (continuous_const.add (continuous_const.mul continuous_id)).add (hΦ_cont.const_mul γ)
    have h12_c : Continuous fun s ↦ ‖z₁ 1 - z₂ 1‖ + u * M * ‖z₁ 0 - z₂ 0‖ * s :=
      continuous_const.add (continuous_const.mul continuous_id)
    have h2_i : IntervalIntegrable (fun s ↦ u * M * ‖z₁ 0 - z₂ 0‖ * s) volume 0 t :=
      (continuous_const.mul continuous_id).intervalIntegrable (μ := volume) 0 t
    have hrhs_i : IntervalIntegrable
        (fun s ↦ (‖z₁ 1 - z₂ 1‖ + u * M * ‖z₁ 0 - z₂ 0‖ * s + γ * Φ s) + u * M * ψ s)
        volume 0 t :=
      (h123_c.add (hψ_cont.const_mul (u * M))).intervalIntegrable (μ := volume) 0 t
    have hmono := intervalIntegral.integral_mono_on ht.1
      (hφ_cont.intervalIntegrable (μ := volume) 0 t) hrhs_i (fun s hs ↦ hφ_le s hs.1)
    rw [intervalIntegral.integral_add (h123_c.intervalIntegrable (μ := volume) 0 t)
        ((hψ_cont.const_mul (u * M)).intervalIntegrable (μ := volume) 0 t),
      intervalIntegral.integral_add (h12_c.intervalIntegrable (μ := volume) 0 t)
        ((hΦ_cont.const_mul γ).intervalIntegrable (μ := volume) 0 t),
      intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) h2_i,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      show ∫ s in (0 : ℝ)..t, s = (1 / 2 : ℝ) * t ^ 2 by
        simpa using integral_sub_const_one 0 t,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hΦ_mono_int : ∀ s ∈ Icc (0 : ℝ) t, ψ s ≤ s * Φ s := fun s hs ↦ by
      have h1 := intervalIntegral.integral_mono_on hs.1
        (hΦ_cont.intervalIntegrable (μ := volume) 0 s)
        (intervalIntegrable_const (μ := volume)) fun r hr ↦ by
          exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
            (ae_of_all _ fun _ ↦ norm_nonneg _) (hφ_cont.intervalIntegrable (μ := volume) 0 s)
      simpa [ψ] using h1
    have hint2 : ∫ s in (0 : ℝ)..t, ψ s ≤ ∫ s in (0 : ℝ)..t, s * Φ s :=
      intervalIntegral.integral_mono_on ht.1
        (hψ_cont.intervalIntegrable (μ := volume) 0 t)
        ((continuous_id.mul hΦ_cont).intervalIntegrable (μ := volume) 0 t) hΦ_mono_int
    have hcomb_int : γ * (∫ s in (0 : ℝ)..t, Φ s) + u * M * (∫ s in (0 : ℝ)..t, s * Φ s) =
        ∫ s in (0 : ℝ)..t, (γ + u * M * (s - 0)) * Φ s := by
      have hpt : (fun s ↦ (γ + u * M * (s - 0)) * Φ s) =
          fun s ↦ γ * Φ s + u * M * (s * Φ s) := by funext s; ring
      have hc1_i : IntervalIntegrable (fun s ↦ γ * Φ s) volume 0 t :=
        (hΦ_cont.const_mul γ).intervalIntegrable (μ := volume) 0 t
      have hc2_i : IntervalIntegrable (fun s ↦ u * M * (s * Φ s)) volume 0 t :=
        (continuous_const.mul (continuous_id.mul hΦ_cont)).intervalIntegrable (μ := volume) 0 t
      rw [hpt, intervalIntegral.integral_add hc1_i hc2_i,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have ht_le : u * M * ‖z₁ 0 - z₂ 0‖ * ((1 / 2) * t ^ 2) ≤
        (1 / 2) * u * M * h * ‖z₁ 0 - z₂ 0‖ * t := by
      have : t * t ≤ h * t := mul_le_mul_of_nonneg_right ht.2 ht.1
      have : 0 ≤ u * M * ‖z₁ 0 - z₂ 0‖ := by positivity
      nlinarith
    have hrpow1 : (t - 0) ^ (1 : ℝ) = t := by simp
    rw [hrpow1]
    have hmul_int := mul_le_mul_of_nonneg_left hint2 (mul_nonneg hu hM)
    dsimp [V0]
    linarith [hmono, hmul_int, hcomb_int, ht_le]
  have hgr := gronwall_linear_rate_rpow hh hφ_cont.continuousOn hV0_nn hγ (mul_nonneg hu hM)
    le_rfl hΦ_bound
  let E_h := Real.exp (γ * h + (1 / 2) * u * M * h ^ 2)
  have hΦ_le_t : ∀ t ∈ Icc (0 : ℝ) h, Φ t ≤ V0 * E_h * t := fun t ht ↦ by
    have hgr_t := hgr t ht
    simp only [sub_zero, Real.rpow_one] at hgr_t
    have heq : V0 * Real.exp (γ * h + 1 / 2 * (u * M) * h ^ 2) * t = V0 * E_h * t := by
      dsimp [E_h]; congr 2; congr 1; ring
    rwa [heq] at hgr_t
  have hcomp_bound : ∀ μ : ℝ, μ ≤ γ →
      ‖(μ • (g₁ h 0 - g₂ h 0) + (g₁ h 1 - g₂ h 1)) -
        (μ • (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1))‖ ≤
        ((γ - μ) * h + (1 / 2) * u * M * h ^ 2) * E_h * V0 + u * M * h * ‖z₁ 0 - z₂ 0‖ := by
    intro μ hμ
    have hid : (μ • (g₁ h 0 - g₂ h 0) + (g₁ h 1 - g₂ h 1)) -
        (μ • (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1)) =
        (μ - γ) • (∫ r in (0 : ℝ)..h, (g₁ r 1 - g₂ r 1)) -
          u • ∫ r in (0 : ℝ)..h, (gradient f (g₁ r 0) - gradient f (g₂ r 0)) := by
      rw [hx_diff h, hv_diff h]
      have hi_v : IntervalIntegrable (fun r ↦ -γ • (g₁ r 1 - g₂ r 1)) volume 0 h :=
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp
          (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₁) |>.sub
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp
            (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₂))).const_smul (-γ)).intervalIntegrable
          0 h
      have hi_g : IntervalIntegrable
          (fun r ↦ u • (gradient f (g₁ r 0) - gradient f (g₂ r 0))) volume 0 h :=
        (((hf.lipschitzWith_gradient.continuous.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp
            (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₁))).sub
          (hf.lipschitzWith_gradient.continuous.comp
            ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp
              (continuous_arcFlowFrom hf γ u h W_n H_n K_n z₂)))).const_smul u).intervalIntegrable
          0 h
      rw [intervalIntegral.integral_sub hi_v hi_g, intervalIntegral.integral_smul,
        intervalIntegral.integral_smul]
      module
    rw [hid]
    have h1 : ‖(μ - γ) • ∫ r in (0 : ℝ)..h, (g₁ r 1 - g₂ r 1)‖ ≤ (γ - μ) * (V0 * E_h * h) := by
      have habs : |μ - γ| = γ - μ := by rw [abs_sub_comm, abs_of_nonneg]; linarith
      rw [norm_smul, Real.norm_eq_abs, habs]
      exact mul_le_mul_of_nonneg_left
        ((intervalIntegral.norm_integral_le_integral_norm hh).trans (hΦ_le_t h ⟨hh, le_rfl⟩))
        (by linarith)
    have h2 : ‖u • ∫ r in (0 : ℝ)..h, (gradient f (g₁ r 0) - gradient f (g₂ r 0))‖ ≤
        u * M * h * ‖z₁ 0 - z₂ 0‖ + (1 / 2) * u * M * h ^ 2 * E_h * V0 := by
      rw [norm_smul, Real.norm_of_nonneg hu]
      have hgi_i : IntervalIntegrable
          (fun r ↦ M * ‖z₁ 0 - z₂ 0‖ + M * (V0 * E_h * r)) volume 0 h :=
        (continuous_const.add (continuous_const.mul (continuous_const.mul continuous_id))
          ).intervalIntegrable (μ := volume) 0 h
      have hgi2_i : IntervalIntegrable (fun r ↦ M * (V0 * E_h * r)) volume 0 h :=
        (continuous_const.mul (continuous_const.mul continuous_id)).intervalIntegrable
          (μ := volume) 0 h
      have hgi := intervalIntegral.norm_integral_le_of_norm_le hh
        (.of_forall fun r hr ↦ (hgrad_norm r hr.1.le).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hΦ_le_t r ⟨hr.1.le, hr.2⟩) hM))) hgi_i
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) hgi2_i,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∫ r in (0 : ℝ)..h, r = (1 / 2 : ℝ) * h ^ 2 by
          simpa using integral_sub_const_one 0 h] at hgi
      have hmul := mul_le_mul_of_nonneg_left hgi hu
      linarith
    exact (norm_sub_le _ _).trans (by linarith [h1, h2])
  have hc0 := hcomp_bound lam (by linarith)
  have hc1 := hcomp_bound η (by simp only [η, etaVal_def]; linarith)
  let diffVec := coordTransform γ lam (g₁ h - g₂ h) - coordTransform γ lam (z₁ - z₂)
  have hd0_eq : diffVec 0 =
      (lam • (g₁ h 0 - g₂ h 0) + (g₁ h 1 - g₂ h 1)) -
        (lam • (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1)) := by
    simp [diffVec, coordTransform_def]
  have hd1_eq : diffVec 1 =
      (η • (g₁ h 0 - g₂ h 0) + (g₁ h 1 - g₂ h 1)) -
        (η • (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1)) := by
    simp [diffVec, coordTransform_def, η]
  let A := ((γ - lam) * h + (1 / 2) * u * M * h ^ 2) * E_h * V0
  let B := ((γ - η) * h + (1 / 2) * u * M * h ^ 2) * E_h * V0
  let C := u * M * h * ‖z₁ 0 - z₂ 0‖
  have hE_h_nn : 0 ≤ E_h := (Real.exp_pos _).le
  have hγ_lam : 0 ≤ γ - lam := by linarith
  have hγ_η : 0 ≤ γ - η := by simp only [η, etaVal_def]; linarith
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hC_nn : 0 ≤ C := by positivity
  have hnorm_sq : ‖diffVec‖ ^ 2 ≤ (A + B + √2 * C) ^ 2 := by
    have hvec_sq : ‖diffVec‖ ^ 2 = ‖diffVec 0‖ ^ 2 + ‖diffVec 1‖ ^ 2 := by
      have := norm_vec2_sq (diffVec 0) (diffVec 1)
      have heq : vec2 (diffVec 0) (diffVec 1) = diffVec := by apply vec2_ext <;> simp
      rwa [heq] at this
    rw [hvec_sq, hd0_eq, hd1_eq]
    have h0_sq : ‖(lam • (g₁ h 0 - g₂ h 0) + (g₁ h 1 - g₂ h 1)) -
        (lam • (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1))‖ ^ 2 ≤ (A + C) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc0 2
    have h1_sq : ‖(η • (g₁ h 0 - g₂ h 0) + (g₁ h 1 - g₂ h 1)) -
        (η • (z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1))‖ ^ 2 ≤ (B + C) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc1 2
    exact (add_le_add h0_sq h1_sq).trans (sq_add_sq_le_add_sqrt2 hA_nn hB_nn hC_nn)
  have hnorm_le := le_of_sq_le_sq hnorm_sq (by positivity)
  have hAB : A + B + √2 * C =
      E_h * (γ + u * M * h) * h * V0 + √2 * u * M * h * ‖z₁ 0 - z₂ 0‖ := by
    simp only [A, B, C, η, etaVal_def]
    ring
  rwa [hAB] at hnorm_le

/-- Pathwise form of `thm:error_flow` (`eq:error_flow`, repaired with `constC1Rep`):
`‖\widetilde{y}_{n+1} - y_n‖ ≤ constC1Rep γ u M lam h_n * h_n * ‖y_n‖`. -/
theorem norm_yTildeErr_succ_sub_yErr_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ) :
    ‖yTildeErr hf γ u t lam W z₀ zTilde₀ (n + 1) - yErr hf γ u t lam W z₀ zTilde₀ n‖ ≤
      constC1Rep γ u M lam (stepSize t n) * stepSize t n *
        ‖yErr hf γ u t lam W z₀ zTilde₀ n‖ := by
  let h_n := stepSize t n
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  have hM : 0 ≤ M := hf.hM
  let z₁ := shiftedApprox hf γ u t W zTilde₀ n
  let z₂ := uldFlow γ u f W z₀ (t n)
  have hmain := norm_coordTransform_arcFlowFrom_diff_le hf hγ hu hlam0 hlam hh_nn
    (W (t (n + 1)) - W (t n)) (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1)))
    z₁ z₂
  have hy_eq : yTildeErr hf γ u t lam W z₀ zTilde₀ (n + 1) =
      coordTransform γ lam
        (arcFlowFrom hf γ u h_n (W (t (n + 1)) - W (t n))
          (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1))) z₁ h_n -
        arcFlowFrom hf γ u h_n (W (t (n + 1)) - W (t n))
          (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1))) z₂ h_n) := by
    rw [yTildeErr_def, shiftedApprox_succ_sub_primeApprox_succ, hatFlow_def, arcFlow_def]
    rfl
  rw [hy_eq]
  change ‖coordTransform γ lam _ - coordTransform γ lam (z₁ - z₂)‖ ≤ _
  have hv_bd : ‖z₁ 1 - z₂ 1‖ ≤
      (√2 * etaVal γ lam / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖ :=
    norm_snd_le_coordTransform hlam0 hlam (z₁ - z₂)
  have hx_bd : ‖z₁ 0 - z₂ 0‖ ≤
      (√2 / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖ :=
    norm_fst_le_coordTransform hlam (z₁ - z₂)
  have hsqrt2_le : √2 ≤ 2 := by
    have : √2 ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have hx_bd2 : ‖z₁ 0 - z₂ 0‖ ≤
      (2 / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖ := by
    have hsub : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
    exact hx_bd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hsqrt2_le hsub.le) (norm_nonneg _))
  let E_h := Real.exp (γ * h_n + (1 / 2) * u * M * h_n ^ 2)
  have hE_nn : 0 ≤ E_h := (Real.exp_pos _).le
  have hsub_pos : 0 < etaVal γ lam - lam := by rw [etaVal_def]; linarith
  calc ‖coordTransform γ lam (arcFlowFrom hf γ u h_n _ _ _ z₁ h_n -
          arcFlowFrom hf γ u h_n _ _ _ z₂ h_n) - coordTransform γ lam (z₁ - z₂)‖
      ≤ E_h * (γ + u * M * h_n) * h_n * (‖z₁ 1 - z₂ 1‖ + (1 / 2) * u * M * h_n * ‖z₁ 0 - z₂ 0‖) +
          √2 * u * M * h_n * ‖z₁ 0 - z₂ 0‖ := hmain
    _ ≤ E_h * (γ + u * M * h_n) * h_n *
          ((√2 * etaVal γ lam / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖ +
            (1 / 2) * u * M * h_n *
              ((2 / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖)) +
          √2 * u * M * h_n *
            ((√2 / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖) := by
        gcongr
    _ = constC1Rep γ u M lam h_n * h_n * ‖coordTransform γ lam (z₁ - z₂)‖ := by
        have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        simp only [constC1Rep, constC1_def, E_h]
        linear_combination
          (u * M * h_n / (etaVal γ lam - lam) * ‖coordTransform γ lam (z₁ - z₂)‖) * hsq2

/-- Exact literal `constC1` bound of `thm:error_flow` when `\widetilde{x}_n = x_{t_n}` (matching the
special case `n = 0` with identical initial positions, or whenever `\widetilde{x}_n = x_{t_n}`). -/
theorem norm_yTildeErr_succ_sub_yErr_le_of_eq_pos {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u)
    (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ) {t : ℕ → ℝ} (ht : IsTimeGrid t)
    (W : ℝ → Euc d) (z₀ zTilde₀ : Euc2 d) (n : ℕ)
    (hx : shiftedApprox hf γ u t W zTilde₀ n 0 = uldFlow γ u f W z₀ (t n) 0) :
    ‖yTildeErr hf γ u t lam W z₀ zTilde₀ (n + 1) - yErr hf γ u t lam W z₀ zTilde₀ n‖ ≤
      constC1 γ u M lam (stepSize t n) * stepSize t n *
        ‖yErr hf γ u t lam W z₀ zTilde₀ n‖ := by
  let h_n := stepSize t n
  have hh_nn : 0 ≤ h_n := (ht.stepSize_pos n).le
  let z₁ := shiftedApprox hf γ u t W zTilde₀ n
  let z₂ := uldFlow γ u f W z₀ (t n)
  have hmain := norm_coordTransform_arcFlowFrom_diff_le hf hγ hu hlam0 hlam hh_nn
    (W (t (n + 1)) - W (t n)) (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1)))
    z₁ z₂
  have hx0 : ‖z₁ 0 - z₂ 0‖ = 0 := by simp [z₁, z₂, hx]
  rw [hx0] at hmain
  simp only [mul_zero, add_zero] at hmain
  have hy_eq : yTildeErr hf γ u t lam W z₀ zTilde₀ (n + 1) =
      coordTransform γ lam
        (arcFlowFrom hf γ u h_n (W (t (n + 1)) - W (t n))
          (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1))) z₁ h_n -
        arcFlowFrom hf γ u h_n (W (t (n + 1)) - W (t n))
          (brownianH W (t n) (t (n + 1))) (brownianK W (t n) (t (n + 1))) z₂ h_n) := by
    rw [yTildeErr_def, shiftedApprox_succ_sub_primeApprox_succ, hatFlow_def, arcFlow_def]
    rfl
  rw [hy_eq]
  have hv_bd := norm_snd_le_coordTransform hlam0 hlam (z₁ - z₂)
  have hM : 0 ≤ M := hf.hM
  calc ‖coordTransform γ lam _ - coordTransform γ lam (z₁ - z₂)‖
      ≤ Real.exp (γ * h_n + (1 / 2) * u * M * h_n ^ 2) * (γ + u * M * h_n) * h_n *
          ‖z₁ 1 - z₂ 1‖ := hmain
    _ ≤ Real.exp (γ * h_n + (1 / 2) * u * M * h_n ^ 2) * (γ + u * M * h_n) * h_n *
          ((√2 * etaVal γ lam / (etaVal γ lam - lam)) * ‖coordTransform γ lam (z₁ - z₂)‖) :=
        mul_le_mul_of_nonneg_left hv_bd (by positivity)
    _ = constC1 γ u M lam h_n * h_n * ‖yErr hf γ u t lam W z₀ zTilde₀ n‖ := by
        simp only [constC1_def, yErr_def, z₁, z₂, h_n]; ring

/-- **Error flow bound (`thm:error_flow`, conditional `L_2^n` form, repaired with `constC1Rep`)**:
`‖\widetilde{y}_{n+1} - y_n‖_{L_2^n} ≤ constC1Rep γ u M lam h_n * h_n * ‖y_n‖_2` almost surely. -/
theorem condLpNorm_yTildeErr_succ_sub_yErr_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    condLpNorm P (ℱ (t n).toNNReal) 2
      (fun ω ↦ yTildeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1) -
        yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) ≤ᵐ[P]
      fun ω ↦ constC1Rep γ u M lam (stepSize t n) * stepSize t n *
        ‖yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n‖ := by
  have hP := hW.isProbabilityMeasure
  let Y := fun ω ↦ yTildeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1) -
    yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n
  let Z := fun ω ↦ yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n
  let c := constC1Rep γ u M lam (stepSize t n) * stepSize t n
  have hc_nn : 0 ≤ c :=
    mul_nonneg (constC1Rep_nonneg hγ hu hf.hM hlam (ht.stepSize_pos n).le)
      (ht.stepSize_pos n).le
  have hY_mem : MemLp Y 2 P := by
    have h := (memLp_yTildeErr hW hf γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem
      (n + 1)).sub (memLp_yErr hW hf γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n)
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hZ_mem : MemLp Z 2 P := by
    have h := memLp_yErr hW hf γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hZ_m := stronglyMeasurable_yErr hW hf γ u ht lam hz₀ hzTilde₀ n
  have hYi : Integrable (fun ω ↦ ‖Y ω‖ ^ (2 : ℝ)) P := by
    simpa using hY_mem.integrable_norm_pow two_ne_zero
  have hZi : Integrable (fun ω ↦ ‖(c • Z) ω‖ ^ (2 : ℝ)) P := by
    simpa using (hZ_mem.const_smul c).integrable_norm_pow two_ne_zero
  have hpt : ∀ ω, ‖Y ω‖ ^ (2 : ℝ) ≤ ‖(c • Z) ω‖ ^ (2 : ℝ) := fun ω ↦ by
    change ‖Y ω‖ ^ (2 : ℝ) ≤ ‖c • Z ω‖ ^ (2 : ℝ)
    rw [norm_smul, Real.norm_of_nonneg hc_nn]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_yTildeErr_succ_sub_yErr_le hf hγ hu hlam0 hlam ht (fun r ↦ W r ω)
        (z₀ ω) (zTilde₀ ω) n) (by norm_num)
  have hmono := condExp_mono (m := ℱ (t n).toNNReal) hYi hZi (ae_of_all P hpt)
  have hconst := condLpNorm_const_of_stronglyMeasurable (P := P) (ℱ.le _)
    (by norm_num : (0 : ℝ) < 2) (hZ_m.const_smul c) hZi
  filter_upwards [hmono, condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) 2 Y,
    condLpNorm_eq_of_nonneg (P := P) (m := ℱ (t n).toNNReal) 2 (c • Z),
    condExp_nonneg (m := ℱ (t n).toNNReal)
      (ae_of_all P fun ω ↦ Real.rpow_nonneg (norm_nonneg (Y ω)) 2),
    hconst] with ω hle hY_eq hZ_eq hY_nn hZ_val
  rw [← hY_eq]
  have h1 : (P[fun ω' ↦ ‖Y ω'‖ ^ (2 : ℝ) | ℱ (t n).toNNReal] ω) ^ (1 / (2 : ℝ)) ≤
      (P[fun ω' ↦ ‖(c • Z) ω'‖ ^ (2 : ℝ) | ℱ (t n).toNNReal] ω) ^ (1 / (2 : ℝ)) :=
    Real.rpow_le_rpow hY_nn hle (by positivity)
  rw [hZ_eq, hZ_val] at h1
  change _ ≤ ‖c • Z ω‖ at h1
  rw [norm_smul, Real.norm_of_nonneg hc_nn] at h1
  exact h1

/-- Unconditional `L_2` form of `thm:error_flow` (repaired with `constC1Rep`):
`lpNorm P 2 (\widetilde{y}_{n+1} - y_n) ≤ constC1Rep γ u M lam h_n * h_n * lpNorm P 2 y_n`. -/
theorem lpNorm_yTildeErr_succ_sub_yErr_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    {γ u lam : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    lpNorm P 2 (fun ω ↦ yTildeErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1) -
      yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) ≤
      constC1Rep γ u M lam (stepSize t n) * stepSize t n *
        lpNorm P 2 (fun ω ↦ yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) := by
  have hP := hW.isProbabilityMeasure
  let c := constC1Rep γ u M lam (stepSize t n) * stepSize t n
  have hc_nn : 0 ≤ c :=
    mul_nonneg (constC1Rep_nonneg hγ hu hf.hM hlam (ht.stepSize_pos n).le)
      (ht.stepSize_pos n).le
  have hY_m := (((stronglyMeasurable_yTildeErr hW hf γ u ht lam hz₀ hzTilde₀ (n + 1)).mono
    (ℱ.le _)).sub ((stronglyMeasurable_yErr hW hf γ u ht lam hz₀ hzTilde₀ n).mono
      (ℱ.le _))).aestronglyMeasurable (μ := P)
  have hZ_mem : MemLp (fun ω ↦ yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n) 2 P := by
    have h := memLp_yErr hW hf γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hZi : Integrable (fun ω ↦ ‖c • yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n‖ ^
      (2 : ℝ)) P := by
    simpa using (hZ_mem.const_smul c).integrable_norm_pow two_ne_zero
  have hle := lpNorm_le_of_norm_le_ae (P := P) (by norm_num : (0 : ℝ) < 2)
    (Y := fun ω ↦ c • yErr hf γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n)
    (ae_of_all P fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg hc_nn]
      exact norm_yTildeErr_succ_sub_yErr_le hf hγ hu hlam0 hlam ht (fun r ↦ W r ω)
        (z₀ ω) (zTilde₀ ω) n)
    hZi hY_m
  rwa [lpNorm_smul P (by norm_num) c, abs_of_nonneg hc_nn] at hle

/-- Conditional-expectation Pythagorean contraction (`L1535–1539`): for `X ∈ L_2(P; E)` on a real
Hilbert space, `lpNorm P 2 (X - P[X | m]) ≤ lpNorm P 2 X`. -/
lemma lpNorm_sub_condExp_le {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀) {X : Ω → E}
    (hX : MemLp X 2 P) :
    lpNorm P 2 (fun ω ↦ X ω - P[X | m] ω) ≤ lpNorm P 2 X := by
  have hce : MemLp (P[X | m]) 2 P := hX.condExp one_le_two
  have hsub : MemLp (fun ω ↦ X ω - P[X | m] ω) 2 P := hX.sub hce
  have horth : ∫ ω, ⟪X ω - P[X | m] ω, P[X | m] ω⟫_ℝ ∂P = 0 := by
    have h1 := hX.integrable_inner (𝕜 := ℝ) hce
    have h2 := hce.integrable_inner (𝕜 := ℝ) hce
    have heq := ProbabilityTheory.integral_condExp_inner_eq hm hX hce
      stronglyMeasurable_condExp.aestronglyMeasurable
    have hpt : ∀ ω, ⟪X ω - P[X | m] ω, P[X | m] ω⟫_ℝ =
        ⟪X ω, P[X | m] ω⟫_ℝ - ⟪P[X | m] ω, P[X | m] ω⟫_ℝ := fun ω ↦ inner_sub_left _ _ _
    simp_rw [hpt]
    rw [integral_sub h1 h2, heq, sub_self]
  have hpyth : lpNorm P 2 X ^ 2 =
      lpNorm P 2 (fun ω ↦ X ω - P[X | m] ω) ^ 2 + lpNorm P 2 (P[X | m]) ^ 2 := by
    rw [lpNorm_sq_eq_integral, lpNorm_sq_eq_integral, lpNorm_sq_eq_integral]
    have hpt : ∀ ω, ‖X ω‖ ^ 2 =
        (‖X ω - P[X | m] ω‖ ^ 2 + 2 * ⟪X ω - P[X | m] ω, P[X | m] ω⟫_ℝ) +
          ‖P[X | m] ω‖ ^ 2 := fun ω ↦ by
      have hadd : X ω = (X ω - P[X | m] ω) + P[X | m] ω := by abel
      conv_lhs => rw [hadd, norm_add_sq_real]
    have hi1 : Integrable (fun ω ↦ ‖X ω - P[X | m] ω‖ ^ 2) P :=
      hsub.integrable_norm_pow two_ne_zero
    have hi2 : Integrable (fun ω ↦ ⟪X ω - P[X | m] ω, P[X | m] ω⟫_ℝ) P :=
      hsub.integrable_inner (𝕜 := ℝ) hce
    have hi3 : Integrable (fun ω ↦ ‖P[X | m] ω‖ ^ 2) P :=
      hce.integrable_norm_pow two_ne_zero
    have h12 : Integrable
        (fun ω ↦ ‖X ω - P[X | m] ω‖ ^ 2 + 2 * ⟪X ω - P[X | m] ω, P[X | m] ω⟫_ℝ) P :=
      hi1.add (hi2.const_mul 2)
    simp_rw [hpt]
    change (∫ ω, ((fun ω' ↦ ‖X ω' - P[X | m] ω'‖ ^ 2 + 2 * ⟪X ω' - P[X | m] ω', P[X | m] ω'⟫_ℝ) ω +
      ‖P[X | m] ω‖ ^ 2) ∂P) = _
    rw [integral_add h12 hi3,
      integral_add hi1 (hi2.const_mul 2), integral_const_mul, horth, mul_zero, add_zero]
  have hsq : lpNorm P 2 (fun ω ↦ X ω - P[X | m] ω) ^ 2 ≤ lpNorm P 2 X ^ 2 := by
    linarith [sq_nonneg (lpNorm P 2 (P[X | m]))]
  exact le_of_sq_le_sq hsq (lpNorm_nonneg P 2 X)

/-- **Global error propagation recursion (`thm:error_propagation`, `eq:error_propagation`,
repaired with `constC1Rep`)**:
for any `c > 0` and step `n ≥ 0`,
`‖y_{n+1}‖_{L_2}^2 ≤ ‖y'_{n+1}‖_{L_2}^2 + 2 C_1^{rep} h_n ‖y'_{n+1}‖_{L_2} ‖y_n‖_{L_2}`
`+ (c / h_n) ‖𝔼_n[y'_{n+1}]‖_{L_2}^2 + (1 + h_n / c) e^{-2 α h_n} ‖y_n‖_{L_2}^2`. -/
theorem lpNorm_yErr_succ_sq_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasULDBounds m M f)
    {γ u lam c : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) (hlam0 : 0 ≤ lam) (hlam : 2 * lam < γ)
    (hc : 0 < c) {t : ℕ → ℝ} (ht : IsTimeGrid t) {z₀ zTilde₀ : Ω → Euc2 d}
    (hz₀ : StronglyMeasurable[ℱ 0] z₀) (hzTilde₀ : StronglyMeasurable[ℱ 0] zTilde₀)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal 2) P)
    (hzTilde₀_mem : MemLp zTilde₀ (ENNReal.ofReal 2) P) (n : ℕ) :
    let hf1 := hf.toHasC1ULDBounds
    let h_n := stepSize t n
    let y_next := fun ω ↦ yErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1)
    let y_n := fun ω ↦ yErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) n
    let yp_next := fun ω ↦ yPrimeErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (n + 1)
    lpNorm P 2 y_next ^ 2 ≤
      lpNorm P 2 yp_next ^ 2 +
        2 * constC1Rep γ u M lam h_n * h_n * lpNorm P 2 yp_next * lpNorm P 2 y_n +
        (c / h_n) * lpNorm P 2 (P[yp_next | ℱ (t n).toNNReal]) ^ 2 +
        (1 + h_n / c) * Real.exp (-2 * alphaValRep γ u m M lam * h_n) * lpNorm P 2 y_n ^ 2 := by
  intro hf1 h_n y_next y_n yp_next
  have hP := hW.isProbabilityMeasure
  let yt_next := fun ω ↦ yTildeErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1)
  have hyp_mem : MemLp yp_next 2 P := by
    have h := memLp_yPrimeErr hW hf1 γ u ht lam hz₀ one_le_two hz₀_mem (n + 1)
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hyt_mem : MemLp yt_next 2 P := by
    have h := memLp_yTildeErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem (n + 1)
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hyn_mem : MemLp y_n 2 P := by
    have h := memLp_yErr hW hf1 γ u ht lam hz₀ hzTilde₀ one_le_two hz₀_mem hzTilde₀_mem n
    rwa [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] at h
  have hyn_m : AEStronglyMeasurable[ℱ (t n).toNNReal] y_n P :=
    (stronglyMeasurable_yErr hW hf1 γ u ht lam hz₀ hzTilde₀ n).aestronglyMeasurable (μ := P)
  have hsum : y_next = fun ω ↦ yp_next ω + yt_next ω :=
    funext fun ω ↦
      yErr_eq_yPrimeErr_add_yTildeErr hf1 γ u t lam (fun r ↦ W r ω) (z₀ ω) (zTilde₀ ω) (n + 1)
  rw [hsum]
  have htrick := lpNorm_add_sq_trick (P := P) (ℱ.le (t n).toNNReal) hc (ht.stepSize_pos n)
    hyp_mem hyt_mem hyn_mem hyn_m
  have hpyth := lpNorm_sub_condExp_le (P := P) (ℱ.le (t n).toNNReal) hyp_mem
  have hflow := lpNorm_yTildeErr_succ_sub_yErr_le hW hf1 hγ hu hlam0 hlam ht hz₀ hzTilde₀
    hz₀_mem hzTilde₀_mem n
  have hcontr := lpNorm_yTildeErr_succ_le hW hf hu hlam0 hlam ht hz₀ hzTilde₀ hz₀_mem hzTilde₀_mem n
  have hcontr_sq : lpNorm P 2 yt_next ^ 2 ≤
      Real.exp (-2 * alphaValRep γ u m M lam * h_n) * lpNorm P 2 y_n ^ 2 := by
    have h1 := pow_le_pow_left₀ (lpNorm_nonneg P 2 yt_next) hcontr 2
    have h2 : Real.exp (-alphaValRep γ u m M lam * h_n) ^ 2 =
        Real.exp (-2 * alphaValRep γ u m M lam * h_n) := by
      rw [← Real.exp_nat_mul]
      simp only [Nat.cast_ofNat]
      congr 1; ring
    have hexp2 : (Real.exp (-alphaValRep γ u m M lam * h_n) * lpNorm P 2 y_n) ^ 2 =
        Real.exp (-2 * alphaValRep γ u m M lam * h_n) * lpNorm P 2 y_n ^ 2 := by
      rw [mul_pow, h2]
    rwa [hexp2] at h1
  have hmid : lpNorm P 2 (fun ω ↦ yp_next ω - P[yp_next | ℱ (t n).toNNReal] ω) *
        lpNorm P 2 (fun ω ↦ yt_next ω - y_n ω) ≤
      lpNorm P 2 yp_next * (constC1Rep γ u M lam h_n * h_n * lpNorm P 2 y_n) :=
    mul_le_mul hpyth hflow (lpNorm_nonneg P 2 _) (lpNorm_nonneg P 2 yp_next)
  have h1_hc : 0 ≤ 1 + h_n / c := by have := ht.stepSize_pos n; positivity
  have hlast := mul_le_mul_of_nonneg_left hcontr_sq h1_hc
  linarith

/-- Discrete constant-step geometric contraction bound used in `cor:lipschitz_order`,
`cor:hessian_order`, and `cor:third_order`:
if `a_{n+1} ≤ q * a_n + B` for all `n` with `0 ≤ q < 1` and `0 ≤ B`, then
`a_n ≤ q^n * a_0 + B / (1 - q)`. -/
lemma geometric_step_bound {a : ℕ → ℝ} {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hstep : ∀ n, a (n + 1) ≤ q * a n + B) (n : ℕ) :
    a n ≤ q ^ n * a 0 + B / (1 - q) := by
  induction n with
  | zero =>
      simp only [pow_zero, one_mul]
      exact le_add_of_nonneg_right (div_nonneg hB (by linarith))
  | succ k ih =>
      have h1 : 1 - q > 0 := by linarith
      calc a (k + 1)
          ≤ q * a k + B := hstep k
        _ ≤ q * (q ^ k * a 0 + B / (1 - q)) + B :=
            add_le_add (mul_le_mul_of_nonneg_left ih hq0) le_rfl
        _ = q ^ (k + 1) * a 0 + (q * (B / (1 - q)) + B) := by rw [pow_succ']; ring
        _ = q ^ (k + 1) * a 0 + B / (1 - q) := by
            congr 1
            field_simp [h1.ne']
            ring

/-- In particular, for `q = e^{-α h}` with `α > 0` and `h > 0`, `1 - e^{-α h} > 0` and any sequence
satisfying `a_{n+1} ≤ e^{-α h} * a_n + B` (`B ≥ 0`) obeys
`a_n ≤ e^{-α n h} * a_0 + B / (1 - e^{-α h})`. -/
lemma exp_contraction_global_bound {a : ℕ → ℝ} {α h B : ℝ} (hα : 0 < α) (hh : 0 < h) (hB : 0 ≤ B)
    (hstep : ∀ n, a (n + 1) ≤ Real.exp (-α * h) * a n + B) (n : ℕ) :
    a n ≤ Real.exp (-α * (n : ℝ) * h) * a 0 + B / (1 - Real.exp (-α * h)) := by
  have hq0 : 0 ≤ Real.exp (-α * h) := (Real.exp_pos _).le
  have hq1 : Real.exp (-α * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hbd := geometric_step_bound hq0 hq1 hB hstep n
  have hexp : Real.exp (-α * h) ^ n = Real.exp (-α * (n : ℝ) * h) := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rwa [hexp] at hbd

/-- Furthermore, `(1 + α * h) * Real.exp (-2 * α * h) ≤ Real.exp (-α * h)` for all `α, h : ℝ`
(used in `thm:const_step_high_estimate` when choosing `c = 1 / α`). -/
lemma one_add_mul_exp_neg_two_le {α h : ℝ} :
    (1 + α * h) * Real.exp (-2 * α * h) ≤ Real.exp (-α * h) := by
  calc (1 + α * h) * Real.exp (-2 * α * h)
      ≤ Real.exp (α * h) * Real.exp (-2 * α * h) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (α * h)]) (Real.exp_pos _).le
    _ = Real.exp (-α * h) := by
        rw [← Real.exp_add]; congr 1; ring

end ErrorFlowAndPropagation

end Papers.arxiv_2101_03446
