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

public import Papers.arxiv_2101_03446.Processes

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Underdamped Langevin Diffusion Strong Solution, Adaptedness, and `L_p` Moments

Constructs the pathwise strong solution `(x_t, v_t)` of the underdamped Langevin SDE (`eq:ULD`)
via `ProbabilityTheory.pathwiseFlow`:

* `uldDrift`, `lipschitzWith_uldDrift`, `uldNoisePath`: drift and additive Brownian forcing in
  `Euc2 d`.
* `uldFlow`, `uldX`, `uldV`: strong solution `(x_t, v_t)`, initial conditions, sample-path
  continuity, `HasDerivAt uldX uldV`, integral equations (`eq:taylor_proof1`–`eq:taylor_proof2`),
  and additive-shift cocycle property.
* `stronglyMeasurable_pathwiseFlow_of_adapted`, `stronglyMeasurable_uldFlow`,
  `stronglyMeasurable_uncurry_uldFlow`: `ℱ_t`-adaptedness via discrete Euler convergence and joint
  strong measurability for continuous adapted processes.
* `memLp_uldFlow`, `memLp_uldX`, `memLp_uldV`, `memLp_grad_uldX`: finite `L_p` moments
  (`1 ≤ p < ∞`) on finite horizons `[0, T]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section ULDPathwiseFlow

/-- Drift vector field `(x, v) ↦ (v, -γ v - u ∇f(x))` of the underdamped Langevin SDE
(`eq:ULD`) on phase space `Euc2 d`. -/
noncomputable def uldDrift {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (z : Euc2 d) : Euc2 d :=
  vec2 (z 1) (-γ • z 1 - u • gradient f (z 0))

lemma uldDrift_def {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (z : Euc2 d) :
    uldDrift γ u f z = vec2 (z 1) (-γ • z 1 - u • gradient f (z 0)) :=
  rfl

@[simp]
lemma uldDrift_zero {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (z : Euc2 d) :
    uldDrift γ u f z 0 = z 1 :=
  rfl

@[simp]
lemma uldDrift_one {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (z : Euc2 d) :
    uldDrift γ u f z 1 = -γ • z 1 - u • gradient f (z 0) :=
  rfl

/-- Lipschitz bound `1 + |γ| + |u| * M` for `uldDrift` when `f` has `M`-Lipschitz gradient. -/
lemma lipschitzWith_uldDrift {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (γ u : ℝ) :
    LipschitzWith ⟨1 + |γ| + |u| * M, by have := hf.hM; positivity⟩ (uldDrift γ u f) := by
  have hM : 0 ≤ M := hf.hM
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : uldDrift γ u f z₁ - uldDrift γ u f z₂ =
      vec2 (z₁ 1 - z₂ 1) (-γ • (z₁ 1 - z₂ 1) - u • (gradient f (z₁ 0) - gradient f (z₂ 0))) := by
    apply vec2_ext <;> simp [uldDrift]
    module
  have hnorm_vec : ∀ a b : Euc d, ‖vec2 a b‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
    have hsq : ‖vec2 a b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
      rw [norm_vec2_sq]
      nlinarith [norm_nonneg a, norm_nonneg b]
    exact le_of_sq_le_sq hsq (add_nonneg (norm_nonneg a) (norm_nonneg b))
  have h1 : ‖z₁ 1 - z₂ 1‖ ≤ ‖z₁ - z₂‖ := by
    simpa using norm_snd_le_vec2 (z₁ - z₂)
  have h0 : ‖z₁ 0 - z₂ 0‖ ≤ ‖z₁ - z₂‖ := by
    simpa using norm_fst_le_vec2 (z₁ - z₂)
  have h2 : ‖-γ • (z₁ 1 - z₂ 1) - u • (gradient f (z₁ 0) - gradient f (z₂ 0))‖ ≤
      |γ| * ‖z₁ - z₂‖ + |u| * M * ‖z₁ - z₂‖ := by
    calc ‖-γ • (z₁ 1 - z₂ 1) - u • (gradient f (z₁ 0) - gradient f (z₂ 0))‖
        ≤ ‖-γ • (z₁ 1 - z₂ 1)‖ + ‖u • (gradient f (z₁ 0) - gradient f (z₂ 0))‖ :=
          norm_sub_le _ _
      _ = |γ| * ‖z₁ 1 - z₂ 1‖ + |u| * ‖gradient f (z₁ 0) - gradient f (z₂ 0)‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |γ| * ‖z₁ - z₂‖ + |u| * (M * ‖z₁ 0 - z₂ 0‖) := by
          gcongr
          exact hf.norm_gradient_sub_le (z₁ 0) (z₂ 0)
      _ ≤ |γ| * ‖z₁ - z₂‖ + |u| * (M * ‖z₁ - z₂‖) := by gcongr
      _ = |γ| * ‖z₁ - z₂‖ + |u| * M * ‖z₁ - z₂‖ := by ring
  calc ‖uldDrift γ u f z₁ - uldDrift γ u f z₂‖
      ≤ ‖z₁ 1 - z₂ 1‖ +
          ‖-γ • (z₁ 1 - z₂ 1) - u • (gradient f (z₁ 0) - gradient f (z₂ 0))‖ := by
        rw [hdiff]; exact hnorm_vec _ _
    _ ≤ ‖z₁ - z₂‖ + (|γ| * ‖z₁ - z₂‖ + |u| * M * ‖z₁ - z₂‖) := add_le_add h1 h2
    _ = (1 + |γ| + |u| * M) * ‖z₁ - z₂‖ := by ring

/-- Additive Brownian forcing `(0, σ W_t)` in `Euc2 d`. -/
noncomputable def uldNoisePath {d : ℕ} (γ u : ℝ) (W : ℝ → Euc d) (t : ℝ) : Euc2 d :=
  vec2 0 (sigmaVal γ u • W t)

lemma uldNoisePath_def {d : ℕ} (γ u : ℝ) (W : ℝ → Euc d) (t : ℝ) :
    uldNoisePath γ u W t = vec2 0 (sigmaVal γ u • W t) :=
  rfl

lemma continuous_uldNoisePath {d : ℕ} (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) :
    Continuous (uldNoisePath γ u W) := by
  unfold uldNoisePath
  exact continuous_vec2.comp (continuous_const.prodMk (hW.const_smul (sigmaVal γ u)))

lemma norm_uldNoisePath_sub {d : ℕ} (γ u : ℝ) (W : ℝ → Euc d) (s t : ℝ) :
    ‖uldNoisePath γ u W t - uldNoisePath γ u W s‖ = sigmaVal γ u * ‖W t - W s‖ := by
  have hsub : uldNoisePath γ u W t - uldNoisePath γ u W s =
      vec2 0 (sigmaVal γ u • (W t - W s)) := by
    apply vec2_ext <;> simp [uldNoisePath, smul_sub]
  rw [hsub, norm_vec2_eq]
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sigmaVal_nonneg γ u),
    Real.sqrt_sq (mul_nonneg (sigmaVal_nonneg γ u) (norm_nonneg _))]

/-- Pathwise strong solution `(x_t, v_t)` of the underdamped Langevin SDE (`eq:ULD`) starting
from `z₀` and driven by `W`. -/
noncomputable def uldFlow {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (t : ℝ) : Euc2 d :=
  ProbabilityTheory.pathwiseFlow (uldDrift γ u f) (uldNoisePath γ u W) z₀ t

/-- Position component `x_t` of the underdamped Langevin diffusion. -/
noncomputable def uldX {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (t : ℝ) : Euc d :=
  uldFlow γ u f W z₀ t 0

/-- Velocity component `v_t` of the underdamped Langevin diffusion. -/
noncomputable def uldV {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d)
    (z₀ : Euc2 d) (t : ℝ) : Euc d :=
  uldFlow γ u f W z₀ t 1

lemma uldFlow_def {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (t : ℝ) :
    uldFlow γ u f W z₀ t =
      ProbabilityTheory.pathwiseFlow (uldDrift γ u f) (uldNoisePath γ u W) z₀ t :=
  rfl

lemma uldX_def {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (t : ℝ) :
    uldX γ u f W z₀ t = uldFlow γ u f W z₀ t 0 :=
  rfl

lemma uldV_def {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (t : ℝ) :
    uldV γ u f W z₀ t = uldFlow γ u f W z₀ t 1 :=
  rfl

lemma vec2_uldX_uldV {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) (t : ℝ) :
    vec2 (uldX γ u f W z₀ t) (uldV γ u f W z₀ t) = uldFlow γ u f W z₀ t := by
  apply vec2_ext <;> rfl

@[simp]
lemma uldFlow_zero {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) :
    uldFlow γ u f W z₀ 0 = z₀ :=
  ProbabilityTheory.pathwiseFlow_zero _ _ _

@[simp]
lemma uldX_zero {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) :
    uldX γ u f W z₀ 0 = z₀ 0 := by
  rw [uldX_def, uldFlow_zero]

@[simp]
lemma uldV_zero {d : ℕ} (γ u : ℝ) (f : Euc d → ℝ) (W : ℝ → Euc d) (z₀ : Euc2 d) :
    uldV γ u f W z₀ 0 = z₀ 1 := by
  rw [uldV_def, uldFlow_zero]

lemma continuous_uldFlow {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) :
    Continuous (uldFlow γ u f W z₀) :=
  let _ := hf
  ProbabilityTheory.continuous_pathwiseFlow (uldDrift γ u f) (continuous_uldNoisePath γ u hW) z₀

lemma continuous_uldX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) :
    Continuous (uldX γ u f W z₀) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp (continuous_uldFlow hf γ u hW z₀)

lemma continuous_uldV {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) :
    Continuous (uldV γ u f W z₀) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp (continuous_uldFlow hf γ u hW z₀)

lemma uldFlow_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldFlow γ u f W z₀ t - uldFlow γ u f W z₀ s =
      (∫ r in s..t, uldDrift γ u f (uldFlow γ u f W z₀ r)) +
        (uldNoisePath γ u W t - uldNoisePath γ u W s) :=
  ProbabilityTheory.pathwiseFlow_sub_eq_integral (lipschitzWith_uldDrift hf γ u)
    (continuous_uldNoisePath γ u hW) z₀ s t

/-- Position integral equation (`eq:taylor_proof1`): `x_t - x_s = ∫_s^t v_r dr`. -/
theorem uldX_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldX γ u f W z₀ t - uldX γ u f W z₀ s = ∫ r in s..t, uldV γ u f W z₀ r := by
  let L0 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 0
  have hflow := uldFlow_sub_eq_integral hf γ u hW z₀ s t
  have hL0 := congrArg L0 hflow
  have hdrift_c : Continuous (fun r ↦ uldDrift γ u f (uldFlow γ u f W z₀ r)) :=
    (lipschitzWith_uldDrift hf γ u).continuous.comp (continuous_uldFlow hf γ u hW z₀)
  have hcomm := L0.intervalIntegral_comp_comm (hdrift_c.intervalIntegrable (μ := volume) s t)
  change uldX γ u f W z₀ t - uldX γ u f W z₀ s =
    L0 (∫ r in s..t, uldDrift γ u f (uldFlow γ u f W z₀ r)) +
      (uldNoisePath γ u W t 0 - uldNoisePath γ u W s 0) at hL0
  rw [← hcomm] at hL0
  have hzero : uldNoisePath γ u W t 0 - uldNoisePath γ u W s 0 = 0 := by
    simp [uldNoisePath_def]
  rw [hzero, add_zero] at hL0
  refine hL0.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
  rfl

/-- Pathwise `C^1` derivative of position: `(d/dt) x_t = v_t`. -/
lemma hasDerivAt_uldX {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (t : ℝ) :
    HasDerivAt (uldX γ u f W z₀) (uldV γ u f W z₀ t) t := by
  have hv := continuous_uldV hf γ u hW z₀
  have hprim := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable (μ := volume) 0 t)
    (hv.stronglyMeasurableAtFilter volume (𝓝 t)) hv.continuousAt
  refine (hprim.const_add (uldX γ u f W z₀ 0)).congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
  have hsub := uldX_sub_eq_integral hf γ u hW z₀ 0 r
  exact eq_add_of_sub_eq' hsub

/-- Velocity integral equation (`eq:taylor_proof2`):
`v_t - v_s = -γ ∫_s^t v_r dr - u ∫_s^t ∇f(x_r) dr + σ (W_t - W_s)`. -/
theorem uldV_sub_eq_integral {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldV γ u f W z₀ t - uldV γ u f W z₀ s =
      -γ • (∫ r in s..t, uldV γ u f W z₀ r) -
        u • (∫ r in s..t, gradient f (uldX γ u f W z₀ r)) +
        sigmaVal γ u • (W t - W s) := by
  let L1 : Euc2 d →L[ℝ] Euc d := PiLp.proj 2 (fun _ : Fin 2 ↦ Euc d) 1
  have hflow := uldFlow_sub_eq_integral hf γ u hW z₀ s t
  have hL1 := congrArg L1 hflow
  have hdrift_c : Continuous (fun r ↦ uldDrift γ u f (uldFlow γ u f W z₀ r)) :=
    (lipschitzWith_uldDrift hf γ u).continuous.comp (continuous_uldFlow hf γ u hW z₀)
  have hcomm := L1.intervalIntegral_comp_comm (hdrift_c.intervalIntegrable (μ := volume) s t)
  have hv_int : IntervalIntegrable (fun r ↦ -γ • uldV γ u f W z₀ r) volume s t :=
    ((continuous_uldV hf γ u hW z₀).const_smul (-γ)).intervalIntegrable (μ := volume) s t
  have hg_int : IntervalIntegrable (fun r ↦ u • gradient f (uldX γ u f W z₀ r)) volume s t :=
    ((hf.lipschitzWith_gradient.continuous.comp (continuous_uldX hf γ u hW z₀)).const_smul
      u).intervalIntegrable (μ := volume) s t
  have hpt : (fun r ↦ L1 (uldDrift γ u f (uldFlow γ u f W z₀ r))) =
      fun r ↦ -γ • uldV γ u f W z₀ r - u • gradient f (uldX γ u f W z₀ r) := rfl
  change uldV γ u f W z₀ t - uldV γ u f W z₀ s =
    L1 (∫ r in s..t, uldDrift γ u f (uldFlow γ u f W z₀ r)) +
      (uldNoisePath γ u W t 1 - uldNoisePath γ u W s 1) at hL1
  rw [← hcomm, hpt, intervalIntegral.integral_sub (μ := volume) hv_int hg_int,
    intervalIntegral.integral_smul, intervalIntegral.integral_smul] at hL1
  have hnoise : uldNoisePath γ u W t 1 - uldNoisePath γ u W s 1 = sigmaVal γ u • (W t - W s) := by
    simp [uldNoisePath_def, smul_sub]
  rw [hnoise] at hL1
  exact hL1

/-- Cocycle / shift property for `uldFlow`. -/
theorem uldFlow_add {d : ℕ} {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {W : ℝ → Euc d} (hW : Continuous W) (z₀ : Euc2 d) (s t : ℝ) :
    uldFlow γ u f W z₀ (s + t) =
      uldFlow γ u f (fun r ↦ W (s + r) - W s) (uldFlow γ u f W z₀ s) t := by
  have hnoise : (fun r ↦ uldNoisePath γ u W (s + r) - uldNoisePath γ u W s) =
      uldNoisePath γ u (fun r ↦ W (s + r) - W s) := by
    funext r
    apply vec2_ext <;> simp [uldNoisePath_def, smul_sub]
  rw [uldFlow_def, uldFlow_def,
    ProbabilityTheory.pathwiseFlow_add (lipschitzWith_uldDrift hf γ u)
      (continuous_uldNoisePath γ u hW) z₀ s t,
    hnoise]
  rfl

end ULDPathwiseFlow

section AdaptednessAndMeasurability

private noncomputable def pathwiseEulerStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ₁ : E → E) (w : ℝ → E) (z₀ : E) (t : ℝ) (N : ℕ) : ℕ → E
  | 0 => z₀
  | k + 1 =>
      let δ := t / (N + 1 : ℝ)
      let xk := pathwiseEulerStep φ₁ w z₀ t N k
      xk + δ • φ₁ xk + (w ((k + 1 : ℝ) * δ) - w ((k : ℝ) * δ))

private lemma stronglyMeasurable_pathwiseEulerStep {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {φ₁ : E → E} (hφ : Continuous φ₁)
    {w : ℝ → Ω → E} (hw_m : ∀ s : ℝ≥0, StronglyMeasurable[ℱ s] (w s))
    {z₀ : Ω → E} (hz₀ : StronglyMeasurable[ℱ 0] z₀) (t : ℝ≥0) (N : ℕ) :
    ∀ k ≤ N + 1, StronglyMeasurable[ℱ t] (fun ω ↦ pathwiseEulerStep φ₁ (fun r ↦ w r ω) (z₀ ω) t N k)
  | 0, _ => hz₀.mono (ℱ.mono bot_le)
  | k + 1, hk => by
      have hk_leN : k ≤ N := Nat.le_of_add_le_add_right hk
      have ih := stronglyMeasurable_pathwiseEulerStep hφ hw_m hz₀ t N k
        (hk_leN.trans (Nat.le_succ N))
      have hφ_m : StronglyMeasurable[ℱ t]
          (fun ω ↦ φ₁ (pathwiseEulerStep φ₁ (fun r ↦ w r ω) (z₀ ω) t N k)) :=
        hφ.comp_stronglyMeasurable ih
      let δ : ℝ := (t : ℝ) / (N + 1 : ℝ)
      have hk1_le : ((k : ℝ) + 1) * δ ≤ t := by
        have hk1 : ((k : ℝ) + 1) ≤ (N + 1 : ℝ) := by exact_mod_cast hk
        calc ((k : ℝ) + 1) * ((t : ℝ) / (N + 1 : ℝ))
            ≤ (N + 1 : ℝ) * ((t : ℝ) / (N + 1 : ℝ)) := by gcongr
          _ = (t : ℝ) := by field_simp
      have hk_le : (k : ℝ) * δ ≤ t := by
        have hk0 : (k : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
        exact (mul_le_mul_of_nonneg_right hk0 (by positivity)).trans hk1_le
      let s1 : ℝ≥0 := ⟨((k : ℝ) + 1) * δ, by positivity⟩
      let s0 : ℝ≥0 := ⟨(k : ℝ) * δ, by positivity⟩
      have hw1 : StronglyMeasurable[ℱ t] (fun ω ↦ w (((k : ℝ) + 1) * δ) ω) := by
        exact (hw_m s1).mono (ℱ.mono (NNReal.coe_le_coe.mp hk1_le))
      have hw0 : StronglyMeasurable[ℱ t] (fun ω ↦ w ((k : ℝ) * δ) ω) := by
        exact (hw_m s0).mono (ℱ.mono (NNReal.coe_le_coe.mp hk_le))
      exact (ih.add (hφ_m.const_smul δ)).add (hw1.sub hw0)

private lemma tendsto_pathwiseEulerStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → E} (hw : Continuous w) (z₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ pathwiseEulerStep φ₁ w z₀ t N (N + 1)) atTop
      (𝓝 (ProbabilityTheory.pathwiseFlow φ₁ w z₀ t)) := by
  let γ : ℝ → E := ProbabilityTheory.pathwiseFlow φ₁ w z₀
  have hγ_cont : Continuous γ := ProbabilityTheory.continuous_pathwiseFlow φ₁ hw z₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (2 * Real.exp ((K : ℝ) * t))
  have hε' : 0 < ε' := by positivity
  have huc : UniformContinuousOn γ (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_bd⟩ := huc ε' hε'
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t / η)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let δ : ℝ := t / (N + 1 : ℝ)
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_lt : δ < η := by
    have hN' : (N₀ : ℝ) < (N : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have h1 : t < (N₀ : ℝ) * η := (div_lt_iff₀ hη).mp hN₀
    have h2 : t < ((N : ℝ) + 1) * η := lt_of_lt_of_le h1 (by gcongr)
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).2 (by linarith [h2])
  have herr_ind : ∀ j ≤ N + 1,
      ‖pathwiseEulerStep φ₁ w z₀ t N j - γ (j * δ)‖ + ε' ≤
        (1 + (K : ℝ) * δ) ^ j * ε' := by
    intro j hj
    induction j with
    | zero => simp [pathwiseEulerStep, γ, ProbabilityTheory.pathwiseFlow_zero]
    | succ k ih =>
      have hk : k ≤ N := Nat.le_of_add_le_add_right hj
      have ihk := ih (hk.trans (Nat.le_succ N))
      let ak : ℝ := (k : ℝ) * δ
      let bk : ℝ := ((k + 1 : ℕ) : ℝ) * δ
      have hak_mem : ak ∈ Icc 0 t := by
        refine ⟨by positivity, ?_⟩
        have hle : (k : ℝ) ≤ N + 1 := by
          have : k ≤ N + 1 := hk.trans (Nat.le_succ N)
          exact_mod_cast this
        calc (k : ℝ) * (t / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (t / (N + 1 : ℝ)) := by gcongr
          _ = t := by field_simp
      have hbk_mem : bk ∈ Icc 0 t := by
        refine ⟨by positivity, ?_⟩
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast hj
        calc ((k + 1 : ℕ) : ℝ) * (t / (N + 1 : ℝ)) ≤ (N + 1 : ℝ) * (t / (N + 1 : ℝ)) := by gcongr
          _ = t := by field_simp
      have hsub := ProbabilityTheory.pathwiseFlow_sub_eq_integral hφ hw z₀ ak bk
      have hdiff_eq : pathwiseEulerStep φ₁ w z₀ t N (k + 1) - γ ((k + 1 : ℕ) * δ) =
          (pathwiseEulerStep φ₁ w z₀ t N k - γ ak) +
            ∫ r in ak..bk, (φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) - φ₁ (γ r)) := by
        have hint_const : ∫ _r in ak..bk, φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) =
            δ • φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) := by
          rw [intervalIntegral.integral_const, show bk - ak = δ by dsimp [ak, bk]; push_cast; ring]
        have hint_diff : ∫ r in ak..bk, (φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) - φ₁ (γ r)) =
            δ • φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) - ∫ r in ak..bk, φ₁ (γ r) := by
          rw [intervalIntegral.integral_sub
            (f := fun _ ↦ φ₁ (pathwiseEulerStep φ₁ w z₀ t N k)) (g := fun r ↦ φ₁ (γ r))
            intervalIntegrable_const ((hφ.continuous.comp hγ_cont).intervalIntegrable ak bk),
            hint_const]
        have hsub' : γ bk = γ ak + (∫ r in ak..bk, φ₁ (γ r)) + (w bk - w ak) := by
          have := congrArg (· + γ ak) hsub
          simpa [γ, add_comm, add_assoc, add_left_comm] using this
        have hbk_coe : ((k + 1 : ℕ) : ℝ) * δ = bk := rfl
        have hak_coe : (k : ℝ) * δ = ak := rfl
        have hk1_coe : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
        rw [hint_diff]
        dsimp only [pathwiseEulerStep]
        rw [hk1_coe, hbk_coe, hak_coe, hsub']
        abel
      have hab_le : ak ≤ bk := by dsimp [ak, bk]; gcongr; linarith
      have hint_bd : ‖∫ r in ak..bk, (φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) - φ₁ (γ r))‖ ≤
          (K : ℝ) * δ * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ε') := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le hab_le
          (.of_forall fun r hr ↦ by
            have hr_mem : r ∈ Icc 0 t := ⟨hak_mem.1.trans hr.1.le, hr.2.trans hbk_mem.2⟩
            have hr_dist : dist r ak < η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
              have hlen : bk - ak = δ := by dsimp [ak, bk]; push_cast; ring
              linarith [hr.2]
            have hγ_bd : ‖γ ak - γ r‖ ≤ ε' := by
              rw [← dist_eq_norm, dist_comm]
              exact (hη_bd r hr_mem ak hak_mem hr_dist).le
            calc ‖φ₁ (pathwiseEulerStep φ₁ w z₀ t N k) - φ₁ (γ r)‖
                ≤ (K : ℝ) * ‖pathwiseEulerStep φ₁ w z₀ t N k - γ r‖ := hφ.norm_sub_le _ _
              _ ≤ (K : ℝ) * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ‖γ ak - γ r‖) := by
                  gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ (γ ak) _
              _ ≤ (K : ℝ) * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ε') := by gcongr)
          (intervalIntegrable_const (μ := volume))
        simpa [show bk - ak = δ by dsimp [ak, bk]; push_cast; ring, smul_eq_mul, mul_add,
          mul_assoc, mul_left_comm, mul_comm] using h1
      have htri : ‖pathwiseEulerStep φ₁ w z₀ t N (k + 1) - γ ((k + 1 : ℕ) * δ)‖ ≤
          ‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ +
            (K : ℝ) * δ * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ε') := by
        rw [hdiff_eq]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hint_bd)
      have heq : ‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ +
          (K : ℝ) * δ * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ε') + ε' =
          (1 + (K : ℝ) * δ) * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ε') := by ring
      calc ‖pathwiseEulerStep φ₁ w z₀ t N (k + 1) - γ ((k + 1 : ℕ) * δ)‖ + ε'
          ≤ (1 + (K : ℝ) * δ) * (‖pathwiseEulerStep φ₁ w z₀ t N k - γ ak‖ + ε') := by
            linarith
        _ ≤ (1 + (K : ℝ) * δ) * ((1 + (K : ℝ) * δ) ^ k * ε') := by gcongr
        _ = (1 + (K : ℝ) * δ) ^ (k + 1) * ε' := by rw [pow_succ']; ring
  have hmain := herr_ind (N + 1) le_rfl
  have hNt : ((N + 1 : ℕ) : ℝ) * δ = t := by dsimp [δ]; push_cast; field_simp
  have hexp_pow : (1 + (K : ℝ) * δ) ^ (N + 1) ≤ Real.exp ((K : ℝ) * t) := by
    have h1 : 1 + (K : ℝ) * δ ≤ Real.exp ((K : ℝ) * δ) := by
      linarith [Real.add_one_le_exp ((K : ℝ) * δ)]
    calc (1 + (K : ℝ) * δ) ^ (N + 1)
        ≤ (Real.exp ((K : ℝ) * δ)) ^ (N + 1) := by gcongr
      _ = Real.exp (((N + 1 : ℕ) : ℝ) * ((K : ℝ) * δ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((K : ℝ) * (((N + 1 : ℕ) : ℝ) * δ)) := by ring_nf
      _ = Real.exp ((K : ℝ) * t) := by rw [hNt]
  rw [hNt] at hmain
  rw [dist_eq_norm]
  have hbound : ‖pathwiseEulerStep φ₁ w z₀ t N (N + 1) - γ t‖ ≤ ε / 2 := by
    have hmul : (1 + (K : ℝ) * δ) ^ (N + 1) * ε' ≤ Real.exp ((K : ℝ) * t) * ε' := by
      gcongr
    have hval : Real.exp ((K : ℝ) * t) * ε' = ε / 2 := by
      dsimp [ε']; field_simp [(Real.exp_pos ((K : ℝ) * t)).ne']
    linarith
  exact hbound.trans_lt (half_lt_self hε)

/-- Adaptedness (`StronglyMeasurable[ℱ t]`) of `pathwiseFlow φ₁ (w · ω) (z₀ ω) t` for every
`t : ℝ≥0` when `φ₁` is Lipschitz, `z₀` is `ℱ 0`-strongly measurable, and `w` is adapted with
continuous sample paths. -/
theorem stronglyMeasurable_pathwiseFlow_of_adapted {Ω E : Type*}
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {φ₁ : E → E} {K : ℝ≥0} (hφ : LipschitzWith K φ₁)
    {w : ℝ → Ω → E} (hw_m : ∀ s : ℝ≥0, StronglyMeasurable[ℱ s] (w s))
    (hw_cont : ∀ ω, Continuous (fun r ↦ w r ω))
    {z₀ : Ω → E} (hz₀ : StronglyMeasurable[ℱ 0] z₀) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ ProbabilityTheory.pathwiseFlow φ₁ (fun r ↦ w r ω) (z₀ ω) t) :=
  stronglyMeasurable_of_tendsto atTop
    (fun N ↦ stronglyMeasurable_pathwiseEulerStep hφ.continuous hw_m hz₀ t N (N + 1) le_rfl)
    (tendsto_pi_nhds.2 fun ω ↦ tendsto_pathwiseEulerStep hφ (hw_cont ω) (z₀ ω) t.coe_nonneg)

lemma stronglyMeasurable_uldFlow {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) t) :=
  stronglyMeasurable_pathwiseFlow_of_adapted (lipschitzWith_uldDrift hf γ u)
    (fun s ↦ by
      have hc : Continuous (fun v : Euc d ↦ vec2 (0 : Euc d) (sigmaVal γ u • v)) :=
        continuous_vec2.comp (continuous_const.prodMk (continuous_id.const_smul (sigmaVal γ u)))
      simpa only [uldNoisePath_def] using hc.comp_stronglyMeasurable (hW.adapted s))
    (fun ω ↦ continuous_uldNoisePath γ u (hW.continuous_path ω)) hz₀ t

lemma stronglyMeasurable_uldX {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ uldX γ u f (fun r ↦ W r ω) (z₀ ω) t) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
    (stronglyMeasurable_uldFlow hW hf γ u hz₀ t)

lemma stronglyMeasurable_uldV {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ uldV γ u f (fun r ↦ W r ω) (z₀ ω) t) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
    (stronglyMeasurable_uldFlow hW hf γ u hz₀ t)

/-- Joint strong measurability on `ℝ × Ω` for any process with continuous paths and strongly
measurable marginals valued in a second-countable normed group (such as `Euc d` or `Euc2 d`). -/
lemma stronglyMeasurable_uncurry_of_continuous {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : ℝ → Ω → E} (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX_meas : ∀ t : ℝ, StronglyMeasurable (X t)) :
    StronglyMeasurable (Function.uncurry X) := by
  let qApp : ℕ → ℝ → ℚ := fun N t ↦ (⌊t * ((N : ℝ) + 1)⌋ : ℚ) / ((N : ℕ) + 1 : ℚ)
  have hq_meas : ∀ N : ℕ, Measurable (qApp N) := fun N ↦ by
    have hfl : Measurable (fun t : ℝ ↦ ⌊t * ((N : ℝ) + 1)⌋) :=
      Int.measurable_floor.comp (measurable_id.mul_const _)
    exact (measurable_from_top.comp hfl).div_const _
  have happrox_m : ∀ N : ℕ, StronglyMeasurable (fun p : ℝ × Ω ↦ X (qApp N p.1 : ℝ) p.2) := by
    intro N
    refine Measurable.stronglyMeasurable fun s hs ↦ ?_
    have hpre : (fun p : ℝ × Ω ↦ X (qApp N p.1 : ℝ) p.2) ⁻¹' s =
        ⋃ q : ℚ, (qApp N ⁻¹' {q}) ×ˢ ((X (q : ℝ)) ⁻¹' s) := by
      ext ⟨t, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun q ↦
      ((hq_meas N) (MeasurableSet.singleton q)).prod ((hX_meas (q : ℝ)).measurable hs)
  refine stronglyMeasurable_of_tendsto atTop happrox_m (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  have htend : Tendsto (fun N : ℕ ↦ (qApp N t : ℝ)) atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hq_coe : (qApp N t : ℝ) = (⌊t * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) := by
      simp [qApp]
    rw [Real.dist_eq, hq_coe]
    have hfl := Int.floor_le (t * ((N : ℝ) + 1))
    have hceil := Int.lt_floor_add_one (t * ((N : ℝ) + 1))
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : |((⌊t * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1)) - t| ≤ 1 / ((N : ℝ) + 1) := by
      rw [abs_sub_le_iff]
      have hd1 : (⌊t * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) - t =
          ((⌊t * ((N : ℝ) + 1)⌋ : ℝ) - t * ((N : ℝ) + 1)) / ((N : ℝ) + 1) := by
        field_simp [hpos.ne']
      have hd2 : t - (⌊t * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) =
          (t * ((N : ℝ) + 1) - (⌊t * ((N : ℝ) + 1)⌋ : ℝ)) / ((N : ℝ) + 1) := by
        field_simp [hpos.ne']
      constructor
      · rw [hd1, div_le_div_iff_of_pos_right hpos]; linarith
      · rw [hd2, div_le_div_iff_of_pos_right hpos]; linarith
    have h2 : 1 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos]
      have hN' : (N₀ : ℝ) < (N : ℝ) + 1 := by
        have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      nlinarith [(div_lt_iff₀ hε).mp hN₀]
    exact h1.trans_lt h2
  exact ((hX_cont ω).continuousAt (x := t)).tendsto.comp htend

lemma stronglyMeasurable_uldFlow_nonneg {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) {t : ℝ} (ht : 0 ≤ t) :
    StronglyMeasurable (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) t) := by
  have h1 := stronglyMeasurable_uldFlow hW hf γ u hz₀ ⟨t, ht⟩
  exact h1.mono (ℱ.le ⟨t, ht⟩)

lemma stronglyMeasurable_uncurry_uldFlow {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀) :
    StronglyMeasurable (Function.uncurry fun t ω ↦
      uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) (max 0 t)) := by
  refine stronglyMeasurable_uncurry_of_continuous
    (fun ω ↦ (continuous_uldFlow hf γ u (hW.continuous_path ω) (z₀ ω)).comp
      (continuous_const.max continuous_id))
    (fun t ↦ stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ (le_max_left 0 t))

end AdaptednessAndMeasurability

section ULDMoments

/-- Finite `L_p` moments of `(x_t, v_t)` on `[0, T]` (`1 ≤ p < ∞`) when `z₀ ∈ L_p`. -/
theorem memLp_uldFlow_of_memLp_init {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p T t : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ uldFlow γ u f (fun r ↦ W r ω) (z₀ ω) t) (ENNReal.ofReal p) P := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let K : ℝ≥0 := ⟨1 + |γ| + |u| * M, by have := hf.hM; positivity⟩
  have hlip := lipschitzWith_uldDrift hf γ u
  let C0 : ℝ := ‖uldDrift γ u f 0‖
  let env : Ω → ℝ := fun ω ↦
    Real.exp ((K : ℝ) * t) * (‖z₀ ω‖ + C0 * t + 2 * sigmaVal γ u * brownianRunningMax W T ω)
  have hrm_mem : MemLp (brownianRunningMax W T) (ENNReal.ofReal p) P :=
    memLp_brownianRunningMax hW.toIsStandardBrownianVec hT hp
  have henv_mem : MemLp env (ENNReal.ofReal p) P :=
    ((hz₀_mem.norm.add (memLp_const (C0 * t))).add
      (hrm_mem.const_mul (2 * sigmaVal γ u))).const_mul (Real.exp ((K : ℝ) * t))
  refine henv_mem.mono'
    (stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ ht.1).aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  have hgrowth := ProbabilityTheory.norm_pathwiseFlow_le hlip
    (continuous_uldNoisePath γ u (hW.continuous_path ω)) (M_w := 2 * sigmaVal γ u *
      brownianRunningMax W T ω) ht.1 (fun s hs ↦ by
      rw [norm_uldNoisePath_sub]
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
      have hs_bd := norm_le_brownianRunningMax hW.continuous_path hT ω hsT
      have h0_bd := norm_le_brownianRunningMax hW.continuous_path hT ω h0T
      have htri : ‖W s ω - W 0 ω‖ ≤ ‖W s ω‖ + ‖W 0 ω‖ := norm_sub_le _ _
      have hσ : 0 ≤ sigmaVal γ u := sigmaVal_nonneg γ u
      calc sigmaVal γ u * ‖W s ω - W 0 ω‖
          ≤ sigmaVal γ u * (brownianRunningMax W T ω + brownianRunningMax W T ω) :=
            mul_le_mul_of_nonneg_left (by linarith) hσ
        _ = 2 * sigmaVal γ u * brownianRunningMax W T ω := by ring)
    (z₀ ω)
  rw [mul_comm] at hgrowth
  simpa only [uldFlow_def] using hgrowth

lemma memLp_uldX_of_memLp_init {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p T t : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ uldX γ u f (fun r ↦ W r ω) (z₀ ω) t) (ENNReal.ofReal p) P := by
  have hflow := memLp_uldFlow_of_memLp_init hW hf γ u hz₀ hp hT ht hz₀_mem
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
    (stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ ht.1)
  exact hflow.norm.mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ norm_fst_le_vec2 _)

lemma memLp_uldV_of_memLp_init {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p T t : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ uldV γ u f (fun r ↦ W r ω) (z₀ ω) t) (ENNReal.ofReal p) P := by
  have hflow := memLp_uldFlow_of_memLp_init hW hf γ u hz₀ hp hT ht hz₀_mem
  have hm := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 1).comp_stronglyMeasurable
    (stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ ht.1)
  exact hflow.norm.mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ norm_snd_le_vec2 _)

lemma memLp_grad_uldX_of_memLp_init {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ → Ω → Euc d} {P : Measure Ω}
    (hW : IsFilteredBrownianVec ℱ W P) {m M : ℝ} {f : Euc d → ℝ} (hf : HasC1ULDBounds m M f)
    (γ u : ℝ) {z₀ : Ω → Euc2 d} (hz₀ : StronglyMeasurable[ℱ 0] z₀)
    {p T t : ℝ} (hp : 1 ≤ p) (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hz₀_mem : MemLp z₀ (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ gradient f (uldX γ u f (fun r ↦ W r ω) (z₀ ω) t)) (ENNReal.ofReal p) P := by
  have hx_mem := memLp_uldX_of_memLp_init hW hf γ u hz₀ hp hT ht hz₀_mem
  have hm : StronglyMeasurable (fun ω ↦ gradient f (uldX γ u f (fun r ↦ W r ω) (z₀ ω) t)) :=
    hf.lipschitzWith_gradient.continuous.comp_stronglyMeasurable
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ Euc d) 0).comp_stronglyMeasurable
        (stronglyMeasurable_uldFlow_nonneg hW hf γ u hz₀ ht.1))
  have hP := hW.isProbabilityMeasure
  have henv : MemLp (fun ω ↦ M * ‖uldX γ u f (fun r ↦ W r ω) (z₀ ω) t‖ + ‖gradient f 0‖)
      (ENNReal.ofReal p) P :=
    (hx_mem.norm.const_mul M).add (memLp_const _)
  refine henv.mono' hm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  have hlip := hf.norm_gradient_sub_le (uldX γ u f (fun r ↦ W r ω) (z₀ ω) t) 0
  simp only [sub_zero] at hlip
  have htri : ‖gradient f (uldX γ u f (fun r ↦ W r ω) (z₀ ω) t)‖ ≤
      ‖gradient f (uldX γ u f (fun r ↦ W r ω) (z₀ ω) t) - gradient f 0‖ + ‖gradient f 0‖ :=
    norm_le_norm_sub_add _ _
  linarith

end ULDMoments

end Papers.arxiv_2101_03446
