module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_03250.JumpPaths
public import Papers.arxiv_2101_03250.LampertiSDE
public import Papers.arxiv_2101_03250.LampertiTransform

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

/-!
# Pathwise Lamperti Construction and Uniqueness for Regime-Switching SDEs

Global existence and uniqueness of continuous-path ODEs under half-plane local Lipschitz and
linear growth, the Section 3.2 pathwise Lamperti flow `lampertiFlowY` (`Y_{i,b,r}`, Eq. (3.4)),
recursive jump-epoch solution `lampertiJumpSol` (`S_t`, Eqs. (3.5)–(3.6)), Theorem 3.4, and
the pathwise Lamperti representation `ae_eq_lampertiHInv_lampertiJumpSol` and pathwise
uniqueness `regimeSwitchingSDE_pathwise_unique` for `IsRegimeSwitchingSDESol` solutions.
Erratum note: line 562 writes `S_0 = x_0` for `L_0 = h_{J_0}(0, x_0)` (line 466); we use
`lampertiH σ x₀ (J 0) 0 x₀`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2101_03250

variable {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}

/-! ### 1. Global Continuous-Path ODE Existence and Uniqueness on `[0, ∞)` -/

section ContinuousPathODE

/-- Explicit Grönwall radius `gronwallBound |b| E (E * (1 + r + T + M_w)) T` on `[0, T]`. -/
noncomputable def odeBoundRadius (E r T b M_w : ℝ) : ℝ :=
  gronwallBound |b| E (E * (1 + r + T + M_w)) T

theorem odeBoundRadius_def (E r T b M_w : ℝ) :
    odeBoundRadius E r T b M_w = gronwallBound |b| E (E * (1 + r + T + M_w)) T := by rfl

theorem odeBoundRadius_nonneg {E r T b M_w : ℝ} (hE : 0 ≤ E) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hM : 0 ≤ M_w) : 0 ≤ odeBoundRadius E r T b M_w :=
  (abs_nonneg b).trans ((gronwallBound_x0 |b| E (E * (1 + r + T + M_w))).symm.trans_le
    (gronwallBound_mono (abs_nonneg b) (mul_nonneg hE (by linarith)) hE hT))

private lemma toNNReal_mapsTo_Icc {a b : ℝ≥0} :
    MapsTo Real.toNNReal (Icc (a : ℝ) b) (Icc a b) := fun _ hs ↦
  ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (a.2.trans hs.1)]; exact hs.1,
   by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (a.2.trans hs.1)]; exact hs.2⟩

private lemma comp_toNNReal_cont {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s ↦ f (Real.toNNReal s)) (Icc (a : ℝ) b) :=
  hf.comp continuous_real_toNNReal.continuousOn toNNReal_mapsTo_Icc

private lemma integral_hdRight {H : ℝ → ℝ} {a b : ℝ} (hH : ContinuousOn H (Icc a b))
    {t : ℝ} (ht : t ∈ Ico a b) : HasDerivWithinAt (fun τ ↦ ∫ s in a..τ, H s) (H t) (Ici t) t := by
  have htIcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩; have : Fact (t ∈ Icc a b) := ⟨htIcc⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b)
    (hH.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2.le⟩ htIcc)).intervalIntegrable
    (hH.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hH t htIcc)).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun x hx ↦ ⟨ht.1.trans hx.2, hx.1.le⟩⟩)

private lemma integral_Icc_hdRight {y : ℝ≥0 → ℝ} {H : ℝ → ℝ} {a b : ℝ≥0}
    (hH : ContinuousOn H (Icc (a : ℝ) b))
    (hsol : ∀ u ∈ Icc a b, y u - y a = ∫ s in (a : ℝ)..(u : ℝ), H s)
    {t : ℝ} (ht : t ∈ Ico (a : ℝ) b) :
    HasDerivWithinAt (fun τ ↦ y (Real.toNNReal τ)) (H t) (Ici t) t := by
  have heq : EqOn (fun τ ↦ y (Real.toNNReal τ)) (fun τ ↦ y a + ∫ s in (a : ℝ)..τ, H s)
      (Icc (a : ℝ) b) := fun τ hτ ↦ by
    have h1 := hsol (Real.toNNReal τ) (toNNReal_mapsTo_Icc hτ)
    rw [Real.coe_toNNReal τ (a.2.trans hτ.1)] at h1; linarith
  exact ((integral_hdRight hH ht).const_add (y a)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE ht.2) fun x hx ↦ heq ⟨ht.1.trans hx.1, hx.2⟩)
    (heq ⟨ht.1, ht.2.le⟩)

private lemma ode_sol_hdRight {g : ℝ → ℝ → ℝ} (hg_loc : IsLocallyLipschitzHalfPlane g)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) {r T : ℝ≥0} {y : ℝ≥0 → ℝ} (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_sol : ∀ u ≤ T, y u = y 0 +
      ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y (Real.toNNReal s) + w (Real.toNNReal s)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T) :
    HasDerivWithinAt (fun τ ↦ y (Real.toNNReal τ))
      (g ((r : ℝ) + t) (y (Real.toNNReal t) + w (Real.toNNReal t))) (Ici t) t :=
  integral_Icc_hdRight (hg_loc.continuousOn.comp ((continuousOn_const.add
    continuousOn_id).prodMk ((comp_toNNReal_cont hy_cont).add
      (hw.comp continuous_real_toNNReal).continuousOn)) fun _ hs ↦ ⟨add_nonneg r.2 hs.1, trivial⟩)
    (fun u hu ↦ by simp only [Function.comp_apply, Function.uncurry_apply_pair, Pi.add_apply,
      NNReal.coe_zero, id_eq]; rw [hy_sol u hu.2, add_sub_cancel_left]; rfl) ht

/-- A priori Grönwall bound for continuous solutions of `y u = b + ∫_0^u g(r + s, y s + w s) ds`. -/
theorem ode_apriori_bound {g : ℝ → ℝ → ℝ} (hg_loc : IsLocallyLipschitzHalfPlane g)
    {E : ℝ} (hE_pos : 0 < E) (hE : ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, |g t x| ≤ E * (1 + t + |x|))
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (r T : ℝ≥0) (b : ℝ) {y : ℝ≥0 → ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_sol : ∀ u ≤ T, y u = b +
      ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y (Real.toNNReal s) + w (Real.toNNReal s)))
    {u : ℝ≥0} (hu : u ≤ T) : |y u| ≤ odeBoundRadius E r T b (supNormOn T w) := by
  have hy0 : y 0 = b := by simpa using hy_sol 0 zero_le
  have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
    (K := E) (ε := E * (1 + (r : ℝ) + (T : ℝ) + supNormOn T w)) (comp_toNNReal_cont hy_cont)
    (fun t ht ↦ ode_sol_hdRight hg_loc hw hy_cont (fun v hv ↦ by rw [hy0]; exact hy_sol v hv) ht)
    (by rw [Real.norm_eq_abs, NNReal.coe_zero, Real.toNNReal_zero, hy0]) (fun t ht ↦ ?_)
    (u : ℝ) ⟨u.2, NNReal.coe_le_coe.mpr hu⟩
  · simpa only [Real.toNNReal_coe, Real.norm_eq_abs, sub_zero, odeBoundRadius_def] using
      hgb.trans (gronwallBound_mono (abs_nonneg b) (mul_nonneg hE_pos.le (add_nonneg (add_nonneg
        (add_nonneg zero_le_one (NNReal.coe_nonneg r)) (NNReal.coe_nonneg T))
        (supNormOn_nonneg T w))) hE_pos.le (by rw [NNReal.coe_zero, sub_zero]; exact_mod_cast hu))
  · have hw_le := abs_le_supNormOn_of_continuousOn hw.continuousOn
      (toNNReal_mapsTo_Icc (a := 0) (b := T) ⟨ht.1, ht.2.le⟩).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g ((r : ℝ) + t) (y (Real.toNNReal t) + w (Real.toNNReal t))|
        ≤ E * (1 + ((r : ℝ) + t) + |y (Real.toNNReal t) + w (Real.toNNReal t)|) :=
          hE _ (add_nonneg r.2 ht.1) _
      _ ≤ E * |y (Real.toNNReal t)| + E * (1 + (r : ℝ) + (T : ℝ) + supNormOn T w) := by
          have := abs_add_le (y (Real.toNNReal t)) (w (Real.toNNReal t))
          nlinarith [ht.2, abs_nonneg (y (Real.toNNReal t))]

/-- Uniqueness on `[0, T]` for continuous solutions of `y u = b + ∫_0^u g(r + s, y s + w s) ds`. -/
theorem ode_unique_on {g : ℝ → ℝ → ℝ} (hg_loc : IsLocallyLipschitzHalfPlane g)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (r T : ℝ≥0) {y₁ y₂ : ℝ≥0 → ℝ}
    (hy₁_cont : ContinuousOn y₁ (Icc 0 T)) (hy₂_cont : ContinuousOn y₂ (Icc 0 T))
    (hy₀ : y₁ 0 = y₂ 0)
    (hy₁_sol : ∀ u ≤ T, y₁ u = y₁ 0 +
      ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y₁ (Real.toNNReal s) + w (Real.toNNReal s)))
    (hy₂_sol : ∀ u ≤ T, y₂ u = y₂ 0 +
      ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y₂ (Real.toNNReal s) + w (Real.toNNReal s))) :
    ∀ u ≤ T, y₁ u = y₂ u := by
  let R := max (supNormOn T y₁) (supNormOn T y₂) + supNormOn T w + 1
  obtain ⟨L, _, hLip⟩ := hg_loc (Icc (r : ℝ) ((r : ℝ) + T) ×ˢ Icc (-R) R)
    (isCompact_Icc.prod isCompact_Icc) fun p hp ↦ ⟨r.2.trans hp.1.1, trivial⟩
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := L)
    ((comp_toNNReal_cont hy₁_cont).sub (comp_toNNReal_cont hy₂_cont))
    (fun t ht ↦ (ode_sol_hdRight hg_loc hw hy₁_cont hy₁_sol ht).sub
      (ode_sol_hdRight hg_loc hw hy₂_cont hy₂_sol ht))
    (by simp [hy₀]) (fun t ht ↦ ?_)
  · intro u hu; have h := hzero (u : ℝ) ⟨u.2, NNReal.coe_le_coe.mpr hu⟩
    simp only [Pi.sub_apply, Real.toNNReal_coe, sub_eq_zero] at h; exact h
  · have hu := (toNNReal_mapsTo_Icc (a := 0) (b := T) ⟨ht.1, ht.2.le⟩).2
    have hmem : ∀ {y : ℝ≥0 → ℝ}, ContinuousOn y (Icc 0 T) →
        supNormOn T y ≤ max (supNormOn T y₁) (supNormOn T y₂) →
        ((r : ℝ) + t, y (Real.toNNReal t) + w (Real.toNNReal t)) ∈
          Icc (r : ℝ) ((r : ℝ) + T) ×ˢ Icc (-R) R :=
      fun {y} hy hsup ↦ ⟨⟨le_add_of_nonneg_right ht.1, add_le_add_right ht.2.le (r : ℝ)⟩,
        abs_le.mp <| by
          have := abs_le_supNormOn_of_continuousOn hy hu; have := abs_le_supNormOn_of_continuousOn
            hw.continuousOn hu; have := abs_add_le (y (Real.toNNReal t)) (w (Real.toNNReal t))
          dsimp only [R]; linarith⟩
    have hstep := hLip _ (hmem hy₁_cont (le_max_left _ _)) _ (hmem hy₂_cont (le_max_right _ _))
    simp only [sub_self, abs_zero, zero_add, add_sub_add_right_eq_sub] at hstep
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hstep

/-- Global uniqueness on `[0, ∞)` for continuous solutions of
`y u = b + ∫_0^u g(r + s, y s + w s) ds`. -/
theorem ode_unique {g : ℝ → ℝ → ℝ} (hg_loc : IsLocallyLipschitzHalfPlane g)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (r : ℝ≥0) {y₁ y₂ : ℝ≥0 → ℝ}
    (hy₁_cont : Continuous y₁) (hy₂_cont : Continuous y₂) (hy₀ : y₁ 0 = y₂ 0)
    (hy₁_sol : ∀ u : ℝ≥0, y₁ u = y₁ 0 +
      ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y₁ (Real.toNNReal s) + w (Real.toNNReal s)))
    (hy₂_sol : ∀ u : ℝ≥0, y₂ u = y₂ 0 +
      ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y₂ (Real.toNNReal s) + w (Real.toNNReal s))) :
    y₁ = y₂ :=
  funext fun u ↦ ode_unique_on hg_loc hw r u hy₁_cont.continuousOn hy₂_cont.continuousOn hy₀
    (fun v _ ↦ hy₁_sol v) (fun v _ ↦ hy₂_sol v) u le_rfl

private def clampR (R x : ℝ) : ℝ := max (-R) (min R x)
private lemma clampR_eq_self {R x : ℝ} (hx : x ∈ Icc (-R) R) : clampR R x = x := by
  dsimp only [clampR]; rw [min_eq_right hx.2, max_eq_right hx.1]
private lemma abs_clampR_sub_le (R x₁ x₂ : ℝ) : |clampR R x₁ - clampR R x₂| ≤ |x₁ - x₂| :=
  (abs_max_sub_max_le_max _ _ _ _).trans <|
    max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl))

private lemma picard_step {f : ℝ → ℝ → ℝ} {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x₁ x₂, |f t x₁ - f t x₂| ≤ L * |x₁ - x₂|) (hf_bnd : ∀ t x, |f t x| ≤ M)
    {t₀ t₁ : ℝ} (ht₀t₁ : t₀ ≤ t₁) (hstep : t₁ - t₀ ≤ 1 / (L + 1)) (x_init : ℝ) :
    ∃ α : ℝ → ℝ, Continuous α ∧ α t₀ = x_init ∧
      ∀ t ∈ Icc t₀ t₁, α t = x_init + ∫ τ in t₀..t, f τ (α τ) := by
  let a : ℝ≥0 := ⟨M * (1 / (L + 1)), by positivity⟩
  let M' : ℝ≥0 := ⟨M, hM.le⟩; let L' : ℝ≥0 := ⟨L, hL.le⟩
  let t₀' : Icc t₀ t₁ := ⟨t₀, Set.left_mem_Icc.mpr ht₀t₁⟩
  have hpl : IsPicardLindelof f (tmin := t₀) (tmax := t₁) t₀' x_init a 0 M' L' :=
    ⟨fun t _ ↦ (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦
      by rw [Real.dist_eq]; exact hf_lip t x₁ x₂).lipschitzOnWith,
     fun x _ ↦ (hf_cont.comp (continuous_id.prodMk continuous_const)).continuousOn,
     fun t _ x _ ↦ by rw [Real.norm_eq_abs]; exact hf_bnd t x,
     by dsimp only [a, t₀', M']; rw [sub_self, max_eq_left (sub_nonneg.mpr ht₀t₁), NNReal.coe_zero,
          sub_zero]
        exact mul_le_mul_of_nonneg_left hstep hM.le⟩
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self (le_refl _))
  refine ⟨(ODE.FunSpace.next hpl (Metric.mem_closedBall_self (le_refl _)) α).compProj,
    ODE.FunSpace.continuous_compProj _, ?_, fun t ht ↦ ?_⟩
  · rw [ODE.FunSpace.compProj_of_mem t₀'.2, ODE.FunSpace.next_apply, ODE.picard_apply,
      intervalIntegral.integral_same, add_zero]
  · rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply, hα, ODE.picard_apply]

private lemma ode_sol_on {g : ℝ → ℝ → ℝ} (hg_loc : IsLocallyLipschitzHalfPlane g)
    (hg_grow : HasLinearGrowth g) {w : ℝ≥0 → ℝ} (hw : Continuous w) (r T : ℝ≥0) (b : ℝ) :
    ∃ y : ℝ≥0 → ℝ, ContinuousOn y (Icc 0 T) ∧
      ∀ u ≤ T, y u = b +
        ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y (Real.toNNReal s) + w (Real.toNNReal s)) := by
  obtain ⟨E, hE_pos, hE⟩ := hg_grow
  let M_w := supNormOn T w; let R₀ := odeBoundRadius E r T b M_w; let R := R₀ + M_w + 1
  have hR₀ : 0 ≤ R₀ := odeBoundRadius_nonneg hE_pos.le r.2 T.2 (supNormOn_nonneg T w)
  have hR : 0 < R := by dsimp only [R]; linarith [supNormOn_nonneg T w]
  let K : Set (ℝ × ℝ) := Icc (r : ℝ) ((r : ℝ) + T) ×ˢ Icc (-R) R
  have hK_sub : K ⊆ Ici (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨r.2.trans hp.1.1, trivial⟩
  obtain ⟨L, hL, hLipK⟩ := hg_loc K (isCompact_Icc.prod isCompact_Icc) hK_sub
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
    (hg_loc.continuousOn.mono hK_sub)
  let M := max B 0 + 1; have hM : 0 < M := by dsimp only [M]; linarith [le_max_right B 0]
  let uT : ℝ → ℝ≥0 := fun s ↦ min T (Real.toNNReal s)
  let f : ℝ → ℝ → ℝ := fun s x ↦ g ((r : ℝ) + uT s) (clampR R (x + w (uT s)))
  have hmapK : ∀ s x, ((r : ℝ) + uT s, clampR R (x + w (uT s))) ∈ K := fun s x ↦
    ⟨⟨le_add_of_nonneg_right (uT s).2,
      add_le_add_right (NNReal.coe_le_coe.mpr (min_le_left _ _)) _⟩,
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have huT_cont : Continuous uT := continuous_const.min continuous_real_toNNReal
  have hf_cont : Continuous (Function.uncurry f) :=
    hg_loc.continuousOn.comp_continuous ((continuous_const.add
      (NNReal.continuous_coe.comp (huT_cont.comp continuous_fst))).prodMk
      ((continuous_const.max (continuous_const.min continuous_id)).comp
        (continuous_snd.add (hw.comp (huT_cont.comp continuous_fst)))))
      fun p ↦ hK_sub (hmapK p.1 p.2)
  have hf_lip : ∀ s x₁ x₂, |f s x₁ - f s x₂| ≤ L * |x₁ - x₂| := fun s x₁ x₂ ↦ by
    have h := hLipK _ (hmapK s x₁) _ (hmapK s x₂); simp only [sub_self, abs_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((abs_clampR_sub_le R _ _).trans (by simp [add_sub_add_right_eq_sub])) hL.le)
  have hf_bnd : ∀ s x, |f s x| ≤ M := fun s x ↦ by
    have h := hB _ (hmapK s x); rw [Real.norm_eq_abs] at h
    dsimp only [f, M, Function.uncurry_apply_pair] at h ⊢; linarith [le_max_left B 0]
  have huT_eq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ), uT s = Real.toNNReal s := fun s hs ↦
    min_eq_right ((toNNReal_mapsTo_Icc (a := 0) (b := T) hs).2)
  let δ := 1 / (L + 1); have hδ : 0 < δ := one_div_pos.mpr (by linarith)
  have hsteps : ∀ n : ℕ, ∃ α : ℝ → ℝ, Continuous α ∧
      ∀ t ∈ Icc 0 (min (T : ℝ) (n * δ)), α t = b + ∫ τ in (0 : ℝ)..t, f τ (α τ) := by
    intro n; induction n with
    | zero => refine ⟨fun _ ↦ b, continuous_const, fun t ht ↦ ?_⟩
              have ht0 : t = 0 :=
                le_antisymm (ht.2.trans ((min_le_right _ _).trans_eq (by norm_num))) ht.1
              subst ht0; simp
    | succ n ih =>
      obtain ⟨α, hα_cont, hα_sol⟩ := ih
      let t_n := min (T : ℝ) (n * δ); let t_s := min (T : ℝ) (((n + 1 : ℕ) : ℝ) * δ)
      have ht_ns : t_n ≤ t_s :=
        min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ.le)
      have hdiff : t_s - t_n ≤ δ := by
        dsimp only [t_n, t_s]; rcases le_total (T : ℝ) (n * δ) with h1 | h1
        · rw [min_eq_left h1, min_eq_left (h1.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.le_succ n) hδ.le)), sub_self]; exact hδ.le
        · rw [min_eq_right h1]; have := min_le_right (T : ℝ) (((n + 1 : ℕ) : ℝ) * δ)
          have : (((n + 1 : ℕ) : ℝ) * δ) = (n : ℝ) * δ + δ := by push_cast; ring
          linarith
      obtain ⟨β, hβ_cont, hβ0, hβ_sol⟩ :=
        picard_step hL hM hf_cont hf_lip hf_bnd ht_ns hdiff (α t_n)
      let γ : ℝ → ℝ := fun t ↦ if t ≤ t_n then α t else β t
      have ht_n0 : 0 ≤ t_n := le_min T.2 (by positivity)
      have hγc : Continuous γ := hα_cont.if_le hβ_cont continuous_id continuous_const fun x hEq ↦ by
        have hEq' : x = t_n := hEq; rw [hEq', hβ0]
      refine ⟨γ, hγc, fun t ht ↦ ?_⟩
      by_cases hle : t ≤ t_n
      · have hcongr := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t) (μ := volume)
          (f := fun τ ↦ f τ (γ τ)) (g := fun τ ↦ f τ (α τ)) fun τ hτ ↦ by
            rw [uIcc_of_le ht.1] at hτ; simp [γ, hτ.2.trans hle]
        simp only [γ, hle, ↓reduceIte, hcongr]; exact hα_sol t ⟨ht.1, hle⟩
      · push Not at hle
        have hc1 := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := t_n) (μ := volume)
          (f := fun τ ↦ f τ (γ τ)) (g := fun τ ↦ f τ (α τ)) fun τ hτ ↦ by
            rw [uIcc_of_le ht_n0] at hτ; simp [γ, hτ.2]
        have hc2 := intervalIntegral.integral_congr (a := t_n) (b := t) (μ := volume)
          (f := fun τ ↦ f τ (γ τ)) (g := fun τ ↦ f τ (β τ)) fun τ hτ ↦ by
            rw [uIcc_of_le hle.le] at hτ; rcases eq_or_lt_of_le hτ.1 with rfl | hgt
            · simp [γ, hβ0]
            · simp [γ, not_le.mpr hgt]
        have hγ_int : ∀ u v : ℝ, IntervalIntegrable (fun τ ↦ f τ (γ τ)) volume u v := fun u v ↦
          (hf_cont.comp (continuous_id.prodMk hγc)).intervalIntegrable
            (a := u) (b := v) (μ := volume)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hγ_int 0 t_n) (hγ_int t_n t),
          hc1, hc2, ← add_assoc, ← hα_sol t_n ⟨ht_n0, le_rfl⟩, ← hβ_sol t ⟨hle.le, ht.2⟩]
        simp [γ, not_le.mpr hle]
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ); obtain ⟨α, hα_cont, hα_sol⟩ := hsteps N
  rw [min_eq_left ((div_lt_iff₀ hδ).mp hN).le] at hα_sol
  let y : ℝ≥0 → ℝ := fun u ↦ α (u : ℝ)
  have hgb_step : ∀ u ≤ T, |y u| ≤ R₀ := by
    have hα0 : ‖α 0‖ ≤ |b| := by
      have h0 := hα_sol 0 ⟨le_rfl, T.2⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0; rw [Real.norm_eq_abs, h0]
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
      (K := E) (ε := E * (1 + (r : ℝ) + (T : ℝ) + M_w)) hα_cont.continuousOn
      (fun t ht ↦ ((integral_hdRight (hf_cont.comp
        (continuous_id.prodMk hα_cont)).continuousOn ht).const_add b).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhdsGE ht.2) fun x hx ↦
          hα_sol x ⟨ht.1.trans hx.1, hx.2⟩) (hα_sol t ⟨ht.1, ht.2.le⟩))
      hα0 (fun t ht ↦ ?_)
    · intro u hu; simpa only [y, Real.norm_eq_abs, sub_zero, R₀, odeBoundRadius_def] using
        (hgb (u : ℝ) ⟨u.2, NNReal.coe_le_coe.mpr hu⟩).trans (gronwallBound_mono (abs_nonneg b)
          (mul_nonneg hE_pos.le (add_nonneg (add_nonneg (add_nonneg zero_le_one
            (NNReal.coe_nonneg r)) (NNReal.coe_nonneg T)) (supNormOn_nonneg T w)))
          hE_pos.le (by rw [sub_zero]; exact NNReal.coe_le_coe.mpr hu))
    · have hw_le := abs_le_supNormOn_of_continuousOn hw.continuousOn
        (toNNReal_mapsTo_Icc (a := 0) (b := T) ⟨ht.1, ht.2.le⟩).2
      have hclamp_le : |clampR R (α t + w (Real.toNNReal t))| ≤ |α t + w (Real.toNNReal t)| := by
        simpa only [clampR_eq_self ⟨neg_nonpos.mpr hR.le, hR.le⟩, sub_zero] using
          abs_clampR_sub_le R (α t + w (Real.toNNReal t)) 0
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [Function.comp_apply,
        Function.uncurry_apply_pair, id_eq, f]
      rw [huT_eq t ⟨ht.1, ht.2.le⟩, Real.coe_toNNReal t ht.1]
      calc |g ((r : ℝ) + t) (clampR R (α t + w (Real.toNNReal t)))|
          ≤ E * (1 + ((r : ℝ) + t) + |clampR R (α t + w (Real.toNNReal t))|) :=
            hE _ (add_nonneg r.2 ht.1) _
        _ ≤ E * |α t| + E * (1 + (r : ℝ) + (T : ℝ) + M_w) := by
            have := abs_add_le (α t) (w (Real.toNNReal t))
            nlinarith [ht.2, abs_nonneg (α t), hclamp_le]
  refine ⟨y, (hα_cont.comp NNReal.continuous_coe).continuousOn, fun u hu ↦ ?_⟩
  refine (hα_sol (u : ℝ) ⟨u.2, NNReal.coe_le_coe.mpr hu⟩).trans
    (congrArg (b + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
  rw [uIcc_of_le (NNReal.coe_nonneg u)] at hs
  have hs_mem : s ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr hu)⟩
  let v := Real.toNNReal s
  have hv_le : v ≤ T := (toNNReal_mapsTo_Icc (a := 0) (b := T) hs_mem).2
  have hbox : α s + w v ∈ Icc (-R) R := abs_le.mp <| by
    have h1 := hgb_step v hv_le; have h2 := abs_le_supNormOn_of_continuousOn hw.continuousOn hv_le
    dsimp only [y] at h1; rw [Real.coe_toNNReal s hs_mem.1] at h1
    have := abs_add_le (α s) (w v); dsimp only [R]; linarith
  dsimp only [f]; rw [huT_eq s hs_mem, Real.coe_toNNReal s hs_mem.1, clampR_eq_self hbox]
  simp only [y, v, Real.coe_toNNReal s hs_mem.1]

/-- Global existence of a continuous solution on `[0, ∞)` to
`y u = b + ∫_0^u g(r + s, y s + w s) ds`. -/
theorem exists_continuous_ode_sol {g : ℝ → ℝ → ℝ} (hg_loc : IsLocallyLipschitzHalfPlane g)
    (hg_grow : HasLinearGrowth g) {w : ℝ≥0 → ℝ} (hw : Continuous w) (r : ℝ≥0) (b : ℝ) :
    ∃ y : ℝ≥0 → ℝ, Continuous y ∧
      ∀ u : ℝ≥0, y u = b +
        ∫ s in (0 : ℝ)..(u : ℝ), g ((r : ℝ) + s) (y (Real.toNNReal s) + w (Real.toNNReal s)) := by
  choose yN hyN_cont hyN_sol using fun N : ℕ ↦ ode_sol_on hg_loc hg_grow hw r (N : ℝ≥0) b
  have hyN0 : ∀ N : ℕ, yN N 0 = b := fun N ↦ by simpa using hyN_sol N 0 zero_le
  have hagree : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ u ≤ (N₁ : ℝ≥0), yN N₁ u = yN N₂ u :=
    fun {N₁ N₂} hle u hu ↦
    ode_unique_on hg_loc hw r (N₁ : ℝ≥0) (hyN_cont N₁)
      ((hyN_cont N₂).mono (Icc_subset_Icc_right (Nat.cast_le.mpr hle)))
      ((hyN0 N₁).trans (hyN0 N₂).symm)
      (fun v hv ↦ by rw [hyN0 N₁]; exact hyN_sol N₁ v hv)
      (fun v hv ↦ by rw [hyN0 N₂]; exact hyN_sol N₂ v (hv.trans (Nat.cast_le.mpr hle))) u hu
  let idx : ℝ≥0 → ℕ := fun u ↦ Nat.floor u + 1
  have hlt_idx : ∀ u : ℝ≥0, u < (idx u : ℝ≥0) := fun u ↦ by
    rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (u : ℝ)
  let y : ℝ≥0 → ℝ := fun u ↦ yN (idx u) u
  have hy_eq_of_lt : ∀ {N : ℕ} {u : ℝ≥0}, u < (N : ℝ≥0) → y u = yN N u := fun {N u} hu ↦
    hagree (Nat.succ_le_of_lt ((Nat.floor_lt u.2).mpr (by exact_mod_cast hu))) u (hlt_idx u).le
  refine ⟨y, continuous_iff_continuousAt.mpr fun u ↦ ?_, fun u ↦ ?_⟩
  · have hmem : Icc (0 : ℝ≥0) (idx u : ℝ≥0) ∈ 𝓝 u := by
      change Icc ⊥ (idx u : ℝ≥0) ∈ 𝓝 u; rw [Set.Icc_bot]; exact Iic_mem_nhds (hlt_idx u)
    exact ((hyN_cont (idx u)).continuousAt hmem).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds (hlt_idx u)) fun _ hv ↦ hy_eq_of_lt hv)
  · refine (hyN_sol (idx u) u (hlt_idx u).le).trans
      (congrArg (b + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
    rw [uIcc_of_le (NNReal.coe_nonneg u)] at hs
    rw [hy_eq_of_lt (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1]
                        exact hs.2.trans_lt (NNReal.coe_lt_coe.mpr (hlt_idx u)))]

end ContinuousPathODE

/-! ### 2. Pathwise Lamperti Flow `lampertiFlowY`, `lampertiJumpSol`, and Theorem 3.4 -/

section PathwiseLamperti

/-- Pathwise Lamperti flow `Y_{i,b,r}` (Eq. (3.4)). -/
noncomputable def lampertiFlowY (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → ℝ)
    (i : E) (b : ℝ) (r : ℝ≥0) : ℝ≥0 → ℝ :=
  @dite (ℝ≥0 → ℝ) (RegimeSDEAssump1 μ σ ∧ RegimeSDEAssump2 σ ∧ Continuous W)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_continuous_ode_sol
      (isLocallyLipschitzHalfPlane_lampertiDrift h.1 h.2.1 x₀ i)
      (hasLinearGrowth_lampertiDrift h.1 h.2.1 x₀ i)
      (w := fun s ↦ W (r + s) - W r)
      ((h.2.2.comp (continuous_const.add continuous_id)).sub continuous_const) r b))
    (fun _ _ ↦ b)

private lemma lampertiFlowY_spec (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) (r : ℝ≥0) :
    Continuous (lampertiFlowY μ σ x₀ W i b r) ∧
      ∀ t : ℝ≥0, lampertiFlowY μ σ x₀ W i b r t = b +
        ∫ u in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i ((r : ℝ) + u)
          (lampertiFlowY μ σ x₀ W i b r (Real.toNNReal u) + W (r + Real.toNNReal u) - W r) := by
  classical
  have hch := Classical.choose_spec (exists_continuous_ode_sol
    (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i)
    (hasLinearGrowth_lampertiDrift h₁ h₂ x₀ i)
    (w := fun s ↦ W (r + s) - W r)
    ((hW.comp (continuous_const.add continuous_id)).sub continuous_const) r b)
  have heq : lampertiFlowY μ σ x₀ W i b r = Classical.choose (exists_continuous_ode_sol
      (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i)
      (hasLinearGrowth_lampertiDrift h₁ h₂ x₀ i)
      (w := fun s ↦ W (r + s) - W r)
      ((hW.comp (continuous_const.add continuous_id)).sub continuous_const) r b) := by
    dsimp only [lampertiFlowY]; split_ifs with h
    · rfl
    · exact (h ⟨h₁, h₂, hW⟩).elim
  rw [heq]; exact ⟨hch.1, fun t ↦ by simpa only [add_sub_assoc] using hch.2 t⟩

theorem continuous_lampertiFlowY (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → ℝ)
    (i : E) (b : ℝ) (r : ℝ≥0) : Continuous (lampertiFlowY μ σ x₀ W i b r) := by
  classical
  by_cases h : RegimeSDEAssump1 μ σ ∧ RegimeSDEAssump2 σ ∧ Continuous W
  · exact (lampertiFlowY_spec h.1 h.2.1 x₀ h.2.2 i b r).1
  · dsimp only [lampertiFlowY]; rw [dite_eq_right fun h' ↦ (h h').elim]; exact continuous_const

/-- Integral equation (Eq. (3.4)) satisfied by `lampertiFlowY`. -/
theorem lampertiFlowY_eq_add_integral (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) (r t : ℝ≥0) :
    lampertiFlowY μ σ x₀ W i b r t = b +
      ∫ u in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i ((r : ℝ) + u)
        (lampertiFlowY μ σ x₀ W i b r (Real.toNNReal u) + W (r + Real.toNNReal u) - W r) :=
  (lampertiFlowY_spec h₁ h₂ x₀ hW i b r).2 t

theorem lampertiFlowY_zero (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) (r : ℝ≥0) :
    lampertiFlowY μ σ x₀ W i b r 0 = b := by
  rw [lampertiFlowY_eq_add_integral h₁ h₂ x₀ hW]; simp

/-- Uniqueness on `[0, T]` for `lampertiFlowY`. -/
theorem lampertiFlowY_unique_on (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) (r T : ℝ≥0) {Y : ℝ≥0 → ℝ}
    (hY_cont : ContinuousOn Y (Icc 0 T)) (hY0 : Y 0 = b)
    (hY_sol : ∀ t ≤ T, Y t = b + ∫ u in (0 : ℝ)..(t : ℝ),
      lampertiDrift μ σ x₀ i ((r : ℝ) + u) (Y (Real.toNNReal u) + W (r + Real.toNNReal u) - W r)) :
    ∀ t ≤ T, Y t = lampertiFlowY μ σ x₀ W i b r t :=
  ode_unique_on (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i)
    (w := fun s ↦ W (r + s) - W r)
    ((hW.comp (continuous_const.add continuous_id)).sub continuous_const) r T
    hY_cont (continuous_lampertiFlowY μ σ x₀ W i b r).continuousOn
    (hY0.trans (lampertiFlowY_zero h₁ h₂ x₀ hW i b r).symm)
    (fun t ht ↦ by rw [hY0]; simpa only [add_sub_assoc] using hY_sol t ht)
    (fun t _ ↦ by rw [lampertiFlowY_zero h₁ h₂ x₀ hW]; simpa only [add_sub_assoc] using
      lampertiFlowY_eq_add_integral h₁ h₂ x₀ hW i b r t)

/-- Global uniqueness on `[0, ∞)` for `lampertiFlowY`. -/
theorem lampertiFlowY_unique (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) (r : ℝ≥0) {Y : ℝ≥0 → ℝ}
    (hY_cont : Continuous Y) (hY0 : Y 0 = b)
    (hY_sol : ∀ t : ℝ≥0, Y t = b + ∫ u in (0 : ℝ)..(t : ℝ),
      lampertiDrift μ σ x₀ i ((r : ℝ) + u) (Y (Real.toNNReal u) + W (r + Real.toNNReal u) - W r)) :
    Y = lampertiFlowY μ σ x₀ W i b r :=
  funext fun t ↦ lampertiFlowY_unique_on h₁ h₂ x₀ hW i b r t hY_cont.continuousOn hY0
    (fun u _ ↦ hY_sol u) t le_rfl

private noncomputable def flowShift (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (W : ℝ≥0 → ℝ)
    (i : E) (b : ℝ) (r t : ℝ≥0) : ℝ :=
  lampertiFlowY μ σ x₀ W i b r (t - r) + W t - W r

private lemma continuous_flowShift (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) {W : ℝ≥0 → ℝ}
    (hW : Continuous W) (i : E) (b : ℝ) (r : ℝ≥0) : Continuous (flowShift μ σ x₀ W i b r) :=
  (((continuous_lampertiFlowY μ σ x₀ W i b r).comp (continuous_id.sub continuous_const)).add hW).sub
    continuous_const

/-- Recursive values of `S_{t_m}` at the jump epochs `t_m` (Eq. (3.6)). -/
noncomputable def lampertiJumpEpochVal (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (J : ℝ≥0 → E)
    (W : ℝ≥0 → ℝ) (T : ℝ≥0) : ℕ → ℝ
  | 0 => lampertiH σ x₀ (J 0) 0 x₀
  | m + 1 =>
    if hm : m < jumpCount J T then
      let t_prev := jumpEpoch J T ⟨m, Nat.lt_succ_of_lt hm⟩
      let t_curr := jumpEpoch J T ⟨m + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hm)⟩
      lampertiH σ x₀ (J t_curr) t_curr (lampertiHInv σ x₀ (J t_prev) t_curr
        (lampertiFlowY μ σ x₀ W (J t_prev) (lampertiJumpEpochVal μ σ x₀ J W T m) t_prev
          (t_curr - t_prev) + W t_curr - W t_prev))
    else 0

/-- Index of the most recent jump epoch `t_k ≤ t` on `[0, T]`. -/
noncomputable def jumpEpochIdx (J : ℝ≥0 → E) (T t : ℝ≥0) : Fin (jumpCount J T + 1) :=
  (Finset.univ.filter fun k : Fin (jumpCount J T + 1) ↦ jumpEpoch J T k ≤ t).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩

private lemma jumpEpoch_jumpEpochIdx_le (J : ℝ≥0 → E) (T t : ℝ≥0) :
    jumpEpoch J T (jumpEpochIdx J T t) ≤ t := by
  exact (Finset.mem_filter.mp (Finset.max'_mem
    (Finset.univ.filter fun k : Fin (jumpCount J T + 1) ↦ jumpEpoch J T k ≤ t) _)).2

private lemma le_jumpEpochIdx_of_le (J : ℝ≥0 → E) {T t : ℝ≥0}
    {k : Fin (jumpCount J T + 1)} (hk : jumpEpoch J T k ≤ t) : k ≤ jumpEpochIdx J T t := by
  exact Finset.le_max' (Finset.univ.filter fun j : Fin (jumpCount J T + 1) ↦ jumpEpoch J T j ≤ t)
    k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)

private lemma jumpEpochIdx_jumpEpoch {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) (T : ℝ≥0)
    (k : Fin (jumpCount J T + 1)) : jumpEpochIdx J T (jumpEpoch J T k) = k :=
  le_antisymm ((strictMono_jumpEpoch hJ).le_iff_le.mp (jumpEpoch_jumpEpochIdx_le J T _))
    (le_jumpEpochIdx_of_le J le_rfl)

/-- Recursive pathwise Lamperti solution `S_t` (Eqs. (3.5)–(3.6)). -/
noncomputable def lampertiJumpSol (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (J : ℝ≥0 → E)
    (W : ℝ≥0 → ℝ) (T t : ℝ≥0) : ℝ :=
  let k := jumpEpochIdx J T t; let t_k := jumpEpoch J T k
  lampertiFlowY μ σ x₀ W (J t_k) (lampertiJumpEpochVal μ σ x₀ J W T k.1) t_k (t - t_k) +
    W t - W t_k

theorem lampertiJumpSol_jumpEpoch (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) (k : Fin (jumpCount J T + 1)) :
    lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T k) = lampertiJumpEpochVal μ σ x₀ J W T k.1 := by
  dsimp only [lampertiJumpSol]
  rw [jumpEpochIdx_jumpEpoch hJ T k, tsub_self, lampertiFlowY_zero h₁ h₂ x₀ hW,
    add_sub_cancel_right]

theorem lampertiJumpSol_zero (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) : lampertiJumpSol μ σ x₀ J W T 0 = lampertiH σ x₀ (J 0) 0 x₀ := by
  have h := lampertiJumpSol_jumpEpoch h₁ h₂ x₀ hJ hW T 0
  rwa [jumpEpoch_zero] at h

/-- Inter-jump flow formula (Eq. (3.5)) on `[t_k, t_{k+1})`. -/
theorem lampertiJumpSol_eq_on_Ico (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) (k : Fin (jumpCount J T)) {t : ℝ≥0}
    (ht : t ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) :
    lampertiJumpSol μ σ x₀ J W T t =
      lampertiFlowY μ σ x₀ W (J (jumpEpoch J T k.castSucc))
        (lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T k.castSucc))
        (jumpEpoch J T k.castSucc) (t - jumpEpoch J T k.castSucc) +
      W t - W (jumpEpoch J T k.castSucc) := by
  have hidx : jumpEpochIdx J T t = k.castSucc :=
    le_antisymm (Nat.le_of_lt_succ ((strictMono_jumpEpoch hJ).lt_iff_lt.mp
      ((jumpEpoch_jumpEpochIdx_le J T t).trans_lt ht.2))) (le_jumpEpochIdx_of_le J ht.1)
  rw [lampertiJumpSol_jumpEpoch h₁ h₂ x₀ hJ hW T k.castSucc]
  dsimp only [lampertiJumpSol]; rw [hidx]

/-- Post-last-jump flow formula on `[t_{N_T}, ∞)`. -/
theorem lampertiJumpSol_eq_on_Ici_last (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) {t : ℝ≥0} (ht : jumpEpoch J T (Fin.last (jumpCount J T)) ≤ t) :
    lampertiJumpSol μ σ x₀ J W T t =
      lampertiFlowY μ σ x₀ W (J (jumpEpoch J T (Fin.last (jumpCount J T))))
        (lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T (Fin.last (jumpCount J T))))
        (jumpEpoch J T (Fin.last (jumpCount J T)))
        (t - jumpEpoch J T (Fin.last (jumpCount J T))) +
      W t - W (jumpEpoch J T (Fin.last (jumpCount J T))) := by
  have hidx : jumpEpochIdx J T t = Fin.last (jumpCount J T) :=
    le_antisymm (Fin.le_last _) (le_jumpEpochIdx_of_le J ht)
  rw [lampertiJumpSol_jumpEpoch h₁ h₂ x₀ hJ hW T (Fin.last (jumpCount J T))]
  dsimp only [lampertiJumpSol]; rw [hidx]

private lemma nhdsLT_neBot_of_pos {t : ℝ≥0} (ht : 0 < t) : (𝓝[<] t).NeBot := by
  let f : ℕ → ℝ≥0 := fun n ↦ ⟨(t : ℝ) * (1 - ((n : ℝ) + 2)⁻¹),
    mul_nonneg t.2 (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n])))⟩
  refine (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (l := atTop) (s := Iio t) f ?_
    (Filter.Eventually.of_forall fun n ↦ ?_)).neBot
  · have hf_coe : (fun n : ℕ ↦ (f n : ℝ)) = fun n : ℕ ↦ (t : ℝ) * (1 - ((n : ℝ) + 2)⁻¹) := rfl
    rw [← NNReal.tendsto_coe, hf_coe]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := (t : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  · rw [mem_Iio, ← NNReal.coe_lt_coe]; dsimp only [f]
    exact mul_lt_of_lt_one_right (NNReal.coe_pos.mpr ht) (sub_lt_self 1 (by positivity))

/-- Left limit of `lampertiJumpSol` at jump epoch `t_{k+1}`. -/
theorem tendsto_lampertiJumpSol_nhdsLT_jumpEpoch_succ (h₁ : RegimeSDEAssump1 μ σ)
    (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {W : ℝ≥0 → ℝ} (hW : Continuous W) (T : ℝ≥0) (k : Fin (jumpCount J T)) :
    Tendsto (lampertiJumpSol μ σ x₀ J W T) (𝓝[<] (jumpEpoch J T k.succ))
      (𝓝 (lampertiFlowY μ σ x₀ W (J (jumpEpoch J T k.castSucc))
        (lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T k.castSucc))
        (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ - jumpEpoch J T k.castSucc) +
        W (jumpEpoch J T k.succ) - W (jumpEpoch J T k.castSucc))) :=
  ((continuous_flowShift μ σ x₀ hW _ _ _).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ))
      fun _ ht ↦ (lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k ⟨ht.1.le, ht.2⟩).symm)

/-- Explicit value of `Function.leftLim (lampertiJumpSol ...) (jumpEpoch J T k.succ)`. -/
theorem leftLim_lampertiJumpSol_jumpEpoch_succ (h₁ : RegimeSDEAssump1 μ σ)
    (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {W : ℝ≥0 → ℝ} (hW : Continuous W) (T : ℝ≥0) (k : Fin (jumpCount J T)) :
    Function.leftLim (lampertiJumpSol μ σ x₀ J W T) (jumpEpoch J T k.succ) =
      lampertiFlowY μ σ x₀ W (J (jumpEpoch J T k.castSucc))
        (lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T k.castSucc))
        (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ - jumpEpoch J T k.castSucc) +
      W (jumpEpoch J T k.succ) - W (jumpEpoch J T k.castSucc) :=
  have := nhdsLT_neBot_of_pos (jumpEpoch_pos hJ (k := k))
  leftLim_eq_of_tendsto (tendsto_lampertiJumpSol_nhdsLT_jumpEpoch_succ h₁ h₂ x₀ hJ hW T k)

private lemma mem_Ico_or_Ici_jumpEpoch {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) (T t : ℝ≥0) :
    (∃ k : Fin (jumpCount J T), t ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) ∨
      jumpEpoch J T (Fin.last (jumpCount J T)) ≤ t := by
  by_cases ht : t ≤ T
  · exact (mem_Ico_or_Icc_jumpEpoch J ht).imp_right fun h ↦ h.1
  · exact Or.inr ((jumpEpoch_le hJ _).trans (not_le.mp ht).le)

/-- Theorem 3.4, part 1: `lampertiJumpSol` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_lampertiJumpSol (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) : IsCadlag (lampertiJumpSol μ σ x₀ J W T) := by
  let S := lampertiJumpSol μ σ x₀ J W T; refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rcases mem_Ico_or_Ici_jumpEpoch hJ T t with ⟨k, hk⟩ | hlast
    · exact (continuous_flowShift μ σ x₀ hW _ _ _).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hk.2) fun _ hs ↦
          lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k ⟨hk.1.trans hs.1.le, hs.2⟩)
        (lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k hk)
    · exact (continuous_flowShift μ σ x₀ hW _ _ _).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hs ↦
          lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hW T (hlast.trans (mem_Ioi.mp hs).le))
        (lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hW T hlast)
  · by_cases ht0 : t = 0
    · subst ht0; exact ⟨S 0, (by simp [nhdsWithin] : (𝓝[<] (0 : ℝ≥0)) = ⊥) ▸ tendsto_bot⟩
    · let M := Finset.univ.filter fun k : Fin (jumpCount J T + 1) ↦ jumpEpoch J T k < t
      let k := M.max' ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ 0, by simp [pos_iff_ne_zero.mpr ht0]⟩⟩
      have hk_lt : jumpEpoch J T k < t := (Finset.mem_filter.mp (Finset.max'_mem M _)).2
      refine ⟨flowShift μ σ x₀ W (J (jumpEpoch J T k)) (S (jumpEpoch J T k))
        (jumpEpoch J T k) t, ((continuous_flowShift μ σ x₀ hW _ _ _).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hk_lt] with s hs; symm
      by_cases hklast : k = Fin.last (jumpCount J T)
      · rw [hklast]; exact lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hW T (hklast ▸ hs.1.le)
      · let j : Fin (jumpCount J T) :=
          ⟨k.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) (fun h ↦ hklast (Fin.ext h))⟩
        have hj_not : j.succ ∉ M := fun hmem ↦
          not_lt_of_ge (Finset.le_max' M j.succ hmem) (Fin.castSucc_lt_succ (i := j))
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
        exact lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T j ⟨hs.1.le, hs.2.trans_le hj_not⟩

private lemma integral_flow_shift_eq (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) {a t : ℝ≥0} (hat : a ≤ t)
    {S : ℝ≥0 → ℝ} (hS : ∀ v ∈ Icc a t, S v = flowShift μ σ x₀ W i b a v) :
    flowShift μ σ x₀ W i b a t - b =
      (∫ u in (a : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i u (S (Real.toNNReal u))) + W t - W a := by
  dsimp only [flowShift] at hS ⊢
  rw [lampertiFlowY_eq_add_integral h₁ h₂ x₀ hW i b a (t - a), NNReal.coe_sub hat]
  have hshift := intervalIntegral.integral_comp_sub_right
    (f := fun u ↦ lampertiDrift μ σ x₀ i ((a : ℝ) + u)
      (lampertiFlowY μ σ x₀ W i b a (Real.toNNReal u) + W (a + Real.toNNReal u) - W a))
    (a := (a : ℝ)) (b := (t : ℝ)) (d := (a : ℝ))
  simp only [sub_self] at hshift
  have hcongr := intervalIntegral.integral_congr (a := (a : ℝ)) (b := (t : ℝ)) (μ := volume)
    (f := fun s ↦ lampertiDrift μ σ x₀ i ((a : ℝ) + (s - (a : ℝ)))
      (lampertiFlowY μ σ x₀ W i b a (Real.toNNReal (s - (a : ℝ))) +
        W (a + Real.toNNReal (s - (a : ℝ))) - W a))
    (g := fun u ↦ lampertiDrift μ σ x₀ i u (S (Real.toNNReal u))) fun s hs ↦ by
      dsimp only
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hat)] at hs; have hv := toNNReal_mapsTo_Icc hs
      have hsub : Real.toNNReal (s - (a : ℝ)) = Real.toNNReal s - a := by
        ext; rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.1), NNReal.coe_sub hv.1,
          Real.coe_toNNReal s (a.2.trans hs.1)]
      rw [add_sub_cancel, hsub, add_tsub_cancel_of_le hv.1, ← hS _ hv]
  linarith [hshift, hcongr]

/-- Theorem 3.4, part 2: inter-jump integral equation on `[t_k, t_{k+1})`. -/
theorem lampertiJumpSol_integral_on_Ico (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) (k : Fin (jumpCount J T)) {t : ℝ≥0}
    (ht : t ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) :
    lampertiJumpSol μ σ x₀ J W T t - lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T k.castSucc) =
      (∫ u in (jumpEpoch J T k.castSucc : ℝ)..(t : ℝ),
        lampertiDrift μ σ x₀ (J (jumpEpoch J T k.castSucc)) u
          (lampertiJumpSol μ σ x₀ J W T (Real.toNNReal u))) +
      W t - W (jumpEpoch J T k.castSucc) := by
  rw [lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k ht]
  exact integral_flow_shift_eq h₁ h₂ x₀ hW _ _ ht.1 fun v hv ↦
    lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k ⟨hv.1, hv.2.trans_lt ht.2⟩

/-- Theorem 3.4, part 3: jump size at `t_{k+1}` (Eq. (3.6)). -/
theorem lampertiJumpSol_jump (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) (k : Fin (jumpCount J T)) :
    lampertiJumpSol μ σ x₀ J W T (jumpEpoch J T k.succ) -
      Function.leftLim (lampertiJumpSol μ σ x₀ J W T) (jumpEpoch J T k.succ) =
      lampertiH σ x₀ (J (jumpEpoch J T k.succ)) (jumpEpoch J T k.succ)
        (lampertiHInv σ x₀ (jumpLeftLimit J (jumpEpoch J T k.succ)) (jumpEpoch J T k.succ)
          (Function.leftLim (lampertiJumpSol μ σ x₀ J W T) (jumpEpoch J T k.succ))) -
      Function.leftLim (lampertiJumpSol μ σ x₀ J W T) (jumpEpoch J T k.succ) := by
  rw [leftLim_lampertiJumpSol_jumpEpoch_succ h₁ h₂ x₀ hJ hW T k, hJ.jumpLeftLimit_jumpEpoch_succ k,
    lampertiJumpSol_jumpEpoch h₁ h₂ x₀ hJ hW T k.succ,
    lampertiJumpSol_jumpEpoch h₁ h₂ x₀ hJ hW T k.castSucc]
  have hcast : (⟨k.1, Nat.lt_succ_of_lt k.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc := Fin.ext rfl
  have hsucc : (⟨k.1 + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt k.2)⟩ :
      Fin (jumpCount J T + 1)) = k.succ := Fin.ext rfl
  simp only [Fin.val_succ, lampertiJumpEpochVal, k.2, ↓reduceDIte, hcast, hsucc, Fin.val_castSucc]

private lemma unique_flowShift_of_integral (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) {a b : ℝ≥0} (hab : a ≤ b)
    {S' : ℝ≥0 → ℝ} (hS'_cont : ContinuousOn S' (Icc a b))
    (hS'_int : ∀ t ∈ Icc a b, S' t - S' a =
      (∫ u in (a : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i u (S' (Real.toNNReal u))) + W t - W a) :
    ∀ t ∈ Icc a b, S' t = flowShift μ σ x₀ W i (S' a) a t := by
  let Y : ℝ≥0 → ℝ := fun s ↦ S' (a + s) - W (a + s) + W a
  have hmaps : MapsTo (fun s : ℝ≥0 ↦ a + s) (Icc 0 (b - a)) (Icc a b) := fun s hs ↦
    ⟨le_self_add, (add_le_add_right hs.2 a).trans_eq (add_tsub_cancel_of_le hab)⟩
  have hY_cont : ContinuousOn Y (Icc 0 (b - a)) :=
    ((hS'_cont.comp (continuous_const.add continuous_id).continuousOn hmaps).sub
      (hW.comp (continuous_const.add continuous_id)).continuousOn).add continuousOn_const
  have hY_eq := lampertiFlowY_unique_on h₁ h₂ x₀ hW i (S' a) a (b - a) hY_cont (by simp [Y])
    (fun s hs ↦ ?_)
  · intro t ht; have h := hY_eq (t - a) (tsub_le_tsub_right ht.2 a)
    dsimp only [Y, flowShift] at h ⊢; rw [add_tsub_cancel_of_le ht.1] at h; linarith
  · have hshift := intervalIntegral.integral_comp_add_right
      (f := fun u ↦ lampertiDrift μ σ x₀ i u (S' (Real.toNNReal u)))
      (a := (0 : ℝ)) (b := (s : ℝ)) (d := (a : ℝ))
    simp only [add_comm _ (a : ℝ), add_zero] at hshift
    have hcongr := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := (s : ℝ)) (μ := volume)
      (f := fun u ↦ lampertiDrift μ σ x₀ i ((a : ℝ) + u)
        (Y (Real.toNNReal u) + W (a + Real.toNNReal u) - W a))
      (g := fun u ↦ lampertiDrift μ σ x₀ i ((a : ℝ) + u) (S' (Real.toNNReal ((a : ℝ) + u))))
      fun u hu ↦ by
        dsimp only; rw [uIcc_of_le (NNReal.coe_nonneg s)] at hu
        have hu_eq : Real.toNNReal ((a : ℝ) + u) = a + Real.toNNReal u := by
          ext; rw [Real.coe_toNNReal ((a : ℝ) + u) (add_nonneg a.2 hu.1), NNReal.coe_add,
            Real.coe_toNNReal u hu.1]
        dsimp only [Y]; rw [hu_eq]; ring_nf
    have h1 := hS'_int (a + s) (hmaps ⟨zero_le, hs⟩); rw [NNReal.coe_add] at h1
    rw [hcongr, hshift]; dsimp only [Y]; linarith [h1]

/-- Theorem 3.4, part 4: uniqueness of the càdlàg pathwise solution on
`[0, T]`. -/
theorem lampertiJumpSol_unique (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {W : ℝ≥0 → ℝ} (hW : Continuous W)
    (T : ℝ≥0) {S' : ℝ≥0 → ℝ} (hS'_cad : IsCadlag S') (hS'0 : S' 0 = lampertiH σ x₀ (J 0) 0 x₀)
    (hS'_cont_Ico : ∀ k : Fin (jumpCount J T),
      ContinuousOn S' (Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)))
    (hS'_cont_last : ContinuousOn S' (Icc (jumpEpoch J T (Fin.last (jumpCount J T))) T))
    (hS'_int : ∀ (k : Fin (jumpCount J T)) {t : ℝ≥0},
      t ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ) →
      S' t - S' (jumpEpoch J T k.castSucc) =
        (∫ u in (jumpEpoch J T k.castSucc : ℝ)..(t : ℝ),
          lampertiDrift μ σ x₀ (J (jumpEpoch J T k.castSucc)) u (S' (Real.toNNReal u))) +
        W t - W (jumpEpoch J T k.castSucc))
    (hS'_last : ∀ {t : ℝ≥0}, t ∈ Icc (jumpEpoch J T (Fin.last (jumpCount J T))) T →
      S' t - S' (jumpEpoch J T (Fin.last (jumpCount J T))) =
        (∫ u in (jumpEpoch J T (Fin.last (jumpCount J T)) : ℝ)..(t : ℝ),
          lampertiDrift μ σ x₀ (J (jumpEpoch J T (Fin.last (jumpCount J T)))) u
            (S' (Real.toNNReal u))) +
        W t - W (jumpEpoch J T (Fin.last (jumpCount J T))))
    (hS'_jump : ∀ k : Fin (jumpCount J T),
      S' (jumpEpoch J T k.succ) - Function.leftLim S' (jumpEpoch J T k.succ) =
        lampertiH σ x₀ (J (jumpEpoch J T k.succ)) (jumpEpoch J T k.succ)
          (lampertiHInv σ x₀ (jumpLeftLimit J (jumpEpoch J T k.succ)) (jumpEpoch J T k.succ)
            (Function.leftLim S' (jumpEpoch J T k.succ))) -
        Function.leftLim S' (jumpEpoch J T k.succ)) :
    ∀ t ≤ T, S' t = lampertiJumpSol μ σ x₀ J W T t := by
  let S := lampertiJumpSol μ σ x₀ J W T
  have hepoch : ∀ (m : ℕ) (hm : m < jumpCount J T + 1),
      S' (jumpEpoch J T ⟨m, hm⟩) = S (jumpEpoch J T ⟨m, hm⟩) := by
    intro m; induction m with
    | zero => intro hm; dsimp only [S]
              rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero, hS'0,
                lampertiJumpSol_zero h₁ h₂ x₀ hJ hW T]
    | succ m ih =>
      intro hm; let k : Fin (jumpCount J T) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hcast : (⟨m, Nat.lt_succ_of_lt k.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc :=
        Fin.ext rfl
      have hih := ih (Nat.lt_succ_of_lt k.2); rw [hcast] at hih
      have h_Ico : ∀ t ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ),
          S' t = S t := fun t ht ↦ by
        dsimp only [S] at hih ⊢
        rw [unique_flowShift_of_integral h₁ h₂ x₀ hW (J (jumpEpoch J T k.castSucc)) ht.1
          ((hS'_cont_Ico k).mono (Icc_subset_Ico_right ht.2))
          (fun u hu ↦ hS'_int k ⟨hu.1, hu.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩,
          hih, lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k ht]; rfl
      have hll : Function.leftLim S' (jumpEpoch J T k.succ) =
          Function.leftLim S (jumpEpoch J T k.succ) := by
        have := nhdsLT_neBot_of_pos (jumpEpoch_pos hJ (k := k))
        dsimp only [S]
        rw [leftLim_lampertiJumpSol_jumpEpoch_succ h₁ h₂ x₀ hJ hW T k]
        exact tendsto_nhds_unique (hS'_cad.tendsto_nhdsLT_leftLim _)
          ((tendsto_lampertiJumpSol_nhdsLT_jumpEpoch_succ h₁ h₂ x₀ hJ hW T k).congr'
            (Filter.eventuallyEq_of_mem
              (Ioo_mem_nhdsLT (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ))
              fun _ hs ↦ (h_Ico _ ⟨hs.1.le, hs.2⟩).symm))
      have hj1 := hS'_jump k; have hj2 := lampertiJumpSol_jump h₁ h₂ x₀ hJ hW T k
      rw [hll] at hj1
      have hk_eq : (⟨m + 1, hm⟩ : Fin (jumpCount J T + 1)) = k.succ := Fin.ext rfl
      rw [hk_eq]; dsimp only [S] at *; linarith
  intro t ht; rcases mem_Ico_or_Icc_jumpEpoch J ht with ⟨k, hk⟩ | hlast
  · have he := hepoch k.1 k.castSucc.2
    have hcast : (⟨k.1, k.castSucc.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc := Fin.ext rfl
    rw [hcast] at he; dsimp only [S] at he ⊢
    rw [unique_flowShift_of_integral h₁ h₂ x₀ hW (J (jumpEpoch J T k.castSucc)) hk.1
      ((hS'_cont_Ico k).mono (Icc_subset_Ico_right hk.2))
      (fun u hu ↦ hS'_int k ⟨hu.1, hu.2.trans_lt hk.2⟩) t ⟨hk.1, le_rfl⟩,
      he, lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hW T k hk]; rfl
  · rw [unique_flowShift_of_integral h₁ h₂ x₀ hW
      (J (jumpEpoch J T (Fin.last (jumpCount J T)))) hlast.1
      (hS'_cont_last.mono (Icc_subset_Icc_right hlast.2))
      (fun u hu ↦ hS'_last ⟨hu.1, hu.2.trans hlast.2⟩) t ⟨hlast.1, le_rfl⟩,
      hepoch _ (Fin.last (jumpCount J T)).2,
      lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hW T hlast.1]; rfl

/-- Horizon consistency of `lampertiJumpSol` for `t ≤ T₁ ≤ T₂`. -/
theorem lampertiJumpSol_horizon_congr {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) (x₀ : ℝ) (W : ℝ≥0 → ℝ) {t : ℝ≥0} (ht : t ≤ T₁) :
    lampertiJumpSol μ σ x₀ J W T₁ t = lampertiJumpSol μ σ x₀ J W T₂ t := by
  have hval : ∀ (m : ℕ) (hm : m < jumpCount J T₁ + 1),
      lampertiJumpEpochVal μ σ x₀ J W T₁ m = lampertiJumpEpochVal μ σ x₀ J W T₂ m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hm1 : m < jumpCount J T₁ := Nat.lt_of_succ_lt_succ hm
      have hm2 : m < jumpCount J T₂ := lt_of_lt_of_le hm1 (hJ.jumpCount_mono hT)
      simp only [lampertiJumpEpochVal, hm1, hm2, ↓reduceDIte,
        hJ.jumpEpoch_eq_of_le hT ⟨m, Nat.lt_succ_of_lt hm1⟩,
        hJ.jumpEpoch_eq_of_le hT ⟨m + 1, hm⟩, ih (Nat.lt_succ_of_lt hm1)]
  have hidx : (jumpEpochIdx J T₂ t).1 = (jumpEpochIdx J T₁ t).1 := by
    let k₁ := jumpEpochIdx J T₁ t; let k₂ := jumpEpochIdx J T₂ t
    have hle1 : k₁.1 ≤ k₂.1 := Fin.le_iff_val_le_val.mp (le_jumpEpochIdx_of_le J
      ((hJ.jumpEpoch_eq_of_le hT k₁).trans_le (jumpEpoch_jumpEpochIdx_le J T₁ t)))
    have hle2 : k₂.1 ≤ k₁.1 := by
      by_contra hgt; push Not at hgt
      let j₂ : Fin (jumpCount J T₂) := ⟨k₁.1, Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ k₂.2)⟩
      have hj₂_le : jumpEpoch J T₂ j₂.succ ≤ t :=
        ((strictMono_jumpEpoch hJ).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))).trans
          (jumpEpoch_jumpEpochIdx_le J T₂ t)
      have hm := jumpEpoch_succ_mem hJ j₂
      obtain ⟨j₁, hj₁⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ (T := T₁)).mp
        ⟨hm.1, hj₂_le.trans ht, hm.2.2⟩
      have hval_eq : j₁.succ.1 = j₂.succ.1 := congrArg Fin.val
        ((strictMono_jumpEpoch hJ).injective ((hJ.jumpEpoch_eq_of_le hT j₁.succ).trans hj₁))
      have hj₁_le : j₁.1 + 1 ≤ k₁.1 := Fin.le_iff_val_le_val.mp
        (le_jumpEpochIdx_of_le J (hj₁.trans_le hj₂_le))
      simp [j₂] at hval_eq; omega
    exact le_antisymm hle2 hle1
  dsimp only [lampertiJumpSol]
  have hk_eq : jumpEpoch J T₂ (jumpEpochIdx J T₂ t) = jumpEpoch J T₁ (jumpEpochIdx J T₁ t) := by
    convert hJ.jumpEpoch_eq_of_le hT (jumpEpochIdx J T₁ t) using 2; exact Fin.ext hidx
  rw [hk_eq, hidx, hval _ (jumpEpochIdx J T₁ t).2]

private lemma integral_Ioc_real_eq_nnvolume_pw (h : ℝ → ℝ) (t : ℝ≥0) :
    ∫ r in Ioc (0 : ℝ) (t : ℝ), h r = ∫ s in Iic t, h (s : ℝ) ∂TauCeti.nnvolume := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : Ioc (⊥ : ℝ≥0) t = NNReal.toReal ⁻¹' Ioc (0 : ℝ) (t : ℝ) := by
    ext s; simp [NNReal.coe_pos]
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, hpre, ← he.setIntegral_map,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun _ hx ↦ (mem_Ioc.mp hx).1.le]

private lemma integrableOn_Iic_lampertiDrift_jumpPath
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {X : ℝ≥0 → ℝ} (hX : Continuous X) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦
      lampertiDrift μ σ x₀ (J s) (s : ℝ) (lampertiH σ x₀ (J s) (s : ℝ) (X s)))
      (Iic T) TauCeti.nnvolume := by
  let d (s : ℝ≥0) : ℝ :=
    lampertiDrift μ σ x₀ (J s) (s : ℝ) (lampertiH σ x₀ (J s) (s : ℝ) (X s))
  have h_cont_i (i : E) : Continuous
      (fun s : ℝ≥0 ↦ lampertiDrift μ σ x₀ i (s : ℝ) (lampertiH σ x₀ i (s : ℝ) (X s))) := by
    have hL : Continuous (fun s : ℝ≥0 ↦ lampertiH σ x₀ i (s : ℝ) (X s)) := by
      refine ((isC12_lampertiHExtended h₁ h₂ x₀ i).isC00.comp
        (NNReal.continuous_coe.prodMk hX)).congr fun s ↦ ?_
      exact lampertiHExtended_of_nonneg σ x₀ i s.2 (X s)
    have hc := (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i).continuousOn.comp_continuous
      (NNReal.continuous_coe.prodMk hL) fun s ↦ ⟨s.2, trivial⟩
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using hc
  have h_ico : ∀ k : Fin (jumpCount J T),
      IntegrableOn d (Ioc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) TauCeti.nnvolume := by
    intro k
    let i := J (jumpEpoch J T k.castSucc)
    have hint : IntegrableOn
        (fun s : ℝ≥0 ↦ lampertiDrift μ σ x₀ i (s : ℝ) (lampertiH σ x₀ i (s : ℝ) (X s)))
        (Ioc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) TauCeti.nnvolume :=
      (h_cont_i i).integrableOn_Ioc
    have hae : ∀ᵐ s ∂TauCeti.nnvolume,
        s ∈ Ioc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ) →
          d s = lampertiDrift μ σ x₀ i (s : ℝ) (lampertiH σ x₀ i (s : ℝ) (X s)) :=
      ((ae_iff.mpr (by simp)) :
        ∀ᵐ s ∂TauCeti.nnvolume, s ∉ ({jumpEpoch J T k.succ} : Set ℝ≥0)).mono
        fun s hne hs ↦ by
          dsimp only [d, i]
          rw [hJ.eq_on_Ico_jumpEpoch k ⟨hs.1.le, lt_of_le_of_ne hs.2 hne⟩]
    refine Integrable.congr hint ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact hae.mono fun _ h hm ↦ (h hm).symm
  have h_last : IntegrableOn d
      (Ioc (jumpEpoch J T (Fin.last (jumpCount J T))) T) TauCeti.nnvolume := by
    let i := J (jumpEpoch J T (Fin.last (jumpCount J T)))
    refine (h_cont_i i).integrableOn_Ioc.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    exact .of_forall fun s hs ↦ by
      dsimp only [d, i]
      rw [hJ.eq_on_Icc_last_jumpEpoch ⟨hs.1.le, hs.2⟩]
  have hp : ∀ (m : ℕ) (hm : m ≤ jumpCount J T),
      IntegrableOn d (Ioc 0 (jumpEpoch J T ⟨m, Nat.lt_succ_of_le hm⟩)) TauCeti.nnvolume := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hle : jumpEpoch J T ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ ≤
          jumpEpoch J T ⟨m + 1, Nat.lt_succ_of_le hm⟩ :=
        (strictMono_jumpEpoch hJ).monotone (Fin.castSucc_le_succ ⟨m, hm⟩)
      rw [← Ioc_union_Ioc_eq_Ioc zero_le hle]
      exact (ih (Nat.le_of_succ_le hm)).union (h_ico ⟨m, hm⟩)
  have hfull : IntegrableOn d (Ioc 0 T) TauCeti.nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le (jumpEpoch_le hJ (Fin.last (jumpCount J T)))]
    exact (hp (jumpCount J T) le_rfl).union h_last
  unfold IntegrableOn; rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; exact hfull

/-- **Pathwise Lamperti representation of a regime-switching SDE solution** (combining
Theorem 3.1, Remark 3.2, and Theorem 3.4): if `X` solves the regime-switching SDE (1.1) driven by
`(W, J)`, then `P`-almost surely for all `t ≤ T`, `X t ω = h^{-1}_{J_t(ω)}(t, S_t(ω))`, where `S` is
the recursive pathwise Lamperti solution `lampertiJumpSol`. -/
theorem ae_eq_lampertiHInv_lampertiJumpSol {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (hX : IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X J)
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω))
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω = lampertiHInv σ x₀ (J t ω) (t : ℝ)
        (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ W s ω) T t) := by
  have hL := lampertiTransform_sde h₁ h₂ x₀ hX hJ_ad hJ_path
  filter_upwards [hL, hX.1.ae_continuous_X, hX.1.ae_continuous_W, hX.2, hJ_path]
    with ω hLω hcX hcW hX0 hJω
  let Jω : ℝ≥0 → E := fun s ↦ J s ω
  let Wω : ℝ≥0 → ℝ := fun s ↦ W s ω
  let Xω : ℝ≥0 → ℝ := fun s ↦ X s ω
  let Lω : ℝ≥0 → ℝ := fun s ↦ lampertiH σ x₀ (Jω s) (s : ℝ) (Xω s)
  have hint_const : ∀ (i : E) {a t : ℝ≥0}, a ≤ t → t ≤ T → (∀ s ∈ Icc a t, Jω s = i) →
      Lω t - Lω a =
        (∫ u in (a : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i u (Lω (Real.toNNReal u))) +
        Wω t - Wω a := by
    intro i a t hat htT hJi
    have hLt := hLω t
    have hLa := hLω a
    have hjump_eq : jumpTimesFinset Jω t = jumpTimesFinset Jω a := by
      ext s
      rw [mem_jumpTimesFinset_iff hJω, mem_jumpTimesFinset_iff hJω]
      refine ⟨fun ⟨hs0, hst, hne⟩ ↦ ⟨hs0, ?_, hne⟩, fun ⟨hs0, hsa, hne⟩ ↦ ⟨hs0, hsa.trans hat, hne⟩⟩
      by_contra hgt; push Not at hgt
      rcases eq_or_lt_of_le hat with rfl | hat_lt
      · exact not_lt_of_ge hst hgt
      · have hll : jumpLeftLimit Jω s = i :=
          jumpLeftLimit_eq_of_const_on_Ioo hgt fun u hu ↦
            hJi u ⟨hu.1.le, hu.2.le.trans hst⟩
        exact hne (hll.trans (hJi s ⟨hgt.le, hst⟩).symm)
    let f (s : ℝ≥0) : ℝ :=
      lampertiDrift μ σ x₀ (Jω s) (s : ℝ) (lampertiH σ x₀ (Jω s) (s : ℝ) (Xω s))
    have hf_int := integrableOn_Iic_lampertiDrift_jumpPath h₁ h₂ x₀ hJω hcX T
    have hdisj_nn : Disjoint (Ioc 0 a) (Ioc a t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioc.mp h2).1
    have hsub_nn : (∫ s in Iic t, f s ∂TauCeti.nnvolume) - (∫ s in Iic a, f s ∂TauCeti.nnvolume) =
        ∫ s in Ioc a t, f s ∂TauCeti.nnvolume := by
      have hbot : (⊥ : ℝ≥0) = 0 := rfl
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, ← Set.Icc_bot,
        ← restrict_Ioc_eq_restrict_Icc, hbot, ← Ioc_union_Ioc_eq_Ioc zero_le hat,
        setIntegral_union hdisj_nn measurableSet_Ioc
          (hf_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr (hat.trans htT))))
          (hf_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr htT)))]
      ring
    let h_i (r : ℝ) : ℝ :=
      lampertiDrift μ σ x₀ i r (lampertiH σ x₀ i r (Xω r.toNNReal))
    have hh_cont : ContinuousOn h_i (Ici (0 : ℝ)) := by
      have hL_cont : ContinuousOn (fun r : ℝ ↦ lampertiH σ x₀ i r (Xω r.toNNReal))
          (Ici (0 : ℝ)) := by
        refine ((isC12_lampertiHExtended h₁ h₂ x₀ i).isC00.comp
          (continuous_id.prodMk (hcX.comp continuous_real_toNNReal))).continuousOn.congr
            fun r hr ↦ ?_
        exact (lampertiHExtended_of_nonneg σ x₀ i hr _).symm
      have hc := (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i).continuousOn.comp
        ((continuousOn_id (s := Ici (0 : ℝ))).prodMk hL_cont) fun _ hr ↦ ⟨hr, trivial⟩
      simpa only [h_i, Function.comp_def, Function.uncurry_apply_pair, id_eq] using hc
    have hhi_nn_cont : Continuous (fun s : ℝ≥0 ↦ h_i (s : ℝ)) :=
      hh_cont.comp_continuous NNReal.continuous_coe fun s ↦ s.2
    have hsub_hi : (∫ s in Iic t, h_i (s : ℝ) ∂TauCeti.nnvolume) -
        (∫ s in Iic a, h_i (s : ℝ) ∂TauCeti.nnvolume) =
        ∫ s in Ioc a t, h_i (s : ℝ) ∂TauCeti.nnvolume := by
      have hbot : (⊥ : ℝ≥0) = 0 := rfl
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc, ← Set.Icc_bot,
        ← restrict_Ioc_eq_restrict_Icc, hbot, ← Ioc_union_Ioc_eq_Ioc zero_le hat,
        setIntegral_union hdisj_nn measurableSet_Ioc
          hhi_nn_cont.integrableOn_Ioc hhi_nn_cont.integrableOn_Ioc]
      ring
    have hdisj_r : Disjoint (Ioc (0 : ℝ) (a : ℝ)) (Ioc (a : ℝ) (t : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioc.mp h2).1
    have hsub_real : (∫ r in Ioc (0 : ℝ) (t : ℝ), h_i r) -
        (∫ r in Ioc (0 : ℝ) (a : ℝ), h_i r) =
        ∫ r in Ioc (a : ℝ) (t : ℝ), h_i r := by
      rw [← Ioc_union_Ioc_eq_Ioc a.coe_nonneg (NNReal.coe_le_coe.mpr hat),
        setIntegral_union hdisj_r measurableSet_Ioc
          ((hh_cont.mono fun _ hx ↦ (mem_Icc.mp hx).1).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)
          ((hh_cont.mono fun _ hx ↦ a.coe_nonneg.trans (mem_Icc.mp hx).1).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self)]
      ring
    have hf_eq_hi : ∫ s in Ioc a t, f s ∂TauCeti.nnvolume =
        ∫ s in Ioc a t, h_i (s : ℝ) ∂TauCeti.nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        dsimp only [f, h_i]; rw [hJi s ⟨hs.1.le, hs.2⟩, Real.toNNReal_coe]
    have hint_eq : ∫ s in Ioc a t, f s ∂TauCeti.nnvolume =
        ∫ u in (a : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i u (Lω (Real.toNNReal u)) := by
      rw [hf_eq_hi, ← hsub_hi, ← integral_Ioc_real_eq_nnvolume_pw h_i t,
        ← integral_Ioc_real_eq_nnvolume_pw h_i a, hsub_real,
        ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hat)]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hat)] at hu
      have hu_mem : u.toNNReal ∈ Icc a t := toNNReal_mapsTo_Icc hu
      dsimp only [h_i, Lω]
      rw [hJi u.toNNReal hu_mem, Real.coe_toNNReal u (a.2.trans hu.1)]
    dsimp only [Lω] at hLt hLa ⊢
    rw [hLt, hLa, hjump_eq, ← hint_eq]
    dsimp only [f]; linarith [hsub_nn]
  have hL_eq : ∀ t ≤ T, Lω t = lampertiJumpSol μ σ x₀ Jω Wω T t :=
    lampertiJumpSol_unique h₁ h₂ x₀ hJω hcW T
      (isCadlag_lampertiTransform h₁ h₂ x₀ hJω hcX)
      (by simp [Lω, Xω, hX0, Jω])
      (continuousOn_lampertiTransform_Ico_jumpEpoch h₁ h₂ x₀ hJω hcX T)
      (continuousOn_lampertiTransform_Icc_last_jumpEpoch h₁ h₂ x₀ hJω hcX T)
      (fun k {t} ht ↦ hint_const (Jω (jumpEpoch Jω T k.castSucc)) ht.1
        (ht.2.le.trans (jumpEpoch_le hJω k.succ))
        fun s hs ↦ hJω.eq_on_Ico_jumpEpoch k ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun {t} ht ↦ hint_const (Jω (jumpEpoch Jω T (Fin.last (jumpCount Jω T)))) ht.1 ht.2
        fun s hs ↦ hJω.eq_on_Icc_last_jumpEpoch ⟨hs.1, hs.2.trans ht.2⟩)
      (fun k ↦ by
        have hid := lamperti_jump_identity h₁ h₂ x₀ hJω hcX (jumpEpoch_pos hJω (k := k))
        dsimp only [Lω, Jω, Xω]
        rw [leftLim_lampertiTransform h₁ h₂ x₀ hJω hcX (jumpEpoch_pos hJω (k := k))] at hid ⊢
        exact hid)
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  intro t ht
  have hcont_σ : Continuous (fun y ↦ σ (J t ω) (t : ℝ) y) :=
    (h₁.sigma_c11 (J t ω)).isC00HalfPlane.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨t.coe_nonneg, trivial⟩
  rw [← hL_eq t ht]
  exact (lampertiHInv_lampertiH hb t.coe_nonneg hcont_σ x₀ (X t ω)).symm

/-- **Pathwise uniqueness for the regime-switching SDE (1.1)** (Remark 3.2 + Theorem 3.4):
any two `IsRegimeSwitchingSDESol` solutions `X₁, X₂` driven by the same `(ℱ, W, P)` and càdlàg
jump process `J` starting from `x₀` are indistinguishable (`P`-a.s.
`∀ t : ℝ≥0, X₁ t ω = X₂ t ω`). -/
theorem regimeSwitchingSDE_pathwise_unique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {X₁ X₂ : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    [Countable E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (hX₁ : IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X₁ J)
    (hX₂ : IsRegimeSwitchingSDESol ℱ W P μ σ x₀ X₂ J)
    (hJ_ad : Adapted ℱ J)
    (hJ_path : ∀ᵐ ω ∂P, IsCadlagJumpPath (fun s ↦ J s ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X₁ t ω = X₂ t ω := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t ≤ (n : ℝ≥0),
      X₁ t ω = lampertiHInv σ x₀ (J t ω) (t : ℝ)
        (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ W s ω) (n : ℝ≥0) t) ∧
      X₂ t ω = lampertiHInv σ x₀ (J t ω) (t : ℝ)
        (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ W s ω) (n : ℝ≥0) t) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    filter_upwards [ae_eq_lampertiHInv_lampertiJumpSol h₁ h₂ x₀ hX₁ hJ_ad hJ_path (n : ℝ≥0),
      ae_eq_lampertiHInv_lampertiJumpSol h₁ h₂ x₀ hX₂ hJ_ad hJ_path (n : ℝ≥0)]
      with ω h1 h2 t ht
    exact ⟨h1 t ht, h2 t ht⟩
  filter_upwards [hall] with ω hω t
  have ht_le : t ≤ (⌈(t : ℝ)⌉₊ : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.le_ceil (t : ℝ)
  obtain ⟨h1, h2⟩ := hω ⌈(t : ℝ)⌉₊ t ht_le
  exact h1.trans h2.symm

end PathwiseLamperti


end Papers.arxiv_2101_03250
