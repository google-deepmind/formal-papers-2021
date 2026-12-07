module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_03250.LampertiSDE
public import Papers.arxiv_2101_03250.PathwiseConstruction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Wong--Zakai Approximations, Path Continuity, and Proposition 4.1

Pathwise Wong--Zakai approximation `wongZakaiApproxX` (`X^λ_t = h^{-1}_{J_t}(t, S^λ_t)`, Eq. (1.2)),
initial value and horizon consistency, path continuity on `[0, T]` via jump cancellation under
`h^{-1}_{J_t}`, and Proposition 4.1 (Eq. (4.1)) proving existence and uniqueness of continuous
solutions to the regime-switching Wong--Zakai ODE, formalizing Section 4.1 (lines 610--665) of
`On_Wong_Zakai_approximations_for_MMSDE.tex` (`arXiv:2101.03250v2`).

## Main declarations

* `wongZakaiApproxX`, `wongZakaiApproxX_def`, `wongZakaiApproxX_apply`: Wong--Zakai approximating
  process `X^λ_t = h^{-1}_{J_t}(t, S^λ_t)`.
* `wongZakaiApproxX_zero`, `lampertiH_wongZakaiApproxX`, `wongZakaiApproxX_horizon_congr`:
  initial value `X^λ_0 = x₀`, forward Lamperti identity `h_{J_t}(t, X^λ_t) = S^λ_t`, and horizon
  consistency for `t ≤ T₁ ≤ T₂`.
* `continuousOn_wongZakaiApproxX`: continuity of `t ↦ X^λ_t` on `[0, T]`.
* `wongZakaiDrift`, `wongZakaiApproxX_solves_ode`, `wongZakaiApproxX_unique`: Proposition 4.1
  (Eq. (4.1)) for `C¹` drivers.
* `IsWongZakaiSDESol`, `wongZakaiApproxX_isWongZakaiSDESol_of_hasDerivWithinAt`,
  `wongZakaiApproxX_unique_bv`: regime-switching Wong--Zakai equation (Eq. (1.2) / Eq. (4.1)),
  `C¹` producer, and uniqueness for continuous bounded-variation drivers.
* `smoothGridApprox`, `smoothGridApproxDeriv`, `continuous_smoothGridApprox`,
  `continuous_smoothGridApproxDeriv`, `hasDerivWithinAt_smoothGridApprox`,
  `abs_smoothGridApprox_sub_le`: explicit `C¹` cubic-Hermite grid interpolant on `[0, 1]`.

## Formalization notes

None.
-/

public section

open Filter Set Topology MeasureTheory
open scoped NNReal

namespace Papers.arxiv_2101_03250

/-! ### 1. Wong--Zakai Approximating Process `wongZakaiApproxX` (Eq. (1.2)) -/

section WongZakaiDefinition

private lemma continuous_sigma_snd_wz {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (i : E) {t : ℝ} (ht : 0 ≤ t) : Continuous (fun y ↦ σ i t y) :=
  (h₁.sigma_c11 i).isC00HalfPlane.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨ht, trivial⟩

/-- Section 4.1 Wong--Zakai approximating process
`X^λ_t = h^{-1}_{J_t}(t, S^λ_t)` (Eq. (1.2)). -/
noncomputable def wongZakaiApproxX {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (J : ℝ≥0 → E)
    (F_lam : ℝ≥0 → ℝ) (T t : ℝ≥0) : ℝ :=
  lampertiHInv σ x₀ (J t) t (lampertiJumpSol μ σ x₀ J F_lam T t)

theorem wongZakaiApproxX_def {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (J : ℝ≥0 → E)
    (F_lam : ℝ≥0 → ℝ) (T : ℝ≥0) :
    wongZakaiApproxX μ σ x₀ J F_lam T =
      fun t ↦ lampertiHInv σ x₀ (J t) t (lampertiJumpSol μ σ x₀ J F_lam T t) := by rfl

@[simp, grind =]
theorem wongZakaiApproxX_apply {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (J : ℝ≥0 → E)
    (F_lam : ℝ≥0 → ℝ) (T t : ℝ≥0) :
    wongZakaiApproxX μ σ x₀ J F_lam T t =
      lampertiHInv σ x₀ (J t) t (lampertiJumpSol μ σ x₀ J F_lam T t) := by rfl

/-- Initial value `X^λ_0 = x₀` (Eq. (4.1)). -/
theorem wongZakaiApproxX_zero {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam)
    (T : ℝ≥0) : wongZakaiApproxX μ σ x₀ J F_lam T 0 = x₀ := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  rw [wongZakaiApproxX_apply, lampertiJumpSol_zero h₁ h₂ x₀ hJ hF T, NNReal.coe_zero,
    lampertiHInv_lampertiH hb le_rfl (continuous_sigma_snd_wz h₁ (J 0) le_rfl) x₀ x₀]

/-- Forward Lamperti identity `h_{J_t}(t, X^λ_t) = S^λ_t` (Remark 3.2). -/
theorem lampertiH_wongZakaiApproxX {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) (J : ℝ≥0 → E) (F_lam : ℝ≥0 → ℝ) (T t : ℝ≥0) :
    lampertiH σ x₀ (J t) (t : ℝ) (wongZakaiApproxX μ σ x₀ J F_lam T t) =
      lampertiJumpSol μ σ x₀ J F_lam T t := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  rw [wongZakaiApproxX_apply,
    lampertiH_lampertiHInv hb t.coe_nonneg
      (continuous_sigma_snd_wz h₁ (J t) t.coe_nonneg) x₀]

/-- Horizon consistency of `wongZakaiApproxX` for `t ≤ T₁ ≤ T₂`. -/
theorem wongZakaiApproxX_horizon_congr {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (x₀ : ℝ) (F_lam : ℝ≥0 → ℝ) {t : ℝ≥0} (ht : t ≤ T₁) :
    wongZakaiApproxX μ σ x₀ J F_lam T₁ t = wongZakaiApproxX μ σ x₀ J F_lam T₂ t := by
  rw [wongZakaiApproxX_apply, wongZakaiApproxX_apply,
    lampertiJumpSol_horizon_congr hJ hT x₀ F_lam ht]

end WongZakaiDefinition

/-! ### 2. Path Continuity of `wongZakaiApproxX` on `[0, T]` -/

section PathContinuity

private noncomputable def wzFlowShift {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (F_lam : ℝ≥0 → ℝ) (i : E) (b : ℝ) (r t : ℝ≥0) : ℝ :=
  lampertiFlowY μ σ x₀ F_lam i b r (t - r) + F_lam t - F_lam r

private lemma continuous_wzFlowShift {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ)
    {F_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam) (i : E) (b : ℝ) (r : ℝ≥0) :
    Continuous (wzFlowShift μ σ x₀ F_lam i b r) :=
  (((continuous_lampertiFlowY μ σ x₀ F_lam i b r).comp
    (continuous_id.sub continuous_const)).add hF).sub continuous_const

private lemma continuous_lampertiHInv_comp_wz {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) (i : E) {Z : ℝ≥0 → ℝ} (hZ : Continuous Z) :
    Continuous (fun s : ℝ≥0 ↦ lampertiHInv σ x₀ i s (Z s)) :=
  (isLocallyLipschitzHalfPlane_lampertiHInv h₁ h₂ x₀ i).continuousOn.comp_continuous
    (NNReal.continuous_coe.prodMk hZ) fun s ↦ ⟨s.2, trivial⟩

private lemma lampertiJumpSol_jumpEpoch_succ_eq {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam)
    (T : ℝ≥0) (k : Fin (jumpCount J T)) :
    lampertiJumpSol μ σ x₀ J F_lam T (jumpEpoch J T k.succ) =
      lampertiH σ x₀ (J (jumpEpoch J T k.succ)) (jumpEpoch J T k.succ)
        (lampertiHInv σ x₀ (J (jumpEpoch J T k.castSucc)) (jumpEpoch J T k.succ)
          (wzFlowShift μ σ x₀ F_lam (J (jumpEpoch J T k.castSucc))
            (lampertiJumpSol μ σ x₀ J F_lam T (jumpEpoch J T k.castSucc))
            (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ))) := by
  have hj := sub_left_inj.mp (lampertiJumpSol_jump h₁ h₂ x₀ hJ hF T k)
  rw [hj, hJ.jumpLeftLimit_jumpEpoch_succ k,
    leftLim_lampertiJumpSol_jumpEpoch_succ h₁ h₂ x₀ hJ hF T k]
  rfl

/-- Continuity of `wongZakaiApproxX` on `[0, T]`: the jumps of `S^λ` across regime changes
cancel under `h^{-1}_{J_t}`. -/
theorem continuousOn_wongZakaiApproxX {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam)
    (T : ℝ≥0) : ContinuousOn (wongZakaiApproxX μ σ x₀ J F_lam T) (Icc 0 T) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  let S := lampertiJumpSol μ σ x₀ J F_lam T
  let X := wongZakaiApproxX μ σ x₀ J F_lam T
  have hX_Ico : ∀ (k : Fin (jumpCount J T)) {s : ℝ≥0},
      s ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ) →
      X s = lampertiHInv σ x₀ (J (jumpEpoch J T k.castSucc)) s
        (wzFlowShift μ σ x₀ F_lam (J (jumpEpoch J T k.castSucc))
          (S (jumpEpoch J T k.castSucc)) (jumpEpoch J T k.castSucc) s) := fun k s hs ↦ by
    dsimp only [X]
    rw [wongZakaiApproxX_apply, hJ.eq_on_Ico_jumpEpoch k hs,
      lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hF T k hs]; rfl
  let t_N := jumpEpoch J T (Fin.last (jumpCount J T))
  have hX_last : ∀ {s : ℝ≥0}, s ∈ Icc t_N T →
      X s = lampertiHInv σ x₀ (J t_N) s (wzFlowShift μ σ x₀ F_lam (J t_N) (S t_N) t_N s) :=
    fun {s} hs ↦ by
      dsimp only [X]
      rw [wongZakaiApproxX_apply, hJ.eq_on_Icc_last_jumpEpoch hs,
        lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hF T hs.1]; rfl
  have hR_Icc : ∀ {t : ℝ≥0}, t ∈ Icc 0 T → ContinuousWithinAt X (Icc 0 T ∩ Ici t) t := by
    intro t ht; rcases mem_Ico_or_Icc_jumpEpoch J ht.2 with ⟨k, hk⟩ | hlast
    · exact ((continuous_lampertiHInv_comp_wz h₁ h₂ x₀ (J (jumpEpoch J T k.castSucc))
        (continuous_wzFlowShift μ σ x₀ hF _ _ _)).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hk.2) fun _ hs ↦
          hX_Ico k ⟨hk.1.trans hs.1, hs.2⟩) (hX_Ico k hk)).mono fun _ hs ↦ hs.2
    · exact (continuous_lampertiHInv_comp_wz h₁ h₂ x₀ (J t_N)
        (continuous_wzFlowShift μ σ x₀ hF _ _ _)).continuousWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hs ↦
          hX_last ⟨hlast.1.trans hs.2, hs.1.2⟩) (hX_last hlast)
  have hL_pos : ∀ {t : ℝ≥0}, t ≤ T → 0 < t → Tendsto X (𝓝[<] t) (𝓝 (X t)) := by
    intro t htT ht0
    by_cases hex : ∃ k : Fin (jumpCount J T), t = jumpEpoch J T k.succ
    · obtain ⟨k, rfl⟩ := hex
      have hmatch : lampertiHInv σ x₀ (J (jumpEpoch J T k.castSucc)) (jumpEpoch J T k.succ)
          (wzFlowShift μ σ x₀ F_lam (J (jumpEpoch J T k.castSucc)) (S (jumpEpoch J T k.castSucc))
            (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) = X (jumpEpoch J T k.succ) := by
        dsimp only [X, S]
        rw [wongZakaiApproxX_apply, lampertiJumpSol_jumpEpoch_succ_eq h₁ h₂ x₀ hJ hF T k,
          lampertiHInv_lampertiH hb (jumpEpoch J T k.succ).coe_nonneg
            (continuous_sigma_snd_wz h₁ (J (jumpEpoch J T k.succ))
              (jumpEpoch J T k.succ).coe_nonneg) x₀]
      rw [← hmatch]
      exact ((continuous_lampertiHInv_comp_wz h₁ h₂ x₀ (J (jumpEpoch J T k.castSucc))
        (continuous_wzFlowShift μ σ x₀ hF _ _ _)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds).congr'
        (Filter.eventuallyEq_of_mem
          (Ioo_mem_nhdsLT (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ))
          fun _ hs ↦ (hX_Ico k ⟨hs.1.le, hs.2⟩).symm)
    · have hne : ∀ m : Fin (jumpCount J T + 1), jumpEpoch J T m ≠ t := fun m heq ↦ by
        rcases Fin.eq_zero_or_eq_succ m with h0 | ⟨j, hj⟩
        · exact ht0.ne' (heq.symm.trans ((congrArg (jumpEpoch J T) h0).trans (jumpEpoch_zero J T)))
        · exact hex ⟨j, heq.symm.trans (congrArg (jumpEpoch J T) hj)⟩
      rcases mem_Ico_or_Icc_jumpEpoch J htT with ⟨k, hk⟩ | hlast
      · exact ((continuous_lampertiHInv_comp_wz h₁ h₂ x₀ (J (jumpEpoch J T k.castSucc))
          (continuous_wzFlowShift μ σ x₀ hF _ _ _)).continuousAt.congr
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (lt_of_le_of_ne hk.1 (hne _)) hk.2)
            fun _ hs ↦ (hX_Ico k ⟨hs.1.le, hs.2⟩).symm)).tendsto.mono_left nhdsWithin_le_nhds
      · rw [hX_last hlast]
        exact ((continuous_lampertiHInv_comp_wz h₁ h₂ x₀ (J t_N)
          (continuous_wzFlowShift μ σ x₀ hF (J t_N) (S t_N) t_N)).continuousAt
            (x := t).tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT (lt_of_le_of_ne hlast.1 (hne _)))
            fun _ hs ↦ (hX_last ⟨hs.1.le, hs.2.le.trans htT⟩).symm)
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact (hR_Icc ht).mono fun s hs ↦ ⟨hs, hs.1⟩
  · have hunion : (Iio t) ∪ (Icc 0 T ∩ Ici t) ⊇ Icc 0 T := fun s hs ↦
      (lt_or_ge s t).imp_right fun hst ↦ ⟨hs, hst⟩
    exact (((hL_pos ht.2 ht0).sup (hR_Icc ht)).mono_left
      (by rw [← nhdsWithin_union]; exact nhdsWithin_mono _ hunion))

end PathContinuity

/-! ### 3. Proposition 4.1 (Eq. (4.1)) -/

section Proposition41

/-- Stratonovich-corrected drift `μ_i(t, x) - (1 / 2) σ_i(t, x) ∂₂ σ_i(t, x)`
(Eq. (1.2) / Eq. (4.1)). -/
noncomputable def wongZakaiDrift {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (i : E) (t x : ℝ) : ℝ :=
  μ i t x - (1 / 2) * σ i t x * partial2 (σ i) t x

theorem wongZakaiDrift_def {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (i : E) :
    wongZakaiDrift μ σ i = fun t x ↦ μ i t x - (1 / 2) * σ i t x * partial2 (σ i) t x := by rfl

@[simp, grind =]
theorem wongZakaiDrift_apply {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (i : E) (t x : ℝ) :
    wongZakaiDrift μ σ i t x = μ i t x - (1 / 2) * σ i t x * partial2 (σ i) t x := by rfl

/-- Joint half-plane continuity of `wongZakaiDrift` under `RegimeSDEAssump1`. -/
theorem isC00HalfPlane_wongZakaiDrift {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (i : E) : IsC00HalfPlane (wongZakaiDrift μ σ i) := by
  simpa only [wongZakaiDrift_def, mul_assoc] using h₁.mu_sub_half_sigma_partial2_c00 i

/-- Half-plane local Lipschitz property of `wongZakaiDrift` (Proposition 4.1 proof). -/
theorem isLocallyLipschitzHalfPlane_wongZakaiDrift {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (i : E) :
    IsLocallyLipschitzHalfPlane (wongZakaiDrift μ σ i) := by
  simpa only [wongZakaiDrift_def, mul_assoc] using h₁.mu_sub_half_sigma_partial2_locLip i

/-- Linear growth of `wongZakaiDrift` on `t ≥ 0` (Proposition 4.1 proof). -/
theorem hasLinearGrowth_wongZakaiDrift {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (i : E) : HasLinearGrowth (wongZakaiDrift μ σ i) := by
  simpa only [wongZakaiDrift_def, mul_assoc] using h₁.mu_sub_half_sigma_partial2_linearGrowth i

private lemma toNNReal_mapsTo_Icc_wz {a b : ℝ≥0} :
    MapsTo Real.toNNReal (Icc (a : ℝ) b) (Icc a b) := fun _ hs ↦
  ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (a.2.trans hs.1)]; exact hs.1,
   by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (a.2.trans hs.1)]; exact hs.2⟩

private lemma comp_toNNReal_cont_wz {f : ℝ≥0 → ℝ} {a b : ℝ≥0} (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s ↦ f (Real.toNNReal s)) (Icc (a : ℝ) b) :=
  hf.comp continuous_real_toNNReal.continuousOn toNNReal_mapsTo_Icc_wz

private lemma continuousOn_lampertiDrift_comp {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {Z : ℝ≥0 → ℝ} (hZ : Continuous Z) (a b : ℝ≥0) :
    ContinuousOn (fun r ↦ lampertiDrift μ σ x₀ i r (Z (Real.toNNReal r)))
      (Icc (a : ℝ) (b : ℝ)) := by
  have hc := (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i).continuousOn.comp
    ((continuousOn_id (s := Icc (a : ℝ) (b : ℝ))).prodMk
      (hZ.comp continuous_real_toNNReal).continuousOn)
    (fun _ hr ↦ ⟨a.2.trans hr.1, trivial⟩)
  simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using hc

private lemma mvt_uIcc_wz {f f' : ℝ → ℝ} (hf : ∀ r : ℝ, HasDerivAt f (f' r) r) {x y : ℝ}
    (hxy : x ≠ y) : ∃ ξ ∈ uIcc x y, f y - f x = f' ξ * (y - x) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · obtain ⟨ξ, hξ⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun r _ ↦ (hf r).continuousAt.continuousWithinAt) (fun r _ ↦ hf r)
    exact ⟨ξ, uIoc_subset_uIcc (uIoc_of_le hlt.le ▸ Ioo_subset_Ioc_self hξ.1),
      (div_eq_iff (sub_ne_zero.mpr hxy.symm)).mp hξ.2.symm⟩
  · obtain ⟨ξ, hξ⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun r _ ↦ (hf r).continuousAt.continuousWithinAt) (fun r _ ↦ hf r)
    refine ⟨ξ, uIcc_comm y x ▸ uIoc_subset_uIcc (uIoc_of_le hgt.le ▸ Ioo_subset_Ioc_self hξ.1), ?_⟩
    have hmv := (div_eq_iff (sub_ne_zero.mpr hxy)).mp hξ.2.symm; linarith

private lemma mvt_lampertiH_slope {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) {φ ψ : ℝ → ℝ}
    {τ t : ℝ} (hτ : 0 ≤ τ) (hτt : 0 ≤ τ + t)
    (hψτ : ψ τ = lampertiH σ x₀ i τ (φ τ))
    (hψτt : ψ (τ + t) = lampertiH σ x₀ i (τ + t) (φ (τ + t)))
    (ht0 : t ≠ 0) :
    ∃ ξ₁ ∈ uIcc τ (τ + t), ∃ ξ₂ ∈ uIcc (φ τ) (φ (τ + t)),
      t⁻¹ • (φ (τ + t) - φ τ) = σ i τ ξ₂ *
        ((t⁻¹ • (ψ (τ + t) - ψ τ)) - partial1 (lampertiHExtended σ x₀ i) ξ₁ (φ (τ + t))) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hd1 : ∀ r : ℝ, HasDerivAt (fun s ↦ lampertiHExtended σ x₀ i s (φ (τ + t)))
      (partial1 (lampertiHExtended σ x₀ i) r (φ (τ + t))) r := fun r ↦
    ((isC12_lampertiHExtended h₁ h₂ x₀ i).isC11.2.1 (φ (τ + t)) r).hasDerivAt
  obtain ⟨ξ₁, hξ₁_mem, h1⟩ := mvt_uIcc_wz hd1 (fun h : τ = τ + t ↦ ht0 (by linarith))
  rw [add_sub_cancel_left, lampertiHExtended_of_nonneg σ x₀ i hτt,
    lampertiHExtended_of_nonneg σ x₀ i hτ] at h1
  rcases eq_or_ne (φ (τ + t)) (φ τ) with hφeq | hφne
  · refine ⟨ξ₁, hξ₁_mem, φ τ, left_mem_uIcc, ?_⟩
    rw [hψτt, hψτ, ← hφeq, h1, hφeq, sub_self, smul_zero, smul_eq_mul]
    field_simp [ht0]; ring
  · obtain ⟨ξ₂, hξ₂_mem, h2⟩ := mvt_uIcc_wz
      (hasDerivAt_lampertiH_snd hb hτ (continuous_sigma_snd_wz h₁ i hτ) x₀) hφne.symm
    refine ⟨ξ₁, hξ₁_mem, ξ₂, hξ₂_mem, ?_⟩
    have hne := hb.sigma_ne_zero i hτ ξ₂
    have h2' : σ i τ ξ₂ * (lampertiH σ x₀ i τ (φ (τ + t)) - lampertiH σ x₀ i τ (φ τ)) =
        φ (τ + t) - φ τ := by rw [h2, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have h12 : lampertiH σ x₀ i (τ + t) (φ (τ + t)) - lampertiH σ x₀ i τ (φ τ) =
        partial1 (lampertiHExtended σ x₀ i) ξ₁ (φ (τ + t)) * t +
          (lampertiH σ x₀ i τ (φ (τ + t)) - lampertiH σ x₀ i τ (φ τ)) := by linarith [h1]
    rw [smul_eq_mul, smul_eq_mul, hψτt, hψτ]
    calc t⁻¹ * (φ (τ + t) - φ τ)
        = t⁻¹ * (σ i τ ξ₂ * (partial1 (lampertiHExtended σ x₀ i) ξ₁ (φ (τ + t)) * t +
            (lampertiH σ x₀ i τ (φ (τ + t)) - lampertiH σ x₀ i τ (φ τ)) -
            partial1 (lampertiHExtended σ x₀ i) ξ₁ (φ (τ + t)) * t)) := by
          rw [add_sub_cancel_left, h2']
      _ = σ i τ ξ₂ * (t⁻¹ * (lampertiH σ x₀ i (τ + t) (φ (τ + t)) -
            lampertiH σ x₀ i τ (φ τ)) -
            partial1 (lampertiHExtended σ x₀ i) ξ₁ (φ (τ + t))) := by
          rw [← h12]; field_simp [ht0]

private lemma hasDerivAt_lampertiHInv_comp {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {Z : ℝ≥0 → ℝ} (hZ_cont : Continuous Z) {τ dZ : ℝ} (hτ : 0 < τ)
    (hZ_deriv : HasDerivAt (fun r ↦ Z (Real.toNNReal r)) dZ τ) :
    HasDerivAt (fun r ↦ lampertiHInv σ x₀ i r (Z (Real.toNNReal r)))
      (σ i τ (lampertiHInv σ x₀ i τ (Z (Real.toNNReal τ))) *
        (dZ - partial1Within (lampertiH σ x₀ i) τ
          (lampertiHInv σ x₀ i τ (Z (Real.toNNReal τ))))) τ := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  let φ : ℝ → ℝ := fun r ↦ lampertiHInv σ x₀ i r (Z (Real.toNNReal r))
  let ψ : ℝ → ℝ := fun r ↦ Z (Real.toNNReal r)
  have hφ_cont : ContinuousOn φ (Ici (0 : ℝ)) :=
    (isLocallyLipschitzHalfPlane_lampertiHInv h₁ h₂ x₀ i).continuousOn.comp
      (continuousOn_id.prodMk (hZ_cont.comp continuous_real_toNNReal).continuousOn)
      fun _ hr ↦ ⟨hr, trivial⟩
  have hex : ∀ t : ℝ, ∃ p : ℝ × ℝ, 0 ≤ τ + t → t ≠ 0 →
      p.1 ∈ uIcc τ (τ + t) ∧ p.2 ∈ uIcc (φ τ) (φ (τ + t)) ∧
      t⁻¹ • (φ (τ + t) - φ τ) = σ i τ p.2 *
        ((t⁻¹ • (ψ (τ + t) - ψ τ)) -
          partial1 (lampertiHExtended σ x₀ i) p.1 (φ (τ + t))) := by
    intro t; by_cases ht : t = 0
    · exact ⟨⟨τ, φ τ⟩, fun _ h ↦ absurd ht h⟩
    · by_cases hnn : 0 ≤ τ + t
      · obtain ⟨ξ₁, h1, ξ₂, h2, h3⟩ := mvt_lampertiH_slope (φ := φ) (ψ := ψ) h₁ h₂ x₀ i
          hτ.le hnn
          (lampertiH_lampertiHInv hb hτ.le (continuous_sigma_snd_wz h₁ i hτ.le) x₀ _).symm
          (lampertiH_lampertiHInv hb hnn (continuous_sigma_snd_wz h₁ i hnn) x₀ _).symm ht
        exact ⟨⟨ξ₁, ξ₂⟩, fun _ _ ↦ ⟨h1, h2, h3⟩⟩
      · exact ⟨⟨τ, φ τ⟩, fun h _ ↦ absurd h hnn⟩
  choose p hp using hex
  have hsub : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (p t).1 ∈ uIcc τ (τ + t) ∧ (p t).2 ∈ uIcc (φ τ) (φ (τ + t)) ∧
      t⁻¹ • (φ (τ + t) - φ τ) = σ i τ (p t).2 *
        ((t⁻¹ • (ψ (τ + t) - ψ τ)) -
          partial1 (lampertiHExtended σ x₀ i) (p t).1 (φ (τ + t))) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr hτ))] with t ht hgt
    exact hp t (by linarith [mem_Ioi.mp hgt]) (mem_compl_singleton_iff.mp ht)
  have hadd : Tendsto (fun t : ℝ ↦ τ + t) (𝓝[≠] 0) (𝓝 τ) := by
    simpa only [id_eq, add_zero] using
      ((tendsto_const_nhds (x := τ)).add
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have hξ₁_lim : Tendsto (fun t : ℝ ↦ (p t).1) (𝓝[≠] 0) (𝓝 τ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [min_self] using (tendsto_const_nhds (x := τ)).min hadd)
      (by simpa only [max_self] using (tendsto_const_nhds (x := τ)).max hadd)
      (hsub.mono fun _ h ↦ h.1.1) (hsub.mono fun _ h ↦ h.1.2)
  have hφ_lim : Tendsto (fun t : ℝ ↦ φ (τ + t)) (𝓝[≠] 0) (𝓝 (φ τ)) :=
    ((hφ_cont.continuousAt (Ici_mem_nhds hτ)).tendsto.comp hadd).trans (by simp)
  have hξ₂_lim : Tendsto (fun t : ℝ ↦ (p t).2) (𝓝[≠] 0) (𝓝 (φ τ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [min_self] using (tendsto_const_nhds (x := φ τ)).min hφ_lim)
      (by simpa only [max_self] using (tendsto_const_nhds (x := φ τ)).max hφ_lim)
      (hsub.mono fun _ h ↦ h.2.1.1) (hsub.mono fun _ h ↦ h.2.1.2)
  have hp1_cont := (isC12_lampertiHExtended h₁ h₂ x₀ i).isC11.continuous_partial1.continuousAt
    (x := (τ, φ τ)).tendsto
  rw [nhds_prod_eq] at hp1_cont
  have hmain := (((continuous_sigma_snd_wz h₁ i hτ.le).continuousAt.tendsto.comp hξ₂_lim).mul
    ((hasDerivAt_iff_tendsto_slope_zero.mp hZ_deriv).sub
      (hp1_cont.comp (hξ₁_lim.prodMk hφ_lim))))
  rw [← partial1_lampertiHExtended_of_nonneg h₁ h₂ x₀ i hτ.le]
  rw [hasDerivAt_iff_tendsto_slope_zero]; exact hmain.congr' (hsub.mono fun _ h ↦ h.2.2.symm)

private lemma integral_wzFlowShift_eq {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {F_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam) (i : E) (b : ℝ) {a t : ℝ≥0} (hat : a ≤ t) :
    wzFlowShift μ σ x₀ F_lam i b a t - b =
      (∫ u in (a : ℝ)..(t : ℝ),
        lampertiDrift μ σ x₀ i u (wzFlowShift μ σ x₀ F_lam i b a (Real.toNNReal u))) +
      F_lam t - F_lam a := by
  dsimp only [wzFlowShift]
  rw [lampertiFlowY_eq_add_integral h₁ h₂ x₀ hF i b a (t - a), NNReal.coe_sub hat]
  have hshift := intervalIntegral.integral_comp_sub_right
    (f := fun u ↦ lampertiDrift μ σ x₀ i ((a : ℝ) + u)
      (lampertiFlowY μ σ x₀ F_lam i b a (Real.toNNReal u) + F_lam (a + Real.toNNReal u) - F_lam a))
    (a := (a : ℝ)) (b := (t : ℝ)) (d := (a : ℝ))
  simp only [sub_self] at hshift
  have hcongr := intervalIntegral.integral_congr (a := (a : ℝ)) (b := (t : ℝ)) (μ := volume)
    (f := fun s ↦ lampertiDrift μ σ x₀ i ((a : ℝ) + (s - (a : ℝ)))
      (lampertiFlowY μ σ x₀ F_lam i b a (Real.toNNReal (s - (a : ℝ))) +
        F_lam (a + Real.toNNReal (s - (a : ℝ))) - F_lam a))
    (g := fun u ↦ lampertiDrift μ σ x₀ i u
      (lampertiFlowY μ σ x₀ F_lam i b a (Real.toNNReal u - a) +
        F_lam (Real.toNNReal u) - F_lam a)) fun s hs ↦ by
      dsimp only
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hat)] at hs
      have hv := toNNReal_mapsTo_Icc_wz hs
      have hsub : Real.toNNReal (s - (a : ℝ)) = Real.toNNReal s - a := by
        ext; rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.1), NNReal.coe_sub hv.1,
          Real.coe_toNNReal s (a.2.trans hs.1)]
      rw [add_sub_cancel, hsub, add_tsub_cancel_of_le hv.1]
  linarith [hshift, hcongr]

private lemma wz_step_const {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {F_lam f_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam) (hf : Continuous f_lam)
    (hF_deriv : ∀ t : ℝ≥0,
      HasDerivWithinAt (fun s ↦ F_lam (Real.toNNReal s)) (f_lam t) (Ici 0) (t : ℝ))
    (i : E) {a b : ℝ≥0} (hab : a ≤ b) {S : ℝ≥0 → ℝ}
    (hS : ∀ s ∈ Icc a b, S s = wzFlowShift μ σ x₀ F_lam i (S a) a s) :
    lampertiHInv σ x₀ i b (S b) - lampertiHInv σ x₀ i a (S a) =
      ∫ s in (a : ℝ)..(b : ℝ),
        (wongZakaiDrift μ σ i s (lampertiHInv σ x₀ i s (S (Real.toNNReal s))) +
          σ i s (lampertiHInv σ x₀ i s (S (Real.toNNReal s))) * f_lam (Real.toNNReal s)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  obtain ⟨Z, hZ_eq⟩ : ∃ Z, Z = wzFlowShift μ σ x₀ F_lam i (S a) a := ⟨_, rfl⟩
  have hZ_cont : Continuous Z := hZ_eq ▸ continuous_wzFlowShift μ σ x₀ hF i (S a) a
  let φ : ℝ → ℝ := fun τ ↦ lampertiHInv σ x₀ i τ (Z (Real.toNNReal τ))
  have huIcc : uIcc (a : ℝ) (b : ℝ) = Icc (a : ℝ) (b : ℝ) := uIcc_of_le (NNReal.coe_le_coe.mpr hab)
  have hφ_cont : ContinuousOn φ (Icc (a : ℝ) (b : ℝ)) :=
    (isLocallyLipschitzHalfPlane_lampertiHInv h₁ h₂ x₀ i).continuousOn.comp
      (continuousOn_id.prodMk (hZ_cont.comp continuous_real_toNNReal).continuousOn)
      fun _ hr ↦ ⟨a.2.trans hr.1, trivial⟩
  have hc_int : ContinuousOn (fun τ ↦
      wongZakaiDrift μ σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) +
        σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) * f_lam (Real.toNNReal τ))
      (Icc (a : ℝ) (b : ℝ)) := by
    have hc1 := (isC00HalfPlane_wongZakaiDrift h₁ i).comp
      (continuousOn_id.prodMk hφ_cont) fun _ hr ↦ ⟨a.2.trans hr.1, trivial⟩
    have hc2 := (h₁.sigma_c11 i).isC00HalfPlane.comp
      (continuousOn_id.prodMk hφ_cont) fun _ hr ↦ ⟨a.2.trans hr.1, trivial⟩
    refine (hc1.add (hc2.mul (hf.comp continuous_real_toNNReal).continuousOn)).congr fun τ hτ ↦ ?_
    have hSτ : Z τ.toNNReal = S τ.toNNReal := by
      rw [hZ_eq, hS _ (toNNReal_mapsTo_Icc_wz hτ)]
    simp only [Function.comp_apply, Function.uncurry_apply_pair, Pi.add_apply, Pi.mul_apply,
      id_eq, φ, hSτ]
  have hd_on : ∀ τ ∈ Ioo (a : ℝ) (b : ℝ),
      HasDerivAt φ
        (wongZakaiDrift μ σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) +
          σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) * f_lam (Real.toNNReal τ)) τ := by
    intro τ hτ
    have htIcc : τ ∈ Icc (a : ℝ) (b : ℝ) := ⟨hτ.1.le, hτ.2.le⟩
    have hτ_nn : 0 ≤ τ := a.2.trans hτ.1.le
    have : Fact (τ ∈ Icc (a : ℝ) (b : ℝ)) := ⟨htIcc⟩
    have hD_cont := continuousOn_lampertiDrift_comp h₁ h₂ x₀ i hZ_cont a b
    have hi := ((intervalIntegral.integral_hasDerivWithinAt_right (a := (a : ℝ))
      (hD_cont.mono (uIcc_subset_Icc (left_mem_Icc.mpr (NNReal.coe_le_coe.mpr hab))
        htIcc)).intervalIntegrable
      (hD_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ)
      (hD_cont τ htIcc)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).const_add (S a)
    have hτ_pos : 0 < τ := lt_of_le_of_lt a.2 hτ.1
    have hd_F := hF_deriv (Real.toNNReal τ)
    rw [Real.coe_toNNReal τ hτ_nn] at hd_F
    have hf' := (hd_F.hasDerivAt (Ici_mem_nhds hτ_pos)).sub_const (F_lam a)
    have hZ_deriv : HasDerivAt (fun r ↦ Z (Real.toNNReal r))
        (lampertiDrift μ σ x₀ i τ (Z (Real.toNNReal τ)) + f_lam (Real.toNNReal τ)) τ :=
      (hi.add hf').congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr ↦ by
          have hint := integral_wzFlowShift_eq h₁ h₂ x₀ hF i (S a)
            (toNNReal_mapsTo_Icc_wz (a := a) (b := b) ⟨hr.1.le, hr.2.le⟩).1
          rw [Real.coe_toNNReal r (a.2.trans hr.1.le), ← hZ_eq] at hint
          change Z r.toNNReal = (S a + _) + (F_lam r.toNNReal - F_lam a)
          linarith)
    have hd := hasDerivAt_lampertiHInv_comp h₁ h₂ x₀ i hZ_cont hτ_pos hZ_deriv
    have hSτ : Z (Real.toNNReal τ) = S (Real.toNNReal τ) := by
      rw [hZ_eq, hS _ (toNNReal_mapsTo_Icc_wz htIcc)]
    rw [hSτ] at hd
    have hd_eq : σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) *
        (lampertiDrift μ σ x₀ i τ (S (Real.toNNReal τ)) + f_lam (Real.toNNReal τ) -
          partial1Within (lampertiH σ x₀ i) τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ)))) =
        wongZakaiDrift μ σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) +
          σ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) * f_lam (Real.toNNReal τ) := by
      have hZτ : S (Real.toNNReal τ) =
          lampertiH σ x₀ i τ (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ))) :=
        (lampertiH_lampertiHInv hb hτ_nn (continuous_sigma_snd_wz h₁ i hτ_nn) x₀ _).symm
      dsimp only [wongZakaiDrift]
      rw [hZτ, lampertiDrift_apply,
        lampertiHInv_lampertiH hb hτ_nn (continuous_sigma_snd_wz h₁ i hτ_nn) x₀]
      have hne := hb.sigma_ne_zero i hτ_nn (lampertiHInv σ x₀ i τ (S (Real.toNNReal τ)))
      generalize lampertiHInv σ x₀ i τ (S (Real.toNNReal τ)) = x at *
      generalize σ i τ x = s at hne ⊢; generalize μ i τ x = m
      generalize partial1Within (lampertiH σ x₀ i) τ x = p1; generalize partial2 (σ i) τ x = p2
      generalize f_lam (Real.toNNReal τ) = f; field_simp [hne]; ring
    exact hd_eq ▸ hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (NNReal.coe_lt_coe.mpr hlt)
    hd_on (huIcc.symm ▸ hc_int).intervalIntegrable
    (by rw [← nhdsWithin_Ioo_eq_nhdsGT (NNReal.coe_lt_coe.mpr hlt)]
        exact (hφ_cont (a : ℝ) (left_mem_Icc.mpr (NNReal.coe_le_coe.mpr hab))).mono
          Ioo_subset_Icc_self)
    (by rw [← nhdsWithin_Ioo_eq_nhdsLT (NNReal.coe_lt_coe.mpr hlt)]
        exact (hφ_cont (b : ℝ) (right_mem_Icc.mpr (NNReal.coe_le_coe.mpr hab))).mono
          Ioo_subset_Icc_self)
  have hφa : φ (a : ℝ) = lampertiHInv σ x₀ i a (S a) := by
    change lampertiHInv σ x₀ i (a : ℝ) (Z (Real.toNNReal (a : ℝ))) = _
    rw [Real.toNNReal_coe, hZ_eq, ← hS a ⟨le_rfl, hab⟩]
  have hφb : φ (b : ℝ) = lampertiHInv σ x₀ i b (S b) := by
    change lampertiHInv σ x₀ i (b : ℝ) (Z (Real.toNNReal (b : ℝ))) = _
    rw [Real.toNNReal_coe, hZ_eq, ← hS b ⟨hab, le_rfl⟩]
  rw [hφa, hφb] at hftc; exact hftc.symm

private lemma ae_toNNReal_mem_Ico_wz {a t b : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b) :
    ∀ᵐ s : ℝ, s ∈ uIoc (a : ℝ) (t : ℝ) → Real.toNNReal s ∈ Ico a b := by
  have hae : ∀ᵐ s : ℝ, s ≠ (b : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hae] with s hne hs
  rw [uIoc_of_le (NNReal.coe_le_coe.mpr hat)] at hs
  refine ⟨(toNNReal_mapsTo_Icc_wz (a := a) (b := b)
    ⟨hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr htb)⟩).1, ?_⟩
  rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (a.2.trans hs.1.le)]
  exact lt_of_le_of_ne (hs.2.trans (NNReal.coe_le_coe.mpr htb)) hne

private lemma intervalIntegrable_piecewise_jumpPath {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) (T : ℝ≥0) (f : E → ℝ → ℝ)
    (hf_cont : ∀ i : E, ContinuousOn (f i) (Icc (0 : ℝ) (T : ℝ))) {a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) :
    IntervalIntegrable (fun s : ℝ ↦ f (J (Real.toNNReal s)) s) volume (a : ℝ) (b : ℝ) := by
  have hconst : ∀ (i : E) {u v : ℝ≥0}, u ≤ v → v ≤ T → (∀ z ∈ Ico u v, J z = i) →
      IntervalIntegrable (fun s : ℝ ↦ f (J (Real.toNNReal s)) s) volume (u : ℝ) (v : ℝ) := by
    intro i u v huv hvT hJi
    have hc := (hf_cont i).mono (Icc_subset_Icc u.2 (NNReal.coe_le_coe.mpr hvT))
    refine ((uIcc_of_le (NNReal.coe_le_coe.mpr huv)).symm ▸ hc).intervalIntegrable.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_toNNReal_mem_Ico_wz huv le_rfl),
      ae_restrict_mem measurableSet_uIoc] with s hs hm
    rw [hJi _ (hs hm)]
  have hind : ∀ (m : ℕ) (hm : m < jumpCount J T + 1),
      IntervalIntegrable (fun s : ℝ ↦ f (J (Real.toNNReal s)) s)
        volume 0 (jumpEpoch J T ⟨m, hm⟩ : ℝ) := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]
              exact IntervalIntegrable.refl
    | succ m ih =>
      intro hm; let k : Fin (jumpCount J T) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hk_eq : (⟨m + 1, hm⟩ : Fin (jumpCount J T + 1)) = k.succ := Fin.ext rfl
      have hcast : (⟨m, Nat.lt_succ_of_lt k.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc :=
        Fin.ext rfl
      rw [hk_eq]
      have hprev := ih (Nat.lt_succ_of_lt k.2); rw [hcast] at hprev
      exact hprev.trans (hconst (J (jumpEpoch J T k.castSucc))
        (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le (jumpEpoch_le hJ k.succ)
        (fun z hz ↦ hJ.eq_on_Ico_jumpEpoch k hz))
  have h0T := (hind _ (Fin.last (jumpCount J T)).2).trans
    (hconst (J (jumpEpoch J T (Fin.last (jumpCount J T))))
      (jumpEpoch_le hJ (Fin.last (jumpCount J T))) le_rfl
      (fun z hz ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hz.1, hz.2.le⟩))
  refine h0T.mono_set ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.mpr hab), uIcc_of_le (NNReal.coe_nonneg T)]
  exact Icc_subset_Icc a.2 (NNReal.coe_le_coe.mpr hbT)

/-- **Proposition 4.1, existence**: `wongZakaiApproxX` solves the
regime-switching Wong--Zakai integral equation (Eq. (4.1)) on `[0, T]`. -/
theorem wongZakaiApproxX_solves_ode {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam f_lam : ℝ≥0 → ℝ}
    (hF : Continuous F_lam) (hf : Continuous f_lam)
    (hF_deriv : ∀ t : ℝ≥0,
      HasDerivWithinAt (fun s : ℝ ↦ F_lam (Real.toNNReal s)) (f_lam t) (Ici 0) (t : ℝ))
    (T : ℝ≥0) :
    ∀ t ≤ T, wongZakaiApproxX μ σ x₀ J F_lam T t = x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ),
        (wongZakaiDrift μ σ (J (Real.toNNReal s)) s
            (wongZakaiApproxX μ σ x₀ J F_lam T (Real.toNNReal s)) +
          σ (J (Real.toNNReal s)) s
            (wongZakaiApproxX μ σ x₀ J F_lam T (Real.toNNReal s)) * f_lam (Real.toNNReal s)) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  let X := wongZakaiApproxX μ σ x₀ J F_lam T
  let S := lampertiJumpSol μ σ x₀ J F_lam T
  let G : ℝ → ℝ := fun s ↦
    wongZakaiDrift μ σ (J (Real.toNNReal s)) s (X (Real.toNNReal s)) +
      σ (J (Real.toNNReal s)) s (X (Real.toNNReal s)) * f_lam (Real.toNNReal s)
  have hX_cont := continuousOn_wongZakaiApproxX h₁ h₂ x₀ hJ hF T
  have hstep_const : ∀ (i : E) {a b : ℝ≥0} (S' : ℝ≥0 → ℝ), a ≤ b →
      (∀ u ∈ Ico a b, J u = i) → (∀ u ∈ Ico a b, X u = lampertiHInv σ x₀ i u (S' u)) →
      X b = lampertiHInv σ x₀ i b (S' b) →
      (∀ u ∈ Icc a b, S' u = wzFlowShift μ σ x₀ F_lam i (S' a) a u) →
      X b - X a = ∫ s in (a : ℝ)..(b : ℝ), G s := by
    intro i a b S' hab hJi hX_Ico hXb hS'
    have hst := wz_step_const h₁ h₂ x₀ hF hf hF_deriv i hab hS'
    have hXa : X a = lampertiHInv σ x₀ i a (S' a) :=
      hab.eq_or_lt.elim (fun h ↦ h ▸ hXb) (fun h ↦ hX_Ico a ⟨le_rfl, h⟩)
    rw [← hXb, ← hXa] at hst
    have hcG := intervalIntegral.integral_congr_ae (μ := volume) (a := (a : ℝ)) (b := (b : ℝ))
      (f := G) (g := fun s ↦ wongZakaiDrift μ σ i s (lampertiHInv σ x₀ i s (S' (Real.toNNReal s))) +
        σ i s (lampertiHInv σ x₀ i s (S' (Real.toNNReal s))) * f_lam (Real.toNNReal s)) <| by
        filter_upwards [ae_toNNReal_mem_Ico_wz hab le_rfl] with s hs hm
        have hs_mem := (uIoc_of_le (NNReal.coe_le_coe.mpr hab)) ▸ hm
        dsimp only [G]
        rw [hJi _ (hs hm), hX_Ico _ (hs hm), Real.coe_toNNReal s (a.2.trans hs_mem.1.le)]
    rw [← hcG] at hst; exact hst
  have hstep_Ico : ∀ (k : Fin (jumpCount J T)) {t : ℝ≥0},
      t ∈ Icc (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ) →
      X t - X (jumpEpoch J T k.castSucc) =
        ∫ s in (jumpEpoch J T k.castSucc : ℝ)..(t : ℝ), G s := by
    intro k t ht
    let i := J (jumpEpoch J T k.castSucc)
    let S' := wzFlowShift μ σ x₀ F_lam i (S (jumpEpoch J T k.castSucc)) (jumpEpoch J T k.castSucc)
    refine hstep_const i S' ht.1 (fun u hu ↦ hJ.eq_on_Ico_jumpEpoch k ⟨hu.1, hu.2.trans_le ht.2⟩)
      (fun u hu ↦ by dsimp only [X]; rw [wongZakaiApproxX_apply,
        hJ.eq_on_Ico_jumpEpoch k ⟨hu.1, hu.2.trans_le ht.2⟩,
        lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hF T k ⟨hu.1, hu.2.trans_le ht.2⟩]; rfl) ?_
      (fun u _ ↦ by dsimp only [S', wzFlowShift]; rw [tsub_self, lampertiFlowY_zero h₁ h₂ x₀ hF,
        add_sub_cancel_right])
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · dsimp only [X, S, S', i]
      rw [wongZakaiApproxX_apply, lampertiJumpSol_jumpEpoch_succ_eq h₁ h₂ x₀ hJ hF T k,
        lampertiHInv_lampertiH hb (jumpEpoch J T k.succ).coe_nonneg
          (continuous_sigma_snd_wz h₁ (J (jumpEpoch J T k.succ))
            (jumpEpoch J T k.succ).coe_nonneg) x₀]
    · dsimp only [X]; rw [wongZakaiApproxX_apply, hJ.eq_on_Ico_jumpEpoch k ⟨ht.1, hlt⟩,
        lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hF T k ⟨ht.1, hlt⟩]; rfl
  have hadj : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      (∫ s in (0 : ℝ)..(u : ℝ), G s) + (∫ s in (u : ℝ)..(v : ℝ), G s) =
        ∫ s in (0 : ℝ)..(v : ℝ), G s := by
    intro u v huv hvT
    have hcont : ∀ i : E, ContinuousOn (fun s ↦
        wongZakaiDrift μ σ i s (X (Real.toNNReal s)) +
          σ i s (X (Real.toNNReal s)) * f_lam (Real.toNNReal s)) (Icc (0 : ℝ) (T : ℝ)) := by
      intro i
      have hc1 := (isC00HalfPlane_wongZakaiDrift h₁ i).comp
        (continuousOn_id.prodMk (comp_toNNReal_cont_wz hX_cont))
        fun _ hr ↦ ⟨hr.1, trivial⟩
      have hc2 := (h₁.sigma_c11 i).isC00HalfPlane.comp
        (continuousOn_id.prodMk (comp_toNNReal_cont_wz hX_cont))
        fun _ hr ↦ ⟨hr.1, trivial⟩
      exact hc1.add (hc2.mul (hf.comp continuous_real_toNNReal).continuousOn)
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_piecewise_jumpPath hJ T _ hcont zero_le (huv.trans hvT))
      (intervalIntegrable_piecewise_jumpPath hJ T _ hcont huv hvT)
  have hepoch : ∀ (m : ℕ) (hm : m < jumpCount J T + 1),
      X (jumpEpoch J T ⟨m, hm⟩) = x₀ + ∫ s in (0 : ℝ)..(jumpEpoch J T ⟨m, hm⟩ : ℝ), G s := by
    intro m; induction m with
    | zero => intro hm; rw [show (⟨0, hm⟩ : Fin _) = 0 from rfl, jumpEpoch_zero]; dsimp only [X]
              rw [wongZakaiApproxX_zero h₁ h₂ x₀ hJ hF T]; simp
    | succ m ih =>
      intro hm; let k : Fin (jumpCount J T) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hk_eq : (⟨m + 1, hm⟩ : Fin (jumpCount J T + 1)) = k.succ := Fin.ext rfl; rw [hk_eq]
      have hcast : (⟨m, Nat.lt_succ_of_lt k.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc :=
        Fin.ext rfl
      have hs := hstep_Ico k ⟨(strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le, le_rfl⟩
      have hih := ih (Nat.lt_succ_of_lt k.2); rw [hcast] at hih
      have ha := hadj (strictMono_jumpEpoch hJ Fin.castSucc_lt_succ).le (jumpEpoch_le hJ k.succ)
      dsimp only [X, G] at hs hih ha ⊢; linarith
  intro t ht; rcases mem_Ico_or_Icc_jumpEpoch J ht with ⟨k, hk⟩ | hlast
  · have hs := hstep_Ico k ⟨hk.1, hk.2.le⟩; have he := hepoch k.1 k.castSucc.2
    have hcast : (⟨k.1, k.castSucc.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc := Fin.ext rfl
    rw [hcast] at he; have ha := hadj hk.1 ht
    dsimp only [X, G] at hs he ha ⊢; linarith
  · have hs := hstep_const (J (jumpEpoch J T (Fin.last (jumpCount J T)))) S hlast.1
      (fun u hu ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hu.1, hu.2.le.trans ht⟩)
      (fun u hu ↦ by dsimp only [X]; rw [wongZakaiApproxX_apply,
        hJ.eq_on_Icc_last_jumpEpoch ⟨hu.1, hu.2.le.trans ht⟩])
      (by dsimp only [X]; rw [wongZakaiApproxX_apply, hJ.eq_on_Icc_last_jumpEpoch hlast])
      (fun u hu ↦ lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hF T hu.1)
    have he := hepoch _ (Fin.last (jumpCount J T)).2; have ha := hadj hlast.1 ht
    dsimp only [X, G] at hs he ha ⊢; linarith

private lemma jumpTimesFinset_eq_of_no_jump {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {a t : ℝ≥0} (hat : a ≤ t)
    (hno : ∀ s ∈ Ioc a t, jumpLeftLimit J s = J s) :
    jumpTimesFinset J t = jumpTimesFinset J a := by
  ext s
  rw [mem_jumpTimesFinset_iff hJ, mem_jumpTimesFinset_iff hJ,
    mem_jumpTimesSet_iff, mem_jumpTimesSet_iff]
  refine ⟨fun hs ↦ ⟨hs.1, ?_, hs.2.2⟩, fun hs ↦ ⟨hs.1, hs.2.1.trans hat, hs.2.2⟩⟩
  by_contra hgt; push Not at hgt
  exact hs.2.2 (hno s ⟨hgt, hs.2.1⟩)

private lemma jumpTimesFinset_eq_Ico {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T t : ℝ≥0} (k : Fin (jumpCount J T))
    (ht : t ∈ Ico (jumpEpoch J T k.castSucc) (jumpEpoch J T k.succ)) :
    jumpTimesFinset J t = jumpTimesFinset J (jumpEpoch J T k.castSucc) :=
  jumpTimesFinset_eq_of_no_jump hJ ht.1 fun s hs ↦ by
    by_contra hne
    obtain ⟨j, rfl⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp
      ⟨lt_of_le_of_lt zero_le hs.1, (hs.2.trans_lt ht.2).le.trans (jumpEpoch_le hJ k.succ), hne⟩
    have h1 := (strictMono_jumpEpoch hJ).lt_iff_lt.mp hs.1
    have h2 := (strictMono_jumpEpoch hJ).lt_iff_lt.mp (hs.2.trans_lt ht.2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega

private lemma jumpTimesFinset_eq_last {E : Type*} {J : ℝ≥0 → E}
    (hJ : IsCadlagJumpPath J) {T t : ℝ≥0}
    (ht : t ∈ Icc (jumpEpoch J T (Fin.last (jumpCount J T))) T) :
    jumpTimesFinset J t = jumpTimesFinset J (jumpEpoch J T (Fin.last (jumpCount J T))) :=
  jumpTimesFinset_eq_of_no_jump hJ ht.1 fun s hs ↦ by
    by_contra hne
    obtain ⟨j, rfl⟩ := (mem_jumpTimesSet_iff_exists_jumpEpoch hJ).mp
      ⟨lt_of_le_of_lt zero_le hs.1, hs.2.trans ht.2, hne⟩
    exact not_le_of_gt ((strictMono_jumpEpoch hJ).lt_iff_lt.mp hs.1) (Fin.le_last j.succ)

/-- **Proposition 4.1, uniqueness**: any continuous path `X'` solving
the Wong--Zakai integral equation (Eq. (4.1)) on `[0, T]` agrees with
`wongZakaiApproxX` on `[0, T]`. -/
theorem wongZakaiApproxX_unique {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam f_lam : ℝ≥0 → ℝ}
    (hF : Continuous F_lam) (hf : Continuous f_lam)
    (hF_deriv : ∀ t : ℝ≥0,
      HasDerivWithinAt (fun s : ℝ ↦ F_lam (Real.toNNReal s)) (f_lam t) (Ici 0) (t : ℝ))
    (T : ℝ≥0) {X' : ℝ≥0 → ℝ} (hX'_cont : ContinuousOn X' (Icc 0 T))
    (hX'_sol : ∀ t ≤ T, X' t = x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ),
        (wongZakaiDrift μ σ (J (Real.toNNReal s)) s (X' (Real.toNNReal s)) +
          σ (J (Real.toNNReal s)) s (X' (Real.toNNReal s)) * f_lam (Real.toNNReal s))) :
    ∀ t ≤ T, X' t = wongZakaiApproxX μ σ x₀ J F_lam T t := by
  let X_ext : ℝ≥0 → ℝ := fun u ↦ X' (min u T)
  have hX_ext_cont : Continuous X_ext := hX'_cont.comp_continuous
    (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
  have hX_ext_eq : ∀ u ≤ T, X_ext u = X' u := fun u hu ↦ by simp [X_ext, min_eq_left hu]
  have hX'0 : X' 0 = x₀ := by simpa using hX'_sol 0 zero_le
  have hF_hd : ∀ r : ℝ, 0 ≤ r →
      HasDerivWithinAt (fun v : ℝ ↦ F_lam v.toNNReal) (f_lam r.toNNReal) (Ici 0) r := by
    intro r hr0; have hd := hF_deriv r.toNNReal; rwa [Real.coe_toNNReal r hr0] at hd
  obtain ⟨L', hL'_def⟩ : ∃ L' : ℝ≥0 → ℝ, ∀ u, L' u = lampertiH σ x₀ (J u) (u : ℝ) (X_ext u) :=
    ⟨_, fun _ ↦ rfl⟩
  have hL'_eq : ∀ t ≤ T, L' t =
      lampertiH σ x₀ (J 0) 0 x₀ +
        (∫ r in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal)) +
        (F_lam t - F_lam 0) +
        ∑ s ∈ jumpTimesFinset J t,
          (lampertiH σ x₀ (J s) (s : ℝ)
              (lampertiHInv σ x₀ (jumpLeftLimit J s) (s : ℝ) (Function.leftLim L' s)) -
            Function.leftLim L' s) := by
    intro t htT
    have hwt := lampertiTransform_wongZakai_ode h₁ h₂ x₀ hJ hX_ext_cont t
      (f' := fun r ↦ f_lam r.toNNReal)
      (fun r hr ↦ hF_hd r hr.1)
      (hf.comp continuous_real_toNNReal).continuousOn
      (fun u hut ↦ by
        rw [hX_ext_eq u (hut.trans htT), hX'_sol u (hut.trans htT)]
        refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_)
        rw [uIcc_of_le (NNReal.coe_nonneg u)] at hr
        have hr_le : r.toNNReal ≤ T :=
          (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hut.trans htT)
        rw [hX_ext_eq _ hr_le]; rfl)
    have hfun_L : (fun u ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_ext u)) = L' :=
      (funext hL'_def).symm
    have hint_eq : (∫ r in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ (J r.toNNReal) r
          (lampertiH σ x₀ (J r.toNNReal) r (X_ext r.toNNReal))) =
        ∫ r in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (NNReal.coe_nonneg t)] at hr
        rw [hL'_def r.toNNReal, Real.coe_toNNReal r hr.1]
    rw [hfun_L, hint_eq, ← hL'_def] at hwt
    exact hwt
  have hint_L : ∀ u ≤ T, IntervalIntegrable
      (fun r : ℝ ↦ lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal)) volume 0 (u : ℝ) := by
    intro u hut
    have hcont : ∀ i : E, ContinuousOn (fun r : ℝ ↦
        lampertiDrift μ σ x₀ i r (lampertiH σ x₀ i (r.toNNReal : ℝ) (X_ext r.toNNReal)))
        (Icc (0 : ℝ) (T : ℝ)) := fun i ↦
      continuousOn_lampertiDrift_comp h₁ h₂ x₀ i
        (((isC12_lampertiHExtended h₁ h₂ x₀ i).isC00.comp
          (NNReal.continuous_coe.prodMk hX_ext_cont)).congr fun s ↦
          lampertiHExtended_of_nonneg σ x₀ i s.2 (X_ext s)) 0 T
    have hpi := intervalIntegrable_piecewise_jumpPath hJ T _ hcont zero_le hut
    refine hpi.congr fun r _ ↦ ?_
    rw [hL'_def]
  have hL'_sub : ∀ (i : E) {a t : ℝ≥0}, a ≤ t → t ≤ T → (∀ u ∈ Ico a t, J u = i) →
      jumpTimesFinset J t = jumpTimesFinset J a →
      L' t - L' a =
        (∫ u in (a : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i u (L' (Real.toNNReal u))) +
          F_lam t - F_lam a := by
    intro i a t hat htT hJi hJfin
    have h0a := hint_L a (hat.trans htT)
    have h0t := hint_L t htT
    have hat_int : IntervalIntegrable
        (fun r : ℝ ↦ lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal))
        volume (a : ℝ) (t : ℝ) := by
      refine h0t.mono_set ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hat), uIcc_of_le (NNReal.coe_nonneg t)]
      exact Icc_subset_Icc a.2 le_rfl
    have hadj := intervalIntegral.integral_add_adjacent_intervals h0a hat_int
    have hcongr := intervalIntegral.integral_congr_ae (μ := volume) (a := (a : ℝ)) (b := (t : ℝ))
      (f := fun u ↦ lampertiDrift μ σ x₀ (J u.toNNReal) u (L' u.toNNReal))
      (g := fun u ↦ lampertiDrift μ σ x₀ i u (L' (Real.toNNReal u))) <| by
        filter_upwards [ae_toNNReal_mem_Ico_wz hat le_rfl] with u hu hm
        rw [hJi _ (hu hm)]
    have ht_eq := hL'_eq t htT
    have ha_eq := hL'_eq a (hat.trans htT)
    rw [hJfin] at ht_eq
    linarith [ht_eq, ha_eq, hadj, hcongr]
  have hL'_0 : L' 0 = lampertiH σ x₀ (J 0) 0 x₀ := by
    rw [hL'_def, hX_ext_eq 0 zero_le, hX'0]; rfl
  have hfun_L : L' = fun u ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_ext u) := funext hL'_def
  have hL_uniq := lampertiJumpSol_unique h₁ h₂ x₀ hJ hF T
    (hfun_L ▸ isCadlag_lampertiTransform h₁ h₂ x₀ hJ hX_ext_cont) hL'_0
    (hfun_L ▸ continuousOn_lampertiTransform_Ico_jumpEpoch h₁ h₂ x₀ hJ hX_ext_cont T)
    (hfun_L ▸ continuousOn_lampertiTransform_Icc_last_jumpEpoch h₁ h₂ x₀ hJ hX_ext_cont T)
    (fun k {t} ht ↦ hL'_sub _ ht.1 (ht.2.le.trans (jumpEpoch_le hJ k.succ))
      (fun u hu ↦ hJ.eq_on_Ico_jumpEpoch k ⟨hu.1, hu.2.trans ht.2⟩)
      (jumpTimesFinset_eq_Ico hJ k ht))
    (fun {t} ht ↦ hL'_sub _ ht.1 ht.2
      (fun u hu ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hu.1, hu.2.le.trans ht.2⟩)
      (jumpTimesFinset_eq_last hJ ht))
    (fun k ↦ by
      have hid := lamperti_jump_identity h₁ h₂ x₀ hJ hX_ext_cont (jumpEpoch_pos hJ (k := k))
      rw [← leftLim_lampertiTransform h₁ h₂ x₀ hJ hX_ext_cont (jumpEpoch_pos hJ (k := k)),
        ← hfun_L] at hid
      rwa [← hL'_def] at hid)
  intro t ht
  rw [← hX_ext_eq t ht, recover_from_lampertiTransform h₁ h₂ x₀ J hL'_def t,
    hL_uniq t ht, wongZakaiApproxX_apply]

/-- **Solution predicate for the regime-switching Wong--Zakai equation (Eqs. (1.2), (4.1))**:
`X_lam` is continuous on `[0, T]` and solves
`X^λ_t = x₀ + ∫_0^t (μ_{J_s}(s, X^λ_s) - (1/2) σ_{J_s}(s, X^λ_s) ∂₂ σ_{J_s}(s, X^λ_s)) ds +
∫_0^t σ_{J_s}(s, X^λ_s) dF^λ_s` on `[0, T]`. -/
@[expose] def IsWongZakaiSDESol {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ)
    (J : ℝ≥0 → E) (F_lam : ℝ≥0 → ℝ) (T : ℝ≥0) (X_lam : ℝ≥0 → ℝ) : Prop :=
  ContinuousOn X_lam (Icc 0 T) ∧
  ∀ t ≤ T, X_lam t = x₀ +
    (∫ s in (0 : ℝ)..(t : ℝ),
      wongZakaiDrift μ σ (J (Real.toNNReal s)) s (X_lam (Real.toNNReal s))) +
    riemannStieltjesBVIntegral
      (fun s ↦ σ (J (Real.toNNReal s)) s (X_lam (Real.toNNReal s)))
      (fun s ↦ F_lam (Real.toNNReal s)) 0 (t : ℝ)

/-- **Proposition 4.1, BV/Stieltjes producer**: for any `C¹` driver
`F_lam` with continuous derivative `f_lam` on `ℝ≥0`, `wongZakaiApproxX μ σ x₀ J F_lam T`
satisfies `IsWongZakaiSDESol μ σ x₀ J F_lam T`. -/
theorem wongZakaiApproxX_isWongZakaiSDESol_of_hasDerivWithinAt
    {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam f_lam : ℝ≥0 → ℝ}
    (hF : Continuous F_lam) (hf : Continuous f_lam)
    (hF_deriv : ∀ t : ℝ≥0,
      HasDerivWithinAt (fun s : ℝ ↦ F_lam (Real.toNNReal s)) (f_lam t) (Ici 0) (t : ℝ))
    (T : ℝ≥0) :
    IsWongZakaiSDESol μ σ x₀ J F_lam T (wongZakaiApproxX μ σ x₀ J F_lam T) := by
  let X := wongZakaiApproxX μ σ x₀ J F_lam T
  have hX_cont : ContinuousOn X (Icc 0 T) := continuousOn_wongZakaiApproxX h₁ h₂ x₀ hJ hF T
  refine ⟨hX_cont, fun t ht ↦ ?_⟩
  have hode := wongZakaiApproxX_solves_ode h₁ h₂ x₀ hJ hF hf hF_deriv T t ht
  have hX_nn : ContinuousOn (fun r : ℝ ↦ X (Real.toNNReal r)) (Icc (0 : ℝ) (T : ℝ)) :=
    comp_toNNReal_cont_wz hX_cont
  let A_fn (j : E) (r : ℝ) : ℝ := wongZakaiDrift μ σ j r (X r.toNNReal)
  let B_fn (j : E) (r : ℝ) : ℝ := σ j r (X r.toNNReal)
  have hA_cont (j : E) : ContinuousOn (A_fn j) (Icc (0 : ℝ) (T : ℝ)) := by
    have hc := (isC00HalfPlane_wongZakaiDrift h₁ j).comp
      (continuousOn_id.prodMk hX_nn) fun _ hr ↦ ⟨hr.1, trivial⟩
    simpa only [A_fn, Function.comp_def, Function.uncurry_apply_pair, id_eq] using hc
  have hB_cont (j : E) : ContinuousOn (B_fn j) (Icc (0 : ℝ) (T : ℝ)) := by
    have hc := (h₁.sigma_c11 j).isC00HalfPlane.comp
      (continuousOn_id.prodMk hX_nn) fun _ hr ↦ ⟨hr.1, trivial⟩
    simpa only [B_fn, Function.comp_def, Function.uncurry_apply_pair, id_eq] using hc
  have hBf_cont (j : E) :
      ContinuousOn (fun r ↦ B_fn j r * f_lam r.toNNReal) (Icc (0 : ℝ) (T : ℝ)) :=
    (hB_cont j).mul (hf.comp continuous_real_toNNReal).continuousOn
  have hF_hd : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      HasDerivWithinAt (fun v : ℝ ↦ F_lam v.toNNReal) (f_lam r.toNNReal) (Ici 0) r := by
    intro r hr; have hd := hF_deriv r.toNNReal; rwa [Real.coe_toNNReal r hr.1] at hd
  have hrs := riemannStieltjesBVIntegral_jumpPath_eq_integral_mul_of_hasDerivWithinAt hJ T B_fn
    hB_cont hF_hd (hf.comp continuous_real_toNNReal).continuousOn ht
  have hAi := intervalIntegrable_piecewise_jumpPath hJ T A_fn hA_cont zero_le ht
  have hBi := intervalIntegrable_piecewise_jumpPath hJ T _ hBf_cont zero_le ht
  rw [NNReal.coe_zero] at hAi hBi
  rw [hrs, hode]
  change x₀ + ∫ r in (0 : ℝ)..(t : ℝ),
      (A_fn (J r.toNNReal) r + B_fn (J r.toNNReal) r * f_lam r.toNNReal) = _
  rw [intervalIntegral.integral_add hAi hBi]
  ring

/-- **Uniqueness of continuous bounded-variation Wong--Zakai solutions
(Eqs. (1.2), (4.1))**: for any continuous bounded-variation driver `F_lam`, any solution
`X'` satisfying `IsWongZakaiSDESol μ σ x₀ J F_lam T X'` agrees with
`wongZakaiApproxX μ σ x₀ J F_lam T` on `[0, T]`. -/
theorem wongZakaiApproxX_unique_bv {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam : ℝ≥0 → ℝ} (hF : Continuous F_lam)
    (T : ℝ≥0)
    (hF_bv : BoundedVariationOn (fun v : ℝ ↦ F_lam v.toNNReal) (Icc (0 : ℝ) (T : ℝ)))
    {X' : ℝ≥0 → ℝ} (hX' : IsWongZakaiSDESol μ σ x₀ J F_lam T X') :
    ∀ t ≤ T, X' t = wongZakaiApproxX μ σ x₀ J F_lam T t := by
  let X_ext : ℝ≥0 → ℝ := fun u ↦ X' (min u T)
  have hX_ext_cont : Continuous X_ext := hX'.1.comp_continuous
    (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
  have hX_ext_eq : ∀ u ≤ T, X_ext u = X' u := fun u hu ↦ by simp [X_ext, min_eq_left hu]
  have hX'0 : X' 0 = x₀ := by simpa using hX'.2 0 zero_le
  have hF_cont : ContinuousOn (fun v : ℝ ↦ F_lam v.toNNReal) (Icc (0 : ℝ) (T : ℝ)) :=
    (hF.comp continuous_real_toNNReal).continuousOn
  obtain ⟨L', hL'_def⟩ : ∃ L' : ℝ≥0 → ℝ, ∀ u, L' u = lampertiH σ x₀ (J u) (u : ℝ) (X_ext u) :=
    ⟨_, fun _ ↦ rfl⟩
  have hL'_eq : ∀ t ≤ T, L' t =
      lampertiH σ x₀ (J 0) 0 x₀ +
        (∫ r in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal)) +
        (F_lam t - F_lam 0) +
        ∑ s ∈ jumpTimesFinset J t,
          (lampertiH σ x₀ (J s) (s : ℝ)
              (lampertiHInv σ x₀ (jumpLeftLimit J s) (s : ℝ) (Function.leftLim L' s)) -
            Function.leftLim L' s) := by
    intro t htT
    have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) (NNReal.coe_le_coe.mpr htT)
    have hwt := lampertiTransform_wongZakai_bv h₁ h₂ x₀ hJ hX_ext_cont t
      (hF_cont.mono hsub) (hF_bv.mono hsub)
      (fun u hut ↦ by
        rw [hX_ext_eq u (hut.trans htT), hX'.2 u (hut.trans htT)]
        have hsub_u := Icc_subset_Icc (le_refl (0 : ℝ)) (NNReal.coe_le_coe.mpr (hut.trans htT))
        have hF_u_cont := hF_cont.mono hsub_u
        have hF_u_bv := hF_bv.mono hsub_u
        let Vp := jordanPosStieltjes (fun s ↦ F_lam s.toNNReal) 0 (u : ℝ) u.coe_nonneg
          hF_u_cont hF_u_bv
        let Vn := jordanNegStieltjes (fun s ↦ F_lam s.toNNReal) 0 (u : ℝ) u.coe_nonneg
          hF_u_cont hF_u_bv
        have hVp_cont : Continuous Vp :=
          continuous_jordanPosStieltjes u.coe_nonneg hF_u_cont hF_u_bv
        have hVn_cont : Continuous Vn :=
          continuous_jordanNegStieltjes u.coe_nonneg hF_u_cont hF_u_bv
        have hV_congr (V : StieltjesFunction ℝ) (hV : Continuous V) :
            (∫ r in Ioc (0 : ℝ) (u : ℝ), σ (J r.toNNReal) r (X' r.toNNReal) ∂V.measure) =
            ∫ r in Ioc (0 : ℝ) (u : ℝ), σ (J r.toNNReal) r (X_ext r.toNNReal) ∂V.measure := by
          refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
          have hr_le : r.toNNReal ≤ T :=
            (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hut.trans htT)
          rw [hX_ext_eq _ hr_le]
        rw [riemannStieltjesBVIntegral_eq_setIntegral_sub u.coe_nonneg u.coe_nonneg le_rfl le_rfl
              hF_u_cont hF_u_bv,
            riemannStieltjesBVIntegral_eq_setIntegral_sub u.coe_nonneg u.coe_nonneg le_rfl le_rfl
              hF_u_cont hF_u_bv,
            hV_congr Vp hVp_cont, hV_congr Vn hVn_cont]
        congr 1
        refine congrArg (x₀ + ·) (intervalIntegral.integral_congr fun r hr ↦ ?_)
        rw [uIcc_of_le (NNReal.coe_nonneg u)] at hr
        have hr_le : r.toNNReal ≤ T :=
          (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans (hut.trans htT)
        rw [hX_ext_eq _ hr_le]; rfl)
    have hfun_L : (fun u ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_ext u)) = L' :=
      (funext hL'_def).symm
    have hint_eq : (∫ r in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ (J r.toNNReal) r
          (lampertiH σ x₀ (J r.toNNReal) r (X_ext r.toNNReal))) =
        ∫ r in (0 : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (NNReal.coe_nonneg t)] at hr
        rw [hL'_def r.toNNReal, Real.coe_toNNReal r hr.1]
    rw [hfun_L, hint_eq, ← hL'_def] at hwt
    exact hwt
  have hint_L : ∀ u ≤ T, IntervalIntegrable
      (fun r : ℝ ↦ lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal)) volume 0 (u : ℝ) := by
    intro u hut
    have hcont : ∀ i : E, ContinuousOn (fun r : ℝ ↦
        lampertiDrift μ σ x₀ i r (lampertiH σ x₀ i (r.toNNReal : ℝ) (X_ext r.toNNReal)))
        (Icc (0 : ℝ) (T : ℝ)) := fun i ↦
      continuousOn_lampertiDrift_comp h₁ h₂ x₀ i
        (((isC12_lampertiHExtended h₁ h₂ x₀ i).isC00.comp
          (NNReal.continuous_coe.prodMk hX_ext_cont)).congr fun s ↦
          lampertiHExtended_of_nonneg σ x₀ i s.2 (X_ext s)) 0 T
    have hpi := intervalIntegrable_piecewise_jumpPath hJ T _ hcont zero_le hut
    refine hpi.congr fun r _ ↦ ?_
    rw [hL'_def]
  have hL'_sub : ∀ (i : E) {a t : ℝ≥0}, a ≤ t → t ≤ T → (∀ u ∈ Ico a t, J u = i) →
      jumpTimesFinset J t = jumpTimesFinset J a →
      L' t - L' a =
        (∫ u in (a : ℝ)..(t : ℝ), lampertiDrift μ σ x₀ i u (L' (Real.toNNReal u))) +
          F_lam t - F_lam a := by
    intro i a t hat htT hJi hJfin
    have h0a := hint_L a (hat.trans htT)
    have h0t := hint_L t htT
    have hat_int : IntervalIntegrable
        (fun r : ℝ ↦ lampertiDrift μ σ x₀ (J r.toNNReal) r (L' r.toNNReal))
        volume (a : ℝ) (t : ℝ) := by
      refine h0t.mono_set ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hat), uIcc_of_le (NNReal.coe_nonneg t)]
      exact Icc_subset_Icc a.2 le_rfl
    have hadj := intervalIntegral.integral_add_adjacent_intervals h0a hat_int
    have hcongr := intervalIntegral.integral_congr_ae (μ := volume) (a := (a : ℝ)) (b := (t : ℝ))
      (f := fun u ↦ lampertiDrift μ σ x₀ (J u.toNNReal) u (L' u.toNNReal))
      (g := fun u ↦ lampertiDrift μ σ x₀ i u (L' (Real.toNNReal u))) <| by
        filter_upwards [ae_toNNReal_mem_Ico_wz hat le_rfl] with u hu hm
        rw [hJi _ (hu hm)]
    have ht_eq := hL'_eq t htT
    have ha_eq := hL'_eq a (hat.trans htT)
    rw [hJfin] at ht_eq
    linarith [ht_eq, ha_eq, hadj, hcongr]
  have hL'_0 : L' 0 = lampertiH σ x₀ (J 0) 0 x₀ := by
    rw [hL'_def, hX_ext_eq 0 zero_le, hX'0]; rfl
  have hfun_L : L' = fun u ↦ lampertiH σ x₀ (J u) (u : ℝ) (X_ext u) := funext hL'_def
  have hL_uniq := lampertiJumpSol_unique h₁ h₂ x₀ hJ hF T
    (hfun_L ▸ isCadlag_lampertiTransform h₁ h₂ x₀ hJ hX_ext_cont) hL'_0
    (hfun_L ▸ continuousOn_lampertiTransform_Ico_jumpEpoch h₁ h₂ x₀ hJ hX_ext_cont T)
    (hfun_L ▸ continuousOn_lampertiTransform_Icc_last_jumpEpoch h₁ h₂ x₀ hJ hX_ext_cont T)
    (fun k {t} ht ↦ hL'_sub _ ht.1 (ht.2.le.trans (jumpEpoch_le hJ k.succ))
      (fun u hu ↦ hJ.eq_on_Ico_jumpEpoch k ⟨hu.1, hu.2.trans ht.2⟩)
      (jumpTimesFinset_eq_Ico hJ k ht))
    (fun {t} ht ↦ hL'_sub _ ht.1 ht.2
      (fun u hu ↦ hJ.eq_on_Icc_last_jumpEpoch ⟨hu.1, hu.2.le.trans ht.2⟩)
      (jumpTimesFinset_eq_last hJ ht))
    (fun k ↦ by
      have hid := lamperti_jump_identity h₁ h₂ x₀ hJ hX_ext_cont (jumpEpoch_pos hJ (k := k))
      rw [← leftLim_lampertiTransform h₁ h₂ x₀ hJ hX_ext_cont (jumpEpoch_pos hJ (k := k)),
        ← hfun_L] at hid
      rwa [← hL'_def] at hid)
  intro t ht
  rw [← hX_ext_eq t ht, recover_from_lampertiTransform h₁ h₂ x₀ J hL'_def t,
    hL_uniq t ht, wongZakaiApproxX_apply]

end Proposition41

section SmoothGridApprox

private noncomputable def hermiteRamp (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else 3 * u ^ 2 - 2 * u ^ 3

private noncomputable def hermiteRampDeriv (u : ℝ) : ℝ :=
  max (6 * u * (1 - u)) 0

private lemma continuous_hermiteRampDeriv : Continuous hermiteRampDeriv := by
  unfold hermiteRampDeriv; continuity

private lemma hermiteRamp_nonneg (u : ℝ) : 0 ≤ hermiteRamp u := by
  dsimp only [hermiteRamp]
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · push Not at h0 h1; nlinarith [sq_nonneg u]

private lemma hermiteRamp_le_one (u : ℝ) : hermiteRamp u ≤ 1 := by
  dsimp only [hermiteRamp]
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · push Not at h0 h1; nlinarith [sq_nonneg (1 - u)]

private lemma hermiteRamp_eq_zero {u : ℝ} (hu : u ≤ 0) : hermiteRamp u = 0 := by
  simp [hermiteRamp, hu]

private lemma hermiteRamp_eq_one {u : ℝ} (hu : 1 ≤ u) : hermiteRamp u = 1 := by
  simp [hermiteRamp, not_le.mpr (zero_lt_one.trans_le hu), hu]

private lemma hermiteRamp_eq_poly {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    hermiteRamp u = 3 * u ^ 2 - 2 * u ^ 3 := by
  rcases eq_or_lt_of_le hu0 with rfl | h0
  · norm_num [hermiteRamp]
  · rcases eq_or_lt_of_le hu1 with rfl | h1
    · norm_num [hermiteRamp]
    · simp [hermiteRamp, not_le.mpr h0, not_le.mpr h1]

private lemma hasDerivAt_hermiteRamp (u : ℝ) :
    HasDerivAt hermiteRamp (hermiteRampDeriv u) u := by
  let p : ℝ → ℝ := fun x ↦ 3 * x ^ 2 - 2 * x ^ 3
  have hp_hd : ∀ x : ℝ, HasDerivAt p (6 * x * (1 - x)) x := fun x ↦ by
    have h := ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub
      ((hasDerivAt_pow 3 x).const_mul (2 : ℝ))
    convert h using 1; ring
  have hL0 : HasDerivWithinAt hermiteRamp 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const 0 (Iic 0) 0).congr (fun _ hx ↦ hermiteRamp_eq_zero hx)
      (hermiteRamp_eq_zero le_rfl)
  have hR0 : HasDerivWithinAt hermiteRamp 0 (Ici 0) 0 := by
    have hp0 : HasDerivWithinAt p 0 (Ici 0) 0 := by simpa using (hp_hd 0).hasDerivWithinAt
    refine hp0.congr_of_eventuallyEq (mem_nhdsWithin.mpr
      ⟨Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ hermiteRamp_eq_poly hx.2 hx.1.le⟩)
      (by norm_num [hermiteRamp, p])
  have hL1 : HasDerivWithinAt hermiteRamp 0 (Iic 1) 1 := by
    have hp1 : HasDerivWithinAt p 0 (Iic 1) 1 := by simpa using (hp_hd 1).hasDerivWithinAt
    refine hp1.congr_of_eventuallyEq (mem_nhdsWithin.mpr
      ⟨Ioi 0, isOpen_Ioi, zero_lt_one, fun x hx ↦ hermiteRamp_eq_poly hx.1.le hx.2⟩)
      (by norm_num [hermiteRamp, p])
  have hR1 : HasDerivWithinAt hermiteRamp 0 (Ici 1) 1 :=
    (hasDerivWithinAt_const 1 (Ici 1) 1).congr (fun _ hx ↦ hermiteRamp_eq_one hx)
      (hermiteRamp_eq_one le_rfl)
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · have hder : hermiteRampDeriv u = 0 := max_eq_right (by nlinarith)
    rw [hder]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hu_neg) fun _ hx ↦ hermiteRamp_eq_zero hx.le)
  · have hder : hermiteRampDeriv 0 = 0 := by simp [hermiteRampDeriv]
    rw [hder]
    have hU := hL0.union hR0
    rw [Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rcases lt_trichotomy u 1 with hu_lt1 | rfl | hu_gt1
    · have hder : hermiteRampDeriv u = 6 * u * (1 - u) := max_eq_left (by nlinarith)
      rw [hder]
      exact (hp_hd u).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hu_pos hu_lt1) fun _ hx ↦
          hermiteRamp_eq_poly hx.1.le hx.2.le)
    · have hder : hermiteRampDeriv 1 = 0 := by simp [hermiteRampDeriv]
      rw [hder]
      have hU := hL1.union hR1
      rw [Iic_union_Ici] at hU
      exact hasDerivWithinAt_univ.mp hU
    · have hder : hermiteRampDeriv u = 0 := max_eq_right (by nlinarith)
      rw [hder]
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu_gt1) fun _ hx ↦ hermiteRamp_eq_one hx.le)

/-- Smooth (`C¹`) cubic-Hermite interpolation of `W` along the uniform `m`-step grid on `[0, 1]`. -/
noncomputable def smoothGridApprox (W : ℝ≥0 → ℝ) (m : ℕ) (t : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range m,
    (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) *
      hermiteRamp ((m : ℝ) * (t : ℝ) - (k : ℝ))

/-- Continuous derivative of `smoothGridApprox W m` on `[0, ∞)`. -/
noncomputable def smoothGridApproxDeriv (W : ℝ≥0 → ℝ) (m : ℕ) (t : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range m,
    (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) *
      ((m : ℝ) * hermiteRampDeriv ((m : ℝ) * (t : ℝ) - (k : ℝ)))

theorem continuous_smoothGridApprox (W : ℝ≥0 → ℝ) (m : ℕ) :
    Continuous (smoothGridApprox W m) := by
  have hr : Continuous hermiteRamp :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_hermiteRamp u).continuousAt
  unfold smoothGridApprox; fun_prop

theorem continuous_smoothGridApproxDeriv (W : ℝ≥0 → ℝ) (m : ℕ) :
    Continuous (smoothGridApproxDeriv W m) := by
  have hr := continuous_hermiteRampDeriv
  unfold smoothGridApproxDeriv; fun_prop

theorem hasDerivWithinAt_smoothGridApprox (W : ℝ≥0 → ℝ) (m : ℕ) (t : ℝ≥0) :
    HasDerivWithinAt (fun s : ℝ ↦ smoothGridApprox W m s.toNNReal)
      (smoothGridApproxDeriv W m t) (Ici 0) (t : ℝ) := by
  let g : ℝ → ℝ := fun s ↦ ∑ k ∈ Finset.range m,
    (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) *
      hermiteRamp ((m : ℝ) * s - (k : ℝ))
  have hsum : HasDerivAt g (smoothGridApproxDeriv W m t) (t : ℝ) := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s - (k : ℝ)) (m : ℝ) (t : ℝ) := by
      simpa using ((hasDerivAt_id (t : ℝ)).const_mul (m : ℝ)).sub_const (k : ℝ)
    simpa [mul_assoc, mul_comm (hermiteRampDeriv _)] using
      ((hasDerivAt_hermiteRamp _).comp (t : ℝ) hlin).const_mul
        (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0)))
  refine hsum.hasDerivWithinAt.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin
    fun s hs ↦ ?_) ?_
  · simp [g, smoothGridApprox, Real.coe_toNNReal s hs]
  · simp [g, smoothGridApprox]

theorem abs_smoothGridApprox_sub_le (W : ℝ≥0 → ℝ) {m : ℕ} (hm : 0 < m)
    {r : ℝ} (hW0 : W 0 = 0)
    (hinc : ∀ k < m, ∀ s : ℝ≥0, s ≤ (1 : ℝ≥0) / (m : ℝ≥0) →
      |W ((k : ℝ≥0) / (m : ℝ≥0) + s) - W ((k : ℝ≥0) / (m : ℝ≥0))| ≤ r)
    {t : ℝ≥0} (ht : t ≤ 1) :
    |smoothGridApprox W m t - W t| ≤ 2 * r := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let j : ℕ := min ⌊(m : ℝ) * (t : ℝ)⌋₊ (m - 1)
  have hj_lt : j < m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one)
  have hj_le : (j : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have ht_le : (m : ℝ) * (t : ℝ) ≤ (j : ℝ) + 1 := by
    by_cases hfl : ⌊(m : ℝ) * (t : ℝ)⌋₊ ≤ m - 1
    · rw [show j = ⌊(m : ℝ) * (t : ℝ)⌋₊ from min_eq_left hfl]
      exact (Nat.lt_floor_add_one _).le
    · push Not at hfl
      rw [show j = m - 1 from min_eq_right hfl.le]
      have hj1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
      have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
      rw [hj1]; nlinarith
  have hsum_split : smoothGridApprox W m t =
      (W ((j : ℝ≥0) / (m : ℝ≥0)) - W 0) +
        (W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((j : ℝ≥0) / (m : ℝ≥0))) *
          hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ)) := by
    dsimp only [smoothGridApprox]
    rw [← Finset.sum_range_add_sum_Ico _ hj_lt.le, Finset.sum_eq_sum_Ico_succ_bot hj_lt]
    have hL : ∑ k ∈ Finset.range j,
        (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) *
          hermiteRamp ((m : ℝ) * (t : ℝ) - (k : ℝ)) =
        W ((j : ℝ≥0) / (m : ℝ≥0)) - W 0 := by
      have hcongr : ∑ k ∈ Finset.range j,
          (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) *
            hermiteRamp ((m : ℝ) * (t : ℝ) - (k : ℝ)) =
          ∑ k ∈ Finset.range j,
            (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
        rw [hermiteRamp_eq_one (by linarith), mul_one]
      rw [hcongr, Finset.sum_range_sub (fun k ↦ W ((k : ℝ≥0) / (m : ℝ≥0)))]
      simp
    have hR : ∑ k ∈ Finset.Ico (j + 1) m,
        (W (((k + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((k : ℝ≥0) / (m : ℝ≥0))) *
          hermiteRamp ((m : ℝ) * (t : ℝ) - (k : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hjk : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        rw [hermiteRamp_eq_zero (by linarith), mul_zero]
    rw [hL, hR, add_zero]
  rw [hsum_split, hW0, sub_zero]
  have hj_nn : (j : ℝ≥0) / (m : ℝ≥0) ≤ t := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      div_le_iff₀ hm_r]
    nlinarith
  have hs_le : t - (j : ℝ≥0) / (m : ℝ≥0) ≤ 1 / (m : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hj_nn, NNReal.coe_div, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_natCast, NNReal.coe_natCast]
    exact sub_le_iff_le_add.mpr (by rw [← add_div, le_div_iff₀ hm_r]; nlinarith)
  have ht_eq : (j : ℝ≥0) / (m : ℝ≥0) + (t - (j : ℝ≥0) / (m : ℝ≥0)) = t :=
    add_tsub_cancel_of_le hj_nn
  have h1 : |W t - W ((j : ℝ≥0) / (m : ℝ≥0))| ≤ r := by
    have := hinc j hj_lt (t - (j : ℝ≥0) / (m : ℝ≥0)) hs_le
    rwa [ht_eq] at this
  have hsucc_eq : ((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0) = (j : ℝ≥0) / (m : ℝ≥0) + 1 / (m : ℝ≥0) := by
    push_cast; rw [add_div]
  have h2 : |W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((j : ℝ≥0) / (m : ℝ≥0))| ≤ r := by
    rw [hsucc_eq]; exact hinc j hj_lt (1 / (m : ℝ≥0)) le_rfl
  have hr_nn : 0 ≤ r := (abs_nonneg _).trans h1
  have h3 : |(W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((j : ℝ≥0) / (m : ℝ≥0))) *
      hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ))| ≤ r := by
    rw [abs_mul, abs_of_nonneg (hermiteRamp_nonneg _)]
    calc |W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) - W ((j : ℝ≥0) / (m : ℝ≥0))| *
          hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ))
        ≤ r * 1 := mul_le_mul h2 (hermiteRamp_le_one _) (hermiteRamp_nonneg _) hr_nn
      _ = r := mul_one r
  calc |W ((j : ℝ≥0) / (m : ℝ≥0)) + (W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) -
          W ((j : ℝ≥0) / (m : ℝ≥0))) * hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ)) - W t|
      = |(W ((j : ℝ≥0) / (m : ℝ≥0)) - W t) + (W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) -
          W ((j : ℝ≥0) / (m : ℝ≥0))) * hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ))| := by
        congr 1; ring
    _ ≤ |W ((j : ℝ≥0) / (m : ℝ≥0)) - W t| + |(W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) -
          W ((j : ℝ≥0) / (m : ℝ≥0))) * hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ))| := abs_add_le _ _
    _ = |W t - W ((j : ℝ≥0) / (m : ℝ≥0))| + |(W (((j + 1 : ℕ) : ℝ≥0) / (m : ℝ≥0)) -
          W ((j : ℝ≥0) / (m : ℝ≥0))) * hermiteRamp ((m : ℝ) * (t : ℝ) - (j : ℝ))| := by
        rw [abs_sub_comm]
    _ ≤ r + r := add_le_add h1 h3
    _ = 2 * r := by ring

end SmoothGridApprox

end Papers.arxiv_2101_03250
