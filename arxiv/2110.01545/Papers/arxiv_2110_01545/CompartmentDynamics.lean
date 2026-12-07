/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Vasilis Tsilidis,
   "Mathematical modeling of tumor-immune system interactions: the effect of rituximab on breast
   cancer immune response", arXiv:2110.01545, https://arxiv.org/abs/2110.01545, DOI:
   https://doi.org/10.1016/J.JTBI.2021.111001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_01545.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compartmental Structure, Orthant Invariance, Homeostasis, and Rituximab Dosing

Compartmental structure, 7D-to-8D zero-rituximab reduction, lymphocyte conversion cancellations,
forward invariance of the nonnegative orthant and tumor subspace, homeostasis states, half-life
decay, steady-state parameter derivations, and rituximab pharmacokinetics for Bitsouni and Tsilidis
(*Mathematical modeling of tumor–immune system interactions: the effect of rituximab on breast
cancer immune response*, `arXiv:2110.01545v2`), proved under standard Lean axioms.

## Main declarations

* `tumorImmuneField_zero_embedSevenToEight`, `hasDerivWithinAt_embedSevenToEight_noRituximabField`,
  `project_noRituximab_trajectory_Icc`, `project_noRituximab_trajectory_Ici`.
* `tumorImmuneField_cd4_treg_sum`, `noRituximabField_cd4_treg_sum`,
  `tumorImmuneField_b_tbreg_sum`, `noRituximabField_b_tbreg_sum`.
* `mem_nonnegOrthant_of_tumorImmuneField_Icc`, `immune_coords_pos_on_Ioc_of_tumorImmuneField`,
  `mem_nonnegOrthant_of_noRituximabField_Icc`, `tumor_eq_zero_of_initial_zero_Icc`,
  `tumor_pos_of_initial_pos_Icc`.
* `zeroTumorHomeostasis_mem_nonnegOrthant`, `highTumorHomeostasis_mem_nonnegOrthant`,
  `exp_neg_halfLifeDecayRate_eq_half_iff`, `noRituximabField_zeroTumorHomeostasis_one_eq_zero_iff`,
  `noRituximabField_highTumorHomeostasis_four_five_six_iff`, `printed_tbreg_steady_state_ne_zero`.
* `rituximab_bsa_concentration_conversion`, `rituximab_four_hour_infusion_rate`,
  `rituximabDoseFn_nonneg`, `intervalIntegral_rituximabDoseFn`,
  `rituximab_sol_on_const_infusion_Icc`, `rituximab_clearance_off_standardDomain`.

## Source correspondence (`BT_2021.tex`, `arXiv:2110.01545v2`)

* `\label{LargeModelEquations}` (`\label{LargeModeldT}`–`\label{LargeModeldX}`),
  `\label{Model_ICs}`: 7D–8D reduction, conversion cancellations, and orthant invariance.
* `\label{SectionEquilibriumStates}`, `\label{SectionLargeModelParameterEstimationNKcells}`–
  `\label{RituximabParamEstimationSection}`: homeostasis states, steady-state derivations, and
  rituximab pharmacokinetics.

## Formalization Notes

* `\label{SectionLargeModelParameterEstimationTBregs}`: the printed steady-state relation
  `\theta_{B_T} B_{T_1} + c_2 T_1 B_1 = 0` omits the minus sign on `\theta_{B_T} B_{T_1}`
  (`printed_tbreg_steady_state_ne_zero` vs
  `noRituximabField_highTumorHomeostasis_four_five_six_iff`).
-/

public section

namespace Papers.arxiv_2110_01545

open scoped Topology
open Filter MeasureTheory Set

/-! ### Internal Calculus and Comparison Helpers -/

private theorem continuousOn_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {s : Set ℝ} (hx : ContinuousOn x s) (i : Fin n) : ContinuousOn (fun t ↦ x t i) s :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hx

private theorem hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x v s t)
    (i : Fin n) : HasDerivWithinAt (fun u ↦ x u i) (v i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj i ∘ x) (EuclideanSpace.proj i v) s t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t hx

private noncomputable def projEightToSeven :
    EuclideanSpace ℝ (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 7) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun i : Fin 7 ↦ y i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

private theorem projEightToSeven_embedSevenToEight (x : EuclideanSpace ℝ (Fin 7)) :
    projEightToSeven (embedSevenToEight x) = x := by ext i; simp [projEightToSeven]

private theorem embedSevenToEight_projEightToSeven {y : EuclideanSpace ℝ (Fin 8)}
    (hy7 : y 7 = 0) : embedSevenToEight (projEightToSeven y) = y := by
  ext i; refine Fin.lastCases (by simpa using hy7.symm) (fun j ↦ by simp [projEightToSeven]) i

private theorem mul_exp_le_of_hasDerivWithinAt_ge {f f' : ℝ → ℝ} {a b θ : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Ioo a b) t)
    (hineq : ∀ t ∈ Ioo a b, -θ * f t ≤ f' t) :
    ∀ t ∈ Icc a b, f a * Real.exp (-θ * (t - a)) ≤ f t := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (θ * t) * f t
  have hg_cont : ContinuousOn g (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).continuousOn.mul hf_cont
  have hg_deriv : ∀ t ∈ interior (Icc a b),
      HasDerivWithinAt g (θ * Real.exp (θ * t) * f t + Real.exp (θ * t) * f' t)
        (interior (Icc a b)) t := fun t ht ↦ by
    rw [interior_Icc] at ht ⊢
    have hexp : HasDerivAt (fun s ↦ Real.exp (θ * s)) (θ * Real.exp (θ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul θ).exp
    exact hexp.hasDerivWithinAt.mul (hf_deriv t ht)
  have hg_nonneg : ∀ t ∈ interior (Icc a b),
      0 ≤ θ * Real.exp (θ * t) * f t + Real.exp (θ * t) * f' t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hring : θ * Real.exp (θ * t) * f t + Real.exp (θ * t) * f' t =
        Real.exp (θ * t) * (f' t + θ * f t) := by ring
    rw [hring]; exact mul_nonneg (Real.exp_nonneg _) (by linarith [hineq t ht])
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_deriv hg_nonneg
  intro t ht
  have hmul := mul_le_mul_of_nonneg_left (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (Real.exp_nonneg (-θ * t))
  have hleft : Real.exp (-θ * t) * (Real.exp (θ * a) * f a) = f a * Real.exp (-θ * (t - a)) := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have hright : Real.exp (-θ * t) * (Real.exp (θ * t) * f t) = f t := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  linarith

private theorem eq_mul_exp_of_hasDerivWithinAt {f : ℝ → ℝ} {a b θ : ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (-θ * f t) (Ioo a b) t) :
    ∀ t ∈ Icc a b, f t = f a * Real.exp (-θ * (t - a)) := fun t ht ↦ by
  have h1 := mul_exp_le_of_hasDerivWithinAt_ge hf_cont hf_deriv (fun _ _ ↦ le_rfl) t ht
  have h2 := mul_exp_le_of_hasDerivWithinAt_ge (f := fun s ↦ -f s) hf_cont.neg
    (fun s hs ↦ (hf_deriv s hs).neg) (fun _ _ ↦ by linarith) t ht
  linarith

private theorem nonneg_of_pos_deriv_at_zero {f f' : ℝ → ℝ} {b : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt f (f' t) (Icc 0 b) t)
    (h0 : 0 ≤ f 0) (hz : ∀ t ∈ Icc 0 b, f t = 0 → 0 < f' t) :
    (∀ t ∈ Icc 0 b, 0 ≤ f t) ∧ (∀ t ∈ Ioc 0 b, 0 < f t) := by
  have hnonneg : ∀ t ∈ Icc 0 b, 0 ≤ f t := fun t₁ ht₁ ↦ by
    by_contra hlt; push Not at hlt
    let S : Set ℝ := Icc 0 t₁ ∩ f ⁻¹' Ici 0; let t₀ : ℝ := sSup S
    have hS_bdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
    have ht₀_mem : t₀ ∈ S :=
      ((hf_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).csSup_mem ⟨0, ⟨le_rfl, ht₁.1⟩, h0⟩ hS_bdd
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
      have : 0 ≤ f t₁ := h ▸ ht₀_mem.2; linarith
    have ht₀_Icc : t₀ ∈ Icc 0 b := ⟨ht₀_mem.1.1, ht₀_mem.1.2.trans ht₁.2⟩
    have hIoo : Ioo t₀ t₁ ⊆ Icc 0 b := fun s hs ↦ ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le.trans ht₁.2⟩
    have hf_neg : ∀ s ∈ Ioo t₀ t₁, f s < 0 := fun s hs ↦ by
      by_contra hge; push Not at hge
      exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hge⟩)
    have hd_right : HasDerivWithinAt f (f' t₀) (Ioi t₀) t₀ :=
      (hf_deriv t₀ ht₀_Icc).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT ht₀_lt) hIoo)
    have hft₀ : f t₀ = 0 := le_antisymm
      (le_of_tendsto hd_right.continuousWithinAt.tendsto
        (eventually_of_mem (Ioo_mem_nhdsGT ht₀_lt) fun s hs ↦ (hf_neg s hs).le)) ht₀_mem.2
    have hslope_lim : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 (f' t₀)) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self self_notMem_Ioi]
        using hd_right
    have hslope_le : ∀ᶠ s in 𝓝[>] t₀, slope f t₀ s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      rw [slope_def_field, hft₀, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hf_neg s hs).le (sub_pos.mpr hs.1).le
    linarith [le_of_tendsto hslope_lim hslope_le, hz t₀ ht₀_Icc hft₀]
  refine ⟨hnonneg, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
  rcases eq_or_lt_of_le (hnonneg t ht_Icc) with hzero | hpos
  · exfalso
    have hIoo : Ioo 0 t ⊆ Icc 0 b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have hd_left : HasDerivWithinAt f (f' t) (Iio t) t :=
      (hf_deriv t ht_Icc).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT ht.1) hIoo)
    have hslope_lim : Tendsto (slope f t) (𝓝[<] t) (𝓝 (f' t)) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self self_notMem_Iio]
        using hd_left
    have hslope_le : ∀ᶠ s in 𝓝[<] t, slope f t s ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs; rw [slope_def_field, ← hzero, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hnonneg s (hIoo hs)) (sub_neg.mpr hs.2).le
    linarith [le_of_tendsto hslope_lim hslope_le, hz t ht_Icc hzero.symm]
  · exact hpos

private theorem eventually_abs_le_mul_right {f g : ℝ → ℝ} {b t₀ g' ε : ℝ} (ht₀ : t₀ ∈ Icc 0 b)
    (hε : 0 < ε) (hf_cont : ContinuousOn f (Icc 0 b)) (hg_cont : ContinuousOn g (Icc 0 b))
    (hf_deriv : HasDerivWithinAt f 0 (Icc 0 b) t₀) (hg_deriv : HasDerivWithinAt g g' (Icc 0 b) t₀)
    (hf0 : f t₀ = 0) (hg0 : 0 ≤ g t₀) (hg_pos : g t₀ = 0 → 0 < g') :
    ∀ᶠ t in 𝓝[Icc 0 b ∩ Ioi t₀] t₀, 0 ≤ g t ∧ |f t| ≤ ε * g t := by
  rcases eq_or_lt_of_le hg0 with hg_eq | hg_lt
  · have hg'_pos : 0 < g' := hg_pos hg_eq.symm
    have hη : 0 < ε * (g' / 2) := by positivity
    have h_notMem : t₀ ∉ Icc 0 b ∩ Ioi t₀ := fun h ↦ lt_irrefl t₀ h.2
    have hsf : Tendsto (slope f t₀) (𝓝[Icc 0 b ∩ Ioi t₀] t₀) (𝓝 0) := by
      have hd := hf_deriv.mono (inter_subset_left (t := Ioi t₀))
      rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self h_notMem] at hd
    have hsg : Tendsto (slope g t₀) (𝓝[Icc 0 b ∩ Ioi t₀] t₀) (𝓝 g') := by
      have hd := hg_deriv.mono (inter_subset_left (t := Ioi t₀))
      rwa [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self h_notMem] at hd
    have hev_f := (hsf.eventually (Ioo_mem_nhds (by linarith) hη)).mono fun _ hs ↦ abs_lt.mpr hs
    filter_upwards [self_mem_nhdsWithin, hev_f,
      hsg.eventually (lt_mem_nhds (half_lt_self hg'_pos))] with t ht htf htg
    have hdt : 0 < t - t₀ := sub_pos.mpr ht.2
    rw [slope_def_field, hf0, sub_zero, abs_div, abs_of_pos hdt, div_lt_iff₀ hdt] at htf
    rw [slope_def_field, ← hg_eq, sub_zero, lt_div_iff₀ hdt] at htg
    exact ⟨by linarith [mul_pos (half_pos hg'_pos) hdt], by nlinarith⟩
  · have hδ : 0 < ε * (g t₀ / 2) := by positivity
    have hcf : Tendsto f (𝓝[Icc 0 b ∩ Ioi t₀] t₀) (𝓝 0) := by
      have hc := ((hf_cont t₀ ht₀).mono (inter_subset_left (t := Ioi t₀))).tendsto
      rwa [hf0] at hc
    have hcg := ((hg_cont t₀ ht₀).mono (inter_subset_left (t := Ioi t₀))).tendsto
    have hev_f := (hcf.eventually (Ioo_mem_nhds (by linarith) hδ)).mono fun _ hs ↦ abs_lt.mpr hs
    filter_upwards [hev_f, hcg.eventually (lt_mem_nhds (half_lt_self hg_lt))] with t htf htg
    exact ⟨by linarith, htf.le.trans (mul_le_mul_of_nonneg_left htg.le hε.le)⟩

/-! ### 7D–8D Zero-Rituximab Reduction -/

/-- Under zero rituximab infusion (`v = 0`), `tumorImmuneField` intertwines `noRituximabField`
along `embedSevenToEight`. -/
theorem tumorImmuneField_zero_embedSevenToEight (P : TumorImmuneParameters) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    tumorImmuneField P 0 t (embedSevenToEight x) = embedSevenToEight (noRituximabField P x) := by
  ext i; fin_cases i <;> simp

/-- Lifting a 7D `noRituximabField` trajectory on `s` via `embedSevenToEight` solves
`tumorImmuneField P 0` with vanishing rituximab coordinate. -/
theorem hasDerivWithinAt_embedSevenToEight_noRituximabField {P : TumorImmuneParameters}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (noRituximabField P (x t)) s t) :
    HasDerivWithinAt (fun u ↦ embedSevenToEight (x u))
      (tumorImmuneField P 0 t (embedSevenToEight (x t))) s t ∧
      embedSevenToEight (x t) 7 = 0 := by
  rw [tumorImmuneField_zero_embedSevenToEight]
  exact ⟨embedSevenToEight.hasFDerivAt.comp_hasDerivWithinAt t hx,
    embedSevenToEight_apply_seven _⟩

/-- Pointwise `HasDerivAt` lifting of a 7D `noRituximabField` trajectory to `tumorImmuneField`. -/
theorem hasDerivAt_embedSevenToEight_noRituximabField {P : TumorImmuneParameters}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {t : ℝ}
    (hx : HasDerivAt x (noRituximabField P (x t)) t) :
    HasDerivAt (fun u ↦ embedSevenToEight (x u))
      (tumorImmuneField P 0 t (embedSevenToEight (x t))) t ∧ embedSevenToEight (x t) 7 = 0 := by
  rw [tumorImmuneField_zero_embedSevenToEight]
  exact ⟨embedSevenToEight.hasFDerivAt.comp_hasDerivAt t hx, embedSevenToEight_apply_seven _⟩

/-- Uniqueness of zero rituximab concentration on `[0, b]` when `y(0)_7 = 0` and `v = 0`. -/
theorem rituximab_coord_eq_zero_of_zero_dose {P : TumorImmuneParameters}
    {y : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hy_cont : ContinuousOn y (Icc 0 b))
    (hy_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt y (tumorImmuneField P 0 t (y t)) (Icc 0 b) t)
    (hy0 : y 0 7 = 0) : ∀ t ∈ Icc 0 b, y t 7 = 0 := fun t ht ↦ by
  have h7 := eq_mul_exp_of_hasDerivWithinAt (θ := P.thX) (continuousOn_coord hy_cont 7)
    (fun s hs ↦ by
      simpa using (hasDerivWithinAt_coord (hy_deriv s ⟨hs.1.le, hs.2.le⟩) 7).mono
        Ioo_subset_Icc_self) t ht
  rw [h7, hy0, zero_mul]

/-- Projecting an 8D zero-infusion trajectory with `y(0)_7 = 0` onto its first seven coordinates
recovers `y` via `embedSevenToEight` and solves `noRituximabField` on `[0, b]`. -/
theorem project_noRituximab_trajectory_Icc {P : TumorImmuneParameters}
    {y : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hy_cont : ContinuousOn y (Icc 0 b))
    (hy_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt y (tumorImmuneField P 0 t (y t)) (Icc 0 b) t)
    (hy0 : y 0 7 = 0) :
    let x : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ WithLp.toLp 2 (fun i : Fin 7 ↦ y t i.castSucc)
    ∀ t ∈ Icc 0 b, embedSevenToEight (x t) = y t ∧
      HasDerivWithinAt x (noRituximabField P (x t)) (Icc 0 b) t := by
  intro x t ht
  have hemb : embedSevenToEight (x t) = y t :=
    embedSevenToEight_projEightToSeven
      (rituximab_coord_eq_zero_of_zero_dose hy_cont hy_deriv hy0 t ht)
  have hproj := projEightToSeven.hasFDerivAt.comp_hasDerivWithinAt t (hy_deriv t ht)
  rw [← hemb, tumorImmuneField_zero_embedSevenToEight, projEightToSeven_embedSevenToEight] at hproj
  exact ⟨hemb, hproj⟩

/-- Global `[0, ∞)` projection of an 8D zero-infusion trajectory onto `noRituximabField`. -/
theorem project_noRituximab_trajectory_Ici {P : TumorImmuneParameters}
    {y : ℝ → EuclideanSpace ℝ (Fin 8)} (hy_cont : ContinuousOn y (Ici 0))
    (hy_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt y (tumorImmuneField P 0 t (y t)) (Ici 0) t)
    (hy0 : y 0 7 = 0) :
    let x : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ WithLp.toLp 2 (fun i : Fin 7 ↦ y t i.castSucc)
    ∀ t ∈ Ici 0, embedSevenToEight (x t) = y t ∧
      HasDerivWithinAt x (noRituximabField P (x t)) (Ici 0) t := by
  intro x t (ht : 0 ≤ t)
  have hy7 := rituximab_coord_eq_zero_of_zero_dose (b := t) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hy_deriv s hs.1).mono Icc_subset_Ici_self) hy0 t ⟨ht, le_rfl⟩
  have hemb : embedSevenToEight (x t) = y t := embedSevenToEight_projEightToSeven hy7
  have hproj := projEightToSeven.hasFDerivAt.comp_hasDerivWithinAt t (hy_deriv t ht)
  rw [← hemb, tumorImmuneField_zero_embedSevenToEight, projEightToSeven_embedSevenToEight] at hproj
  exact ⟨hemb, hproj⟩

/-! ### Differentiation Conversion Flux Cancellations -/

/-- Exact cancellation of `-c₁ H B_T + c₁ H B_T` in the `H + R` balance of `tumorImmuneField`. -/
theorem tumorImmuneField_cd4_treg_sum (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 3 + tumorImmuneField P v t x 4 =
      P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 + P.sigR - P.thR * x 4 := by
  simp only [tumorImmuneField_apply_three, tumorImmuneField_apply_four]; ring

/-- Exact cancellation of `-c₁ H B_T + c₁ H B_T` in the `H + R` balance of `noRituximabField`. -/
theorem noRituximabField_cd4_treg_sum (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 3 + noRituximabField P x 4 =
      P.sigH - P.thH * x 3 + P.jH * x 0 / (P.kH + x 0) * x 5 * x 3 + P.sigR - P.thR * x 4 := by
  simp only [noRituximabField_apply_three, noRituximabField_apply_four]; ring

/-- Exact cancellation of `-c₂ T B + c₂ T B` in the `B + B_T` balance of `tumorImmuneField`. -/
theorem tumorImmuneField_b_tbreg_sum (P : TumorImmuneParameters) (v : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) :
    tumorImmuneField P v t x 5 + tumorImmuneField P v t x 6 =
      P.sigB - P.thB * x 5 - P.gamB * x 7 ^ 2 * x 5 - P.thBT * x 6 := by
  simp only [tumorImmuneField_apply_five, tumorImmuneField_apply_six]; ring

/-- Exact cancellation of `-c₂ T B + c₂ T B` in the `B + B_T` balance of `noRituximabField`. -/
theorem noRituximabField_b_tbreg_sum (P : TumorImmuneParameters) (x : EuclideanSpace ℝ (Fin 7)) :
    noRituximabField P x 5 + noRituximabField P x 6 = P.sigB - P.thB * x 5 - P.thBT * x 6 := by
  simp only [noRituximabField_apply_five, noRituximabField_apply_six]; ring

/-! ### Forward Invariance of the Nonnegative Orthant and Tumor Subspace -/

private theorem rpow_denom_nonneg_of_abs_le {s d A B : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hB : 0 ≤ B) (hle : |A| ≤ s ^ (-1 / d) * B) : 0 ≤ s * A ^ d + B ^ d := by
  have hrpow : |A| ^ d ≤ (s ^ (-1 / d) * B) ^ d := Real.rpow_le_rpow (abs_nonneg A) hle hd.le
  rw [Real.mul_rpow (by positivity) hB, ← Real.rpow_mul hs.le,
    div_mul_cancel₀ (-1) hd.ne', Real.rpow_neg_one] at hrpow
  have hmul : s * |A| ^ d ≤ B ^ d := by
    calc s * |A| ^ d ≤ s * (s⁻¹ * B ^ d) := mul_le_mul_of_nonneg_left hrpow hs.le
      _ = B ^ d := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have habs := (neg_le_neg (Real.abs_rpow_le_abs_rpow A d)).trans (neg_abs_le (A ^ d))
  linarith [mul_le_mul_of_nonneg_left habs hs.le]

private theorem orthant_and_immune_pos_Icc {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hP : P.IsPositive)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (tumorImmuneField P v t (x t)) (Icc 0 b) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 8)) (hv : ∀ t ∈ Icc 0 b, 0 ≤ v t) :
    (∀ t ∈ Icc 0 b, x t ∈ ODE.nonnegOrthant (Fin 8)) ∧
      (∀ t ∈ Ioc 0 b, 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 ∧ 0 < x t 5) := by
  rw [ODE.mem_nonnegOrthant_iff] at hx0
  have h1 := nonneg_of_pos_deriv_at_zero (continuousOn_coord hx_cont 1)
    (fun t ht ↦ hasDerivWithinAt_coord (hx_deriv t ht) 1) (hx0 1) fun _ _ h ↦ by
      simp [h, hP.sigN_pos]
  have h3 := nonneg_of_pos_deriv_at_zero (continuousOn_coord hx_cont 3)
    (fun t ht ↦ hasDerivWithinAt_coord (hx_deriv t ht) 3) (hx0 3) fun _ _ h ↦ by
      simp [h, hP.sigH_pos]
  have h5 := nonneg_of_pos_deriv_at_zero (continuousOn_coord hx_cont 5)
    (fun t ht ↦ hasDerivWithinAt_coord (hx_deriv t ht) 5) (hx0 5) fun _ _ h ↦ by
      simp [h, hP.sigB_pos]
  have h7 : ∀ t ∈ Icc 0 b, 0 ≤ x t 7 := fun t ht ↦
    (mul_nonneg (hx0 7) (Real.exp_nonneg _)).trans <|
      mul_exp_le_of_hasDerivWithinAt_ge (θ := P.thX) (continuousOn_coord hx_cont 7)
        (fun s hs ↦ (hasDerivWithinAt_coord (hx_deriv s ⟨hs.1.le, hs.2.le⟩) 7).mono
          Ioo_subset_Icc_self)
        (fun s hs ↦ by
          simp only [tumorImmuneField_apply_seven]; linarith [hv s ⟨hs.1.le, hs.2.le⟩]) t ht
  have h0 : ∀ t ∈ Icc 0 b, 0 ≤ x t 0 := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨t_bad, ht_bad, hx_bad⟩
    let U : Set ℝ := {t ∈ Icc 0 b | x t 0 < 0}; let tStar : ℝ := sInf U
    have hU_ne : U.Nonempty := ⟨t_bad, ht_bad, hx_bad⟩
    have hU_bdd : BddBelow U := ⟨0, fun s hs ↦ hs.1.1⟩
    have htStar_nn : 0 ≤ tStar := le_csInf hU_ne fun s hs ↦ hs.1.1
    have htStar_le_bad : tStar ≤ t_bad := csInf_le hU_bdd ⟨ht_bad, hx_bad⟩
    have htStar_Icc : tStar ∈ Icc 0 b := ⟨htStar_nn, htStar_le_bad.trans ht_bad.2⟩
    have hx_nn_left : ∀ s ∈ Ico 0 tStar, 0 ≤ x s 0 := fun s hs ↦ by
      by_contra hlt; push Not at hlt
      exact hs.2.not_ge (csInf_le hU_bdd ⟨⟨hs.1, hs.2.le.trans htStar_Icc.2⟩, hlt⟩)
    have hxtStar_nn : 0 ≤ x tStar 0 := by
      rcases eq_or_lt_of_le htStar_nn with hzero | hpos
      · exact hzero ▸ hx0 0
      · have hIoo : Ioo 0 tStar ⊆ Icc 0 b := fun s hs ↦ ⟨hs.1.le, hs.2.le.trans htStar_Icc.2⟩
        have hd := (hasDerivWithinAt_coord (hx_deriv tStar htStar_Icc) 0).mono_of_mem_nhdsWithin
          (mem_of_superset (Ioo_mem_nhdsLT hpos) hIoo)
        exact ge_of_tendsto hd.continuousWithinAt.tendsto
          (eventually_of_mem (Ioo_mem_nhdsLT hpos) fun s hs ↦ hx_nn_left s ⟨hs.1.le, hs.2⟩)
    have hx_nn_Icc : ∀ s ∈ Icc 0 tStar, 0 ≤ x s 0 := fun s hs ↦
      (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hxtStar_nn) (fun h ↦ hx_nn_left s ⟨hs.1, h⟩)
    have htStar_lt_b : tStar < b := lt_of_le_of_ne htStar_Icc.2 fun heq ↦ by
      have : t_bad = tStar := le_antisymm (heq ▸ ht_bad.2) htStar_le_bad
      linarith [this ▸ hxtStar_nn]
    have hxtStar_zero : x tStar 0 = 0 := by
      refine le_antisymm ?_ hxtStar_nn; by_contra hpos; push Not at hpos
      rcases Metric.mem_nhdsWithin_iff.mp
        (((continuousOn_coord hx_cont 0) tStar htStar_Icc).eventually (lt_mem_nhds hpos))
        with ⟨δ, hδ, hball⟩
      have hlt_min : tStar < min b (tStar + δ / 2) := lt_min htStar_lt_b (by linarith)
      rcases exists_lt_of_csInf_lt hU_ne hlt_min with ⟨u, ⟨hu_Icc, hu_neg⟩, hu_lt⟩
      have hu_ball : u ∈ Metric.ball tStar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
          (csInf_le hU_bdd ⟨hu_Icc, hu_neg⟩))]
        linarith [lt_of_lt_of_le hu_lt (min_le_right _ _)]
      have hu_pos : 0 < x u 0 := hball ⟨hu_ball, hu_Icc⟩; linarith
    have hsub_tStar : Icc 0 tStar ⊆ Icc 0 b := Icc_subset_Icc_right htStar_Icc.2
    have h2_Icc : ∀ s ∈ Icc 0 tStar, 0 ≤ x s 2 :=
      (nonneg_of_pos_deriv_at_zero ((continuousOn_coord hx_cont 2).mono hsub_tStar)
        (fun s hs ↦ (hasDerivWithinAt_coord (hx_deriv s (hsub_tStar hs)) 2).mono hsub_tStar)
        (hx0 2) fun s hs hs2 ↦ by
          simp only [tumorImmuneField_apply_two, hs2, mul_zero, sub_zero, add_zero]
          linarith [hP.sigC_pos, mul_nonneg (mul_nonneg hP.r_pos.le
            (h1.1 s (hsub_tStar hs))) (hx_nn_Icc s hs)]).1
    have hd0_tStar : HasDerivWithinAt (fun s ↦ x s 0) 0 (Icc 0 b) tStar := by
      simpa [hxtStar_zero] using hasDerivWithinAt_coord (hx_deriv tStar htStar_Icc) 0
    have hev1 := eventually_abs_le_mul_right htStar_Icc
      (Real.rpow_pos_of_pos hP.sN_pos (-1 / P.delta)) (continuousOn_coord hx_cont 0)
      (continuousOn_coord hx_cont 1) hd0_tStar
      (hasDerivWithinAt_coord (hx_deriv tStar htStar_Icc) 1) hxtStar_zero
      (h1.1 tStar htStar_Icc) fun h ↦ by simp [h, hP.sigN_pos]
    have hev2 := eventually_abs_le_mul_right htStar_Icc
      (Real.rpow_pos_of_pos hP.sC_pos (-1 / P.l)) (continuousOn_coord hx_cont 0)
      (continuousOn_coord hx_cont 2) hd0_tStar
      (hasDerivWithinAt_coord (hx_deriv tStar htStar_Icc) 2) hxtStar_zero
      (h2_Icc tStar ⟨htStar_nn, le_rfl⟩) fun h ↦ by simp [h, hxtStar_zero, hP.sigC_pos]
    have hev0 : ∀ᶠ s in 𝓝[Icc 0 b ∩ Ioi tStar] tStar, |x s 0| < 1 := by
      have hc := (((continuousOn_coord hx_cont 0) tStar htStar_Icc).mono
        (inter_subset_left (t := Ioi tStar))).tendsto
      rw [hxtStar_zero] at hc
      exact (hc.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).mono
        fun _ hs ↦ abs_lt.mpr hs
    rcases Metric.mem_nhdsWithin_iff.mp (hev1.and (hev2.and hev0)) with ⟨δ, hδ, hball⟩
    have hlt_min : tStar < min b (tStar + δ / 2) := lt_min htStar_lt_b (by linarith)
    rcases exists_lt_of_csInf_lt hU_ne hlt_min with ⟨t₂, ⟨ht₂_Icc, ht₂_neg⟩, ht₂_lt⟩
    let S₀ : Set ℝ := Icc tStar t₂ ∩ (fun s ↦ x s 0) ⁻¹' Ici 0; let t₀ : ℝ := sSup S₀
    have hS₀_bdd : BddAbove S₀ := ⟨t₂, fun s hs ↦ hs.1.2⟩
    have hIcc_sub : Icc tStar t₂ ⊆ Icc 0 b :=
      fun s hs ↦ ⟨htStar_nn.trans hs.1, hs.2.trans ht₂_Icc.2⟩
    have ht₀_mem : t₀ ∈ S₀ :=
      (((continuousOn_coord hx_cont 0).mono hIcc_sub).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).csSup_mem
        ⟨tStar, ⟨le_rfl, csInf_le hU_bdd ⟨ht₂_Icc, ht₂_neg⟩⟩, hxtStar_zero.ge⟩ hS₀_bdd
    have ht₀_lt_t₂ : t₀ < t₂ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
      have : 0 ≤ x t₂ 0 := h ▸ ht₀_mem.2; linarith
    have hIoo_sub : Ioo t₀ t₂ ⊆ Icc 0 b :=
      fun s hs ↦ hIcc_sub ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    let M : ℝ := P.a * (1 + P.b)
    have hcomp := mul_exp_le_of_hasDerivWithinAt_ge (θ := -M)
      ((continuousOn_coord hx_cont 0).mono (fun s hs ↦ hIcc_sub ⟨ht₀_mem.1.1.trans hs.1, hs.2⟩))
      (fun s hs ↦ (hasDerivWithinAt_coord (hx_deriv s (hIoo_sub hs)) 0).mono hIoo_sub)
      (fun s hs ↦ by
        have hs_gt : tStar < s := lt_of_le_of_lt ht₀_mem.1.1 hs.1
        have hs_ball : s ∈ Metric.ball tStar δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_gt.le)]
          linarith [hs.2, ht₂_lt, min_le_right b (tStar + δ / 2)]
        obtain ⟨⟨hs1_nn, hs1_le⟩, ⟨hs2_nn, hs2_le⟩, hs0_lt⟩ :=
          hball ⟨hs_ball, hIoo_sub hs, hs_gt⟩
        have hhill1 : 0 ≤ P.c * Real.exp (-P.lamR * x s 4) *
            (x s 1 ^ P.delta / (P.sN * x s 0 ^ P.delta + x s 1 ^ P.delta)) :=
          mul_nonneg (mul_nonneg hP.c_pos.le (Real.exp_nonneg _)) (div_nonneg
            (Real.rpow_nonneg hs1_nn _)
            (rpow_denom_nonneg_of_abs_le hP.sN_pos hP.delta_pos hs1_nn hs1_le))
        have hhill2 : 0 ≤ P.d * (x s 2 ^ P.l / (P.sC * x s 0 ^ P.l + x s 2 ^ P.l)) :=
          mul_nonneg hP.d_pos.le (div_nonneg (Real.rpow_nonneg hs2_nn _)
            (rpow_denom_nonneg_of_abs_le hP.sC_pos hP.l_pos hs2_nn hs2_le))
        have hx0_neg : x s 0 ≤ 0 := by
          by_contra hge; push Not at hge
          exact hs.1.not_ge (le_csSup hS₀_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩, hge.le⟩)
        have h1mb : 1 - P.b * x s 0 ≤ 1 + P.b := by
          have : -x s 0 ≤ 1 := (neg_le_abs _).trans hs0_lt.le; nlinarith [hP.b_pos]
        let α : ℝ := P.a * (1 - P.b * x s 0) -
          P.c * Real.exp (-P.lamR * x s 4) *
            (x s 1 ^ P.delta / (P.sN * x s 0 ^ P.delta + x s 1 ^ P.delta)) -
          P.d * (x s 2 ^ P.l / (P.sC * x s 0 ^ P.l + x s 2 ^ P.l))
        have hα_le : α ≤ M := by linarith [mul_le_mul_of_nonneg_left h1mb hP.a_pos.le]
        have hfeq : tumorImmuneField P v s (x s) 0 = α * x s 0 := by
          simp only [tumorImmuneField_apply_zero, α]; ring
        simpa [hfeq] using mul_le_mul_of_nonpos_right hα_le hx0_neg) t₂ ⟨ht₀_lt_t₂.le, le_rfl⟩
    linarith [le_trans (mul_nonneg ht₀_mem.2 (Real.exp_nonneg _)) hcomp]
  have h2 := nonneg_of_pos_deriv_at_zero (continuousOn_coord hx_cont 2)
    (fun t ht ↦ hasDerivWithinAt_coord (hx_deriv t ht) 2) (hx0 2) fun t ht ht2 ↦ by
      simp only [tumorImmuneField_apply_two, ht2, mul_zero, sub_zero, add_zero]
      linarith [hP.sigC_pos, mul_nonneg (mul_nonneg hP.r_pos.le (h1.1 t ht)) (h0 t ht)]
  have h6 : ∀ t ∈ Icc 0 b, 0 ≤ x t 6 := fun t ht ↦
    (mul_nonneg (hx0 6) (Real.exp_nonneg _)).trans <|
      mul_exp_le_of_hasDerivWithinAt_ge (θ := P.thBT) (continuousOn_coord hx_cont 6)
        (fun s hs ↦ (hasDerivWithinAt_coord (hx_deriv s ⟨hs.1.le, hs.2.le⟩) 6).mono
          Ioo_subset_Icc_self)
        (fun s hs ↦ by
          simp only [tumorImmuneField_apply_six]
          linarith [mul_nonneg (mul_nonneg hP.c2_pos.le (h0 s ⟨hs.1.le, hs.2.le⟩))
            (h5.1 s ⟨hs.1.le, hs.2.le⟩)]) t ht
  have h4 := nonneg_of_pos_deriv_at_zero (continuousOn_coord hx_cont 4)
    (fun t ht ↦ hasDerivWithinAt_coord (hx_deriv t ht) 4) (hx0 4) fun t ht ht4 ↦ by
      simp only [tumorImmuneField_apply_four, ht4, mul_zero, sub_zero]
      linarith [hP.sigR_pos, mul_nonneg (mul_nonneg hP.c1_pos.le (h3.1 t ht)) (h6 t ht)]
  refine ⟨fun t ht ↦ ODE.mem_nonnegOrthant_iff.mpr fun i ↦ ?_,
    fun t ht ↦ ⟨h1.2 t ht, h2.2 t ht, h3.2 t ht, h4.2 t ht, h5.2 t ht⟩⟩
  fin_cases i
  exacts [h0 t ht, h1.1 t ht, h2.1 t ht, h3.1 t ht, h4.1 t ht, h5.1 t ht, h6 t ht, h7 t ht]

/-- Forward invariance of `ODE.nonnegOrthant (Fin 8)` for `tumorImmuneField` on `[0, b]`. -/
theorem mem_nonnegOrthant_of_tumorImmuneField_Icc {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hP : P.IsPositive)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (tumorImmuneField P v t (x t)) (Icc 0 b) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 8)) (hv : ∀ t ∈ Icc 0 b, 0 ≤ v t) :
    ∀ t ∈ Icc 0 b, x t ∈ ODE.nonnegOrthant (Fin 8) :=
  (orthant_and_immune_pos_Icc hP hx_cont hx_deriv hx0 hv).1

/-- Strict positivity on `(0, b]` of `(N, C, H, R, B)` along `tumorImmuneField`. -/
theorem immune_coords_pos_on_Ioc_of_tumorImmuneField {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hP : P.IsPositive)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (tumorImmuneField P v t (x t)) (Icc 0 b) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 8)) (hv : ∀ t ∈ Icc 0 b, 0 ≤ v t) :
    ∀ t ∈ Ioc 0 b, 0 < x t 1 ∧ 0 < x t 2 ∧ 0 < x t 3 ∧ 0 < x t 4 ∧ 0 < x t 5 :=
  (orthant_and_immune_pos_Icc hP hx_cont hx_deriv hx0 hv).2

/-- Forward invariance of `ODE.nonnegOrthant (Fin 8)` on `[0, ∞)` for `tumorImmuneField`. -/
theorem mem_nonnegOrthant_of_tumorImmuneField_Ici {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hP : P.IsPositive) (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (tumorImmuneField P v t (x t)) (Ici 0) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 8)) (hv : ∀ t ∈ Ici 0, 0 ≤ v t) :
    ∀ t ∈ Ici 0, x t ∈ ODE.nonnegOrthant (Fin 8) := fun t (ht : 0 ≤ t) ↦
  mem_nonnegOrthant_of_tumorImmuneField_Icc hP (hx_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hx_deriv s hs.1).mono Icc_subset_Ici_self) hx0
    (fun s hs ↦ hv s hs.1) t ⟨ht, le_rfl⟩

/-- Forward invariance of `ODE.nonnegOrthant (Fin 7)` on `[0, b]` for `noRituximabField`. -/
theorem mem_nonnegOrthant_of_noRituximabField_Icc {P : TumorImmuneParameters}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {b : ℝ} (hP : P.IsPositive)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (noRituximabField P (x t)) (Icc 0 b) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 7)) : ∀ t ∈ Icc 0 b, x t ∈ ODE.nonnegOrthant (Fin 7) := by
  let y : ℝ → EuclideanSpace ℝ (Fin 8) := fun t ↦ embedSevenToEight (x t)
  have hy0 : y 0 ∈ ODE.nonnegOrthant (Fin 8) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦
    Fin.lastCases (by simp [y]) (fun j ↦ by simp [y, ODE.mem_nonnegOrthant_iff.mp hx0 j]) i
  have hy := mem_nonnegOrthant_of_tumorImmuneField_Icc hP
    (embedSevenToEight.continuous.comp_continuousOn hx_cont)
    (fun t ht ↦ (hasDerivWithinAt_embedSevenToEight_noRituximabField (hx_deriv t ht)).1)
    hy0 (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ ODE.mem_nonnegOrthant_iff.mpr fun j ↦ by
    simpa [y] using ODE.mem_nonnegOrthant_iff.mp (hy t ht) j.castSucc

/-- Forward invariance of `ODE.nonnegOrthant (Fin 7)` on `[0, ∞)` for `noRituximabField`. -/
theorem mem_nonnegOrthant_of_noRituximabField_Ici {P : TumorImmuneParameters}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} (hP : P.IsPositive) (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (noRituximabField P (x t)) (Ici 0) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 7)) : ∀ t ∈ Ici 0, x t ∈ ODE.nonnegOrthant (Fin 7) :=
  fun t (ht : 0 ≤ t) ↦ mem_nonnegOrthant_of_noRituximabField_Icc hP
    (hx_cont.mono Icc_subset_Ici_self) (fun s hs ↦ (hx_deriv s hs.1).mono Icc_subset_Ici_self)
    hx0 t ⟨ht, le_rfl⟩

/-- Forward invariance of the zero-tumor face `T = 0` on `[0, b]` for `tumorImmuneField`. -/
theorem tumor_eq_zero_of_initial_zero_Icc {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hP : P.IsPositive)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (tumorImmuneField P v t (x t)) (Icc 0 b) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 8)) (hv : ∀ t ∈ Icc 0 b, 0 ≤ v t)
    (hT0 : x 0 0 = 0) : ∀ t ∈ Icc 0 b, x t 0 = 0 := by
  have horth := mem_nonnegOrthant_of_tumorImmuneField_Icc hP hx_cont hx_deriv hx0 hv
  intro t ht
  have hcomp := mul_exp_le_of_hasDerivWithinAt_ge (θ := -P.a) (continuousOn_coord hx_cont 0).neg
    (fun s hs ↦ ((hasDerivWithinAt_coord (hx_deriv s ⟨hs.1.le, hs.2.le⟩) 0).mono
      Ioo_subset_Icc_self).neg)
    (fun s hs ↦ by
      have hs_nn := ODE.mem_nonnegOrthant_iff.mp (horth s ⟨hs.1.le, hs.2.le⟩)
      have := hs_nn 0; have := hs_nn 1; have := hs_nn 2
      have := hP.a_pos; have := hP.b_pos; have := hP.c_pos; have := hP.d_pos
      have := hP.sN_pos; have := hP.sC_pos
      have hhill1 : 0 ≤ P.c * Real.exp (-P.lamR * x s 4) *
          (x s 1 ^ P.delta / (P.sN * x s 0 ^ P.delta + x s 1 ^ P.delta)) * x s 0 := by positivity
      have hhill2 : 0 ≤ P.d * (x s 2 ^ P.l / (P.sC * x s 0 ^ P.l + x s 2 ^ P.l)) * x s 0 := by
        positivity
      have hbT : 0 ≤ P.a * x s 0 * (P.b * x s 0) := by positivity
      simp only [tumorImmuneField_apply_zero, Pi.neg_apply]; linarith) t ht
  exact le_antisymm (by simpa [hT0] using hcomp) (ODE.mem_nonnegOrthant_iff.mp (horth t ht) 0)

/-- Strict positivity `T(t) > 0` on `[0, b]` whenever `T(0) > 0` along `tumorImmuneField`. -/
theorem tumor_pos_of_initial_pos_Icc {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} {b : ℝ} (hP : P.IsPositive)
    (hx_cont : ContinuousOn x (Icc 0 b))
    (hx_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt x (tumorImmuneField P v t (x t)) (Icc 0 b) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 8)) (hv : ∀ t ∈ Icc 0 b, 0 ≤ v t)
    (hT0 : 0 < x 0 0) : ∀ t ∈ Icc 0 b, 0 < x t 0 := by
  have horth := mem_nonnegOrthant_of_tumorImmuneField_Icc hP hx_cont hx_deriv hx0 hv
  obtain ⟨M_T, hM_T⟩ := isCompact_Icc.bddAbove_image (continuousOn_coord hx_cont 0)
  let K : ℝ := -(P.a * (1 - P.b * M_T) - P.c - P.d)
  have hdiv_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : B / (A + B) ≤ 1 :=
    (eq_or_lt_of_le (add_nonneg hA hB)).elim (fun h ↦ by rw [← h, div_zero]; exact zero_le_one)
      fun h ↦ (div_le_one h).mpr (le_add_of_nonneg_left hA)
  intro t ht
  have hcomp := mul_exp_le_of_hasDerivWithinAt_ge (θ := K) (continuousOn_coord hx_cont 0)
    (fun s hs ↦ (hasDerivWithinAt_coord (hx_deriv s ⟨hs.1.le, hs.2.le⟩) 0).mono
      Ioo_subset_Icc_self)
    (fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.le⟩
      have hs_nn := ODE.mem_nonnegOrthant_iff.mp (horth s hs_Icc)
      have hs_le_M : x s 0 ≤ M_T := hM_T ⟨s, hs_Icc, rfl⟩
      have hexp_le : Real.exp (-P.lamR * x s 4) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hP.lamR_pos, hs_nn 4])
      have hfrac1 := hdiv_le (mul_nonneg hP.sN_pos.le (Real.rpow_nonneg (hs_nn 0) P.delta))
        (Real.rpow_nonneg (hs_nn 1) P.delta)
      have := hs_nn 0; have := hs_nn 1; have := hP.c_pos; have := hP.sN_pos
      have hhill1_le : P.c * Real.exp (-P.lamR * x s 4) *
          (x s 1 ^ P.delta / (P.sN * x s 0 ^ P.delta + x s 1 ^ P.delta)) ≤ P.c := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hP.c_pos.le) hfrac1
          (by positivity) (by positivity)
      have hfrac2 := hdiv_le (mul_nonneg hP.sC_pos.le (Real.rpow_nonneg (hs_nn 0) P.l))
        (Real.rpow_nonneg (hs_nn 2) P.l)
      have hhill2_le : P.d * (x s 2 ^ P.l / (P.sC * x s 0 ^ P.l + x s 2 ^ P.l)) ≤ P.d := by
        simpa using mul_le_mul_of_nonneg_left hfrac2 hP.d_pos.le
      have h1 : 1 - P.b * M_T ≤ 1 - P.b * x s 0 := by nlinarith [hP.b_pos]
      have hlog_ge := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hP.a_pos.le)
        (hs_nn 0)
      have hkill1 := mul_le_mul_of_nonneg_right hhill1_le (hs_nn 0)
      have hkill2 := mul_le_mul_of_nonneg_right hhill2_le (hs_nn 0)
      simp only [tumorImmuneField_apply_zero, K]; linarith) t ht
  exact lt_of_lt_of_le (mul_pos hT0 (Real.exp_pos _)) hcomp

/-! ### Homeostasis States, Half-Life Decay, Steady-State Derivations, and Rituximab Dosing -/

/-- The zero-tumor biological homeostasis state `E₀` lies in `ODE.nonnegOrthant (Fin 7)`. -/
theorem zeroTumorHomeostasis_mem_nonnegOrthant :
    zeroTumorHomeostasis ∈ ODE.nonnegOrthant (Fin 7) := by
  rw [ODE.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp

/-- The high-tumor biological homeostasis state `E₁` lies in `ODE.nonnegOrthant (Fin 7)`. -/
theorem highTumorHomeostasis_mem_nonnegOrthant :
    highTumorHomeostasis ∈ ODE.nonnegOrthant (Fin 7) := by
  rw [ODE.mem_nonnegOrthant_iff]; intro i; fin_cases i <;> simp

/-- Strict positivity of the five immune cell populations `(N₀, C₀, H₀, R₀, B₀)` at `E₀`. -/
theorem zeroTumorHomeostasis_immune_pos (i : Fin 7) (hi0 : i ≠ 0) (hi6 : i ≠ 6) :
    0 < zeroTumorHomeostasis i := by fin_cases i <;> simp_all

/-- Strict positivity of all seven cell populations `(T₁, N₁, C₁, H₁, R₁, B₁, B_{T₁})` at `E₁`. -/
theorem highTumorHomeostasis_pos (i : Fin 7) : 0 < highTumorHomeostasis i := by
  fin_cases i <;> simp

/-- Total circulating CD4⁺ T-cell count `H₀ + R₀ = 3 · 10⁹` and `8%` Treg share at `E₀`. -/
theorem zeroTumorHomeostasis_cd4_sum :
    zeroTumorHomeostasis 3 + zeroTumorHomeostasis 4 = 3000000000 ∧
      zeroTumorHomeostasis 4 =
        (8 / 100 : ℝ) * (zeroTumorHomeostasis 3 + zeroTumorHomeostasis 4) := by simp; norm_num

/-- Circulating CD4⁺ sum `3.065 · 10⁹`, `16.6%` Treg share, tBreg share, and `T₁ = 1 / b` at
`highTumorHomeostasis`. -/
theorem highTumorHomeostasis_identities :
    highTumorHomeostasis 3 + highTumorHomeostasis 4 = 3065000000 ∧
      highTumorHomeostasis 4 =
        (166 / 1000 : ℝ) * (highTumorHomeostasis 3 + highTumorHomeostasis 4) ∧
      highTumorHomeostasis 6 = (1 / 2 : ℝ) * (835 / 10000) * zeroTumorHomeostasis 5 ∧
      highTumorHomeostasis 0 = 1 / table2Baseline.b := by
  rw [table2Baseline_def, table2ParametersOf_def]; simp; norm_num

/-- Exponential decay `t ↦ A * exp(-halfLifeDecayRate tHalf * t)` solves `y' = -θ y`. -/
theorem hasDerivAt_exp_neg_halfLifeDecayRate (A tHalf t : ℝ) :
    HasDerivAt (fun s ↦ A * Real.exp (-halfLifeDecayRate tHalf * s))
      (-halfLifeDecayRate tHalf * (A * Real.exp (-halfLifeDecayRate tHalf * t))) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-halfLifeDecayRate tHalf * s))
      (-halfLifeDecayRate tHalf * Real.exp (-halfLifeDecayRate tHalf * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-halfLifeDecayRate tHalf)).exp
  convert hexp.const_mul A using 1; ring

/-- For `tHalf > 0`, `exp(-halfLifeDecayRate tHalf * t) = 1 / 2` holds iff `t = tHalf`. -/
theorem exp_neg_halfLifeDecayRate_eq_half_iff {tHalf : ℝ} (htHalf : 0 < tHalf) (t : ℝ) :
    Real.exp (-halfLifeDecayRate tHalf * t) = 1 / 2 ↔ t = tHalf := by
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  have hexp_iff : Real.exp (-halfLifeDecayRate tHalf * t) = Real.exp (-Real.log 2) ↔
      -halfLifeDecayRate tHalf * t = -Real.log 2 :=
    ⟨fun h ↦ by simpa [Real.log_exp] using congrArg Real.log h, congrArg Real.exp⟩
  rw [hhalf, hexp_iff, halfLifeDecayRate_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor <;> intro h
  · exact (div_eq_one_iff_eq htHalf.ne').mp (by field_simp [htHalf.ne', hlog2] at h ⊢; linarith)
  · subst h; field_simp [htHalf.ne']

/-- Tumor and tBreg derivatives vanish identically at `zeroTumorHomeostasis`. -/
theorem noRituximabField_zeroTumorHomeostasis_zero_and_six (P : TumorImmuneParameters) :
    noRituximabField P zeroTumorHomeostasis 0 = 0 ∧
      noRituximabField P zeroTumorHomeostasis 6 = 0 := by simp

/-- Steady-state characterization of `P.kappa` from `dN/dt = 0` at `zeroTumorHomeostasis`. -/
theorem noRituximabField_zeroTumorHomeostasis_one_eq_zero_iff (P : TumorImmuneParameters) :
    noRituximabField P zeroTumorHomeostasis 1 = 0 ↔
      P.kappa = (P.thN * zeroTumorHomeostasis 1 +
        P.gamN * zeroTumorHomeostasis 4 ^ P.deltaN * zeroTumorHomeostasis 1 - P.sigN) /
        (zeroTumorHomeostasis 3 * zeroTumorHomeostasis 1) := by
  simp only [Fin.isValue, noRituximabField_apply_one, zeroTumorHomeostasis_apply_one,
    zeroTumorHomeostasis_apply_zero, mul_zero, zero_mul, sub_zero, zeroTumorHomeostasis_apply_four,
    zeroTumorHomeostasis_apply_three]
  constructor <;> intro h <;> [field_simp; skip] <;> linarith

/-- Steady-state characterization of `P.eta1` from `dC/dt = 0` at `zeroTumorHomeostasis`. -/
theorem noRituximabField_zeroTumorHomeostasis_two_eq_zero_iff {P : TumorImmuneParameters}
    (h : P.eta2 + zeroTumorHomeostasis 3 ≠ 0) :
    noRituximabField P zeroTumorHomeostasis 2 = 0 ↔
      P.eta1 = (P.eta2 + zeroTumorHomeostasis 3) *
        (P.thC * zeroTumorHomeostasis 2 +
          P.gamC * zeroTumorHomeostasis 4 * zeroTumorHomeostasis 2 - P.sigC) /
        (zeroTumorHomeostasis 3 * zeroTumorHomeostasis 2) := by
  have hden : P.eta2 + 2760000000 ≠ 0 := by simpa using h
  simp only [Fin.isValue, noRituximabField_apply_two, zeroTumorHomeostasis_apply_two,
    zeroTumorHomeostasis_apply_zero, mul_zero, zero_mul, sub_zero, zeroTumorHomeostasis_apply_four,
    zeroTumorHomeostasis_apply_one, add_zero, zero_div, zeroTumorHomeostasis_apply_three]
  field_simp [hden]; constructor <;> intro h0 <;> linarith

/-- Steady-state characterizations of `(P.sigH, P.sigR, P.sigB)` at `zeroTumorHomeostasis`. -/
theorem noRituximabField_zeroTumorHomeostasis_sources_iff (P : TumorImmuneParameters) :
    (noRituximabField P zeroTumorHomeostasis 3 = 0 ↔ P.sigH = P.thH * zeroTumorHomeostasis 3) ∧
      (noRituximabField P zeroTumorHomeostasis 4 = 0 ↔ P.sigR = P.thR * zeroTumorHomeostasis 4) ∧
      (noRituximabField P zeroTumorHomeostasis 5 = 0 ↔
        P.sigB = P.thB * zeroTumorHomeostasis 5) := by simp [sub_eq_zero]

/-- Steady-state characterization of `P.p` from `dN/dt = 0` at `highTumorHomeostasis`. -/
theorem noRituximabField_highTumorHomeostasis_one_eq_zero_iff (P : TumorImmuneParameters) :
    noRituximabField P highTumorHomeostasis 1 = 0 ↔
      P.p = (P.sigN - P.thN * highTumorHomeostasis 1 -
        P.gamN * highTumorHomeostasis 4 ^ P.deltaN * highTumorHomeostasis 1 +
        P.kappa * highTumorHomeostasis 3 * highTumorHomeostasis 1) /
        (highTumorHomeostasis 0 * highTumorHomeostasis 1) := by
  simp only [Fin.isValue, noRituximabField_apply_one, highTumorHomeostasis_apply_one,
    highTumorHomeostasis_apply_zero, highTumorHomeostasis_apply_four,
    highTumorHomeostasis_apply_three]
  field_simp; constructor <;> intro h <;> linarith

/-- Steady-state characterization of `P.r` from `dC/dt = 0` at `highTumorHomeostasis`. -/
theorem noRituximabField_highTumorHomeostasis_two_eq_zero_iff (P : TumorImmuneParameters) :
    noRituximabField P highTumorHomeostasis 2 = 0 ↔
      P.r = (P.thC * highTumorHomeostasis 2 +
        P.q * highTumorHomeostasis 0 * highTumorHomeostasis 2 +
        P.gamC * highTumorHomeostasis 4 * highTumorHomeostasis 2 - P.sigC -
        P.jC * highTumorHomeostasis 0 / (P.kC + highTumorHomeostasis 0) * highTumorHomeostasis 2 -
        P.eta1 * highTumorHomeostasis 3 / (P.eta2 + highTumorHomeostasis 3) *
          highTumorHomeostasis 2) / (highTumorHomeostasis 1 * highTumorHomeostasis 0) := by
  simp only [Fin.isValue, noRituximabField_apply_two, highTumorHomeostasis_apply_two,
    highTumorHomeostasis_apply_zero, highTumorHomeostasis_apply_four,
    highTumorHomeostasis_apply_one, highTumorHomeostasis_apply_three]
  rw [eq_div_iff (by norm_num : (1250000000 : ℝ) * 10000000000 ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Steady-state characterization of `P.jH` from `dH/dt = 0` at `highTumorHomeostasis`. -/
theorem noRituximabField_highTumorHomeostasis_three_eq_zero_iff {P : TumorImmuneParameters}
    (h : P.kH + highTumorHomeostasis 0 ≠ 0) :
    noRituximabField P highTumorHomeostasis 3 = 0 ↔
      P.jH = (P.kH + highTumorHomeostasis 0) * (P.thH * highTumorHomeostasis 3 +
        P.c1 * highTumorHomeostasis 3 * highTumorHomeostasis 6 - P.sigH) /
        (highTumorHomeostasis 0 * highTumorHomeostasis 5 * highTumorHomeostasis 3) := by
  have hden : P.kH + 10000000000 ≠ 0 := by simpa using h
  simp only [Fin.isValue, noRituximabField_apply_three, highTumorHomeostasis_apply_three,
    highTumorHomeostasis_apply_zero, highTumorHomeostasis_apply_five,
    highTumorHomeostasis_apply_six]
  field_simp [hden]; constructor <;> intro h0 <;> linarith

/-- Steady-state characterizations of `(P.c1, P.c2, P.thBT)` at `highTumorHomeostasis`. -/
theorem noRituximabField_highTumorHomeostasis_four_five_six_iff (P : TumorImmuneParameters) :
    (noRituximabField P highTumorHomeostasis 4 = 0 ↔
        P.c1 = (P.thR * highTumorHomeostasis 4 - P.sigR) /
          (highTumorHomeostasis 3 * highTumorHomeostasis 6)) ∧
      (noRituximabField P highTumorHomeostasis 5 = 0 ↔
        P.c2 = (P.sigB - P.thB * highTumorHomeostasis 5) /
          (highTumorHomeostasis 0 * highTumorHomeostasis 5)) ∧
      (noRituximabField P highTumorHomeostasis 6 = 0 ↔
        P.thBT =
          P.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 / highTumorHomeostasis 6) := by
  simp only [Fin.isValue, noRituximabField_apply_four, highTumorHomeostasis_apply_four,
    highTumorHomeostasis_apply_three, highTumorHomeostasis_apply_six, noRituximabField_apply_five,
    highTumorHomeostasis_apply_five, highTumorHomeostasis_apply_zero, noRituximabField_apply_six,
    neg_mul]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> constructor <;> intro h <;> linarith

/-- Erratum counterexample: for every positive parameter set, `P.thBT * B_{T₁} + P.c2 * T₁ * B₁`
is strictly positive and therefore cannot vanish. -/
theorem printed_tbreg_steady_state_ne_zero {P : TumorImmuneParameters} (hP : P.IsPositive) :
    0 < P.thBT * highTumorHomeostasis 6 + P.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 ∧
      P.thBT * highTumorHomeostasis 6 +
        P.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 ≠ 0 := by
  have hpos : 0 < P.thBT * highTumorHomeostasis 6 +
      P.c2 * highTumorHomeostasis 0 * highTumorHomeostasis 5 := by
    simp only [highTumorHomeostasis_apply_zero, highTumorHomeostasis_apply_five,
      highTumorHomeostasis_apply_six]
    have := hP.thBT_pos; have := hP.c2_pos; positivity
  exact ⟨hpos, hpos.ne'⟩

/-- Conversion of `375 mg · m⁻²` at `1.7 m²` BSA in `5 L` blood to `127.5 μg · mL⁻¹`. -/
theorem rituximab_bsa_concentration_conversion :
    (375 : ℝ) * (17 / 10) / 5 = 255 / 2 := by norm_num

/-- Conversion of `127.5 μg · mL⁻¹` over a 4-hour (`4 / 24` day) infusion to `765`. -/
theorem rituximab_four_hour_infusion_rate : (255 / 2 : ℝ) / (4 / 24) = 765 := by norm_num

/-- Nonnegativity `0 ≤ rituximabDoseFn t` of the standard rituximab schedule. -/
theorem rituximabDoseFn_nonneg (t : ℝ) : 0 ≤ rituximabDoseFn t := by
  classical rw [rituximabDoseFn_eq_ite]; split_ifs <;> norm_num

/-- Upper bound `rituximabDoseFn t ≤ 765` on the standard rituximab schedule. -/
theorem rituximabDoseFn_le (t : ℝ) : rituximabDoseFn t ≤ 765 := by
  classical rw [rituximabDoseFn_eq_ite]; split_ifs <;> norm_num

/-- Total infused rituximab concentration `∫₀²² v(t) dt = 4 · 0.16 · 765` across all four
weekly infusions of `rituximabStandardDomain`. -/
theorem intervalIntegral_rituximabDoseFn :
    ∫ t in (0 : ℝ)..22, rituximabDoseFn t = 4 * (16 / 100) * 765 := by
  let I₁ : Set ℝ := Icc 0 (16 / 100); let I₂ : Set ℝ := Icc 7 (7 + 16 / 100)
  let I₃ : Set ℝ := Icc 14 (14 + 16 / 100); let I₄ : Set ℝ := Icc 21 (21 + 16 / 100)
  have h1_2 : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
  have h12_3 : Disjoint (I₁ ∪ I₂) I₃ := Set.disjoint_left.mpr fun t h h3 ↦ by
    rcases h with h | h <;> linarith [h.2, h3.1]
  have h123_4 : Disjoint (I₁ ∪ I₂ ∪ I₃) I₄ := Set.disjoint_left.mpr fun t h h4 ↦ by
    rcases h with (h | h) | h <;> linarith [h.2, h4.1]
  have hmD : MeasurableSet rituximabStandardDomain := by
    rw [rituximabStandardDomain_def]
    exact ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union
      measurableSet_Icc
  have hvol : volume rituximabStandardDomain = ENNReal.ofReal (4 * (16 / 100)) := by
    rw [rituximabStandardDomain_def, measure_union h123_4 measurableSet_Icc,
      measure_union h12_3 measurableSet_Icc, measure_union h1_2 measurableSet_Icc,
      Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
    have hnn : (0 : ℝ) ≤ 16 / 100 := by norm_num
    rw [sub_zero, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left,
      ← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (by positivity) hnn,
      ← ENNReal.ofReal_add (by positivity) hnn]; ring_nf
  have hinter : rituximabStandardDomain ∩ Ioc 0 22 = rituximabStandardDomain \ {0} := by
    ext t; simp only [mem_inter_iff, mem_Ioc, Set.mem_sdiff, mem_singleton_iff,
      mem_rituximabStandardDomain_iff]
    refine ⟨fun ⟨ht, hp, _⟩ ↦ ⟨ht, hp.ne'⟩, fun ⟨ht, hne⟩ ↦ ⟨ht, ?_⟩⟩
    rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨lt_of_le_of_ne h0 (Ne.symm hne), by linarith⟩
    all_goals exact ⟨by linarith, by linarith⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 22),
    show (fun t ↦ rituximabDoseFn t) = Set.indicator rituximabStandardDomain (fun _ ↦ 765) from
      funext rituximabDoseFn_def,
    MeasureTheory.integral_indicator hmD, MeasureTheory.integral_const, Measure.real,
    Measure.restrict_apply_univ, Measure.restrict_apply hmD, hinter,
    measure_sdiff_null Real.volume_singleton, hvol,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 * (16 / 100))]; norm_num

/-- Exact closed-form pharmacokinetics of `X(t)` on any interval `[t₀, t₁]` of constant infusion
rate `v(t) = v₀` (`P.thX ≠ 0`). -/
theorem rituximab_sol_on_const_infusion_Icc {P : TumorImmuneParameters} {v : ℝ → ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 8)} {t₀ t₁ v₀ : ℝ} (hthX : P.thX ≠ 0)
    (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (tumorImmuneField P v t (y t)) (Icc t₀ t₁) t)
    (hv : ∀ t ∈ Icc t₀ t₁, v t = v₀) :
    ∀ t ∈ Icc t₀ t₁, y t 7 = y t₀ 7 * Real.exp (-P.thX * (t - t₀)) +
      (v₀ / P.thX) * (1 - Real.exp (-P.thX * (t - t₀))) := by
  have hf := eq_mul_exp_of_hasDerivWithinAt (f := fun t ↦ y t 7 - v₀ / P.thX) (θ := P.thX)
    ((continuousOn_coord hy_cont 7).sub continuousOn_const) fun t ht ↦ by
      have ht_Icc : t ∈ Icc t₀ t₁ := ⟨ht.1.le, ht.2.le⟩
      have hd := ((hasDerivWithinAt_coord (hy_deriv t ht_Icc) 7).mono
        Ioo_subset_Icc_self).sub_const (v₀ / P.thX)
      rw [tumorImmuneField_apply_seven, hv t ht_Icc] at hd
      have heq : -P.thX * y t 7 + v₀ = -P.thX * (y t 7 - v₀ / P.thX) := by
        field_simp [hthX]; ring
      rwa [heq] at hd
  intro t ht; have hft := hf t ht; dsimp only at hft
  linarith [show (y t₀ 7 - v₀ / P.thX) * Real.exp (-P.thX * (t - t₀)) + v₀ / P.thX =
    y t₀ 7 * Real.exp (-P.thX * (t - t₀)) +
      (v₀ / P.thX) * (1 - Real.exp (-P.thX * (t - t₀))) by ring]

/-- Exponential clearance `X(t) = X(t₀) exp(-θ_X (t - t₀))` of rituximab on any interval
`[t₀, t₁]` disjoint from `rituximabStandardDomain` under `rituximabDoseFn`. -/
theorem rituximab_clearance_off_standardDomain {P : TumorImmuneParameters}
    {y : ℝ → EuclideanSpace ℝ (Fin 8)} {t₀ t₁ : ℝ} (hy_cont : ContinuousOn y (Icc t₀ t₁))
    (hy_deriv : ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt y (tumorImmuneField P rituximabDoseFn t (y t)) (Icc t₀ t₁) t)
    (hdisj : Disjoint (Icc t₀ t₁) rituximabStandardDomain) :
    ∀ t ∈ Icc t₀ t₁, y t 7 = y t₀ 7 * Real.exp (-P.thX * (t - t₀)) :=
  eq_mul_exp_of_hasDerivWithinAt (θ := P.thX) (continuousOn_coord hy_cont 7) fun t ht ↦ by
    have ht_Icc : t ∈ Icc t₀ t₁ := ⟨ht.1.le, ht.2.le⟩
    have hnotMem : t ∉ rituximabStandardDomain := Set.disjoint_left.mp hdisj ht_Icc
    simpa [rituximabDoseFn_of_notMem hnotMem] using
      (hasDerivWithinAt_coord (hy_deriv t ht_Icc) 7).mono Ioo_subset_Icc_self

end Papers.arxiv_2110_01545
