module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell,
   Sebastian Walcher, "On the anti-quasi-steady-state conditions of enzyme kinetics",
   arXiv:2112.04098 (v3), https://arxiv.org/abs/2112.04098, DOI:
   https://doi.org/10.1016/j.mbs.2022.108870. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04098.MichaelisMentenModel

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Short-Term Validity of sQSSA in High-Substrate Regimes

Formalizes the transient differential-inequality and invariant-region analysis of Section 5:

1. Positive invariance of `[0, s₀] × [0, e₀]` for forward trajectories of the irreversible
   Michaelis--Menten system starting at `(s₀, 0)`.
2. Differential inequalities for `dc/dt` inside the strip `Λ = {(s, c) : 0 ≤ c ≤ e₀, ŝ ≤ s ≤ s₀}`.
3. Exponential upper envelope `c(t) ≤ L₀ (1 - exp(-λ₀ t))` for all `t ≥ 0` and lower envelope
   `c(t) ≥ L̂ (1 - exp(-λ̂ t))` while `s(τ) ∈ [ŝ, s₀]`, proved via `ODE.ode_comparison_le_of_le`.
4. Quasi-steady-state corridor bounds `L̂ ≤ e₀ s / (K_M + s) ≤ L₀` and corridor width formulas
   `L₀ - L̂ = K_M (s₀ - ŝ) e₀ / ((K_M + ŝ)(K_M + s₀))` and its specialization at `ŝ = s₀ / 2`.

## Main declarations

- `Papers.arxiv_2112_04098.mmStrip`: strip `Λ = {(s, c) : 0 ≤ c ≤ e₀ ∧ ŝ ≤ s ≤ s₀}`.
- `Papers.arxiv_2112_04098.mmDrift_snd_eq_factor`,
  `Papers.arxiv_2112_04098.mmDrift_snd_bounds_on_mmStrip`: differential inequalities on `Λ`.
- `Papers.arxiv_2112_04098.mm_box_invariant`: positive invariance of `[0, s₀] × [0, e₀]`.
- `Papers.arxiv_2112_04098.complex_upper_bound`,
  `Papers.arxiv_2112_04098.complex_lower_bound_on_strip`: exponential envelopes for `c(t)`.
- `Papers.arxiv_2112_04098.sqssCorridor_mono`,
  `Papers.arxiv_2112_04098.sqssCorridor_width`,
  `Papers.arxiv_2112_04098.sqssCorridor_width_half`: quasi-steady-state manifold width bounds.

## Source correspondence

* `main.tex`: Section 5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04098

noncomputable section

open Real Set

/-- Phase-plane strip `Λ = {(s, c) ∈ ℝ² : 0 ≤ c ≤ e₀ ∧ ŝ ≤ s ≤ s₀}`. -/
def mmStrip (e₀ sHat s₀ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ e₀ ∧ sHat ≤ p.1 ∧ p.1 ≤ s₀}

theorem mmStrip_def (e₀ sHat s₀ : ℝ) :
    mmStrip e₀ sHat s₀ = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ e₀ ∧ sHat ≤ p.1 ∧ p.1 ≤ s₀} :=
  rfl

@[simp]
theorem mem_mmStrip_iff {e₀ sHat s₀ s c : ℝ} :
    (s, c) ∈ mmStrip e₀ sHat s₀ ↔ 0 ≤ c ∧ c ≤ e₀ ∧ sHat ≤ s ∧ s ≤ s₀ :=
  Iff.rfl

/-- Factored form `(mmDrift k₁ km₁ k₂ e₀ (s, c)).2 = k₁ (e₀ - c) s - (k_{-1} + k₂) c`. -/
theorem mmDrift_snd_eq_factor (k₁ km₁ k₂ e₀ s c : ℝ) :
    (mmDrift k₁ km₁ k₂ e₀ (s, c)).2 = k₁ * (e₀ - c) * s - (km₁ + k₂) * c := by
  simp; ring

/-- Differential bounds for `dc/dt` on the strip `Λ`:
`k₁ (e₀ - c) ŝ - (k_{-1} + k₂) c ≤ dc/dt ≤ k₁ (e₀ - c) s₀ - (k_{-1} + k₂) c`. -/
theorem mmDrift_snd_bounds_on_mmStrip {k₁ km₁ k₂ e₀ sHat s₀ s c : ℝ}
    (hk₁ : 0 ≤ k₁) (hp : (s, c) ∈ mmStrip e₀ sHat s₀) :
    k₁ * (e₀ - c) * sHat - (km₁ + k₂) * c ≤ (mmDrift k₁ km₁ k₂ e₀ (s, c)).2 ∧
      (mmDrift k₁ km₁ k₂ e₀ (s, c)).2 ≤ k₁ * (e₀ - c) * s₀ - (km₁ + k₂) * c := by
  obtain ⟨_, hc_le, hs_ge, hs_le⟩ := mem_mmStrip_iff.mp hp
  have hfactor : 0 ≤ k₁ * (e₀ - c) := mul_nonneg hk₁ (sub_nonneg.mpr hc_le)
  rw [mmDrift_snd_eq_factor]
  exact ⟨sub_le_sub_right (mul_le_mul_of_nonneg_left hs_ge hfactor) _,
    sub_le_sub_right (mul_le_mul_of_nonneg_left hs_le hfactor) _⟩

/-- Positive invariance of `[0, s₀] × [0, e₀]` for forward Michaelis--Menten trajectories
starting at `(s₀, 0)` when `k₁, k₂, e₀, s₀ ≥ 0` and `k_{-1} ≥ 0`. -/
theorem mm_box_invariant {k₁ km₁ k₂ e₀ s₀ T : ℝ}
    (hk₁ : 0 ≤ k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀)
    (_hT : 0 ≤ T) {s c : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc 0 T)) (hc_cont : ContinuousOn c (Icc 0 T))
    (hsol : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ (s τ, c τ)) (mmDrift k₁ km₁ k₂ e₀ (s t, c t)) t)
    (hs_init : s 0 = s₀) (hc_init : c 0 = 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ s t ∧ s t ≤ s₀ ∧ 0 ≤ c t ∧ c t ≤ e₀ := by
  -- Step 1: Lower bounds `0 ≤ s t` and `0 ≤ c t` via linear comparison on `s` and `c`
  have hs_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt s (-k₁ * e₀ * s t + (k₁ * s t + km₁) * c t) t := fun t ht ↦
    (hsol t ht).fst
  have hc_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt c (k₁ * e₀ * s t - (k₁ * s t + km₁ + k₂) * c t) t := fun t ht ↦
    (hsol t ht).snd
  have hsum_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ s τ + c τ) (-k₂ * c t) t := by
    intro t ht
    convert (hs_deriv t ht).add (hc_deriv t ht) using 1
    ring
  have hs_bdd : ∃ Ms ≥ 0, ∀ t ∈ Icc 0 T, |s t| ≤ Ms := by
    obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
    exact ⟨max Ms 0, le_max_right _ _, fun t ht ↦ (hMs t ht).trans (le_max_left _ _)⟩
  have hc_bdd : ∃ Mc ≥ 0, ∀ t ∈ Icc 0 T, |c t| ≤ Mc := by
    obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
    exact ⟨max Mc 0, le_max_right _ _, fun t ht ↦ (hMc t ht).trans (le_max_left _ _)⟩
  obtain ⟨Ms, hMs_nonneg, hMs⟩ := hs_bdd
  obtain ⟨Mc, hMc_nonneg, hMc⟩ := hc_bdd
  have hmin_sq_deriv : ∀ {u : ℝ → ℝ} {u' t : ℝ},
      HasDerivAt u u' t →
      HasDerivAt (fun τ ↦ (min (u τ) 0) ^ 2) (2 * min (u t) 0 * u') t := by
    intro u u' t hu
    rcases lt_trichotomy (u t) 0 with hlt | heq | hgt
    · have hev : (fun τ ↦ (min (u τ) 0) ^ 2) =ᶠ[nhds t] (fun τ ↦ (u τ) ^ 2) := by
        filter_upwards [hu.continuousAt.tendsto.eventually (gt_mem_nhds hlt)] with τ hτ
        simp [min_eq_left hτ.le]
      rw [min_eq_left hlt.le]
      exact ((hu.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hev
    · rw [heq, min_self, mul_zero, zero_mul]
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      have h1 : ∀ᶠ h : ℝ in nhds 0, ‖u (t + h) - u t - h • u'‖ ≤ 1 * ‖h‖ :=
        (hasDerivAt_iff_isLittleO_nhds_zero.mp hu).def zero_lt_one
      have h2 : ∀ᶠ h : ℝ in nhds 0, ‖h‖ < ε / ((|u'| + 1) ^ 2) :=
        Metric.eventually_nhds_iff_ball.mpr ⟨ε / ((|u'| + 1) ^ 2),
          div_pos hε (sq_pos_of_pos (by positivity)), fun h hh ↦ by simpa using hh⟩
      filter_upwards [h1, h2] with h hh1 hh2
      rw [heq, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hh1
      simp only [heq, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
      have hub : |u (t + h)| ≤ (|u'| + 1) * |h| := by
        have htri : |u (t + h)| ≤ |u (t + h) - h * u'| + |h * u'| := by
          simpa using abs_add_le (u (t + h) - h * u') (h * u')
        have habs_hu : |h * u'| = |u'| * |h| := by rw [abs_mul, mul_comm]
        linarith
      have hmin_abs : |min (u (t + h)) 0| ≤ |u (t + h)| := by
        rcases le_total (u (t + h)) 0 with hle | hge
        · simp [min_eq_left hle]
        · simp [min_eq_right hge]
      have hsq_le : |min (u (t + h)) 0 ^ 2| ≤ ((|u'| + 1) ^ 2 * |h|) * |h| := by
        rw [abs_pow]
        calc |min (u (t + h)) 0| ^ 2
            ≤ |u (t + h)| ^ 2 := by nlinarith [abs_nonneg (min (u (t + h)) 0)]
          _ ≤ ((|u'| + 1) * |h|) ^ 2 := by nlinarith [abs_nonneg (u (t + h))]
          _ = ((|u'| + 1) ^ 2 * |h|) * |h| := by ring
      have hcoeff : (|u'| + 1) ^ 2 * |h| ≤ ε := by
        have hlt_eps : (|u'| + 1) ^ 2 * |h| < ε :=
          (lt_div_iff₀' (sq_pos_of_pos (by positivity))).mp hh2
        exact hlt_eps.le
      exact hsq_le.trans (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg h))
    · have hev : (fun τ ↦ (min (u τ) 0) ^ 2) =ᶠ[nhds t] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hu.continuousAt.tendsto.eventually (lt_mem_nhds hgt)] with τ hτ
        simp [min_eq_right hτ.le]
      rw [min_eq_right hgt.le, mul_zero, zero_mul]
      exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev
  have hmax_sq_deriv : ∀ {u : ℝ → ℝ} {u' t : ℝ},
      HasDerivAt u u' t →
      HasDerivAt (fun τ ↦ (max (u τ) 0) ^ 2) (2 * max (u t) 0 * u') t := by
    intro u u' t hu
    have heq_fn : (fun τ ↦ (max (u τ) 0) ^ 2) = (fun τ ↦ (min (-u τ) 0) ^ 2) := by
      ext τ
      have hneg : min (-u τ) 0 = -max (u τ) 0 := by
        rcases le_total (u τ) 0 with hle | hge
        · simp [max_eq_right hle, min_eq_right (neg_nonneg.mpr hle)]
        · simp [max_eq_left hge, min_eq_left (neg_nonpos.mpr hge)]
      rw [hneg, neg_sq]
    rw [heq_fn]
    have hneg_val : min (-u t) 0 = -max (u t) 0 := by
      rcases le_total (u t) 0 with hle | hge
      · simp [max_eq_right hle, min_eq_right (neg_nonneg.mpr hle)]
      · simp [max_eq_left hge, min_eq_left (neg_nonpos.mpr hge)]
    have hres := hmin_sq_deriv hu.neg
    dsimp only [Pi.neg_apply] at hres
    rw [hneg_val] at hres
    exact hres.congr_deriv (by ring)
  let E : ℝ → ℝ := fun τ ↦
    (min (s τ) 0) ^ 2 + (min (c τ) 0) ^ 2 + (max (c τ - e₀) 0) ^ 2
  let E' : ℝ → ℝ := fun τ ↦
    2 * min (s τ) 0 * (-k₁ * e₀ * s τ + (k₁ * s τ + km₁) * c τ) +
    2 * min (c τ) 0 * (k₁ * e₀ * s τ - (k₁ * s τ + km₁ + k₂) * c τ) +
    2 * max (c τ - e₀) 0 * (k₁ * e₀ * s τ - (k₁ * s τ + km₁ + k₂) * c τ)
  let K : ℝ := 5 * k₁ * Ms + k₁ * e₀ + 3 * km₁ + 2 * k₂
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    ContinuousOn.add
      (ContinuousOn.add
        (ContinuousOn.pow ((continuous_id.min continuous_const).comp_continuousOn hs_cont) 2)
        (ContinuousOn.pow ((continuous_id.min continuous_const).comp_continuousOn hc_cont) 2))
      (ContinuousOn.pow
        ((continuous_id.max continuous_const).comp_continuousOn
          (ContinuousOn.sub hc_cont continuousOn_const)) 2)
  have hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t := by
    intro t ht
    exact ((hmin_sq_deriv (hs_deriv t ht)).add (hmin_sq_deriv (hc_deriv t ht))).add
      (hmax_sq_deriv ((hc_deriv t ht).sub_const e₀))
  have hE_bound : ∀ t ∈ Ioo 0 T, E' t ≤ K * E t := by
    intro t ht
    have ht_icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hst_abs : |s t| ≤ Ms := hMs t ht_icc
    have hterm1 : 2 * min (s t) 0 * (-k₁ * e₀ * s t + (k₁ * s t + km₁) * c t) ≤
        (k₁ * Ms + km₁) * ((min (s t) 0) ^ 2 + (min (c t) 0) ^ 2 + (max (c t - e₀) 0) ^ 2) := by
      rcases le_total 0 (s t) with hs_ge | hs_le
      · rw [min_eq_right hs_ge, mul_zero, zero_mul]
        positivity [sq_nonneg (min (c t) 0), sq_nonneg (max (c t - e₀) 0)]
      · have hmin_s : min (s t) 0 = s t := min_eq_left hs_le
        have hns : 0 ≤ -s t := neg_nonneg.mpr hs_le
        have hns_le_Ms : -s t ≤ Ms := by linarith [neg_abs_le (s t)]
        rw [hmin_s]
        have hsplit : 2 * s t * (-k₁ * e₀ * s t + (k₁ * s t + km₁) * c t) =
            2 * k₁ * (-s t) * (-s t) * (c t - e₀) + 2 * km₁ * (-s t) * (-c t) := by ring
        rw [hsplit]
        have hp1 : 2 * k₁ * (-s t) * (-s t) * (c t - e₀) ≤
            k₁ * Ms * (s t ^ 2 + (max (c t - e₀) 0) ^ 2) := by
          rcases le_total (c t) e₀ with hc_le_e | hc_ge_e
          · have hnonpos : 2 * k₁ * (-s t) * (-s t) * (c t - e₀) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc_le_e)
            exact hnonpos.trans (by positivity [sq_nonneg (s t), sq_nonneg (max (c t - e₀) 0)])
          · have hmax_c : max (c t - e₀) 0 = c t - e₀ := max_eq_left (sub_nonneg.mpr hc_ge_e)
            have hce : 0 ≤ c t - e₀ := sub_nonneg.mpr hc_ge_e
            rw [hmax_c]
            have htwo : 2 * (-s t) * (c t - e₀) ≤ s t ^ 2 + (c t - e₀) ^ 2 := by
              nlinarith [sq_nonneg (-s t - (c t - e₀))]
            calc 2 * k₁ * (-s t) * (-s t) * (c t - e₀)
                = (k₁ * (-s t)) * (2 * (-s t) * (c t - e₀)) := by ring
              _ ≤ (k₁ * Ms) * (2 * (-s t) * (c t - e₀)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hns_le_Ms hk₁)
                    (by positivity)
              _ ≤ k₁ * Ms * (s t ^ 2 + (c t - e₀) ^ 2) :=
                  mul_le_mul_of_nonneg_left htwo (by positivity)
        have hp2 : 2 * km₁ * (-s t) * (-c t) ≤ km₁ * (s t ^ 2 + (min (c t) 0) ^ 2) := by
          rcases le_total 0 (c t) with hc_ge | hc_le
          · have hnonpos : 2 * km₁ * (-s t) * (-c t) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hc_ge)
            exact hnonpos.trans (by positivity [sq_nonneg (s t), sq_nonneg (min (c t) 0)])
          · rw [min_eq_left hc_le]
            have htwo : 2 * (-s t) * (-c t) ≤ s t ^ 2 + c t ^ 2 := by
              nlinarith [sq_nonneg (-s t - (-c t))]
            calc 2 * km₁ * (-s t) * (-c t) = km₁ * (2 * (-s t) * (-c t)) := by ring
              _ ≤ km₁ * (s t ^ 2 + c t ^ 2) := mul_le_mul_of_nonneg_left htwo hkm₁
        have hsq_nonneg : 0 ≤ (min (c t) 0) ^ 2 ∧ 0 ≤ (max (c t - e₀) 0) ^ 2 :=
          ⟨sq_nonneg _, sq_nonneg _⟩
        have hstep1 : k₁ * Ms * (s t ^ 2 + (max (c t - e₀) 0) ^ 2) ≤
            k₁ * Ms * (s t ^ 2 + (min (c t) 0) ^ 2 + (max (c t - e₀) 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hstep2 : km₁ * (s t ^ 2 + (min (c t) 0) ^ 2) ≤
            km₁ * (s t ^ 2 + (min (c t) 0) ^ 2 + (max (c t - e₀) 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hkm₁
        linarith
    have hterm2 : 2 * min (c t) 0 * (k₁ * e₀ * s t - (k₁ * s t + km₁ + k₂) * c t) ≤
        (k₁ * e₀ + 2 * (k₁ * Ms + km₁ + k₂)) *
          ((min (s t) 0) ^ 2 + (min (c t) 0) ^ 2 + (max (c t - e₀) 0) ^ 2) := by
      rcases le_total 0 (c t) with hc_ge | hc_le
      · rw [min_eq_right hc_ge, mul_zero, zero_mul]
        positivity [sq_nonneg (min (s t) 0), sq_nonneg (max (c t - e₀) 0)]
      · have hmin_c : min (c t) 0 = c t := min_eq_left hc_le
        have hnc : 0 ≤ -c t := neg_nonneg.mpr hc_le
        rw [hmin_c]
        have hsplit : 2 * c t * (k₁ * e₀ * s t - (k₁ * s t + km₁ + k₂) * c t) =
            2 * k₁ * e₀ * (-c t) * (-s t) - 2 * (k₁ * s t + km₁ + k₂) * c t ^ 2 := by ring
        rw [hsplit]
        have hp1 : 2 * k₁ * e₀ * (-c t) * (-s t) ≤
            k₁ * e₀ * ((min (s t) 0) ^ 2 + c t ^ 2) := by
          rcases le_total 0 (s t) with hs_ge | hs_le
          · have hnonpos : 2 * k₁ * e₀ * (-c t) * (-s t) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hs_ge)
            exact hnonpos.trans (by positivity [sq_nonneg (min (s t) 0), sq_nonneg (c t)])
          · rw [min_eq_left hs_le]
            have htwo : 2 * (-c t) * (-s t) ≤ s t ^ 2 + c t ^ 2 := by
              nlinarith [sq_nonneg (-c t - (-s t))]
            calc 2 * k₁ * e₀ * (-c t) * (-s t) = (k₁ * e₀) * (2 * (-c t) * (-s t)) := by ring
              _ ≤ (k₁ * e₀) * (s t ^ 2 + c t ^ 2) :=
                  mul_le_mul_of_nonneg_left htwo (by positivity)
        have hp2 : -2 * (k₁ * s t + km₁ + k₂) * c t ^ 2 ≤
            2 * (k₁ * Ms + km₁ + k₂) * c t ^ 2 := by
          have habs : -(k₁ * s t + km₁ + k₂) ≤ k₁ * Ms + km₁ + k₂ := by
            nlinarith [neg_abs_le (s t)]
          calc -2 * (k₁ * s t + km₁ + k₂) * c t ^ 2
              = 2 * (-(k₁ * s t + km₁ + k₂)) * c t ^ 2 := by ring
            _ ≤ 2 * (k₁ * Ms + km₁ + k₂) * c t ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hsq_nonneg : 0 ≤ (min (s t) 0) ^ 2 ∧ 0 ≤ (max (c t - e₀) 0) ^ 2 :=
          ⟨sq_nonneg _, sq_nonneg _⟩
        have hstep1 : k₁ * e₀ * ((min (s t) 0) ^ 2 + c t ^ 2) ≤
            k₁ * e₀ * ((min (s t) 0) ^ 2 + c t ^ 2 + (max (c t - e₀) 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hstep2 : 2 * (k₁ * Ms + km₁ + k₂) * c t ^ 2 ≤
            2 * (k₁ * Ms + km₁ + k₂) * ((min (s t) 0) ^ 2 + c t ^ 2 + (max (c t - e₀) 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (c t)]) (by positivity)
        linarith
    have hterm3 : 2 * max (c t - e₀) 0 * (k₁ * e₀ * s t - (k₁ * s t + km₁ + k₂) * c t) ≤
        2 * k₁ * Ms * ((min (s t) 0) ^ 2 + (min (c t) 0) ^ 2 + (max (c t - e₀) 0) ^ 2) := by
      rcases le_total (c t) e₀ with hc_le_e | hc_ge_e
      · rw [max_eq_right (sub_nonpos.mpr hc_le_e), mul_zero, zero_mul]
        positivity [sq_nonneg (min (s t) 0), sq_nonneg (min (c t) 0)]
      · have hmax_c : max (c t - e₀) 0 = c t - e₀ := max_eq_left (sub_nonneg.mpr hc_ge_e)
        have hce : 0 ≤ c t - e₀ := sub_nonneg.mpr hc_ge_e
        have hc_nonneg : 0 ≤ c t := by linarith
        rw [hmax_c]
        have hsplit : 2 * (c t - e₀) * (k₁ * e₀ * s t - (k₁ * s t + km₁ + k₂) * c t) =
            -2 * k₁ * s t * (c t - e₀) ^ 2 - 2 * (km₁ + k₂) * c t * (c t - e₀) := by ring
        rw [hsplit]
        have hp1 : -2 * k₁ * s t * (c t - e₀) ^ 2 ≤ 2 * k₁ * Ms * (c t - e₀) ^ 2 := by
          have habs : -s t ≤ Ms := by linarith [neg_abs_le (s t)]
          calc -2 * k₁ * s t * (c t - e₀) ^ 2
              = 2 * k₁ * (-s t) * (c t - e₀) ^ 2 := by ring
            _ ≤ 2 * k₁ * Ms * (c t - e₀) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by positivity))
                  (sq_nonneg _)
        have hp2 : -2 * (km₁ + k₂) * c t * (c t - e₀) ≤ 0 := by
          have hpos : 0 ≤ 2 * (km₁ + k₂) * c t * (c t - e₀) := by positivity
          linarith
        have hsq_nonneg : 0 ≤ (min (s t) 0) ^ 2 ∧ 0 ≤ (min (c t) 0) ^ 2 :=
          ⟨sq_nonneg _, sq_nonneg _⟩
        have hstep1 : 2 * k₁ * Ms * (c t - e₀) ^ 2 ≤
            2 * k₁ * Ms * ((min (s t) 0) ^ 2 + (min (c t) 0) ^ 2 + (c t - e₀) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (c t - e₀)]) (by positivity)
        linarith
    have hE_nonneg : 0 ≤ (min (s t) 0) ^ 2 + (min (c t) 0) ^ 2 + (max (c t - e₀) 0) ^ 2 := by
      positivity [sq_nonneg (min (s t) 0), sq_nonneg (min (c t) 0), sq_nonneg (max (c t - e₀) 0)]
    have hK_eq : (k₁ * Ms + km₁) + (k₁ * e₀ + 2 * (k₁ * Ms + km₁ + k₂)) + 2 * k₁ * Ms = K := by
      dsimp [K]; ring
    calc E' t
        ≤ ((k₁ * Ms + km₁) + (k₁ * e₀ + 2 * (k₁ * Ms + km₁ + k₂)) + 2 * k₁ * Ms) * E t := by
          dsimp [E', E]; linarith [hterm1, hterm2, hterm3]
      _ = K * E t := by rw [hK_eq]
  have hE_le_zero : ∀ t ∈ Icc 0 T, E t ≤ 0 :=
    ODE.ode_comparison_le_of_le (F := fun _ y ↦ K * y) hK_nonneg hE_cont continuousOn_const
      hE_deriv (fun _ _ ↦ hasDerivAt_const _ 0)
      (fun _ _ y₁ y₂ hy ↦ by nlinarith [sub_nonneg.mpr hy])
      hE_bound (fun _ _ ↦ by simp)
      (by simp [E, hs_init, hc_init, min_eq_right hs₀, he₀])
  have hsc_le : ∀ t ∈ Icc 0 T, s t + c t ≤ s₀ := by
    refine ODE.ode_comparison_le_of_le (F := fun _ _ ↦ (0 : ℝ)) le_rfl
      (hs_cont.add hc_cont) continuousOn_const
      hsum_deriv (fun t _ ↦ hasDerivAt_const t s₀)
      (fun _ _ _ _ _ ↦ by norm_num) ?_ (fun _ _ ↦ le_rfl)
      (by simp [hs_init, hc_init])
    intro t ht
    have hEt := hE_le_zero t (Ioo_subset_Icc_self ht)
    have hc_nonneg : 0 ≤ c t := by
      have hmin_sq : (min (c t) 0) ^ 2 ≤ 0 := by
        dsimp [E] at hEt
        nlinarith [sq_nonneg (min (s t) 0), sq_nonneg (max (c t - e₀) 0)]
      have hmin0 : min (c t) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hmin_sq (sq_nonneg _))
      exact min_eq_right_iff.mp hmin0
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk₂) hc_nonneg
  intro t ht
  have hEt := hE_le_zero t ht
  have hs_nonneg : 0 ≤ s t := by
    have hmin_sq : (min (s t) 0) ^ 2 ≤ 0 := by
      dsimp [E] at hEt
      nlinarith [sq_nonneg (min (c t) 0), sq_nonneg (max (c t - e₀) 0)]
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp (le_antisymm hmin_sq (sq_nonneg _)))
  have hc_nonneg : 0 ≤ c t := by
    have hmin_sq : (min (c t) 0) ^ 2 ≤ 0 := by
      dsimp [E] at hEt
      nlinarith [sq_nonneg (min (s t) 0), sq_nonneg (max (c t - e₀) 0)]
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp (le_antisymm hmin_sq (sq_nonneg _)))
  have hc_le_e₀ : c t ≤ e₀ := by
    have hmax_sq : (max (c t - e₀) 0) ^ 2 ≤ 0 := by
      dsimp [E] at hEt
      nlinarith [sq_nonneg (min (s t) 0), sq_nonneg (min (c t) 0)]
    have hmax0 : max (c t - e₀) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hmax_sq (sq_nonneg _))
    exact sub_nonpos.mp (max_eq_right_iff.mp hmax0)
  exact ⟨hs_nonneg, by linarith [hsc_le t ht], hc_nonneg, hc_le_e₀⟩

/-- **Upper exponential envelope for complex concentration**:
`c(t) ≤ (e₀ s₀ / (K_M + s₀)) (1 - exp(-λ₀ t))` for all `t ∈ [0, T]` with
`λ₀ = k_{-1} + k₂ + k₁ s₀`. -/
theorem complex_upper_bound {k₁ km₁ k₂ e₀ s₀ T : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀) (hs₀ : 0 ≤ s₀)
    (hT : 0 ≤ T) {s c : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc 0 T)) (hc_cont : ContinuousOn c (Icc 0 T))
    (hsol : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ (s τ, c τ)) (mmDrift k₁ km₁ k₂ e₀ (s t, c t)) t)
    (hs_init : s 0 = s₀) (hc_init : c 0 = 0) :
    let lam₀ := km₁ + k₂ + k₁ * s₀
    ∀ t ∈ Icc 0 T,
      c t ≤ (e₀ * s₀ / (michaelisConst k₁ km₁ k₂ + s₀)) * (1 - Real.exp (-lam₀ * t)) := by
  intro lam₀
  have hbox := mm_box_invariant hk₁.le hkm₁ hk₂.le he₀ hs₀ hT hs_cont hc_cont hsol hs_init hc_init
  have hlam₀_pos : 0 < lam₀ := by dsimp [lam₀]; positivity
  have hKM_pos : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  let u : ℝ → ℝ := fun τ ↦
    (e₀ * s₀ / (michaelisConst k₁ km₁ k₂ + s₀)) * (1 - Real.exp (-lam₀ * τ))
  have hu_ode : ∀ τ : ℝ, HasDerivAt u (k₁ * (e₀ - u τ) * s₀ - (km₁ + k₂) * u τ) τ := by
    intro τ
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam₀ * t)) (-lam₀ * Real.exp (-lam₀ * τ)) τ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -lam₀ * t) (-lam₀) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-lam₀)
      exact ((Real.hasDerivAt_exp (-lam₀ * τ)).comp τ hlin).congr_deriv (by ring)
    have h1 : HasDerivAt u
        ((e₀ * s₀ / (michaelisConst k₁ km₁ k₂ + s₀)) * (lam₀ * Real.exp (-lam₀ * τ))) τ :=
      ((hexp.const_sub 1).const_mul (e₀ * s₀ / (michaelisConst k₁ km₁ k₂ + s₀))).congr_deriv
        (by ring)
    refine h1.congr_deriv ?_
    dsimp [u, lam₀]
    rw [michaelisConst_def]
    field_simp [hk₁.ne', hKM_pos.ne']
    ring
  refine ODE.ode_comparison_le_of_le (F := fun _ y ↦ k₁ * (e₀ - y) * s₀ - (km₁ + k₂) * y)
    le_rfl hc_cont (fun τ _ ↦ (hu_ode τ).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hsol t ht).snd)
    (fun t _ ↦ hu_ode t) ?_ ?_ (fun t _ ↦ le_rfl)
    (by simp [hc_init])
  · intro _ _ y₁ y₂ hy
    have hcoeff : 0 ≤ k₁ * s₀ + km₁ + k₂ := by positivity
    nlinarith
  · intro t ht
    obtain ⟨hs_nonneg, hs_le, hc_nonneg, hc_le⟩ := hbox t (Ioo_subset_Icc_self ht)
    exact (mmDrift_snd_bounds_on_mmStrip (sHat := 0) hk₁.le
      ⟨hc_nonneg, hc_le, hs_nonneg, hs_le⟩).2

/-- **Lower exponential envelope for complex concentration on `Λ`**:
whenever `(s(τ), c(τ)) ∈ Λ` for all `τ ∈ [0, t]`,
`c(t) ≥ (e₀ ŝ / (K_M + ŝ)) (1 - exp(-λ̂ t))` where `λ̂ = k₁ ŝ + k_{-1} + k₂`. -/
theorem complex_lower_bound_on_strip {k₁ km₁ k₂ e₀ sHat s₀ T : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (_he₀ : 0 ≤ e₀) (hsHat : 0 ≤ sHat)
    (_hT : 0 ≤ T) {s c : ℝ → ℝ}
    (hc_cont : ContinuousOn c (Icc 0 T))
    (hsol : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun τ ↦ (s τ, c τ)) (mmDrift k₁ km₁ k₂ e₀ (s t, c t)) t)
    (hc_init : c 0 = 0)
    (hstrip : ∀ t ∈ Icc 0 T, (s t, c t) ∈ mmStrip e₀ sHat s₀) :
    let lamHat := k₁ * sHat + km₁ + k₂
    ∀ t ∈ Icc 0 T,
      (e₀ * sHat / (michaelisConst k₁ km₁ k₂ + sHat)) * (1 - Real.exp (-lamHat * t)) ≤ c t := by
  intro lamHat
  have hlamHat_pos : 0 < lamHat := by dsimp [lamHat]; positivity
  have hKM_pos : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  let l : ℝ → ℝ := fun τ ↦
    (e₀ * sHat / (michaelisConst k₁ km₁ k₂ + sHat)) * (1 - Real.exp (-lamHat * τ))
  have hl_ode : ∀ τ : ℝ, HasDerivAt l (k₁ * (e₀ - l τ) * sHat - (km₁ + k₂) * l τ) τ := by
    intro τ
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lamHat * t))
        (-lamHat * Real.exp (-lamHat * τ)) τ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -lamHat * t) (-lamHat) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-lamHat)
      exact ((Real.hasDerivAt_exp (-lamHat * τ)).comp τ hlin).congr_deriv (by ring)
    have h1 : HasDerivAt l
        ((e₀ * sHat / (michaelisConst k₁ km₁ k₂ + sHat)) * (lamHat * Real.exp (-lamHat * τ))) τ :=
      ((hexp.const_sub 1).const_mul (e₀ * sHat / (michaelisConst k₁ km₁ k₂ + sHat))).congr_deriv
        (by ring)
    refine h1.congr_deriv ?_
    dsimp [l, lamHat]
    rw [michaelisConst_def]
    field_simp [hk₁.ne', hKM_pos.ne']
    ring
  refine ODE.ode_comparison_le_of_le (F := fun _ y ↦ k₁ * (e₀ - y) * sHat - (km₁ + k₂) * y)
    le_rfl (fun τ _ ↦ (hl_ode τ).continuousAt.continuousWithinAt) hc_cont
    (fun t _ ↦ hl_ode t)
    (fun t ht ↦ (hsol t ht).snd) ?_ (fun t _ ↦ le_rfl) ?_
    (by simp [hc_init])
  · intro _ _ y₁ y₂ hy
    have hcoeff : 0 ≤ k₁ * sHat + km₁ + k₂ := by positivity
    nlinarith
  · intro t ht
    exact (mmDrift_snd_bounds_on_mmStrip hk₁.le (hstrip t (Ioo_subset_Icc_self ht))).1

/-- Monotonicity of the sQSS manifold height `L̂ ≤ e₀ s / (K_M + s) ≤ L₀` for `0 ≤ ŝ ≤ s ≤ s₀`. -/
theorem sqssCorridor_mono {k₁ km₁ k₂ e₀ sHat s s₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (he₀ : 0 ≤ e₀)
    (hsHat : 0 ≤ sHat) (hs_ge : sHat ≤ s) (hs_le : s ≤ s₀) :
    sqssManifold k₁ km₁ k₂ e₀ sHat ≤ sqssManifold k₁ km₁ k₂ e₀ s ∧
      sqssManifold k₁ km₁ k₂ e₀ s ≤ sqssManifold k₁ km₁ k₂ e₀ s₀ := by
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hkm₁ hk₂
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      sqssManifold k₁ km₁ k₂ e₀ a ≤ sqssManifold k₁ km₁ k₂ e₀ b := by
    intro a b ha hab
    rw [sqssManifold_def, sqssManifold_def,
      div_le_div_iff₀ (by linarith) (by linarith)]
    have hprod : 0 ≤ e₀ * michaelisConst k₁ km₁ k₂ * (b - a) := by positivity
    linarith
  exact ⟨hmono sHat s hsHat hs_ge, hmono s s₀ (by linarith) hs_le⟩

/-- Corridor width `L₀ - L̂ = K_M (s₀ - ŝ) e₀ / ((K_M + ŝ)(K_M + s₀))`. -/
theorem sqssCorridor_width {k₁ km₁ k₂ e₀ sHat s₀ : ℝ}
    (hdHat : michaelisConst k₁ km₁ k₂ + sHat ≠ 0)
    (hd₀ : michaelisConst k₁ km₁ k₂ + s₀ ≠ 0) :
    sqssManifold k₁ km₁ k₂ e₀ s₀ - sqssManifold k₁ km₁ k₂ e₀ sHat =
      michaelisConst k₁ km₁ k₂ * (s₀ - sHat) * e₀ /
        ((michaelisConst k₁ km₁ k₂ + sHat) * (michaelisConst k₁ km₁ k₂ + s₀)) := by
  rw [sqssManifold_def, sqssManifold_def]
  field_simp [hdHat, hd₀]
  ring

/-- At `ŝ = s₀ / 2`, the corridor width satisfies
`L₀ - L̂ = L₀ * K_M / (2 (K_M + ŝ))`. -/
theorem sqssCorridor_width_half {k₁ km₁ k₂ e₀ s₀ : ℝ}
    (hdHat : michaelisConst k₁ km₁ k₂ + s₀ / 2 ≠ 0)
    (hd₀ : michaelisConst k₁ km₁ k₂ + s₀ ≠ 0) :
    sqssManifold k₁ km₁ k₂ e₀ s₀ - sqssManifold k₁ km₁ k₂ e₀ (s₀ / 2) =
      sqssManifold k₁ km₁ k₂ e₀ s₀ *
        (michaelisConst k₁ km₁ k₂ / (2 * (michaelisConst k₁ km₁ k₂ + s₀ / 2))) := by
  rw [sqssCorridor_width hdHat hd₀, sqssManifold_def]
  field_simp [hdHat, hd₀]
  ring

end

end Papers.arxiv_2112_04098
