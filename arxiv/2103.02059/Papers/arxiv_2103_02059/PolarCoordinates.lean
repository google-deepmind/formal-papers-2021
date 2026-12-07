module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2103_02059.Formulations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polar Coordinate Formulation and Bearing-Angle ODE Repair

This module formalizes the polar coordinate formulation `(r, β)` from Section 4 of
C. Yalçın Kaya, *Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`), proving
the exact differential equations `ṙ = v cos(β - θ)`,
`β̇ = (v / r) sin(θ - β) = -(v / r) sin(β - θ)`, and the polar Fisher integrand formulas, together
with global `C¹` polar lifts along any `(P3)`-admissible trajectory and a genuine
`(P3)`-admissible counterexample to the Section 4 sign of `β̇`.

## Main declarations

* `Papers.arxiv_2103_02059.polarRadius`, `Papers.arxiv_2103_02059.polarRadius_hasDerivAt`,
  `Papers.arxiv_2103_02059.polarBearing_hasDerivAt`,
  `Papers.arxiv_2103_02059.arctan2_hasDerivAt_of_pos`,
  `Papers.arxiv_2103_02059.polar_fisherIntegrands_eq`,
  `Papers.arxiv_2103_02059.exists_polar_lift_of_isAdmissibleP3`: polar coordinate dynamics and
  Fisher integrands.
* `Papers.arxiv_2103_02059.polar_beta_sign_counterexample`: counterexample to the Section 4
  sign of `β̇`.

## Source correspondence

* `bot6.tex`, Section 4 (polar coordinate formulation, radial and
  bearing-angle ODEs, and polar Fisher information matrix integrands in
  `polar_fisherIntegrands_eq` and `exists_polar_lift_of_isAdmissibleP3`).

## Formalization Notes

* Section 4 (`bot6.tex`, polar coordinate ODE for `β`): the source writes
  `β̇(t) = (v / r(t)) sin(β(t) - θ(t))`, omitting the minus sign (`-(v / r(t)) sin(β(t) - θ(t))`
  `= (v / r(t)) sin(θ(t) - β(t))`). See `polar_beta_sign_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2103_02059

/-! ### Polar coordinate formulation (Section 4) -/

section PolarCoordinates

/-- Polar radial distance `r(t) = √(x(t)² + y(t)²)` from the stationary target. -/
def polarRadius (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  √(x t ^ 2 + y t ^ 2)

/-- Definitional unfolding of `polarRadius`. -/
theorem polarRadius_def (x y : ℝ → ℝ) (t : ℝ) :
    polarRadius x y t = √(x t ^ 2 + y t ^ 2) := rfl

/-- Strictly positive polar radius whenever `x(t)² + y(t)² ≠ 0`. -/
theorem polarRadius_pos {x y : ℝ → ℝ} {t : ℝ} (hnc : x t ^ 2 + y t ^ 2 ≠ 0) :
    0 < polarRadius x y t :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hnc))

/-- Square of the polar radius: `r(t)² = x(t)² + y(t)²`. -/
theorem polarRadius_sq {x y : ℝ → ℝ} (t : ℝ) :
    polarRadius x y t ^ 2 = x t ^ 2 + y t ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Derivative of the polar radius `r(t) = √(x(t)² + y(t)²)`: `ṙ(t) = v cos(β - θ)`. -/
theorem polarRadius_hasDerivAt {x y : ℝ → ℝ} {t v θ r β : ℝ}
    (hx : HasDerivAt x (v * Real.cos θ) t) (hy : HasDerivAt y (v * Real.sin θ) t)
    (hr_pos : 0 < r) (hxr : x t = r * Real.cos β) (hyr : y t = r * Real.sin β) :
    HasDerivAt (polarRadius x y) (v * Real.cos (β - θ)) t := by
  have hsq : HasDerivAt (fun τ ↦ x τ ^ 2 + y τ ^ 2)
      (2 * x t * (v * Real.cos θ) + 2 * y t * (v * Real.sin θ)) t := by
    have h1 : HasDerivAt (fun τ ↦ x τ ^ 2) (2 * x t * (v * Real.cos θ)) t := by
      convert hx.pow 2 using 1
      norm_num
    have h2 : HasDerivAt (fun τ ↦ y τ ^ 2) (2 * y t * (v * Real.sin θ)) t := by
      convert hy.pow 2 using 1
      norm_num
    exact h1.add h2
  have hr_eq : x t ^ 2 + y t ^ 2 = r ^ 2 := by
    rw [hxr, hyr]
    calc (r * Real.cos β) ^ 2 + (r * Real.sin β) ^ 2
      _ = r ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  have hr2_pos : 0 < x t ^ 2 + y t ^ 2 := by rw [hr_eq]; positivity
  have hsqrt : HasDerivAt (polarRadius x y)
      (1 / (2 * √(x t ^ 2 + y t ^ 2)) *
        (2 * x t * (v * Real.cos θ) + 2 * y t * (v * Real.sin θ))) t :=
    (Real.hasDerivAt_sqrt hr2_pos.ne').comp t hsq
  have hsqrt_eq : √(x t ^ 2 + y t ^ 2) = r := by
    rw [hr_eq, Real.sqrt_sq hr_pos.le]
  refine hsqrt.congr_deriv ?_
  rw [hsqrt_eq, hxr, hyr, Real.cos_sub]
  field_simp [hr_pos.ne']

/-- Corrected polar bearing-angle ODE identity: if `x = r cos β`, `y = r sin β` with `r > 0`
and `ẋ = v cos θ`, `ẏ = v sin θ`, then `β̇ = (v / r) sin(θ - β) = -(v / r) sin(β - θ)`. -/
theorem polarBearing_hasDerivAt {x y β : ℝ → ℝ} {t v θ r dβ : ℝ}
    (hx : HasDerivAt x (v * Real.cos θ) t) (hy : HasDerivAt y (v * Real.sin θ) t)
    (hβ : HasDerivAt β dβ t) (hr_pos : 0 < r)
    (hxr : ∀ τ, x τ = polarRadius x y τ * Real.cos (β τ))
    (hyr : ∀ τ, y τ = polarRadius x y τ * Real.sin (β τ))
    (hrt : polarRadius x y t = r) :
    dβ = (v / r) * Real.sin (θ - β t) ∧ dβ = -(v / r) * Real.sin (β t - θ) := by
  have hr_deriv := polarRadius_hasDerivAt hx hy hr_pos
    (hrt ▸ hxr t) (hrt ▸ hyr t)
  have hx_prod : HasDerivAt (fun τ ↦ polarRadius x y τ * Real.cos (β τ))
      ((v * Real.cos (β t - θ)) * Real.cos (β t) +
        r * (-Real.sin (β t) * dβ)) t := by
    rw [← hrt]
    exact hr_deriv.mul ((Real.hasDerivAt_cos (β t)).comp t hβ)
  have hy_prod : HasDerivAt (fun τ ↦ polarRadius x y τ * Real.sin (β τ))
      ((v * Real.cos (β t - θ)) * Real.sin (β t) +
        r * (Real.cos (β t) * dβ)) t := by
    rw [← hrt]
    exact hr_deriv.mul ((Real.hasDerivAt_sin (β t)).comp t hβ)
  have hx_eq : (fun τ ↦ polarRadius x y τ * Real.cos (β τ)) = x := funext fun τ ↦ (hxr τ).symm
  have hy_eq : (fun τ ↦ polarRadius x y τ * Real.sin (β τ)) = y := funext fun τ ↦ (hyr τ).symm
  rw [hx_eq] at hx_prod
  rw [hy_eq] at hy_prod
  have hdx := hx.unique hx_prod
  have hdy := hy.unique hy_prod
  have hcomb : -Real.sin (β t) * (v * Real.cos θ) + Real.cos (β t) * (v * Real.sin θ) =
      -Real.sin (β t) * ((v * Real.cos (β t - θ)) * Real.cos (β t) + r * (-Real.sin (β t) * dβ)) +
      Real.cos (β t) * ((v * Real.cos (β t - θ)) * Real.sin (β t) + r * (Real.cos (β t) * dβ)) := by
    rw [← hdx, ← hdy]
  have hid : -Real.sin (β t) * ((v * Real.cos (β t - θ)) * Real.cos (β t) +
        r * (-Real.sin (β t) * dβ)) +
      Real.cos (β t) * ((v * Real.cos (β t - θ)) * Real.sin (β t) +
        r * (Real.cos (β t) * dβ)) =
      r * dβ * (Real.sin (β t) ^ 2 + Real.cos (β t) ^ 2) := by ring
  rw [hid, Real.sin_sq_add_cos_sq, mul_one] at hcomb
  have hsin_diff : -Real.sin (β t) * (v * Real.cos θ) + Real.cos (β t) * (v * Real.sin θ) =
      v * Real.sin (θ - β t) := by
    rw [Real.sin_sub]; ring
  rw [hsin_diff] at hcomb
  have hdβ : dβ = (v / r) * Real.sin (θ - β t) := by
    rw [div_mul_eq_mul_div, eq_div_iff hr_pos.ne']
    linarith
  refine ⟨hdβ, ?_⟩
  rw [hdβ, show β t - θ = -(θ - β t) by ring, Real.sin_neg]
  ring

/-- Derivative of `Real.arctan2 (y t) (x t)` wherever `0 < x t`:
`d/dt arctan2(y(t), x(t)) = (v / r(t)) sin(θ - β(t)) = -(v / r(t)) sin(β(t) - θ)`. -/
theorem arctan2_hasDerivAt_of_pos {x y : ℝ → ℝ} {t v θ : ℝ}
    (hx_pos : 0 < x t) (hx_cont : ContinuousAt x t)
    (hx : HasDerivAt x (v * Real.cos θ) t) (hy : HasDerivAt y (v * Real.sin θ) t) :
    HasDerivAt (fun τ ↦ Real.arctan2 (y τ) (x τ))
      ((v / polarRadius x y t) * Real.sin (θ - Real.arctan2 (y t) (x t))) t := by
  have hev : (fun τ ↦ Real.arctan2 (y τ) (x τ)) =ᶠ[𝓝 t]
      fun τ ↦ Real.arctan (y τ / x τ) := by
    filter_upwards [hx_cont.eventually (lt_mem_nhds hx_pos)] with τ hτ
    exact Real.arctan2_of_pos hτ
  have hdiv : HasDerivAt (fun τ ↦ y τ / x τ)
      ((v * Real.sin θ * x t - y t * (v * Real.cos θ)) / x t ^ 2) t :=
    hy.div hx hx_pos.ne'
  have harctan : HasDerivAt (fun τ ↦ Real.arctan (y τ / x τ))
      ((1 + (y t / x t) ^ 2)⁻¹ *
        ((v * Real.sin θ * x t - y t * (v * Real.cos θ)) / x t ^ 2)) t := by
    simpa only [Function.comp_def, one_div] using
      (Real.hasDerivAt_arctan (y t / x t)).comp t hdiv
  have hr_pos : 0 < polarRadius x y t :=
    polarRadius_pos (by nlinarith [sq_pos_of_pos hx_pos, sq_nonneg (y t)])
  have hxy_ne : (x t, y t) ≠ (0, 0) := fun h ↦ by
    have := congrArg Prod.fst h
    linarith
  have hnc : x t ^ 2 + y t ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hx_pos, sq_nonneg (y t)]
  have hcos := cos_arctan2 hxy_ne
  have hsin := sin_arctan2 hxy_ne
  have hr_eq : √(x t ^ 2 + y t ^ 2) = polarRadius x y t := rfl
  rw [hr_eq] at hcos hsin
  refine (harctan.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.sin_sub, hsin, hcos]
  have hr2 : polarRadius x y t ^ 2 = x t ^ 2 + y t ^ 2 := polarRadius_sq t
  field_simp [hx_pos.ne', hr_pos.ne', hnc]
  rw [hr2]
  ring

/-- Polar-coordinate formulas for the Fisher information matrix integrands:
when `x = r cos β` and `y = r sin β` with `r ≠ 0`,
1. `x² / (x² + y²)² = cos² β / r²`,
2. `y² / (x² + y²)² = sin² β / r²`,
3. `x y / (x² + y²)² = sin β cos β / r²`. -/
theorem polar_fisherIntegrands_eq {x y r β : ℝ} (hr : r ≠ 0)
    (hx : x = r * Real.cos β) (hy : y = r * Real.sin β) :
    x ^ 2 / (x ^ 2 + y ^ 2) ^ 2 = Real.cos β ^ 2 / r ^ 2 ∧
      y ^ 2 / (x ^ 2 + y ^ 2) ^ 2 = Real.sin β ^ 2 / r ^ 2 ∧
      x * y / (x ^ 2 + y ^ 2) ^ 2 = Real.sin β * Real.cos β / r ^ 2 := by
  have hsq : x ^ 2 + y ^ 2 = r ^ 2 := by
    rw [hx, hy]
    calc (r * Real.cos β) ^ 2 + (r * Real.sin β) ^ 2
      _ = r ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [hsq, hx, hy]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hr]

private lemma ae_eq_continuous_integral_implies_everywhere_deriv {tf : ℝ} (htf : 0 < tf)
    {f g : ℝ → ℝ} (hf_ac : AbsolutelyContinuousOnInterval f 0 tf)
    (hg_c : ContinuousOn g (Icc 0 tf))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt f (g t) t) :
    ∀ t ∈ Ioo 0 tf, HasDerivAt f (g t) t := by
  have h_eq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    htf.le hg_c.integrableOn_Icc).mp ⟨hf_ac, hae⟩
  let gExt : ℝ → ℝ := fun τ ↦ g (projIcc 0 tf htf.le τ)
  have hgExt_c : Continuous gExt :=
    hg_c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (projIcc 0 tf htf.le τ).2
  intro t ht
  have htIcc := Ioo_subset_Icc_self ht
  have hev : (fun r ↦ f 0 + ∫ τ in (0 : ℝ)..r, gExt τ) =ᶠ[𝓝 t] f := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hrIcc := Ioo_subset_Icc_self hr
    rw [h_eq r hrIcc]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hrIcc.1] at hτ
    dsimp only [gExt]
    rw [projIcc_of_mem htf.le ⟨hτ.1, hτ.2.trans hrIcc.2⟩]
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hgExt_c.intervalIntegrable 0 t)
    (hgExt_c.stronglyMeasurableAtFilter volume (𝓝 t))
    hgExt_c.continuousAt
  have hadd := (hasDerivAt_const t (f 0)).add hftc
  rw [zero_add] at hadd
  have hg_eq : gExt t = g t := by
    dsimp only [gExt]; rw [projIcc_of_mem htf.le htIcc]
  rw [hg_eq] at hadd
  exact hadd.congr_of_eventuallyEq hev.symm

private lemma w12VecRep_xy_continuousOn {tf : ℝ} (htf : 0 < tf)
    (s : Fin 6 → W12Interval tf) :
    let rep := w12VecRep htf s
    ContinuousOn (fun t ↦ rep t 0) (Icc 0 tf) ∧
      ContinuousOn (fun t ↦ rep t 1) (Icc 0 tf) := by
  have hrep_c := w12VecRep_continuousOn htf s
  exact ⟨(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)).continuous.comp_continuousOn hrep_c,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 6)).continuous.comp_continuousOn hrep_c⟩

/-- Global polar coordinate lift along any `(P3)`-admissible trajectory: there exist continuous
polar coordinates `(r, β)` on `[0, tf]` with `r(t) = √(x(t)² + y(t)²) > 0`, `x = r cos β`,
`y = r sin β`, initial values `r(0) = √(x0² + y0²)` and `β(0) = arctan2(y0, x0)`, and everywhere
on `(0, tf)` (and hence a.e. on `[0, tf]`): `ṙ(t) = v cos(β(t) - θ(t))` and
`β̇(t) = (v / r(t)) sin(θ(t) - β(t))` (`= -(v / r(t)) sin(β(t) - θ(t))`). -/
theorem exists_polar_lift_of_isAdmissibleP3 {tf v x0 y0 θ0 a : ℝ}
    {s : Fin 6 → W12Interval tf} {u : LinfInterval tf}
    (hs : IsAdmissibleP3 tf v x0 y0 θ0 a s u) :
    let rep := w12VecRep hs.1.1 s
    let x := fun t ↦ rep t 0
    let y := fun t ↦ rep t 1
    let θ := fun t ↦ rep t 2
    let r := polarRadius x y
    ∃ β : ℝ → ℝ,
      ContinuousOn r (Icc 0 tf) ∧
      ContinuousOn β (Icc 0 tf) ∧
      (∀ t ∈ Icc 0 tf, 0 < r t ∧ x t = r t * Real.cos (β t) ∧ y t = r t * Real.sin (β t)) ∧
      r 0 = √(x0 ^ 2 + y0 ^ 2) ∧
      β 0 = Real.arctan2 y0 x0 ∧
      (∀ t ∈ Ioo 0 tf,
        HasDerivAt r (v * Real.cos (β t - θ t)) t ∧
        HasDerivAt β ((v / r t) * Real.sin (θ t - β t)) t) := by
  have hs' := hs
  obtain ⟨⟨htf, hv, h0, hnc, hode⟩, -, -⟩ := hs'
  set rep := w12VecRep htf s
  let x : ℝ → ℝ := fun t ↦ rep t 0
  let y : ℝ → ℝ := fun t ↦ rep t 1
  let θ : ℝ → ℝ := fun t ↦ rep t 2
  let r : ℝ → ℝ := polarRadius x y
  obtain ⟨hx_c, hy_c⟩ := w12VecRep_xy_continuousOn htf s
  have hθ_c : ContinuousOn θ (Icc 0 tf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)).continuous.comp_continuousOn
      (w12VecRep_continuousOn htf s)
  have hr_c : ContinuousOn r (Icc 0 tf) :=
    ((hx_c.pow 2).add (hy_c.pow 2)).sqrt
  have hx_ac : AbsolutelyContinuousOnInterval x 0 tf :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL htf (s 0)
  have hy_ac : AbsolutelyContinuousOnInterval y 0 tf :=
    TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL htf (s 1)
  have hx_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt x (v * Real.cos (θ t)) t := by
    filter_upwards [hode] with t ht
    have h0' := (hasDerivAt_euclideanSpace_iff.mp ht) 0
    rwa [dynP3_0] at h0'
  have hy_ae : ∀ᵐ t ∂volume.restrict (Icc 0 tf), HasDerivAt y (v * Real.sin (θ t)) t := by
    filter_upwards [hode] with t ht
    have h1' := (hasDerivAt_euclideanSpace_iff.mp ht) 1
    rwa [dynP3_1] at h1'
  have hx_deriv : ∀ t ∈ Ioo 0 tf, HasDerivAt x (v * Real.cos (θ t)) t :=
    ae_eq_continuous_integral_implies_everywhere_deriv htf hx_ac
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ_c)) hx_ae
  have hy_deriv : ∀ t ∈ Ioo 0 tf, HasDerivAt y (v * Real.sin (θ t)) t :=
    ae_eq_continuous_integral_implies_everywhere_deriv htf hy_ac
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ_c)) hy_ae
  let dβ : ℝ → ℝ := fun t ↦
    v * (x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (x t ^ 2 + y t ^ 2)
  have hdβ_c : ContinuousOn dβ (Icc 0 tf) :=
    (continuousOn_const.mul
      ((hx_c.mul (Real.continuous_sin.comp_continuousOn hθ_c)).sub
        (hy_c.mul (Real.continuous_cos.comp_continuousOn hθ_c)))).div
      ((hx_c.pow 2).add (hy_c.pow 2)) hnc
  let dβExt : ℝ → ℝ := fun τ ↦ dβ (projIcc 0 tf htf.le τ)
  have hdβExt_c : Continuous dβExt :=
    hdβ_c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (projIcc 0 tf htf.le τ).2
  let β : ℝ → ℝ := fun t ↦ Real.arctan2 y0 x0 + ∫ τ in (0 : ℝ)..t, dβExt τ
  have hβ_cont : Continuous β :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hdβExt_c.intervalIntegrable a b) 0)
  have hβ_deriv : ∀ t ∈ Ioo 0 tf, HasDerivAt β (dβ t) t := by
    intro t ht
    have htIcc := Ioo_subset_Icc_self ht
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hdβExt_c.intervalIntegrable 0 t)
      (hdβExt_c.stronglyMeasurableAtFilter volume (𝓝 t))
      hdβExt_c.continuousAt
    have hd := (hasDerivAt_const t (Real.arctan2 y0 x0)).add hftc
    rw [zero_add] at hd
    have hd_eq : dβExt t = dβ t := by
      dsimp only [dβExt]; rw [projIcc_of_mem htf.le htIcc]
    rwa [hd_eq] at hd
  have hr_deriv : ∀ t ∈ Ioo 0 tf,
      HasDerivAt r ((x t * (v * Real.cos (θ t)) + y t * (v * Real.sin (θ t))) / r t) t := by
    intro t ht
    have hnc_t := hnc t (Ioo_subset_Icc_self ht)
    have hsq : HasDerivAt (fun τ ↦ x τ ^ 2 + y τ ^ 2)
        (2 * x t * (v * Real.cos (θ t)) + 2 * y t * (v * Real.sin (θ t))) t := by
      have h1 : HasDerivAt (fun τ ↦ x τ ^ 2) (2 * x t * (v * Real.cos (θ t))) t := by
        convert (hx_deriv t ht).pow 2 using 1
        norm_num
      have h2 : HasDerivAt (fun τ ↦ y τ ^ 2) (2 * y t * (v * Real.sin (θ t))) t := by
        convert (hy_deriv t ht).pow 2 using 1
        norm_num
      exact h1.add h2
    have hsqrt : HasDerivAt r (1 / (2 * √(x t ^ 2 + y t ^ 2)) *
        (2 * x t * (v * Real.cos (θ t)) + 2 * y t * (v * Real.sin (θ t)))) t :=
      (Real.hasDerivAt_sqrt hnc_t).comp t hsq
    refine hsqrt.congr_deriv ?_
    have hr_pos : 0 < r t := polarRadius_pos hnc_t
    have hsqrt_eq : √(x t ^ 2 + y t ^ 2) = r t := rfl
    rw [hsqrt_eq]
    field_simp [hr_pos.ne']
  let φ : ℝ → ℝ := fun t ↦ (x t / r t) * Real.cos (β t) + (y t / r t) * Real.sin (β t)
  have hφ_c : ContinuousOn φ (Icc 0 tf) :=
    ((hx_c.div hr_c fun t ht ↦ (polarRadius_pos (hnc t ht)).ne').mul
      (Real.continuous_cos.comp_continuousOn hβ_cont.continuousOn)).add
      ((hy_c.div hr_c fun t ht ↦ (polarRadius_pos (hnc t ht)).ne').mul
        (Real.continuous_sin.comp_continuousOn hβ_cont.continuousOn))
  have hφ_deriv0 : ∀ t ∈ Ioo 0 tf, HasDerivAt φ 0 t := by
    intro t ht
    have htIcc := Ioo_subset_Icc_self ht
    have hr_pos : 0 < r t := polarRadius_pos (hnc t htIcc)
    have hxr_d := (hx_deriv t ht).div (hr_deriv t ht) hr_pos.ne'
    have hyr_d := (hy_deriv t ht).div (hr_deriv t ht) hr_pos.ne'
    have hcos_d := (Real.hasDerivAt_cos (β t)).comp t (hβ_deriv t ht)
    have hsin_d := (Real.hasDerivAt_sin (β t)).comp t (hβ_deriv t ht)
    have hsum := (hxr_d.mul hcos_d).add (hyr_d.mul hsin_d)
    refine hsum.congr_deriv ?_
    have hr2 : r t ^ 2 = x t ^ 2 + y t ^ 2 := polarRadius_sq t
    dsimp only [dβ]
    change ((v * Real.cos (θ t) * r t -
        x t * ((x t * (v * Real.cos (θ t)) + y t * (v * Real.sin (θ t))) / r t)) / r t ^ 2 *
        Real.cos (β t) +
        (x t / r t) * (-Real.sin (β t) *
          (v * (x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (x t ^ 2 + y t ^ 2)))) +
      ((v * Real.sin (θ t) * r t -
        y t * ((x t * (v * Real.cos (θ t)) + y t * (v * Real.sin (θ t))) / r t)) / r t ^ 2 *
        Real.sin (β t) +
        (y t / r t) * (Real.cos (β t) *
          (v * (x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (x t ^ 2 + y t ^ 2)))) = 0
    rw [← hr2]
    field_simp [hr_pos.ne']
    rw [hr2]
    ring
  have hφ_const : ∀ t ∈ Icc 0 tf, φ t = φ 0 := by
    have hdiff : DifferentiableOn ℝ φ (Ioo 0 tf) := fun t ht ↦
      (hφ_deriv0 t ht).differentiableAt.differentiableWithinAt
    have hconst_Ioo : ∀ t ∈ Ioo 0 tf, ∀ y ∈ Ioo 0 tf, φ t = φ y := fun t ht y hy ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff
        (fun τ hτ ↦ (hφ_deriv0 τ hτ).deriv) ht hy
    have hcont_Icc : ∀ t ∈ Icc 0 tf, φ t = φ (tf / 2) := by
      have hmid : tf / 2 ∈ Ioo 0 tf := ⟨half_pos htf, half_lt_self htf⟩
      intro t ht
      have hclo : t ∈ closure (Ioo (0 : ℝ) tf) := by
        rw [closure_Ioo htf.ne]; exact ht
      have ht_seq : Tendsto (fun _ : ℝ ↦ φ (tf / 2)) (𝓝[Ioo 0 tf] t) (𝓝 (φ (tf / 2))) :=
        tendsto_const_nhds
      have hf_tend : Tendsto φ (𝓝[Ioo 0 tf] t) (𝓝 (φ t)) :=
        (hφ_c.continuousWithinAt ht).mono Ioo_subset_Icc_self
      have hcongr : Tendsto φ (𝓝[Ioo 0 tf] t) (𝓝 (φ (tf / 2))) := by
        refine ht_seq.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact (hconst_Ioo τ hτ (tf / 2) hmid).symm
      have : NeBot (𝓝[Ioo 0 tf] t) := mem_closure_iff_nhdsWithin_neBot.mp hclo
      exact tendsto_nhds_unique hf_tend hcongr
    intro t ht
    exact (hcont_Icc t ht).trans (hcont_Icc 0 (left_mem_Icc.mpr htf.le)).symm
  have hx0_eq : x 0 = x0 := by simpa [x] using congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 0) h0
  have hy0_eq : y 0 = y0 := by simpa [y] using congrArg (fun z : EuclideanSpace ℝ (Fin 6) ↦ z 1) h0
  have hr0_eq : r 0 = √(x0 ^ 2 + y0 ^ 2) := by simp [r, polarRadius, hx0_eq, hy0_eq]
  have hβ0 : β 0 = Real.arctan2 y0 x0 := by simp [β]
  have hφ0 : φ 0 = 1 := by
    have hnc0 : x0 ^ 2 + y0 ^ 2 ≠ 0 := by
      have h0' := hnc 0 (left_mem_Icc.mpr htf.le)
      change x 0 ^ 2 + y 0 ^ 2 ≠ 0 at h0'
      rwa [hx0_eq, hy0_eq] at h0'
    have hxy0 : (x0, y0) ≠ (0, 0) := fun h ↦ by
      have h1 : x0 = 0 := congrArg Prod.fst h
      have h2 : y0 = 0 := congrArg Prod.snd h
      rw [h1, h2] at hnc0
      norm_num at hnc0
    have hpos0 : 0 < √(x0 ^ 2 + y0 ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hnc0))
    dsimp only [φ]
    rw [hx0_eq, hy0_eq, hr0_eq, hβ0, cos_arctan2 hxy0, sin_arctan2 hxy0]
    field_simp [hpos0.ne']
    exact (Real.sq_sqrt (by positivity)).symm
  have hxy_polar : ∀ t ∈ Icc 0 tf,
      0 < r t ∧ x t = r t * Real.cos (β t) ∧ y t = r t * Real.sin (β t) := by
    intro t ht
    have hr_pos : 0 < r t := polarRadius_pos (hnc t ht)
    have hφ1 : φ t = 1 := (hφ_const t ht).trans hφ0
    have hr2 : r t ^ 2 = x t ^ 2 + y t ^ 2 := polarRadius_sq t
    have hsq_sum : (x t / r t - Real.cos (β t)) ^ 2 + (y t / r t - Real.sin (β t)) ^ 2 = 0 := by
      have hunit : (x t / r t) ^ 2 + (y t / r t) ^ 2 = 1 := by
        field_simp [hr_pos.ne']
        exact hr2.symm
      dsimp only [φ] at hφ1
      nlinarith [Real.cos_sq_add_sin_sq (β t)]
    have h1 : x t / r t - Real.cos (β t) = 0 := by
      nlinarith [sq_nonneg (x t / r t - Real.cos (β t)), sq_nonneg (y t / r t - Real.sin (β t))]
    have h2 : y t / r t - Real.sin (β t) = 0 := by
      nlinarith [sq_nonneg (x t / r t - Real.cos (β t)), sq_nonneg (y t / r t - Real.sin (β t))]
    refine ⟨hr_pos, ?_, ?_⟩
    · rw [sub_eq_zero, div_eq_iff hr_pos.ne'] at h1; linarith
    · rw [sub_eq_zero, div_eq_iff hr_pos.ne'] at h2; linarith
  refine ⟨β, hr_c, hβ_cont.continuousOn, hxy_polar, hr0_eq, hβ0, fun t ht ↦ ?_⟩
  have htIcc := Ioo_subset_Icc_self ht
  obtain ⟨hr_pos, hxt, hyt⟩ := hxy_polar t htIcc
  refine ⟨polarRadius_hasDerivAt (hx_deriv t ht) (hy_deriv t ht) hr_pos hxt hyt, ?_⟩
  refine (hβ_deriv t ht).congr_deriv ?_
  have hr2 : r t ^ 2 = x t ^ 2 + y t ^ 2 := polarRadius_sq t
  dsimp only [dβ]
  change v * (x t * Real.sin (θ t) - y t * Real.cos (θ t)) / (x t ^ 2 + y t ^ 2) =
    v / r t * Real.sin (θ t - β t)
  rw [← hr2, hxt, hyt, Real.sin_sub]
  field_simp [hr_pos.ne']

end PolarCoordinates

/-! ### Section 4 erratum counterexample -/

section PolarCounterexample

/-- **Counterexample to the unnegated sign of `β̇`**: on the initial target configuration
`(x0, y0) = (5, 0)` with speed `v = 40`, initial heading `θ0 = π / 2`, curvature bound
`a = 5 * π / 180`, horizon `tf = 1`, and zero turning control `u ≡ 0`, the trajectory `(x, y, θ)`
is `(P3)`-admissible and `β(t) = arctan2(y(t), x(t))` has positive derivative `8 / 17` at
`t = 1 / 2`, whereas `(v / r(1/2)) sin(β(1/2) - θ(1/2))` is strictly negative (`-8 / 17`), and
similarly at `t = 0` within `[0, tf]` (`+8` vs `-8`). -/
theorem polar_beta_sign_counterexample :
    ∃ (tf v x0 y0 θ0 a : ℝ) (s : Fin 6 → W12Interval tf) (u : LinfInterval tf),
      ∃ h : IsAdmissibleP3 tf v x0 y0 θ0 a s u,
      let rep := w12VecRep h.1.1 s
      let x := fun t ↦ rep t 0
      let y := fun t ↦ rep t 1
      let θ := fun t ↦ rep t 2
      let r := polarRadius x y
      let β := fun t ↦ Real.arctan2 (y t) (x t)
      HasDerivWithinAt β ((v / r 0) * Real.sin (θ 0 - β 0)) (Icc 0 tf) 0 ∧
      (v / r 0) * Real.sin (θ 0 - β 0) = 8 ∧
      (v / r 0) * Real.sin (β 0 - θ 0) = -8 ∧
      ¬ HasDerivWithinAt β ((v / r 0) * Real.sin (β 0 - θ 0)) (Icc 0 tf) 0 ∧
      HasDerivAt β ((v / r (1 / 2)) * Real.sin (θ (1 / 2) - β (1 / 2))) (1 / 2) ∧
      0 < (v / r (1 / 2)) * Real.sin (θ (1 / 2) - β (1 / 2)) ∧
      (v / r (1 / 2)) * Real.sin (β (1 / 2) - θ (1 / 2)) < 0 ∧
      ¬ HasDerivAt β ((v / r (1 / 2)) * Real.sin (β (1 / 2) - θ (1 / 2))) (1 / 2) := by
  let tf : ℝ := 1
  let v : ℝ := 40
  let x0 : ℝ := 5
  let y0 : ℝ := 0
  let θ0 : ℝ := Real.pi / 2
  let a : ℝ := 5 * Real.pi / 180
  have htf : (0 : ℝ) < tf := by norm_num [tf]
  have hv : (0 : ℝ) < v := by norm_num [v]
  have ha : (0 : ℝ) ≤ a := by positivity
  let G : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦
    !₂[0, v, 0,
       25 / (25 + (v * t) ^ 2) ^ 2,
       (v * t) ^ 2 / (25 + (v * t) ^ 2) ^ 2,
       5 * (v * t) / (25 + (v * t) ^ 2) ^ 2]
  have hG_c : ContinuousOn G (Icc 0 tf) := by
    have hden_ne : ∀ t ∈ Icc 0 tf, (25 + (v * t) ^ 2) ^ 2 ≠ 0 := fun t _ ↦ by positivity
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const.div (((continuousOn_const.add
        ((continuousOn_const.mul continuousOn_id).pow 2))).pow 2) hden_ne
    · exact (((continuousOn_const.mul continuousOn_id).pow 2)).div
        (((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).pow 2))).pow 2)
        hden_ne
    · exact (continuousOn_const.mul (continuousOn_const.mul continuousOn_id)).div
        (((continuousOn_const.add ((continuousOn_const.mul continuousOn_id).pow 2))).pow 2)
        hden_ne
  have hG_memLp : MemLp G 2 (volume.restrict (Icc 0 tf)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Icc 0 tf)) := ⟨by simp⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_c
    exact MemLp.of_bound (hG_c.aestronglyMeasurable measurableSet_Icc) (max C 0)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact (hC t ht).trans (le_max_left _ _))
  let x₀ : EuclideanSpace ℝ (Fin 6) := !₂[x0, y0, θ0, 0, 0, 0]
  let X : ℝ → EuclideanSpace ℝ (Fin 6) := fun t ↦ x₀ + ∫ τ in (0 : ℝ)..t, G τ
  have hX0 : X 0 = x₀ := by simp [X]
  have hX_eq : ∀ t ∈ Icc 0 tf, X t = X 0 + ∫ τ in (0 : ℝ)..t, G τ := fun t _ ↦ by
    rw [hX0]
  obtain ⟨s, hs_rep, -⟩ := exists_w12Vec_of_eq_add_intervalIntegral htf hG_memLp hX_eq
  let u : LinfInterval tf := 0
  have hX_coord : ∀ t ∈ Icc 0 tf, X t 0 = 5 ∧ X t 1 = 40 * t ∧ X t 2 = Real.pi / 2 := by
    intro t ht
    have hGi : IntervalIntegrable G volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hG_c.integrableOn_Icc).mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le htf.le ▸ ht))
    have hproj : ∀ i : Fin 6, X t i = x₀ i + ∫ τ in (0 : ℝ)..t, G τ i := fun i ↦ by
      change (x₀ + ∫ τ in (0 : ℝ)..t, G τ) i = x₀ i + ∫ τ in (0 : ℝ)..t, G τ i
      rw [PiLp.add_apply]
      congr 1
      exact (ContinuousLinearMap.intervalIntegral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hGi).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hproj 0]; simp [x₀, x0, G]
    · rw [hproj 1]; simp [x₀, y0, G, v]; ring
    · rw [hproj 2]; simp [x₀, θ0, G]
  have hX_nc : ∀ t ∈ Icc 0 tf, X t 0 ^ 2 + X t 1 ^ 2 ≠ 0 := fun t ht ↦ by
    rw [(hX_coord t ht).1]; positivity
  have hs_adm : IsAdmissibleP3 tf v x0 y0 θ0 a s u := by
    refine ⟨⟨htf, hv, ?_, ?_, ?_⟩, ha, ?_⟩
    · rw [hs_rep 0 (left_mem_Icc.mpr htf.le), hX0]
    · intro t ht
      have hrep := hs_rep t ht
      change (w12VecRep htf s t) 0 ^ 2 + (w12VecRep htf s t) 1 ^ 2 ≠ 0
      rw [hrep]
      exact hX_nc t ht
    · have hX_deriv :=
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
          htf.le hG_c.integrableOn_Icc).mpr hX_eq).2
      have hIoo := ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hX_deriv
      have hu_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 tf), (u t : ℝ) = 0 := by
        have h_icc : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u t : ℝ) = 0 :=
          MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (Icc 0 tf))
        exact ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h_icc
      refine ae_mono (le_of_eq restrict_Ioo_eq_restrict_Icc.symm) ?_
      filter_upwards [hIoo, hu_zero, ae_restrict_mem measurableSet_Ioo] with t ht hu0 hmem
      have htIcc := Ioo_subset_Icc_self hmem
      have hev : X =ᶠ[𝓝 t] w12VecRep htf s := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with τ hτ
        exact (hs_rep τ (Ioo_subset_Icc_self hτ)).symm
      have hd := ht.congr_of_eventuallyEq hev.symm
      refine hd.congr_deriv ?_
      have hc := hX_coord t htIcc
      have hx_t : w12VecRep htf s t 0 = 5 := by
        have hrep := hs_rep t htIcc
        change (w12VecRep htf s t) 0 = 5
        rw [hrep]
        exact hc.1
      have hy_t : w12VecRep htf s t 1 = 40 * t := by
        have hrep := hs_rep t htIcc
        change (w12VecRep htf s t) 1 = 40 * t
        rw [hrep]
        exact hc.2.1
      have hθ_t : w12VecRep htf s t 2 = Real.pi / 2 := by
        have hrep := hs_rep t htIcc
        change (w12VecRep htf s t) 2 = Real.pi / 2
        rw [hrep]
        exact hc.2.2
      ext i; fin_cases i
      · change 0 = v * Real.cos (w12VecRep htf s t 2)
        rw [hθ_t, Real.cos_pi_div_two, mul_zero]
      · change v = v * Real.sin (w12VecRep htf s t 2)
        rw [hθ_t, Real.sin_pi_div_two, mul_one]
      · change 0 = (u t : ℝ) / v
        rw [hu0, zero_div]
      · change 25 / (25 + (v * t) ^ 2) ^ 2 =
          (w12VecRep htf s t 0) ^ 2 / (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2
        rw [hx_t, hy_t]; norm_num [v]
      · change (v * t) ^ 2 / (25 + (v * t) ^ 2) ^ 2 =
          (w12VecRep htf s t 1) ^ 2 / (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2
        rw [hx_t, hy_t]; norm_num [v]
      · change 5 * (v * t) / (25 + (v * t) ^ 2) ^ 2 =
          (w12VecRep htf s t 0 * w12VecRep htf s t 1) /
            (w12VecRep htf s t 0 ^ 2 + w12VecRep htf s t 1 ^ 2) ^ 2
        rw [hx_t, hy_t]; norm_num [v]
    · have hu_zero : ∀ᵐ t ∂volume.restrict (Icc 0 tf), (u t : ℝ) = 0 := by
        filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ ⊤ (volume.restrict (Icc 0 tf))] with t ht0
        exact ht0
      filter_upwards [hu_zero] with t ht0
      rw [ht0, abs_zero]
      exact mul_nonneg hv.le ha
  refine ⟨tf, v, x0, y0, θ0, a, s, u, hs_adm, ?_⟩
  set rep := w12VecRep htf s
  let x := fun t ↦ rep t 0
  let y := fun t ↦ rep t 1
  let θ := fun t ↦ rep t 2
  let r := polarRadius x y
  let β := fun t ↦ Real.arctan2 (y t) (x t)
  have hxy_Icc : ∀ t ∈ Icc 0 tf, x t = 5 ∧ y t = 40 * t ∧ θ t = Real.pi / 2 := fun t ht ↦ by
    have hr := hs_rep t ht
    have hc := hX_coord t ht
    refine ⟨?_, ?_, ?_⟩
    · change (rep t) 0 = 5; rw [hr]; exact hc.1
    · change (rep t) 1 = 40 * t; rw [hr]; exact hc.2.1
    · change (rep t) 2 = Real.pi / 2; rw [hr]; exact hc.2.2
  have hx_eq_Icc : EqOn x (fun _ ↦ (5 : ℝ)) (Icc 0 tf) := fun t ht ↦ (hxy_Icc t ht).1
  have hy_eq_Icc : EqOn y (fun t ↦ 40 * t) (Icc 0 tf) := fun t ht ↦ (hxy_Icc t ht).2.1
  have hβ_eq_Icc : EqOn β (fun t ↦ Real.arctan (8 * t)) (Icc 0 tf) := fun t ht ↦ by
    dsimp only [β]
    rw [(hxy_Icc t ht).1, (hxy_Icc t ht).2.1, Real.arctan2_of_pos (by norm_num)]
    congr 1; ring
  have hβ_deriv_0 : HasDerivWithinAt β 8 (Icc 0 tf) 0 := by
    have harctan : HasDerivWithinAt (fun t ↦ Real.arctan (8 * t)) 8 (Icc 0 tf) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 8 * t) 8 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 8
      have hc := (Real.hasDerivAt_arctan (8 * (0 : ℝ))).comp 0 hlin
      refine hc.hasDerivWithinAt.congr_deriv ?_
      norm_num
    exact harctan.congr hβ_eq_Icc (hβ_eq_Icc (left_mem_Icc.mpr htf.le))
  have h0_mem : (0 : ℝ) ∈ Icc 0 tf := left_mem_Icc.mpr htf.le
  have hβ0_val : β 0 = 0 := by
    rw [hβ_eq_Icc h0_mem]; simp
  have hr0_val : r 0 = 5 := by
    dsimp only [r, polarRadius]
    rw [(hxy_Icc 0 h0_mem).1, (hxy_Icc 0 h0_mem).2.1]
    norm_num [Real.sqrt_eq_iff_mul_self_eq]
  have hθ0_val : θ 0 = Real.pi / 2 := (hxy_Icc 0 h0_mem).2.2
  have hpos_0 : (v / r 0) * Real.sin (θ 0 - β 0) = 8 := by
    rw [hr0_val, hθ0_val, hβ0_val, sub_zero, Real.sin_pi_div_two]
    norm_num [v]
  have hneg_0 : (v / r 0) * Real.sin (β 0 - θ 0) = -8 := by
    rw [hr0_val, hθ0_val, hβ0_val, zero_sub, Real.sin_neg, Real.sin_pi_div_two]
    norm_num [v]
  have hnot_0 : ¬ HasDerivWithinAt β (-8) (Icc 0 tf) 0 := by
    intro hbad
    have huq : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) tf) 0 :=
      uniqueDiffOn_Icc htf 0 h0_mem
    have heq := huq.eq hβ_deriv_0.hasFDerivWithinAt hbad.hasFDerivWithinAt
    have heq' := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) heq
    norm_num at heq'
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo 0 tf := by norm_num [tf]
  have hx_half : HasDerivAt x (v * Real.cos (θ (1 / 2))) (1 / 2) := by
    have hev : x =ᶠ[𝓝 (1 / 2)] fun _ : ℝ ↦ (5 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf_mem] with t ht
      exact hx_eq_Icc (Ioo_subset_Icc_self ht)
    have hd := (hasDerivAt_const (1 / 2 : ℝ) (5 : ℝ)).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [(hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).2.2, Real.cos_pi_div_two, mul_zero]
  have hy_half : HasDerivAt y (v * Real.sin (θ (1 / 2))) (1 / 2) := by
    have hev : y =ᶠ[𝓝 (1 / 2)] fun t : ℝ ↦ 40 * t := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf_mem] with t ht
      exact hy_eq_Icc (Ioo_subset_Icc_self ht)
    have hd : HasDerivAt (fun t : ℝ ↦ 40 * t) 40 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul 40
    have hd' := hd.congr_of_eventuallyEq hev
    refine hd'.congr_deriv ?_
    rw [(hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).2.2, Real.sin_pi_div_two, mul_one]
  have hβ_half := arctan2_hasDerivAt_of_pos
    (by rw [(hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).1]; norm_num)
    hx_half.continuousAt hx_half hy_half
  have hval_half : 0 < (v / r (1 / 2)) * Real.sin (θ (1 / 2) - β (1 / 2)) := by
    have hr_pos : 0 < r (1 / 2) := polarRadius_pos (by
      rw [(hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).1]; positivity)
    have hxy_half : (x (1 / 2), y (1 / 2)) ≠ (0, 0) := fun h ↦ by
      have h1 := congrArg Prod.fst h
      rw [(hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).1] at h1
      norm_num at h1
    have hcos_h := cos_arctan2 hxy_half
    rw [(hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).2.2, Real.sin_pi_div_two_sub]
    have hcos_pos : 0 < Real.cos (β (1 / 2)) := by
      change 0 < Real.cos (Real.arctan2 (y (1 / 2)) (x (1 / 2)))
      rw [hcos_h, (hxy_Icc (1 / 2) (Ioo_subset_Icc_self hhalf_mem)).1]
      positivity
    exact mul_pos (div_pos hv hr_pos) hcos_pos
  have hneg_half : (v / r (1 / 2)) * Real.sin (β (1 / 2) - θ (1 / 2)) < 0 := by
    rw [show β (1 / 2) - θ (1 / 2) = -(θ (1 / 2) - β (1 / 2)) by ring, Real.sin_neg, mul_neg]
    linarith
  have hnot_half : ¬ HasDerivAt β ((v / r (1 / 2)) * Real.sin (β (1 / 2) - θ (1 / 2))) (1 / 2) := by
    intro hbad
    have heq := hβ_half.unique hbad
    linarith
  refine ⟨?_, hpos_0, hneg_0, ?_, hβ_half, hval_half, hneg_half, hnot_half⟩
  · rwa [hpos_0]
  · rwa [hneg_0]

end PolarCounterexample

end Papers.arxiv_2103_02059
