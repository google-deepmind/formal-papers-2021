module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Liouville-type results in two dimensions for stationary points of functionals with linear
   growth", arXiv:2101.00623 (v2), https://arxiv.org/abs/2101.00623. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_00623.RadialProfileBase

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex Radial Profiles, One-Dimensional Reduction, and Failure of the Nitsche Criterion

This module builds on `Papers.arxiv_2101_00623.RadialProfileBase` to formalize the convexity,
growth-rate, profile-reduction, and Nitsche-criterion analysis in Lean with standard axioms for
`arXiv:2101.00623v2` (Sections 1 and 4):

- **Convexity, linear-growth slope limits, stability, and 1D profile reduction**: monotonicity and
  asymptotic limit `g'_∞`, sharp Hessian bounds, stability inequality, affine rigidity of 1D
  profile solutions, and verification of all profile conditions for `√(1 + t²)` (`μ = 3`) and both
  prescribed-`μ` double-integral radial families.
- **Failure of the Nitsche criterion under linear growth**: integrability of `g''(t)` and
  `s^(-1/2) g''(√s)` on `[1, ∞)`, algebraic identities for `f(t) = g(√t)` and
  `λ(t) = 2 f''(t) / f'(t)`, and convergence of the Nitsche integral on `[1, ∞)`.

## Main declarations

* `Papers.arxiv_2101_00623.derivWithin_le_linear_slope`,
  `Papers.arxiv_2101_00623.exists_tendsto_derivWithin_atTop`,
  `Papers.arxiv_2101_00623.le_lim_derivWithin_of_linear_lower_bound`,
  `Papers.arxiv_2101_00623.min_hessian_comp_norm_le`,
  `Papers.arxiv_2101_00623.hessian_comp_norm_nonneg`,
  `Papers.arxiv_2101_00623.exists_hessian_comp_norm_upper_bound`,
  `Papers.arxiv_2101_00623.integrable_hessian_comp_norm_grad`,
  `Papers.arxiv_2101_00623.integral_hessian_comp_norm_grad_nonneg`,
  `Papers.arxiv_2101_00623.affine_of_oneDim_profile_solution`,
  `Papers.arxiv_2101_00623.IsAdmissibleRadialProfile`,
  `Papers.arxiv_2101_00623.sqrt_one_add_sq_radial_profile`,
  `Papers.arxiv_2101_00623.doubleIntegral_one_add_abs_radial_profile`,
  `Papers.arxiv_2101_00623.doubleIntegral_one_add_sq_radial_profile`
* `Papers.arxiv_2101_00623.integrableOn_deriv2_Ici_one`,
  `Papers.arxiv_2101_00623.integrableOn_inv_sqrt_mul_deriv2_sqrt_Ici_one`,
  `Papers.arxiv_2101_00623.nitscheF`, `Papers.arxiv_2101_00623.nitscheLambda`,
  `Papers.arxiv_2101_00623.nitscheLambda_ratio_eq_deriv2`,
  `Papers.arxiv_2101_00623.nitscheLambda_ratio_eq_inv`,
  `Papers.arxiv_2101_00623.nitscheLambda_ratio_le_of_one_le`,
  `Papers.arxiv_2101_00623.integrableOn_nitscheLambda_ratio_Ici_one`

## Source correspondence

* Section 1, Theorem 1.2 hypotheses (1.7)–(1.9) and Remark 1.2(a, d):
  `min_hessian_comp_norm_le`, `exists_hessian_comp_norm_upper_bound`, `IsAdmissibleRadialProfile`,
  `sqrt_one_add_sq_radial_profile`, `doubleIntegral_one_add_abs_radial_profile`,
  `doubleIntegral_one_add_sq_radial_profile`.
* Section 4, 1D profile reduction and stability: `integral_hessian_comp_norm_grad_nonneg`,
  `affine_of_oneDim_profile_solution`.
* Section 4, Remark 4.1 and Eq. (4.5): `integrableOn_deriv2_Ici_one`,
  `integrableOn_inv_sqrt_mul_deriv2_sqrt_Ici_one`, `nitscheF`, `nitscheLambda`,
  `nitscheLambda_ratio_eq_deriv2`, `nitscheLambda_ratio_eq_inv`,
  `nitscheLambda_ratio_le_of_one_le`, `integrableOn_nitscheLambda_ratio_Ici_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00623

/-! ### Section 3: Convexity, Bounded Slope, Stability, and One-Dimensional Profile Reduction -/

section ConvexityAndProfileReduction

/-- By continuity of `g''_+` on `[0, ∞)`, strict positivity of `g''_+(t)` for `t > 0` implies
`0 ≤ g''_+(0)`. -/
theorem derivWithin_g2_zero_nonneg {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) :
    0 ≤ derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) 0 := by
  let g₂ := derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0)
  have hg₂_cont : ContinuousWithinAt g₂ (Set.Ici 0) 0 :=
    (hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl 0 self_mem_Ici
  let seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hpos : ∀ k : ℕ, 0 < seq k := fun k ↦ inv_pos.2 (by positivity)
  have htend_base : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
    have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hlin
  have htend : Tendsto seq atTop (𝓝[Set.Ici 0] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htend_base, Eventually.of_forall fun k ↦ (hpos k).le⟩
  exact ge_of_tendsto (hg₂_cont.tendsto.comp htend)
    (Eventually.of_forall fun k ↦ (hg2_pos (seq k) (hpos k)).le)

/-- Strict monotonicity of `derivWithin g (Set.Ici 0)` on `[0, ∞)` when `g''_+(t) > 0` on
`(0, ∞)`. -/
theorem strictMonoOn_derivWithin_Ici {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) :
    StrictMonoOn (derivWithin g (Set.Ici 0)) (Set.Ici 0) := by
  let g₁ := derivWithin g (Set.Ici 0)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hg₁_c1.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact hg2_pos t ht

/-- Strict positivity of `derivWithin g (Set.Ici 0) t` for all `t > 0`. -/
theorem derivWithin_pos_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    0 < derivWithin g (Set.Ici 0) t := by
  have hlt := strictMonoOn_derivWithin_Ici hg hg2_pos self_mem_Ici ht.le ht
  rwa [hg0] at hlt

/-- Strict positivity of `radialSlope g t` for all `t > 0`. -/
theorem radialSlope_pos_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    0 < radialSlope g t := by
  rw [radialSlope_of_ne_zero g ht.ne']
  exact div_pos (derivWithin_pos_of_pos hg hg0 hg2_pos ht) ht

/-- Global slope bound from linear upper growth: if `g` is convex (`g''_+ > 0` on `(0, ∞)`) and
`g(t) ≤ a₃ * t + a₄` for all `t ≥ 0`, then `derivWithin g (Set.Ici 0) t ≤ a₃` for all `t ≥ 0`. -/
theorem derivWithin_le_linear_slope {g : ℝ → ℝ} {a₃ a₄ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_up : ∀ t ≥ 0, g t ≤ a₃ * t + a₄) :
    ∀ t ≥ 0, derivWithin g (Set.Ici 0) t ≤ a₃ := by
  let g₁ := derivWithin g (Set.Ici 0)
  have hmono := strictMonoOn_derivWithin_Ici hg hg2_pos
  have hg_diff : DifferentiableOn ℝ g (Set.Ici 0) := hg.differentiableOn (by norm_num)
  intro t ht
  by_contra hgt
  push Not at hgt
  have hdiff_t : DifferentiableOn ℝ g (Set.Ici t) :=
    hg_diff.mono (Ici_subset_Ici.2 ht)
  have hineq : ∀ s ≥ t, g₁ t * (s - t) ≤ g s - g t := by
    intro s hs
    refine (convex_Ici t).mul_sub_le_image_sub_of_le_deriv hdiff_t.continuousOn
      (hdiff_t.mono interior_subset) (fun x hx ↦ ?_) t self_mem_Ici s hs hs
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_of_le_of_lt ht hx
    rw [← derivWithin_Ici_eq_deriv_of_pos g hx_pos]
    exact (hmono ht hx_pos.le hx).le
  let C : ℝ := max (a₄ - g t + g₁ t * t) 0
  let s : ℝ := t + (C + 1) / (g₁ t - a₃)
  have hstep_pos : 0 < (C + 1) / (g₁ t - a₃) :=
    div_pos (by linarith [le_max_right (a₄ - g t + g₁ t * t) 0]) (sub_pos.2 hgt)
  have hs_ge_t : t ≤ s := by linarith
  have hs_nonneg : 0 ≤ s := ht.trans hs_ge_t
  have hlo := hineq s hs_ge_t
  have hhi := hg_up s hs_nonneg
  have hmul : (g₁ t - a₃) * (s - t) = C + 1 := by
    dsimp [s]
    have hsub : t + (C + 1) / (g₁ t - a₃) - t = (C + 1) / (g₁ t - a₃) := by ring
    rw [hsub, mul_div_cancel₀ _ (sub_pos.2 hgt).ne']
  have hC_ge : a₄ - g t + g₁ t * t ≤ C := le_max_left _ _
  have hident : a₃ * s + a₄ - (g t + g₁ t * (s - t)) =
      (a₄ - g t + g₁ t * t) - (g₁ t - a₃) * (s - t) + (a₃ - g₁ t) * t := by ring
  have hneg : (a₃ - g₁ t) * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hgt.le) ht
  linarith

/-- Existence of the positive asymptotic slope `g'_∞ = lim_{t → ∞} g'(t) ∈ (0, a₃]` for a strictly
convex radial profile of linear growth. -/
theorem exists_tendsto_derivWithin_atTop {g : ℝ → ℝ} {a₃ a₄ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_up : ∀ t ≥ 0, g t ≤ a₃ * t + a₄) :
    ∃ g_inf ∈ Set.Ioc 0 a₃,
      Filter.Tendsto (derivWithin g (Set.Ici 0)) Filter.atTop (𝓝 g_inf) := by
  let g₁ := derivWithin g (Set.Ici 0)
  let h : ℝ → ℝ := fun t ↦ g₁ (max t 0)
  have hmono_on : MonotoneOn g₁ (Set.Ici 0) :=
    (strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn
  have hmono : Monotone h := fun s t hst ↦
    hmono_on (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hle_a₃ : ∀ t, h t ≤ a₃ := fun t ↦
    derivWithin_le_linear_slope hg hg2_pos hg_up (max t 0) (le_max_right t 0)
  have hbdd : BddAbove (Set.range h) := ⟨a₃, by rintro _ ⟨t, rfl⟩; exact hle_a₃ t⟩
  have htend_h : Tendsto h atTop (𝓝 (⨆ t, h t)) := tendsto_atTop_ciSup hmono hbdd
  have hev : h =ᶠ[atTop] g₁ := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simp [h, max_eq_left (mem_Ici.1 ht)]
  refine ⟨⨆ t, h t, ⟨?_, ciSup_le hle_a₃⟩, htend_h.congr' hev⟩
  have hpos1 : 0 < h 1 := by
    simpa [h] using derivWithin_pos_of_pos hg hg0 hg2_pos zero_lt_one
  exact hpos1.trans_le (le_ciSup hbdd 1)

/-- If `a₁ * t - a₂ ≤ g(t)` for all `t ≥ 0` and `derivWithin g (Set.Ici 0)` tends to `g_inf` at
`+∞`, then `a₁ ≤ g_inf`. -/
theorem le_lim_derivWithin_of_linear_lower_bound {g : ℝ → ℝ} {a₁ a₂ g_inf : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_lo : ∀ t ≥ 0, a₁ * t - a₂ ≤ g t)
    (htend : Filter.Tendsto (derivWithin g (Set.Ici 0)) Filter.atTop (𝓝 g_inf)) :
    a₁ ≤ g_inf := by
  let g₁ := derivWithin g (Set.Ici 0)
  have hmono_on : MonotoneOn g₁ (Set.Ici 0) :=
    (strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn
  have hg₁_le : ∀ s ≥ 0, g₁ s ≤ g_inf := fun s hs ↦ by
    have htend' : Tendsto (fun t : ℝ ↦ g₁ (max t s)) atTop (𝓝 g_inf) := by
      refine htend.congr' ?_
      filter_upwards [Ici_mem_atTop s] with t ht
      dsimp [g₁]
      rw [max_eq_left (mem_Ici.1 ht)]
    exact ge_of_tendsto htend' (Eventually.of_forall fun t ↦
      hmono_on hs (hs.trans (le_max_right t s)) (le_max_right t s))
  have hg_diff : DifferentiableOn ℝ g (Set.Ici 0) := hg.differentiableOn (by norm_num)
  have hg_upper_inf : ∀ t ≥ 0, g t - g 0 ≤ g_inf * t := fun t ht ↦ by
    have h := (convex_Ici (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le hg_diff.continuousOn
      (hg_diff.mono interior_subset) (fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [← derivWithin_Ici_eq_deriv_of_pos g hx]
        exact hg₁_le x hx.le)
      0 self_mem_Ici t ht ht
    simpa using h
  by_contra hlt
  push Not at hlt
  let C : ℝ := max (g 0 + a₂) 0
  let t : ℝ := (C + 1) / (a₁ - g_inf)
  have ht_pos : 0 < t := div_pos (by linarith [le_max_right (g 0 + a₂) 0]) (sub_pos.2 hlt)
  have h1 := hg_lo t ht_pos.le
  have h2 := hg_upper_inf t ht_pos.le
  have hmul : (a₁ - g_inf) * t = C + 1 := by
    dsimp [t]
    field_simp [(sub_pos.2 hlt).ne']
  have hC : g 0 + a₂ ≤ C := le_max_left _ _
  linarith

/-- Lower Hessian eigenvalue bound for `W ↦ g ‖W‖` away from the origin:
`min (g''(‖Z‖)) (g'(‖Z‖) / ‖Z‖) * ‖X‖² ≤ D²F(Z)(X, X)`. -/
theorem min_hessian_comp_norm_le {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {Z : EuclideanSpace ℝ (Fin n)} (hZ : Z ≠ 0) (X : EuclideanSpace ℝ (Fin n)) :
    min (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖)
        (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) * ‖X‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z X X := by
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
  rw [hessian_comp_norm_of_ne_zero hg hg0 hZ X X, real_inner_self_eq_norm_sq]
  set c_par : ℝ := ⟪X, Z⟫ * ⟪X, Z⟫ / ‖Z‖ ^ 2
  set c_perp : ℝ := ‖X‖ ^ 2 - c_par
  have hc_par_nn : 0 ≤ c_par := div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  have hc_perp_nn : 0 ≤ c_perp := by
    dsimp [c_perp, c_par]
    rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hZ_pos)]
    have hcs := abs_real_inner_le_norm X Z
    nlinarith [sq_abs ⟪X, Z⟫, abs_nonneg ⟪X, Z⟫, norm_nonneg X, norm_nonneg Z]
  let m := min (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖)
    (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖)
  calc m * ‖X‖ ^ 2
      = m * c_perp + m * c_par := by dsimp [c_perp]; ring
    _ ≤ (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) * c_perp +
          derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖ * c_par :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) hc_perp_nn)
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hc_par_nn)

/-- Global positive semidefiniteness of the Hessian of `W ↦ g ‖W‖` for ALL `Z, X`. -/
theorem hessian_comp_norm_nonneg {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (Z X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n) ↦ g ‖W‖)) Z X X := by
  by_cases hZ : Z = 0
  · subst hZ
    rw [hessian_comp_norm_zero hg hg0 X X, real_inner_self_eq_norm_sq]
    exact mul_nonneg (derivWithin_g2_zero_nonneg hg hg2_pos) (sq_nonneg _)
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    have hm_pos : 0 < min (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) ‖Z‖)
        (derivWithin g (Set.Ici 0) ‖Z‖ / ‖Z‖) :=
      lt_min (hg2_pos ‖Z‖ hZ_pos)
        (div_pos (derivWithin_pos_of_pos hg hg0 hg2_pos hZ_pos) hZ_pos)
    exact (mul_nonneg hm_pos.le (sq_nonneg _)).trans (min_hessian_comp_norm_le hg hg0 hZ X)

/-- Tangential eigenvalue lower bound for `1 ≤ t`: `g'(1) / t ≤ g'(t) / t`. -/
theorem derivWithin_one_div_le_div_of_one_le {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {t : ℝ} (ht : 1 ≤ t) :
    derivWithin g (Set.Ici 0) 1 / t ≤ derivWithin g (Set.Ici 0) t / t := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  exact div_le_div_of_nonneg_right
    ((strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn zero_le_one ht_pos.le ht) ht_pos.le

/-- Global `(1 + ‖Z‖)⁻¹` upper bound on the Hessian of `W ↦ g ‖W‖` on `ℝ²` under convexity,
linear upper growth, and `g''(t) ≤ a₅ (1 + t)^(-μ)` with `μ ≥ 1`. -/
theorem exists_hessian_comp_norm_upper_bound {g : ℝ → ℝ} {a₃ a₄ a₅ μ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_up : ∀ t ≥ 0, g t ≤ a₃ * t + a₄)
    (hg2_up : ∀ t ≥ 0,
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t ≤ a₅ * (1 + t) ^ (-μ))
    (ha₅ : 0 < a₅) (hμ : 1 ≤ μ) :
    ∃ Lam > 0, ∀ Z X : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖)) Z X X ≤
        Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖X‖ ^ 2 := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have ha₃_pos : 0 < a₃ :=
    (derivWithin_pos_of_pos hg hg0 hg2_pos zero_lt_one).trans_le
      (derivWithin_le_linear_slope hg hg2_pos hg_up 1 zero_le_one)
  let Lam : ℝ := max (2 * a₅) (2 * a₃)
  have hLam_pos : 0 < Lam := (mul_pos zero_lt_two ha₅).trans_le (le_max_left _ _)
  have hg₂_bound : ∀ r ≥ 0, g₂ r ≤ Lam * (1 + r) ^ (-1 : ℝ) := fun r hr ↦ by
    have h1 : (1 + r) ^ (-μ) ≤ (1 + r) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc g₂ r
        ≤ a₅ * (1 + r) ^ (-μ) := hg2_up r hr
      _ ≤ a₅ * (1 + r) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left h1 ha₅.le
      _ ≤ (2 * a₅) * (1 + r) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ Lam * (1 + r) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hslope_bound : ∀ r > 0, g₁ r / r ≤ Lam * (1 + r) ^ (-1 : ℝ) := fun r hr ↦ by
    by_cases hr1 : r ≤ 1
    · obtain ⟨c, hc, hval⟩ := radialSlope_exists_eq_deriv2 hg hg0 hr
      rw [← radialSlope_of_ne_zero g hr.ne', hval]
      have hc_up : g₂ c ≤ a₅ := by
        have hpow : (1 + c) ^ (-μ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hc.1]) (by linarith)
        calc g₂ c ≤ a₅ * (1 + c) ^ (-μ) := hg2_up c hc.1.le
          _ ≤ a₅ * 1 := mul_le_mul_of_nonneg_left hpow ha₅.le
          _ = a₅ := mul_one a₅
      have hinv : (2 : ℝ)⁻¹ ≤ (1 + r) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ (by linarith) (by linarith)
      calc g₂ c
          ≤ a₅ := hc_up
        _ = (2 * a₅) * (2 : ℝ)⁻¹ := by ring
        _ ≤ (2 * a₅) * (1 + r) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ Lam * (1 + r) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · push Not at hr1
      have hg₁_r : g₁ r ≤ a₃ := derivWithin_le_linear_slope hg hg2_pos hg_up r hr.le
      have hinv : r⁻¹ ≤ 2 * (1 + r) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
        have : r⁻¹ * (1 + r) ≤ 2 := by
          rw [inv_mul_le_iff₀ hr]
          linarith
        exact this
      calc g₁ r / r
          ≤ a₃ / r := div_le_div_of_nonneg_right hg₁_r hr.le
        _ = a₃ * r⁻¹ := div_eq_mul_inv a₃ r
        _ ≤ a₃ * (2 * (1 + r) ^ (-1 : ℝ)) := mul_le_mul_of_nonneg_left hinv ha₃_pos.le
        _ = (2 * a₃) * (1 + r) ^ (-1 : ℝ) := by ring
        _ ≤ Lam * (1 + r) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨Lam, hLam_pos, fun Z X ↦ ?_⟩
  by_cases hZ : Z = 0
  · subst hZ
    rw [hessian_comp_norm_zero hg hg0 X X, real_inner_self_eq_norm_sq, norm_zero]
    exact mul_le_mul_of_nonneg_right (hg₂_bound 0 le_rfl) (sq_nonneg _)
  · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
    rw [hessian_comp_norm_of_ne_zero hg hg0 hZ X X, real_inner_self_eq_norm_sq]
    set c_par : ℝ := ⟪X, Z⟫ * ⟪X, Z⟫ / ‖Z‖ ^ 2
    set c_perp : ℝ := ‖X‖ ^ 2 - c_par
    have hc_par_nn : 0 ≤ c_par := div_nonneg (mul_self_nonneg _) (sq_nonneg _)
    have hc_perp_nn : 0 ≤ c_perp := by
      dsimp [c_perp, c_par]
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos hZ_pos)]
      have hcs := abs_real_inner_le_norm X Z
      nlinarith [sq_abs ⟪X, Z⟫, abs_nonneg ⟪X, Z⟫, norm_nonneg X, norm_nonneg Z]
    calc (g₁ ‖Z‖ / ‖Z‖) * c_perp + g₂ ‖Z‖ * c_par
        ≤ (Lam * (1 + ‖Z‖) ^ (-1 : ℝ)) * c_perp +
            (Lam * (1 + ‖Z‖) ^ (-1 : ℝ)) * c_par :=
          add_le_add (mul_le_mul_of_nonneg_right (hslope_bound ‖Z‖ hZ_pos) hc_perp_nn)
            (mul_le_mul_of_nonneg_right (hg₂_bound ‖Z‖ hZ_pos.le) hc_par_nn)
      _ = Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖X‖ ^ 2 := by dsimp [c_perp]; ring

/-- Integrability of the second-variation integrand `x ↦ D²F(∇ u(x))(∇ φ(x), ∇ φ(x))` for a `C²`
function `u` and compactly supported `C¹` test function `φ`. -/
theorem integrable_hessian_comp_norm_grad {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦
      fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖))
        (∇ u x) (∇ φ x) (∇ φ x)) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun W ↦ g ‖W‖
  have hF : ContDiff ℝ 2 F := contDiff_two_comp_norm_of_contDiffOn_Ici hg hg0
  have hH_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hdu_cont : Continuous (∇ u) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous).comp
      (hu.continuous_fderiv (by norm_num))
  have hdφ_cont : Continuous (∇ φ) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous).comp
      (hφ.continuous_fderiv one_ne_zero)
  have hcont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)) :=
    (((hH_cont.comp hdu_cont).clm_apply hdφ_cont).clm_apply hdφ_cont)
  have hsupp : HasCompactSupport (fun x ↦ fderiv ℝ (fderiv ℝ F) (∇ u x) (∇ φ x) (∇ φ x)) :=
    (hφc.fderiv (𝕜 := ℝ)).mono fun x hx ↦ by
      simp only [Function.mem_support] at hx ⊢
      intro h0
      apply hx
      have hgrad0 : ∇ φ x = 0 := by
        refine ext_inner_right ℝ fun v ↦ ?_
        rw [inner_gradient_left, h0]
        simp
      simp [hgrad0]
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Stability inequality for radial densities: for any `u, φ : ℝ² → ℝ`,
`0 ≤ ∫ x, D²F(∇ u(x))(∇ φ(x), ∇ φ(x))`. -/
theorem integral_hessian_comp_norm_grad_nonneg {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (u φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ ∫ x, fderiv ℝ (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin 2) ↦ g ‖W‖))
      (∇ u x) (∇ φ x) (∇ φ x) :=
  integral_nonneg fun x ↦ hessian_comp_norm_nonneg hg hg0 hg2_pos (∇ u x) (∇ φ x)

private lemma hasDerivAt_radialFlux {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0) (p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ radialSlope g |q| * q)
      (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) |p|) p := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  rcases lt_trichotomy p 0 with hp_neg | rfl | hp_pos
  · have hneg_pos : 0 < -p := neg_pos.2 hp_neg
    have hg₁_der : HasDerivAt g₁ (g₂ (-p)) (-p) :=
      ((hg₁_c1.differentiableOn one_ne_zero (-p) hneg_pos.le).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds hneg_pos)
    have hcomp : HasDerivAt (fun q : ℝ ↦ -g₁ (-q)) (g₂ (-p)) p := by
      have h1 := ((hg₁_der.comp p (hasDerivAt_id p).neg).neg).congr_deriv (by ring)
      exact h1
    have hev : (fun q : ℝ ↦ radialSlope g |q| * q) =ᶠ[𝓝 p] fun q : ℝ ↦ -g₁ (-q) := by
      filter_upwards [Iio_mem_nhds hp_neg] with q hq
      have hq_neg : q < 0 := hq
      change radialSlope g |q| * q = -derivWithin g (Set.Ici 0) (-q)
      rw [abs_of_neg hq_neg, radialSlope_of_ne_zero g (neg_pos.2 hq_neg).ne']
      field_simp [hq_neg.ne]
    simpa [abs_of_neg hp_neg, g₂] using hcomp.congr_of_eventuallyEq hev
  · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousWithinAt (radialSlope g) (Set.Ici 0) 0 :=
      continuousOn_radialSlope hg hg0 0 self_mem_Ici
    have habs_tend : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] 0) (𝓝[Set.Ici 0] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall abs_nonneg⟩
      have hc : Continuous (fun t : ℝ ↦ |t|) := continuous_abs
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim := hcont.tendsto.comp habs_tend
    rw [radialSlope_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    field_simp [mem_compl_singleton_iff.1 ht]
  · have hg₁_der : HasDerivAt g₁ (g₂ p) p :=
      ((hg₁_c1.differentiableOn one_ne_zero p hp_pos.le).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds hp_pos)
    have hev : (fun q : ℝ ↦ radialSlope g |q| * q) =ᶠ[𝓝 p] g₁ := by
      filter_upwards [Ioi_mem_nhds hp_pos] with q hq
      have hq_pos : 0 < q := hq
      change radialSlope g |q| * q = derivWithin g (Set.Ici 0) q
      rw [abs_of_pos hq_pos, radialSlope_of_ne_zero g hq_pos.ne', div_mul_cancel₀ _ hq_pos.ne']
    simpa [abs_of_pos hp_pos, g₂] using hg₁_der.congr_of_eventuallyEq hev

private lemma strictMono_radialFlux {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) :
    StrictMono (fun q : ℝ ↦ radialSlope g |q| * q) := by
  let g₁ := derivWithin g (Set.Ici 0)
  have hmono := strictMonoOn_derivWithin_Ici hg hg2_pos
  have hpos : ∀ q > 0, radialSlope g |q| * q = g₁ q ∧ 0 < radialSlope g |q| * q := fun q hq ↦ by
    have hval : radialSlope g |q| * q = g₁ q := by
      rw [abs_of_pos hq, radialSlope_of_ne_zero g hq.ne', div_mul_cancel₀ _ hq.ne']
    exact ⟨hval, hval ▸ derivWithin_pos_of_pos hg hg0 hg2_pos hq⟩
  have hneg : ∀ q < 0, radialSlope g |q| * q = -g₁ (-q) ∧ radialSlope g |q| * q < 0 := fun q hq ↦ by
    have hq_pos : 0 < -q := neg_pos.2 hq
    have hval : radialSlope g |q| * q = -g₁ (-q) := by
      rw [abs_of_neg hq, radialSlope_of_ne_zero g hq_pos.ne']
      field_simp [hq.ne]
      ring
    exact ⟨hval, by linarith [derivWithin_pos_of_pos hg hg0 hg2_pos hq_pos]⟩
  intro a b hab
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · have hba : 0 < -b := neg_pos.2 hb_neg
      have ha' : 0 < -a := neg_pos.2 ha_neg
      have hlt : g₁ (-b) < g₁ (-a) := hmono hba.le ha'.le (neg_lt_neg hab)
      change radialSlope g |a| * a < radialSlope g |b| * b
      rw [(hneg a ha_neg).1, (hneg b hb_neg).1]
      linarith
    · change radialSlope g |a| * a < radialSlope g |0| * 0
      simpa using (hneg a ha_neg).2
    · exact (hneg a ha_neg).2.trans (hpos b hb_pos).2
  · change radialSlope g |0| * 0 < radialSlope g |b| * b
    simpa using (hpos b hab).2
  · have hb_pos : 0 < b := ha_pos.trans hab
    change radialSlope g |a| * a < radialSlope g |b| * b
    rw [(hpos a ha_pos).1, (hpos b hb_pos).1]
    exact hmono ha_pos.le hb_pos.le hab

/-- One-dimensional profile constancy: if `‖ω‖ = 1`, `u_tilde ∈ C²(ℝ)`, and
`u(x) = u_tilde ⟪ω, x⟫_ℝ` solves `IsScalarEulerSolution (fun Z ↦ g ‖Z‖) u`, then `deriv u_tilde`
is constant on `ℝ` and `u` coincides with an affine map on `ℝ²`. -/
theorem affine_of_oneDim_profile_solution {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {ω : EuclideanSpace ℝ (Fin 2)} (hω : ‖ω‖ = 1) {u_tilde : ℝ → ℝ}
    (hu_tilde : ContDiff ℝ 2 u_tilde)
    (hsol : IsScalarEulerSolution (fun Z ↦ g ‖Z‖) (fun x ↦ u_tilde ⟪ω, x⟫)) :
    (∀ s₁ s₂ : ℝ, deriv u_tilde s₁ = deriv u_tilde s₂) ∧
      ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, ∀ x, u_tilde ⟪ω, x⟫ = f x := by
  let Ψ : ℝ → ℝ := fun q ↦ radialSlope g |q| * q
  let h : ℝ → ℝ := fun s ↦ Ψ (deriv u_tilde s)
  have hu_tilde_c1 : ContDiff ℝ 1 (deriv u_tilde) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv] at hu_tilde
    exact hu_tilde.2.2
  have hgrad_u : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∇ (fun x ↦ u_tilde ⟪ω, x⟫) y = deriv u_tilde ⟪ω, y⟫ • ω := fun y ↦ by
    have hder : HasDerivAt u_tilde (deriv u_tilde ⟪ω, y⟫) ⟪ω, y⟫ :=
      (hu_tilde.differentiable (by norm_num) ⟪ω, y⟫).hasDerivAt
    have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ u_tilde ⟪ω, x⟫)
        (deriv u_tilde ⟪ω, y⟫ • innerSL ℝ ω) y :=
      hder.comp_hasFDerivAt y (innerSL ℝ ω).hasFDerivAt
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hf.fderiv]
    simp [inner_smul_left]
  have hflux_vec : ∀ y : EuclideanSpace ℝ (Fin 2),
      ∇ (fun Z : EuclideanSpace ℝ (Fin 2) ↦ g ‖Z‖) (∇ (fun x ↦ u_tilde ⟪ω, x⟫) y) =
        h ⟪ω, y⟫ • ω := fun y ↦ by
    rw [hgrad_u y, gradient_comp_norm hg hg0, norm_smul, hω, mul_one, Real.norm_eq_abs,
      smul_smul]
  have hh_der : ∀ s : ℝ, HasDerivAt h
      (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) |deriv u_tilde s| *
        deriv (deriv u_tilde) s) s := fun s ↦
    (hasDerivAt_radialFlux hg hg0 (deriv u_tilde s)).comp s
      (hu_tilde_c1.differentiable one_ne_zero s).hasDerivAt
  have hh_deriv_zero : ∀ s : ℝ, deriv h s = 0 := fun s ↦ by
    have hdiv := hsol (s • ω)
    rw [divVecField_def] at hdiv
    have hinner_s : ⟪ω, s • ω⟫ = s := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hω, one_pow, mul_one]
    have hterm : ∀ α : Fin 2,
        fderiv ℝ (fun y ↦ (∇ (fun Z ↦ g ‖Z‖) (∇ (fun x ↦ u_tilde ⟪ω, x⟫) y)) α)
          (s • ω) (EuclideanSpace.single α 1) = deriv h s * (ω α) ^ 2 := fun α ↦ by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (∇ (fun Z ↦ g ‖Z‖) (∇ (fun x ↦ u_tilde ⟪ω, x⟫) y)) α) =
          fun y ↦ h ⟪ω, y⟫ * ω α := by
        ext y
        simp [hflux_vec y]
      rw [hfun]
      have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h ⟪ω, y⟫)
          (deriv h s • innerSL ℝ ω) (s • ω) := by
        have hd_h : HasDerivAt h (deriv h s) ⟪ω, s • ω⟫ := by
          rw [hinner_s]
          exact (hh_der s).differentiableAt.hasDerivAt
        exact hd_h.comp_hasFDerivAt (s • ω) (innerSL ℝ ω).hasFDerivAt
      have hd2 := (hd1.mul_const (ω α)).fderiv
      rw [hd2]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      have hcoord : ⟪ω, EuclideanSpace.single α (1 : ℝ)⟫ = ω α := by
        rw [EuclideanSpace.inner_single_right]
        simp
      rw [hcoord]
      ring
    simp_rw [hterm, ← Finset.mul_sum] at hdiv
    have hsum_sq : ∑ α : Fin 2, (ω α) ^ 2 = 1 := by
      have hnsq : ‖ω‖ ^ 2 = ∑ α : Fin 2, ‖ω α‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ ω
      rw [hω, one_pow] at hnsq
      simpa only [Real.norm_eq_abs, sq_abs] using hnsq.symm
    rw [hsum_sq, mul_one] at hdiv
    exact hdiv
  have hh_const : ∀ s₁ s₂ : ℝ, h s₁ = h s₂ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hh_der s).differentiableAt) hh_deriv_zero
  have hderiv_const : ∀ s₁ s₂ : ℝ, deriv u_tilde s₁ = deriv u_tilde s₂ := fun s₁ s₂ ↦
    (strictMono_radialFlux hg hg0 hg2_pos).injective (hh_const s₁ s₂)
  refine ⟨hderiv_const, ?_⟩
  let m : ℝ := deriv u_tilde 0
  have hu_linear : ∀ s : ℝ, u_tilde s = m * s + u_tilde 0 := by
    let φ : ℝ → ℝ := fun s ↦ u_tilde s - (m * s + u_tilde 0)
    have hφ_diff : Differentiable ℝ φ :=
      (hu_tilde.differentiable (by norm_num)).sub
        ((differentiable_id.const_mul m).add (differentiable_const _))
    have hφ_der : ∀ s : ℝ, deriv φ s = 0 := fun s ↦ by
      have hd := (((hu_tilde.differentiable (by norm_num) s).hasDerivAt).sub
        (((hasDerivAt_id s).const_mul m).add_const (u_tilde 0))).deriv
      change deriv φ s = _ at hd
      rw [hd, hderiv_const s 0, mul_one, sub_self]
    intro s
    have h0 := is_const_of_deriv_eq_zero hφ_diff hφ_der s 0
    dsimp [φ] at h0
    linarith
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    (m • (innerSL ℝ ω).toLinearMap).toAffineMap +
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin 2)) (u_tilde 0)
  exact ⟨f, fun x ↦ by simp [f, hu_linear ⟪ω, x⟫]⟩

/-- Admissible `C²([0, ∞))` radial profile predicate bundling `g'_+(0) = 0`, `g''_+ > 0` on
`(0, ∞)`, two-sided linear growth (1.7), and second-derivative decay (1.9) with exponent `μ`. -/
def IsAdmissibleRadialProfile (g : ℝ → ℝ) (μ : ℝ) : Prop :=
  ContDiffOn ℝ 2 g (Set.Ici 0) ∧
    derivWithin g (Set.Ici 0) 0 = 0 ∧
    (∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) ∧
    (∃ a₁ > 0, ∃ a₂ ≥ 0, ∃ a₃ > 0, ∃ a₄ ≥ 0,
      ∀ t ≥ 0, a₁ * t - a₂ ≤ g t ∧ g t ≤ a₃ * t + a₄) ∧
    (∃ a₅ > 0, ∀ t ≥ 0,
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t ≤ a₅ * (1 + t) ^ (-μ))

/-- Definitional expansion of `IsAdmissibleRadialProfile`. -/
theorem isAdmissibleRadialProfile_def (g : ℝ → ℝ) (μ : ℝ) :
    IsAdmissibleRadialProfile g μ ↔
      ContDiffOn ℝ 2 g (Set.Ici 0) ∧
        derivWithin g (Set.Ici 0) 0 = 0 ∧
        (∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t) ∧
        (∃ a₁ > 0, ∃ a₂ ≥ 0, ∃ a₃ > 0, ∃ a₄ ≥ 0,
          ∀ t ≥ 0, a₁ * t - a₂ ≤ g t ∧ g t ≤ a₃ * t + a₄) ∧
        (∃ a₅ > 0, ∀ t ≥ 0,
          derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t ≤ a₅ * (1 + t) ^ (-μ)) :=
  Iff.rfl

private lemma radial_profile_conds_of_deriv2 {g g₁ g₂ : ℝ → ℝ} {μ : ℝ}
    (hg_c2 : ContDiff ℝ 2 g) (hg1 : ∀ t, HasDerivAt g (g₁ t) t)
    (hg2 : ∀ t, HasDerivAt g₁ (g₂ t) t) (hg1_0 : g₁ 0 = 0) (hg2_pos : ∀ t > 0, 0 < g₂ t)
    (hgrowth : ∃ a₁ > 0, ∃ a₂ ≥ 0, ∃ a₃ > 0, ∃ a₄ ≥ 0,
      ∀ t ≥ 0, a₁ * t - a₂ ≤ g t ∧ g t ≤ a₃ * t + a₄)
    (hg2_up : ∃ a₅ > 0, ∀ t ≥ 0, g₂ t ≤ a₅ * (1 + t) ^ (-μ)) :
    IsAdmissibleRadialProfile g μ := by
  have hg₁_on : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin g (Set.Ici 0) t = g₁ t := fun t ht ↦
    (hg1 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hg₂_on : ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t = g₂ t := fun t ht ↦ by
    rw [derivWithin_congr hg₁_on (hg₁_on t ht)]
    exact (hg2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨hg_c2.contDiffOn, ?_, ?_, hgrowth, ?_⟩
  · rw [hg₁_on 0 self_mem_Ici, hg1_0]
  · intro t ht
    rw [hg₂_on t ht.le]
    exact hg2_pos t ht
  · obtain ⟨a₅, ha₅, hup⟩ := hg2_up
    refine ⟨a₅, ha₅, fun t ht ↦ ?_⟩
    rw [hg₂_on t ht]
    exact hup t ht

/-- Verification of regularity and conditions (1.7)–(1.9) for the minimal-surface radial profile
`g(t) = √(1 + t²)` with exponent `μ = 3`. -/
theorem sqrt_one_add_sq_radial_profile :
    IsAdmissibleRadialProfile (fun t ↦ Real.sqrt (1 + t ^ 2)) 3 := by
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
  let g₁ : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  let g₂ : ℝ → ℝ := fun t ↦ 1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))
  have hg_c2 : ContDiff ℝ 2 g :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity
  have hder1 : ∀ t : ℝ, HasDerivAt g (g₁ t) t := fun t ↦ by
    have hs : 0 < 1 + t ^ 2 := by positivity
    have hsqrt_ne : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h1 := (((hasDerivAt_id t).pow 2).const_add 1).sqrt hs.ne'
    have hrew : (2 * t ^ (2 - 1) * 1) / (2 * √(1 + t ^ 2)) = g₁ t := by
      dsimp [g₁]
      field_simp [hsqrt_ne]
    exact h1.congr_deriv hrew
  have hder2 : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have hs : 0 < 1 + t ^ 2 := by positivity
    have hsqrt_pos : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 hs
    have h1 := (hasDerivAt_id t).fun_div (hder1 t) hsqrt_pos.ne'
    have hrew : (1 * √(1 + t ^ 2) - t * g₁ t) / √(1 + t ^ 2) ^ 2 = g₂ t := by
      dsimp [g₁, g₂]
      have hsq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hs.le
      field_simp [hs.ne', hsqrt_pos.ne']
      rw [hsq]
      ring
    exact h1.congr_deriv hrew
  refine radial_profile_conds_of_deriv2 hg_c2 hder1 hder2 (by simp [g₁])
    (fun t _ ↦ by dsimp [g₂]; positivity) ?_ ?_
  · refine ⟨1, zero_lt_one, 0, le_rfl, 1, zero_lt_one, 1, zero_le_one, fun t ht ↦ ⟨?_, ?_⟩⟩
    · have hlt : Real.sqrt (t ^ 2) ≤ Real.sqrt (1 + t ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_sq ht] at hlt
      linarith
    · rw [one_mul, ← Real.sqrt_sq (by linarith : 0 ≤ t + 1)]
      exact Real.sqrt_le_sqrt (by nlinarith)
  · refine ⟨4, by norm_num, fun t ht ↦ ?_⟩
    dsimp [g₂]
    rw [Real.rpow_neg (by linarith : 0 ≤ 1 + t),
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : 1 + t ≤ √2 * √(1 + t ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_sq (by linarith : 0 ≤ 1 + t)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t - 1)])
    have hpow : (1 + t) ^ 3 ≤ (√2 * √(1 + t ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hle 3
    have hrhs : (√2 * √(1 + t ^ 2)) ^ 3 =
        (2 * √2) * ((1 + t ^ 2) * √(1 + t ^ 2)) := by
      calc (√2 * √(1 + t ^ 2)) ^ 3
          = (√2 ^ 2 * √2) * (√(1 + t ^ 2) ^ 2 * √(1 + t ^ 2)) := by ring
        _ = (2 * √2) * ((1 + t ^ 2) * √(1 + t ^ 2)) := by
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    have h2sqrt2 : 2 * √2 ≤ 4 := by
      have : √2 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hprod_pos : 0 ≤ (1 + t ^ 2) * √(1 + t ^ 2) := by positivity
    nlinarith

private lemma doubleIntegral_radial_profile_aux {k : ℝ → ℝ} {a₅ μ : ℝ}
    (hk_cont : Continuous k) (hk_pos : ∀ t ≥ 0, 0 < k t)
    (hk_lo_unit : ∃ c₀ > 0, ∀ r ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ k r)
    (hk_up : ∀ t ≥ 0, k t ≤ a₅ * (1 + t) ^ (-μ)) (ha₅ : 0 < a₅) (hμ : 1 < μ) :
    IsAdmissibleRadialProfile (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, k r) μ := by
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, k r
  let G₁ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hG₁_der : ∀ s : ℝ, HasDerivAt G₁ (k s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 s)
      hk_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hk_cont.continuousAt
  have hG₁_diff : Differentiable ℝ G₁ := fun s ↦ (hG₁_der s).differentiableAt
  have hG₁_cont : Continuous G₁ := hG₁_diff.continuous
  have hG₁_c1 : ContDiff ℝ 1 G₁ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hG₁_diff, (funext fun s ↦ (hG₁_der s).deriv) ▸ hk_cont⟩
  have hg_der : ∀ t : ℝ, HasDerivAt g (G₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hG₁_cont.intervalIntegrable 0 t)
      hG₁_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hG₁_cont.continuousAt
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_der t).differentiableAt
  have hg_c2 : ContDiff ℝ 2 g := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
    exact ⟨hg_diff, by simp, (funext fun t ↦ (hg_der t).deriv) ▸ hG₁_c1⟩
  obtain ⟨c₀, hc₀_pos, hk_c₀⟩ := hk_lo_unit
  have hG₁_nonneg : ∀ s ≥ 0, 0 ≤ G₁ s := fun s hs ↦
    intervalIntegral.integral_nonneg hs fun r hr ↦ (hk_pos r hr.1).le
  have hG₁_ge_c₀ : ∀ s ≥ 1, c₀ ≤ G₁ s := fun s hs ↦ by
    have hsplit : G₁ 1 + ∫ r in (1 : ℝ)..s, k r = G₁ s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hk_cont.intervalIntegrable 0 1) (hk_cont.intervalIntegrable 1 s)
    have h1 : c₀ ≤ G₁ 1 := by
      have h := intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_const (μ := volume)) (hk_cont.intervalIntegrable 0 1) hk_c₀
      simpa using h
    have h2 : 0 ≤ ∫ r in (1 : ℝ)..s, k r :=
      intervalIntegral.integral_nonneg hs fun r hr ↦ (hk_pos r (zero_le_one.trans hr.1)).le
    linarith
  have hG₁_le : ∀ s ≥ 0, G₁ s ≤ a₅ / (μ - 1) := fun s hs ↦ by
    have hsub_ne : 1 - μ ≠ 0 := by linarith
    let P : ℝ → ℝ := fun r ↦ a₅ * ((1 + r) ^ (1 - μ) / (1 - μ))
    have hP_der : ∀ r ∈ Set.uIcc 0 s, HasDerivAt P (a₅ * (1 + r) ^ (-μ)) r := fun r hr ↦ by
      rw [Set.uIcc_of_le hs] at hr
      have hr_pos : 0 < 1 + r := by linarith [hr.1]
      have h1 := (Real.hasDerivAt_rpow_const (x := 1 + r) (p := 1 - μ)
        (Or.inl hr_pos.ne')).comp r ((hasDerivAt_id r).const_add 1)
      have h2 := (h1.div_const (1 - μ)).const_mul a₅
      have hrew : a₅ * ((1 - μ) * (1 + r) ^ (1 - μ - 1) * 1 / (1 - μ)) =
          a₅ * (1 + r) ^ (-μ) := by
        rw [show (1 - μ - 1 : ℝ) = -μ by ring]
        field_simp [hsub_ne]
      exact h2.congr_deriv hrew
    have hcont_rhs : ContinuousOn (fun r ↦ a₅ * (1 + r) ^ (-μ)) (Set.Icc 0 s) := by
      refine continuousOn_const.mul
        (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_)
      intro r hr
      exact Or.inl (by linarith [hr.1])
    have hint_rhs := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_der
      (hcont_rhs.intervalIntegrable_of_Icc hs)
    have hmono : ∫ r in (0 : ℝ)..s, k r ≤ ∫ r in (0 : ℝ)..s, a₅ * (1 + r) ^ (-μ) :=
      intervalIntegral.integral_mono_on hs (hk_cont.intervalIntegrable 0 s)
        (hcont_rhs.intervalIntegrable_of_Icc hs) fun r hr ↦ hk_up r hr.1
    rw [hint_rhs] at hmono
    have hpow_pos : 0 < (1 + s) ^ (1 - μ) := Real.rpow_pos_of_pos (by linarith) _
    have hp_end : P s - P 0 ≤ a₅ / (μ - 1) := by
      dsimp [P]
      rw [add_zero, Real.one_rpow]
      have hrew : a₅ * ((1 + s) ^ (1 - μ) / (1 - μ)) - a₅ * (1 / (1 - μ)) =
          a₅ * (1 - (1 + s) ^ (1 - μ)) / (μ - 1) := by
        have hμ1 : μ - 1 ≠ 0 := by linarith
        field_simp [hsub_ne, hμ1]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
    exact hmono.trans hp_end
  refine radial_profile_conds_of_deriv2 hg_c2 hg_der hG₁_der (by simp [G₁])
    (fun t ht ↦ hk_pos t ht.le) ?_ ⟨a₅, ha₅, hk_up⟩
  refine ⟨c₀, hc₀_pos, c₀, hc₀_pos.le, a₅ / (μ - 1), div_pos ha₅ (sub_pos.2 hμ),
    0, le_rfl, fun t ht ↦ ⟨?_, ?_⟩⟩
  · by_cases ht1 : t ≤ 1
    · have hg_nn : 0 ≤ g t :=
        intervalIntegral.integral_nonneg ht fun s hs ↦ hG₁_nonneg s hs.1
      nlinarith
    · push Not at ht1
      have hsplit : g 1 + ∫ s in (1 : ℝ)..t, G₁ s = g t :=
        intervalIntegral.integral_add_adjacent_intervals
          (hG₁_cont.intervalIntegrable 0 1) (hG₁_cont.intervalIntegrable 1 t)
      have hg1_nn : 0 ≤ g 1 :=
        intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ hG₁_nonneg s hs.1
      have htail : c₀ * (t - 1) ≤ ∫ s in (1 : ℝ)..t, G₁ s := by
        have h : ∫ s in (1 : ℝ)..t, c₀ ≤ ∫ s in (1 : ℝ)..t, G₁ s :=
          intervalIntegral.integral_mono_on ht1.le intervalIntegrable_const
            (hG₁_cont.intervalIntegrable 1 t) fun s hs ↦ hG₁_ge_c₀ s hs.1
        simpa [mul_comm] using h
      linarith
  · rw [add_zero]
    have h : ∫ s in (0 : ℝ)..t, G₁ s ≤ ∫ s in (0 : ℝ)..t, a₅ / (μ - 1) :=
      intervalIntegral.integral_mono_on ht (hG₁_cont.intervalIntegrable 0 t)
        intervalIntegrable_const fun s hs ↦ hG₁_le s hs.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h.trans_eq (by ring)

/-- Verification of regularity and conditions (1.7)–(1.9) for the first prescribed-`μ` radial
profile `g(t) = ∫₀ᵗ ∫₀ˢ (1 + |r|)^(-μ) dr ds` for every `1 < μ` (in particular `3 ≤ μ`). -/
theorem doubleIntegral_one_add_abs_radial_profile {μ : ℝ} (hμ : 1 < μ) :
    IsAdmissibleRadialProfile
      (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, (1 + |r|) ^ (-μ)) μ := by
  refine doubleIntegral_radial_profile_aux (a₅ := 1) ?_ ?_ ?_ ?_ zero_lt_one hμ
  · refine Continuous.rpow_const (continuous_const.add continuous_abs) fun r ↦ ?_
    exact Or.inl (by linarith [abs_nonneg r])
  · intro t _
    exact Real.rpow_pos_of_pos (by linarith [abs_nonneg t]) _
  · refine ⟨(2 : ℝ) ^ (-μ), Real.rpow_pos_of_pos zero_lt_two _, fun r hr ↦ ?_⟩
    exact Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg r])
      (by rw [abs_of_nonneg hr.1]; linarith [hr.2]) (by linarith)
  · intro t ht
    rw [abs_of_nonneg ht, one_mul]

/-- Verification of regularity and conditions (1.7)–(1.9) for the second prescribed-`μ` radial
profile `g(t) = ∫₀ᵗ ∫₀ˢ (1 + r²)^(-μ / 2) dr ds` for every `1 < μ` (in particular `3 ≤ μ`). -/
theorem doubleIntegral_one_add_sq_radial_profile {μ : ℝ} (hμ : 1 < μ) :
    IsAdmissibleRadialProfile
      (fun t ↦ ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, (1 + r ^ 2) ^ (-μ / 2)) μ := by
  refine doubleIntegral_radial_profile_aux (a₅ := (2 : ℝ) ^ (μ / 2)) ?_ ?_ ?_ ?_
    (Real.rpow_pos_of_pos zero_lt_two _) hμ
  · refine Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) fun r ↦ ?_
    exact Or.inl (by linarith [sq_nonneg r])
  · intro t _
    exact Real.rpow_pos_of_pos (by linarith [sq_nonneg t]) _
  · refine ⟨(2 : ℝ) ^ (-μ / 2), Real.rpow_pos_of_pos zero_lt_two _, fun r hr ↦ ?_⟩
    exact Real.rpow_le_rpow_of_nonpos (by linarith [sq_nonneg r])
      (by nlinarith [hr.1, hr.2]) (by linarith)
  · intro t ht
    have hbase : (1 + t) ^ 2 / 2 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by linarith : -μ / 2 ≤ 0)
    have hrew : ((1 + t) ^ 2 / 2) ^ (-μ / 2) = (2 : ℝ) ^ (μ / 2) * (1 + t) ^ (-μ) := by
      rw [Real.div_rpow (by positivity) zero_le_two,
        ← Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul (by linarith),
        div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm _ ((2 : ℝ) ^ (-(-μ / 2)))]
      congr 2 <;> ring
    rwa [hrew] at hpow

end ConvexityAndProfileReduction

/-! ### Section 4: Failure of the Nitsche Criterion under Linear Growth -/

section NitscheCriterion

/-- Integrability of `g''(t)` on `[1, ∞)` for a convex radial profile of linear growth. -/
theorem integrableOn_deriv2_Ici_one {g : ℝ → ℝ} {a₃ a₄ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_up : ∀ t ≥ 0, g t ≤ a₃ * t + a₄) :
    IntegrableOn (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0)) (Set.Ici 1) volume := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  obtain ⟨g_inf, -, htend⟩ := exists_tendsto_derivWithin_atTop hg hg0 hg2_pos hg_up
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  have hder : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    exact ((hg₁_c1.differentiableOn one_ne_zero t ht_pos.le).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds ht_pos)
  have hioi : IntegrableOn g₂ (Set.Ioi 1) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hder
      (fun t ht ↦ (hg2_pos t (zero_lt_one.trans ht)).le) htend
  exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hioi

/-- Integrability of `s ↦ (1 / √s) * g''(√s)` on `[1, ∞)` for a convex radial profile of linear
growth. -/
theorem integrableOn_inv_sqrt_mul_deriv2_sqrt_Ici_one {g : ℝ → ℝ} {a₃ a₄ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_up : ∀ t ≥ 0, g t ≤ a₃ * t + a₄) :
    IntegrableOn
      (fun s ↦ (1 / Real.sqrt s) *
        derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt s))
      (Set.Ici 1) volume := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  obtain ⟨g_inf, -, htend⟩ := exists_tendsto_derivWithin_atTop hg hg0 hg2_pos hg_up
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)
  let H : ℝ → ℝ := fun s ↦ 2 * g₁ (Real.sqrt s)
  have hH_der : ∀ s ∈ Set.Ici (1 : ℝ),
      HasDerivAt H ((1 / Real.sqrt s) * g₂ (Real.sqrt s)) s := fun s hs ↦ by
    have hs_pos : 0 < s := zero_lt_one.trans_le hs
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs_pos
    have hg₁_der : HasDerivAt g₁ (g₂ (Real.sqrt s)) (Real.sqrt s) :=
      ((hg₁_c1.differentiableOn one_ne_zero _ hsqrt_pos.le).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds hsqrt_pos)
    have hcomp := (hg₁_der.comp s (Real.hasDerivAt_sqrt hs_pos.ne')).const_mul 2
    have hrew : 2 * (g₂ (Real.sqrt s) * (1 / (2 * Real.sqrt s))) =
        (1 / Real.sqrt s) * g₂ (Real.sqrt s) := by
      field_simp [hsqrt_pos.ne']
    exact hcomp.congr_deriv hrew
  have hH_tend : Tendsto H atTop (𝓝 (2 * g_inf)) :=
    (htend.comp Real.tendsto_sqrt_atTop).const_mul 2
  have hioi : IntegrableOn (fun s ↦ (1 / Real.sqrt s) * g₂ (Real.sqrt s)) (Set.Ioi 1) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hH_der
      (fun s hs ↦ by
        have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 (zero_lt_one.trans hs)
        exact mul_nonneg (by positivity) (hg2_pos _ hsqrt_pos).le)
      hH_tend
  exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hioi

/-- Auxiliary Nitsche profile `f(t) = g(√t)`. -/
noncomputable def nitscheF (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g (Real.sqrt t)

/-- Definitional expansion of `nitscheF`. -/
theorem nitscheF_def (g : ℝ → ℝ) (t : ℝ) :
    nitscheF g t = g (Real.sqrt t) :=
  rfl

/-- Auxiliary Nitsche ratio `λ(t) = 2 f''(t) / f'(t)` where `f(t) = g(√t)`. -/
noncomputable def nitscheLambda (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * deriv (deriv (nitscheF g)) t / deriv (nitscheF g) t

/-- Definitional expansion of `nitscheLambda`. -/
theorem nitscheLambda_def (g : ℝ → ℝ) (t : ℝ) :
    nitscheLambda g t = 2 * deriv (deriv (nitscheF g)) t / deriv (nitscheF g) t :=
  rfl

private lemma deriv_nitscheF_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    deriv (nitscheF g) t = derivWithin g (Set.Ici 0) (Real.sqrt t) / (2 * Real.sqrt t) := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hg_der : HasDerivAt g (derivWithin g (Set.Ici 0) (Real.sqrt t)) (Real.sqrt t) :=
    (((hg.differentiableOn (by norm_num)) _ hsqrt_pos.le).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds hsqrt_pos)
  have hcomp := hg_der.comp t (Real.hasDerivAt_sqrt ht.ne')
  have hrew : derivWithin g (Set.Ici 0) (Real.sqrt t) * (1 / (2 * Real.sqrt t)) =
      derivWithin g (Set.Ici 0) (Real.sqrt t) / (2 * Real.sqrt t) := by
    ring
  exact (hcomp.congr_deriv hrew).deriv

private lemma deriv2_nitscheF_of_pos {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Set.Ici 0))
    {t : ℝ} (ht : 0 < t) :
    deriv (deriv (nitscheF g)) t =
      (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t) * Real.sqrt t -
        derivWithin g (Set.Ici 0) (Real.sqrt t)) / (4 * t * Real.sqrt t) := by
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hev : deriv (nitscheF g) =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * radialSlope g (Real.sqrt s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs_sqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
    rw [deriv_nitscheF_of_pos hg hs, radialSlope_of_ne_zero g hs_sqrt.ne']
    ring
  have hcomp := ((hasDerivAt_radialSlope hg hsqrt_pos).comp t
    (Real.hasDerivAt_sqrt ht.ne')).const_mul (1 / 2 : ℝ)
  have hrew : (1 / 2 : ℝ) *
        (((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t) * Real.sqrt t -
          derivWithin g (Set.Ici 0) (Real.sqrt t)) / Real.sqrt t ^ 2) *
          (1 / (2 * Real.sqrt t))) =
      (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t) * Real.sqrt t -
        derivWithin g (Set.Ici 0) (Real.sqrt t)) / (4 * t * Real.sqrt t) := by
    rw [Real.sq_sqrt ht.le]
    field_simp [ht.ne', hsqrt_pos.ne']
    ring
  have hcomp' : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * radialSlope g (Real.sqrt s))
      ((derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t) * Real.sqrt t -
        derivWithin g (Set.Ici 0) (Real.sqrt t)) / (4 * t * Real.sqrt t)) t := by
    simpa only [Function.comp_def] using hcomp.congr_deriv hrew
  exact (hcomp'.congr_of_eventuallyEq hev).deriv

/-- First algebraic identity for the Nitsche integrand on `(0, ∞)`:
`((1 + t λ(t)) / (2 + t λ(t))) * (1 / t) =
  (g''(√t) / ((1 / √t) g'(√t) + g''(√t))) * (1 / t)`. -/
theorem nitscheLambda_ratio_eq_deriv2 {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    (1 + t * nitscheLambda g t) / (2 + t * nitscheLambda g t) * (1 / t) =
      derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t) /
        ((1 / Real.sqrt t) * derivWithin g (Set.Ici 0) (Real.sqrt t) +
          derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t)) * (1 / t) := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hg₁_pos : 0 < g₁ (Real.sqrt t) := derivWithin_pos_of_pos hg hg0 hg2_pos hsqrt_pos
  have hg₂_pos : 0 < g₂ (Real.sqrt t) := hg2_pos (Real.sqrt t) hsqrt_pos
  have hsum_pos : 0 < (1 / Real.sqrt t) * g₁ (Real.sqrt t) + g₂ (Real.sqrt t) := by positivity
  have hsum2_pos : 0 < g₁ (Real.sqrt t) + Real.sqrt t * g₂ (Real.sqrt t) := by positivity
  rw [nitscheLambda_def, deriv_nitscheF_of_pos hg ht, deriv2_nitscheF_of_pos hg ht]
  change (1 + t * (2 * ((g₂ (Real.sqrt t) * Real.sqrt t - g₁ (Real.sqrt t)) /
        (4 * t * Real.sqrt t)) / (g₁ (Real.sqrt t) / (2 * Real.sqrt t)))) /
      (2 + t * (2 * ((g₂ (Real.sqrt t) * Real.sqrt t - g₁ (Real.sqrt t)) /
        (4 * t * Real.sqrt t)) / (g₁ (Real.sqrt t) / (2 * Real.sqrt t)))) * (1 / t) =
    g₂ (Real.sqrt t) / ((1 / Real.sqrt t) * g₁ (Real.sqrt t) + g₂ (Real.sqrt t)) * (1 / t)
  have htl : t * (2 * ((g₂ (Real.sqrt t) * Real.sqrt t - g₁ (Real.sqrt t)) /
        (4 * t * Real.sqrt t)) / (g₁ (Real.sqrt t) / (2 * Real.sqrt t))) =
      (Real.sqrt t * g₂ (Real.sqrt t) - g₁ (Real.sqrt t)) / g₁ (Real.sqrt t) := by
    field_simp [ht.ne', hsqrt_pos.ne', hg₁_pos.ne']
    ring
  rw [htl]
  set s := Real.sqrt t
  set a := g₁ s
  set b := g₂ s
  have ha : a ≠ 0 := hg₁_pos.ne'
  have hs : s ≠ 0 := hsqrt_pos.ne'
  have hsum : 1 / s * a + b ≠ 0 := hsum_pos.ne'
  have hsum2 : a + s * b ≠ 0 := hsum2_pos.ne'
  have ht_eq : t = s ^ 2 := (Real.sq_sqrt ht.le).symm
  rw [ht_eq]
  have h1 : 1 + (s * b - a) / a = (s * b) / a := by
    field_simp [ha]
    ring
  have h2 : 2 + (s * b - a) / a = (a + s * b) / a := by
    field_simp [ha]
    ring
  have h3 : 1 / s * a + b = (a + s * b) / s := by
    field_simp [hs]
  rw [h1, h2, h3]
  field_simp [hs, ha, hsum2]

/-- Second algebraic identity for the Nitsche integrand on `(0, ∞)`:
`((1 + t λ(t)) / (2 + t λ(t))) * (1 / t) = 1 / (t + (√t / g''(√t)) * g'(√t))`. -/
theorem nitscheLambda_ratio_eq_inv {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 < t) :
    (1 + t * nitscheLambda g t) / (2 + t * nitscheLambda g t) * (1 / t) =
      1 / (t + (Real.sqrt t /
        derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t)) *
          derivWithin g (Set.Ici 0) (Real.sqrt t)) := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hg₁_pos : 0 < g₁ (Real.sqrt t) := derivWithin_pos_of_pos hg hg0 hg2_pos hsqrt_pos
  have hg₂_pos : 0 < g₂ (Real.sqrt t) := hg2_pos (Real.sqrt t) hsqrt_pos
  have hden1_pos : 0 < (1 / Real.sqrt t) * g₁ (Real.sqrt t) + g₂ (Real.sqrt t) := by positivity
  have hden2_pos : 0 < t + (Real.sqrt t / g₂ (Real.sqrt t)) * g₁ (Real.sqrt t) := by positivity
  rw [nitscheLambda_ratio_eq_deriv2 hg hg0 hg2_pos ht]
  change g₂ (Real.sqrt t) / ((1 / Real.sqrt t) * g₁ (Real.sqrt t) + g₂ (Real.sqrt t)) * (1 / t) =
    1 / (t + (Real.sqrt t / g₂ (Real.sqrt t)) * g₁ (Real.sqrt t))
  set s := Real.sqrt t
  set a := g₁ s
  set b := g₂ s
  have hs : s ≠ 0 := hsqrt_pos.ne'
  have hb : b ≠ 0 := hg₂_pos.ne'
  have hden1 : 1 / s * a + b ≠ 0 := hden1_pos.ne'
  have hden2 : t + s / b * a ≠ 0 := hden2_pos.ne'
  have ht_eq : t = s ^ 2 := (Real.sq_sqrt ht.le).symm
  rw [ht_eq] at hden2 ⊢
  field_simp [hs, hb, hden1, hden2]
  ring

/-- Pointwise upper bound on the Nitsche integrand for `1 ≤ t`:
`((1 + t λ(t)) / (2 + t λ(t))) * (1 / t) ≤ (1 / g'(1)) * (g''(√t) / √t)`. -/
theorem nitscheLambda_ratio_le_of_one_le {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    {t : ℝ} (ht : 1 ≤ t) :
    (1 + t * nitscheLambda g t) / (2 + t * nitscheLambda g t) * (1 / t) ≤
      (1 / derivWithin g (Set.Ici 0) 1) *
        (derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) (Real.sqrt t) / Real.sqrt t) := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsqrt_ge_one : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht
  have hsqrt_pos : 0 < Real.sqrt t := zero_lt_one.trans_le hsqrt_ge_one
  have hg₁_one_pos : 0 < g₁ 1 := derivWithin_pos_of_pos hg hg0 hg2_pos zero_lt_one
  have hg₁_mono : g₁ 1 ≤ g₁ (Real.sqrt t) :=
    (strictMonoOn_derivWithin_Ici hg hg2_pos).monotoneOn zero_le_one hsqrt_pos.le hsqrt_ge_one
  have hg₂_pos : 0 < g₂ (Real.sqrt t) := hg2_pos (Real.sqrt t) hsqrt_pos
  rw [nitscheLambda_ratio_eq_inv hg hg0 hg2_pos ht_pos]
  change 1 / (t + (Real.sqrt t / g₂ (Real.sqrt t)) * g₁ (Real.sqrt t)) ≤
    (1 / g₁ 1) * (g₂ (Real.sqrt t) / Real.sqrt t)
  have hrhs_eq : (1 / g₁ 1) * (g₂ (Real.sqrt t) / Real.sqrt t) =
      1 / ((Real.sqrt t / g₂ (Real.sqrt t)) * g₁ 1) := by
    field_simp [hg₁_one_pos.ne', hg₂_pos.ne', hsqrt_pos.ne']
  rw [hrhs_eq]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle : (Real.sqrt t / g₂ (Real.sqrt t)) * g₁ 1 ≤
      (Real.sqrt t / g₂ (Real.sqrt t)) * g₁ (Real.sqrt t) :=
    mul_le_mul_of_nonneg_left hg₁_mono (by positivity)
  linarith

/-- Convergence of the Nitsche integral on `[1, ∞)` for any convex `C²` radial profile of linear
growth, showing that the Nitsche non-Bernstein criterion cannot be satisfied. -/
theorem integrableOn_nitscheLambda_ratio_Ici_one {g : ℝ → ℝ} {a₃ a₄ : ℝ}
    (hg : ContDiffOn ℝ 2 g (Set.Ici 0)) (hg0 : derivWithin g (Set.Ici 0) 0 = 0)
    (hg2_pos : ∀ t > 0, 0 < derivWithin (derivWithin g (Set.Ici 0)) (Set.Ici 0) t)
    (hg_up : ∀ t ≥ 0, g t ≤ a₃ * t + a₄) :
    IntegrableOn
      (fun t ↦ (1 + t * nitscheLambda g t) / (2 + t * nitscheLambda g t) * (1 / t))
      (Set.Ici 1) volume := by
  let g₁ := derivWithin g (Set.Ici 0)
  let g₂ := derivWithin g₁ (Set.Ici 0)
  have hg₁_one_pos : 0 < g₁ 1 := derivWithin_pos_of_pos hg hg0 hg2_pos zero_lt_one
  have hdom : IntegrableOn
      (fun t ↦ (1 / g₁ 1) * ((1 / Real.sqrt t) * g₂ (Real.sqrt t))) (Set.Ici 1) volume :=
    (integrableOn_inv_sqrt_mul_deriv2_sqrt_Ici_one hg hg0 hg2_pos hg_up).const_mul (1 / g₁ 1)
  let F_rhs : ℝ → ℝ := fun t ↦
    g₂ (Real.sqrt t) / ((1 / Real.sqrt t) * g₁ (Real.sqrt t) + g₂ (Real.sqrt t)) * (1 / t)
  have hg₁_cont : ContinuousOn g₁ (Set.Ici 0) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hg₂_cont : ContinuousOn g₂ (Set.Ici 0) :=
    (hg.derivWithin (uniqueDiffOn_Ici 0) (m := 1) (by norm_num)).continuousOn_derivWithin
      (uniqueDiffOn_Ici 0) le_rfl
  have hsqrt_maps : MapsTo Real.sqrt (Set.Ici 1) (Set.Ici 0) := fun t _ ↦ Real.sqrt_nonneg t
  have hF_rhs_cont : ContinuousOn F_rhs (Set.Ici 1) := by
    have hc_g₁ : ContinuousOn (fun t ↦ g₁ (Real.sqrt t)) (Set.Ici 1) :=
      hg₁_cont.comp Real.continuous_sqrt.continuousOn hsqrt_maps
    have hc_g₂ : ContinuousOn (fun t ↦ g₂ (Real.sqrt t)) (Set.Ici 1) :=
      hg₂_cont.comp Real.continuous_sqrt.continuousOn hsqrt_maps
    have hc_inv_sqrt : ContinuousOn (fun t ↦ 1 / Real.sqrt t) (Set.Ici 1) :=
      continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
        (Real.sqrt_pos.2 (zero_lt_one.trans_le ht)).ne'
    have hc_den : ContinuousOn
        (fun t ↦ (1 / Real.sqrt t) * g₁ (Real.sqrt t) + g₂ (Real.sqrt t)) (Set.Ici 1) :=
      (hc_inv_sqrt.mul hc_g₁).add hc_g₂
    refine (hc_g₂.div hc_den fun t ht ↦ ?_).mul
      (continuousOn_const.div continuousOn_id fun t ht ↦ (zero_lt_one.trans_le ht).ne')
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 (zero_lt_one.trans_le ht)
    have h1 : 0 < g₁ (Real.sqrt t) := derivWithin_pos_of_pos hg hg0 hg2_pos hsqrt_pos
    have h2 : 0 < g₂ (Real.sqrt t) := hg2_pos (Real.sqrt t) hsqrt_pos
    positivity
  have hmeas_rhs : AEStronglyMeasurable F_rhs (volume.restrict (Set.Ici 1)) :=
    hF_rhs_cont.aestronglyMeasurable measurableSet_Ici
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (1 + t * nitscheLambda g t) / (2 + t * nitscheLambda g t) * (1 / t))
      (volume.restrict (Set.Ici 1)) := by
    refine hmeas_rhs.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact (nitscheLambda_ratio_eq_deriv2 hg hg0 hg2_pos (zero_lt_one.trans_le ht)).symm
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht_pos
  have hnn : 0 ≤ (1 + t * nitscheLambda g t) / (2 + t * nitscheLambda g t) * (1 / t) := by
    rw [nitscheLambda_ratio_eq_inv hg hg0 hg2_pos ht_pos]
    have h1 : 0 < g₁ (Real.sqrt t) := derivWithin_pos_of_pos hg hg0 hg2_pos hsqrt_pos
    have h2 : 0 < g₂ (Real.sqrt t) := hg2_pos (Real.sqrt t) hsqrt_pos
    positivity
  rw [Real.norm_of_nonneg hnn]
  refine (nitscheLambda_ratio_le_of_one_le hg hg0 hg2_pos ht).trans_eq ?_
  ring

end NitscheCriterion

end Papers.arxiv_2101_00623

end
