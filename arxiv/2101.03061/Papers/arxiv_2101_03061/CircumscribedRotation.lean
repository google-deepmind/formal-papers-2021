module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.CircumscribedDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Rotating-Line Convexity and Perturbation Infrastructure for Circumscribed Polygons

Shared analytic and geometric perturbation lemmas for Section 4.1 (``) of
Csenge Lili Ködmön and Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon"
(`arXiv:2101.03061v3`), including the strict-convexity refutation of lines 435–436 and the
refutation of Remark 7 (``).

## Main declarations

* `perimRotation_sum_gt_two_mul`: strict midpoint convexity of the exact rotating-line perimeter
  contribution `h₁ * Real.cot (β₁ / 2) + h₂ * Real.cot (β₂ / 2)`.
* `paperObjective_sum_gt_two_mul`, `paperObjective_not_strictConcaveOn`: strict midpoint convexity
  of the paper's stated side-length objective `d₁ / Real.sin β₁ + d₂ / Real.sin β₂` (refuting the
  concavity assertion in lines 435–436 of the source).
* `rot_side_sum_gt_two`: algebraic strict-convexity inequality used for rotating edge `0` by `± θ`.
* `decomp_unit_rightAngleRotation`, `inner_sq_add_areaForm_sq_of_unit`: orthonormal planar frame
  decomposition and Pythagorean identity for unit vectors.
* `exists_pos_isStrictlyPosConvex_of_continuousAt`, `perimeter_sub_eq_three_edges`: openness of
  strict positive convexity and three-edge perimeter variation formula.
* `rem_circum_perim_counterexample`: refutation of Remark 7 (``,
  lines 443–445).

## Source correspondence

* `arxiv_re_revised.tex` (``, Section 4.1,
  lines 434–445):
  - Rotating-line objective (lines 435–436): `perimRotation_sum_gt_two_mul`,
    `paperObjective_sum_gt_two_mul`, `paperObjective_not_strictConcaveOn`.
  - Remark 7 (``, lines 443–445): `rem_circum_perim_counterexample`.

## Formalization notes

* In `arXiv:2101.03061v3`, proof of Theorem 5 (``, lines 434–438), the
  paper asserts that `d_{i-1} / sin β_i + d_{i+1} / sin β_{i+1}` is strictly concave in `β_i`
  (while also omitting the adjacent-edge contributions). Both the stated side-length expression
  (`paperObjective_sum_gt_two_mul`, `paperObjective_not_strictConcaveOn`) and the true total
  perimeter contribution (`perimRotation_sum_gt_two_mul`) are strictly convex on `(0, π)`.
* In Remark 7 (``, lines 443–445), the uniqueness claim for `q_{i+1}` along
  the supporting line `L` fails when `β_i > π / 2`: `rem_circum_perim_counterexample` constructs
  two distinct circumscribed quadrilaterals on the same supporting line through `p₀` with the same
  `q₀` and distinct `q₁ ≠ q₁'` both satisfying `(\ref{eq:circum_perim})`.
-/

public section

open Module Set Polygon
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Strict Midpoint Convexity of the Rotating-Line Perimeter Objectives -/

section RotationConvexity

private lemma cot_half_midpoint_strict_convex {β θ : ℝ}
    (_hβ0 : 0 < β) (_hβπ : β < Real.pi) (hθ0 : 0 < θ) (hθ1 : θ < β) (hθ2 : θ < Real.pi - β) :
    2 * Real.cot (β / 2) < Real.cot ((β - θ) / 2) + Real.cot ((β + θ) / 2) := by
  let a := β / 2
  let d := θ / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha2 : a < Real.pi / 2 := by dsimp [a]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hda : d < a := by dsimp [a, d]; linarith
  have had : a + d < Real.pi / 2 := by dsimp [a, d]; linarith
  have h_sa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have h_ca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha2⟩
  have h_sd : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have h_sm : 0 < Real.sin (a - d) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h_sp : 0 < Real.sin (a + d) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hprod : Real.sin (a - d) * Real.sin (a + d) = Real.sin a ^ 2 - Real.sin d ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq d]
  have hsum : Real.sin (a + d) * Real.cos (a - d) + Real.sin (a - d) * Real.cos (a + d) =
      2 * Real.sin a * Real.cos a := by
    have h := Real.sin_add (a + d) (a - d)
    rw [show (a + d) + (a - d) = 2 * a by ring, Real.sin_two_mul] at h
    linarith
  have hident : Real.cot (a - d) + Real.cot (a + d) - 2 * Real.cot a =
      2 * Real.cos a * Real.sin d ^ 2 / (Real.sin a * (Real.sin (a - d) * Real.sin (a + d))) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
    field_simp [h_sm.ne', h_sp.ne', h_sa.ne']
    nlinarith [hprod, hsum]
  have hpos : 0 < 2 * Real.cos a * Real.sin d ^ 2 /
      (Real.sin a * (Real.sin (a - d) * Real.sin (a + d))) := by positivity
  have hsub_eq : (β - θ) / 2 = a - d := by dsimp [a, d]; ring
  have hadd_eq : (β + θ) / 2 = a + d := by dsimp [a, d]; ring
  rw [hsub_eq, hadd_eq]
  change 2 * Real.cot a < _
  linarith

/-- Strict midpoint convexity of the exact rotating-line perimeter contribution
`h₁ * cot (β₁ / 2) + h₂ * cot (β₂ / 2)` as the supporting line rotates by `± θ` around a unique
contact vertex `p_j`, moving the interior angles from `(β₁, β₂)` to `(β₁ - θ, β₂ + θ)` and
`(β₁ + θ, β₂ - θ)`. -/
theorem perimRotation_sum_gt_two_mul {h₁ h₂ β₁ β₂ θ : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hβ₁0 : 0 < β₁) (hβ₁π : β₁ < Real.pi)
    (hβ₂0 : 0 < β₂) (hβ₂π : β₂ < Real.pi)
    (hθ0 : 0 < θ) (hθ₁ : θ < β₁) (hθ₁' : θ < Real.pi - β₁)
    (hθ₂ : θ < β₂) (hθ₂' : θ < Real.pi - β₂) :
    2 * (h₁ * Real.cot (β₁ / 2) + h₂ * Real.cot (β₂ / 2)) <
      (h₁ * Real.cot ((β₁ - θ) / 2) + h₂ * Real.cot ((β₂ + θ) / 2)) +
      (h₁ * Real.cot ((β₁ + θ) / 2) + h₂ * Real.cot ((β₂ - θ) / 2)) := by
  have hc1 := cot_half_midpoint_strict_convex hβ₁0 hβ₁π hθ0 hθ₁ hθ₁'
  have hc2 := cot_half_midpoint_strict_convex hβ₂0 hβ₂π hθ0 hθ₂ hθ₂'
  nlinarith

private lemma inv_sin_midpoint_strict_convex {β θ : ℝ}
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hθ0 : 0 < θ) (hθ1 : θ < β) (hθ2 : θ < Real.pi - β) :
    2 / Real.sin β < 1 / Real.sin (β - θ) + 1 / Real.sin (β + θ) := by
  have hθ_half : θ < Real.pi / 2 := by linarith
  have h_sb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  have h_sm : 0 < Real.sin (β - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h_sp : 0 < Real.sin (β + θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h_ct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_half⟩
  have h_ct1 : Real.cos θ < 1 := by
    have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hprod : Real.sin (β - θ) * Real.sin (β + θ) = Real.sin β ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.sin_sub, Real.sin_add]
    nlinarith [Real.sin_sq_add_cos_sq β, Real.sin_sq_add_cos_sq θ]
  have hsum : Real.sin (β + θ) + Real.sin (β - θ) = 2 * Real.sin β * Real.cos θ := by
    rw [Real.sin_add, Real.sin_sub]; ring
  have hident : 1 / Real.sin (β - θ) + 1 / Real.sin (β + θ) - 2 / Real.sin β =
      2 * (1 - Real.cos θ) * (Real.cos θ + Real.cos β ^ 2) /
        (Real.sin β * (Real.sin (β - θ) * Real.sin (β + θ))) := by
    field_simp [h_sm.ne', h_sp.ne', h_sb.ne']
    nlinarith [hprod, hsum, Real.sin_sq_add_cos_sq β, Real.sin_sq_add_cos_sq θ]
  have hpos : 0 < 2 * (1 - Real.cos θ) * (Real.cos θ + Real.cos β ^ 2) /
      (Real.sin β * (Real.sin (β - θ) * Real.sin (β + θ))) := by
    have hnum : 0 < 2 * (1 - Real.cos θ) * (Real.cos θ + Real.cos β ^ 2) :=
      mul_pos (mul_pos two_pos (sub_pos.mpr h_ct1)) (by positivity)
    exact div_pos hnum (mul_pos h_sb (mul_pos h_sm h_sp))
  linarith

/-- Strict midpoint convexity of the paper's stated side-length objective
`d₁ / Real.sin β₁ + d₂ / Real.sin β₂` (lines 435–436 of `arXiv:2101.03061v3`), showing that it
is strictly convex rather than strictly concave. -/
theorem paperObjective_sum_gt_two_mul {d₁ d₂ β₁ β₂ θ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hβ₁0 : 0 < β₁) (hβ₁π : β₁ < Real.pi)
    (hβ₂0 : 0 < β₂) (hβ₂π : β₂ < Real.pi)
    (hθ0 : 0 < θ) (hθ₁ : θ < β₁) (hθ₁' : θ < Real.pi - β₁)
    (hθ₂ : θ < β₂) (hθ₂' : θ < Real.pi - β₂) :
    2 * (d₁ / Real.sin β₁ + d₂ / Real.sin β₂) <
      (d₁ / Real.sin (β₁ - θ) + d₂ / Real.sin (β₂ + θ)) +
      (d₁ / Real.sin (β₁ + θ) + d₂ / Real.sin (β₂ - θ)) := by
  have hs1 := inv_sin_midpoint_strict_convex hβ₁0 hβ₁π hθ0 hθ₁ hθ₁'
  have hs2 := inv_sin_midpoint_strict_convex hβ₂0 hβ₂π hθ0 hθ₂ hθ₂'
  have h1 : 2 * (d₁ / Real.sin β₁) < d₁ / Real.sin (β₁ - θ) + d₁ / Real.sin (β₁ + θ) := by
    have := mul_lt_mul_of_pos_left hs1 hd₁; ring_nf at this ⊢; linarith
  have h2 : 2 * (d₂ / Real.sin β₂) < d₂ / Real.sin (β₂ - θ) + d₂ / Real.sin (β₂ + θ) := by
    have := mul_lt_mul_of_pos_left hs2 hd₂; ring_nf at this ⊢; linarith
  linarith

/-- Concrete counterexample refuting the strict-concavity assertion in lines 435–436 of
`arXiv:2101.03061v3`: for `d₁ = d₂ = 1` and `γ = 0` (`β₁ + β₂ = π`), the objective
`f(β) = 1 / sin β + 1 / sin (π - β)` fails to be concave on `(0, π)`, since at `β = π / 2` with
step `θ = π / 4` we have `2 * f (π / 2) < f (π / 4) + f (3 * π / 4)`. -/
theorem paperObjective_not_strictConcaveOn :
    ¬ StrictConcaveOn ℝ (Set.Ioo 0 Real.pi)
      (fun β : ℝ ↦ 1 / Real.sin β + 1 / Real.sin (Real.pi - β)) := by
  intro hconc
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have h2 : 3 * Real.pi / 4 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hne : Real.pi / 4 ≠ 3 * Real.pi / 4 := by linarith
  have hineq := hconc.2 h1 h2 hne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (Real.pi / 4) + (1 / 2 : ℝ) • (3 * Real.pi / 4) = Real.pi / 2 := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hineq
  have hconv := paperObjective_sum_gt_two_mul (d₁ := 1) (d₂ := 1)
    (β₁ := Real.pi / 2) (β₂ := Real.pi / 2) (θ := Real.pi / 4)
    zero_lt_one zero_lt_one (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have heq1 : Real.pi - Real.pi / 4 = 3 * Real.pi / 4 := by ring
  have heq2 : Real.pi - 3 * Real.pi / 4 = Real.pi / 4 := by ring
  have heq3 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  have heq4 : Real.pi / 2 + Real.pi / 4 = 3 * Real.pi / 4 := by ring
  have heq5 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  simp only [smul_eq_mul] at hineq
  rw [heq1, heq2, heq3] at hineq
  rw [heq4, heq5] at hconv
  linarith

/-- Strict midpoint inequality used when rotating edge `0` by `± θ` around a unique contact vertex.
-/
theorem rot_side_sum_gt_two {β θ : ℝ}
    (hβ0 : 0 < β) (hβπ : β < Real.pi) (hθ0 : 0 < θ) (hθ1 : θ < β) (hθ2 : θ < Real.pi - β) :
    2 < (Real.sin β + Real.sin θ) / Real.sin (β - θ) +
      (Real.sin β - Real.sin θ) / Real.sin (β + θ) := by
  have hsm : 0 < Real.sin (β - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsp : 0 < Real.sin (β + θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcb_gt : -1 < Real.cos β := by
    have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
    nlinarith [Real.sin_sq_add_cos_sq β]
  have hct_lt : Real.cos θ < 1 := by
    have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsum_cos : 0 < Real.cos θ + Real.cos β := by
    have hmono : Real.cos (Real.pi - β) < Real.cos θ :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ2
    rw [Real.cos_pi_sub] at hmono
    linarith
  have hnum_eq :
      (Real.sin β + Real.sin θ) * Real.sin (β + θ) +
        (Real.sin β - Real.sin θ) * Real.sin (β - θ) -
        2 * (Real.sin (β - θ) * Real.sin (β + θ)) =
      2 * (1 - Real.cos θ) * (1 + Real.cos β) * (Real.cos θ + Real.cos β) := by
    rw [Real.sin_add, Real.sin_sub]
    nlinarith [Real.sin_sq_add_cos_sq β, Real.sin_sq_add_cos_sq θ]
  have hnum_pos : 0 < (Real.sin β + Real.sin θ) * Real.sin (β + θ) +
      (Real.sin β - Real.sin θ) * Real.sin (β - θ) -
      2 * (Real.sin (β - θ) * Real.sin (β + θ)) := by
    rw [hnum_eq]
    have h1 : 0 < 1 - Real.cos θ := sub_pos.mpr hct_lt
    have h2 : 0 < 1 + Real.cos β := by linarith
    positivity
  have hdiff : (Real.sin β + Real.sin θ) / Real.sin (β - θ) +
      (Real.sin β - Real.sin θ) / Real.sin (β + θ) - 2 =
      ((Real.sin β + Real.sin θ) * Real.sin (β + θ) +
        (Real.sin β - Real.sin θ) * Real.sin (β - θ) -
        2 * (Real.sin (β - θ) * Real.sin (β + θ))) /
      (Real.sin (β - θ) * Real.sin (β + θ)) := by
    field_simp [hsm.ne', hsp.ne']
  have hpos : 0 < (Real.sin β + Real.sin θ) / Real.sin (β - θ) +
      (Real.sin β - Real.sin θ) / Real.sin (β + θ) - 2 := by
    rw [hdiff]; exact div_pos hnum_pos (mul_pos hsm hsp)
  linarith

end RotationConvexity

/-! ### Section 2: Planar Frame and Perturbation Helpers -/

section PerturbationHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Orthonormal basis decomposition along a unit vector `u` and its positive right-angle rotation
`o.rightAngleRotation u`. -/
theorem decomp_unit_rightAngleRotation {o : Orientation ℝ E (Fin 2)} {u : E}
    (hu : ‖u‖ = 1) (z : E) :
    z = ⟪u, z⟫ • u + o.areaForm u z • o.rightAngleRotation u := by
  let w := o.rightAngleRotation u
  have hli : LinearIndependent ℝ ![u, w] := by
    rw [← o.areaForm_ne_zero_iff_linearIndependent, o.areaForm_rightAngleRotation_right,
      inner_self_eq_norm_sq_to_K, hu]; norm_num
  have hspan : Submodule.span ℝ (Set.range ![u, w]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have hz : z ∈ Submodule.span ℝ (Set.range ![u, w]) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, rfl⟩ := hz
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hwu : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact o.inner_rightAngleRotation_self u
  have huw : o.areaForm u w = 1 := by
    rw [o.areaForm_rightAngleRotation_right, inner_self_eq_norm_sq_to_K, hu]; norm_num
  rw [inner_add_right, inner_smul_right, inner_smul_right, hwu, mul_zero, add_zero,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, map_add, map_smul, map_smul,
    o.areaForm_apply_self, smul_zero, zero_add, smul_eq_mul, huw, mul_one]

/-- Pythagorean identity for `⟪u, v⟫` and `o.areaForm u v` when `‖u‖ = ‖v‖ = 1`. -/
theorem inner_sq_add_areaForm_sq_of_unit {o : Orientation ℝ E (Fin 2)} {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ ^ 2 + o.areaForm u v ^ 2 = 1 := by
  have hdec := decomp_unit_rightAngleRotation (o := o) hu v
  have hw_norm : ‖o.rightAngleRotation u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hu]
  have hwu : ⟪u, o.rightAngleRotation u⟫ = 0 := by
    rw [real_inner_comm]; exact o.inner_rightAngleRotation_self u
  have hsq : ‖v‖ ^ 2 = ⟪u, v⟫ ^ 2 + o.areaForm u v ^ 2 := by
    conv_lhs => rw [hdec]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, hu, hw_norm, mul_one, mul_one, hwu, mul_zero,
      mul_zero, mul_zero, add_zero, sq_abs, sq_abs]
  rw [hv, one_pow] at hsq
  exact hsq.symm

private lemma exists_pos_forall_fin_lt {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hcont : ∀ i : Fin m, ContinuousAt (f i) 0) (hpos : ∀ i : Fin m, 0 < f i 0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ i : Fin m, 0 < f i t := by
  have hopen : ∀ i : Fin m, ∃ δ > 0, ∀ t : ℝ, |t| < δ → 0 < f i t := fun i ↦ by
    have hnhds := (hcont i).eventually (Ioi_mem_nhds (hpos i))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, h⟩ := hnhds
    exact ⟨δ, hδ, fun t ht ↦ h (by simpa [Real.dist_eq] using ht)⟩
  choose δ hδ_pos hδ using hopen
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, zero_lt_one, fun _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin m)) δ Finset.univ_nonempty
    exact ⟨δ i₀, hδ_pos i₀, fun t ht i ↦ hδ i t (lt_of_lt_of_le ht (hi₀ i (Finset.mem_univ i)))⟩

/-- Strict positive convexity is an open condition under continuous vertex perturbations at `0`. -/
theorem exists_pos_isStrictlyPosConvex_of_continuousAt {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : ℝ → Polygon E m} (hP0 : (P 0).IsStrictlyPosConvex o)
    (hcont : ∀ k : Fin m, ContinuousAt (fun t : ℝ ↦ P t k) 0) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → (P t).IsStrictlyPosConvex o := by
  let P_idx := {q : Fin m × Fin m // q.2 ≠ q.1 ∧ q.2 ≠ finRotate m q.1}
  let fP : Fintype P_idx := Subtype.fintype _
  have heq_f : ∀ q : P_idx, ContinuousAt
      (fun t : ℝ ↦ o.areaForm ((P t).edgeVec q.1.1) (P t q.1.2 - P t q.1.1)) 0 := fun q ↦ by
    have h1 : ContinuousAt (fun t : ℝ ↦ P t (finRotate m q.1.1) - P t q.1.1) 0 :=
      (hcont (finRotate m q.1.1)).sub (hcont q.1.1)
    have h2 : ContinuousAt (fun t : ℝ ↦ P t q.1.2 - P t q.1.1) 0 :=
      (hcont q.1.2).sub (hcont q.1.1)
    have hcont_area : Continuous (fun pq : E × E ↦ o.areaForm pq.1 pq.2) := by
      have hrot : Continuous (fun x : E ↦ o.rightAngleRotation x) :=
        o.rightAngleRotation.continuous
      have heq_inner : (fun pq : E × E ↦ o.areaForm pq.1 pq.2) =
          (fun pq : E × E ↦ ⟪o.rightAngleRotation pq.1, pq.2⟫) := by
        ext ⟨x, y⟩
        have h3 := o.areaForm_rightAngleRotation_left (-o.rightAngleRotation x) y
        rw [map_neg, o.rightAngleRotation_rightAngleRotation, neg_neg, inner_neg_left, neg_neg]
          at h3
        exact h3
      rw [heq_inner]
      exact continuous_inner.comp ((hrot.comp continuous_fst).prodMk continuous_snd)
    exact hcont_area.continuousAt.comp (h1.prodMk h2)
  have hpos_f : ∀ q : P_idx,
      0 < o.areaForm ((P 0).edgeVec q.1.1) (P 0 q.1.2 - P 0 q.1.1) := fun q ↦
    mem_openEdgeHalfPlane_iff.mp (hP0.vertex_mem_openEdgeHalfPlane q.1.1 q.1.2 q.2.1 q.2.2)
  let e := @Fintype.equivFin P_idx fP
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_fin_lt
    (f := fun idx t ↦ o.areaForm ((P t).edgeVec (e.symm idx).1.1)
      (P t (e.symm idx).1.2 - P t (e.symm idx).1.1))
    (fun idx ↦ heq_f (e.symm idx)) (fun idx ↦ hpos_f (e.symm idx))
  refine ⟨δ, hδ_pos, fun t ht ↦ ⟨hP0.three_le, fun a b hab hba ↦ ?_⟩⟩
  rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
  simpa only [Equiv.symm_apply_apply] using hδ t ht (e ⟨(a, b), hab, hba⟩)

omit [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
/-- Perimeter difference when two polygons agree on all vertices except `i0` and
`finRotate m i0`. -/
theorem perimeter_sub_eq_three_edges {m : ℕ} (hm3 : 3 ≤ m) {P Q : Polygon E m} (i0 : Fin m)
    (hother : ∀ k : Fin m, k ≠ i0 → k ≠ finRotate m i0 → P k = Q k) :
    P.perimeter - Q.perimeter =
      (P.edgeLength i0 - Q.edgeLength i0) +
      (P.edgeLength (finRotate m i0) - Q.edgeLength (finRotate m i0)) +
      (P.edgeLength ((finRotate m).symm i0) - Q.edgeLength ((finRotate m).symm i0)) := by
  let i1 := finRotate m i0
  let im := (finRotate m).symm i0
  have him_ne0 : im ≠ i0 := finRotate_symm_ne_self_of_three_le hm3 i0
  have hi1_ne0 : i1 ≠ i0 := finRotate_ne_self_of_three_le hm3 i0
  have him_ne1 : im ≠ i1 := (finRotate_ne_symm_of_three_le hm3 i0).symm
  have hedge : ∀ r : Fin m, r ≠ i0 → r ≠ i1 → r ≠ im → P.edgeLength r = Q.edgeLength r := by
    intro r h0 h1 hm
    have hrr0 : finRotate m r ≠ i0 := fun h ↦ hm ((finRotate m).eq_symm_apply.mpr h)
    have hrr1 : finRotate m r ≠ i1 := fun h ↦ h0 ((finRotate m).injective h)
    rw [edgeLength_def, edgeLength_def, hother r h0 h1, hother (finRotate m r) hrr0 hrr1]
  rw [perimeter_def, perimeter_def, ← Finset.sum_sub_distrib]
  have hsub : (Finset.univ : Finset (Fin m)) =
      insert i0 (insert i1 (insert im (((Finset.univ.erase i0).erase i1).erase im))) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
    tauto
  rw [hsub, Finset.sum_insert (by simp [hi1_ne0.symm, him_ne0.symm]),
    Finset.sum_insert (by simp [him_ne1.symm]), Finset.sum_insert (by simp)]
  have hrest : ∑ r ∈ ((Finset.univ.erase i0).erase i1).erase im,
      (P.edgeLength r - Q.edgeLength r) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
    rw [hedge r hr.2.2 hr.2.1 hr.1, sub_self]
  rw [hrest]; ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
/-- Vertex formula for iterated cyclic rotation of a polygon. -/
theorem rotate_iterate_apply {m : ℕ} (t : ℕ) (P : Polygon E m) (r : Fin m) :
    ((Polygon.rotate^[t]) P) r = P ((finRotate m)^[t] r) := by
  induction t generalizing P r with
  | zero => rfl
  | succ t iht =>
    rw [Function.iterate_succ_apply', rotate_apply, iht, ← Function.iterate_succ_apply]

/-- Iterated `finRotate` adds `t % m` in `Fin m`. -/
theorem finRotate_iterate_apply {m : ℕ} [NeZero m] (t : ℕ) (r : Fin m) :
    (finRotate m)^[t] r = r + ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩ := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [Function.iterate_succ_apply', iht, finRotate_apply]
    ext; simp [Fin.val_add, Nat.add_mod, add_assoc]

/-- Iterated cyclic rotation preserves strict positive convexity. -/
theorem isStrictlyPosConvex_rotate_iterate {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    (t : ℕ) {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) :
    ((Polygon.rotate^[t]) P).IsStrictlyPosConvex o := by
  induction t with
  | zero => exact hP
  | succ t iht =>
    rw [Function.iterate_succ_apply']
    exact (isStrictlyPosConvex_rotate_iff o _).mpr iht

/-- Cotangent formula for `interiorAngleAt` in terms of the inner product and `o.areaForm`. -/
theorem cot_interiorAngleAt_eq {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) (j : Fin m) :
    Real.cot (interiorAngleAt Q j) =
      ⟪Q ((finRotate m).symm j) - Q j, Q (finRotate m j) - Q j⟫ /
        o.areaForm (Q (finRotate m j) - Q j) (Q ((finRotate m).symm j) - Q j) := by
  have hβ0 : 0 < interiorAngleAt Q j := interiorAngleAt_pos hQ j
  have hβπ : interiorAngleAt Q j < Real.pi := interiorAngleAt_lt_pi hQ j
  have hsin_pos : 0 < Real.sin (interiorAngleAt Q j) := Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ
  let u := Q (finRotate m j) - Q j
  let v := Q ((finRotate m).symm j) - Q j
  have hu_ne : u ≠ 0 := by
    change Q.edgeVec j ≠ 0
    rw [edgeVec_def, vsub_ne_zero]; exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  have hv_ne : v ≠ 0 := by
    have he : Q.edgeVec ((finRotate m).symm j) ≠ 0 := by
      rw [edgeVec_def, vsub_ne_zero]
      exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges ((finRotate m).symm j)).symm
    have hveq : v = -Q.edgeVec ((finRotate m).symm j) := by
      rw [edgeVec_def, (finRotate m).apply_symm_apply, vsub_eq_sub, neg_sub]
    rwa [hveq, neg_ne_zero]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hcos : Real.cos (interiorAngleAt Q j) = ⟪v, u⟫ / (‖v‖ * ‖u‖) := by
    rw [interiorAngleAt_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
      InnerProductGeometry.cos_angle]
  have harea_pos : 0 < o.areaForm u v := by
    have hveq : v = -Q.edgeVec ((finRotate m).symm j) := by
      rw [edgeVec_def, (finRotate m).apply_symm_apply, vsub_eq_sub, neg_sub]
    have hueq : u = Q.edgeVec j := by rw [edgeVec_def, vsub_eq_sub]
    rw [hueq, hveq, map_neg, o.areaForm_swap, neg_neg]
    exact areaForm_edgeVec_prev_self_pos hQ j
  have hsin : Real.sin (interiorAngleAt Q j) = o.areaForm u v / (‖v‖ * ‖u‖) := by
    have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hsq := inner_sq_add_areaForm_sq_of_unit (o := o) hu1 hv1
    rw [real_inner_smul_left, real_inner_smul_right, map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul] at hsq
    have hcos_eq : ‖u‖⁻¹ * (‖v‖⁻¹ * ⟪u, v⟫) = Real.cos (interiorAngleAt Q j) := by
      rw [real_inner_comm v u, hcos]; field_simp [hu_pos.ne', hv_pos.ne']
    have harea_eq : ‖v‖⁻¹ * (‖u‖⁻¹ * o.areaForm u v) = o.areaForm u v / (‖v‖ * ‖u‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hcos_eq, harea_eq] at hsq
    have hrhs_pos : 0 < o.areaForm u v / (‖v‖ * ‖u‖) := div_pos harea_pos (mul_pos hv_pos hu_pos)
    nlinarith [Real.sin_sq_add_cos_sq (interiorAngleAt Q j)]
  rw [Real.cot_eq_cos_div_sin, hcos, hsin]
  change (⟪v, u⟫ / (‖v‖ * ‖u‖)) / (o.areaForm u v / (‖v‖ * ‖u‖)) = ⟪v, u⟫ / o.areaForm u v
  field_simp [hu_pos.ne', hv_pos.ne', harea_pos.ne']

end PerturbationHelpers

/-! ### Section 3: Counterexample to Remark 7 (``) -/

section RemCircumPerimCounterexample

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private lemma mem_segment_p2 {a b x : P2} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx0 : (1 - t) * a 0 + t * b 0 = x 0) (hx1 : (1 - t) * a 1 + t * b 1 = x 1) :
    x ∈ segment ℝ a b := by
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  ext r; fin_cases r
  · simpa using hx0
  · simpa using hx1

/-- Counterexample to Remark 7 (``, lines 443–445 of `arXiv:2101.03061v3`):
for the strictly positively convex pentagon `C` with vertices `(3, 0), (1, 3), (-2, 2), (-2, -2),
(1, -3)` (satisfying `HasConsecAngleSumGtPi C`), the fixed point `q₀ = (3, -1)` and supporting line
`x = 3` through `p₀ = (3, 0)` admit two distinct circumscribed quadrilaterals `Q₁, Q₂` sharing
vertex `q₀` and side line `x = 3`, with distinct vertices `Q₁ 1 = (3, 1) ≠ (3, 2) = Q₂ 1` on that
line, both having `p₀` as the unique vertex of `C` on side `0` and both satisfying
`dist (Q 0) (C 0) * cot (interiorAngleAt Q 0) = dist (Q 1) (C 0) * cot (interiorAngleAt Q 1)`. -/
theorem rem_circum_perim_counterexample :
    ∃ (C : Polygon (EuclideanSpace ℝ (Fin 2)) 5)
      (Q₁ Q₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4),
      C.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation ∧
      HasConsecAngleSumGtPi C ∧
      IsCircumscribedAbout EuclideanGeometry.stdPlaneOrientation Q₁ C ∧
      IsCircumscribedAbout EuclideanGeometry.stdPlaneOrientation Q₂ C ∧
      Q₁ 0 = Q₂ 0 ∧
      Q₁ 1 ≠ Q₂ 1 ∧
      C 0 ∈ openSegment ℝ (Q₁ 0) (Q₁ 1) ∧
      C 0 ∈ openSegment ℝ (Q₂ 0) (Q₂ 1) ∧
      (∀ k : Fin 5, C k ∈ segment ℝ (Q₁ 0) (Q₁ 1) → k = 0) ∧
      (∀ k : Fin 5, C k ∈ segment ℝ (Q₂ 0) (Q₂ 1) → k = 0) ∧
      dist (Q₁ 0) (C 0) * Real.cot (interiorAngleAt Q₁ 0) =
        dist (Q₁ 1) (C 0) * Real.cot (interiorAngleAt Q₁ 1) ∧
      dist (Q₂ 0) (C 0) * Real.cot (interiorAngleAt Q₂ 0) =
        dist (Q₂ 1) (C 0) * Real.cot (interiorAngleAt Q₂ 1) := by
  let o := EuclideanGeometry.stdPlaneOrientation
  let C : Polygon P2 5 := ⟨![!₂[3, 0], !₂[1, 3], !₂[-2, 2], !₂[-2, -2], !₂[1, -3]]⟩
  let Q₁ : Polygon P2 4 := ⟨![!₂[3, -1], !₂[3, 1], !₂[-2, 6], !₂[-2, -6]]⟩
  let Q₂ : Polygon P2 4 := ⟨![!₂[3, -1], !₂[3, 2], !₂[-2, 9 / 2], !₂[-2, -6]]⟩
  have hC_conv : C.IsStrictlyPosConvex o := by
    refine ⟨by omega, fun i j hij hji ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    simp only [o, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      finRotate_apply]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (hji (by decide)).elim
      | norm_num [C]
  have hQ₁_conv : Q₁.IsStrictlyPosConvex o := by
    refine ⟨by omega, fun i j hij hji ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    simp only [o, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      finRotate_apply]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (hji (by decide)).elim
      | norm_num [Q₁]
  have hQ₂_conv : Q₂.IsStrictlyPosConvex o := by
    refine ⟨by omega, fun i j hij hji ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    simp only [o, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      finRotate_apply]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (hji (by decide)).elim
      | norm_num [Q₂]
  have hC_ang : HasConsecAngleSumGtPi C := by
    have hobt : ∀ i : Fin 5, Real.pi / 2 < interiorAngleAt C i := fun i ↦ by
      have hneg : ⟪C ((finRotate 5).symm i) - C i, C (finRotate 5 i) - C i⟫ < 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        fin_cases i <;>
          norm_num [C, finRotate_apply, finRotate_symm_apply]
      have hcos_neg : Real.cos (interiorAngleAt C i) < 0 := by
        rw [interiorAngleAt_def, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub,
          InnerProductGeometry.cos_angle]
        have hu : 0 < ‖C ((finRotate 5).symm i) - C i‖ := by
          have := hC_conv.isWeaklyPosConvex.hasNondegenerateEdges ((finRotate 5).symm i)
          rw [(finRotate 5).apply_symm_apply] at this
          exact norm_pos_iff.mpr (sub_ne_zero.mpr this)
        have hv : 0 < ‖C (finRotate 5 i) - C i‖ :=
          norm_pos_iff.mpr
            (sub_ne_zero.mpr (hC_conv.isWeaklyPosConvex.hasNondegenerateEdges i).symm)
        exact div_neg_of_neg_of_pos hneg (mul_pos hu hv)
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ Real.cos (interiorAngleAt C i) :=
        Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [interiorAngleAt_pos hC_conv i, Real.pi_pos], hle⟩
      linarith
    rw [hasConsecAngleSumGtPi_iff]
    intro i
    linarith [hobt i, hobt (finRotate 5 i)]
  have hQ₁_circ : IsCircumscribedAbout o Q₁ C := by
    refine ⟨hQ₁_conv, fun k ↦ ?_⟩
    rw [Polygon.boundary, mem_iUnion]
    fin_cases k
    · refine ⟨0, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 1 / 2) (by norm_num) (by norm_num)
        (by simp [C, Q₁]; norm_num) (by simp [C, Q₁]; norm_num)
    · refine ⟨1, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 2 / 5) (by norm_num) (by norm_num)
        (by simp [C, Q₁]; norm_num) (by simp [C, Q₁]; norm_num)
    · refine ⟨2, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 1 / 3) (by norm_num) (by norm_num)
        (by simp [C, Q₁]; norm_num) (by simp [C, Q₁]; norm_num)
    · refine ⟨2, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 2 / 3) (by norm_num) (by norm_num)
        (by simp [C, Q₁]; norm_num) (by simp [C, Q₁]; norm_num)
    · refine ⟨3, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 3 / 5) (by norm_num) (by norm_num)
        (by simp [C, Q₁]; norm_num) (by simp [C, Q₁]; norm_num)
  have hQ₂_circ : IsCircumscribedAbout o Q₂ C := by
    refine ⟨hQ₂_conv, fun k ↦ ?_⟩
    rw [Polygon.boundary, mem_iUnion]
    fin_cases k
    · refine ⟨0, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 1 / 3) (by norm_num) (by norm_num)
        (by simp [C, Q₂]; norm_num) (by simp [C, Q₂]; norm_num)
    · refine ⟨1, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 2 / 5) (by norm_num) (by norm_num)
        (by simp [C, Q₂]; norm_num) (by simp [C, Q₂]; norm_num)
    · refine ⟨2, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 5 / 21) (by norm_num) (by norm_num)
        (by simp [C, Q₂]; norm_num) (by simp [C, Q₂]; norm_num)
    · refine ⟨2, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 13 / 21) (by norm_num) (by norm_num)
        (by simp [C, Q₂]; norm_num) (by simp [C, Q₂]; norm_num)
    · refine ⟨3, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
      exact mem_segment_p2 (t := 3 / 5) (by norm_num) (by norm_num)
        (by simp [C, Q₂]; norm_num) (by simp [C, Q₂]; norm_num)
  have hdist : ∀ (y : ℝ), dist (!₂[3, y] : P2) !₂[3, 0] = |y| := fun y ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]
  have huniq1 : ∀ k : Fin 5, C k ∈ segment ℝ (Q₁ 0) (Q₁ 1) → k = 0 := by
    intro k hk
    rw [segment_eq_image] at hk
    obtain ⟨t, _, ht⟩ := hk
    have hx := congrFun (congrArg (fun p : P2 ↦ p.ofLp) ht) 0
    fin_cases k
    · rfl
    all_goals (simp [C, Q₁] at hx; linarith)
  have huniq2 : ∀ k : Fin 5, C k ∈ segment ℝ (Q₂ 0) (Q₂ 1) → k = 0 := by
    intro k hk
    rw [segment_eq_image] at hk
    obtain ⟨t, _, ht⟩ := hk
    have hx := congrFun (congrArg (fun p : P2 ↦ p.ofLp) ht) 0
    fin_cases k
    · rfl
    all_goals (simp [C, Q₂] at hx; linarith)
  have heq1 : dist (Q₁ 0) (C 0) * Real.cot (interiorAngleAt Q₁ 0) =
      dist (Q₁ 1) (C 0) * Real.cot (interiorAngleAt Q₁ 1) := by
    rw [cot_interiorAngleAt_eq hQ₁_conv 0, cot_interiorAngleAt_eq hQ₁_conv 1]
    have hd0 : dist (Q₁ 0) (C 0) = 1 := by simpa [Q₁, C] using hdist (-1)
    have hd1 : dist (Q₁ 1) (C 0) = 1 := by simpa [Q₁, C] using hdist 1
    rw [hd0, hd1]
    simp only [o, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      finRotate_apply, finRotate_symm_apply]
    simp [Q₁]; norm_num
  have heq2 : dist (Q₂ 0) (C 0) * Real.cot (interiorAngleAt Q₂ 0) =
      dist (Q₂ 1) (C 0) * Real.cot (interiorAngleAt Q₂ 1) := by
    rw [cot_interiorAngleAt_eq hQ₂_conv 0, cot_interiorAngleAt_eq hQ₂_conv 1]
    have hd0 : dist (Q₂ 0) (C 0) = 1 := by simpa [Q₂, C] using hdist (-1)
    have hd1 : dist (Q₂ 1) (C 0) = 2 := by simpa [Q₂, C] using hdist 2
    rw [hd0, hd1]
    simp only [o, EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      finRotate_apply, finRotate_symm_apply]
    simp [Q₂]; norm_num
  refine ⟨C, Q₁, Q₂, hC_conv, hC_ang, hQ₁_circ, hQ₂_circ, rfl, ?_, ?_, ?_, huniq1, huniq2,
    heq1, heq2⟩
  · intro h
    have hy := congrFun (congrArg (fun p : P2 ↦ p.ofLp) h) 1
    simp [Q₁, Q₂] at hy
  · rw [openSegment_eq_image]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
      ext r; fin_cases r <;> simp [C, Q₁] <;> norm_num⟩
  · rw [openSegment_eq_image]
    exact ⟨1 / 3, ⟨by norm_num, by norm_num⟩, by
      ext r; fin_cases r <;> simp [C, Q₂] <;> norm_num⟩

end RemCircumPerimCounterexample

end Papers.arxiv_2101_03061
