module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Quadrilateral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Circumscribed Convex Polygons: Interior Angles and Core Definitions

Foundational definitions and planar convex-geometry tools for Section 4 of Csenge Lili Ködmön
and Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon"
(`arXiv:2101.03061v3`).

## Main declarations

* `interiorAngleAt`, `HasConsecAngleSumGtPi`, `interiorAngleAt_pos`, `interiorAngleAt_lt_pi`,
  `sum_interiorAngleAt_eq`, `five_le_of_hasConsecAngleSumGtPi`,
  `interiorAngleAt_regular`, `hasConsecAngleSumGtPi_regular`,
  `regular_five_hasConsecAngleSumGtPi`.
* `IsCircumscribedAbout`, `isCircumscribedAbout_def`, `isCircumscribedAbout_iff_hull_subset`,
  `IsCircumscribedAbout.self`, `IsCircumscribedAbout.vertex_mem_hull`,
  `IsCircumscribedAbout.hull_subset_hull`, `isCircumscribedAbout_rotate_iff`,
  `isCircumscribedAbout_rotate_right_iff`.
* `circumscribedPerimeterSet`, `maxCircumscribedPerimeter`, `IsMaxPerimeterCircumscribed`,
  `circumscribedDiameterSet`, `maxCircumscribedDiameter`, `IsMaxDiameterCircumscribed`.
* `areaForm_edgeVec_prev_self_pos`, `areaForm_edgeVec_self_next_pos`,
  `areaForm_edgeVec_eq_zero_of_mem_segment`, `mem_openEdgeHalfPlane_of_mem_openSegment_ne`.

## Source correspondence

* `arxiv_re_revised.tex` (``, lines 389–408):
  - Definition ``: `IsCircumscribedAbout`.
  - Standing condition (line 400): `interiorAngleAt`, `HasConsecAngleSumGtPi`,
    `five_le_of_hasConsecAngleSumGtPi`, `regular_five_hasConsecAngleSumGtPi`.
  - Extremal objectives (lines 408, 449): `maxCircumscribedPerimeter`,
    `IsMaxPerimeterCircumscribed`, `maxCircumscribedDiameter`, `IsMaxDiameterCircumscribed`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Cyclic Index Helpers and Interior Angles -/

section InteriorAngles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- In `Fin m` with `3 ≤ m`, `(finRotate m).symm i ≠ i`. -/
theorem finRotate_symm_ne_self_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (finRotate m).symm i ≠ i := fun h ↦ by
  have : NeZero m := ⟨by omega⟩
  have h1 := congrArg (finRotate m) h
  rw [Equiv.apply_symm_apply, finRotate_apply] at h1
  exact TauCeti.add_one_ne_self (by omega) i h1.symm

/-- In `Fin m` with `3 ≤ m`, `finRotate m i ≠ i`. -/
theorem finRotate_ne_self_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m i ≠ i := fun h ↦ by
  have : NeZero m := ⟨by omega⟩
  exact TauCeti.add_one_ne_self (by omega) i (by simpa only [finRotate_apply] using h)

/-- In `Fin m` with `3 ≤ m`, `finRotate m i ≠ (finRotate m).symm i`. -/
theorem finRotate_ne_symm_of_three_le {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    finRotate m i ≠ (finRotate m).symm i := fun h ↦ by
  have : NeZero m := ⟨by omega⟩
  have h1 := congrArg (finRotate m) h
  rw [Equiv.apply_symm_apply, finRotate_apply, finRotate_apply] at h1
  exact TauCeti.add_one_add_one_ne_self hm i h1

/-- The unoriented Euclidean interior angle at vertex `i` of `C : Polygon E n`. -/
noncomputable def interiorAngleAt (C : Polygon E n) (i : Fin n) : ℝ :=
  EuclideanGeometry.angle (C ((finRotate n).symm i)) (C i) (C (finRotate n i))

/-- Definitional unfolding of `interiorAngleAt`. -/
theorem interiorAngleAt_def (C : Polygon E n) (i : Fin n) :
    interiorAngleAt C i =
      EuclideanGeometry.angle (C ((finRotate n).symm i)) (C i) (C (finRotate n i)) := by
  rfl

/-- Cyclic vertex relabelling shifts `interiorAngleAt` by `finRotate n`. -/
@[simp, grind =]
theorem interiorAngleAt_rotate (C : Polygon E n) (i : Fin n) :
    interiorAngleAt C.rotate i = interiorAngleAt C (finRotate n i) := by
  simp only [interiorAngleAt_def, rotate_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Standing condition of Section 4: the sum of any two consecutive interior angles of `C`
strictly exceeds `π`. -/
def HasConsecAngleSumGtPi (C : Polygon E n) : Prop :=
  ∀ i : Fin n, Real.pi < interiorAngleAt C i + interiorAngleAt C (finRotate n i)

/-- Definitional unfolding of `HasConsecAngleSumGtPi`. -/
theorem hasConsecAngleSumGtPi_def (C : Polygon E n) :
    HasConsecAngleSumGtPi C ↔
      ∀ i : Fin n, Real.pi < interiorAngleAt C i + interiorAngleAt C (finRotate n i) := by
  rfl

/-- Characterization of `HasConsecAngleSumGtPi`. -/
theorem hasConsecAngleSumGtPi_iff {C : Polygon E n} :
    HasConsecAngleSumGtPi C ↔
      ∀ i : Fin n, Real.pi < interiorAngleAt C i + interiorAngleAt C (finRotate n i) := by
  rfl

/-- Cyclic vertex relabelling preserves `HasConsecAngleSumGtPi`. -/
@[simp, grind =]
theorem hasConsecAngleSumGtPi_rotate_iff (C : Polygon E n) :
    HasConsecAngleSumGtPi C.rotate ↔ HasConsecAngleSumGtPi C := by
  simp only [hasConsecAngleSumGtPi_iff, interiorAngleAt_rotate]
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (finRotate n i)⟩
  have hi := h ((finRotate n).symm i)
  rwa [Equiv.apply_symm_apply] at hi

section OrientedAngles

variable [Fact (finrank ℝ E = 2)]

/-- Consecutive edge vectors `edgeVec ((finRotate n).symm i)` and `edgeVec i` of a strictly
positively convex polygon have strictly positive `areaForm`. -/
theorem areaForm_edgeVec_prev_self_pos {o : Orientation ℝ E (Fin 2)} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) :
    0 < o.areaForm (C.edgeVec ((finRotate n).symm i)) (C.edgeVec i) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have hqi_ne : q ≠ i := finRotate_ne_self_of_three_le hC.three_le i
  have hqp_ne : q ≠ p := finRotate_ne_symm_of_three_le hC.three_le i
  have hmem := hC.vertex_mem_openEdgeHalfPlane p q hqp_ne (hpi.symm ▸ hqi_ne)
  rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hmem
  rw [show C q - C p = (C q - C i) + (C i - C p) by abel,
    show C i - C p = C.edgeVec p by rw [edgeVec_def, hpi, vsub_eq_sub],
    map_add, o.areaForm_apply_self, add_zero] at hmem
  rwa [edgeVec_def, vsub_eq_sub]

/-- Consecutive edge vectors `edgeVec i` and `edgeVec (finRotate n i)` of a strictly positively
convex polygon have strictly positive `areaForm`. -/
theorem areaForm_edgeVec_self_next_pos {o : Orientation ℝ E (Fin 2)} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (i : Fin n) :
    0 < o.areaForm (C.edgeVec i) (C.edgeVec (finRotate n i)) := by
  simpa only [Equiv.symm_apply_apply] using areaForm_edgeVec_prev_self_pos hC (finRotate n i)

private lemma not_collinear_prev_self_next {o : Orientation ℝ E (Fin 2)} {C : Polygon E n}
    (h : C.IsStrictlyPosConvex o) (i : Fin n) :
    ¬ Collinear ℝ ({C ((finRotate n).symm i), C i, C (finRotate n i)} : Set E) := by
  rw [← affineIndependent_iff_not_collinear_set,
    ← o.areaForm_ne_zero_iff_affineIndependent]
  intro h0
  let p := (finRotate n).symm i
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have ha := areaForm_edgeVec_prev_self_pos h i
  rw [edgeVec_def, edgeVec_def, hpi, vsub_eq_sub, vsub_eq_sub] at ha
  have hswap : o.areaForm (C i - C p) (C (finRotate n i) - C i) =
      o.areaForm (C i -ᵥ C p) (C (finRotate n i) -ᵥ C p) := by
    rw [vsub_eq_sub, vsub_eq_sub, show C (finRotate n i) - C p =
      (C (finRotate n i) - C i) + (C i - C p) by abel, map_add, o.areaForm_apply_self, add_zero]
  rw [hswap] at ha
  exact ha.ne' (by simpa [p] using h0)

/-- At every vertex of a strictly positively convex polygon, the unoriented interior angle is
strictly positive. -/
theorem interiorAngleAt_pos {o : Orientation ℝ E (Fin 2)} {C : Polygon E n}
    (h : C.IsStrictlyPosConvex o) (i : Fin n) : 0 < interiorAngleAt C i :=
  EuclideanGeometry.angle_pos_of_not_collinear (not_collinear_prev_self_next h i)

/-- At every vertex of a strictly positively convex polygon, the unoriented interior angle is
strictly less than `π`. -/
theorem interiorAngleAt_lt_pi {o : Orientation ℝ E (Fin 2)} {C : Polygon E n}
    (h : C.IsStrictlyPosConvex o) (i : Fin n) : interiorAngleAt C i < Real.pi :=
  EuclideanGeometry.angle_lt_pi_of_not_collinear (not_collinear_prev_self_next h i)

private lemma isStrictlyPosConvex_eraseVertex_one {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {C : Polygon E (m + 4)} (h : C.IsStrictlyPosConvex o) :
    (C.eraseVertex 1).IsStrictlyPosConvex o := by
  refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff]
  have h1 : (1 : Fin (m + 4)) = (0 : Fin (m + 3)).succ := rfl
  rw [h1]
  by_cases hi0 : i = 0
  · subst hi0
    rw [edgeVec_def, eraseVertex_apply, eraseVertex_apply, eraseVertex_apply]
    have h0r : finRotate (m + 3) 0 = 1 := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
    have hs0 : (0 : Fin (m + 3)).succ.succAbove 0 = 0 := by
      ext; rw [Fin.val_succAbove]; simp
    have hs1 : (0 : Fin (m + 3)).succ.succAbove 1 = 2 := by
      ext; rw [Fin.val_succAbove]; simp [Nat.mod_eq_of_lt (show 2 < m + 4 by omega)]
    rw [h0r, hs0, hs1]
    have hk_ge2 : 2 ≤ k.val := by
      have hk0 : k.val ≠ 0 := fun hv ↦ hki (Fin.ext hv)
      have hk1 : k.val ≠ 1 := fun hv ↦ (h0r ▸ hkr) (Fin.ext (hv.trans (by simp)))
      omega
    have hk_gt2 : (2 : Fin (m + 4)) < (0 : Fin (m + 3)).succ.succAbove k := by
      rw [Fin.lt_def, Fin.val_succAbove]
      have h1v : ((0 : Fin (m + 3)).succ : ℕ) = 1 := rfl
      have h2v : ((2 : Fin (m + 4)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (show 2 < m + 4 by omega)]
      rw [h1v, h2v]
      split_ifs <;> omega
    have h2_pos : 0 < ((2 : Fin (m + 4)) : ℕ) := by
      simp [Nat.mod_eq_of_lt (show 2 < m + 4 by omega)]
    simpa [vsub_eq_sub] using h.areaForm_vsub_zero_pos h2_pos hk_gt2
  · rw [edgeVec_eraseVertex_succ_of_ne C 0 hi0, eraseVertex_apply]
    have hne1 : (0 : Fin (m + 3)).succ.succAbove k ≠ (0 : Fin (m + 3)).succ.succAbove i :=
      fun heq ↦ hki (Fin.succAbove_right_injective heq)
    have hne2 : (0 : Fin (m + 3)).succ.succAbove k ≠
        finRotate (m + 4) ((0 : Fin (m + 3)).succ.succAbove i) := by
      rw [Fin.finRotate_succ_succAbove_of_ne hi0]
      exact fun heq ↦ hkr (Fin.succAbove_right_injective heq)
    exact mem_openEdgeHalfPlane_iff.mp (h.vertex_mem_openEdgeHalfPlane _ _ hne1 hne2)

private lemma oangle_sign_eq_one_of_areaForm_pos {o : Orientation ℝ E (Fin 2)} {x y : E}
    (h : 0 < o.areaForm x y) : (o.oangle x y).sign = 1 := by
  have hx : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero, LinearMap.zero_apply] at h; exact lt_irrefl 0 h
  have hy : y ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at h; exact lt_irrefl 0 h
  rw [o.areaForm_eq_norm_mul_norm_mul_sin_oangle x y] at h
  have hn : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  exact sign_pos ((mul_pos_iff_of_pos_left hn).mp h)

private lemma angle_add_angle_eq_of_areaForm_pos {o : Orientation ℝ E (Fin 2)}
    {p q r s : E}
    (hpqr : 0 < o.areaForm (p - r) (q - r))
    (hqrs : 0 < o.areaForm (q - r) (s - r))
    (hprs : 0 < o.areaForm (p - r) (s - r)) :
    EuclideanGeometry.angle p r q + EuclideanGeometry.angle q r s =
      EuclideanGeometry.angle p r s := by
  have hpr : p - r ≠ 0 := fun h ↦ by
    rw [h, map_zero, LinearMap.zero_apply] at hpqr; exact lt_irrefl 0 hpqr
  have hqr : q - r ≠ 0 := fun h ↦ by rw [h, map_zero] at hpqr; exact lt_irrefl 0 hpqr
  have hsr : s - r ≠ 0 := fun h ↦ by rw [h, map_zero] at hqrs; exact lt_irrefl 0 hqrs
  have h1 : o.oangle (p - r) (q - r) = EuclideanGeometry.angle p r q :=
    o.oangle_eq_angle_of_sign_eq_one (oangle_sign_eq_one_of_areaForm_pos hpqr)
  have h2 : o.oangle (q - r) (s - r) = EuclideanGeometry.angle q r s :=
    o.oangle_eq_angle_of_sign_eq_one (oangle_sign_eq_one_of_areaForm_pos hqrs)
  have h3 : o.oangle (p - r) (s - r) = EuclideanGeometry.angle p r s :=
    o.oangle_eq_angle_of_sign_eq_one (oangle_sign_eq_one_of_areaForm_pos hprs)
  have hsum : ((EuclideanGeometry.angle p r q + EuclideanGeometry.angle q r s : ℝ) : Real.Angle) =
      ((EuclideanGeometry.angle p r s : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, ← h1, ← h2, ← h3, o.oangle_add hpr hqr hsr]
  have hlt1 : EuclideanGeometry.angle p r q < Real.pi := by
    refine (EuclideanGeometry.angle_le_pi _ _ _).lt_of_ne fun heq ↦ ?_
    have hcol := (EuclideanGeometry.angle_eq_pi_iff_sbtw.mp heq).wbtw.collinear
    have ha := (o.areaForm_ne_zero_iff_affineIndependent p r q).mp <| by
      have heq' : o.areaForm (r -ᵥ p) (q -ᵥ p) = -o.areaForm (p - r) (q - r) := by
        rw [vsub_eq_sub, vsub_eq_sub, show r - p = -(p - r) by abel,
          show q - p = (q - r) - (p - r) by abel, map_neg, LinearMap.neg_apply, map_sub,
          o.areaForm_apply_self, sub_zero]
      rw [heq', neg_ne_zero]; exact hpqr.ne'
    exact (affineIndependent_iff_not_collinear_set.mp ha) hcol
  have hlt2 : EuclideanGeometry.angle q r s < Real.pi := by
    refine (EuclideanGeometry.angle_le_pi _ _ _).lt_of_ne fun heq ↦ ?_
    have hcol := (EuclideanGeometry.angle_eq_pi_iff_sbtw.mp heq).wbtw.collinear
    have ha := (o.areaForm_ne_zero_iff_affineIndependent q r s).mp <| by
      have heq' : o.areaForm (r -ᵥ q) (s -ᵥ q) = -o.areaForm (q - r) (s - r) := by
        rw [vsub_eq_sub, vsub_eq_sub, show r - q = -(q - r) by abel,
          show s - q = (s - r) - (q - r) by abel, map_neg, LinearMap.neg_apply, map_sub,
          o.areaForm_apply_self, sub_zero]
      rw [heq', neg_ne_zero]; exact hqrs.ne'
    exact (affineIndependent_iff_not_collinear_set.mp ha) hcol
  have h01 : 0 ≤ EuclideanGeometry.angle p r q := EuclideanGeometry.angle_nonneg _ _ _
  have h02 : 0 ≤ EuclideanGeometry.angle q r s := EuclideanGeometry.angle_nonneg _ _ _
  have h03 : 0 ≤ EuclideanGeometry.angle p r s := EuclideanGeometry.angle_nonneg _ _ _
  have hpi3 : EuclideanGeometry.angle p r s ≤ Real.pi := EuclideanGeometry.angle_le_pi _ _ _
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hsum
  obtain ⟨k, hk⟩ := hsum
  have hk0 : k = 0 := by
    have hk_gt : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

private lemma sum_interiorAngleAt_succ_three {o : Orientation ℝ E (Fin 2)} :
    ∀ (m : ℕ) (C : Polygon E (m + 3)), C.IsStrictlyPosConvex o →
      ∑ i : Fin (m + 3), interiorAngleAt C i = (((m + 3 : ℕ) : ℝ) - 2) * Real.pi := by
  intro m
  induction m with
  | zero =>
    intro C hC
    rw [Fin.sum_univ_three]
    have h01 : C 1 ≠ C 0 := (hC.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
    have hrot0 : finRotate 3 0 = 1 := rfl
    have hrot1 : finRotate 3 1 = 2 := rfl
    have hrot2 : finRotate 3 2 = 0 := rfl
    have hsym0 : (finRotate 3).symm 0 = 2 := by decide
    have hsym1 : (finRotate 3).symm 1 = 0 := by decide
    have hsym2 : (finRotate 3).symm 2 = 1 := by decide
    simp only [interiorAngleAt_def, hrot0, hrot1, hrot2, hsym0, hsym1, hsym2]
    have htri := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (C 2) h01
    rw [EuclideanGeometry.angle_comm (C 1) (C 2) (C 0)] at htri
    rw [EuclideanGeometry.angle_comm (C 1) (C 2) (C 0)]
    norm_num; linarith
  | succ m ih =>
    intro C hC
    let C' := C.eraseVertex 1
    have hC' : C'.IsStrictlyPosConvex o := isStrictlyPosConvex_eraseVertex_one hC
    have hsum' := ih C' hC'
    have h01' : (0 : Fin (m + 3)) ≠ 1 := by simp
    have hs_0 : (1 : Fin (m + 1 + 3)).succAbove (0 : Fin (m + 3)) = 0 := by
      ext; rw [Fin.val_succAbove]; simp
    have hs_1 : (1 : Fin (m + 1 + 3)).succAbove (1 : Fin (m + 3)) = 2 := by
      ext; rw [Fin.val_succAbove]; simp [Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)]
    have hsplit_C : ∑ i : Fin (m + 1 + 3), interiorAngleAt C i =
        interiorAngleAt C 1 + (interiorAngleAt C 0 + interiorAngleAt C 2 +
          ∑ k ∈ (Finset.univ.erase (0 : Fin (m + 3))).erase 1,
            interiorAngleAt C ((1 : Fin (m + 1 + 3)).succAbove k)) := by
      rw [Fin.sum_univ_succAbove _ (1 : Fin (m + 1 + 3)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 3))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01'.symm, Finset.mem_univ 1⟩),
        hs_0, hs_1]
      ring
    have hsplit_C' : ∑ k : Fin (m + 3), interiorAngleAt C' k =
        interiorAngleAt C' 0 + interiorAngleAt C' 1 +
          ∑ k ∈ (Finset.univ.erase (0 : Fin (m + 3))).erase 1, interiorAngleAt C' k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 3))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01'.symm, Finset.mem_univ 1⟩)]
      ring
    have hrest : ∑ k ∈ (Finset.univ.erase (0 : Fin (m + 3))).erase 1,
          interiorAngleAt C ((1 : Fin (m + 1 + 3)).succAbove k) =
        ∑ k ∈ (Finset.univ.erase (0 : Fin (m + 3))).erase 1, interiorAngleAt C' k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      have hk0 : k ≠ 0 := hk.2
      have hk1 : k ≠ 1 := hk.1
      have hrot_k : (1 : Fin (m + 1 + 3)).succAbove (finRotate (m + 3) k) =
          finRotate (m + 1 + 3) ((1 : Fin (m + 1 + 3)).succAbove k) :=
        (Fin.finRotate_succ_succAbove_of_ne hk0).symm
      have hsym_k : (1 : Fin (m + 1 + 3)).succAbove ((finRotate (m + 3)).symm k) =
          (finRotate (m + 1 + 3)).symm ((1 : Fin (m + 1 + 3)).succAbove k) := by
        apply (finRotate (m + 1 + 3)).injective
        rw [Equiv.apply_symm_apply]
        have hne0 : (finRotate (m + 3)).symm k ≠ 0 := fun h0 ↦ by
          have h1' := congrArg (finRotate (m + 3)) h0
          rw [Equiv.apply_symm_apply] at h1'
          have h0r : finRotate (m + 3) 0 = 1 :=
            Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
          exact hk1 (h1'.trans h0r)
        have hsucc1 : (1 : Fin (m + 1 + 3)) = (0 : Fin (m + 3)).succ := rfl
        rw [hsucc1, Fin.finRotate_succ_succAbove_of_ne hne0, Equiv.apply_symm_apply]
      rw [interiorAngleAt_def, interiorAngleAt_def, eraseVertex_apply, eraseVertex_apply,
        eraseVertex_apply, hrot_k, hsym_k]
    have h02 : (0 : Fin (m + 1 + 3)) ≠ 2 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)] at this
    have h12 : (1 : Fin (m + 1 + 3)) ≠ 2 := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)] at this
    have h0_prev : (finRotate (m + 1 + 3)).symm 0 = Fin.last (m + 3) := Fin.finRotate_symm_zero
    have h0_next : finRotate (m + 1 + 3) 0 = 1 :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
    have h1_prev : (finRotate (m + 1 + 3)).symm 1 = 0 :=
      (finRotate (m + 1 + 3)).symm_apply_eq.mpr h0_next.symm
    have h1_next : finRotate (m + 1 + 3) 1 = 2 := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp)]
      simp [Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)]
    have h2_prev : (finRotate (m + 1 + 3)).symm 2 = 1 :=
      (finRotate (m + 1 + 3)).symm_apply_eq.mpr h1_next.symm
    have h0'_prev : (finRotate (m + 3)).symm 0 = Fin.last (m + 2) := Fin.finRotate_symm_zero
    have h0'_next : finRotate (m + 3) 0 = 1 := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
    have h1'_prev : (finRotate (m + 3)).symm 1 = 0 :=
      (finRotate (m + 3)).symm_apply_eq.mpr h0'_next.symm
    have hs_last : (1 : Fin (m + 1 + 3)).succAbove (Fin.last (m + 2)) = Fin.last (m + 3) := by
      ext; rw [Fin.val_succAbove]; simp
    have hs_1r : (1 : Fin (m + 1 + 3)).succAbove (finRotate (m + 3) 1) =
        finRotate (m + 1 + 3) 2 := by
      rw [← hs_1]; exact (Fin.finRotate_succ_succAbove_of_ne h01'.symm).symm
    have hlast_ne2 : (2 : Fin (m + 1 + 3)) ≠ Fin.last (m + 3) := by
      intro h; have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (show 2 < m + 1 + 3 by omega)] at this
    have hlast_ne0 : (Fin.last (m + 3) : Fin (m + 1 + 3)) ≠ 0 := Fin.last_ne_zero (by omega)
    have ha01 : 0 < o.areaForm (C 1 - C 0) (C 2 - C 0) := by
      have hmem := hC.vertex_mem_openEdgeHalfPlane 0 2 h02.symm (h0_next.symm ▸ h12.symm)
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, h0_next, vsub_eq_sub, vsub_eq_sub] at hmem
      exact hmem
    have ha0_last : 0 < o.areaForm (C 1 - C 0) (C (Fin.last (m + 3)) - C 0) := by
      have h1_ne_last : (Fin.last (m + 3) : Fin (m + 1 + 3)) ≠ 1 := Fin.last_ne_one (by omega)
      have hmem := hC.vertex_mem_openEdgeHalfPlane 0 (Fin.last (m + 3)) hlast_ne0
        (h0_next.symm ▸ h1_ne_last)
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, h0_next, vsub_eq_sub, vsub_eq_sub] at hmem
      exact hmem
    have ha0_2last : 0 < o.areaForm (C 2 - C 0) (C (Fin.last (m + 3)) - C 0) := by
      have hmem := hC.vertex_mem_openEdgeHalfPlane (Fin.last (m + 3)) 2 hlast_ne2
        (by rw [finRotate_last]; exact h02.symm)
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, finRotate_last, vsub_eq_sub, vsub_eq_sub] at hmem
      have heq : o.areaForm (C 0 - C (Fin.last (m + 3))) (C 2 - C (Fin.last (m + 3))) =
          o.areaForm (C 2 - C 0) (C (Fin.last (m + 3)) - C 0) := by
        rw [show C 0 - C (Fin.last (m + 3)) = -(C (Fin.last (m + 3)) - C 0) by abel,
          show C 2 - C (Fin.last (m + 3)) = (C 2 - C 0) - (C (Fin.last (m + 3)) - C 0) by abel,
          map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero, o.areaForm_swap,
          neg_neg]
      rwa [heq] at hmem
    have h_ang0 : interiorAngleAt C' 0 + EuclideanGeometry.angle (C 1) (C 0) (C 2) =
        interiorAngleAt C 0 := by
      rw [interiorAngleAt_def, interiorAngleAt_def, h0'_prev, h0'_next, h0_prev, h0_next,
        eraseVertex_apply, eraseVertex_apply, eraseVertex_apply, hs_last, hs_0, hs_1]
      rw [EuclideanGeometry.angle_comm (C (Fin.last (m + 3))) (C 0) (C 2),
        EuclideanGeometry.angle_comm (C (Fin.last (m + 3))) (C 0) (C 1), add_comm]
      exact angle_add_angle_eq_of_areaForm_pos (p := C 1) (q := C 2) (r := C 0)
        (s := C (Fin.last (m + 3))) ha01 ha0_2last ha0_last
    have ha2_0 : 0 < o.areaForm (C 0 - C 2) (C 1 - C 2) := by
      have heq : o.areaForm (C 1 - C 0) (C 2 - C 0) = o.areaForm (C 0 - C 2) (C 1 - C 2) := by
        rw [show C 1 - C 0 = (C 1 - C 2) - (C 0 - C 2) by abel,
          show C 2 - C 0 = -(C 0 - C 2) by abel, map_sub, LinearMap.sub_apply, map_neg, map_neg,
          o.areaForm_apply_self, neg_zero, sub_zero, o.areaForm_swap, neg_neg]
      exact heq ▸ ha01
    have h2v : ((2 : Fin (m + 1 + 3)) : ℕ) = 2 := by
      change (2 % (m + 1 + 3)) = 2; exact Nat.mod_eq_of_lt (by omega)
    have h3v : ((3 : Fin (m + 1 + 3)) : ℕ) = 3 := by
      change (3 % (m + 1 + 3)) = 3; exact Nat.mod_eq_of_lt (by omega)
    have h2r_eq3 : finRotate (m + 1 + 3) 2 = 3 := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by rw [h2v]; omega), h2v, h3v]
    have h2r_ne0 : finRotate (m + 1 + 3) 2 ≠ 0 := by
      rw [h2r_eq3]; intro h; have := congrArg Fin.val h; rw [h3v] at this; simp at this
    have h2r_ne1 : finRotate (m + 1 + 3) 2 ≠ 1 := by
      rw [h2r_eq3]; intro h; have := congrArg Fin.val h; rw [h3v] at this; simp at this
    have ha2_n1 : 0 < o.areaForm (C (finRotate (m + 1 + 3) 2) - C 2) (C 1 - C 2) := by
      have hmem := hC.vertex_mem_openEdgeHalfPlane 2 1 h12 h2r_ne1.symm
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hmem
      exact hmem
    have ha2_n0 : 0 < o.areaForm (C (finRotate (m + 1 + 3) 2) - C 2) (C 0 - C 2) := by
      have hmem := hC.vertex_mem_openEdgeHalfPlane 2 0 h02 h2r_ne0.symm
      rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub] at hmem
      exact hmem
    have h_ang2 : interiorAngleAt C' 1 + EuclideanGeometry.angle (C 0) (C 2) (C 1) =
        interiorAngleAt C 2 := by
      rw [interiorAngleAt_def, interiorAngleAt_def, h1'_prev, h2_prev, eraseVertex_apply,
        eraseVertex_apply, eraseVertex_apply, hs_0, hs_1, hs_1r]
      rw [EuclideanGeometry.angle_comm (C 0) (C 2) (C (finRotate (m + 1 + 3) 2)),
        EuclideanGeometry.angle_comm (C 1) (C 2) (C (finRotate (m + 1 + 3) 2))]
      exact angle_add_angle_eq_of_areaForm_pos (p := C (finRotate (m + 1 + 3) 2)) (q := C 0)
        (r := C 2) (s := C 1) ha2_n0 ha2_0 ha2_n1
    have htri : EuclideanGeometry.angle (C 1) (C 0) (C 2) +
        interiorAngleAt C 1 + EuclideanGeometry.angle (C 0) (C 2) (C 1) = Real.pi := by
      have h01_ne : C 1 ≠ C 0 := (hC.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
      have ht := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (C 2) h01_ne
      rw [interiorAngleAt_def, h1_prev, h1_next]
      rw [EuclideanGeometry.angle_comm (C 1) (C 2) (C 0),
        EuclideanGeometry.angle_comm (C 2) (C 0) (C 1)] at ht
      linarith
    rw [hsplit_C', ← hrest] at hsum'
    rw [hsplit_C, ← h_ang0, ← h_ang2]
    have hcast : (((m + 1 + 3 : ℕ) : ℝ) - 2) * Real.pi =
        ((((m + 3 : ℕ) : ℝ) - 2) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [hcast]
    linarith

/-- **Interior angle sum of a strictly positively convex polygon**:
`∑ i : Fin n, interiorAngleAt C i = ((n : ℝ) - 2) * Real.pi`. -/
theorem sum_interiorAngleAt_eq {o : Orientation ℝ E (Fin 2)}
    {C : Polygon E n} (h : C.IsStrictlyPosConvex o) :
    ∑ i : Fin n, interiorAngleAt C i = ((n : ℝ) - 2) * Real.pi := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel h.three_le).symm⟩
  exact sum_interiorAngleAt_succ_three m C h

/-- Under strict positive convexity and `HasConsecAngleSumGtPi`, the polygon has at least `5`
vertices (line 400 of the paper). -/
theorem five_le_of_hasConsecAngleSumGtPi {o : Orientation ℝ E (Fin 2)}
    {C : Polygon E n} (h : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    5 ≤ n := by
  have hsum : ∑ i : Fin n, (interiorAngleAt C i + interiorAngleAt C (finRotate n i)) =
      2 * (((n : ℝ) - 2) * Real.pi) := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate n) (interiorAngleAt C),
      sum_interiorAngleAt_eq h]
    ring
  have hlt : (n : ℝ) * Real.pi < ∑ i : Fin n,
      (interiorAngleAt C i + interiorAngleAt C (finRotate n i)) := by
    have : NeZero n := ⟨by have := h.three_le; omega⟩
    calc (n : ℝ) * Real.pi = ∑ _i : Fin n, Real.pi := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ < ∑ i : Fin n, (interiorAngleAt C i + interiorAngleAt C (finRotate n i)) :=
          Finset.sum_lt_sum (fun i _ ↦ (hAng i).le) ⟨0, Finset.mem_univ _, hAng 0⟩
  rw [hsum] at hlt
  have h4 : (4 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
  have h4' : 4 < n := by exact_mod_cast h4
  omega

end OrientedAngles

end InteriorAngles

/-! ### Section 2: Regular Polygon Interior Angles and Non-Vacuity Witness -/

section RegularWitness

private lemma angle_finRotate_step {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ((2 * Real.pi * ((finRotate n i : Fin n) : ℕ) / n : ℝ) : Real.Angle) =
      ((2 * Real.pi * (i : ℕ) / n : ℝ) : Real.Angle) +
        ((2 * Real.pi / n : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_add]
  rw [Fin.coe_finRotate_eq_ite]
  split_ifs with h
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hin : (n : ℝ) = (i : ℝ) + 1 := by exact_mod_cast h.symm
    rw [Nat.cast_zero, mul_zero, zero_div,
      show 2 * Real.pi * (i : ℝ) / n + 2 * Real.pi / n = 2 * Real.pi by
        rw [hin]; field_simp [hn0], Real.Angle.coe_two_pi, Real.Angle.coe_zero]
  · rw [Nat.cast_add, Nat.cast_one]; congr 1; ring

/-- Every vertex of a nondegenerate regular `n`-gon (`3 ≤ n`, `0 < r`) has interior angle
`((n : ℝ) - 2) * Real.pi / n`. -/
theorem interiorAngleAt_regular {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) (i : Fin n) :
    interiorAngleAt (Polygon.regular n c r θ₀) i = ((n : ℝ) - 2) * Real.pi / n := by
  let C := Polygon.regular n c r θ₀
  let o := EuclideanGeometry.stdPlaneOrientation
  have hC : C.IsStrictlyPosConvex o := Polygon.isStrictlyPosConvex_regular hn c hr θ₀
  have hreg : C.IsPosRegular o :=
    Polygon.isPosRegular_iff_exists_regular.mpr ⟨c, r, θ₀, hr.le, rfl⟩
  obtain ⟨c₀, v₀, hv₀⟩ := Polygon.isPosRegular_iff.mp hreg
  let R := o.rotation ((2 * Real.pi / n : ℝ) : Real.Angle)
  have hrot_step : ∀ k : Fin n, C (finRotate n k) - c₀ = R (C k - c₀) := fun k ↦ by
    rw [hv₀ (finRotate n k), hv₀ k, vadd_eq_add, vadd_eq_add, add_sub_cancel_right,
      add_sub_cancel_right, angle_finRotate_step (by omega), add_comm]
    exact (o.rotation_rotation _ _ v₀).symm
  have hshift : ∀ k : Fin n, interiorAngleAt C (finRotate n k) = interiorAngleAt C k := fun k ↦ by
    rw [interiorAngleAt_def, interiorAngleAt_def, Equiv.symm_apply_apply]
    simp only [EuclideanGeometry.angle, vsub_eq_sub]
    have hsub1 : C k - C (finRotate n k) = R (C ((finRotate n).symm k) - C k) := by
      have h1 := hrot_step ((finRotate n).symm k)
      rw [Equiv.apply_symm_apply] at h1
      calc C k - C (finRotate n k)
          = (C k - c₀) - (C (finRotate n k) - c₀) := by abel
        _ = R (C ((finRotate n).symm k) - c₀) - R (C k - c₀) :=
            congrArg₂ Sub.sub h1 (hrot_step k)
        _ = R ((C ((finRotate n).symm k) - c₀) - (C k - c₀)) := (map_sub R _ _).symm
        _ = R (C ((finRotate n).symm k) - C k) := by congr 1; abel
    have hsub2 : C (finRotate n (finRotate n k)) - C (finRotate n k) =
        R (C (finRotate n k) - C k) := by
      calc C (finRotate n (finRotate n k)) - C (finRotate n k)
          = (C (finRotate n (finRotate n k)) - c₀) - (C (finRotate n k) - c₀) := by abel
        _ = R (C (finRotate n k) - c₀) - R (C k - c₀) :=
            congrArg₂ Sub.sub (hrot_step (finRotate n k)) (hrot_step k)
        _ = R ((C (finRotate n k) - c₀) - (C k - c₀)) := (map_sub R _ _).symm
        _ = R (C (finRotate n k) - C k) := by congr 1; abel
    rw [hsub1, hsub2]
    exact R.toLinearIsometry.angle_map _ _
  have : NeZero n := ⟨by omega⟩
  have hconst : ∀ k : Fin n, interiorAngleAt C k = interiorAngleAt C 0 := fun k ↦ by
    have hgen : ∀ (t : ℕ), interiorAngleAt C ((finRotate n)^[t] 0) = interiorAngleAt C 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', hshift, iht]
    have hiter : (finRotate n)^[k.val] 0 = k := by
      have haux : ∀ (t : ℕ) (j : Fin n),
          (finRotate n)^[t] j = j + ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ := by
        intro t
        induction t with
        | zero => intro j; simp
        | succ t ih =>
          intro j
          rw [Function.iterate_succ_apply', ih, finRotate_apply]
          ext; simp [Fin.val_add, Nat.add_mod, add_assoc]
      rw [haux, zero_add]; ext; simp [Nat.mod_eq_of_lt k.isLt]
    rw [← hiter, hgen]
  have hsum := sum_interiorAngleAt_eq hC
  have hsum' : ∑ k : Fin n, interiorAngleAt C k = (n : ℝ) * interiorAngleAt C 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hconst k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hconst i]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hn0 (by linarith)

/-- Every nondegenerate regular `n`-gon with `5 ≤ n` satisfies `HasConsecAngleSumGtPi`. -/
theorem hasConsecAngleSumGtPi_regular {n : ℕ} (hn : 5 ≤ n) (c : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    HasConsecAngleSumGtPi (Polygon.regular n c r θ₀) := by
  intro i
  rw [interiorAngleAt_regular (by omega) c hr θ₀ i,
    interiorAngleAt_regular (by omega) c hr θ₀ (finRotate n i)]
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  rw [← add_div, lt_div_iff₀ hn_pos]
  nlinarith [Real.pi_pos]

/-- Non-vacuity witness for Section 4: the unit regular pentagon satisfies
`HasConsecAngleSumGtPi`. -/
theorem regular_five_hasConsecAngleSumGtPi :
    HasConsecAngleSumGtPi (Polygon.regular 5 0 1 0) :=
  hasConsecAngleSumGtPi_regular (le_refl 5) 0 zero_lt_one 0

end RegularWitness

/-! ### Section 3: Circumscribed Convex Polygons and Extremal Objectives -/

section CircumscribedDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- A strictly positively convex polygon `Q : Polygon E m` is **circumscribed** about
`C : Polygon E n` (with respect to orientation `o`) if `Q` is strictly positively convex and every
vertex of `C` lies on `Q.boundary ℝ` (which automatically implies `C.hull ℝ ⊆ Q.hull ℝ`,
Definition ``). -/
structure IsCircumscribedAbout (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) : Prop where
  /-- The circumscribing polygon `Q` is strictly positively convex. -/
  isStrictlyPosConvex : Q.IsStrictlyPosConvex o
  /-- Every vertex of `C` lies on the boundary of `Q`. -/
  vertex_mem_boundary : ∀ i : Fin n, C i ∈ Q.boundary ℝ

/-- Definitional characterization of `IsCircumscribedAbout`. -/
theorem isCircumscribedAbout_def (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsCircumscribedAbout o Q C ↔
      Q.IsStrictlyPosConvex o ∧ ∀ i : Fin n, C i ∈ Q.boundary ℝ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Any strictly positively convex polygon is circumscribed about itself. -/
theorem IsCircumscribedAbout.self {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) : IsCircumscribedAbout o C C :=
  ⟨hC, fun i ↦ C.apply_mem_boundary ℝ i⟩

/-- Every vertex of `C` lies in `Q.hull ℝ` when `Q` is circumscribed about `C`. -/
theorem IsCircumscribedAbout.vertex_mem_hull {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (h : IsCircumscribedAbout o Q C) (i : Fin n) :
    C i ∈ Q.hull ℝ :=
  boundary_subset_hull ℝ Q (h.vertex_mem_boundary i)

/-- The convex hull of `C` is contained in the convex hull of any polygon `Q` circumscribed about
`C`. -/
theorem IsCircumscribedAbout.hull_subset_hull {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (h : IsCircumscribedAbout o Q C) :
    C.hull ℝ ⊆ Q.hull ℝ :=
  convexHull_min (fun _ hx ↦ by rcases hx with ⟨i, rfl⟩; exact h.vertex_mem_hull i)
    (convex_convexHull ℝ _)

/-- Explicit equivalence with the paper's wording in Definition ``:
`Q` is strictly positively convex, contains `C.hull ℝ`, and has every vertex of `C` on
`Q.boundary ℝ`. -/
theorem isCircumscribedAbout_iff_hull_subset (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsCircumscribedAbout o Q C ↔
      Q.IsStrictlyPosConvex o ∧ C.hull ℝ ⊆ Q.hull ℝ ∧ ∀ i : Fin n, C i ∈ Q.boundary ℝ :=
  ⟨fun h ↦ ⟨h.1, h.hull_subset_hull, h.2⟩, fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩⟩

/-- Cyclic relabelling of `Q` preserves `IsCircumscribedAbout`. -/
@[simp, grind =]
theorem isCircumscribedAbout_rotate_iff (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsCircumscribedAbout o Q.rotate C ↔ IsCircumscribedAbout o Q C := by
  constructor <;> intro h
  · refine ⟨(isStrictlyPosConvex_rotate_iff o Q).mp h.1, fun i ↦ ?_⟩
    have := h.2 i; rwa [boundary_rotate] at this
  · refine ⟨(isStrictlyPosConvex_rotate_iff o Q).mpr h.1, fun i ↦ ?_⟩
    rw [boundary_rotate]; exact h.2 i

/-- Cyclic relabelling of `C` preserves `IsCircumscribedAbout`. -/
@[simp, grind =]
theorem isCircumscribedAbout_rotate_right_iff (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsCircumscribedAbout o Q C.rotate ↔ IsCircumscribedAbout o Q C := by
  constructor <;> intro h
  · refine ⟨h.1, fun i ↦ ?_⟩
    have := h.2 ((finRotate n).symm i)
    simpa only [rotate_apply, Equiv.apply_symm_apply] using this
  · refine ⟨h.1, fun i ↦ ?_⟩
    simpa only [rotate_apply] using h.2 (finRotate n i)

/-- The set of perimeters of all polygons circumscribed about `C`. -/
def circumscribedPerimeterSet (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) : Set ℝ :=
  {p : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsCircumscribedAbout o Q C ∧ Q.perimeter = p}

/-- Membership characterization for `circumscribedPerimeterSet`. -/
@[simp, grind =]
theorem mem_circumscribedPerimeterSet_iff (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) {p : ℝ} :
    p ∈ circumscribedPerimeterSet o C ↔
      ∃ (m : ℕ) (Q : Polygon E m), IsCircumscribedAbout o Q C ∧ Q.perimeter = p := by
  rfl

/-- The supremum of perimeters of polygons circumscribed about `C`. -/
noncomputable def maxCircumscribedPerimeter (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) : ℝ :=
  sSup (circumscribedPerimeterSet o C)

/-- Definitional unfolding of `maxCircumscribedPerimeter`. -/
theorem maxCircumscribedPerimeter_def (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) :
    maxCircumscribedPerimeter o C = sSup (circumscribedPerimeterSet o C) := by
  rfl

/-- Predicate expressing that `Q` is a maximum-perimeter convex polygon circumscribed about `C`. -/
def IsMaxPerimeterCircumscribed (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) : Prop :=
  IsCircumscribedAbout o Q C ∧
    ∀ (m' : ℕ) (Q' : Polygon E m'), IsCircumscribedAbout o Q' C → Q'.perimeter ≤ Q.perimeter

/-- Definitional unfolding of `IsMaxPerimeterCircumscribed`. -/
theorem isMaxPerimeterCircumscribed_def (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsMaxPerimeterCircumscribed o Q C ↔
      IsCircumscribedAbout o Q C ∧
      ∀ (m' : ℕ) (Q' : Polygon E m'), IsCircumscribedAbout o Q' C → Q'.perimeter ≤ Q.perimeter := by
  rfl

/-- The set of diameters of convex hulls of polygons circumscribed about `C`. -/
noncomputable def circumscribedDiameterSet (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) : Set ℝ :=
  {d : ℝ | ∃ (m : ℕ) (Q : Polygon E m),
    IsCircumscribedAbout o Q C ∧ Metric.diam (Q.hull ℝ) = d}

/-- Membership characterization for `circumscribedDiameterSet`. -/
@[simp, grind =]
theorem mem_circumscribedDiameterSet_iff (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) {d : ℝ} :
    d ∈ circumscribedDiameterSet o C ↔
      ∃ (m : ℕ) (Q : Polygon E m), IsCircumscribedAbout o Q C ∧ Metric.diam (Q.hull ℝ) = d := by
  rfl

/-- The supremum of diameters of convex hulls of polygons circumscribed about `C`. -/
noncomputable def maxCircumscribedDiameter (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) : ℝ :=
  sSup (circumscribedDiameterSet o C)

/-- Definitional unfolding of `maxCircumscribedDiameter`. -/
theorem maxCircumscribedDiameter_def (o : Orientation ℝ E (Fin 2)) {n : ℕ}
    (C : Polygon E n) :
    maxCircumscribedDiameter o C = sSup (circumscribedDiameterSet o C) := by
  rfl

/-- Predicate expressing that `Q` is a maximum-diameter convex polygon circumscribed about `C`. -/
def IsMaxDiameterCircumscribed (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) : Prop :=
  IsCircumscribedAbout o Q C ∧
    ∀ (m' : ℕ) (Q' : Polygon E m'), IsCircumscribedAbout o Q' C →
      Metric.diam (Q'.hull ℝ) ≤ Metric.diam (Q.hull ℝ)

/-- Definitional unfolding of `IsMaxDiameterCircumscribed`. -/
theorem isMaxDiameterCircumscribed_def (o : Orientation ℝ E (Fin 2)) {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsMaxDiameterCircumscribed o Q C ↔
      IsCircumscribedAbout o Q C ∧
      ∀ (m' : ℕ) (Q' : Polygon E m'), IsCircumscribedAbout o Q' C →
        Metric.diam (Q'.hull ℝ) ≤ Metric.diam (Q.hull ℝ) := by
  rfl

end CircumscribedDefs

/-! ### Section 4: Segment Support Lemmas and the Perimeter-Diameter Bound -/

section GeometryBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Every point on the closed side segment `segment ℝ (Q j) (Q (finRotate m j))` lies on the
supporting line of edge `j`. -/
theorem areaForm_edgeVec_eq_zero_of_mem_segment {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    (Q : Polygon E m) (j : Fin m) {x : E} (hx : x ∈ segment ℝ (Q j) (Q (finRotate m j))) :
    o.areaForm (Q.edgeVec j) (x - Q j) = 0 := by
  rw [segment_eq_image] at hx
  rcases hx with ⟨t, _, rfl⟩
  dsimp only
  rw [show (1 - t) • Q j + t • Q (finRotate m j) - Q j =
    t • Q.edgeVec j by rw [edgeVec_def, vsub_eq_sub]; module,
    map_smul, o.areaForm_apply_self, smul_eq_mul, mul_zero]

/-- Any point in the open side segment of edge `j₁` lies in the open positive half-plane of every
other edge `j₂ ≠ j₁` of a strictly positively convex polygon. -/
theorem mem_openEdgeHalfPlane_of_mem_openSegment_ne {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂)
    {x : E} (hx : x ∈ openSegment ℝ (Q j₁) (Q (finRotate m j₁))) :
    x ∈ Q.openEdgeHalfPlane o j₂ := by
  rw [openSegment_eq_image] at hx
  rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  dsimp only
  rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub,
    show (1 - t) • Q j₁ + t • Q (finRotate m j₁) - Q j₂ =
      (1 - t) • (Q j₁ - Q j₂) + t • (Q (finRotate m j₁) - Q j₂) by module,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hnonneg1 : 0 ≤ o.areaForm (Q.edgeVec j₂) (Q j₁ - Q j₂) := by
    by_cases h1 : j₁ = j₂
    · exact (hne h1).elim
    · by_cases h1' : j₁ = finRotate m j₂
      · rw [h1', show Q (finRotate m j₂) - Q j₂ = Q.edgeVec j₂ by rw [edgeVec_def, vsub_eq_sub],
          o.areaForm_apply_self]
      · exact (mem_openEdgeHalfPlane_iff.mp (hQ.vertex_mem_openEdgeHalfPlane j₂ j₁ h1 h1')).le
  have hnonneg2 : 0 ≤ o.areaForm (Q.edgeVec j₂) (Q (finRotate m j₁) - Q j₂) := by
    by_cases h2 : finRotate m j₁ = j₂
    · rw [h2, sub_self, map_zero]
    · by_cases h2' : finRotate m j₁ = finRotate m j₂
      · exact (hne ((finRotate m).injective h2')).elim
      · exact (mem_openEdgeHalfPlane_iff.mp
          (hQ.vertex_mem_openEdgeHalfPlane j₂ (finRotate m j₁) h2 h2')).le
  have hpos_one : 0 < o.areaForm (Q.edgeVec j₂) (Q j₁ - Q j₂) ∨
      0 < o.areaForm (Q.edgeVec j₂) (Q (finRotate m j₁) - Q j₂) := by
    by_cases h1' : j₁ = finRotate m j₂
    · refine Or.inr ?_
      have hn3 : 3 ≤ m := hQ.three_le
      have : NeZero m := ⟨by omega⟩
      have hne_a : finRotate m j₁ ≠ j₂ := by
        rw [h1']; exact fun heq ↦ TauCeti.add_one_add_one_ne_self hn3 j₂
          (by simpa [finRotate_apply, add_assoc] using heq)
      have hne_b : finRotate m j₁ ≠ finRotate m j₂ := fun heq ↦ hne ((finRotate m).injective heq)
      exact mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane j₂ (finRotate m j₁) hne_a hne_b)
    · exact Or.inl (mem_openEdgeHalfPlane_iff.mp
        (hQ.vertex_mem_openEdgeHalfPlane j₂ j₁ hne h1'))
  rcases hpos_one with hp1 | hp2
  · exact add_pos_of_pos_of_nonneg (mul_pos h1t hp1) (mul_nonneg ht0.le hnonneg2)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t.le hnonneg1) (mul_pos ht0 hp2)

end GeometryBounds

end Papers.arxiv_2101_03061
