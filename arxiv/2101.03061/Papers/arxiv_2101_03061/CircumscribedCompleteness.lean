module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.CircumscribedExistence
public import Papers.arxiv_2101_03061.CircumscribedStar

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Circumscribed Polygons: Arbitrary Side Counts and Star-Cap Hull Representation

Completes the remaining structural observations in Section 4 (line 404 and Subsection 4.2,
``, line 449) of Csenge Lili Ködmön and Zsolt Lángi,
"Extremal convex polygons inscribed in a given convex polygon" (`arXiv:2101.03061v3`):

* `IsCircumscribedAbout.vertex_mem_iUnion_starCap`: every vertex of a convex polygon `Q`
  circumscribed about `C` lies in at least one triangular star cap
  `convexHull ℝ {C i, C (finRotate n i), starApex o C i}`.
* `exists_circumscribed_of_ge`: a strictly positively convex `n`-gon `C` admits circumscribed
  convex `m`-gons for arbitrarily large `m` (line 404).
* `IsCircumscribedAbout.exists_starCap_points_eq_hull`: if every side of `Q` contains at least one
  vertex of `C` in its open segment, then `Q.hull ℝ = convexHull ℝ (Set.range q)` for points
  `q i ∈ convexHull ℝ {C i, C (finRotate n i), starApex o C i}` (line 449).
* `exists_isMaxDiameterCircumscribed_eq_convexHull_starCap`: existence of a maximum-diameter
  circumscribed polygon with `m ≤ n` sides having such a star-cap convex-hull representation
  (line 449).

## Source correspondence

* `arxiv_re_revised.tex` (line 404 and ``,
  line 449).

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

section CircumscribedCompleteness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Every vertex of a convex polygon `Q` circumscribed about `C` lies in at least one triangular
star cap `convexHull ℝ {C i, C (finRotate n i), starApex o C i}` (Subsection
``, line 449). -/
theorem IsCircumscribedAbout.vertex_mem_iUnion_starCap {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) (j : Fin m) :
    Q j ∈ ⋃ i : Fin n, convexHull ℝ ({C i, C (finRotate n i), starApex o C i} : Set E) := by
  by_cases hCmem : Q j ∈ C.hull ℝ
  · have hext : Q j ∈ (Q.hull ℝ).extremePoints ℝ :=
      hQ.isStrictlyPosConvex.extremePoints_hull ▸ Q.apply_mem_vertexSet j
    have hextC : Q j ∈ (C.hull ℝ).extremePoints ℝ :=
      ⟨hCmem, fun x hx y hy hseg ↦ hext.2 (hQ.hull_subset_hull hx) (hQ.hull_subset_hull hy) hseg⟩
    rw [hC.extremePoints_hull] at hextC
    obtain ⟨i, hi⟩ := hextC
    refine mem_iUnion.mpr ⟨i, subset_convexHull ℝ _ ?_⟩
    rw [← hi]; exact Set.mem_insert _ _
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, o.areaForm (C.edgeVec i) (Q j - C i) < 0 := by
      by_contra hno; push Not at hno
      apply hCmem
      rw [hC.hull_eq_iInter_closedEdgeHalfPlane]
      refine mem_iInter.mpr fun i ↦ mem_closedEdgeHalfPlane_iff.mpr ?_
      rw [vsub_eq_sub]; exact hno i
    exact mem_iUnion.mpr
      ⟨i, hQ.mem_starCap_of_areaForm_edgeVec_neg hC hAng (Q.apply_mem_hull ℝ j) hi⟩

private lemma exists_circumscribed_insert_step {o : Orientation ℝ E (Fin 2)} {m n : ℕ} [NeZero m]
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o)
    (hhalf : ∀ k : Fin n, 0 ≤ o.areaForm (Q.edgeVec 0) (C k - Q 0))
    (hopen : ∀ k : Fin n, C k ∉ openSegment ℝ (Q 0) (Q (finRotate m 0))) :
    ∃ Q' : Polygon E (m + 1), IsCircumscribedAbout o Q' C ∧
      (∀ k : Fin n, 0 ≤ o.areaForm (Q'.edgeVec 0) (C k - Q' 0)) ∧
      (∀ k : Fin n, C k ∉ openSegment ℝ (Q' 0) (Q' (finRotate (m + 1) 0))) := by
  have : NeZero n := ⟨by have := hC.three_le; omega⟩
  have hm3 : 3 ≤ m := hQ.isStrictlyPosConvex.three_le
  have h1val : ((1 : Fin m) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < m by omega)]
  have hrot0 : finRotate m 0 = 1 :=
    Fin.ext ((Fin.coe_finRotate_of_add_one_lt (by simp; omega)).trans (by rw [Fin.val_zero,
      zero_add, h1val]))
  let u : E := Q.edgeVec 0
  have hu_ne : u ≠ 0 :=
    sub_ne_zero.mpr (hQ.isStrictlyPosConvex.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have horth : ⟪u, o.rightAngleRotation u⟫ = 0 :=
    (real_inner_comm _ _).trans (o.inner_rightAngleRotation_self u)
  let w : ℝ → E := fun t ↦ midpoint ℝ (Q 0) (Q 1) - t • o.rightAngleRotation u
  let P : ℝ → Polygon E (m + 1) := fun t ↦ Q.insertVertex 0 (w t)
  have hmid_eq : midpoint ℝ (Q 0) (Q 1) - Q 0 = (1 / 2 : ℝ) • u := by
    dsimp [u]; rw [edgeVec_def, hrot0, vsub_eq_sub, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hmid_eq1 : Q 1 - midpoint ℝ (Q 0) (Q 1) = (1 / 2 : ℝ) • u := by
    dsimp [u]; rw [edgeVec_def, hrot0, vsub_eq_sub, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hq_pos : ∀ (i j : Fin m), j ≠ i → j ≠ finRotate m i →
      0 < o.areaForm (Q.edgeVec i) (Q j - Q i) := fun i j hji hjr ↦ by
    have := mem_openEdgeHalfPlane_iff.mp
      (hQ.isStrictlyPosConvex.vertex_mem_openEdgeHalfPlane i j hji hjr)
    rwa [vsub_eq_sub] at this
  have hmid_ia_pos : ∀ ia : Fin m, ia ≠ 0 →
      0 < o.areaForm (Q.edgeVec ia) (midpoint ℝ (Q 0) (Q 1) - Q ia) := fun ia hia0 ↦ by
    rw [show midpoint ℝ (Q 0) (Q 1) - Q ia =
        (1 / 2 : ℝ) • (Q 0 - Q ia) + (1 / 2 : ℝ) • (Q 1 - Q ia) by
        rw [midpoint_eq_smul_add, invOf_eq_inv]; module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h0_nn : 0 ≤ o.areaForm (Q.edgeVec ia) (Q 0 - Q ia) := by
      have := mem_closedEdgeHalfPlane_iff.mp
        (hQ.isStrictlyPosConvex.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane ia 0)
      rwa [vsub_eq_sub] at this
    have h1_nn : 0 ≤ o.areaForm (Q.edgeVec ia) (Q 1 - Q ia) := by
      have := mem_closedEdgeHalfPlane_iff.mp
        (hQ.isStrictlyPosConvex.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane ia 1)
      rwa [vsub_eq_sub] at this
    by_cases hrot_ia0 : finRotate m ia = 0
    · have h1_ne_ia : (1 : Fin m) ≠ ia := by
        intro h
        have hrot1 : (finRotate m 1).val = 2 := by
          rw [Fin.coe_finRotate_of_add_one_lt (by omega), h1val]
        have hval := congrArg Fin.val ((congrArg (finRotate m) h).trans hrot_ia0)
        rw [hrot1, Fin.val_zero] at hval; omega
      have h1_ne_0 : (1 : Fin m) ≠ 0 := by
        intro h; have := congrArg Fin.val h; rw [h1val, Fin.val_zero] at this; omega
      have hp := hq_pos ia 1 h1_ne_ia (hrot_ia0 ▸ h1_ne_0)
      linarith
    · have hp := hq_pos ia 0 (Ne.symm hia0) (Ne.symm hrot_ia0)
      linarith
  let boundC : Fin n → ℝ := fun k ↦
    if h0 : o.areaForm u (C k - Q 0) = 0 then 1
    else o.areaForm u (C k - Q 0) / (2 * (|⟪u, C k - Q 0⟫| + 1))
  have hboundC_pos : ∀ k : Fin n, 0 < boundC k := fun k ↦ by
    dsimp [boundC]; split_ifs with h0
    · exact zero_lt_one
    · have hp : 0 < o.areaForm u (C k - Q 0) := lt_of_le_of_ne (hhalf k) (Ne.symm h0)
      positivity
  let boundQ : Fin m → ℝ := fun r ↦
    if hr : r = 0 ∨ r = 1 then 1
    else o.areaForm u (Q r - Q 0) / (2 * (|⟪u, Q r - Q 0⟫| + 1))
  have hboundQ_pos : ∀ r : Fin m, 0 < boundQ r := fun r ↦ by
    dsimp [boundQ]; split_ifs with hr
    · exact zero_lt_one
    · push Not at hr
      have hp : 0 < o.areaForm u (Q r - Q 0) := hq_pos 0 r hr.1 (hrot0 ▸ hr.2)
      positivity
  let boundMid : Fin m → ℝ := fun ia ↦
    if hia : ia = 0 then 1
    else o.areaForm (Q.edgeVec ia) (midpoint ℝ (Q 0) (Q 1) - Q ia) /
      (2 * (|o.areaForm (Q.edgeVec ia) (o.rightAngleRotation u)| + 1))
  have hboundMid_pos : ∀ ia : Fin m, 0 < boundMid ia := fun ia ↦ by
    dsimp [boundMid]; split_ifs with hia
    · exact zero_lt_one
    · have hp := hmid_ia_pos ia hia
      positivity
  let t : ℝ := min (min (Finset.univ.inf' Finset.univ_nonempty boundC)
      (Finset.univ.inf' Finset.univ_nonempty boundQ))
    (Finset.univ.inf' Finset.univ_nonempty boundMid)
  have ht_pos : 0 < t :=
    lt_min (lt_min ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hboundC_pos k)
      ((Finset.lt_inf'_iff _).mpr fun r _ ↦ hboundQ_pos r))
      ((Finset.lt_inf'_iff _).mpr fun ia _ ↦ hboundMid_pos ia)
  have hPt_apply : ∀ a : Fin (m + 1), P t a =
      if a.val = 0 then Q 0 else if a.val = 1 then w t else Q ⟨a.val - 1, by omega⟩ := by
    intro a; dsimp [P]; rw [insertVertex_apply]
    simp only [Fin.val_zero, Nat.le_zero, zero_add]
    split_ifs with h0
    · exact congrArg Q (Fin.ext (by simp [h0]))
    · rfl
    · rfl
  have hP_0 : P t 0 = Q 0 := by simp [P, insertVertex_apply]
  have hP_1 : P t (finRotate (m + 1) 0) = w t := by
    have h1 : finRotate (m + 1) 0 = ⟨1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
    rw [h1]; simp [P, insertVertex_apply]
  have hw_sub : w t - Q 0 = (1 / 2 : ℝ) • u - t • o.rightAngleRotation u := by
    dsimp [w]; rw [sub_right_comm, hmid_eq]
  have hw_sub1 : Q 1 - w t = (1 / 2 : ℝ) • u + t • o.rightAngleRotation u := by
    dsimp [w]; rw [← sub_add, hmid_eq1]
  have hPt_conv : (P t).IsStrictlyPosConvex o := by
    refine ⟨by omega, fun a b hab hbr ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
    by_cases ha0 : a.val = 0
    · have ha_eq : a = 0 := Fin.ext ha0; subst ha_eq
      have hrot_a : finRotate (m + 1) 0 = ⟨1, by omega⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
      have hb0 : b.val ≠ 0 := fun h ↦ hab (Fin.ext h)
      have hb1 : b.val ≠ 1 := fun h ↦ hbr (Fin.ext (by rw [hrot_a]; exact h))
      rw [hP_0, hP_1, hw_sub, o.areaForm.map_sub, o.areaForm.map_smul, o.areaForm.map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, o.areaForm_rightAngleRotation_left]
      by_cases hb2 : b.val = 2
      · have hPb : P t b = Q 1 := by
          simp only [hPt_apply, hb0, hb1, ↓reduceIte]
          exact congrArg Q (Fin.ext (by rw [Fin.val_mk, h1val]; omega))
        rw [hPb, show Q 1 - Q 0 = u by dsimp [u]; rw [edgeVec_def, hrot0, vsub_eq_sub],
          o.areaForm_apply_self, mul_zero, zero_sub, mul_neg, neg_neg, real_inner_self_eq_norm_sq]
        exact mul_pos ht_pos hu2
      · let ib : Fin m := ⟨b.val - 1, by omega⟩
        have hPb : P t b = Q ib := by simp only [hPt_apply, hb0, hb1, ↓reduceIte]; rfl
        have hib0 : ib ≠ 0 := by
          intro h; have hv : b.val - 1 = 0 := congrArg Fin.val h; omega
        have hib1 : ib ≠ 1 := by
          intro h; have hv : b.val - 1 = 1 := (congrArg Fin.val h).trans h1val; omega
        rw [hPb]
        have hp : 0 < o.areaForm u (Q ib - Q 0) := hq_pos 0 ib hib0 (hrot0 ▸ hib1)
        have hib_not : ¬(ib = 0 ∨ ib = 1) := not_or.mpr ⟨hib0, hib1⟩
        have ht_le : t ≤ o.areaForm u (Q ib - Q 0) / (2 * (|⟪u, Q ib - Q 0⟫| + 1)) := by
          have h1 : t ≤ boundQ ib := ((min_le_left _ _).trans (min_le_right _ _)).trans
            (Finset.inf'_le boundQ (Finset.mem_univ ib))
          dsimp [boundQ] at h1; rw [ite_eq_right hib_not] at h1; exact h1
        have hden_pos : 0 < 2 * (|⟪u, Q ib - Q 0⟫| + 1) := by positivity
        have hmul : t * (2 * (|⟪u, Q ib - Q 0⟫| + 1)) ≤ o.areaForm u (Q ib - Q 0) :=
          (le_div_iff₀ hden_pos).mp ht_le
        have habs : -|⟪u, Q ib - Q 0⟫| ≤ ⟪u, Q ib - Q 0⟫ := neg_abs_le _
        nlinarith
    · by_cases ha1 : a.val = 1
      · have hrot_a : finRotate (m + 1) a = ⟨2, by omega⟩ :=
          Fin.ext (by rw [Fin.coe_finRotate_of_add_one_lt (by omega), ha1])
        have hb1 : b.val ≠ 1 := fun h ↦ hab (Fin.ext (h.trans ha1.symm))
        have hb2 : b.val ≠ 2 := fun h ↦ hbr (Fin.ext (by rw [hrot_a]; exact h))
        have hPa : P t a = w t := by simp only [hPt_apply, ha1, ↓reduceIte]; simp
        have hPra : P t (finRotate (m + 1) a) = Q 1 := by
          rw [hrot_a, hPt_apply]; simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.add_one_sub_one]
          exact congrArg Q (Fin.ext (by rw [Fin.val_mk, h1val]))
        rw [hPa, hPra, hw_sub1, o.areaForm.map_add, o.areaForm.map_smul, o.areaForm.map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, o.areaForm_rightAngleRotation_left]
        by_cases hb0 : b.val = 0
        · have hb_eq : b = 0 := Fin.ext hb0; subst hb_eq
          rw [hP_0, show Q 0 - w t = -(w t - Q 0) by abel, hw_sub]
          simp only [map_neg, map_sub, map_smul, o.areaForm_apply_self,
            o.areaForm_swap u (o.rightAngleRotation u), o.areaForm_rightAngleRotation_left,
            smul_eq_mul, inner_neg_right, inner_sub_right, inner_smul_right,
            real_inner_self_eq_norm_sq, horth]
          nlinarith [mul_pos ht_pos hu2]
        · let ib : Fin m := ⟨b.val - 1, by omega⟩
          have hPb : P t b = Q ib := by simp only [hPt_apply, hb0, hb1, ↓reduceIte]; rfl
          have hib0 : ib ≠ 0 := by
            intro h; have hv : b.val - 1 = 0 := congrArg Fin.val h; omega
          have hib1 : ib ≠ 1 := by
            intro h; have hv : b.val - 1 = 1 := (congrArg Fin.val h).trans h1val; omega
          have hib_not : ¬(ib = 0 ∨ ib = 1) := not_or.mpr ⟨hib0, hib1⟩
          rw [hPb, show Q ib - w t = (Q ib - Q 0) - (w t - Q 0) by abel, hw_sub]
          simp only [map_sub, map_smul, o.areaForm_apply_self,
            o.areaForm_swap u (o.rightAngleRotation u), o.areaForm_rightAngleRotation_left,
            smul_eq_mul, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, horth]
          have hp : 0 < o.areaForm u (Q ib - Q 0) := hq_pos 0 ib hib0 (hrot0 ▸ hib1)
          rw [map_sub] at hp
          have ht_le : t ≤ o.areaForm u (Q ib - Q 0) / (2 * (|⟪u, Q ib - Q 0⟫| + 1)) := by
            have h1 : t ≤ boundQ ib := ((min_le_left _ _).trans (min_le_right _ _)).trans
              (Finset.inf'_le boundQ (Finset.mem_univ ib))
            dsimp [boundQ] at h1; rw [ite_eq_right hib_not] at h1; exact h1
          have hden_pos : 0 < 2 * (|⟪u, Q ib - Q 0⟫| + 1) := by positivity
          have hmul : t * (2 * (|⟪u, Q ib - Q 0⟫| + 1)) ≤ o.areaForm u (Q ib - Q 0) :=
            (le_div_iff₀ hden_pos).mp ht_le
          have habs : ⟪u, Q ib - Q 0⟫ ≤ |⟪u, Q ib - Q 0⟫| := le_abs_self _
          rw [map_sub] at hmul
          rw [inner_sub_right] at hmul habs
          have h_abs_le : t * (⟪u, Q ib⟫ - ⟪u, Q 0⟫) ≤ t * |⟪u, Q ib⟫ - ⟪u, Q 0⟫| :=
            mul_le_mul_of_nonneg_left habs ht_pos.le
          have h_hmul' : 2 * (t * |⟪u, Q ib⟫ - ⟪u, Q 0⟫|) + 2 * t ≤
              o.areaForm u (Q ib) - o.areaForm u (Q 0) := by
            linarith [show t * (2 * (|⟪u, Q ib⟫ - ⟪u, Q 0⟫| + 1)) =
              2 * (t * |⟪u, Q ib⟫ - ⟪u, Q 0⟫|) + 2 * t by ring]
          have h_tu : 0 < t * ‖u‖ ^ 2 := mul_pos ht_pos hu2
          ring_nf
          linarith
      · let ia : Fin m := ⟨a.val - 1, by omega⟩
        have hPa : P t a = Q ia := by simp only [hPt_apply, ha0, ha1, ↓reduceIte]; rfl
        have hrot_ia : P t (finRotate (m + 1) a) = Q (finRotate m ia) := by
          by_cases halast : a.val + 1 < m + 1
          · have h1 : finRotate (m + 1) a = ⟨a.val + 1, halast⟩ :=
              Fin.ext (Fin.coe_finRotate_of_add_one_lt halast)
            have h2 : finRotate m ia = ⟨ia.val + 1, by dsimp [ia]; omega⟩ :=
              Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [ia]; omega))
            rw [h1, h2, hPt_apply]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_eq_right, ha0]
            exact congrArg Q (Fin.ext (by dsimp [ia]; omega))
          · have hal : a.val = m := by have := a.isLt; omega
            have h1 : finRotate (m + 1) a = 0 := by
              ext; rw [Fin.coe_finRotate_eq_ite]; simp [hal]
            have h2 : finRotate m ia = 0 := by
              ext; rw [Fin.coe_finRotate_eq_ite]; dsimp [ia]; split_ifs <;> simp at *; omega
            rw [h1, h2, hPt_apply]; simp
        rw [hPa, hrot_ia]
        by_cases hb1 : b.val = 1
        · have hPb : P t b = w t := by simp only [hPt_apply, hb1, ↓reduceIte]; simp
          have hia0 : ia ≠ 0 := by
            intro h; have hv : a.val - 1 = 0 := congrArg Fin.val h; omega
          rw [hPb, show w t - Q ia = (midpoint ℝ (Q 0) (Q 1) - Q ia) -
              t • o.rightAngleRotation u by dsimp [w]; abel,
            map_sub, map_smul, smul_eq_mul]
          have hp : 0 < o.areaForm (Q.edgeVec ia) (midpoint ℝ (Q 0) (Q 1) - Q ia) :=
            hmid_ia_pos ia hia0
          rw [edgeVec_def, vsub_eq_sub] at hp
          have ht_le : t ≤ o.areaForm (Q.edgeVec ia) (midpoint ℝ (Q 0) (Q 1) - Q ia) /
              (2 * (|o.areaForm (Q.edgeVec ia) (o.rightAngleRotation u)| + 1)) := by
            have h1 : t ≤ boundMid ia :=
              (min_le_right _ _).trans (Finset.inf'_le boundMid (Finset.mem_univ ia))
            dsimp [boundMid] at h1; rw [ite_eq_right hia0] at h1; exact h1
          rw [edgeVec_def, vsub_eq_sub] at ht_le
          have hden_pos :
              0 < 2 * (|o.areaForm (Q (finRotate m ia) - Q ia) (o.rightAngleRotation u)| + 1) := by
            positivity
          have hmul : t * (2 * (|o.areaForm (Q (finRotate m ia) - Q ia) (o.rightAngleRotation u)| +
              1)) ≤ o.areaForm (Q (finRotate m ia) - Q ia) (midpoint ℝ (Q 0) (Q 1) - Q ia) :=
            (le_div_iff₀ hden_pos).mp ht_le
          have habs : o.areaForm (Q (finRotate m ia) - Q ia) (o.rightAngleRotation u) ≤
              |o.areaForm (Q (finRotate m ia) - Q ia) (o.rightAngleRotation u)| := le_abs_self _
          nlinarith
        · let ib : Fin m := ⟨b.val - 1, by omega⟩
          have hPb : P t b = Q ib := by
            by_cases hb0 : b.val = 0
            · have hb_eq : b = 0 := Fin.ext hb0; subst hb_eq; dsimp [ib]; rw [hPt_apply]; simp
            · simp only [hPt_apply, hb0, hb1, ↓reduceIte]; rfl
          rw [hPb]
          refine hq_pos ia ib (fun h ↦ hab (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp [ia, ib] at hv
            by_cases hb0 : b.val = 0 <;> omega))) (fun h ↦ hbr (Fin.ext (by
            have hv := congrArg Fin.val h
            rw [Fin.coe_finRotate_eq_ite] at hv
            rw [Fin.coe_finRotate_eq_ite]
            dsimp [ia, ib] at hv ⊢
            have := a.isLt; have := b.isLt
            by_cases hb0 : b.val = 0 <;> split_ifs at hv ⊢ <;> omega)))
  have mem_segment_cases : ∀ {x y z : E}, z ∈ segment ℝ x y →
      z ∈ openSegment ℝ x y ∨ z = x ∨ z = y := by
    intro x y z hz
    rw [segment_eq_image] at hz
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
    by_cases hs0' : s = 0
    · right; left; subst hs0'; simp
    · by_cases hs1' : s = 1
      · right; right; subst hs1'; simp
      · left; rw [openSegment_eq_image]
        exact ⟨s, ⟨lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1'⟩, rfl⟩
  refine ⟨P t, ⟨hPt_conv, fun k ↦ ?_⟩, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hbd := hQ.vertex_mem_boundary k
    rw [Polygon.boundary, mem_iUnion] at hbd
    obtain ⟨e, he⟩ := hbd
    by_cases he0 : e = 0
    · subst he0
      rw [Polygon.edgeSet, affineSegment_eq_segment, hrot0] at he
      rcases mem_segment_cases he with hopen' | (heq0 | heq1)
      · exact (hopen k (hrot0 ▸ hopen')).elim
      · rw [heq0, ← hP_0]; exact (P t).apply_mem_boundary ℝ 0
      · have h2_eq : P t ⟨2, by omega⟩ = Q 1 := by
          simp only [hPt_apply, OfNat.ofNat_ne_zero, ↓reduceIte,
            Nat.reduceEqDiff, Nat.add_one_sub_one]
          exact congrArg Q (Fin.ext (by rw [Fin.val_mk, h1val]))
        rw [heq1, ← h2_eq]; exact (P t).apply_mem_boundary ℝ ⟨2, by omega⟩
    · exact edgeSet_subset_boundary_insertVertex Q 0 (w t) he0 he
  · rw [edgeVec_def, hP_0, hP_1, vsub_eq_sub, hw_sub,
      o.areaForm.map_sub, o.areaForm.map_smul, o.areaForm.map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, o.areaForm_rightAngleRotation_left]
    by_cases h0 : o.areaForm u (C k - Q 0) = 0
    · rw [h0, mul_zero, zero_sub, mul_neg, neg_neg]
      refine mul_nonneg ht_pos.le ?_
      by_cases hk_edge0 : C k ∈ Q.edgeSet ℝ 0
      · rw [Polygon.edgeSet, affineSegment_eq_segment, hrot0, segment_eq_image] at hk_edge0
        obtain ⟨s, ⟨hs0, _⟩, hsk⟩ := hk_edge0
        dsimp only at hsk
        have hsub_u : C k - Q 0 = s • u := by
          rw [← hsk]; dsimp [u]; rw [edgeVec_def, hrot0, vsub_eq_sub]; module
        rw [hsub_u, real_inner_smul_right, real_inner_self_eq_norm_sq]
        exact mul_nonneg hs0 hu2.le
      · exfalso
        have hmem_hull : C k ∈ Q.hull ℝ := hQ.vertex_mem_hull k
        rw [hull_def, vertexSet_def, convexHull_range_eq_exists_affineCombination] at hmem_hull
        obtain ⟨s, w', hw'_nn, hw'_sum, hcomb⟩ := hmem_hull
        have hφ_nn : ∀ r : Fin m, 0 ≤ o.areaForm u (Q r - Q 0) := fun r ↦ by
          have := mem_closedEdgeHalfPlane_iff.mp
            (hQ.isStrictlyPosConvex.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane 0 r)
          rwa [vsub_eq_sub] at this
        have hφ_pos : ∀ r : Fin m, r ≠ 0 → r ≠ finRotate m 0 → 0 < o.areaForm u (Q r - Q 0) :=
          fun r hr0 hrr ↦ by
            have := mem_openEdgeHalfPlane_iff.mp
              (hQ.isStrictlyPosConvex.vertex_mem_openEdgeHalfPlane 0 r hr0 hrr)
            rwa [vsub_eq_sub] at this
        have hsum0 : ∑ r ∈ s, w' r * o.areaForm u (Q r - Q 0) = 0 := by
          have hlin : s.affineCombination ℝ Q w' - Q 0 = ∑ r ∈ s, w' r • (Q r - Q 0) := by
            rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum]
            conv_lhs =>
              rw [show Q 0 = (∑ r ∈ s, w' r) • Q 0 by rw [hw'_sum, one_smul], Finset.sum_smul]
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ (smul_sub _ _ _).symm
          have h0' : o.areaForm u (s.affineCombination ℝ Q w' - Q 0) = 0 := by
            rw [hcomb]; exact h0
          rw [hlin, map_sum] at h0'
          simpa only [map_smul, smul_eq_mul] using h0'
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
          mul_nonneg (hw'_nn r hr) (hφ_nn r)).mp hsum0
        have hsupp : ∀ r ∈ s, r ≠ 0 → r ≠ finRotate m 0 → w' r = 0 := fun r hr hr0 hrr ↦
          (mul_eq_zero.mp (hall r hr)).resolve_right (hφ_pos r hr0 hrr).ne'
        have hne01 : (0 : Fin m) ≠ finRotate m 0 := by
          rw [hrot0]; intro h; have := congrArg Fin.val h; rw [Fin.val_zero, h1val] at this; omega
        let w'' : Fin m → ℝ := fun r ↦ if r ∈ s then w' r else 0
        have hpair1 : ∑ r ∈ s, w' r = w'' 0 + w'' (finRotate m 0) := by
          have h1 : ∑ r ∈ s, w' r = ∑ r : Fin m, w'' r := by
            simp_rw [w'', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, ← Finset.sum_pair hne01]
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          dsimp only [w'']; split_ifs with hrs
          · exact hsupp r hrs hr.1 hr.2
          · rfl
        have hpair2 : ∑ r ∈ s, w' r • Q r =
          w'' 0 • Q 0 + w'' (finRotate m 0) • Q (finRotate m 0) := by
          have h1 : ∑ r ∈ s, w' r • Q r = ∑ r : Fin m, w'' r • Q r := by
            have hite : ∀ r : Fin m, w'' r • Q r = if r ∈ s then w' r • Q r else 0 := fun r ↦ by
              dsimp only [w'']; split_ifs <;> simp
            simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [h1, ← Finset.sum_pair (f := fun r ↦ w'' r • Q r) hne01]
          refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          dsimp only [w'']; split_ifs with hrs
          · rw [hsupp r hrs hr.1 hr.2, zero_smul]
          · exact zero_smul ℝ _
        have hw''_nn : ∀ r, 0 ≤ w'' r := fun r ↦ by
          dsimp only [w'']; split_ifs with h; exacts [hw'_nn r h, le_rfl]
        have hseg0 : C k ∈ segment ℝ (Q 0) (Q (finRotate m 0)) := by
          rw [segment_eq_image, ← hcomb,
            Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum,
            hpair2]
          refine ⟨w'' (finRotate m 0), ⟨hw''_nn _, ?_⟩, ?_⟩
          · linarith [hw''_nn 0, hpair1.symm.trans hw'_sum]
          · dsimp only
            have h0w : w'' 0 = 1 - w'' (finRotate m 0) := by linarith [hpair1.symm.trans hw'_sum]
            rw [h0w]
        exact hk_edge0 (by rw [Polygon.edgeSet, affineSegment_eq_segment]; exact hseg0)
    · have hp : 0 < o.areaForm u (C k - Q 0) := lt_of_le_of_ne (hhalf k) (Ne.symm h0)
      have ht_le : t ≤ o.areaForm u (C k - Q 0) / (2 * (|⟪u, C k - Q 0⟫| + 1)) := by
        have h1 : t ≤ boundC k := ((min_le_left _ _).trans (min_le_left _ _)).trans
          (Finset.inf'_le boundC (Finset.mem_univ k))
        dsimp [boundC] at h1; rw [ite_eq_right h0] at h1; exact h1
      have hden_pos : 0 < 2 * (|⟪u, C k - Q 0⟫| + 1) := by positivity
      have hmul : t * (2 * (|⟪u, C k - Q 0⟫| + 1)) ≤ o.areaForm u (C k - Q 0) :=
        (le_div_iff₀ hden_pos).mp ht_le
      have habs : -|⟪u, C k - Q 0⟫| ≤ ⟪u, C k - Q 0⟫ := neg_abs_le _
      nlinarith
  · rw [hP_0, hP_1, openSegment_eq_image]
    rintro ⟨s, ⟨hs0, hs1⟩, hsk⟩
    dsimp only at hsk
    have hsub_s : C k - Q 0 = s • (w t - Q 0) := by
      rw [← hsk]; module
    have haf_neg : o.areaForm u (C k - Q 0) < 0 := by
      rw [hsub_s, hw_sub, map_smul, map_sub, map_smul, map_smul, o.areaForm_apply_self, smul_zero,
        zero_sub, o.areaForm_swap u (o.rightAngleRotation u), o.areaForm_rightAngleRotation_left,
        smul_eq_mul, smul_eq_mul, real_inner_self_eq_norm_sq]
      have hprod : 0 < s * (t * ‖u‖ ^ 2) := mul_pos hs0 (mul_pos ht_pos hu2)
      linarith
    linarith [hhalf k]

/-- **Arbitrary side count for circumscribed polygons** (Section 4, line 404): every strictly
positively convex `n`-gon `C` admits circumscribed convex `m`-gons for arbitrarily large `m`. -/
theorem exists_circumscribed_of_ge {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (M : ℕ) :
    ∃ (m : ℕ) (Q : Polygon E m), M ≤ m ∧ IsCircumscribedAbout o Q C := by
  have hn3 : 3 ≤ n := hC.three_le
  have : NeZero n := ⟨by omega⟩
  have hstep : ∀ d : ℕ, ∃ Q : Polygon E (n + d), IsCircumscribedAbout o Q C ∧
      (∀ k : Fin n, 0 ≤ o.areaForm (Q.edgeVec 0) (C k - Q 0)) ∧
      (∀ k : Fin n, C k ∉ openSegment ℝ (Q 0) (Q (finRotate (n + d) 0))) := by
    intro d
    induction d with
    | zero =>
      refine ⟨C, IsCircumscribedAbout.self hC, fun k ↦ ?_, fun k hk ↦ ?_⟩
      · have := mem_closedEdgeHalfPlane_iff.mp
          (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane 0 k)
        rwa [vsub_eq_sub] at this
      · by_cases hk0 : k = 0
        · subst hk0; rw [openSegment_eq_image] at hk
          obtain ⟨s, ⟨hs0, _⟩, hsk⟩ := hk; dsimp only at hsk
          have h01 : C (finRotate n 0) ≠ C 0 :=
            (hC.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
          apply h01
          have hsmul : s • (C (finRotate n 0) - C 0) = 0 := by
            rw [← sub_eq_zero.mpr hsk]; module
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hs0.ne')
        · by_cases hkr : k = finRotate n 0
          · subst hkr; rw [openSegment_eq_image] at hk
            obtain ⟨s, ⟨_, hs1⟩, hsk⟩ := hk; dsimp only at hsk
            have h01 : C 0 ≠ C (finRotate n 0) := hC.isWeaklyPosConvex.hasNondegenerateEdges 0
            apply h01
            have hsmul : (1 - s) • (C 0 - C (finRotate n 0)) = 0 := by
              rw [← sub_eq_zero.mpr hsk]; module
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (sub_pos.mpr hs1).ne')
          · exact hC.isSimple.apply_notMem_edgeSet hk0 hkr
              (by rw [Polygon.edgeSet,
                affineSegment_eq_segment]; exact openSegment_subset_segment ℝ _ _ hk)
    | succ d ih =>
      obtain ⟨Q, hQ, hhalf, hopen⟩ := ih
      have : NeZero (n + d) := ⟨by omega⟩
      exact exists_circumscribed_insert_step hQ hC hhalf hopen
  obtain ⟨Q, hQ, -, -⟩ := hstep M
  exact ⟨n + M, Q, by omega, hQ⟩

private lemma finRotate_iterate_comm {m : ℕ} (t : ℕ) (r : Fin m) :
    (finRotate m)^[t] (finRotate m r) = finRotate m ((finRotate m)^[t] r) := by
  rw [← Function.iterate_succ_apply (finRotate m), Function.iterate_succ_apply' (finRotate m)]

private lemma finRotate_iterate_zero_eq {m : ℕ} [NeZero m] (k : Fin m) :
    (finRotate m)^[k.val] 0 = k := by
  rw [finRotate_iterate_apply, zero_add]; ext; simp [Nat.mod_eq_of_lt k.isLt]

private lemma exists_smul_of_areaForm_eq_zero {o : Orientation ℝ E (Fin 2)} {u v : E}
    (hu : u ≠ 0) (h0 : o.areaForm u v = 0) : ∃ c : ℝ, v = c • u := by
  let u₁ := ‖u‖⁻¹ • u
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hdec := decomp_unit_rightAngleRotation (o := o) hu₁ v
  have ha0 : o.areaForm u₁ v = 0 := by
    dsimp [u₁]; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]
  rw [ha0, zero_smul, add_zero] at hdec
  exact ⟨⟪u₁, v⟫ * ‖u‖⁻¹, by conv_lhs => rw [hdec]; dsimp [u₁]; rw [smul_smul]⟩

private lemma areaForm_sub_pos_of_lt {o : Orientation ℝ E (Fin 2)} {k : ℕ} {P : Polygon E k}
    (hP : P.IsStrictlyPosConvex o) {a b c : Fin k} (hab : a < b) (hbc : b < c) :
    0 < o.areaForm (P b - P a) (P c - P a) := by
  have : NeZero k := ⟨by have := hP.three_le; omega⟩
  let P' := (Polygon.rotate^[a.val]) P
  have hP' : P'.IsStrictlyPosConvex o := isStrictlyPosConvex_rotate_iterate a.val hP
  have h0 : (finRotate k)^[a.val] ⟨0, by have := hP.three_le; omega⟩ = a := by
    rw [finRotate_iterate_apply, show (⟨0, by have := hP.three_le; omega⟩ : Fin k) = 0 from rfl,
      zero_add]
    ext; simp [Nat.mod_eq_of_lt a.isLt]
  let b' : Fin k := ⟨b.val - a.val, by omega⟩
  let c' : Fin k := ⟨c.val - a.val, by omega⟩
  have hb' : (finRotate k)^[a.val] b' = b := by
    rw [finRotate_iterate_apply]; ext; simp only [Fin.val_add, b']
    rw [Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Fin.le_def.mp hab.le), Nat.mod_eq_of_lt b.isLt]
  have hc' : (finRotate k)^[a.val] c' = c := by
    rw [finRotate_iterate_apply]; ext; simp only [Fin.val_add, c']
    rw [Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Fin.le_def.mp (hab.trans hbc).le),
      Nat.mod_eq_of_lt c.isLt]
  obtain ⟨m', rfl⟩ : ∃ m', k = m' + 3 := ⟨k - 3, (Nat.sub_add_cancel hP.three_le).symm⟩
  have hab_v : a.val < b.val := Fin.lt_def.mp hab
  have hbc_v : b.val < c.val := Fin.lt_def.mp hbc
  have hpos := hP'.areaForm_vsub_zero_pos (a := b') (b := c')
    (Nat.sub_pos_of_lt hab_v) (Fin.lt_def.mpr (by dsimp [b', c']; omega))
  rw [vsub_eq_sub, vsub_eq_sub, rotate_iterate_apply, rotate_iterate_apply, rotate_iterate_apply,
    hb', hc', show (0 : Fin (m' + 3)) = ⟨0, by omega⟩ from rfl, h0] at hpos
  exact hpos

private lemma unique_vertex_areaForm_edgeVec_neg {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o)
    (hopen : ∀ j : Fin m, ∃ k : Fin n, C k ∈ openSegment ℝ (Q j) (Q (finRotate m j)))
    (i : Fin n) {j₁ j₂ : Fin m}
    (h1 : o.areaForm (C.edgeVec i) (Q j₁ - C i) < 0)
    (h2 : o.areaForm (C.edgeVec i) (Q j₂ - C i) < 0) : j₁ = j₂ := by
  by_contra hne
  have hm3 : 3 ≤ m := hQ.isStrictlyPosConvex.three_le
  have : NeZero m := ⟨by omega⟩
  have hnot_consec : ∀ j : Fin m, o.areaForm (C.edgeVec i) (Q j - C i) < 0 →
      o.areaForm (C.edgeVec i) (Q (finRotate m j) - C i) < 0 → False := by
    intro j hj1 hj2
    obtain ⟨k, hk⟩ := hopen j
    rw [openSegment_eq_image] at hk
    obtain ⟨t, ⟨ht0, ht1⟩, htk⟩ := hk
    dsimp only at htk
    have hsub : C k - C i = (1 - t) • (Q j - C i) + t • (Q (finRotate m j) - C i) := by
      rw [← htk]; module
    have hk_neg : o.areaForm (C.edgeVec i) (C k - C i) < 0 := by
      rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
    have hk_nonneg : 0 ≤ o.areaForm (C.edgeVec i) (C k - C i) := by
      have hmem := mem_closedEdgeHalfPlane_iff.mp
        (hC.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i k)
      rwa [vsub_eq_sub] at hmem
    linarith
  let Q' := (Polygon.rotate^[j₁.val]) Q
  have hQ' : Q'.IsStrictlyPosConvex o :=
    isStrictlyPosConvex_rotate_iterate j₁.val hQ.isStrictlyPosConvex
  have hrot0 : (finRotate m)^[j₁.val] 0 = j₁ := finRotate_iterate_zero_eq j₁
  obtain ⟨b, hb⟩ := ((finRotate m).surjective.iterate j₁.val) j₂
  have hQ'0 : o.areaForm (C.edgeVec i) (Q' 0 - C i) < 0 := by
    dsimp [Q']; rwa [rotate_iterate_apply, hrot0]
  have hQ'b : o.areaForm (C.edgeVec i) (Q' b - C i) < 0 := by
    dsimp [Q']; rwa [rotate_iterate_apply, hb]
  have hQ'_consec : ∀ r : Fin m, o.areaForm (C.edgeVec i) (Q' r - C i) < 0 →
      o.areaForm (C.edgeVec i) (Q' (finRotate m r) - C i) < 0 → False := by
    intro r hr1 hr2
    dsimp [Q'] at hr1 hr2
    rw [rotate_iterate_apply] at hr1 hr2
    rw [finRotate_iterate_comm] at hr2
    exact hnot_consec _ hr1 hr2
  have hb_ne0 : b ≠ 0 := fun h ↦ hne (by rw [← hrot0, ← hb, h])
  have hb_pos : 0 < b.val := Nat.pos_of_ne_zero fun hv ↦ hb_ne0 (Fin.ext hv)
  have hb_ne1 : b.val ≠ 1 := fun hv ↦ by
    have h1r : finRotate m 0 = b := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp; omega), Fin.val_zero, zero_add, hv]
    exact hQ'_consec 0 hQ'0 (h1r ▸ hQ'b)
  have hb_ne_last : b.val ≠ m - 1 := fun hv ↦ by
    have hlast : finRotate m b = 0 := by
      ext; rw [Fin.coe_finRotate_eq_ite]; simp [show b.val + 1 = m by omega]
    exact hQ'_consec b hQ'b (hlast ▸ hQ'0)
  have hb_gt1 : 1 < b.val := by omega
  have hb_lt_last : b.val + 1 < m := by have := b.isLt; omega
  obtain ⟨c, hc_pos, hc_lt, hc_nn⟩ :
      ∃ c : Fin m, 0 < c.val ∧ c.val < b.val ∧ 0 ≤ o.areaForm (C.edgeVec i) (Q' c - C i) := by
    by_contra hno
    push Not at hno
    have h1_lt : o.areaForm (C.edgeVec i) (Q' ⟨1, by omega⟩ - C i) < 0 :=
      hno ⟨1, by omega⟩ Nat.zero_lt_one hb_gt1
    have h01 : finRotate m 0 = ⟨1, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp; omega), Fin.val_zero, zero_add]
    exact hQ'_consec 0 hQ'0 (h01 ▸ h1_lt)
  obtain ⟨d, hd_gt, hd_nn⟩ :
      ∃ d : Fin m, b.val < d.val ∧ 0 ≤ o.areaForm (C.edgeVec i) (Q' d - C i) := by
    by_contra hno
    push Not at hno
    have hb1_lt : o.areaForm (C.edgeVec i) (Q' ⟨b.val + 1, hb_lt_last⟩ - C i) < 0 :=
      hno ⟨b.val + 1, hb_lt_last⟩ (by simp)
    have hbr : finRotate m b = ⟨b.val + 1, hb_lt_last⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt hb_lt_last)
    exact hQ'_consec b hQ'b (hbr ▸ hb1_lt)
  have h0c : (0 : Fin m) < c := Fin.lt_def.mpr hc_pos
  have hcb : c < b := Fin.lt_def.mpr hc_lt
  have hbd : b < d := Fin.lt_def.mpr hd_gt
  have h0b : (0 : Fin m) < b := Fin.lt_def.mpr hb_pos
  have h_bc : o.areaForm (Q' b - Q' 0) (Q' c - Q' 0) < 0 := by
    rw [o.areaForm_swap]; exact neg_lt_zero.mpr (areaForm_sub_pos_of_lt hQ' h0c hcb)
  have h_bd : 0 < o.areaForm (Q' b - Q' 0) (Q' d - Q' 0) := areaForm_sub_pos_of_lt hQ' h0b hbd
  have h_dc_b : o.areaForm (Q' d - Q' c) (Q' b - Q' c) < 0 := by
    rw [o.areaForm_swap]; exact neg_lt_zero.mpr (areaForm_sub_pos_of_lt hQ' hcb hbd)
  have h_dc_0 : 0 < o.areaForm (Q' d - Q' c) (Q' 0 - Q' c) := by
    have hcd := areaForm_sub_pos_of_lt hQ' h0c (hcb.trans hbd)
    rwa [show Q' d - Q' c = (Q' d - Q' 0) - (Q' c - Q' 0) by abel,
      show Q' 0 - Q' c = -(Q' c - Q' 0) by abel, map_sub, LinearMap.sub_apply, map_neg,
      map_neg, o.areaForm_apply_self, neg_zero, sub_zero, o.areaForm_swap, neg_neg]
  let α : ℝ := o.areaForm (Q' b - Q' 0) (Q' c - Q' 0)
  let β : ℝ := o.areaForm (Q' b - Q' 0) (Q' d - Q' 0)
  have hba_pos : 0 < β - α := by dsimp [α, β]; linarith
  let s : ℝ := (-α) / (β - α)
  have hs0 : 0 < s := div_pos (neg_pos.mpr h_bc) hba_pos
  have hs1 : s < 1 := (div_lt_one hba_pos).mpr (by dsimp [α, β]; linarith)
  let z : E := (1 - s) • Q' c + s • Q' d
  have hz_nn : 0 ≤ o.areaForm (C.edgeVec i) (z - C i) := by
    rw [show z - C i = (1 - s) • (Q' c - C i) + s • (Q' d - C i) by dsimp [z]; module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  have hz_area0 : o.areaForm (Q' b - Q' 0) (z - Q' 0) = 0 := by
    rw [show z - Q' 0 = (1 - s) • (Q' c - Q' 0) + s • (Q' d - Q' 0) by dsimp [z]; module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change (1 - s) * α + s * β = 0
    dsimp [s]; field_simp [hba_pos.ne']; ring
  have hub_ne : Q' b - Q' 0 ≠ 0 := fun h ↦ by
    rw [h, map_zero, LinearMap.zero_apply] at h_bc; exact lt_irrefl 0 h_bc
  obtain ⟨t, ht_eq⟩ := exists_smul_of_areaForm_eq_zero hub_ne hz_area0
  have hz_eq_t : z = (1 - t) • Q' 0 + t • Q' b := by
    calc z = Q' 0 + (z - Q' 0) := by abel
      _ = Q' 0 + t • (Q' b - Q' 0) := by rw [ht_eq]
      _ = (1 - t) • Q' 0 + t • Q' b := by module
  have h_lin_t : (1 - t) * o.areaForm (Q' d - Q' c) (Q' 0 - Q' c) +
      t * o.areaForm (Q' d - Q' c) (Q' b - Q' c) = 0 := by
    have hz1 : o.areaForm (Q' d - Q' c) (z - Q' c) = 0 := by
      rw [show z - Q' c = s • (Q' d - Q' c) by dsimp [z]; module,
        map_smul, o.areaForm_apply_self, smul_zero]
    rw [show z - Q' c = (1 - t) • (Q' 0 - Q' c) + t • (Q' b - Q' c) by rw [hz_eq_t]; module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz1
    exact hz1
  have ht0 : 0 < t := by nlinarith
  have ht1 : t < 1 := by nlinarith
  have hz_neg : o.areaForm (C.edgeVec i) (z - C i) < 0 := by
    rw [show z - C i = (1 - t) • (Q' 0 - C i) + t • (Q' b - C i) by rw [hz_eq_t]; module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  linarith

private lemma not_areaForm_edgeVec_neg_of_vertex_eq {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o)
    (hopen : ∀ j : Fin m, ∃ k : Fin n, C k ∈ openSegment ℝ (Q j) (Q (finRotate m j)))
    {j : Fin m} {k : Fin n} (hj : Q j = C k) :
    ∀ j' : Fin m, 0 ≤ o.areaForm (C.edgeVec k) (Q j' - C k) := by
  have hn3 : 3 ≤ n := hC.three_le
  have hm3 : 3 ≤ m := hQ.isStrictlyPosConvex.three_le
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨r, hr_open⟩ := hopen j
  have hQ_half : ∀ u : Fin n, 0 ≤ o.areaForm (Q.edgeVec j) (C u - C k) := fun u ↦ by
    have := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hQ.isStrictlyPosConvex.isWeaklyPosConvex
        (hQ.vertex_mem_hull u)) j)
    rwa [vsub_eq_sub, hj] at this
  have hr_zero : o.areaForm (Q.edgeVec j) (C r - C k) = 0 := by
    have hseg := openSegment_subset_segment ℝ _ _ hr_open
    have := areaForm_edgeVec_eq_zero_of_mem_segment (o := o) Q j hseg
    rwa [hj] at this
  have hQj_ne : Q.edgeVec j ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hQ.isStrictlyPosConvex.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  have hr_ne_k : r ≠ k := by
    intro h
    rw [h, ← hj, openSegment_eq_image] at hr_open
    obtain ⟨t, ⟨ht0, _⟩, htk⟩ := hr_open
    dsimp only at htk
    have hsm : t • Q.edgeVec j = 0 := by
      rw [edgeVec_def, vsub_eq_sub, show t • (Q (finRotate m j) - Q j) =
        ((1 - t) • Q j + t • Q (finRotate m j)) - Q j by module, htk, sub_self]
    exact hQj_ne ((smul_eq_zero.mp hsm).resolve_left ht0.ne')
  have hr_eq : r = finRotate n k := by
    by_contra hne_next
    by_cases hne_prev : r = (finRotate n).symm k
    · rw [hne_prev, openSegment_eq_image] at hr_open
      obtain ⟨t, ⟨ht0, _⟩, htk⟩ := hr_open
      dsimp only at htk
      have hk_rot : finRotate n ((finRotate n).symm k) = k := (finRotate n).apply_symm_apply k
      have he_prev : C.edgeVec ((finRotate n).symm k) = (-t) • Q.edgeVec j := by
        rw [edgeVec_def, hk_rot, vsub_eq_sub, edgeVec_def, vsub_eq_sub, ← htk, hj]
        module
      have hQj_eq : Q.edgeVec j = (-t⁻¹) • C.edgeVec ((finRotate n).symm k) := by
        rw [he_prev, smul_smul, neg_mul_neg, inv_mul_cancel₀ ht0.ne', one_smul]
      let u : Fin n := finRotate n k
      have hu_ne1 : u ≠ (finRotate n).symm k := finRotate_ne_symm_of_three_le hn3 k
      have hu_ne2 : u ≠ finRotate n ((finRotate n).symm k) := by
        rw [hk_rot]; exact finRotate_ne_self_of_three_le hn3 k
      have hu_pos : 0 < o.areaForm (C.edgeVec ((finRotate n).symm k)) (C u - C k) := by
        have hmem := mem_openEdgeHalfPlane_iff.mp
          (hC.vertex_mem_openEdgeHalfPlane ((finRotate n).symm k) u hu_ne1 hu_ne2)
        rw [vsub_eq_sub, show C u - C ((finRotate n).symm k) =
          (C u - C k) + C.edgeVec ((finRotate n).symm k) by
            rw [edgeVec_def, hk_rot, vsub_eq_sub]; abel,
          map_add, o.areaForm_apply_self, add_zero] at hmem
        exact hmem
      have hu_neg : o.areaForm (Q.edgeVec j) (C u - C k) < 0 := by
        rw [hQj_eq, map_smul, LinearMap.smul_apply, smul_eq_mul]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr ht0)) hu_pos
      linarith [hQ_half u]
    · have hCrk_ne : C r - C k ≠ 0 := sub_ne_zero.mpr fun h ↦ hr_ne_k (hC.injective h)
      have hzero' : o.areaForm (C r - C k) (Q.edgeVec j) = 0 := by
        rw [o.areaForm_swap, hr_zero, neg_zero]
      obtain ⟨c, hc_eq⟩ := exists_smul_of_areaForm_eq_zero hCrk_ne hzero'
      have hc_ne : c ≠ 0 := fun hc0 ↦ hQj_ne (by rw [hc_eq, hc0, zero_smul])
      let C' := (Polygon.rotate^[k.val]) C
      have hC' : C'.IsStrictlyPosConvex o := isStrictlyPosConvex_rotate_iterate k.val hC
      have hrot0 : (finRotate n)^[k.val] 0 = k := finRotate_iterate_zero_eq k
      obtain ⟨r', hr'⟩ := ((finRotate n).surjective.iterate k.val) r
      have hr'_ne0 : r'.val ≠ 0 := fun hv ↦ hr_ne_k (by
        rw [← hr', show r' = 0 from Fin.ext hv, hrot0])
      have hr'_ne1 : r'.val ≠ 1 := fun hv ↦ hne_next <| by
        have h1 : finRotate n 0 = ⟨1, by omega⟩ :=
          Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
        have heq := congrArg ((finRotate n)^[k.val])
          (show r' = finRotate n 0 by rw [h1]; exact Fin.ext hv)
        rw [hr', finRotate_iterate_comm, hrot0] at heq
        exact heq
      have hr'_ne_last : r'.val ≠ n - 1 := fun hv ↦ hne_prev <| by
        have hlast : finRotate n ⟨n - 1, by omega⟩ = 0 := by
          ext; rw [Fin.coe_finRotate_eq_ite]; simp [show n - 1 + 1 = n by omega]
        have heq := congrArg ((finRotate n)^[k.val])
          ((congrArg (finRotate n) (show r' = ⟨n - 1, by omega⟩ from Fin.ext hv)).trans hlast)
        rw [finRotate_iterate_comm, hr', hrot0] at heq
        exact (finRotate n).eq_symm_apply.mpr heq
      have hr'_gt1 : 1 < r'.val := by omega
      have hr'_lt : r'.val < n - 1 := by have := r'.isLt; omega
      let r₁' : Fin n := ⟨n - 1, by omega⟩
      let r₂' : Fin n := ⟨1, by omega⟩
      have ha1 : 0 < o.areaForm (C r - C k) (C ((finRotate n)^[k.val] r₁') - C k) := by
        have h := areaForm_sub_pos_of_lt hC' (a := (0 : Fin n)) (b := r') (c := r₁')
          (Fin.lt_def.mpr (by rw [Fin.val_zero]; exact Nat.pos_of_ne_zero hr'_ne0))
          (Fin.lt_def.mpr hr'_lt)
        rwa [rotate_iterate_apply, rotate_iterate_apply, rotate_iterate_apply, hrot0, hr'] at h
      have ha2 : o.areaForm (C r - C k) (C ((finRotate n)^[k.val] r₂') - C k) < 0 := by
        have h := areaForm_sub_pos_of_lt hC' (a := (0 : Fin n)) (b := r₂') (c := r')
          (Fin.lt_def.mpr (by rw [Fin.val_zero]; exact Nat.zero_lt_one))
          (Fin.lt_def.mpr hr'_gt1)
        rw [rotate_iterate_apply, rotate_iterate_apply, rotate_iterate_apply, hrot0, hr'] at h
        rw [o.areaForm_swap]; exact neg_lt_zero.mpr h
      have h1 := hQ_half ((finRotate n)^[k.val] r₁')
      have h2 := hQ_half ((finRotate n)^[k.val] r₂')
      rw [hc_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos <;> nlinarith
  rw [hr_eq, openSegment_eq_image] at hr_open
  obtain ⟨t, ⟨ht0, _⟩, htk⟩ := hr_open
  dsimp only at htk
  have hCk_eq : C.edgeVec k = t • Q.edgeVec j := by
    rw [edgeVec_def, vsub_eq_sub, edgeVec_def, vsub_eq_sub, ← htk, hj]
    module
  have hQj_eq : Q.edgeVec j = t⁻¹ • C.edgeVec k := by
    rw [hCk_eq, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  intro j'
  have hj'_half : 0 ≤ o.areaForm (Q.edgeVec j) (Q j' - C k) := by
    have := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hQ.isStrictlyPosConvex.isWeaklyPosConvex
        (Q.apply_mem_hull ℝ j')) j)
    rwa [vsub_eq_sub, hj] at this
  rw [hQj_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at hj'_half
  exact nonneg_of_mul_nonneg_right hj'_half (inv_pos.mpr ht0)

/-- If `Q` is circumscribed about `C` (`hC`, `hAng`) and every side of `Q` contains at least one
vertex of `C` in its open segment, then `Q.hull ℝ = convexHull ℝ (Set.range q)` for some choice of
points `q i ∈ convexHull ℝ ({C i, C (finRotate n i), starApex o C i} : Set E)`
(Subsection ``, line 449). -/
theorem IsCircumscribedAbout.exists_starCap_points_eq_hull {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    (hopen : ∀ j : Fin m, ∃ k : Fin n, C k ∈ openSegment ℝ (Q j) (Q (finRotate m j))) :
    ∃ q : Fin n → E,
      (∀ i : Fin n, q i ∈ convexHull ℝ ({C i, C (finRotate n i), starApex o C i} : Set E)) ∧
      Q.hull ℝ = convexHull ℝ (Set.range q) := by
  classical
  let q : Fin n → E := fun i ↦
    if h : ∃ j : Fin m, o.areaForm (C.edgeVec i) (Q j - C i) < 0 then Q h.choose else C i
  refine ⟨q, fun i ↦ ?_, le_antisymm ?_ ?_⟩
  · dsimp [q]
    split_ifs with h
    · exact hQ.mem_starCap_of_areaForm_edgeVec_neg hC hAng (Q.apply_mem_hull ℝ h.choose)
        h.choose_spec
    · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  · rw [Q.hull_def (R := ℝ)]
    refine convexHull_min (fun x hx ↦ subset_convexHull ℝ (Set.range q) ?_) (convex_convexHull ℝ _)
    obtain ⟨j, rfl⟩ := hx
    by_cases hCv : Q j ∈ C.vertexSet
    · obtain ⟨k, hk⟩ := hCv
      have hno : ¬ ∃ j' : Fin m, o.areaForm (C.edgeVec k) (Q j' - C k) < 0 := by
        rintro ⟨j', hj'⟩
        linarith [not_areaForm_edgeVec_neg_of_vertex_eq hQ hC hopen hk.symm j']
      refine ⟨k, ?_⟩
      dsimp [q]; split_ifs; exact hk
    · have hnotC : Q j ∉ C.hull ℝ := fun hCmem ↦ by
        have hext : Q j ∈ (Q.hull ℝ).extremePoints ℝ :=
          hQ.isStrictlyPosConvex.extremePoints_hull ▸ Q.apply_mem_vertexSet j
        have hextC : Q j ∈ (C.hull ℝ).extremePoints ℝ :=
          ⟨hCmem, fun x hx y hy hseg ↦
            hext.2 (hQ.hull_subset_hull hx) (hQ.hull_subset_hull hy) hseg⟩
        rw [hC.extremePoints_hull] at hextC
        exact hCv hextC
      rw [hC.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter] at hnotC
      push Not at hnotC
      obtain ⟨i, hi⟩ := hnotC
      rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hi
      refine ⟨i, ?_⟩
      dsimp [q]; split_ifs with h
      · exact congrArg Q (unique_vertex_areaForm_edgeVec_neg hQ hC hopen i h.choose_spec
          (lt_of_not_ge hi))
      · exact (h ⟨j, lt_of_not_ge hi⟩).elim
  · refine convexHull_min (fun x hx ↦ ?_) (convex_convexHull ℝ _)
    obtain ⟨i, rfl⟩ := hx
    dsimp [q]
    split_ifs with h
    · exact Q.apply_mem_hull ℝ h.choose
    · exact hQ.vertex_mem_hull i

/-- **Star-cap convex-hull representation of a maximum-diameter circumscribed polygon**
(Subsection ``, line 449): there exist `m ≤ n`, a maximum-diameter
circumscribed polygon `Q : Polygon E m`, and points `q i ∈ convexHull ℝ {C i, C (finRotate n i),
starApex o C i}` (`i : Fin n`) such that `Q.hull ℝ = convexHull ℝ (Set.range q)`. -/
theorem exists_isMaxDiameterCircumscribed_eq_convexHull_starCap
    {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    ∃ (m : ℕ) (Q : Polygon E m) (q : Fin n → E),
      m ≤ n ∧ IsMaxDiameterCircumscribed o Q C ∧
      (∀ i : Fin n, q i ∈ convexHull ℝ ({C i, C (finRotate n i), starApex o C i} : Set E)) ∧
      Q.hull ℝ = convexHull ℝ (Set.range q) := by
  obtain ⟨_, Q₀, -, hQ₀_max⟩ := exists_isMaxDiameterCircumscribed_le hC hAng
  have hQ₀ := (isMaxDiameterCircumscribed_def o Q₀ C).mp hQ₀_max
  obtain ⟨m, Q, hm_le, hQ_circ, _, _, hdiam_le, hopen⟩ :=
    exists_circumscribed_sides_contain_vertex hC hAng hQ₀.1
  have hQ_max : IsMaxDiameterCircumscribed o Q C :=
    (isMaxDiameterCircumscribed_def o Q C).mpr
      ⟨hQ_circ, fun m' Q' hQ' ↦ (hQ₀.2 m' Q' hQ').trans hdiam_le⟩
  obtain ⟨q, hq_mem, hq_hull⟩ := hQ_circ.exists_starCap_points_eq_hull hC hAng hopen
  exact ⟨m, Q, q, hm_le, hQ_max, hq_mem, hq_hull⟩

end CircumscribedCompleteness

end Papers.arxiv_2101_03061

