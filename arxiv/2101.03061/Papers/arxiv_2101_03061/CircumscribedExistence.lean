module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.CircumscribedPerimeter

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Papers.arxiv_2101_03061.CircumscribedStar

/-!
# Existence and Side-Count Reduction for Extremal Circumscribed Polygons

Formalization of the remaining Section 4 existence and side-reduction results of Csenge Lili
Ködmön and Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon"
(`arXiv:2101.03061v3`):

* Deleting sides not containing a vertex of `C` in their open segment enlarges the convex hull,
  increases perimeter, does not decrease diameter, and reduces any circumscribed polygon to one
  with `m' ≤ n` sides (`exists_circumscribed_sides_contain_vertex`).
* By compactness in `starHull o C` and vertex-reduction of cyclically weakly convex limits, both
  `maxCircumscribedPerimeter o C` (`P(C)`) and `maxCircumscribedDiameter o C` are attained by
  strictly positively convex circumscribed polygons with at most `n` vertices
  (`exists_isMaxPerimeterCircumscribed`, `exists_isMaxDiameterCircumscribed_le`).

## Main declarations

* `exists_circumscribed_sides_contain_vertex`: side-deletion reduction to `m' ≤ n` sides with
  hull containment, perimeter and diameter monotonicity, and an interior contact vertex on every
  side (line 404).
* `exists_isMaxPerimeterCircumscribed`,
  `IsMaxPerimeterCircumscribed.perimeter_eq_maxCircumscribedPerimeter`: attainment of `P(C)` by a
  convex circumscribed polygon with `m ≤ n` vertices (line 408).
* `exists_isMaxDiameterCircumscribed_le`,
  `IsMaxDiameterCircumscribed.diam_eq_maxCircumscribedDiameter`: attainment of the maximum
  circumscribed diameter by a convex circumscribed polygon with `m ≤ n` vertices (line 404).

## Source correspondence

* `arxiv_re_revised.tex` (``, lines 404, 408):
  - Side-deletion reduction and `m ≤ n` attainment for maximal diameter (line 404):
    `exists_circumscribed_sides_contain_vertex`, `exists_isMaxDiameterCircumscribed_le`.
  - Existence and attainment of `P(C)` (line 408): `exists_isMaxPerimeterCircumscribed`,
    `IsMaxPerimeterCircumscribed.perimeter_eq_maxCircumscribedPerimeter`.

## Formalization notes

None.
-/

public section

open Module Set Polygon Filter Topology
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-! ### Section 1: Planar Linear Algebra, Segment, and Rotation Helpers -/

section Helpers

private lemma areaForm_eq_inner_rightAngleRotation (o : Orientation ℝ E (Fin 2)) (x y : E) :
    o.areaForm x y = ⟪o.rightAngleRotation x, y⟫ := by
  have h := o.areaForm_rightAngleRotation_left (-o.rightAngleRotation x) y
  rw [map_neg, o.rightAngleRotation_rightAngleRotation, neg_neg, inner_neg_left, neg_neg] at h
  exact h

private lemma areaForm_orthogonal_decomp_unit {o : Orientation ℝ E (Fin 2)} {u : E} (hu : ‖u‖ = 1)
    (a b : E) :
    o.areaForm a b = ⟪u, a⟫ * o.areaForm u b - o.areaForm u a * ⟪u, b⟫ := by
  let w := o.rightAngleRotation u
  have huw : o.areaForm u w = 1 := by
    rw [o.areaForm_rightAngleRotation_right, inner_self_eq_norm_sq_to_K, hu]; norm_num
  have hwu : o.areaForm w u = -1 := by rw [o.areaForm_swap, huw]
  conv_lhs => rw [decomp_unit_rightAngleRotation (o := o) hu a,
    decomp_unit_rightAngleRotation (o := o) hu b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, o.areaForm_apply_self,
    smul_eq_mul, w, huw, hwu]
  ring

private lemma areaForm_cramer {o : Orientation ℝ E (Fin 2)} {u v : E}
    (h : o.areaForm u v ≠ 0) (z : E) :
    z = (o.areaForm z v / o.areaForm u v) • u + (o.areaForm u z / o.areaForm u v) • v := by
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    (o.areaForm_ne_zero_iff_linearIndependent.mp h).span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have hz : z ∈ Submodule.span ℝ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  obtain ⟨c, hc⟩ := hz
  rw [Fin.sum_univ_two] at hc
  have hcomb : z = c 0 • u + c 1 • v := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
  have hc0 : c 0 = o.areaForm z v / o.areaForm u v := by
    have ha := congrArg (fun x ↦ o.areaForm x v) hcomb
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      o.areaForm_apply_self, smul_eq_mul, mul_zero, add_zero] at ha
    exact eq_div_of_mul_eq h ha.symm
  have hc1 : c 1 = o.areaForm u z / o.areaForm u v := by
    have ha := congrArg (o.areaForm u) hcomb
    simp only [map_add, map_smul, o.areaForm_apply_self, smul_eq_mul, mul_zero, zero_add] at ha
    exact eq_div_of_mul_eq h ha.symm
  rwa [hc0, hc1] at hcomb

private lemma exists_smul_of_areaForm_eq_zero {o : Orientation ℝ E (Fin 2)} {u v : E}
    (hu : u ≠ 0) (h0 : o.areaForm u v = 0) : ∃ c : ℝ, v = c • u := by
  let u₁ := ‖u‖⁻¹ • u
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hdec := decomp_unit_rightAngleRotation (o := o) hu₁ v
  have ha0 : o.areaForm u₁ v = 0 := by
    dsimp [u₁]; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]
  rw [ha0, zero_smul, add_zero] at hdec
  exact ⟨⟪u₁, v⟫ * ‖u‖⁻¹, by conv_lhs => rw [hdec]; dsimp [u₁]; rw [smul_smul]⟩

private lemma areaForm_cyclic (o : Orientation ℝ E (Fin 2)) (x y z : E) :
    o.areaForm (y - x) (z - x) = o.areaForm (z - y) (x - y) := by
  rw [show y - x = -(x - y) by abel, show z - x = (z - y) - (x - y) by abel,
    map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero, o.areaForm_swap,
    neg_neg]

omit [Fact (finrank ℝ E = 2)] in
private lemma mem_segment_of_sub_eq_pos_smul {a x b : E} {t : ℝ} (ht : 0 < t)
    (h : b - x = t • (x - a)) : x ∈ segment ℝ a b := by
  rw [segment_eq_image]
  refine ⟨1 / (1 + t), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  dsimp only; rw [eq_add_of_sub_eq' h]
  have h1t : 1 + t ≠ 0 := by linarith
  calc (1 - 1 / (1 + t)) • a + (1 / (1 + t)) • (x + t • (x - a))
      = (1 - 1 / (1 + t) - t / (1 + t)) • a + ((1 + t) / (1 + t)) • x := by module
    _ = x := by
          have hc : 1 - 1 / (1 + t) - t / (1 + t) = 0 := by field_simp [h1t]; ring
          rw [hc, div_self h1t, zero_smul, one_smul, zero_add]

omit [Fact (finrank ℝ E = 2)] in
private lemma dist_add_dist_of_sub_eq_pos_smul {a x b : E} {t : ℝ} (ht : 0 < t)
    (h : b - x = t • (x - a)) : dist a x + dist x b = dist a b := by
  rw [dist_eq_norm_sub', dist_eq_norm_sub', dist_eq_norm_sub',
    show b - a = (1 + t) • (x - a) by rw [show b - a = (x - a) + (b - x) by abel, h]; module,
    h, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
    abs_of_pos (by linarith : 0 < 1 + t)]
  ring

omit [Fact (finrank ℝ E = 2)] in
private lemma convex_triple_mem {s : Set E} (hs : Convex ℝ s) {a b c : E}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) {l1 l2 l3 : ℝ}
    (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3) (hsum : l1 + l2 + l3 = 1) :
    l1 • a + l2 • b + l3 • c ∈ s := by
  by_cases h12 : l1 + l2 = 0
  · simpa [show l1 = 0 by linarith, show l2 = 0 by linarith, show l3 = 1 by linarith] using hc
  · have h12_pos : 0 < l1 + l2 := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    let y := (l1 / (l1 + l2)) • a + (l2 / (l1 + l2)) • b
    have hy : y ∈ s := hs ha hb (div_nonneg h1 h12_pos.le) (div_nonneg h2 h12_pos.le)
      (by field_simp [h12])
    rw [show l1 • a + l2 • b + l3 • c = (l1 + l2) • y + l3 • c by
      dsimp [y]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]]
    exact hs hy hc h12_pos.le h3 hsum

private lemma finRotate_iterate_comm {m : ℕ} (t : ℕ) (r : Fin m) :
    (finRotate m)^[t] (finRotate m r) = finRotate m ((finRotate m)^[t] r) := by
  rw [← Function.iterate_succ_apply (finRotate m), Function.iterate_succ_apply' (finRotate m)]

private lemma finRotate_symm_iterate_comm {m : ℕ} (t : ℕ) (r : Fin m) :
    (finRotate m)^[t] ((finRotate m).symm r) = (finRotate m).symm ((finRotate m)^[t] r) := by
  apply (finRotate m).injective
  rw [Equiv.apply_symm_apply, ← finRotate_iterate_comm, Equiv.apply_symm_apply]

private lemma finRotate_iterate_zero_eq {m : ℕ} [NeZero m] (k : Fin m) :
    (finRotate m)^[k.val] 0 = k := by
  rw [finRotate_iterate_apply, zero_add]; ext; simp [Nat.mod_eq_of_lt k.isLt]

omit [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma rotate_iterate_edgeVec {m : ℕ} (t : ℕ) (P : Polygon E m) (r : Fin m) :
    ((Polygon.rotate^[t]) P).edgeVec r = P.edgeVec ((finRotate m)^[t] r) := by
  induction t generalizing P r with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', edgeVec_rotate, ih, ← Function.iterate_succ_apply]

private lemma rotate_iterate_starApex (o : Orientation ℝ E (Fin 2)) {m : ℕ} (t : ℕ)
    (P : Polygon E m) (r : Fin m) :
    starApex o ((Polygon.rotate^[t]) P) r = starApex o P ((finRotate m)^[t] r) := by
  induction t generalizing P r with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', starApex_rotate, ih, ← Function.iterate_succ_apply]

omit [Fact (finrank ℝ E = 2)] in
private lemma rotate_iterate_hull {m : ℕ} (t : ℕ) (P : Polygon E m) :
    ((Polygon.rotate^[t]) P).hull ℝ = P.hull ℝ := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', hull_rotate, ih]

omit [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma rotate_iterate_perimeter {m : ℕ} (t : ℕ) (P : Polygon E m) :
    ((Polygon.rotate^[t]) P).perimeter = P.perimeter := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', perimeter_rotate, ih]

private lemma rotate_iterate_isCircumscribedAbout_iff {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    (t : ℕ) (P : Polygon E m) (C : Polygon E n) :
    IsCircumscribedAbout o ((Polygon.rotate^[t]) P) C ↔ IsCircumscribedAbout o P C := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', isCircumscribedAbout_rotate_iff, ih]

private lemma finRotate_succ_eq {m₀ : ℕ} (k : Fin (m₀ + 3)) (hk : k ≠ Fin.last (m₀ + 2)) :
    (finRotate (m₀ + 3) k).succ = finRotate (m₀ + 4) k.succ := by
  have hk_lt : k.val + 1 < m₀ + 3 := by
    have := k.isLt; have : k.val ≠ m₀ + 2 := fun h ↦ hk (Fin.ext h); omega
  ext; rw [Fin.val_succ, Fin.coe_finRotate_of_add_one_lt hk_lt,
    Fin.coe_finRotate_of_add_one_lt (show k.succ.val + 1 < m₀ + 4 by simp; omega), Fin.val_succ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma range_rotate_iterate {m : ℕ} (t : ℕ) (q : Fin m → E) :
    range (fun r : Fin m ↦ q ((finRotate m)^[t] r)) = range q := by
  ext x; simp only [mem_range]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨_, hr⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨r', hr'⟩ := ((finRotate m).surjective.iterate t) r; exact ⟨r', by rwa [hr']⟩

omit [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma sum_dist_rotate_iterate {m : ℕ} (t : ℕ) (q : Fin m → E) :
    ∑ r : Fin m, dist (q ((finRotate m)^[t] r)) (q ((finRotate m)^[t] (finRotate m r))) =
      ∑ r : Fin m, dist (q r) (q (finRotate m r)) := by
  simpa only [finRotate_iterate_comm, Equiv.Perm.coe_pow] using
    Equiv.sum_comp ((finRotate m) ^ t) (fun r ↦ dist (q r) (q (finRotate m r)))

end Helpers

/-! ### Section 2: Side-Deletion Reduction to `≤ n` Sides -/

section SideDeletion

private lemma vertex_cone_decomp' {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) (k r : Fin m) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      P r - P k = c₁ • (P ((finRotate m).symm k) - P k) + c₂ • (P (finRotate m k) - P k) := by
  let p := (finRotate m).symm k; let q := finRotate m k
  have hpk : finRotate m p = k := (finRotate m).apply_symm_apply k
  have ha := areaForm_edgeVec_prev_self_pos hP k
  have he₁ : P p - P k = -P.edgeVec p := by rw [edgeVec_def, hpk, vsub_eq_sub]; abel
  have he₂ : P q - P k = P.edgeVec k := by rw [edgeVec_def, vsub_eq_sub]
  have ha12 : o.areaForm (P p - P k) (P q - P k) = -o.areaForm (P.edgeVec p) (P.edgeVec k) := by
    rw [he₁, he₂, map_neg, LinearMap.neg_apply]
  have hcomb := areaForm_cramer (o := o) (u := P p - P k) (v := P q - P k)
    (by rw [ha12]; exact neg_ne_zero.mpr ha.ne') (P r - P k)
  have hge : ∀ j, 0 ≤ o.areaForm (P.edgeVec j) (P r - P j) := fun j ↦ by
    have := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hP.isWeaklyPosConvex (P.apply_mem_hull ℝ r)) j)
    rwa [vsub_eq_sub] at this
  refine ⟨_, _, ?_, ?_, hcomb⟩
  · rw [ha12, he₂, o.areaForm_swap (P r - P k), neg_div_neg_eq]; exact div_nonneg (hge k) ha.le
  · rw [ha12, he₁, map_neg, LinearMap.neg_apply, neg_div_neg_eq,
      show o.areaForm (P.edgeVec p) (P r - P k) = o.areaForm (P.edgeVec p) (P r - P p) by
        rw [show P r - P p = (P r - P k) + P.edgeVec p by rw [edgeVec_def, hpk, vsub_eq_sub]; abel,
          map_add, o.areaForm_apply_self, add_zero]]
    exact div_nonneg (hge p) ha.le

private lemma inner_local_max_is_global' {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) (u : E) (k : Fin m)
    (hl : ⟪u, P ((finRotate m).symm k)⟫ ≤ ⟪u, P k⟫)
    (hr : ⟪u, P (finRotate m k)⟫ ≤ ⟪u, P k⟫) (r : Fin m) : ⟪u, P r⟫ ≤ ⟪u, P k⟫ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcomb⟩ := vertex_cone_decomp' hP k r
  have hdiff : ⟪u, P r⟫ - ⟪u, P k⟫ =
      c₁ * (⟪u, P ((finRotate m).symm k)⟫ - ⟪u, P k⟫) +
        c₂ * (⟪u, P (finRotate m k)⟫ - ⟪u, P k⟫) := by
    rw [← inner_sub_right, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_right, inner_sub_right]
  nlinarith

private lemma inner_local_min_is_global' {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) (u : E) (k : Fin m)
    (hl : ⟪u, P k⟫ ≤ ⟪u, P ((finRotate m).symm k)⟫)
    (hr : ⟪u, P k⟫ ≤ ⟪u, P (finRotate m k)⟫) (r : Fin m) : ⟪u, P k⟫ ≤ ⟪u, P r⟫ := by
  have h := inner_local_max_is_global' hP (-u) k
    (by simpa [inner_neg_left] using hl) (by simpa [inner_neg_left] using hr) r
  simpa [inner_neg_left] using h

private lemma exists_other_edge_mem_segment_of_no_openSegment {o : Orientation ℝ E (Fin 2)}
    {m n : ℕ} {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C) (j₀ : Fin m)
    (hno : ∀ k : Fin n, C k ∉ openSegment ℝ (Q j₀) (Q (finRotate m j₀))) (k : Fin n) :
    ∃ j : Fin m, j ≠ j₀ ∧ C k ∈ segment ℝ (Q j) (Q (finRotate m j)) := by
  have hm3 : 3 ≤ m := hQ.isStrictlyPosConvex.three_le
  have hbd := hQ.vertex_mem_boundary k
  rw [Polygon.boundary, mem_iUnion] at hbd
  obtain ⟨j, hj⟩ := hbd
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hj
  by_cases hjj : j = j₀
  · subst hjj
    by_cases hk0 : C k = Q j
    · refine ⟨(finRotate m).symm j, finRotate_symm_ne_self_of_three_le hm3 j, ?_⟩
      rw [(finRotate m).apply_symm_apply, hk0]; exact right_mem_segment ℝ _ _
    · by_cases hk1 : C k = Q (finRotate m j)
      · refine ⟨finRotate m j, finRotate_ne_self_of_three_le hm3 j, ?_⟩
        rw [hk1]; exact left_mem_segment ℝ _ _
      · exfalso; apply hno k; rw [openSegment_eq_image]; rw [segment_eq_image] at hj
        obtain ⟨t, ⟨ht0, ht1⟩, htk⟩ := hj
        have ht_ne0 : t ≠ 0 := by rintro rfl; apply hk0; rw [← htk]; module
        have ht_ne1 : t ≠ 1 := by rintro rfl; apply hk1; rw [← htk]; module
        exact ⟨t, ⟨lt_of_le_of_ne ht0 ht_ne0.symm, lt_of_le_of_ne ht1 ht_ne1⟩, htk⟩
  · exact ⟨j, hjj, hj⟩

private lemma iInter_closedEdgeHalfPlane_erase_subset_starHull {o : Orientation ℝ E (Fin 2)}
    {m n : ℕ} {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hAng : HasConsecAngleSumGtPi C) (hQ : IsCircumscribedAbout o Q C) (j₀ : Fin m)
    (hno : ∀ k : Fin n, C k ∉ openSegment ℝ (Q j₀) (Q (finRotate m j₀))) :
    (⋂ j ∈ (Finset.univ.erase j₀), Q.closedEdgeHalfPlane o j) ⊆ starHull o C := by
  intro x hx
  have hK_mem : ∀ j : Fin m, j ≠ j₀ → x ∈ Q.closedEdgeHalfPlane o j := fun j hj ↦
    mem_iInter.mp (mem_iInter.mp hx j) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hnot_consec : ∀ i : Fin n, o.areaForm (C.edgeVec i) (x - C i) < 0 →
      o.areaForm (C.edgeVec (finRotate n i)) (x - C (finRotate n i)) < 0 → False := by
    intro i hi hq_neg
    let q := finRotate n i; let r := finRotate n q
    have ha_iq : 0 < o.areaForm (C.edgeVec i) (C.edgeVec q) := areaForm_edgeVec_self_next_pos hC i
    obtain ⟨j, hj_ne, hj_seg⟩ := exists_other_edge_mem_segment_of_no_openSegment hQ j₀ hno q
    have hCj := areaForm_edgeVec_eq_zero_of_mem_segment (o := o) Q j hj_seg
    have hhalf : ∀ y : E, y ∈ Q.closedEdgeHalfPlane o j →
        0 ≤ o.areaForm (Q.edgeVec j) (y - C q) := fun y hy ↦ by
      have hyj := mem_closedEdgeHalfPlane_iff.mp hy
      rwa [vsub_eq_sub, show y - Q j = (y - C q) + (C q - Q j) by abel, map_add, hCj, add_zero]
        at hyj
    have hCi := hhalf (C i) (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane
      hQ.isStrictlyPosConvex.isWeaklyPosConvex (hQ.vertex_mem_hull i)) j)
    have hCr := hhalf (C r) (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane
      hQ.isStrictlyPosConvex.isWeaklyPosConvex (hQ.vertex_mem_hull r)) j)
    have hxQ := hhalf x (hK_mem j hj_ne)
    let u := C i - C q; let v := C r - C q
    have hu : u = -C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]; dsimp [u]; abel
    have hv : v = C.edgeVec q := by rw [edgeVec_def, vsub_eq_sub]
    have huv : o.areaForm u v = -o.areaForm (C.edgeVec i) (C.edgeVec q) := by
      rw [hu, hv, map_neg, LinearMap.neg_apply]
    have huv_ne : o.areaForm u v ≠ 0 := by rw [huv]; exact neg_ne_zero.mpr ha_iq.ne'
    have ha_neg : o.areaForm (x - C q) v / o.areaForm u v < 0 := by
      rw [huv, hv, o.areaForm_swap (x - C q), neg_div_neg_eq]
      exact div_neg_of_neg_of_pos hq_neg ha_iq
    have hb_neg : o.areaForm u (x - C q) / o.areaForm u v < 0 := by
      have hx_i : o.areaForm (C.edgeVec i) (x - C q) = o.areaForm (C.edgeVec i) (x - C i) := by
        rw [show x - C i = (x - C q) + C.edgeVec i by rw [edgeVec_def, vsub_eq_sub]; abel,
          map_add, o.areaForm_apply_self, add_zero]
      rw [huv, hu, map_neg, LinearMap.neg_apply, hx_i, neg_div_neg_eq]
      exact div_neg_of_neg_of_pos hi ha_iq
    have happ_j := congrArg (o.areaForm (Q.edgeVec j)) (areaForm_cramer (o := o) huv_ne (x - C q))
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at happ_j; rw [happ_j] at hxQ
    have hju0 : o.areaForm (Q.edgeVec j) u = 0 := by nlinarith
    have hjv0 : o.areaForm (Q.edgeVec j) v = 0 := by nlinarith
    have hQj_ne : Q.edgeVec j ≠ 0 := by
      rw [edgeVec_def]
      exact vsub_ne_zero.mpr (hQ.isStrictlyPosConvex.isWeaklyPosConvex.hasNondegenerateEdges j).symm
    have hj_perp := congrArg (o.areaForm (Q.edgeVec j))
      (areaForm_cramer (o := o) huv_ne (o.rightAngleRotation (Q.edgeVec j)))
    rw [map_add, map_smul, map_smul, hju0, hjv0, smul_zero, smul_zero, add_zero,
      o.areaForm_rightAngleRotation_right, inner_self_eq_norm_sq_to_K] at hj_perp
    exact hQj_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast hj_perp)))
  by_cases hxC : x ∈ C.hull ℝ
  · exact Papers.arxiv_2101_03061.hull_subset_starHull o C hxC
  · rw [hC.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter] at hxC; push Not at hxC
    obtain ⟨i, hi⟩ := hxC; rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hi
    have hi_lt : o.areaForm (C.edgeVec i) (x - C i) < 0 := lt_of_not_ge hi
    let p := (finRotate n).symm i; let q := finRotate n i; let a := starApex o C i
    have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
    have ha_neg := areaForm_edgeVec_starApex_neg hC hAng i
    have hxp : 0 ≤ o.areaForm (C.edgeVec p) (x - C p) :=
      not_lt.mp fun hneg ↦ hnot_consec p hneg (hpi.symm ▸ hi_lt)
    have hxq : 0 ≤ o.areaForm (C.edgeVec q) (x - C q) :=
      not_lt.mp fun hneg ↦ hnot_consec i hi_lt hneg
    let u := C q - C i; let v := a - C i
    have hu_eq : u = C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]
    have hcomb := areaForm_cramer (o := o) (u := u) (v := v)
      (by rw [hu_eq]; exact ha_neg.ne) (x - C i)
    let l2 := o.areaForm (x - C i) v / o.areaForm u v
    let l3 := o.areaForm u (x - C i) / o.areaForm u v
    let l1 := 1 - l2 - l3
    have hl3 : 0 ≤ l3 := by dsimp [l3]; rw [hu_eq]; exact div_nonneg_of_nonpos hi_lt.le ha_neg.le
    have hl2 : 0 ≤ l2 := by
      have ha_p : o.areaForm (C.edgeVec p) v = 0 := by
        rw [show v = (a - C p) - C.edgeVec p by simp only [v, edgeVec_def, hpi, vsub_eq_sub]; abel,
          map_sub, o.areaForm_apply_self, sub_zero]; exact starApex_mem_line_prev o C i
      rw [show x - C p = (x - C i) + C.edgeVec p by rw [edgeVec_def, hpi, vsub_eq_sub]; abel,
        hcomb, map_add, map_add, map_smul, map_smul, o.areaForm_apply_self, add_zero, ha_p,
        smul_zero, add_zero, smul_eq_mul, hu_eq] at hxp
      exact nonneg_of_mul_nonneg_left hxp (areaForm_edgeVec_prev_self_pos hC i)
    have hl1 : 0 ≤ l1 := by
      have hx_q2 : x - C q = l1 • (C i - C q) + l3 • (a - C q) := by
        calc x - C q = (x - C i) + (C i - C q) := by abel
          _ = l2 • u + l3 • v + (C i - C q) := by rw [hcomb]
          _ = l1 • (C i - C q) + l3 • (a - C q) := by dsimp [l1, u, v]; module
      rw [hx_q2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        starApex_mem_line_next hC hAng i, mul_zero, add_zero,
        show C i - C q = -C.edgeVec i by rw [edgeVec_def, vsub_eq_sub]; abel,
        map_neg, o.areaForm_swap, neg_neg] at hxq
      exact nonneg_of_mul_nonneg_left hxq (areaForm_edgeVec_self_next_pos hC i)
    have hx_eq : x = l1 • C i + l2 • C q + l3 • a := by
      have : x = C i + (l2 • u + l3 • v) := by rw [← hcomb]; abel
      rw [this]; dsimp [l1, u, v]; module
    rw [hx_eq, starHull_def]
    exact convex_triple_mem (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Or.inl (C.apply_mem_vertexSet i)))
      (subset_convexHull ℝ _ (Or.inl (C.apply_mem_vertexSet q)))
      (subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)) hl1 hl2 hl3 (by dsimp [l1]; ring)

private lemma areaForm_prev_next_pos_of_no_openSegment_zero {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E (m + 4)} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hAng : HasConsecAngleSumGtPi C) (hQ : IsCircumscribedAbout o Q C)
    (hno : ∀ k : Fin n, C k ∉ openSegment ℝ (Q 0) (Q (finRotate (m + 4) 0))) :
    0 < o.areaForm (Q.edgeVec ((finRotate (m + 4)).symm 0))
      (Q.edgeVec (finRotate (m + 4) 0)) := by
  classical
  have hQconv := hQ.isStrictlyPosConvex
  let p : Fin (m + 4) := (finRotate (m + 4)).symm 0; let q : Fin (m + 4) := finRotate (m + 4) 0
  have hp_val : p.val = m + 3 := by
    have : p = Fin.last (m + 3) := Fin.finRotate_symm_zero; rw [this]; rfl
  have hq_val : q.val = 1 := Fin.coe_finRotate_of_add_one_lt (by simp)
  have hp_rot : finRotate (m + 4) p = 0 := (finRotate (m + 4)).apply_symm_apply 0
  let u := Q.edgeVec p
  have hu_ne : u ≠ 0 := by
    dsimp [u]; rw [edgeVec_def]
    exact vsub_ne_zero.mpr (hQconv.isWeaklyPosConvex.hasNondegenerateEdges p).symm
  by_contra hle; push Not at hle
  let v₀ := o.rightAngleRotation u; let g : Fin (m + 4) → ℝ := fun k ↦ ⟪v₀, Q k⟫
  have hg_sub : ∀ a b : Fin (m + 4), g b - g a = o.areaForm u (Q b - Q a) := fun a b ↦ by
    dsimp [g, v₀]; rw [← inner_sub_right, ← areaForm_eq_inner_rightAngleRotation]
  have hgp0 : g p = g 0 := by
    have h := hg_sub p 0
    rw [show Q 0 - Q p = u by dsimp [u]; rw [edgeVec_def, hp_rot, vsub_eq_sub],
      o.areaForm_apply_self] at h; linarith
  have hg_gt0 : ∀ k : Fin (m + 4), k ≠ 0 → k ≠ p → g 0 < g k := fun k hk0 hkp ↦ by
    have hmem := mem_openEdgeHalfPlane_iff.mp (hQconv.vertex_mem_openEdgeHalfPlane p k hkp
      (hp_rot.symm ▸ hk0))
    rw [vsub_eq_sub, ← hg_sub p k, hgp0] at hmem; linarith
  have hq_max : ∀ r : Fin (m + 4), g r ≤ g q := by
    refine inner_local_max_is_global' hQconv v₀ q ?_ ?_
    · rw [(finRotate (m + 4)).symm_apply_apply]
      exact (hg_gt0 q (finRotate_ne_self_of_three_le (by omega) 0)
        (finRotate_ne_symm_of_three_le (by omega) 0)).le
    · have h := hg_sub q (finRotate (m + 4) q)
      rw [show Q (finRotate (m + 4) q) - Q q = Q.edgeVec q by rw [edgeVec_def, vsub_eq_sub]] at h
      linarith
  have hrot_lt : ∀ (k : Fin (m + 4)) (hk : k.val + 1 < m + 4),
      finRotate (m + 4) k = ⟨k.val + 1, hk⟩ :=
    fun k hk ↦ Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)
  have hsym_gt : ∀ (k : Fin (m + 4)) (_ : 0 < k.val),
      (finRotate (m + 4)).symm k = ⟨k.val - 1, by omega⟩ := fun k hk ↦
    (finRotate (m + 4)).symm_apply_eq.mpr <| by
      rw [hrot_lt ⟨k.val - 1, by omega⟩ (by dsimp; omega)]; ext; dsimp; omega
  have hnoninc : ∀ r : Fin (m + 4), r ≠ 0 → g (finRotate (m + 4) r) ≤ g r := by
    intro r hr0
    by_cases hrp : r = p
    · rw [hrp, hp_rot, hgp0]
    · by_cases hrq : r = q
      · subst hrq; have h := hg_sub q (finRotate (m + 4) q)
        rw [show Q (finRotate (m + 4) q) - Q q = Q.edgeVec q by rw [edgeVec_def, vsub_eq_sub]] at h
        linarith
      · by_contra hinc; push Not at hinc
        have hr_ge2 : 2 ≤ r.val := by
          have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have : r.val ≠ 1 := fun h ↦ hrq (Fin.ext (h.trans hq_val.symm)); omega
        have hr_le : r.val ≤ m + 2 := by
          have : r.val ≠ m + 3 := fun h ↦ hrp (Fin.ext (h.trans hp_val.symm)); have := r.isLt; omega
        let T := Finset.univ.filter fun j : Fin (m + 4) ↦ 1 ≤ j.val ∧ j.val ≤ r.val
        obtain ⟨s, hsT, hs_min⟩ := Finset.exists_min_image T g
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, le_rfl⟩⟩
        have hs_b := (Finset.mem_filter.mp hsT).2
        have hs_lt_gq : g s < g q := (hs_min r (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by omega, le_rfl⟩)).trans_lt (hinc.trans_le (hq_max _))
        have hs_gt1 : 1 < s.val := lt_of_le_of_ne hs_b.1 fun heq ↦
          hs_lt_gq.ne (congrArg g (Fin.ext (heq.symm.trans hq_val.symm)))
        have hsl : g s ≤ g ((finRotate (m + 4)).symm s) := by
          rw [hsym_gt s (by omega)]
          exact hs_min ⟨s.val - 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
        have hsr : g s ≤ g (finRotate (m + 4) s) := by
          by_cases hsr' : s = r
          · subst hsr'; exact hinc.le
          · have : s.val < r.val := lt_of_le_of_ne hs_b.2 fun heq ↦ hsr' (Fin.ext heq)
            rw [hrot_lt s (by omega)]
            exact hs_min ⟨s.val + 1, by omega⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
        exact not_lt_of_ge (inner_local_min_is_global' hQconv v₀ s hsl hsr 0)
          (hg_gt0 s (fun h ↦ by subst h; simp at hs_gt1)
            (fun h ↦ by have := congrArg Fin.val h; have := hs_b.2; omega))
  have hray : ∀ t : ℝ, 0 ≤ t →
      Q 0 + t • u ∈ ⋂ j ∈ (Finset.univ.erase (0 : Fin (m + 4))), Q.closedEdgeHalfPlane o j := by
    intro t ht; rw [mem_iInter₂]; intro j hj
    rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub,
      show Q 0 + t • u - Q j = (Q 0 - Q j) + t • u by abel, map_add, map_smul, smul_eq_mul]
    have h0j : 0 ≤ o.areaForm (Q.edgeVec j) (Q 0 - Q j) := by
      have := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
        (hull_subset_iInter_closedEdgeHalfPlane hQconv.isWeaklyPosConvex (Q.apply_mem_hull ℝ 0)) j)
      rwa [vsub_eq_sub] at this
    have hju : 0 ≤ o.areaForm (Q.edgeVec j) u := by
      have h1 := hnoninc j (Finset.mem_erase.mp hj).1; have h2 := hg_sub j (finRotate (m + 4) j)
      rw [show Q (finRotate (m + 4) j) - Q j = Q.edgeVec j by rw [edgeVec_def, vsub_eq_sub]] at h2
      rw [o.areaForm_swap]; linarith
    exact add_nonneg h0j (mul_nonneg ht hju)
  obtain ⟨R, hR⟩ := (show Bornology.IsBounded (starHull o C) by
    rw [starHull_def]
    exact isBounded_convexHull.mpr
      (C.finite_vertexSet.union (Set.finite_range (starApex o C))).isBounded).subset_closedBall 0
  let t : ℝ := (max R 0 + ‖Q 0‖ + 1) / ‖u‖
  have ht_pos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hu_ne)
  have hmem := hR
    (iInter_closedEdgeHalfPlane_erase_subset_starHull hC hAng hQ 0 hno (hray t ht_pos.le))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have h1 := norm_sub_norm_le (t • u) (-Q 0)
  rw [sub_neg_eq_add, add_comm (t • u) (Q 0), norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht_pos] at h1
  have htu : t * ‖u‖ = max R 0 + ‖Q 0‖ + 1 := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu_ne)
  linarith [le_max_left R 0]

private lemma starApex_sub_prev_eq_of_pos {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) (i : Fin m)
    (hpos : 0 < o.areaForm (Q.edgeVec ((finRotate m).symm i)) (Q.edgeVec (finRotate m i))) :
    ∃ t : ℝ, 0 < t ∧ starApex o Q i - Q ((finRotate m).symm i) =
      (1 + t) • Q.edgeVec ((finRotate m).symm i) := by
  let p := (finRotate m).symm i; let q := finRotate m i
  have hpi : finRotate m p = i := (finRotate m).apply_symm_apply i
  have hnum : 0 < o.areaForm (Q q - Q i) (Q.edgeVec q) := by
    have := areaForm_edgeVec_self_next_pos hQ i; rwa [edgeVec_def, vsub_eq_sub] at this
  refine ⟨o.areaForm (Q q - Q i) (Q.edgeVec q) / o.areaForm (Q.edgeVec p) (Q.edgeVec q),
    div_pos hnum hpos, ?_⟩
  rw [starApex_def, show Q i + (o.areaForm (Q q - Q i) (Q.edgeVec q) /
      o.areaForm (Q.edgeVec p) (Q.edgeVec q)) • Q.edgeVec p - Q p =
      (Q i - Q p) + (o.areaForm (Q q - Q i) (Q.edgeVec q) /
        o.areaForm (Q.edgeVec p) (Q.edgeVec q)) • Q.edgeVec p by abel,
    show Q i - Q p = Q.edgeVec p by rw [edgeVec_def, hpi, vsub_eq_sub], add_smul, one_smul]

private lemma starApex_sub_next_eq_of_pos {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) (i : Fin m)
    (hpos : 0 < o.areaForm (Q.edgeVec ((finRotate m).symm i)) (Q.edgeVec (finRotate m i))) :
    ∃ s : ℝ, 0 < s ∧ Q (finRotate m i) - starApex o Q i = s • Q.edgeVec (finRotate m i) := by
  let p := (finRotate m).symm i; let q := finRotate m i
  have ha_pi : 0 < o.areaForm (Q.edgeVec p) (Q.edgeVec i) := areaForm_edgeVec_prev_self_pos hQ i
  have hcomb := areaForm_cramer (o := o) (u := Q.edgeVec p) (v := Q.edgeVec q) hpos.ne'
    (Q.edgeVec i)
  refine ⟨o.areaForm (Q.edgeVec p) (Q.edgeVec i) / o.areaForm (Q.edgeVec p) (Q.edgeVec q),
    div_pos ha_pi hpos, ?_⟩
  rw [starApex_def]
  have hqi : Q q - Q i = Q.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]
  calc Q q - (Q i + (o.areaForm (Q q - Q i) (Q.edgeVec q) /
        o.areaForm (Q.edgeVec p) (Q.edgeVec q)) • Q.edgeVec p)
      = Q.edgeVec i - (o.areaForm (Q.edgeVec i) (Q.edgeVec q) /
          o.areaForm (Q.edgeVec p) (Q.edgeVec q)) • Q.edgeVec p := by rw [← hqi]; abel
    _ = (o.areaForm (Q.edgeVec p) (Q.edgeVec i) /
          o.areaForm (Q.edgeVec p) (Q.edgeVec q)) • Q.edgeVec q := by
          conv_lhs => arg 1; rw [hcomb]
          abel

private lemma starApex_mem_openEdgeHalfPlane_zero_of_pos {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E (m + 4)} (hQ : Q.IsStrictlyPosConvex o) (i : Fin (m + 4))
    (hpos : 0 < o.areaForm (Q.edgeVec ((finRotate (m + 4)).symm i))
      (Q.edgeVec (finRotate (m + 4) i)))
    (hi0 : i ≠ 0) (hp0 : (finRotate (m + 4)).symm i ≠ 0) (hq0 : finRotate (m + 4) i ≠ 0) :
    0 < o.areaForm (Q.edgeVec 0) (starApex o Q i - Q 0) := by
  let p := (finRotate (m + 4)).symm i; let q := finRotate (m + 4) i; let r := finRotate (m + 4) q
  have hpi : finRotate (m + 4) p = i := (finRotate (m + 4)).apply_symm_apply i
  let u := Q.edgeVec 0; let v₁ := Q.edgeVec p; let v₂ := Q.edgeVec q
  have hnum : 0 < o.areaForm (Q q - Q i) v₂ := by
    have := areaForm_edgeVec_self_next_pos hQ i; rwa [edgeVec_def, vsub_eq_sub] at this
  let t : ℝ := o.areaForm (Q q - Q i) v₂ / o.areaForm v₁ v₂
  have ht_pos : 0 < t := div_pos hnum hpos
  have h_Qi : 0 < o.areaForm u (Q i - Q 0) := mem_openEdgeHalfPlane_iff.mp
    (hQ.vertex_mem_openEdgeHalfPlane 0 i hi0 fun h ↦ hp0 ((finRotate (m + 4)).symm_apply_eq.mpr h))
  have h_Qq : 0 < o.areaForm u (Q q - Q 0) := mem_openEdgeHalfPlane_iff.mp
    (hQ.vertex_mem_openEdgeHalfPlane 0 q hq0 fun h ↦ hi0 ((finRotate (m + 4)).injective h))
  by_cases huv1 : 0 ≤ o.areaForm u v₁
  · have hsub : starApex o Q i - Q 0 = (Q i - Q 0) + t • v₁ := by
      rw [starApex_def]; change Q i + t • v₁ - Q 0 = _; abel
    rw [hsub, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg h_Qi (mul_nonneg ht_pos.le huv1)
  have huv1_neg : o.areaForm u v₁ < 0 := lt_of_not_ge huv1
  by_cases huv2 : o.areaForm u v₂ ≤ 0
  · obtain ⟨s, hs_pos, hs_eq⟩ := starApex_sub_next_eq_of_pos hQ i hpos
    have hsub : starApex o Q i - Q 0 = (Q q - Q 0) + (-s) • v₂ := by
      have hs' : starApex o Q i - Q q = -s • v₂ := by rw [neg_smul, ← hs_eq]; abel
      rw [← hs']; abel
    rw [hsub, map_add, map_smul, smul_eq_mul]; exact add_pos_of_pos_of_nonneg h_Qq (by nlinarith)
  · exfalso
    have huv2_pos : 0 < o.areaForm u v₂ := lt_of_not_ge huv2
    have hu_ne : u ≠ 0 := by
      dsimp [u]; rw [edgeVec_def]
      exact vsub_ne_zero.mpr (hQ.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
    let u₁ : E := ‖u‖⁻¹ • u
    have hu₁_norm : ‖u₁‖ = 1 := by
      dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hu_ne),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
    have hu₁_pos : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu_ne)
    let P := Q p - Q 0; let R := Q q - Q 0
    have hP_pos : 0 < o.areaForm u P := by
      rw [show Q i - Q 0 = P + v₁ by simp only [P, v₁, edgeVec_def, hpi, vsub_eq_sub]; abel,
        map_add] at h_Qi; linarith
    have hp_pos : (0 : ℕ) < p.val := Nat.pos_of_ne_zero fun hv ↦ hp0 (Fin.ext hv)
    have hpi_lt : p < i := (finRotate_symm_lt_iff_ne_zero i).mpr hi0
    have hPv1 : 0 < o.areaForm P v₁ := by
      have ha := hQ.areaForm_vsub_zero_pos hp_pos hpi_lt
      rwa [vsub_eq_sub, vsub_eq_sub, show Q i - Q 0 = P + v₁ by
        simp only [P, v₁, edgeVec_def, hpi, vsub_eq_sub]; abel, map_add, o.areaForm_apply_self,
        zero_add] at ha
    have hRv2 : 0 < o.areaForm R v₂ := by
      by_cases hr0 : r = 0
      · have heq : v₂ = -R := by
          simp only [R, v₂, edgeVec_def, vsub_eq_sub, show finRotate (m + 4) q = 0 from hr0]; abel
        rw [heq, map_neg] at huv2_pos; linarith
      · have hqr_lt : q < r := (lt_finRotate_iff_ne_last q).mpr fun h ↦
          hr0 (by change finRotate (m + 4) q = 0; rw [h]; exact finRotate_last)
        have ha := hQ.areaForm_vsub_zero_pos (Nat.pos_of_ne_zero fun hv ↦ hq0 (Fin.ext hv)) hqr_lt
        rwa [vsub_eq_sub, vsub_eq_sub, show Q r - Q 0 = R + v₂ by
          simp only [R, v₂, edgeVec_def, vsub_eq_sub]; abel, map_add, o.areaForm_apply_self,
          zero_add] at ha
    have hPR : 0 < o.areaForm P R := by
      have hiq_lt : i < q := (lt_finRotate_iff_ne_last i).mpr fun h ↦
        hq0 (by rw [h]; exact finRotate_last)
      simpa [P, R, vsub_eq_sub] using hQ.areaForm_vsub_zero_pos hp_pos (hpi_lt.trans hiq_lt)
    have hscale : ∀ z : E, o.areaForm u₁ z = ‖u‖⁻¹ * o.areaForm u z := fun z ↦ by
      dsimp [u₁]; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hP1 : 0 < o.areaForm u₁ P := by rw [hscale]; exact mul_pos hu₁_pos hP_pos
    have hR1 : 0 < o.areaForm u₁ R := by rw [hscale]; exact mul_pos hu₁_pos h_Qq
    have hv1' : o.areaForm u₁ v₁ < 0 := by rw [hscale]; exact mul_neg_of_pos_of_neg hu₁_pos huv1_neg
    have hv2' : 0 < o.areaForm u₁ v₂ := by rw [hscale]; exact mul_pos hu₁_pos huv2_pos
    have hd1 := areaForm_orthogonal_decomp_unit hu₁_norm P v₁ ▸ hPv1
    have hd2 := areaForm_orthogonal_decomp_unit hu₁_norm R v₂ ▸ hRv2
    have hd3 := areaForm_orthogonal_decomp_unit hu₁_norm v₁ v₂ ▸ hpos
    have hd4 := areaForm_orthogonal_decomp_unit hu₁_norm P R ▸ hPR
    have H1 :
        (o.areaForm u₁ P * o.areaForm u₁ R) *
          (⟪u₁, v₁⟫ * o.areaForm u₁ v₂ - o.areaForm u₁ v₁ * ⟪u₁, v₂⟫) +
        (-o.areaForm u₁ v₁ * o.areaForm u₁ v₂) *
          (⟪u₁, P⟫ * o.areaForm u₁ R - o.areaForm u₁ P * ⟪u₁, R⟫) +
        (o.areaForm u₁ R * o.areaForm u₁ v₂) *
          (⟪u₁, P⟫ * o.areaForm u₁ v₁ - o.areaForm u₁ P * ⟪u₁, v₁⟫) +
        (o.areaForm u₁ P * (-o.areaForm u₁ v₁)) *
          (⟪u₁, R⟫ * o.areaForm u₁ v₂ - o.areaForm u₁ R * ⟪u₁, v₂⟫) = 0 := by ring
    linarith [mul_pos (mul_pos hP1 hR1) hd3, mul_pos (mul_pos (neg_pos.mpr hv1') hv2') hd4,
      mul_pos (mul_pos hR1 hv2') hd1, mul_pos (mul_pos hP1 (neg_pos.mpr hv1')) hd2]

private lemma starApex_zero_mem_openEdgeHalfPlane_of_nonadj {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E (m + 4)} (hQ : Q.IsStrictlyPosConvex o)
    (hpos : 0 < o.areaForm (Q.edgeVec ((finRotate (m + 4)).symm 0))
      (Q.edgeVec (finRotate (m + 4) 0)))
    {k : Fin (m + 4)} (hk0 : k ≠ 0) (hkp : k ≠ (finRotate (m + 4)).symm 0)
    (hkq : k ≠ finRotate (m + 4) 0) :
    starApex o Q 0 ∈ Q.openEdgeHalfPlane o k := by
  rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
  let Q' := (Polygon.rotate^[k.val]) Q
  have hrot0 : (finRotate (m + 4))^[k.val] 0 = k := finRotate_iterate_zero_eq k
  obtain ⟨i', hi'⟩ := ((finRotate (m + 4)).surjective.iterate k.val) 0
  have hpos' : 0 < o.areaForm (Q'.edgeVec ((finRotate (m + 4)).symm i'))
      (Q'.edgeVec (finRotate (m + 4) i')) := by
    rwa [rotate_iterate_edgeVec, rotate_iterate_edgeVec, finRotate_symm_iterate_comm,
      finRotate_iterate_comm, hi']
  have h0 := starApex_mem_openEdgeHalfPlane_zero_of_pos
    (isStrictlyPosConvex_rotate_iterate k.val hQ) i' hpos'
    (fun h ↦ hk0 (by subst h; exact hrot0.symm.trans hi'))
    (fun h ↦ hkp (by
      have := congrArg ((finRotate (m + 4))^[k.val]) h
      rw [finRotate_symm_iterate_comm, hi', hrot0] at this; exact this.symm))
    (fun h ↦ hkq (by
      have := congrArg ((finRotate (m + 4))^[k.val]) h
      rw [finRotate_iterate_comm, hi', hrot0] at this; exact this.symm))
  rwa [rotate_iterate_edgeVec, rotate_iterate_starApex, rotate_iterate_apply, hrot0, hi'] at h0

private lemma delete_edge_zero {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hAng : HasConsecAngleSumGtPi C) (hQ : IsCircumscribedAbout o Q C)
    (hno : ∀ k : Fin n,
      C k ∉ openSegment ℝ (Q ⟨0, by have := hQ.isStrictlyPosConvex.three_le; omega⟩)
        (Q (finRotate m ⟨0, by have := hQ.isStrictlyPosConvex.three_le; omega⟩))) :
    ∃ (m' : ℕ) (Q' : Polygon E m'), m' < m ∧ IsCircumscribedAbout o Q' C ∧
      Q.hull ℝ ⊆ Q'.hull ℝ ∧ Q.perimeter ≤ Q'.perimeter ∧
      Metric.diam (Q.hull ℝ) ≤ Metric.diam (Q'.hull ℝ) := by
  classical
  have hQconv := hQ.isStrictlyPosConvex; have hm3 : 3 ≤ m := hQconv.three_le
  have hm4 : 4 ≤ m := by
    by_contra hm_lt
    have hm_eq : m = 3 := by omega
    subst hm_eq
    have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
    let S1 := Finset.univ.filter fun k : Fin n ↦ C k ∈ segment ℝ (Q 1) (Q (finRotate 3 1))
    let S2 := Finset.univ.filter fun k : Fin n ↦ C k ∈ segment ℝ (Q 2) (Q (finRotate 3 2))
    have hcov : (Finset.univ : Finset (Fin n)) ⊆ S1 ∪ S2 := fun k _ ↦ by
      obtain ⟨j, hj0, hj_seg⟩ := exists_other_edge_mem_segment_of_no_openSegment hQ 0 hno k
      fin_cases j
      · exact (hj0 rfl).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_seg⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_seg⟩)
    have hcard : n ≤ S1.card + S2.card := (Finset.card_fin n).symm.trans_le
      ((Finset.card_le_card hcov).trans (Finset.card_union_le S1 S2))
    have h1 : S1.card ≤ 2 := card_vertices_on_side_le_two hC hQ 1
    have h2 : S2.card ≤ 2 := card_vertices_on_side_le_two hC hQ 2
    omega
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 4 := ⟨m - 4, (Nat.sub_add_cancel hm4).symm⟩
  have hpos := areaForm_prev_next_pos_of_no_openSegment_zero hC hAng hQ hno
  let w := starApex o Q 0
  let Q₁ : Polygon E (m₀ + 3) := ⟨fun k ↦ if k = 0 then w else Q k.succ⟩
  obtain ⟨t, ht_pos, ht_eq⟩ := starApex_sub_prev_eq_of_pos hQconv 0 hpos
  obtain ⟨s, hs_pos, hs_eq⟩ := starApex_sub_next_eq_of_pos hQconv 0 hpos
  have hp_eq : (finRotate (m₀ + 4)).symm 0 = Fin.last (m₀ + 3) := Fin.finRotate_symm_zero
  have hq_eq : finRotate (m₀ + 4) 0 = 1 := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
  have hrot0_3 : finRotate (m₀ + 3) 0 = 1 := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
  have hrot1_4 : finRotate (m₀ + 4) 1 = 2 := by
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp)]
    simp [Nat.mod_eq_of_lt (show 2 < m₀ + 4 by omega)]
  have h1_succ : (1 : Fin (m₀ + 3)).succ = 2 := by
    ext; simp [Nat.mod_eq_of_lt (show 2 < m₀ + 4 by omega)]
  have hlast_ne0 : Fin.last (m₀ + 2) ≠ (0 : Fin (m₀ + 3)) := Fin.last_ne_zero (by omega)
  have hlast_succ : (Fin.last (m₀ + 2)).succ = Fin.last (m₀ + 3) := rfl
  have hQ₁_0 : Q₁ 0 = w := by simp [Q₁]
  have hQ₁_ne0 : ∀ k : Fin (m₀ + 3), k ≠ 0 → Q₁ k = Q k.succ := fun k hk ↦ by simp [Q₁, hk]
  have hrot_ne0 : ∀ k : Fin (m₀ + 3), k ≠ Fin.last (m₀ + 2) → finRotate (m₀ + 3) k ≠ 0 :=
    fun k hk h0 ↦ hk ((finRotate (m₀ + 3)).injective (h0.trans finRotate_last.symm))
  rw [hp_eq] at ht_eq; rw [hq_eq] at hs_eq
  have hw_sub0 : w - Q 0 = t • (Q 0 - Q (Fin.last (m₀ + 3))) := by
    have h0l : Q 0 - Q (Fin.last (m₀ + 3)) = Q.edgeVec (Fin.last (m₀ + 3)) := by
      rw [edgeVec_def, finRotate_last, vsub_eq_sub]
    calc w - Q 0 = (w - Q (Fin.last (m₀ + 3))) - (Q 0 - Q (Fin.last (m₀ + 3))) := by abel
      _ = t • (Q 0 - Q (Fin.last (m₀ + 3))) := by rw [ht_eq, h0l]; module
  have h2_sub1 : Q 2 - Q 1 = s⁻¹ • (Q 1 - w) := by
    rw [hs_eq, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, edgeVec_def, hrot1_4, vsub_eq_sub]
  have hedge0 : Q₁.edgeVec 0 = (1 + s) • Q.edgeVec 1 := by
    rw [edgeVec_def, vsub_eq_sub, hQ₁_0, hrot0_3, hQ₁_ne0 1 (by simp), h1_succ]
    have hq12 : Q 2 - Q 1 = Q.edgeVec 1 := by rw [edgeVec_def, hrot1_4, vsub_eq_sub]
    calc Q 2 - w = (Q 2 - Q 1) + (Q 1 - w) := by abel
      _ = (1 + s) • Q.edgeVec 1 := by rw [hq12, hs_eq]; module
  have hedge_last : Q₁.edgeVec (Fin.last (m₀ + 2)) = (1 + t) • Q.edgeVec (Fin.last (m₀ + 3)) := by
    rw [edgeVec_def, vsub_eq_sub, finRotate_last, hQ₁_0, hQ₁_ne0 _ hlast_ne0, hlast_succ]
    exact ht_eq
  have hedge_mid : ∀ i : Fin (m₀ + 3), i ≠ 0 → i ≠ Fin.last (m₀ + 2) →
      Q₁.edgeVec i = Q.edgeVec i.succ := fun i hi0 hil ↦ by
    rw [edgeVec_def, edgeVec_def, vsub_eq_sub, vsub_eq_sub, hQ₁_ne0 i hi0,
      hQ₁_ne0 _ (hrot_ne0 i hil), finRotate_succ_eq i hil]
  have hhalf0 : ∀ x : E, o.areaForm (Q₁.edgeVec 0) (x - Q₁ 0) =
      (1 + s) * o.areaForm (Q.edgeVec 1) (x - Q 1) := fun x ↦ by
    rw [hedge0, hQ₁_0, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show x - w = (x - Q 1) + s • Q.edgeVec 1 by rw [← hs_eq]; abel,
      map_add, map_smul, o.areaForm_apply_self, smul_zero, add_zero]
  have hhalf_last : ∀ x : E,
      o.areaForm (Q₁.edgeVec (Fin.last (m₀ + 2))) (x - Q₁ (Fin.last (m₀ + 2))) =
        (1 + t) * o.areaForm (Q.edgeVec (Fin.last (m₀ + 3))) (x - Q (Fin.last (m₀ + 3))) :=
    fun x ↦ by
      rw [hedge_last, hQ₁_ne0 _ hlast_ne0, hlast_succ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hQ₁_conv : Q₁.IsStrictlyPosConvex o := by
    refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
    by_cases hk0 : k = 0
    · subst hk0; have hi0 : i ≠ 0 := hki.symm
      have hil : i ≠ Fin.last (m₀ + 2) := fun h ↦ hkr (by rw [h, finRotate_last])
      rw [hQ₁_0, hedge_mid i hi0 hil, hQ₁_ne0 i hi0]
      exact mem_openEdgeHalfPlane_iff.mp (starApex_zero_mem_openEdgeHalfPlane_of_nonadj hQconv hpos
        (Fin.succ_ne_zero i) (by rw [hp_eq]; exact fun h ↦ hil (Fin.succ_injective _ h))
        (by rw [hq_eq]; exact fun h ↦ hi0 (Fin.succ_injective _ h)))
    · rw [hQ₁_ne0 k hk0]
      by_cases hi0 : i = 0
      · subst hi0; rw [hhalf0]
        exact mul_pos (by linarith) (mem_openEdgeHalfPlane_iff.mp
          (hQconv.vertex_mem_openEdgeHalfPlane 1 k.succ (fun h ↦ hk0 (Fin.succ_injective _ h))
            (by rw [hrot1_4, ← h1_succ]
                exact fun h ↦ hkr (by rw [hrot0_3]; exact Fin.succ_injective _ h))))
      · by_cases hil : i = Fin.last (m₀ + 2)
        · subst hil; rw [hhalf_last]
          exact mul_pos (by linarith) (mem_openEdgeHalfPlane_iff.mp
            (hQconv.vertex_mem_openEdgeHalfPlane (Fin.last (m₀ + 3)) k.succ
              (fun h ↦ hki (Fin.succ_injective _ h))
              (by rw [finRotate_last]; exact Fin.succ_ne_zero k)))
        · rw [hedge_mid i hi0 hil, hQ₁_ne0 i hi0]
          exact mem_openEdgeHalfPlane_iff.mp (hQconv.vertex_mem_openEdgeHalfPlane i.succ k.succ
            (fun h ↦ hki (Fin.succ_injective _ h))
            (by rw [← finRotate_succ_eq i hil]; exact fun h ↦ hkr (Fin.succ_injective _ h)))
  have hseg_1 : segment ℝ (Q 1) (Q 2) ⊆ segment ℝ (Q₁ 0) (Q₁ (finRotate (m₀ + 3) 0)) := by
    rw [hQ₁_0, hrot0_3, hQ₁_ne0 1 (by simp), h1_succ]
    exact (convex_segment w (Q 2)).segment_subset
      (mem_segment_of_sub_eq_pos_smul (inv_pos.mpr hs_pos) h2_sub1) (right_mem_segment ℝ _ _)
  have hseg_last : segment ℝ (Q (Fin.last (m₀ + 3))) (Q 0) ⊆
      segment ℝ (Q₁ (Fin.last (m₀ + 2))) (Q₁ (finRotate (m₀ + 3) (Fin.last (m₀ + 2)))) := by
    rw [finRotate_last, hQ₁_0, hQ₁_ne0 _ hlast_ne0, hlast_succ]
    exact (convex_segment (Q (Fin.last (m₀ + 3))) w).segment_subset
      (left_mem_segment ℝ _ _) (mem_segment_of_sub_eq_pos_smul ht_pos hw_sub0)
  have hQ₁_circ : IsCircumscribedAbout o Q₁ C := ⟨hQ₁_conv, fun k ↦ by
    obtain ⟨j, hj0, hj_seg⟩ := exists_other_edge_mem_segment_of_no_openSegment hQ 0 hno k
    rw [Polygon.boundary, mem_iUnion]
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨0, by
        rw [Polygon.edgeSet, affineSegment_eq_segment]
        exact hseg_1 (by simpa [hrot1_4] using hj_seg)⟩
    · by_cases hrl : r = Fin.last (m₀ + 2)
      · subst hrl; exact ⟨Fin.last (m₀ + 2), by
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact hseg_last (by simpa [hlast_succ, finRotate_last] using hj_seg)⟩
      · exact ⟨r, by
          rwa [Polygon.edgeSet, affineSegment_eq_segment, hQ₁_ne0 r hr0,
            hQ₁_ne0 _ (hrot_ne0 r hrl), finRotate_succ_eq r hrl]⟩⟩
  have hsub_hull : Q.hull ℝ ⊆ Q₁.hull ℝ := convexHull_min (fun x ⟨j, hj⟩ ↦ by
    subst hj
    by_cases hj0 : j = 0
    · subst hj0; exact boundary_subset_hull ℝ Q₁ (mem_iUnion.mpr ⟨Fin.last (m₀ + 2), by
        rw [Polygon.edgeSet, affineSegment_eq_segment]; exact hseg_last (right_mem_segment ℝ _ _)⟩)
    · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      by_cases hr0 : r = 0
      · subst hr0; exact boundary_subset_hull ℝ Q₁ (mem_iUnion.mpr ⟨0, by
          rw [Polygon.edgeSet, affineSegment_eq_segment]; exact hseg_1 (left_mem_segment ℝ _ _)⟩)
      · rw [← hQ₁_ne0 r hr0]; exact Q₁.apply_mem_hull ℝ r) (convex_convexHull ℝ _)
  have hper_le : Q.perimeter ≤ Q₁.perimeter := by
    have hlen0 : Q₁.edgeLength 0 = Q.edgeLength 1 + dist w (Q 1) := by
      rw [edgeLength_def, edgeLength_def, hQ₁_0, hrot0_3, hQ₁_ne0 1 (by simp), h1_succ, hrot1_4,
        ← dist_add_dist_of_sub_eq_pos_smul (inv_pos.mpr hs_pos) h2_sub1]; ring
    have hlen_last : Q₁.edgeLength (Fin.last (m₀ + 2)) =
        Q.edgeLength (Fin.last (m₀ + 3)) + dist (Q 0) w := by
      rw [edgeLength_def, edgeLength_def, finRotate_last, finRotate_last, hQ₁_0,
        hQ₁_ne0 _ hlast_ne0, hlast_succ, ← dist_add_dist_of_sub_eq_pos_smul ht_pos hw_sub0]
    have hsplit1 : Q₁.perimeter = Q₁.edgeLength 0 + Q₁.edgeLength (Fin.last (m₀ + 2)) +
        ∑ i ∈ (Finset.univ.erase (0 : Fin (m₀ + 3))).erase (Fin.last (m₀ + 2)),
          Q.edgeLength i.succ := by
      rw [perimeter_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m₀ + 3))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlast_ne0, Finset.mem_univ _⟩)]
      rw [Finset.sum_congr (g := fun i : Fin (m₀ + 3) ↦ Q.edgeLength i.succ) rfl fun i hi ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
        rw [edgeLength_def, edgeLength_def, hQ₁_ne0 i hi.2, hQ₁_ne0 _ (hrot_ne0 i hi.1),
          finRotate_succ_eq i hi.1]]; ring
    have hsplit2 : Q.perimeter = Q.edgeLength 0 + Q.edgeLength 1 +
        Q.edgeLength (Fin.last (m₀ + 3)) +
        ∑ i ∈ (Finset.univ.erase (0 : Fin (m₀ + 3))).erase (Fin.last (m₀ + 2)),
          Q.edgeLength i.succ := by
      rw [perimeter_def, Fin.sum_univ_succ,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m₀ + 3))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlast_ne0, Finset.mem_univ _⟩),
        show (0 : Fin (m₀ + 3)).succ = 1 from rfl, hlast_succ]; ring
    have htri : Q.edgeLength 0 ≤ dist (Q 0) w + dist w (Q 1) := by
      rw [edgeLength_def, hq_eq]; exact dist_triangle (Q 0) w (Q 1)
    linarith
  exact ⟨m₀ + 3, Q₁, by omega, hQ₁_circ, hsub_hull, hper_le,
    Metric.diam_mono hsub_hull Q₁.isBounded_hull⟩

/-- **Side-deletion reduction to `m' ≤ n` sides** (line 404 of `arXiv:2101.03061v3`):
any convex polygon `Q` circumscribed about a strictly positively convex `n`-gon `C` satisfying
`HasConsecAngleSumGtPi C` can be reduced to a circumscribed `m'`-gon `Q'` with `m' ≤ n`,
`Q.hull ℝ ⊆ Q'.hull ℝ`, `Q.perimeter ≤ Q'.perimeter`,
`Metric.diam (Q.hull ℝ) ≤ Metric.diam (Q'.hull ℝ)`, and every side of `Q'` containing at least one
vertex of `C` in its open segment. -/
theorem exists_circumscribed_sides_contain_vertex {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hAng : HasConsecAngleSumGtPi C) (hQ : IsCircumscribedAbout o Q C) :
    ∃ (m' : ℕ) (Q' : Polygon E m'), m' ≤ n ∧ IsCircumscribedAbout o Q' C ∧
      Q.hull ℝ ⊆ Q'.hull ℝ ∧ Q.perimeter ≤ Q'.perimeter ∧
      Metric.diam (Q.hull ℝ) ≤ Metric.diam (Q'.hull ℝ) ∧
      ∀ j : Fin m', ∃ k : Fin n, C k ∈ openSegment ℝ (Q' j) (Q' (finRotate m' j)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hall : ∀ j : Fin m, ∃ k : Fin n, C k ∈ openSegment ℝ (Q j) (Q (finRotate m j))
    · choose f hf using hall
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq; by_contra hne
        have hpos := mem_openEdgeHalfPlane_iff.mp
          (mem_openEdgeHalfPlane_of_mem_openSegment_ne hQ.isStrictlyPosConvex hne (hf j₁))
        have hzero := areaForm_edgeVec_eq_zero_of_mem_segment (o := o) Q j₂
          (openSegment_subset_segment ℝ _ _ (heq ▸ hf j₂))
        rw [vsub_eq_sub, hzero] at hpos; exact lt_irrefl 0 hpos
      exact ⟨m, Q, by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj,
        hQ, Subset.rfl, le_rfl, le_rfl, fun j ↦ ⟨f j, hf j⟩⟩
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hm3 : 3 ≤ m := hQ.isStrictlyPosConvex.three_le
      have : NeZero m := ⟨by omega⟩
      let P := (Polygon.rotate^[j₀.val]) Q
      have hP_circ : IsCircumscribedAbout o P C :=
        (rotate_iterate_isCircumscribedAbout_iff j₀.val Q C).mpr hQ
      have hP_hull : P.hull ℝ = Q.hull ℝ := rotate_iterate_hull j₀.val Q
      have hP_per : P.perimeter = Q.perimeter := rotate_iterate_perimeter j₀.val Q
      have hrot0 : (finRotate m)^[j₀.val] ⟨0, by omega⟩ = j₀ := finRotate_iterate_zero_eq j₀
      have hP_no : ∀ k : Fin n,
          C k ∉ openSegment ℝ (P ⟨0, by omega⟩) (P (finRotate m ⟨0, by omega⟩)) := fun k ↦ by
        rw [rotate_iterate_apply, rotate_iterate_apply, finRotate_iterate_comm, hrot0]; exact hj₀ k
      obtain ⟨m₁, Q₁, hm₁_lt, hQ₁_circ, hP_sub, hP_per_le, hP_diam_le⟩ :=
        delete_edge_zero hC hAng hP_circ hP_no
      obtain ⟨m', Q', hm'_le, hQ'_circ, h1_sub, h1_per, h1_diam, h_open⟩ :=
        ih m₁ hm₁_lt hQ₁_circ
      exact ⟨m', Q', hm'_le, hQ'_circ,
        (hP_hull ▸ hP_sub).trans h1_sub, (hP_per ▸ hP_per_le).trans h1_per,
        (hP_hull ▸ hP_diam_le).trans h1_diam, h_open⟩

end SideDeletion

/-! ### Section 3: Compactness Limit Extraction and Extremal Attainment -/

section Attainment

private def IsCyclicWeakConvex (o : Orientation ℝ E (Fin 2)) {m : ℕ} (q : Fin m → E) : Prop :=
  ∀ a b c : Fin m, a < b → b < c → 0 ≤ o.areaForm (q b - q a) (q c - q a)

private lemma isCyclicWeakConvex_of_isStrictlyPosConvex {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) : IsCyclicWeakConvex o Q := by
  intro a b c hab hbc
  have : NeZero m := ⟨by have := hQ.three_le; omega⟩
  let Q' := (Polygon.rotate^[a.val]) Q
  have h0 : (finRotate m)^[a.val] ⟨0, by have := hQ.three_le; omega⟩ = a :=
    finRotate_iterate_zero_eq a
  let b' : Fin m := ⟨b.val - a.val, by omega⟩; let c' : Fin m := ⟨c.val - a.val, by omega⟩
  have hb' : (finRotate m)^[a.val] b' = b := by
    rw [finRotate_iterate_apply]; ext; simp only [Fin.val_add, b']
    rw [Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Fin.le_def.mp hab.le), Nat.mod_eq_of_lt b.isLt]
  have hc' : (finRotate m)^[a.val] c' = c := by
    rw [finRotate_iterate_apply]; ext; simp only [Fin.val_add, c']
    rw [Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Fin.le_def.mp (hab.trans hbc).le),
      Nat.mod_eq_of_lt c.isLt]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, (Nat.sub_add_cancel hQ.three_le).symm⟩
  have hpos := (isStrictlyPosConvex_rotate_iterate a.val hQ).areaForm_vsub_zero_pos (a := b')
    (b := c') (Nat.sub_pos_of_lt (Fin.lt_def.mp hab)) (Fin.lt_def.mpr (by
      dsimp [b', c']; have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc; omega))
  rw [vsub_eq_sub, vsub_eq_sub, rotate_iterate_apply, rotate_iterate_apply,
    rotate_iterate_apply, hb', hc', show (0 : Fin (m' + 3)) = ⟨0, by omega⟩ from rfl, h0] at hpos
  exact hpos.le

private lemma isCyclicWeakConvex_rotate {o : Orientation ℝ E (Fin 2)} {m : ℕ} {q : Fin m → E}
    (hq : IsCyclicWeakConvex o q) : IsCyclicWeakConvex o (q ∘ finRotate m) := by
  intro a b c hab hbc
  rcases m with _ | m
  · exact a.elim0
  · dsimp only [Function.comp_apply]
    have ha_lt : a.val + 1 < m + 1 := by
      have : a.val ≠ m := fun h ↦ ne_of_lt ((hab.trans hbc).trans_le (Fin.le_last c)) (Fin.ext h)
      have := a.isLt; omega
    have hb_lt : b.val + 1 < m + 1 := by
      have : b.val ≠ m := fun h ↦ ne_of_lt (hbc.trans_le (Fin.le_last c)) (Fin.ext h)
      have := b.isLt; omega
    have hab' : finRotate (m + 1) a < finRotate (m + 1) b := Fin.lt_def.mpr <| by
      rw [Fin.coe_finRotate_of_add_one_lt ha_lt, Fin.coe_finRotate_of_add_one_lt hb_lt]
      exact Nat.add_lt_add_right (Fin.lt_def.mp hab) 1
    by_cases hc : c = Fin.last m
    · rw [hc, finRotate_last, areaForm_cyclic, areaForm_cyclic]
      exact hq 0 (finRotate (m + 1) a) (finRotate (m + 1) b)
        (Fin.lt_def.mpr <| by rw [Fin.coe_finRotate_of_add_one_lt ha_lt]; simp) hab'
    · have hc_lt : c.val + 1 < m + 1 := by
        have := c.isLt; have : c.val ≠ m := fun h ↦ hc (Fin.ext h); omega
      exact hq _ _ _ hab' (Fin.lt_def.mpr <| by
        rw [Fin.coe_finRotate_of_add_one_lt hb_lt, Fin.coe_finRotate_of_add_one_lt hc_lt]
        exact Nat.add_lt_add_right (Fin.lt_def.mp hbc) 1)

private lemma isCyclicWeakConvex_rotate_iterate {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    (t : ℕ) {q : Fin m → E} (hq : IsCyclicWeakConvex o q) :
    IsCyclicWeakConvex o (fun k ↦ q ((finRotate m)^[t] k)) := by
  induction t with
  | zero => exact hq
  | succ t ih =>
    simpa only [Function.comp_def, ← Function.iterate_succ_apply (finRotate m)] using
      isCyclicWeakConvex_rotate ih

private lemma isCyclicWeakConvex_succAbove {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {q : Fin (m + 1) → E} (hq : IsCyclicWeakConvex o q) (j : Fin (m + 1)) :
    IsCyclicWeakConvex o (q ∘ j.succAbove) := fun _ _ _ hab hbc ↦
  hq _ _ _ (Fin.succAbove_lt_succAbove_iff.mpr hab) (Fin.succAbove_lt_succAbove_iff.mpr hbc)

private lemma isCyclicWeakConvex_edge_nonneg {o : Orientation ℝ E (Fin 2)} {m : ℕ} (hm3 : 3 ≤ m)
    {q : Fin m → E} (hq : IsCyclicWeakConvex o q) (j l : Fin m) :
    0 ≤ o.areaForm (q (finRotate m j) - q j) (q l - q j) := by
  have : NeZero m := ⟨by omega⟩
  let p : Fin m → E := fun k ↦ q ((finRotate m)^[j.val] k)
  have hp : IsCyclicWeakConvex o p := isCyclicWeakConvex_rotate_iterate j.val hq
  have h0 : p ⟨0, by omega⟩ = q j := by dsimp [p]; rw [finRotate_iterate_zero_eq j]
  have h1 : p ⟨1, by omega⟩ = q (finRotate m j) := by
    have h01 : finRotate m 0 = ⟨1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
    dsimp [p]; rw [← h01, finRotate_iterate_comm, finRotate_iterate_zero_eq j]
  obtain ⟨l', hl'⟩ := ((finRotate m).surjective.iterate j.val) l
  have hl : p l' = q l := by dsimp [p]; rw [hl']
  rw [← h1, ← h0, ← hl]
  by_cases hl0 : l'.val = 0
  · rw [show l' = ⟨0, by omega⟩ from Fin.ext hl0, sub_self, map_zero]
  · by_cases hl1 : l'.val = 1
    · rw [show l' = ⟨1, by omega⟩ from Fin.ext hl1, o.areaForm_apply_self]
    · exact hp ⟨0, by omega⟩ ⟨1, by omega⟩ l' (Fin.lt_def.mpr (by simp))
        (Fin.lt_def.mpr (by dsimp; omega))

private lemma isStrictlyPosConvex_of_cyclicWeakConvex_of_pos_turns {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} (hm3 : 3 ≤ m) {q : Fin m → E} (hq : IsCyclicWeakConvex o q)
    (hturn : ∀ j : Fin m,
      0 < o.areaForm (q j - q ((finRotate m).symm j)) (q (finRotate m j) - q j)) :
    (⟨q⟩ : Polygon E m).IsStrictlyPosConvex o := by
  have : NeZero m := ⟨by omega⟩
  have hzero_edge : ∀ {p : Fin m → E}, IsCyclicWeakConvex o p →
      (∀ j : Fin m,
        0 < o.areaForm (p j - p ((finRotate m).symm j)) (p (finRotate m j) - p j)) →
      ∀ l : Fin m, l ≠ ⟨0, by omega⟩ → l ≠ finRotate m ⟨0, by omega⟩ →
        0 < o.areaForm (p (finRotate m ⟨0, by omega⟩) - p ⟨0, by omega⟩)
          (p l - p ⟨0, by omega⟩) := by
    intro p hp hpturn l hl0 hl1
    refine lt_of_le_of_ne (isCyclicWeakConvex_edge_nonneg hm3 hp ⟨0, by omega⟩ l) fun heq ↦ ?_
    have h0_eq : (⟨0, by omega⟩ : Fin m) = 0 := rfl
    have h1_eq : finRotate m 0 = ⟨1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
    have h2_eq : finRotate m ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp; omega))
    have hlast_eq : (finRotate m).symm 0 = ⟨m - 1, by omega⟩ :=
      (finRotate m).symm_apply_eq.mpr <| by
        ext; rw [Fin.coe_finRotate_eq_ite]; simp [show m - 1 + 1 = m by omega]
    let e0 := p ⟨1, by omega⟩ - p 0
    have he0_ne : e0 ≠ 0 := fun h ↦ by
      have ht := hpturn 0; rw [h1_eq] at ht; change 0 < o.areaForm _ e0 at ht
      rw [h, map_zero] at ht; exact lt_irrefl 0 ht
    have h2_pos : 0 < o.areaForm e0 (p ⟨2, by omega⟩ - p 0) := by
      have ht := hpturn ⟨1, by omega⟩
      rw [show (finRotate m).symm ⟨1, by omega⟩ = 0 from (finRotate m).symm_apply_eq.mpr h1_eq.symm,
        h2_eq] at ht
      rw [show p ⟨2, by omega⟩ - p 0 = (p ⟨2, by omega⟩ - p ⟨1, by omega⟩) + e0 by
        dsimp [e0]; abel, map_add, o.areaForm_apply_self, add_zero]
      exact ht
    have hlast_pos : 0 < o.areaForm e0 (p ⟨m - 1, by omega⟩ - p 0) := by
      have ht := hpturn 0; rw [hlast_eq, h1_eq] at ht
      rw [show p ⟨m - 1, by omega⟩ - p 0 = -(p 0 - p ⟨m - 1, by omega⟩) by abel,
        map_neg, o.areaForm_swap, neg_neg]
      exact ht
    have hl_gt2 : 2 < l.val := by
      have hl0' : l.val ≠ 0 := fun h ↦ hl0 (Fin.ext h)
      have hl1' : l.val ≠ 1 := fun h ↦ hl1 (Fin.ext (by rw [h0_eq, h1_eq]; exact h))
      have hl2' : l.val ≠ 2 := fun h ↦ by
        rw [show l = ⟨2, by omega⟩ from Fin.ext h, h0_eq, h1_eq] at heq; exact h2_pos.ne heq
      omega
    have hl_lt_last : l.val < m - 1 := by
      have hll : l.val ≠ m - 1 := fun h ↦ by
        rw [show l = ⟨m - 1, by omega⟩ from Fin.ext h, h0_eq, h1_eq] at heq; exact hlast_pos.ne heq
      have := l.isLt; omega
    obtain ⟨c, hpl⟩ := exists_smul_of_areaForm_eq_zero (u := e0) (v := p l - p 0) he0_ne
      (by rw [h0_eq, h1_eq] at heq; exact heq.symm)
    rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
    · have htri := hp 0 l ⟨m - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
      rw [hpl, map_smul, LinearMap.smul_apply, smul_eq_mul] at htri; nlinarith
    · have hpl0 : p l = p 0 := sub_eq_zero.mp (by rw [hpl, hc_zero, zero_smul])
      have htri := hp ⟨1, by omega⟩ l ⟨m - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by dsimp; omega))
      rw [hpl0, show p 0 - p ⟨1, by omega⟩ = -e0 by dsimp [e0]; abel,
        show p ⟨m - 1, by omega⟩ - p ⟨1, by omega⟩ = (p ⟨m - 1, by omega⟩ - p 0) - e0 by
          dsimp [e0]; abel,
        map_neg, LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero] at htri
      linarith
    · have htri := hp 0 ⟨2, by omega⟩ l (Fin.lt_def.mpr (by simp))
        (Fin.lt_def.mpr (by dsimp; omega))
      rw [hpl, map_smul, smul_eq_mul, o.areaForm_swap] at htri; nlinarith
  refine ⟨hm3, fun i k hki hkr ↦ ?_⟩
  rw [mem_openEdgeHalfPlane_iff, edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  have h0 : (finRotate m)^[i.val] ⟨0, by omega⟩ = i := finRotate_iterate_zero_eq i
  obtain ⟨l, hl⟩ := ((finRotate m).surjective.iterate i.val) k
  have hpos := hzero_edge (isCyclicWeakConvex_rotate_iterate i.val hq)
    (fun r ↦ by rw [finRotate_symm_iterate_comm, finRotate_iterate_comm]; exact hturn _)
    l (fun h ↦ hki (by rw [← hl, h, h0]))
    (fun h ↦ hkr (by rw [← hl, h, finRotate_iterate_comm, h0]))
  rwa [finRotate_iterate_comm, h0, hl] at hpos

omit [Fact (finrank ℝ E = 2)] in
private lemma collinear_convexHull_of_collinear {s : Set E} (hcol : Collinear ℝ s) :
    Collinear ℝ (convexHull ℝ s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hv⟩ := hcol
  refine ⟨p₀, v, fun x hx ↦ convexHull_min (t := {y : E | ∃ t : ℝ, y = t • v +ᵥ p₀}) hv ?_ hx⟩
  rintro y₁ ⟨t₁, rfl⟩ y₂ ⟨t₂, rfl⟩ a b _ _ hab
  exact ⟨a * t₁ + b * t₂, by
    simp only [vadd_eq_add, smul_add]
    calc a • t₁ • v + a • p₀ + (b • t₂ • v + b • p₀)
        = (a * t₁ + b * t₂) • v + (a + b) • p₀ := by module
      _ = (a * t₁ + b * t₂) • v + p₀ := by rw [hab, one_smul]⟩

private lemma reduce_cyclicWeakConvex {o : Orientation ℝ E (Fin 2)} :
    ∀ (m : ℕ) (q : Fin m → E), 3 ≤ m → IsCyclicWeakConvex o q → ¬ Collinear ℝ (range q) →
      ∃ (m' : ℕ) (Q' : Polygon E m'), m' ≤ m ∧ Q'.IsStrictlyPosConvex o ∧
        Q'.hull ℝ = convexHull ℝ (range q) ∧
        Q'.perimeter = ∑ j : Fin m, dist (q j) (q (finRotate m j)) ∧
        ∀ j : Fin m, segment ℝ (q j) (q (finRotate m j)) ⊆ Q'.boundary ℝ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hm3 hq hncol
    have : NeZero m := ⟨by omega⟩
    by_cases hflat : ∃ j : Fin m,
        o.areaForm (q j - q ((finRotate m).symm j)) (q (finRotate m j) - q j) = 0
    · obtain ⟨j₀, hj₀⟩ := hflat
      have hm4 : 4 ≤ m := by
        by_contra hlt; have hm_eq : m = 3 := by omega
        subst hm_eq; apply hncol
        have hset : range q = {q ((finRotate 3).symm j₀), q j₀, q (finRotate 3 j₀)} := by
          ext x; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
          constructor
          · rintro ⟨r, rfl⟩
            fin_cases j₀ <;> fin_cases r <;>
              simp [show (finRotate 3).symm 0 = 2 from rfl,
                show (finRotate 3).symm 1 = 0 from rfl, show (finRotate 3).symm 2 = 1 from rfl]
          · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
        rw [hset]; by_contra hnc
        have hne0 := (o.areaForm_ne_zero_iff_affineIndependent _ _ _).mpr
          (affineIndependent_iff_not_collinear_set.mpr hnc)
        rw [vsub_eq_sub, vsub_eq_sub,
          show q (finRotate 3 j₀) - q ((finRotate 3).symm j₀) =
            (q (finRotate 3 j₀) - q j₀) + (q j₀ - q ((finRotate 3).symm j₀)) by abel,
          map_add, o.areaForm_apply_self, add_zero] at hne0
        exact hne0 hj₀
      obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 4 := ⟨m - 4, (Nat.sub_add_cancel hm4).symm⟩
      let j1 := (finRotate (m₀ + 4)).symm j₀
      let p : Fin (m₀ + 4) → E := fun r ↦ q ((finRotate (m₀ + 4))^[j1.val] r)
      have h0 : (finRotate (m₀ + 4))^[j1.val] 0 = j1 := finRotate_iterate_zero_eq j1
      have h1_idx : (finRotate (m₀ + 4))^[j1.val] (finRotate (m₀ + 4) 0) = j₀ := by
        rw [finRotate_iterate_comm, h0]; exact (finRotate (m₀ + 4)).apply_symm_apply j₀
      have h2_idx : (finRotate (m₀ + 4))^[j1.val] (finRotate (m₀ + 4) (finRotate (m₀ + 4) 0)) =
          finRotate (m₀ + 4) j₀ := by rw [finRotate_iterate_comm, h1_idx]
      have hrange_p : range p = range q := range_rotate_iterate j1.val q
      have hper_p : ∑ r, dist (p r) (p (finRotate (m₀ + 4) r)) =
          ∑ r, dist (q r) (q (finRotate (m₀ + 4) r)) := sum_dist_rotate_iterate j1.val q
      have hp_conv : IsCyclicWeakConvex o p := isCyclicWeakConvex_rotate_iterate j1.val hq
      have hrot0 : finRotate (m₀ + 4) 0 = 1 := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
      have hrot1 : finRotate (m₀ + 4) 1 = 2 := by
        ext; rw [Fin.coe_finRotate_of_add_one_lt (by simp)]
        simp [Nat.mod_eq_of_lt (show 2 < m₀ + 4 by omega)]
      have hp_flat : o.areaForm (p 1 - p 0) (p 2 - p 1) = 0 := by
        dsimp [p]; rw [← hrot1, ← hrot0, h0, h1_idx, h2_idx]; exact hj₀
      have hp1_and_merge : p 1 ∈ segment ℝ (p 0) (p 2) ∧
          dist (p 0) (p 1) + dist (p 1) (p 2) = dist (p 0) (p 2) := by
        by_cases h01 : p 1 = p 0
        · rw [h01]; exact ⟨left_mem_segment ℝ _ _, by simp⟩
        · by_cases h12 : p 2 = p 1
          · rw [h12]; exact ⟨right_mem_segment ℝ _ _, by simp⟩
          · have he0_ne : p 1 - p 0 ≠ 0 := sub_ne_zero.mpr h01
            have he1_ne : p 2 - p 1 ≠ 0 := sub_ne_zero.mpr h12
            obtain ⟨lam, hlam_eq⟩ := exists_smul_of_areaForm_eq_zero he0_ne hp_flat
            have hlam_pos : 0 < lam := by
              have hlam_ne : lam ≠ 0 := fun h ↦ he1_ne (by rw [hlam_eq, h, zero_smul])
              refine lt_of_le_of_ne (not_lt.mp fun hneg ↦ ?_) hlam_ne.symm
              apply hncol; rw [← hrange_p, collinear_iff_exists_forall_eq_smul_vadd]
              refine ⟨p 1, p 1 - p 0, fun x ⟨r, hr⟩ ↦ ?_⟩; subst hr
              have hge0 : 0 ≤ o.areaForm (p 1 - p 0) (p r - p 1) := by
                have h := isCyclicWeakConvex_edge_nonneg (by omega) hp_conv 0 r
                rwa [hrot0, show p r - p 0 = (p r - p 1) + (p 1 - p 0) by abel, map_add,
                  o.areaForm_apply_self, add_zero] at h
              have hge1 : 0 ≤ lam * o.areaForm (p 1 - p 0) (p r - p 1) := by
                have h := isCyclicWeakConvex_edge_nonneg (by omega) hp_conv 1 r
                rwa [hrot1, hlam_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
              obtain ⟨c, hc⟩ := exists_smul_of_areaForm_eq_zero he0_ne (by nlinarith)
              exact ⟨c, by rw [vadd_eq_add, add_comm]; exact eq_add_of_sub_eq' hc⟩
            exact ⟨mem_segment_of_sub_eq_pos_smul hlam_pos hlam_eq,
              dist_add_dist_of_sub_eq_pos_smul hlam_pos hlam_eq⟩
      obtain ⟨hp1_seg, hmerge⟩ := hp1_and_merge
      let q₁ : Fin (m₀ + 3) → E := p ∘ (1 : Fin (m₀ + 4)).succAbove
      have hq₁_conv : IsCyclicWeakConvex o q₁ := isCyclicWeakConvex_succAbove hp_conv 1
      have hs0 : (1 : Fin (m₀ + 4)).succAbove (0 : Fin (m₀ + 3)) = 0 := by
        ext; rw [Fin.val_succAbove]; simp
      have hs1 : (1 : Fin (m₀ + 4)).succAbove (1 : Fin (m₀ + 3)) = 2 := by
        ext; rw [Fin.val_succAbove]; simp [Nat.mod_eq_of_lt (show 2 < m₀ + 4 by omega)]
      have hrot0_3 : finRotate (m₀ + 3) 0 = 1 := Fin.ext (Fin.coe_finRotate_of_add_one_lt (by simp))
      have hhull_q₁ : convexHull ℝ (range q₁) = convexHull ℝ (range p) := by
        refine le_antisymm (convexHull_mono fun x ⟨k, hk⟩ ↦ ⟨_, hk⟩)
          (convexHull_min (fun x ⟨r, hr⟩ ↦ ?_) (convex_convexHull ℝ _))
        subst hr
        by_cases hr1 : r = 1
        · subst hr1
          exact (convex_convexHull ℝ _).segment_subset
            (subset_convexHull ℝ (range q₁) ⟨0, by dsimp [q₁]; rw [hs0]⟩)
            (subset_convexHull ℝ (range q₁) ⟨1, by dsimp [q₁]; rw [hs1]⟩) hp1_seg
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr1
          exact subset_convexHull ℝ (range q₁) ⟨k, rfl⟩
      have hncol_q₁ : ¬ Collinear ℝ (range q₁) := fun hcol ↦ hncol <| by
        rw [← hrange_p]
        exact (collinear_convexHull_of_collinear hcol).subset
          (by rw [hhull_q₁]; exact subset_convexHull ℝ (range p))
      have hper_q₁ : ∑ k : Fin (m₀ + 3), dist (q₁ k) (q₁ (finRotate (m₀ + 3) k)) =
          ∑ r : Fin (m₀ + 4), dist (p r) (p (finRotate (m₀ + 4) r)) := by
        have hsucc1 : (1 : Fin (m₀ + 4)) = (0 : Fin (m₀ + 3)).succ := rfl
        conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m₀ + 3)))]
        conv_rhs =>
          rw [Fin.sum_univ_succAbove _ (1 : Fin (m₀ + 4)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m₀ + 3)))]
        have h0q₁ : dist (q₁ 0) (q₁ (finRotate (m₀ + 3) 0)) = dist (p 0) (p 2) := by
          dsimp [q₁]; rw [hrot0_3, hs0, hs1]
        have h0p : dist (p ((1 : Fin (m₀ + 4)).succAbove 0))
            (p (finRotate (m₀ + 4) ((1 : Fin (m₀ + 4)).succAbove 0))) = dist (p 0) (p 1) := by
          rw [hs0, hrot0]
        have h1p : dist (p 1) (p (finRotate (m₀ + 4) 1)) = dist (p 1) (p 2) := by rw [hrot1]
        have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (m₀ + 3)),
              dist (q₁ k) (q₁ (finRotate (m₀ + 3) k)) =
            ∑ k ∈ Finset.univ.erase (0 : Fin (m₀ + 3)),
              dist (p ((1 : Fin (m₀ + 4)).succAbove k))
                (p (finRotate (m₀ + 4) ((1 : Fin (m₀ + 4)).succAbove k))) :=
          Finset.sum_congr rfl fun k hk ↦ by
            dsimp [q₁]; rw [hsucc1, Fin.finRotate_succ_succAbove_of_ne (Finset.mem_erase.mp hk).1]
        rw [h0q₁, h0p, h1p, hrest]; linarith
      obtain ⟨m', Q', hm'_le, hQ'_conv, hQ'_hull, hQ'_per, hQ'_seg⟩ :=
        ih (m₀ + 3) (by omega) q₁ (by omega) hq₁_conv hncol_q₁
      refine ⟨m', Q', by omega, hQ'_conv, by rw [hQ'_hull, hhull_q₁, hrange_p],
        by rw [hQ'_per, hper_q₁, hper_p], fun j ↦ ?_⟩
      obtain ⟨r, hr⟩ := ((finRotate (m₀ + 4)).surjective.iterate j1.val) j
      rw [show segment ℝ (q j) (q (finRotate (m₀ + 4) j)) =
        segment ℝ (p r) (p (finRotate (m₀ + 4) r)) by dsimp [p]; rw [finRotate_iterate_comm, hr]]
      have hseg0 : segment ℝ (p 0) (p 2) ⊆ Q'.boundary ℝ := by
        have h := hQ'_seg 0; dsimp [q₁] at h; rwa [hrot0_3, hs0, hs1] at h
      by_cases hr0 : r = 0
      · subst hr0; rw [hrot0]
        exact ((convex_segment (p 0) (p 2)).segment_subset
          (left_mem_segment ℝ _ _) hp1_seg).trans hseg0
      · by_cases hr1 : r = 1
        · subst hr1; rw [hrot1]
          exact ((convex_segment (p 0) (p 2)).segment_subset
            hp1_seg (right_mem_segment ℝ _ _)).trans hseg0
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hr1
          have hk0 : k ≠ 0 := fun h ↦ hr0 (by rw [h, hs0])
          have hsucc1 : (1 : Fin (m₀ + 4)) = (0 : Fin (m₀ + 3)).succ := rfl
          have h := hQ'_seg k; dsimp [q₁] at h
          rw [hsucc1] at h ⊢
          rwa [← Fin.finRotate_succ_succAbove_of_ne hk0] at h
    · push Not at hflat
      have hturn : ∀ j : Fin m,
          0 < o.areaForm (q j - q ((finRotate m).symm j)) (q (finRotate m j) - q j) := fun j ↦ by
        have h := isCyclicWeakConvex_edge_nonneg hm3 hq ((finRotate m).symm j) (finRotate m j)
        rw [(finRotate m).apply_symm_apply,
          show q (finRotate m j) - q ((finRotate m).symm j) =
            (q (finRotate m j) - q j) + (q j - q ((finRotate m).symm j)) by abel,
          map_add, o.areaForm_apply_self, add_zero] at h
        exact lt_of_le_of_ne h (Ne.symm (hflat j))
      let Q' : Polygon E m := ⟨q⟩
      refine ⟨m, Q', le_rfl,
        isStrictlyPosConvex_of_cyclicWeakConvex_of_pos_turns hm3 hq hturn, rfl, ?_,
        fun j x hx ↦ mem_iUnion.mpr
          ⟨j, by rw [Polygon.edgeSet, affineSegment_eq_segment]; exact hx⟩⟩
      rw [perimeter_def]; exact Finset.sum_congr rfl fun j _ ↦ edgeLength_def Q' j

private lemma exists_subseq_of_finite_range {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ (y : β) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k : ℕ, f (φ k) = y := by
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.mp hy
  have hex : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n = y := fun N ↦ by
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt N; exact ⟨n, hn_gt.le, hn_mem⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
    (fun _ prev ↦ Classical.choose (hex (prev + 1)))
  refine ⟨y, φ, strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hex (φ k + 1))).1, fun k ↦ ?_⟩
  cases k with
  | zero => exact (Classical.choose_spec (hex 0)).2
  | succ k => exact (Classical.choose_spec (hex (φ k + 1))).2

omit [Fact (finrank ℝ E = 2)] in
private lemma mem_segment_of_tendsto {a b x : E} {ak bk : ℕ → E}
    (ha : Tendsto ak atTop (𝓝 a)) (hb : Tendsto bk atTop (𝓝 b))
    (hseg : ∀ k : ℕ, x ∈ segment ℝ (ak k) (bk k)) : x ∈ segment ℝ a b := by
  have hseg' : ∀ k : ℕ, ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) • ak k + t • bk k = x := fun k ↦ by
    have h := hseg k; rwa [segment_eq_image] at h
  choose t ht_mem ht_eq using hseg'
  obtain ⟨t₀, ht₀, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ht_mem
  have hlim : Tendsto (fun k ↦ (1 - t (φ k)) • ak (φ k) + t (φ k) • bk (φ k)) atTop
      (𝓝 ((1 - t₀) • a + t₀ • b)) :=
    ((tendsto_const_nhds.sub hφ_lim).smul (ha.comp hφ_mono.tendsto_atTop)).add
      (hφ_lim.smul (hb.comp hφ_mono.tendsto_atTop))
  have hconst : (fun k ↦ (1 - t (φ k)) • ak (φ k) + t (φ k) • bk (φ k)) = fun _ ↦ x :=
    funext fun k ↦ ht_eq (φ k)
  rw [hconst] at hlim; rw [segment_eq_image]
  exact ⟨t₀, ht₀, (tendsto_nhds_unique tendsto_const_nhds hlim).symm⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ s.sup' hs (fun i ↦ f i k)) atTop (𝓝 (s.sup' hs g)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun k ↦ (Finset.cons a s ha).sup' _ (fun i ↦ f i k)) =
        fun k ↦ max (f a k) (s.sup' hs (fun i ↦ f i k)) := funext fun k ↦ Finset.sup'_cons hs _
    rw [hfun, Finset.sup'_cons hs]
    exact (h a (Finset.mem_cons_self a s)).max (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))

omit [Fact (finrank ℝ E = 2)] in
private lemma diam_convexHull_range_eq_sup' {m : ℕ} [Nonempty (Fin m)] (q : Fin m → E) :
    Metric.diam (convexHull ℝ (range q)) =
      (Finset.univ : Finset (Fin m × Fin m)).sup' Finset.univ_nonempty
        (fun p ↦ dist (q p.1) (q p.2)) := by
  rw [convexHull_diam]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le
      (le_trans dist_nonneg (Finset.le_sup' (f := fun p : Fin m × Fin m ↦ dist (q p.1) (q p.2))
        (Finset.mem_univ (Classical.arbitrary (Fin m), Classical.arbitrary (Fin m))))) ?_)
    (Finset.sup'_le _ _ fun p _ ↦
      Metric.dist_le_diam_of_mem (Set.finite_range q).isBounded ⟨p.1, rfl⟩ ⟨p.2, rfl⟩)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact Finset.le_sup' (f := fun p : Fin m × Fin m ↦ dist (q p.1) (q p.2)) (Finset.mem_univ (i, j))

private lemma exists_limit_circumscribed_of_seq {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    (Q : ℕ → Polygon E m) (hQ : ∀ r : ℕ, IsCircumscribedAbout o (Q r) C) :
    ∃ (φ : ℕ → ℕ) (m' : ℕ) (Q' : Polygon E m'), StrictMono φ ∧ m' ≤ m ∧
      IsCircumscribedAbout o Q' C ∧
      Tendsto (fun r ↦ (Q (φ r)).perimeter) atTop (𝓝 Q'.perimeter) ∧
      Tendsto (fun r ↦ Metric.diam ((Q (φ r)).hull ℝ)) atTop (𝓝 (Metric.diam (Q'.hull ℝ))) := by
  have hm3 : 3 ≤ m := (hQ 0).isStrictlyPosConvex.three_le
  have : NeZero m := ⟨by omega⟩
  have hcomp_pi : IsCompact (Set.univ.pi fun _ : Fin m ↦ starHull o C) :=
    isCompact_univ_pi fun _ ↦ by
      rw [starHull_def]
      exact (C.finite_vertexSet.union (Set.finite_range (starApex o C))).isCompact_convexHull ℝ
  obtain ⟨q, _, φ, hφ_mono, hφ_lim⟩ := hcomp_pi.tendsto_subseq
    (fun r j _ ↦ (hQ r).hull_subset_starHull hC hAng ((Q r).apply_mem_hull ℝ j))
  have hlim_j : ∀ j : Fin m, Tendsto (fun r ↦ Q (φ r) j) atTop (𝓝 (q j)) := fun j ↦
    (tendsto_pi_nhds.mp hφ_lim) j
  have hcont_area : Continuous (fun pq : E × E ↦ o.areaForm pq.1 pq.2) := by
    rw [show (fun pq : E × E ↦ o.areaForm pq.1 pq.2) =
      fun pq : E × E ↦ ⟪o.rightAngleRotation pq.1, pq.2⟫ from
        funext fun ⟨x, y⟩ ↦ areaForm_eq_inner_rightAngleRotation o x y]
    exact continuous_inner.comp
      ((o.rightAngleRotation.continuous.comp continuous_fst).prodMk continuous_snd)
  have hq_conv : IsCyclicWeakConvex o q := fun a b c hab hbc ↦
    ge_of_tendsto' (by
      simpa only [Function.comp_def] using (hcont_area.tendsto (q b - q a, q c - q a)).comp
        (((hlim_j b).sub (hlim_j a)).prodMk_nhds ((hlim_j c).sub (hlim_j a)))) fun r ↦
      isCyclicWeakConvex_of_isStrictlyPosConvex (hQ (φ r)).isStrictlyPosConvex a b c hab hbc
  have hC_on_seg : ∀ i : Fin n, ∃ j : Fin m, C i ∈ segment ℝ (q j) (q (finRotate m j)) := fun i ↦ by
    have hex_j : ∀ r : ℕ, ∃ j : Fin m,
        C i ∈ segment ℝ (Q (φ r) j) (Q (φ r) (finRotate m j)) := fun r ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp ((hQ (φ r)).vertex_mem_boundary i)
      exact ⟨j, by rwa [Polygon.edgeSet, affineSegment_eq_segment] at hj⟩
    choose f hf using hex_j
    obtain ⟨j, ψ, hψ_mono, hψ_eq⟩ := exists_subseq_of_finite_range f
    exact ⟨j, mem_segment_of_tendsto ((hlim_j j).comp hψ_mono.tendsto_atTop)
      ((hlim_j (finRotate m j)).comp hψ_mono.tendsto_atTop) fun k ↦ by
        simpa only [Function.comp_apply, hψ_eq k] using hf (ψ k)⟩
  have hC_sub_hull : C.hull ℝ ⊆ convexHull ℝ (range q) := convexHull_min (fun x ⟨i, hi⟩ ↦ by
    subst hi; obtain ⟨j, hj⟩ := hC_on_seg i
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ (range q) ⟨j, rfl⟩)
      (subset_convexHull ℝ (range q) ⟨finRotate m j, rfl⟩) hj) (convex_convexHull ℝ _)
  have hncol : ¬ Collinear ℝ (range q) := fun hcol ↦ by
    have : NeZero n := ⟨by have := hC.three_le; omega⟩
    have hC_col : Collinear ℝ ({C ((finRotate n).symm 0), C 0, C (finRotate n 0)} : Set E) :=
      (collinear_convexHull_of_collinear hcol).subset fun x hx ↦ hC_sub_hull <| by
        rcases hx with rfl | rfl | rfl <;> exact C.apply_mem_hull ℝ _
    have hpos := areaForm_edgeVec_prev_self_pos hC 0
    rw [edgeVec_def, edgeVec_def, (finRotate n).apply_symm_apply, vsub_eq_sub, vsub_eq_sub] at hpos
    have hne : o.areaForm (C 0 -ᵥ C ((finRotate n).symm 0))
        (C (finRotate n 0) -ᵥ C ((finRotate n).symm 0)) ≠ 0 := by
      rw [vsub_eq_sub, vsub_eq_sub, show C (finRotate n 0) - C ((finRotate n).symm 0) =
        (C (finRotate n 0) - C 0) + (C 0 - C ((finRotate n).symm 0)) by abel,
        map_add, o.areaForm_apply_self, add_zero]; exact hpos.ne'
    exact (affineIndependent_iff_not_collinear_set.mp
      ((o.areaForm_ne_zero_iff_affineIndependent _ _ _).mp hne)) hC_col
  obtain ⟨m', Q', hm'_le, hQ'_conv, hQ'_hull, hQ'_per, hQ'_seg⟩ :=
    reduce_cyclicWeakConvex m q hm3 hq_conv hncol
  refine ⟨φ, m', Q', hφ_mono, hm'_le,
    ⟨hQ'_conv, fun i ↦ by obtain ⟨j, hj⟩ := hC_on_seg i; exact hQ'_seg j hj⟩, ?_, ?_⟩
  · rw [hQ'_per, show (fun r ↦ (Q (φ r)).perimeter) =
      fun r ↦ ∑ j : Fin m, dist (Q (φ r) j) (Q (φ r) (finRotate m j)) from funext fun r ↦ by
        rw [perimeter_def]; exact Finset.sum_congr rfl fun j _ ↦ edgeLength_def (Q (φ r)) j]
    exact tendsto_finset_sum_real Finset.univ fun j _ ↦ (hlim_j j).dist (hlim_j (finRotate m j))
  · rw [hQ'_hull, diam_convexHull_range_eq_sup' q,
      show (fun r ↦ Metric.diam ((Q (φ r)).hull ℝ)) =
        fun r ↦ (Finset.univ : Finset (Fin m × Fin m)).sup' Finset.univ_nonempty
          (fun p ↦ dist (Q (φ r) p.1) (Q (φ r) p.2)) from
            funext fun r ↦ diam_convexHull_range_eq_sup' (Q (φ r))]
    exact tendsto_finset_sup' Finset.univ_nonempty fun p _ ↦ (hlim_j p.1).dist (hlim_j p.2)

private def castPolygon {m₁ m₂ : ℕ} (h : m₁ = m₂) (Q : Polygon E m₁) : Polygon E m₂ := h ▸ Q

private lemma castPolygon_isCircumscribedAbout {o : Orientation ℝ E (Fin 2)} {m₁ m₂ n : ℕ}
    (h : m₁ = m₂) {Q : Polygon E m₁} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C) :
    IsCircumscribedAbout o (castPolygon h Q) C := by subst h; exact hQ

private lemma exists_extremal_circumscribed {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (F : ∀ {m : ℕ}, Polygon E m → ℝ)
    (hF_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (Q : Polygon E m₁), F (castPolygon h Q) = F Q)
    (hF_bdd : BddAbove {v : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsCircumscribedAbout o Q C ∧ F Q = v})
    (hF_red : ∀ {m : ℕ} {Q : Polygon E m}, IsCircumscribedAbout o Q C →
      ∃ (m' : ℕ) (Q' : Polygon E m'), m' ≤ n ∧ IsCircumscribedAbout o Q' C ∧ F Q ≤ F Q')
    (hF_lim : ∀ {m : ℕ} (Q : ℕ → Polygon E m), (∀ r, IsCircumscribedAbout o (Q r) C) →
      ∃ (φ : ℕ → ℕ) (m' : ℕ) (Q' : Polygon E m'), StrictMono φ ∧ m' ≤ m ∧
        IsCircumscribedAbout o Q' C ∧ Tendsto (fun r ↦ F (Q (φ r))) atTop (𝓝 (F Q'))) :
    ∃ (m : ℕ) (Q : Polygon E m), m ≤ n ∧ IsCircumscribedAbout o Q C ∧
      ∀ (m' : ℕ) (Q' : Polygon E m'), IsCircumscribedAbout o Q' C → F Q' ≤ F Q := by
  let S := {v : ℝ | ∃ (m : ℕ) (Q : Polygon E m), IsCircumscribedAbout o Q C ∧ F Q = v}
  have hS_ne : S.Nonempty := ⟨F C, n, C, IsCircumscribedAbout.self hC, rfl⟩
  let M := sSup S
  have hex : ∀ r : ℕ, ∃ (m : ℕ) (Q : Polygon E m), m ≤ n ∧ IsCircumscribedAbout o Q C ∧
      M - 1 / ((r : ℝ) + 1) < F Q := fun r ↦ by
    have hlt : M - 1 / ((r : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨m₀, Q₀, hQ₀, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    obtain ⟨m, Q, hm_le, hQ, hF_le⟩ := hF_red hQ₀
    exact ⟨m, Q, hm_le, hQ, lt_of_lt_of_le hv_gt hF_le⟩
  choose ms Qs hms_le hQs_circ hQs_gt using hex
  obtain ⟨m₀_fin, ψ, hψ_mono, hψ_eq⟩ :=
    exists_subseq_of_finite_range (fun r : ℕ ↦ (⟨ms r, Nat.lt_succ_of_le (hms_le r)⟩ : Fin (n + 1)))
  have hms_eq : ∀ k : ℕ, ms (ψ k) = m₀_fin.val := fun k ↦ congrArg Fin.val (hψ_eq k)
  let Qseq : ℕ → Polygon E m₀_fin.val := fun k ↦ castPolygon (hms_eq k) (Qs (ψ k))
  have hQseq_circ : ∀ k : ℕ, IsCircumscribedAbout o (Qseq k) C := fun k ↦
    castPolygon_isCircumscribedAbout (hms_eq k) (hQs_circ (ψ k))
  obtain ⟨φ, m', Q', hφ_mono, hm'_le, hQ'_circ, hF_tend⟩ := hF_lim Qseq hQseq_circ
  have hgt_M : ∀ k : ℕ, M - 1 / ((k : ℝ) + 1) < F (Qseq (φ k)) := fun k ↦ by
    have hk_le : (k : ℝ) ≤ (ψ (φ k) : ℝ) := by exact_mod_cast (hψ_mono.comp hφ_mono).id_le k
    have hinv : 1 / ((ψ (φ k) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hgt := hQs_gt (ψ (φ k)); rw [← hF_cast (hms_eq (φ k))] at hgt; linarith
  have hlow_lim : Tendsto (fun k : ℕ ↦ M - 1 / ((k : ℝ) + 1)) atTop (𝓝 M) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hQ'_eq : F Q' = M := tendsto_nhds_unique hF_tend
    (tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds (fun k ↦ (hgt_M k).le)
      fun k ↦ le_csSup hF_bdd ⟨m₀_fin.val, Qseq (φ k), hQseq_circ (φ k), rfl⟩)
  refine ⟨m', Q', by have := m₀_fin.isLt; omega, hQ'_circ, fun m'' Q'' hQ'' ↦ ?_⟩
  rw [hQ'_eq]; exact le_csSup hF_bdd ⟨m'', Q'', hQ'', rfl⟩

/-- **Attainment of `P(C)`** (line 408 of `arXiv:2101.03061v3`): for every strictly positively
convex `n`-gon `C` satisfying `HasConsecAngleSumGtPi C`, there exist `m ≤ n` and a convex
`m`-gon `Q` attaining the maximum perimeter among all convex polygons circumscribed about `C`. -/
theorem exists_isMaxPerimeterCircumscribed {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    ∃ (m : ℕ) (Q : Polygon E m), m ≤ n ∧ IsMaxPerimeterCircumscribed o Q C := by
  have hbdd : BddAbove {v : ℝ | ∃ (m : ℕ) (Q : Polygon E m),
      IsCircumscribedAbout o Q C ∧ Q.perimeter = v} := by
    convert bddAbove_circumscribedPerimeterSet hC hAng using 1
    ext v; exact (mem_circumscribedPerimeterSet_iff o C).symm
  obtain ⟨m, Q, hm_le, hQ_circ, hQ_max⟩ := exists_extremal_circumscribed hC
    (fun {m} Q ↦ Q.perimeter) (fun h Q ↦ by subst h; rfl) hbdd
    (fun hQ ↦ let ⟨m', Q', hm', hQ', _, hper, _, _⟩ :=
      exists_circumscribed_sides_contain_vertex hC hAng hQ; ⟨m', Q', hm', hQ', hper⟩)
    (fun Q hQ ↦ let ⟨φ, m', Q', hφ, hm', hQ', hper, _⟩ :=
      exists_limit_circumscribed_of_seq hC hAng Q hQ; ⟨φ, m', Q', hφ, hm', hQ', hper⟩)
  exact ⟨m, Q, hm_le, (isMaxPerimeterCircumscribed_def o Q C).mpr ⟨hQ_circ, hQ_max⟩⟩

/-- Any maximum-perimeter circumscribed polygon achieves `maxCircumscribedPerimeter o C`. -/
theorem IsMaxPerimeterCircumscribed.perimeter_eq_maxCircumscribedPerimeter
    {o : Orientation ℝ E (Fin 2)} {m n : ℕ} {Q : Polygon E m} {C : Polygon E n}
    (hQ : IsMaxPerimeterCircumscribed o Q C) :
    Q.perimeter = maxCircumscribedPerimeter o C := by
  have hQ' := (isMaxPerimeterCircumscribed_def o Q C).mp hQ
  have hmem : Q.perimeter ∈ circumscribedPerimeterSet o C :=
    (mem_circumscribedPerimeterSet_iff o C).mpr ⟨m, Q, hQ'.1, rfl⟩
  have hle : ∀ p ∈ circumscribedPerimeterSet o C, p ≤ Q.perimeter := fun p hp ↦ by
    obtain ⟨m', Q', hQ'c, rfl⟩ := (mem_circumscribedPerimeterSet_iff o C).mp hp
    exact hQ'.2 m' Q' hQ'c
  rw [maxCircumscribedPerimeter_def]
  exact le_antisymm (le_csSup ⟨Q.perimeter, hle⟩ hmem) (csSup_le ⟨Q.perimeter, hmem⟩ hle)

/-- **Attainment of maximum circumscribed diameter with `m ≤ n` sides** (line 404 of
`arXiv:2101.03061v3`): for every strictly positively convex `n`-gon `C` satisfying
`HasConsecAngleSumGtPi C`, there exist `m ≤ n` and a convex `m`-gon `Q` attaining the maximum
diameter among all convex polygons circumscribed about `C`. -/
theorem exists_isMaxDiameterCircumscribed_le {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    ∃ (m : ℕ) (Q : Polygon E m), m ≤ n ∧ IsMaxDiameterCircumscribed o Q C := by
  have hbdd : BddAbove {v : ℝ | ∃ (m : ℕ) (Q : Polygon E m),
      IsCircumscribedAbout o Q C ∧ Metric.diam (Q.hull ℝ) = v} := by
    convert bddAbove_circumscribedDiameterSet hC hAng using 1
    ext v; exact (mem_circumscribedDiameterSet_iff o C).symm
  obtain ⟨m, Q, hm_le, hQ_circ, hQ_max⟩ := exists_extremal_circumscribed hC
    (fun {m} Q ↦ Metric.diam (Q.hull ℝ)) (fun h Q ↦ by subst h; rfl) hbdd
    (fun hQ ↦ let ⟨m', Q', hm', hQ', _, _, hdiam, _⟩ :=
      exists_circumscribed_sides_contain_vertex hC hAng hQ; ⟨m', Q', hm', hQ', hdiam⟩)
    (fun Q hQ ↦ let ⟨φ, m', Q', hφ, hm', hQ', _, hdiam⟩ :=
      exists_limit_circumscribed_of_seq hC hAng Q hQ; ⟨φ, m', Q', hφ, hm', hQ', hdiam⟩)
  exact ⟨m, Q, hm_le, (isMaxDiameterCircumscribed_def o Q C).mpr ⟨hQ_circ, hQ_max⟩⟩

/-- Any maximum-diameter circumscribed polygon achieves `maxCircumscribedDiameter o C`. -/
theorem IsMaxDiameterCircumscribed.diam_eq_maxCircumscribedDiameter
    {o : Orientation ℝ E (Fin 2)} {m n : ℕ} {Q : Polygon E m} {C : Polygon E n}
    (hQ : IsMaxDiameterCircumscribed o Q C) :
    Metric.diam (Q.hull ℝ) = maxCircumscribedDiameter o C := by
  have hQ' := (isMaxDiameterCircumscribed_def o Q C).mp hQ
  have hmem : Metric.diam (Q.hull ℝ) ∈ circumscribedDiameterSet o C :=
    (mem_circumscribedDiameterSet_iff o C).mpr ⟨m, Q, hQ'.1, rfl⟩
  have hle : ∀ d ∈ circumscribedDiameterSet o C, d ≤ Metric.diam (Q.hull ℝ) := fun d hd ↦ by
    obtain ⟨m', Q', hQ'c, rfl⟩ := (mem_circumscribedDiameterSet_iff o C).mp hd
    exact hQ'.2 m' Q' hQ'c
  rw [maxCircumscribedDiameter_def]
  exact le_antisymm (le_csSup ⟨Metric.diam (Q.hull ℝ), hle⟩ hmem)
    (csSup_le ⟨Metric.diam (Q.hull ℝ), hmem⟩ hle)

end Attainment

end Papers.arxiv_2101_03061
