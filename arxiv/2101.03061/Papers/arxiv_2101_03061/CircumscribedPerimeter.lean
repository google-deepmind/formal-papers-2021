module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.CircumscribedRotation

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Maximum-Perimeter Circumscribed Polygons and Theorem 5

Formalization of Section 4.1 (``) of Csenge Lili Ködmön and Zsolt Lángi,
"Extremal convex polygons inscribed in a given convex polygon" (`arXiv:2101.03061v3`), proving the
sharp two-vertex-per-side characterization, the vertex-count bound `m ≤ n`, and Theorem 5.

## Main declarations

* `card_vertices_on_side_le_two`: every side of a convex polygon circumscribed about `C` contains
  at most two vertices of `C`.
* `IsMaxPerimeterCircumscribed.two_vertices_on_side`: every side of a maximum-perimeter convex
  polygon circumscribed about `C` contains exactly two vertices of `C` (an entire edge of `C`).
* `IsMaxPerimeterCircumscribed.vertex_count_le`: every maximum-perimeter convex polygon
  circumscribed about a strictly positively convex `n`-gon `C` has `m ≤ n` vertices (line 404).
* `thm_circum_perim`: exact formalization of Theorem 5 (``): every side
  contains at least one and at most two vertices of `C`, and any unique vertex `C k` on side `j`
  satisfies `dist (Q j) (C k) * Real.cot (interiorAngleAt Q j) =
  dist (Q (finRotate m j)) (C k) * Real.cot (interiorAngleAt Q (finRotate m j))`.

## Source correspondence

* `arxiv_re_revised.tex` (``, Section 4.1,
  lines 404–440):
  - Vertex-count bound `m ≤ n` (line 404): `IsMaxPerimeterCircumscribed.vertex_count_le`.
  - Theorem 5 (``, lines 411–417): `card_vertices_on_side_le_two`,
    `IsMaxPerimeterCircumscribed.two_vertices_on_side`, `thm_circum_perim`.

## Formalization notes

* In `arXiv:2101.03061v3`, proof of Theorem 5 (``, lines 434–438), the
  paper claims strict concavity of the rotating-line objective; as established in
  `CircumscribedRotation`, both the stated side-length objective and the true total perimeter
  contribution are strictly convex on `(0, π)`. Consequently, no side of a maximum-perimeter
  circumscribed polygon can contain a unique vertex of `C`
  (`IsMaxPerimeterCircumscribed.two_vertices_on_side`), so every side contains an entire edge of
  `C` and the conditional equality (`eq:circum_perim`) in `thm_circum_perim` holds vacuously.
-/

public section

open Module Set Polygon
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

section MaximumPerimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

/-- Every closed side of a convex polygon circumscribed about a strictly positively convex polygon
`C` contains at most two vertices of `C` (and if it contains two, they are consecutive vertices of
`C`). -/
theorem card_vertices_on_side_le_two {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (_hQ : IsCircumscribedAbout o Q C) (j : Fin m)
    [DecidablePred fun k : Fin n ↦ C k ∈ segment ℝ (Q j) (Q (finRotate m j))] :
    (Finset.univ.filter fun k : Fin n ↦ C k ∈ segment ℝ (Q j) (Q (finRotate m j))).card ≤ 2 := by
  let S := Finset.univ.filter fun k : Fin n ↦ C k ∈ segment ℝ (Q j) (Q (finRotate m j))
  by_contra hgt
  push Not at hgt
  have hS : 2 < S.card := hgt
  obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ :
      ∃ k₁ ∈ S, ∃ k₂ ∈ S, ∃ k₃ ∈ S, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
    obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨k₂, hk₂, h21⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) k₁
    have hcard_erase : 0 < ((S.erase k₁).erase k₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h21, hk₂⟩),
        Finset.card_erase_of_mem hk₁]; omega
    obtain ⟨k₃, hk₃⟩ := Finset.card_pos.mp hcard_erase
    simp only [Finset.mem_erase] at hk₃
    exact ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃.2.2, h21.symm, hk₃.2.1.symm, hk₃.1.symm⟩
  have hcol : Collinear ℝ ({C k₁, C k₂, C k₃} : Set E) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨Q j, Q (finRotate m j) - Q j, fun x hx ↦ ?_⟩
    have hmem_seg : x ∈ segment ℝ (Q j) (Q (finRotate m j)) := by
      rcases hx with rfl | rfl | rfl
      · exact (Finset.mem_filter.mp hk₁).2
      · exact (Finset.mem_filter.mp hk₂).2
      · exact (Finset.mem_filter.mp hk₃).2
    rw [segment_eq_image] at hmem_seg
    obtain ⟨t, _, rfl⟩ := hmem_seg
    exact ⟨t, by dsimp only; rw [vadd_eq_add]; module⟩
  have ha_ne : o.areaForm (C k₂ - C k₁) (C k₃ - C k₁) ≠ 0 := by
    have hpos_of_lt : ∀ a b c : Fin n, a < b → b < c →
        0 < o.areaForm (C b - C a) (C c - C a) := by
      intro a b c hab hbc
      have : NeZero n := ⟨by have := hC.three_le; omega⟩
      let C' := (Polygon.rotate^[a.val]) C
      have hC' : C'.IsStrictlyPosConvex o := isStrictlyPosConvex_rotate_iterate a.val hC
      have h0 : (finRotate n)^[a.val] ⟨0, by have := hC.three_le; omega⟩ = a := by
        rw [finRotate_iterate_apply, show (⟨0, by have := hC.three_le; omega⟩ : Fin n) = 0 from rfl,
          zero_add]
        ext; simp [Nat.mod_eq_of_lt a.isLt]
      let b' : Fin n := ⟨b.val - a.val, by omega⟩
      let c' : Fin n := ⟨c.val - a.val, by omega⟩
      have hb' : (finRotate n)^[a.val] b' = b := by
        rw [finRotate_iterate_apply]; ext; simp only [Fin.val_add, b']
        rw [Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Fin.le_def.mp hab.le),
          Nat.mod_eq_of_lt b.isLt]
      have hc' : (finRotate n)^[a.val] c' = c := by
        rw [finRotate_iterate_apply]; ext; simp only [Fin.val_add, c']
        rw [Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Fin.le_def.mp (hab.trans hbc).le),
          Nat.mod_eq_of_lt c.isLt]
      obtain ⟨m', rfl⟩ : ∃ m', n = m' + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
      have hpos := hC'.areaForm_vsub_zero_pos (a := b') (b := c')
        (by dsimp [b']; exact Nat.sub_pos_of_lt (Fin.lt_def.mp hab))
        (by rw [Fin.lt_def]; dsimp [b', c']; have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbc;
            omega)
      rw [vsub_eq_sub, vsub_eq_sub, rotate_iterate_apply, rotate_iterate_apply,
        rotate_iterate_apply, hb', hc', show (0 : Fin (m' + 3)) = ⟨0, by omega⟩ from rfl, h0]
        at hpos
      exact hpos
    rcases lt_or_gt_of_ne h12 with h12' | h21'
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact (hpos_of_lt k₁ k₂ k₃ h12' h23').ne'
      · rcases lt_or_gt_of_ne h13 with h13' | h31'
        · rw [o.areaForm_swap]; exact neg_ne_zero.mpr (hpos_of_lt k₁ k₃ k₂ h13' h32').ne'
        · have heq : o.areaForm (C k₂ - C k₁) (C k₃ - C k₁) =
              o.areaForm (C k₁ - C k₃) (C k₂ - C k₃) := by
            rw [show C k₂ - C k₁ = (C k₂ - C k₃) - (C k₁ - C k₃) by abel,
              show C k₃ - C k₁ = -(C k₁ - C k₃) by abel, map_sub, LinearMap.sub_apply,
              map_neg, map_neg, o.areaForm_apply_self, neg_zero, sub_zero, o.areaForm_swap,
              neg_neg]
          rw [heq]; exact (hpos_of_lt k₃ k₁ k₂ h31' h12').ne'
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · have heq : o.areaForm (C k₂ - C k₁) (C k₃ - C k₁) =
            -o.areaForm (C k₁ - C k₂) (C k₃ - C k₂) := by
          rw [show C k₂ - C k₁ = -(C k₁ - C k₂) by abel,
            show C k₃ - C k₁ = (C k₃ - C k₂) - (C k₁ - C k₂) by abel, map_neg,
            LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero]
        rw [heq]; exact neg_ne_zero.mpr (hpos_of_lt k₂ k₁ k₃ h21' h13').ne'
      · rcases lt_or_gt_of_ne h23 with h23' | h32'
        · have heq : o.areaForm (C k₂ - C k₁) (C k₃ - C k₁) =
              o.areaForm (C k₃ - C k₂) (C k₁ - C k₂) := by
            rw [show C k₂ - C k₁ = -(C k₁ - C k₂) by abel,
              show C k₃ - C k₁ = (C k₃ - C k₂) - (C k₁ - C k₂) by abel, map_neg,
              LinearMap.neg_apply, map_sub, o.areaForm_apply_self, sub_zero, o.areaForm_swap,
              neg_neg]
          rw [heq]; exact (hpos_of_lt k₂ k₃ k₁ h23' h31').ne'
        · have heq : o.areaForm (C k₂ - C k₁) (C k₃ - C k₁) =
              -o.areaForm (C k₂ - C k₃) (C k₁ - C k₃) := by
            rw [show C k₂ - C k₁ = (C k₂ - C k₃) - (C k₁ - C k₃) by abel,
              show C k₃ - C k₁ = -(C k₁ - C k₃) by abel, map_sub, LinearMap.sub_apply,
              map_neg, map_neg, o.areaForm_apply_self, neg_zero, sub_zero]
          rw [heq]; exact neg_ne_zero.mpr (hpos_of_lt k₃ k₂ k₁ h32' h21').ne'
  have hind : AffineIndependent ℝ ![C k₁, C k₂, C k₃] :=
    (o.areaForm_ne_zero_iff_affineIndependent (C k₁) (C k₂) (C k₃)).mp
      (by simpa [vsub_eq_sub] using ha_ne)
  exact (affineIndependent_iff_not_collinear_set.mp hind) hcol

private lemma areaForm_unit_neg_prev_pos {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) (i0 : Fin m) :
    0 < o.areaForm (‖Q.edgeVec i0‖⁻¹ • Q.edgeVec i0)
      (‖Q.edgeVec ((finRotate m).symm i0)‖⁻¹ • (-Q.edgeVec ((finRotate m).symm i0))) := by
  have he0 : Q.edgeVec i0 ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges i0).symm
  have hem : Q.edgeVec ((finRotate m).symm i0) ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges ((finRotate m).symm i0)).symm
  rw [map_smul, map_smul, LinearMap.smul_apply, map_neg, smul_eq_mul, smul_eq_mul,
    o.areaForm_swap (Q.edgeVec i0) (Q.edgeVec ((finRotate m).symm i0)), neg_neg]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hem))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr he0)) (areaForm_edgeVec_prev_self_pos hQ i0))

private lemma areaForm_unit_next_pos {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) (i0 : Fin m) :
    0 < o.areaForm (‖Q.edgeVec i0‖⁻¹ • Q.edgeVec i0)
      (‖Q.edgeVec (finRotate m i0)‖⁻¹ • Q.edgeVec (finRotate m i0)) := by
  have he0 : Q.edgeVec i0 ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges i0).symm
  have he1 : Q.edgeVec (finRotate m i0) ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hQ.isWeaklyPosConvex.hasNondegenerateEdges (finRotate m i0)).symm
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr he1))
    (mul_pos (inv_pos.mpr (norm_pos_iff.mpr he0)) (areaForm_edgeVec_self_next_pos hQ i0))

omit [Fact (finrank ℝ E = 2)] in
private lemma norm_add_smul_unit_eq {e : E} (he : e ≠ 0) {t : ℝ} (ht : 0 < ‖e‖ + t) :
    ‖e + t • (‖e‖⁻¹ • e)‖ = ‖e‖ + t := by
  have hvec : e + t • (‖e‖⁻¹ • e) = (‖e‖ + t) • (‖e‖⁻¹ • e) := by
    rw [add_smul, smul_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he), one_smul]
  rw [hvec, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht, abs_inv,
    abs_of_pos (norm_pos_iff.mpr he), inv_mul_cancel₀ (norm_ne_zero_iff.mpr he), mul_one]

/-- Pushing edge `0` of `Q` slightly outward parallel to itself strictly increases perimeter while
preserving convexity and keeping every vertex of `C` not in `openSegment ℝ (Q 0) (Q 1)` on the
boundary of the perturbed polygon. -/
private lemma not_no_vertex_in_openSegment_zero {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsMaxPerimeterCircumscribed o Q C)
    (hno : ∀ (i0 : Fin m), i0.val = 0 →
      ∀ k : Fin n, C k ∉ openSegment ℝ (Q i0) (Q (finRotate m i0))) : False := by
  have hQ' := (isMaxPerimeterCircumscribed_def o Q C).mp hQ
  have hQcirc : IsCircumscribedAbout o Q C := hQ'.1
  have hQmax := hQ'.2
  have hQconv := hQcirc.isStrictlyPosConvex
  have hm3 : 3 ≤ m := hQconv.three_le
  have : NeZero m := ⟨by omega⟩
  let i0 : Fin m := ⟨0, by omega⟩
  have hno0 : ∀ k : Fin n, C k ∉ openSegment ℝ (Q i0) (Q (finRotate m i0)) := hno i0 rfl
  let i1 : Fin m := finRotate m i0
  let im : Fin m := (finRotate m).symm i0
  have him_rot : finRotate m im = i0 := (finRotate m).apply_symm_apply i0
  have he0_ne : Q.edgeVec i0 ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges i0).symm
  have hem_ne : Q.edgeVec im ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges im).symm
  have he1_ne : Q.edgeVec i1 ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges i1).symm
  let u0 : E := ‖Q.edgeVec i0‖⁻¹ • Q.edgeVec i0
  let v0 : E := ‖Q.edgeVec im‖⁻¹ • (-Q.edgeVec im)
  let v1 : E := ‖Q.edgeVec i1‖⁻¹ • Q.edgeVec i1
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp [u0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr he0_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he0_ne)]
  have hv0_norm : ‖v0‖ = 1 := by
    dsimp [v0]; rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hem_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hem_ne)]
  have hv1_norm : ‖v1‖ = 1 := by
    dsimp [v1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr he1_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he1_ne)]
  have hs0_pos : 0 < o.areaForm u0 v0 := areaForm_unit_neg_prev_pos hQconv i0
  have hs1_pos : 0 < o.areaForm u0 v1 := areaForm_unit_next_pos hQconv i0
  let s0 : ℝ := o.areaForm u0 v0
  let c0 : ℝ := ⟪u0, v0⟫
  let s1 : ℝ := o.areaForm u0 v1
  let c1 : ℝ := ⟪-u0, v1⟫
  have hsc0 : c0 ^ 2 + s0 ^ 2 = 1 := inner_sq_add_areaForm_sq_of_unit hu0_norm hv0_norm
  have hsc1 : c1 ^ 2 + s1 ^ 2 = 1 := by
    have h := inner_sq_add_areaForm_sq_of_unit (o := o) (u := -u0) (v := v1)
      (by rwa [norm_neg]) hv1_norm
    rw [map_neg, LinearMap.neg_apply, neg_sq] at h
    exact h
  have h1c0_pos : 0 < 1 + c0 := by nlinarith
  have h1c1_pos : 0 < 1 + c1 := by nlinarith
  let Qp : ℝ → Polygon E m := fun d ↦
    ⟨fun k : Fin m ↦
      if k = i0 then Q i0 - (d / s0) • v0
      else if k = i1 then Q i1 - (d / s1) • v1
      else Q k⟩
  have hQp0 : ∀ d : ℝ, Qp d i0 = Q i0 - (d / s0) • v0 := fun d ↦ by simp [Qp]
  have hQp1 : ∀ d : ℝ, Qp d i1 = Q i1 - (d / s1) • v1 := fun d ↦ by
    have hne : i1 ≠ i0 := finRotate_ne_self_of_three_le hm3 i0
    simp [Qp, hne]
  have hQp_other : ∀ d : ℝ, ∀ k : Fin m, k ≠ i0 → k ≠ i1 → Qp d k = Q k := fun d k h0 h1 ↦ by
    simp [Qp, h0, h1]
  have hQp_zero : Qp 0 = Q := by
    ext k
    by_cases h0 : k = i0
    · subst h0; simp [hQp0]
    · by_cases h1 : k = i1
      · subst h1; simp [hQp1]
      · exact hQp_other 0 k h0 h1
  have hQp_cont : ∀ k : Fin m, ContinuousAt (fun d : ℝ ↦ Qp d k) 0 := fun k ↦ by
    by_cases h0 : k = i0
    · subst h0; simp only [hQp0]; fun_prop
    · by_cases h1 : k = i1
      · subst h1; simp only [hQp1]; fun_prop
      · simp only [hQp_other _ k h0 h1]; exact continuousAt_const
  obtain ⟨δ, hδ_pos, hδ_conv⟩ := exists_pos_isStrictlyPosConvex_of_continuousAt
    (P := Qp) (hQp_zero.symm ▸ hQconv) hQp_cont
  let L0 := ‖Q.edgeVec i0‖
  have hL0_pos : 0 < L0 := norm_pos_iff.mpr he0_ne
  let d : ℝ := min (δ / 2) (L0 / (2 * (|c0 / s0| + |c1 / s1| + 1)))
  have hd_pos : 0 < d := lt_min (by linarith) (div_pos hL0_pos (by positivity))
  have hd_lt : |d| < δ := by
    rw [abs_of_pos hd_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hQp_conv : (Qp d).IsStrictlyPosConvex o := hδ_conv d hd_lt
  have hQp_circ : IsCircumscribedAbout o (Qp d) C := by
    refine ⟨hQp_conv, fun k ↦ ?_⟩
    have hbd := hQcirc.vertex_mem_boundary k
    rw [Polygon.boundary, mem_iUnion] at hbd
    obtain ⟨r, hr⟩ := hbd
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hr
    have hr_ne0 : r ≠ i0 ∨ C k = Q i0 ∨ C k = Q i1 := by
      by_cases hr0 : r = i0
      · subst hr0
        by_cases hk0 : C k = Q i0
        · exact Or.inr (Or.inl hk0)
        · by_cases hk1 : C k = Q i1
          · exact Or.inr (Or.inr hk1)
          · exfalso
            apply hno0 k
            rw [openSegment_eq_image]
            rw [segment_eq_image] at hr
            rcases hr with ⟨t, ⟨ht0, ht1⟩, htk⟩
            have ht_ne0 : t ≠ 0 := by rintro rfl; apply hk0; rw [← htk]; module
            have ht_ne1 : t ≠ 1 := by rintro rfl; apply hk1; rw [← htk]; module
            exact ⟨t, ⟨lt_of_le_of_ne ht0 ht_ne0.symm, lt_of_le_of_ne ht1 ht_ne1⟩, htk⟩
      · exact Or.inl hr0
    have hseg_im : segment ℝ (Q im) (Q i0) ⊆ segment ℝ (Qp d im) (Qp d i0) := by
      have him_ne0 : im ≠ i0 := finRotate_symm_ne_self_of_three_le hm3 i0
      have him_ne1 : im ≠ i1 := (finRotate_ne_symm_of_three_le hm3 i0).symm
      rw [hQp_other d im him_ne0 him_ne1, hQp0]
      have hQi0_mem : Q i0 ∈ segment ℝ (Q im) (Q i0 - (d / s0) • v0) := by
        have hv0_eq : v0 = ‖Q.edgeVec im‖⁻¹ • (Q im - Q i0) := by
          dsimp [v0]; rw [edgeVec_def, him_rot, vsub_eq_sub, neg_sub]
        have hlen : 0 < ‖Q.edgeVec im‖ := norm_pos_iff.mpr hem_ne
        let α : ℝ := d / (s0 * ‖Q.edgeVec im‖)
        have hα_pos : 0 < α := div_pos hd_pos (mul_pos hs0_pos hlen)
        rw [segment_eq_image]
        refine ⟨1 / (1 + α), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [hv0_eq, smul_smul, show d / s0 * ‖Q.edgeVec im‖⁻¹ = α by dsimp [α]; ring]
        have h1α : 1 + α ≠ 0 := by linarith
        calc (1 - 1 / (1 + α)) • Q im + (1 / (1 + α)) • (Q i0 - α • (Q im - Q i0))
            = (1 - 1 / (1 + α) - α / (1 + α)) • Q im + ((1 + α) / (1 + α)) • Q i0 := by module
          _ = Q i0 := by
                have hc1 : 1 - 1 / (1 + α) - α / (1 + α) = 0 := by field_simp [h1α]; ring
                rw [hc1, div_self h1α, zero_smul, one_smul, zero_add]
      exact (convex_segment (Q im) (Q i0 - (d / s0) • v0)).segment_subset
        (left_mem_segment ℝ _ _) hQi0_mem
    have hseg_i1 : segment ℝ (Q i1) (Q (finRotate m i1)) ⊆
        segment ℝ (Qp d i1) (Qp d (finRotate m i1)) := by
      have hi2_ne0 : finRotate m i1 ≠ i0 := fun h ↦
        TauCeti.add_one_add_one_ne_self hm3 i0 (by simpa [i1, finRotate_apply, add_assoc] using h)
      have hi2_ne1 : finRotate m i1 ≠ i1 := finRotate_ne_self_of_three_le hm3 i1
      rw [hQp_other d (finRotate m i1) hi2_ne0 hi2_ne1, hQp1]
      have hQi1_mem : Q i1 ∈ segment ℝ (Q i1 - (d / s1) • v1) (Q (finRotate m i1)) := by
        have hv1_eq : v1 = ‖Q.edgeVec i1‖⁻¹ • (Q (finRotate m i1) - Q i1) := by
          dsimp [v1]; rw [edgeVec_def, vsub_eq_sub]
        have hlen : 0 < ‖Q.edgeVec i1‖ := norm_pos_iff.mpr he1_ne
        let α : ℝ := d / (s1 * ‖Q.edgeVec i1‖)
        have hα_pos : 0 < α := div_pos hd_pos (mul_pos hs1_pos hlen)
        rw [segment_eq_image]
        refine ⟨α / (1 + α), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [hv1_eq, smul_smul, show d / s1 * ‖Q.edgeVec i1‖⁻¹ = α by dsimp [α]; ring]
        have h1α : 1 + α ≠ 0 := by linarith
        calc (1 - α / (1 + α)) • (Q i1 - α • (Q (finRotate m i1) - Q i1)) +
              (α / (1 + α)) • Q (finRotate m i1)
            = ((1 - α / (1 + α)) * (1 + α)) • Q i1 +
              (α / (1 + α) - (1 - α / (1 + α)) * α) • Q (finRotate m i1) := by module
          _ = Q i1 := by
                have hc1 : (1 - α / (1 + α)) * (1 + α) = 1 := by field_simp [h1α]; ring
                have hc2 : α / (1 + α) - (1 - α / (1 + α)) * α = 0 := by field_simp [h1α]; ring
                rw [hc1, hc2, one_smul, zero_smul, add_zero]
      exact (convex_segment (Q i1 - (d / s1) • v1) (Q (finRotate m i1))).segment_subset
        hQi1_mem (right_mem_segment ℝ _ _)
    rw [Polygon.boundary, mem_iUnion]
    rcases hr_ne0 with hr_ne0 | hk0 | hk1
    · by_cases hrm : r = im
      · subst hrm
        refine ⟨im, ?_⟩
        rw [Polygon.edgeSet, affineSegment_eq_segment, him_rot]
        exact hseg_im (by rwa [him_rot] at hr)
      · by_cases hr1 : r = i1
        · subst hr1
          refine ⟨i1, ?_⟩
          rw [Polygon.edgeSet, affineSegment_eq_segment]
          exact hseg_i1 hr
        · have hrr_ne0 : finRotate m r ≠ i0 := fun h ↦ hrm ((finRotate m).eq_symm_apply.mpr h)
          have hrr_ne1 : finRotate m r ≠ i1 := fun h ↦ hr_ne0 ((finRotate m).injective h)
          refine ⟨r, ?_⟩
          rw [Polygon.edgeSet, affineSegment_eq_segment, hQp_other d r hr_ne0 hr1,
            hQp_other d (finRotate m r) hrr_ne0 hrr_ne1]
          exact hr
    · refine ⟨im, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, him_rot, hk0]
      exact hseg_im (right_mem_segment ℝ _ _)
    · refine ⟨i1, ?_⟩
      rw [Polygon.edgeSet, affineSegment_eq_segment, hk1]
      exact hseg_i1 (left_mem_segment ℝ _ _)
  have hper_gt : Q.perimeter < (Qp d).perimeter := by
    have him_ne0 : im ≠ i0 := finRotate_symm_ne_self_of_three_le hm3 i0
    have him_ne1 : im ≠ i1 := (finRotate_ne_symm_of_three_le hm3 i0).symm
    have hdiff_im : (Qp d).edgeLength im - Q.edgeLength im = d / s0 := by
      rw [edgeLength_def, edgeLength_def, him_rot, hQp_other d im him_ne0 him_ne1, hQp0,
        dist_eq_norm_sub', dist_eq_norm_sub']
      have hvec : Q i0 - (d / s0) • v0 - Q im =
          Q.edgeVec im + (d / s0) • (‖Q.edgeVec im‖⁻¹ • Q.edgeVec im) := by
        dsimp [v0]; rw [smul_neg, smul_neg, sub_neg_eq_add, edgeVec_def, him_rot, vsub_eq_sub]; abel
      rw [hvec, norm_add_smul_unit_eq hem_ne
        (add_pos (norm_pos_iff.mpr hem_ne) (div_pos hd_pos hs0_pos)),
        show Q i0 - Q im = Q.edgeVec im by rw [edgeVec_def, him_rot, vsub_eq_sub]]
      ring
    have hdiff_i1 : (Qp d).edgeLength i1 - Q.edgeLength i1 = d / s1 := by
      have hi2_ne0 : finRotate m i1 ≠ i0 := fun h ↦
        TauCeti.add_one_add_one_ne_self hm3 i0 (by simpa [i1, finRotate_apply, add_assoc] using h)
      have hi2_ne1 : finRotate m i1 ≠ i1 := finRotate_ne_self_of_three_le hm3 i1
      rw [edgeLength_def, edgeLength_def, hQp1, hQp_other d (finRotate m i1) hi2_ne0 hi2_ne1,
        dist_eq_norm_sub', dist_eq_norm_sub']
      have hvec : Q (finRotate m i1) - (Q i1 - (d / s1) • v1) =
          Q.edgeVec i1 + (d / s1) • (‖Q.edgeVec i1‖⁻¹ • Q.edgeVec i1) := by
        dsimp [v1]; rw [edgeVec_def, vsub_eq_sub]; abel
      rw [hvec, norm_add_smul_unit_eq he1_ne
        (add_pos (norm_pos_iff.mpr he1_ne) (div_pos hd_pos hs1_pos)),
        show Q (finRotate m i1) - Q i1 = Q.edgeVec i1 by rw [edgeVec_def, vsub_eq_sub]]
      ring
    have hdiff_i0 : (Qp d).edgeLength i0 - Q.edgeLength i0 = d * (c0 / s0 + c1 / s1) := by
      rw [edgeLength_def, edgeLength_def, hQp0, hQp1, dist_eq_norm_sub', dist_eq_norm_sub']
      let w := o.rightAngleRotation u0
      have hv0_dec : v0 = c0 • u0 + s0 • w := decomp_unit_rightAngleRotation hu0_norm v0
      have hv1_dec : v1 = (-c1) • u0 + s1 • w := by
        have h := decomp_unit_rightAngleRotation (o := o) hu0_norm v1
        have hc1' : ⟪u0, v1⟫ = -c1 := by dsimp [c1]; rw [inner_neg_left, neg_neg]
        rw [hc1'] at h; exact h
      have hvec : Q i1 - (d / s1) • v1 - (Q i0 - (d / s0) • v0) =
          (L0 + d * (c0 / s0 + c1 / s1)) • u0 := by
        have hQ10 : Q i1 - Q i0 = L0 • u0 := by
          dsimp [L0, u0]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he0_ne), one_smul,
            edgeVec_def, vsub_eq_sub]
        calc Q i1 - (d / s1) • v1 - (Q i0 - (d / s0) • v0)
            = (Q i1 - Q i0) + (d / s0) • v0 - (d / s1) • v1 := by abel
          _ = L0 • u0 + (d / s0) • (c0 • u0 + s0 • w) - (d / s1) • ((-c1) • u0 + s1 • w) := by
                rw [hQ10, hv0_dec, hv1_dec]
          _ = (L0 + (d / s0) * c0 - (d / s1) * (-c1)) • u0 +
              ((d / s0) * s0 - (d / s1) * s1) • w := by module
          _ = (L0 + d * (c0 / s0 + c1 / s1)) • u0 := by
                rw [div_mul_cancel₀ d hs0_pos.ne', div_mul_cancel₀ d hs1_pos.ne', sub_self,
                  zero_smul, add_zero]
                congr 1; ring
      have hlen_pos : 0 < L0 + d * (c0 / s0 + c1 / s1) := by
        have hd_le : d ≤ L0 / (2 * (|c0 / s0| + |c1 / s1| + 1)) := min_le_right _ _
        have hden_pos : 0 < |c0 / s0| + |c1 / s1| + 1 := by positivity
        have hmul : d * (|c0 / s0| + |c1 / s1| + 1) ≤ L0 / 2 := by
          have h :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|c0 / s0| + |c1 / s1| + 1))).mp hd_le
          linarith
        have habs : |c0 / s0 + c1 / s1| ≤ |c0 / s0| + |c1 / s1| := abs_add_le _ _
        have hneg : -(d * (|c0 / s0| + |c1 / s1| + 1)) ≤ d * (c0 / s0 + c1 / s1) := by
          nlinarith [neg_abs_le (c0 / s0 + c1 / s1)]
        linarith
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hlen_pos, hu0_norm, mul_one,
        show Q i1 - Q i0 = Q.edgeVec i0 by rw [edgeVec_def, vsub_eq_sub]]
      dsimp [L0]; ring
    have hsum := perimeter_sub_eq_three_edges hm3 i0 (hQp_other d)
    have htotal : (Qp d).perimeter - Q.perimeter = d * ((1 + c0) / s0 + (1 + c1) / s1) := by
      rw [hsum, hdiff_i0, hdiff_i1, hdiff_im]; ring
    have hpos : 0 < d * ((1 + c0) / s0 + (1 + c1) / s1) :=
      mul_pos hd_pos (add_pos (div_pos h1c0_pos hs0_pos) (div_pos h1c1_pos hs1_pos))
    linarith
  exact not_lt_of_ge (hQmax m (Qp d) hQp_circ) hper_gt

omit [Fact (finrank ℝ E = 2)] in
/-- Helper: rotating edge `0` endpoints by `t` around `p = (1 - τ) Q₀ + τ Q₁` keeps both
endpoints collinear with `p` along the rotated direction `cos t • u0 + sin t • w0`. -/
private lemma rot_endpoint_vecs {u0 w0 v0 v1 Q0 Q1 p : E} {β₀ β₁ r0 r1 t : ℝ}
    (hQ0_p : Q0 - p = (-r0) • u0) (hQ1_p : Q1 - p = r1 • u0)
    (hv0_dec : v0 = Real.cos β₀ • u0 + Real.sin β₀ • w0)
    (hv1_dec : v1 = (-Real.cos β₁) • u0 + Real.sin β₁ • w0)
    (hsm : Real.sin (β₀ - t) ≠ 0) (hsp : Real.sin (β₁ + t) ≠ 0) :
    Q0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0 - p =
      (-(r0 * Real.sin β₀ / Real.sin (β₀ - t))) • (Real.cos t • u0 + Real.sin t • w0) ∧
    Q1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1 - p =
      (r1 * Real.sin β₁ / Real.sin (β₁ + t)) • (Real.cos t • u0 + Real.sin t • w0) := by
  constructor
  · have hc0 : -r0 + -r0 * Real.sin t / Real.sin (β₀ - t) * Real.cos β₀ =
        -(r0 * Real.sin β₀ / Real.sin (β₀ - t)) * Real.cos t := by
      field_simp [hsm]; rw [Real.sin_sub]; ring
    have hs0 : -r0 * Real.sin t / Real.sin (β₀ - t) * Real.sin β₀ =
        -(r0 * Real.sin β₀ / Real.sin (β₀ - t)) * Real.sin t := by ring
    calc Q0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0 - p
        = (Q0 - p) + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0 := by abel
      _ = (-r0) • u0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) •
            (Real.cos β₀ • u0 + Real.sin β₀ • w0) := by rw [hQ0_p, hv0_dec]
      _ = (-r0 + -r0 * Real.sin t / Real.sin (β₀ - t) * Real.cos β₀) • u0 +
            (-r0 * Real.sin t / Real.sin (β₀ - t) * Real.sin β₀) • w0 := by module
      _ = (-(r0 * Real.sin β₀ / Real.sin (β₀ - t)) * Real.cos t) • u0 +
            (-(r0 * Real.sin β₀ / Real.sin (β₀ - t)) * Real.sin t) • w0 := by rw [hc0, hs0]
      _ = (-(r0 * Real.sin β₀ / Real.sin (β₀ - t))) • (Real.cos t • u0 + Real.sin t • w0) := by
            module
  · have hc1 : r1 + r1 * Real.sin t / Real.sin (β₁ + t) * (-Real.cos β₁) =
        (r1 * Real.sin β₁ / Real.sin (β₁ + t)) * Real.cos t := by
      field_simp [hsp]; rw [Real.sin_add]; ring
    have hs1 : r1 * Real.sin t / Real.sin (β₁ + t) * Real.sin β₁ =
        (r1 * Real.sin β₁ / Real.sin (β₁ + t)) * Real.sin t := by ring
    calc Q1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1 - p
        = (Q1 - p) + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1 := by abel
      _ = r1 • u0 + (r1 * Real.sin t / Real.sin (β₁ + t)) •
            ((-Real.cos β₁) • u0 + Real.sin β₁ • w0) := by rw [hQ1_p, hv1_dec]
      _ = (r1 + r1 * Real.sin t / Real.sin (β₁ + t) * (-Real.cos β₁)) • u0 +
            (r1 * Real.sin t / Real.sin (β₁ + t) * Real.sin β₁) • w0 := by module
      _ = ((r1 * Real.sin β₁ / Real.sin (β₁ + t)) * Real.cos t) • u0 +
            ((r1 * Real.sin β₁ / Real.sin (β₁ + t)) * Real.sin t) • w0 := by rw [hc1, hs1]
      _ = (r1 * Real.sin β₁ / Real.sin (β₁ + t)) • (Real.cos t • u0 + Real.sin t • w0) := by
            module

private lemma norm_rot_unit_vec {o : Orientation ℝ E (Fin 2)} {u0 : E} (hu0 : ‖u0‖ = 1) (t : ℝ) :
    ‖Real.cos t • u0 + Real.sin t • o.rightAngleRotation u0‖ = 1 := by
  have hw0 : ‖o.rightAngleRotation u0‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hu0]
  have hwu : ⟪u0, o.rightAngleRotation u0⟫ = 0 := by
    rw [real_inner_comm]; exact o.inner_rightAngleRotation_self u0
  have hsq : ‖Real.cos t • u0 + Real.sin t • o.rightAngleRotation u0‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, hu0, hw0, mul_one, mul_one, hwu, mul_zero, mul_zero,
      mul_zero, add_zero, sq_abs, sq_abs]
    linarith [Real.sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (Real.cos t • u0 + Real.sin t • o.rightAngleRotation u0)]

private lemma exists_pos_div_sin_lt {r β c : ℝ} (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hc : 0 < c) (s : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → r * Real.sin t / Real.sin (β + s * t) < c := by
  have hcont : ContinuousAt (fun t : ℝ ↦ r * Real.sin t / Real.sin (β + s * t)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop)
      (by rw [mul_zero, add_zero]; exact (Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ).ne')
  have h0 : r * Real.sin 0 / Real.sin (β + s * 0) < c := by simpa using hc
  have hnhds := hcont.eventually (Iio_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  exact ⟨δ, hδ_pos, fun t ht ↦ hδ (by simpa [Real.dist_eq] using ht)⟩

private lemma exists_pos_div_sin_gt {r β c : ℝ} (hβ0 : 0 < β) (hβπ : β < Real.pi)
    (hc : c < 0) (s : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → c < r * Real.sin t / Real.sin (β + s * t) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ r * Real.sin t / Real.sin (β + s * t)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop)
      (by rw [mul_zero, add_zero]; exact (Real.sin_pos_of_pos_of_lt_pi hβ0 hβπ).ne')
  have h0 : c < r * Real.sin 0 / Real.sin (β + s * 0) := by simpa using hc
  have hnhds := hcont.eventually (Ioi_mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  exact ⟨δ, hδ_pos, fun t ht ↦ hδ (by simpa [Real.dist_eq] using ht)⟩

omit [Fact (finrank ℝ E = 2)] in
/-- Moving the right endpoint `b` of `segment ℝ a b` inward along `a - b` by `lam < (1 - s) * L`
preserves membership of `(1 - s) • a + s • b`. -/
private lemma mem_segment_perturb_right {a b : E} {s L lam : ℝ} (hs0 : 0 ≤ s) (hL : 0 < L)
    (hlam_lt : lam < (1 - s) * L) :
    (1 - s) • a + s • b ∈ segment ℝ a (b + (lam * L⁻¹) • (a - b)) := by
  have hden : 0 < L - lam := by nlinarith
  have hst : s * L ≤ L - lam := by nlinarith
  rw [segment_eq_image]
  refine ⟨s * L / (L - lam),
    ⟨div_nonneg (mul_nonneg hs0 hL.le) hden.le, (div_le_one hden).mpr hst⟩, ?_⟩
  dsimp only
  calc (1 - s * L / (L - lam)) • a + (s * L / (L - lam)) • (b + (lam * L⁻¹) • (a - b))
      = (1 - s * L / (L - lam) + (s * L / (L - lam)) * (lam * L⁻¹)) • a +
          ((s * L / (L - lam)) * (1 - lam * L⁻¹)) • b := by module
    _ = (1 - s) • a + s • b := by
          have hc1 : 1 - s * L / (L - lam) + (s * L / (L - lam)) * (lam * L⁻¹) = 1 - s := by
            field_simp [hden.ne', hL.ne']; ring
          have hc2 : (s * L / (L - lam)) * (1 - lam * L⁻¹) = s := by
            field_simp [hden.ne', hL.ne']
          rw [hc1, hc2]

omit [Fact (finrank ℝ E = 2)] in
/-- Moving the left endpoint `a` of `segment ℝ a b` inward along `b - a` by `lam < s * L`
preserves membership of `(1 - s) • a + s • b`. -/
private lemma mem_segment_perturb_left {a b : E} {s L lam : ℝ} (hs1 : s ≤ 1) (hL : 0 < L)
    (hlam_lt : lam < s * L) :
    (1 - s) • a + s • b ∈ segment ℝ (a + (lam * L⁻¹) • (b - a)) b := by
  have hden : 0 < L - lam := by nlinarith
  have hnum0 : 0 ≤ s * L - lam := by linarith
  have hnum_le : s * L - lam ≤ L - lam := by nlinarith
  rw [segment_eq_image]
  refine ⟨(s * L - lam) / (L - lam),
    ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnum_le⟩, ?_⟩
  dsimp only
  calc (1 - (s * L - lam) / (L - lam)) • (a + (lam * L⁻¹) • (b - a)) +
        ((s * L - lam) / (L - lam)) • b
      = ((1 - (s * L - lam) / (L - lam)) * (1 - lam * L⁻¹)) • a +
          ((1 - (s * L - lam) / (L - lam)) * (lam * L⁻¹) + (s * L - lam) / (L - lam)) • b := by
          module
    _ = (1 - s) • a + s • b := by
          have hc1 : (1 - (s * L - lam) / (L - lam)) * (1 - lam * L⁻¹) = 1 - s := by
            field_simp [hden.ne', hL.ne']; ring
          have hc2 : (1 - (s * L - lam) / (L - lam)) * (lam * L⁻¹) +
              (s * L - lam) / (L - lam) = s := by
            field_simp [hden.ne', hL.ne']; ring
          rw [hc1, hc2]

/-- Rotating edge `0` of `Q` by `± θ` around a unique contact vertex `C k₀` in `openSegment (Q 0)
(Q 1)` strictly increases the perimeter in at least one direction, contradicting maximality. -/
private lemma not_unique_vertex_in_openSegment_zero {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsMaxPerimeterCircumscribed o Q C)
    (k₀ : Fin n)
    (hk₀_open : ∀ (i0 : Fin m), i0.val = 0 → C k₀ ∈ openSegment ℝ (Q i0) (Q (finRotate m i0)))
    (huniq : ∀ (i0 : Fin m), i0.val = 0 →
      ∀ k : Fin n, C k ∈ segment ℝ (Q i0) (Q (finRotate m i0)) → k = k₀) : False := by
  have hQ' := (isMaxPerimeterCircumscribed_def o Q C).mp hQ
  have hQcirc : IsCircumscribedAbout o Q C := hQ'.1
  have hQmax := hQ'.2
  have hQconv := hQcirc.isStrictlyPosConvex
  have hm3 : 3 ≤ m := hQconv.three_le
  have : NeZero m := ⟨by omega⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := finRotate m i0
  let im : Fin m := (finRotate m).symm i0
  have him_rot : finRotate m im = i0 := (finRotate m).apply_symm_apply i0
  have him_ne0 : im ≠ i0 := finRotate_symm_ne_self_of_three_le hm3 i0
  have hi1_ne0 : i1 ≠ i0 := finRotate_ne_self_of_three_le hm3 i0
  have him_ne1 : im ≠ i1 := (finRotate_ne_symm_of_three_le hm3 i0).symm
  let p := C k₀
  have hp_open : p ∈ openSegment ℝ (Q i0) (Q i1) := hk₀_open i0 rfl
  have huniq0 : ∀ k : Fin n, C k ∈ segment ℝ (Q i0) (Q i1) → k = k₀ := huniq i0 rfl
  rw [openSegment_eq_image] at hp_open
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτ_eq⟩ := hp_open
  dsimp only at hτ_eq
  have he0_ne : Q.edgeVec i0 ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges i0).symm
  have hem_ne : Q.edgeVec im ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges im).symm
  have he1_ne : Q.edgeVec i1 ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges i1).symm
  let u0 : E := ‖Q.edgeVec i0‖⁻¹ • Q.edgeVec i0
  let v0 : E := ‖Q.edgeVec im‖⁻¹ • (-Q.edgeVec im)
  let v1 : E := ‖Q.edgeVec i1‖⁻¹ • Q.edgeVec i1
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp [u0]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr he0_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he0_ne)]
  have hv0_norm : ‖v0‖ = 1 := by
    dsimp [v0]; rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hem_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hem_ne)]
  have hv1_norm : ‖v1‖ = 1 := by
    dsimp [v1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr he1_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he1_ne)]
  let β₀ : ℝ := interiorAngleAt Q i0
  let β₁ : ℝ := interiorAngleAt Q i1
  have hβ₀0 : 0 < β₀ := interiorAngleAt_pos hQconv i0
  have hβ₀π : β₀ < Real.pi := interiorAngleAt_lt_pi hQconv i0
  have hβ₁0 : 0 < β₁ := interiorAngleAt_pos hQconv i1
  have hβ₁π : β₁ < Real.pi := interiorAngleAt_lt_pi hQconv i1
  have hβ₀_eq : β₀ = InnerProductGeometry.angle u0 v0 := by
    rw [show β₀ = interiorAngleAt Q i0 from rfl, interiorAngleAt_def, EuclideanGeometry.angle,
      vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm]
    have h1 : Q i1 - Q i0 = ‖Q.edgeVec i0‖ • u0 := by
      dsimp [u0]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he0_ne), one_smul,
        edgeVec_def, vsub_eq_sub]
    have h2 : Q im - Q i0 = ‖Q.edgeVec im‖ • v0 := by
      dsimp [v0]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hem_ne), one_smul,
        edgeVec_def, him_rot, vsub_eq_sub, neg_sub]
    rw [show (finRotate m).symm i0 = im from rfl, show finRotate m i0 = i1 from rfl, h1, h2,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.mpr he0_ne),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (norm_pos_iff.mpr hem_ne)]
  have hβ₁_eq : β₁ = InnerProductGeometry.angle (-u0) v1 := by
    rw [show β₁ = interiorAngleAt Q i1 from rfl, interiorAngleAt_def, EuclideanGeometry.angle,
      vsub_eq_sub, vsub_eq_sub,
      show (finRotate m).symm i1 = i0 from (finRotate m).symm_apply_apply i0]
    have h1 : Q i0 - Q i1 = ‖Q.edgeVec i0‖ • (-u0) := by
      dsimp [u0]; rw [smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he0_ne), one_smul,
        edgeVec_def, vsub_eq_sub, neg_sub]
    have h2 : Q (finRotate m i1) - Q i1 = ‖Q.edgeVec i1‖ • v1 := by
      dsimp [v1]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he1_ne), one_smul,
        edgeVec_def, vsub_eq_sub]
    rw [h1, h2,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (norm_pos_iff.mpr he0_ne),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (norm_pos_iff.mpr he1_ne)]
  have hcos_β₀ : Real.cos β₀ = ⟪u0, v0⟫ := by
    rw [hβ₀_eq, InnerProductGeometry.cos_angle, hu0_norm, hv0_norm, mul_one, div_one]
  have hcos_β₁ : Real.cos β₁ = ⟪-u0, v1⟫ := by
    rw [hβ₁_eq, InnerProductGeometry.cos_angle, norm_neg, hu0_norm, hv1_norm, mul_one, div_one]
  have hsin_β₀ : Real.sin β₀ = o.areaForm u0 v0 := by
    have hpos_a : 0 < o.areaForm u0 v0 := areaForm_unit_neg_prev_pos hQconv i0
    have hsq := inner_sq_add_areaForm_sq_of_unit (o := o) hu0_norm hv0_norm
    rw [← hcos_β₀] at hsq
    have hsin_pos : 0 < Real.sin β₀ := Real.sin_pos_of_pos_of_lt_pi hβ₀0 hβ₀π
    nlinarith [Real.sin_sq_add_cos_sq β₀]
  have hsin_β₁ : Real.sin β₁ = o.areaForm u0 v1 := by
    have hpos_a : 0 < o.areaForm u0 v1 := areaForm_unit_next_pos hQconv i0
    have hsq := inner_sq_add_areaForm_sq_of_unit (o := o) (u := -u0) (v := v1)
      (by rwa [norm_neg]) hv1_norm
    rw [← hcos_β₁, map_neg, LinearMap.neg_apply, neg_sq] at hsq
    have hsin_pos : 0 < Real.sin β₁ := Real.sin_pos_of_pos_of_lt_pi hβ₁0 hβ₁π
    nlinarith [Real.sin_sq_add_cos_sq β₁]
  let w0 : E := o.rightAngleRotation u0
  have hv0_dec : v0 = Real.cos β₀ • u0 + Real.sin β₀ • w0 := by
    rw [hcos_β₀, hsin_β₀]; exact decomp_unit_rightAngleRotation hu0_norm v0
  have hv1_dec : v1 = (-Real.cos β₁) • u0 + Real.sin β₁ • w0 := by
    have h := decomp_unit_rightAngleRotation (o := o) hu0_norm v1
    rw [show ⟪u0, v1⟫ = -Real.cos β₁ by rw [hcos_β₁, inner_neg_left, neg_neg], ← hsin_β₁] at h
    exact h
  let L0 : ℝ := ‖Q.edgeVec i0‖
  let r0 : ℝ := τ * L0
  let r1 : ℝ := (1 - τ) * L0
  have hr0_pos : 0 < r0 := mul_pos hτ0 (norm_pos_iff.mpr he0_ne)
  have hr1_pos : 0 < r1 := mul_pos (sub_pos.mpr hτ1) (norm_pos_iff.mpr he0_ne)
  have hQ0_p : Q i0 - p = (-r0) • u0 := by
    have hQ10 : Q i1 - Q i0 = L0 • u0 := by
      dsimp [L0, u0]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he0_ne), one_smul,
        edgeVec_def, vsub_eq_sub]
    calc Q i0 - p = Q i0 - ((1 - τ) • Q i0 + τ • Q i1) := by rw [hτ_eq]
      _ = (-τ) • (Q i1 - Q i0) := by module
      _ = (-r0) • u0 := by rw [hQ10, smul_smul]; dsimp [r0]; congr 1; ring
  have hQ1_p : Q i1 - p = r1 • u0 := by
    have hQ10 : Q i1 - Q i0 = L0 • u0 := by
      dsimp [L0, u0]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr he0_ne), one_smul,
        edgeVec_def, vsub_eq_sub]
    calc Q i1 - p = Q i1 - ((1 - τ) • Q i0 + τ • Q i1) := by rw [hτ_eq]
      _ = (1 - τ) • (Q i1 - Q i0) := by module
      _ = r1 • u0 := by rw [hQ10, smul_smul]
  let Qrot : ℝ → Polygon E m := fun t ↦
    ⟨fun k : Fin m ↦
      if k = i0 then Q i0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0
      else if k = i1 then Q i1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1
      else Q k⟩
  have hQr0 : ∀ t : ℝ, Qrot t i0 = Q i0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0 :=
    fun t ↦ by simp [Qrot]
  have hQr1 : ∀ t : ℝ, Qrot t i1 = Q i1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1 :=
    fun t ↦ by simp [Qrot, hi1_ne0]
  have hQr_other : ∀ t : ℝ, ∀ k : Fin m, k ≠ i0 → k ≠ i1 → Qrot t k = Q k :=
    fun t k h0 h1 ↦ by simp [Qrot, h0, h1]
  have hQr_zero : Qrot 0 = Q := by
    ext k
    by_cases h0 : k = i0
    · subst h0; simp [hQr0]
    · by_cases h1 : k = i1
      · subst h1; simp [hQr1]
      · exact hQr_other 0 k h0 h1
  let θ_lim : ℝ := min (min β₀ (Real.pi - β₀)) (min β₁ (Real.pi - β₁))
  have hθ_lim_pos : 0 < θ_lim :=
    lt_min (lt_min hβ₀0 (sub_pos.mpr hβ₀π)) (lt_min hβ₁0 (sub_pos.mpr hβ₁π))
  have hsin_m_ne : ∀ t : ℝ, |t| < θ_lim → 0 < Real.sin (β₀ - t) := fun t ht ↦ by
    have ht1 : |t| < β₀ := lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
    have ht2 : |t| < Real.pi - β₀ :=
      lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp ht1).2])
      (by linarith [(abs_lt.mp ht2).1])
  have hsin_p_ne : ∀ t : ℝ, |t| < θ_lim → 0 < Real.sin (β₁ + t) := fun t ht ↦ by
    have ht1 : |t| < β₁ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht2 : |t| < Real.pi - β₁ :=
      lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(abs_lt.mp ht1).1])
      (by linarith [(abs_lt.mp ht2).2])
  have hQr_cont0 : ∀ k : Fin m, ContinuousAt (fun t : ℝ ↦ Qrot t k) 0 := fun k ↦ by
    by_cases h0 : k = i0
    · subst h0; simp only [hQr0]
      have hs0 : Real.sin (β₀ - 0) ≠ 0 := by
        rw [sub_zero]; exact (Real.sin_pos_of_pos_of_lt_pi hβ₀0 hβ₀π).ne'
      have hdiv : ContinuousAt (fun t : ℝ ↦ -r0 * Real.sin t / Real.sin (β₀ - t)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) hs0
      exact continuousAt_const.add (hdiv.smul continuousAt_const)
    · by_cases h1 : k = i1
      · subst h1; simp only [hQr1]
        have hs1 : Real.sin (β₁ + 0) ≠ 0 := by
          rw [add_zero]; exact (Real.sin_pos_of_pos_of_lt_pi hβ₁0 hβ₁π).ne'
        have hdiv : ContinuousAt (fun t : ℝ ↦ r1 * Real.sin t / Real.sin (β₁ + t)) 0 :=
          ContinuousAt.div (by fun_prop) (by fun_prop) hs1
        exact continuousAt_const.add (hdiv.smul continuousAt_const)
      · simp only [hQr_other _ k h0 h1]; exact continuousAt_const
  obtain ⟨δ_conv, hδ_conv_pos, hδ_conv⟩ := exists_pos_isStrictlyPosConvex_of_continuousAt
    (P := Qrot) (hQr_zero.symm ▸ hQconv) hQr_cont0
  have hC_margin : ∃ δ_C > 0, ∀ t : ℝ, |t| < δ_C →
      ∀ k : Fin n, C k ∈ (Qrot t).boundary ℝ := by
    have h_each : ∀ k : Fin n, ∃ δ > 0, ∀ t : ℝ, |t| < δ → C k ∈ (Qrot t).boundary ℝ := by
      intro k
      by_cases hkk0 : k = k₀
      · subst hkk0
        refine ⟨θ_lim, hθ_lim_pos, fun t ht ↦ ?_⟩
        rw [Polygon.boundary, mem_iUnion]
        refine ⟨i0, ?_⟩
        rw [Polygon.edgeSet, affineSegment_eq_segment, show finRotate m i0 = i1 from rfl,
          hQr0, hQr1]
        have hsm := hsin_m_ne t ht
        have hsp := hsin_p_ne t ht
        obtain ⟨h0_eq, h1_eq⟩ := rot_endpoint_vecs hQ0_p hQ1_p hv0_dec hv1_dec hsm.ne' hsp.ne'
        let u_t : E := Real.cos t • u0 + Real.sin t • w0
        let A := r0 * Real.sin β₀ / Real.sin (β₀ - t)
        let B := r1 * Real.sin β₁ / Real.sin (β₁ + t)
        have hA : 0 < A := div_pos (mul_pos hr0_pos (Real.sin_pos_of_pos_of_lt_pi hβ₀0 hβ₀π)) hsm
        have hB : 0 < B := div_pos (mul_pos hr1_pos (Real.sin_pos_of_pos_of_lt_pi hβ₁0 hβ₁π)) hsp
        rw [segment_eq_image]
        refine ⟨A / (A + B), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        dsimp only
        rw [eq_add_of_sub_eq' h0_eq, eq_add_of_sub_eq' h1_eq]
        have hAB : A + B ≠ 0 := by linarith
        calc (1 - A / (A + B)) • (p + (-A) • u_t) + (A / (A + B)) • (p + B • u_t)
            = (1 - A / (A + B) + A / (A + B)) • p +
                ((1 - A / (A + B)) * (-A) + (A / (A + B)) * B) • u_t := by module
          _ = p := by
                have hc1 : 1 - A / (A + B) + A / (A + B) = 1 := by ring
                have hc2 : (1 - A / (A + B)) * (-A) + (A / (A + B)) * B = 0 := by
                  field_simp [hAB]; ring
                rw [hc1, hc2, one_smul, zero_smul, add_zero]
      · have hk_not0 : C k ∉ segment ℝ (Q i0) (Q i1) := fun hmem ↦ hkk0 (huniq0 k hmem)
        have hbd := hQcirc.vertex_mem_boundary k
        rw [Polygon.boundary, mem_iUnion] at hbd
        obtain ⟨r, hr⟩ := hbd
        rw [Polygon.edgeSet, affineSegment_eq_segment] at hr
        have hr_ne0 : r ≠ i0 := by
          intro h; subst h; exact hk_not0 hr
        by_cases hrm : r = im
        · subst hrm
          rw [him_rot, segment_eq_image] at hr
          obtain ⟨s, ⟨hs0, hs1⟩, hsk⟩ := hr
          dsimp only at hsk
          have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 fun h1 ↦ by
            apply hk_not0; rw [← hsk, h1]; simp [left_mem_segment]
          have hlen_m : 0 < ‖Q.edgeVec im‖ := norm_pos_iff.mpr hem_ne
          obtain ⟨δ1, hδ1_pos, hδ1⟩ := exists_pos_div_sin_lt (r := -r0) hβ₀0 hβ₀π
            (mul_pos (sub_pos.mpr hs_lt1) hlen_m) (-1)
          refine ⟨δ1, hδ1_pos, fun t ht ↦ ?_⟩
          have hlam_lt : -r0 * Real.sin t / Real.sin (β₀ - t) < (1 - s) * ‖Q.edgeVec im‖ := by
            rw [← show β₀ + -1 * t = β₀ - t by ring]; exact hδ1 t ht
          rw [Polygon.boundary, mem_iUnion]
          refine ⟨im, ?_⟩
          rw [Polygon.edgeSet, affineSegment_eq_segment, him_rot,
            hQr_other t im him_ne0 him_ne1, hQr0]
          have hv0_eq : v0 = ‖Q.edgeVec im‖⁻¹ • (Q im - Q i0) := by
            dsimp [v0]; rw [edgeVec_def, him_rot, vsub_eq_sub, neg_sub]
          rw [hv0_eq, smul_smul, ← hsk]
          exact mem_segment_perturb_right hs0 hlen_m hlam_lt
        · by_cases hr1 : r = i1
          · subst hr1
            rw [segment_eq_image] at hr
            obtain ⟨s, ⟨hs0, hs1⟩, hsk⟩ := hr
            dsimp only at hsk
            have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦ by
              apply hk_not0; rw [← hsk, ← h0]; simp [right_mem_segment]
            have hlen_1 : 0 < ‖Q.edgeVec i1‖ := norm_pos_iff.mpr he1_ne
            obtain ⟨δ1, hδ1_pos, hδ1⟩ := exists_pos_div_sin_lt (r := r1) hβ₁0 hβ₁π
              (mul_pos hs_pos hlen_1) 1
            refine ⟨δ1, hδ1_pos, fun t ht ↦ ?_⟩
            have hlam_lt : r1 * Real.sin t / Real.sin (β₁ + t) < s * ‖Q.edgeVec i1‖ := by
              rw [← show β₁ + 1 * t = β₁ + t by ring]; exact hδ1 t ht
            have hi2_ne0 : finRotate m i1 ≠ i0 := fun h ↦
              TauCeti.add_one_add_one_ne_self hm3 i0
                (by simpa [i1, finRotate_apply, add_assoc] using h)
            have hi2_ne1 : finRotate m i1 ≠ i1 := finRotate_ne_self_of_three_le hm3 i1
            rw [Polygon.boundary, mem_iUnion]
            refine ⟨i1, ?_⟩
            rw [Polygon.edgeSet, affineSegment_eq_segment, hQr1,
              hQr_other t (finRotate m i1) hi2_ne0 hi2_ne1]
            have hv1_eq : v1 = ‖Q.edgeVec i1‖⁻¹ • (Q (finRotate m i1) - Q i1) := by
              dsimp [v1]; rw [edgeVec_def, vsub_eq_sub]
            rw [hv1_eq, smul_smul, ← hsk]
            exact mem_segment_perturb_left hs1 hlen_1 hlam_lt
          · refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
            have hrr0 : finRotate m r ≠ i0 := fun h ↦ hrm ((finRotate m).eq_symm_apply.mpr h)
            have hrr1 : finRotate m r ≠ i1 := fun h ↦ hr_ne0 ((finRotate m).injective h)
            rw [Polygon.boundary, mem_iUnion]
            refine ⟨r, ?_⟩
            rw [Polygon.edgeSet, affineSegment_eq_segment, hQr_other t r hr_ne0 hr1,
              hQr_other t (finRotate m r) hrr0 hrr1]
            exact hr
    choose δ hδ_pos hδ using h_each
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, zero_lt_one, fun _ _ k ↦ k.elim0⟩
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨k₁, _, hk₁⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) δ
        Finset.univ_nonempty
      exact ⟨δ k₁, hδ_pos k₁, fun t ht k ↦
        hδ k t (lt_of_lt_of_le ht (hk₁ k (Finset.mem_univ k)))⟩
  obtain ⟨δ_C, hδ_C_pos, hδ_C⟩ := hC_margin
  obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ :=
    exists_pos_div_sin_lt (r := -r0) hβ₀0 hβ₀π (norm_pos_iff.mpr hem_ne) (-1)
  obtain ⟨δ_1, hδ_1_pos, hδ_1⟩ :=
    exists_pos_div_sin_lt (r := r1) hβ₁0 hβ₁π (norm_pos_iff.mpr he1_ne) 1
  let δ_all := min (min θ_lim δ_conv) (min δ_C (min δ_m δ_1))
  have hδ_all_pos : 0 < δ_all :=
    lt_min (lt_min hθ_lim_pos hδ_conv_pos) (lt_min hδ_C_pos (lt_min hδ_m_pos hδ_1_pos))
  let θ : ℝ := δ_all / 2
  have hθ_pos : 0 < θ := half_pos hδ_all_pos
  have hθ_lt : ∀ t : ℝ, |t| = θ →
      |t| < θ_lim ∧ |t| < δ_conv ∧ |t| < δ_C ∧ |t| < δ_m ∧ |t| < δ_1 := fun t ht ↦ by
    have h1 : |t| < δ_all := by rw [ht]; exact half_lt_self hδ_all_pos
    refine ⟨lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_left _ _)),
      lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _)),
      lt_of_lt_of_le h1 (le_trans (min_le_right _ _) (min_le_left _ _)),
      lt_of_lt_of_le h1
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
      lt_of_lt_of_le h1
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
  have hper_formula : ∀ t : ℝ, |t| = θ →
      (Qrot t).perimeter - Q.perimeter =
        r0 * ((Real.sin β₀ + Real.sin t) / Real.sin (β₀ - t) - 1) +
        r1 * ((Real.sin β₁ - Real.sin t) / Real.sin (β₁ + t) - 1) := by
    intro t ht
    obtain ⟨ht_lim, _, _, ht_m, ht_1⟩ := hθ_lt t ht
    have hsm := hsin_m_ne t ht_lim
    have hsp := hsin_p_ne t ht_lim
    have hlam0_lt : -r0 * Real.sin t / Real.sin (β₀ - t) < ‖Q.edgeVec im‖ := by
      have h := hδ_m t ht_m; rwa [show β₀ + -1 * t = β₀ - t by ring] at h
    have hlam1_lt : r1 * Real.sin t / Real.sin (β₁ + t) < ‖Q.edgeVec i1‖ := by
      have h := hδ_1 t ht_1; rwa [show β₁ + 1 * t = β₁ + t by ring] at h
    have hdiff_im : (Qrot t).edgeLength im - Q.edgeLength im =
        r0 * Real.sin t / Real.sin (β₀ - t) := by
      rw [edgeLength_def, edgeLength_def, him_rot, hQr_other t im him_ne0 him_ne1, hQr0,
        dist_eq_norm_sub', dist_eq_norm_sub']
      let lam0 := -r0 * Real.sin t / Real.sin (β₀ - t)
      have hvec : Q i0 + lam0 • v0 - Q im =
          Q.edgeVec im + (-lam0) • (‖Q.edgeVec im‖⁻¹ • Q.edgeVec im) := by
        dsimp [v0]; rw [smul_neg, smul_neg, neg_smul, edgeVec_def, him_rot, vsub_eq_sub]; abel
      rw [hvec, norm_add_smul_unit_eq hem_ne (by dsimp [lam0]; linarith),
        show Q i0 - Q im = Q.edgeVec im by rw [edgeVec_def, him_rot, vsub_eq_sub]]
      dsimp [lam0]; ring
    have hdiff_i1 : (Qrot t).edgeLength i1 - Q.edgeLength i1 =
        -(r1 * Real.sin t / Real.sin (β₁ + t)) := by
      have hi2_ne0 : finRotate m i1 ≠ i0 := fun h ↦
        TauCeti.add_one_add_one_ne_self hm3 i0 (by simpa [i1, finRotate_apply, add_assoc] using h)
      have hi2_ne1 : finRotate m i1 ≠ i1 := finRotate_ne_self_of_three_le hm3 i1
      rw [edgeLength_def, edgeLength_def, hQr1, hQr_other t (finRotate m i1) hi2_ne0 hi2_ne1,
        dist_eq_norm_sub', dist_eq_norm_sub']
      let lam1 := r1 * Real.sin t / Real.sin (β₁ + t)
      have hvec : Q (finRotate m i1) - (Q i1 + lam1 • v1) =
          Q.edgeVec i1 + (-lam1) • (‖Q.edgeVec i1‖⁻¹ • Q.edgeVec i1) := by
        dsimp [v1]; rw [neg_smul, edgeVec_def, vsub_eq_sub]; abel
      rw [hvec, norm_add_smul_unit_eq he1_ne (by dsimp [lam1]; linarith),
        show Q (finRotate m i1) - Q i1 = Q.edgeVec i1 by rw [edgeVec_def, vsub_eq_sub]]
      dsimp [lam1]; ring
    have hdiff_i0 : (Qrot t).edgeLength i0 - Q.edgeLength i0 =
        (r0 * Real.sin β₀ / Real.sin (β₀ - t) - r0) +
        (r1 * Real.sin β₁ / Real.sin (β₁ + t) - r1) := by
      rw [edgeLength_def, edgeLength_def, hQr0, hQr1, dist_eq_norm_sub', dist_eq_norm_sub']
      obtain ⟨h0_eq, h1_eq⟩ := rot_endpoint_vecs hQ0_p hQ1_p hv0_dec hv1_dec hsm.ne' hsp.ne'
      let u_t : E := Real.cos t • u0 + Real.sin t • w0
      have hvec : (Q i1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1) -
          (Q i0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0) =
          (r0 * Real.sin β₀ / Real.sin (β₀ - t) +
            r1 * Real.sin β₁ / Real.sin (β₁ + t)) • u_t := by
        calc (Q i1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1) -
              (Q i0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0)
            = (Q i1 + (r1 * Real.sin t / Real.sin (β₁ + t)) • v1 - p) -
              (Q i0 + (-r0 * Real.sin t / Real.sin (β₀ - t)) • v0 - p) := by abel
          _ = (r1 * Real.sin β₁ / Real.sin (β₁ + t)) • u_t -
              (-(r0 * Real.sin β₀ / Real.sin (β₀ - t))) • u_t := by rw [h1_eq, h0_eq]
          _ = (r0 * Real.sin β₀ / Real.sin (β₀ - t) +
                r1 * Real.sin β₁ / Real.sin (β₁ + t)) • u_t := by module
      have hpos : 0 < r0 * Real.sin β₀ / Real.sin (β₀ - t) +
          r1 * Real.sin β₁ / Real.sin (β₁ + t) :=
        add_pos (div_pos (mul_pos hr0_pos (Real.sin_pos_of_pos_of_lt_pi hβ₀0 hβ₀π)) hsm)
          (div_pos (mul_pos hr1_pos (Real.sin_pos_of_pos_of_lt_pi hβ₁0 hβ₁π)) hsp)
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_rot_unit_vec hu0_norm t,
        mul_one, show Q i1 - Q i0 = Q.edgeVec i0 by rw [edgeVec_def, vsub_eq_sub]]
      have hL0 : ‖Q.edgeVec i0‖ = r0 + r1 := by dsimp [r0, r1, L0]; ring
      rw [hL0]; ring
    have hsum := perimeter_sub_eq_three_edges hm3 i0 (hQr_other t)
    rw [hsum, hdiff_i0, hdiff_i1, hdiff_im]
    ring
  have hplus_circ : IsCircumscribedAbout o (Qrot θ) C := by
    obtain ⟨_, h1, h2, _, _⟩ := hθ_lt θ (abs_of_pos hθ_pos)
    exact ⟨hδ_conv θ h1, hδ_C θ h2⟩
  have hminus_circ : IsCircumscribedAbout o (Qrot (-θ)) C := by
    obtain ⟨_, h1, h2, _, _⟩ := hθ_lt (-θ) (by rw [abs_neg, abs_of_pos hθ_pos])
    exact ⟨hδ_conv (-θ) h1, hδ_C (-θ) h2⟩
  have hplus_le : (Qrot θ).perimeter ≤ Q.perimeter := hQmax m (Qrot θ) hplus_circ
  have hminus_le : (Qrot (-θ)).perimeter ≤ Q.perimeter := hQmax m (Qrot (-θ)) hminus_circ
  have hsum_pos :
      0 < ((Qrot θ).perimeter - Q.perimeter) + ((Qrot (-θ)).perimeter - Q.perimeter) := by
    rw [hper_formula θ (abs_of_pos hθ_pos),
      hper_formula (-θ) (by rw [abs_neg, abs_of_pos hθ_pos]), Real.sin_neg]
    have hθ_lim_lt : θ < θ_lim := by
      have := (hθ_lt θ (abs_of_pos hθ_pos)).1; rwa [abs_of_pos hθ_pos] at this
    have h1 := rot_side_sum_gt_two hβ₀0 hβ₀π hθ_pos
      (lt_of_lt_of_le hθ_lim_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
      (lt_of_lt_of_le hθ_lim_lt (le_trans (min_le_left _ _) (min_le_right _ _)))
    have h2 := rot_side_sum_gt_two hβ₁0 hβ₁π hθ_pos
      (lt_of_lt_of_le hθ_lim_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
      (lt_of_lt_of_le hθ_lim_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hsub1 : β₀ - -θ = β₀ + θ := by ring
    have hsub2 : β₁ + -θ = β₁ - θ := by ring
    have hsn1 : Real.sin β₀ + -Real.sin θ = Real.sin β₀ - Real.sin θ := by ring
    have hsn2 : Real.sin β₁ - -Real.sin θ = Real.sin β₁ + Real.sin θ := by ring
    rw [hsub1, hsub2, hsn1, hsn2]
    nlinarith
  linarith

private lemma isMaxPerimeterCircumscribed_rotate_iff {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    (Q : Polygon E m) (C : Polygon E n) :
    IsMaxPerimeterCircumscribed o Q.rotate C ↔ IsMaxPerimeterCircumscribed o Q C := by
  simp only [isMaxPerimeterCircumscribed_def, isCircumscribedAbout_rotate_iff, perimeter_rotate]

/-- **Sharp characterization of maximum-perimeter circumscribed polygons**: every side of a
maximum-perimeter convex polygon `Q` circumscribed about a strictly positively convex polygon `C`
contains exactly two vertices of `C` (i.e., contains an entire edge of `C`). -/
theorem IsMaxPerimeterCircumscribed.two_vertices_on_side {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hQ : IsMaxPerimeterCircumscribed o Q C) (j : Fin m)
    [DecidablePred fun k : Fin n ↦ C k ∈ segment ℝ (Q j) (Q (finRotate m j))] :
    (Finset.univ.filter fun k : Fin n ↦ C k ∈ segment ℝ (Q j) (Q (finRotate m j))).card = 2 := by
  have hQcirc := ((isMaxPerimeterCircumscribed_def o Q C).mp hQ).1
  have hle : (Finset.univ.filter fun k : Fin n ↦
      C k ∈ segment ℝ (Q j) (Q (finRotate m j))).card ≤ 2 :=
    card_vertices_on_side_le_two hC hQcirc j
  have hge : 2 ≤ (Finset.univ.filter fun k : Fin n ↦
      C k ∈ segment ℝ (Q j) (Q (finRotate m j))).card := by
    have hm3 : 3 ≤ m := hQcirc.isStrictlyPosConvex.three_le
    have : NeZero m := ⟨by omega⟩
    let Q' := (Polygon.rotate^[j.val]) Q
    have hQ' : IsMaxPerimeterCircumscribed o Q' C := by
      have hiter : ∀ (t : ℕ) (P : Polygon E m),
          IsMaxPerimeterCircumscribed o ((Polygon.rotate^[t]) P) C ↔
            IsMaxPerimeterCircumscribed o P C := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro P; rw [Function.iterate_succ_apply', isMaxPerimeterCircumscribed_rotate_iff, iht]
      exact (hiter j.val Q).mpr hQ
    have hrot0 : (finRotate m)^[j.val] ⟨0, by omega⟩ = j := by
      rw [finRotate_iterate_apply, show (⟨0, by omega⟩ : Fin m) = 0 from rfl, zero_add]
      ext; simp [Nat.mod_eq_of_lt j.isLt]
    have hrot1 : (finRotate m)^[j.val] (finRotate m ⟨0, by omega⟩) = finRotate m j := by
      rw [← Function.iterate_succ_apply (finRotate m), Function.iterate_succ_apply' (finRotate m),
        hrot0]
    have hQ'0 : Q' ⟨0, by omega⟩ = Q j := by rw [rotate_iterate_apply, hrot0]
    have hQ'1 : Q' (finRotate m ⟨0, by omega⟩) = Q (finRotate m j) := by
      rw [rotate_iterate_apply, hrot1]
    by_contra hlt
    push Not at hlt
    have hex_open : ∃ k₀ : Fin n, C k₀ ∈ openSegment ℝ (Q' ⟨0, by omega⟩)
        (Q' (finRotate m ⟨0, by omega⟩)) := by
      by_contra hno
      push Not at hno
      refine not_no_vertex_in_openSegment_zero hQ' (fun i0 hi0 k ↦ ?_)
      rw [show i0 = ⟨0, by omega⟩ from Fin.ext hi0]
      exact hno k
    obtain ⟨k₀, hk₀⟩ := hex_open
    have hk₀_seg : C k₀ ∈ segment ℝ (Q j) (Q (finRotate m j)) := by
      rw [← hQ'0, ← hQ'1]; exact openSegment_subset_segment ℝ _ _ hk₀
    have huniq : ∀ k : Fin n,
        C k ∈ segment ℝ (Q' ⟨0, by omega⟩) (Q' (finRotate m ⟨0, by omega⟩)) → k = k₀ := by
      intro k hk
      rw [hQ'0, hQ'1] at hk
      by_contra hne
      have hsub : ({k, k₀} : Finset (Fin n)) ⊆
          Finset.univ.filter fun r : Fin n ↦ C r ∈ segment ℝ (Q j) (Q (finRotate m j)) := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hr with rfl | rfl
        · exact hk
        · exact hk₀_seg
      have hcard2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard2
      omega
    refine not_unique_vertex_in_openSegment_zero hQ' k₀ (fun i0 hi0 ↦ ?_) (fun i0 hi0 k hk ↦ ?_)
    · rw [show i0 = ⟨0, by omega⟩ from Fin.ext hi0]; exact hk₀
    · rw [show i0 = ⟨0, by omega⟩ from Fin.ext hi0] at hk; exact huniq k hk
  omega

/-- Every side of a maximum-perimeter circumscribed polygon contains two distinct consecutive
vertices of `C`, so `Q` has at most `n` vertices (line 404 of `arXiv:2101.03061v3`). -/
theorem IsMaxPerimeterCircumscribed.vertex_count_le {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hQ : IsMaxPerimeterCircumscribed o Q C) : m ≤ n := by
  classical
  have hQcirc := ((isMaxPerimeterCircumscribed_def o Q C).mp hQ).1
  have hQconv := hQcirc.isStrictlyPosConvex
  have h_edge_of_two : ∀ j : Fin m, ∃ k : Fin n,
      C k ∈ segment ℝ (Q j) (Q (finRotate m j)) ∧
      C (finRotate n k) ∈ segment ℝ (Q j) (Q (finRotate m j)) := by
    intro j
    have hcard := hQ.two_vertices_on_side hC j
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by rw [hcard]; norm_num)
    have hm1 := (Finset.mem_filter.mp hk₁).2
    have hm2 := (Finset.mem_filter.mp hk₂).2
    have hadj : k₂ = finRotate n k₁ ∨ k₁ = finRotate n k₂ := by
      by_contra hnot
      push Not at hnot
      have hnot1 : k₂ ≠ finRotate n k₁ := hnot.1
      have hnot2 : k₁ ≠ finRotate n k₂ := hnot.2
      have h0_1 : o.areaForm (Q.edgeVec j) (C k₁ - Q j) = 0 :=
        areaForm_edgeVec_eq_zero_of_mem_segment Q j hm1
      have h0_2 : o.areaForm (Q.edgeVec j) (C k₂ - Q j) = 0 :=
        areaForm_edgeVec_eq_zero_of_mem_segment Q j hm2
      have hline :
          ∀ x : E, o.areaForm (Q.edgeVec j) (x - C k₁) = o.areaForm (Q.edgeVec j) (x - Q j) :=
        fun x ↦ by
          rw [show x - Q j = (x - C k₁) + (C k₁ - Q j) by abel, map_add, h0_1, add_zero]
      have hC_ge : ∀ r : Fin n, 0 ≤ o.areaForm (Q.edgeVec j) (C r - C k₁) := fun r ↦ by
        rw [hline]
        have := mem_closedEdgeHalfPlane_iff.mp
          (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane hQconv.isWeaklyPosConvex
            (hQcirc.vertex_mem_hull r)) j)
        rwa [vsub_eq_sub] at this
      have h12_eq0 : o.areaForm (Q.edgeVec j) (C k₂ - C k₁) = 0 := by rw [hline, h0_2]
      have : NeZero n := ⟨by have := hC.three_le; omega⟩
      have hne_Ck : C k₂ - C k₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hC.injective h.symm))
      have hQj_ne : Q.edgeVec j ≠ 0 := by
        rw [edgeVec_def, vsub_ne_zero]
        exact (hQconv.isWeaklyPosConvex.hasNondegenerateEdges j).symm
      have hcol_v : ∃ t : ℝ, t ≠ 0 ∧ Q.edgeVec j = t • (C k₂ - C k₁) := by
        let u := ‖C k₂ - C k₁‖⁻¹ • (C k₂ - C k₁)
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hne_Ck), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_Ck)]
        have hdec := decomp_unit_rightAngleRotation (o := o) hu_norm (Q.edgeVec j)
        have ha0 : o.areaForm u (Q.edgeVec j) = 0 := by
          dsimp [u]
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, o.areaForm_swap, h12_eq0, neg_zero,
            mul_zero]
        rw [ha0, zero_smul, add_zero] at hdec
        let t := ⟪u, Q.edgeVec j⟫ * ‖C k₂ - C k₁‖⁻¹
        have hq : Q.edgeVec j = t • (C k₂ - C k₁) := by
          conv_lhs => rw [hdec]
          dsimp [u, t]; rw [smul_smul]
        exact ⟨t, fun ht ↦ hQj_ne (by rw [hq, ht, zero_smul]), hq⟩
      obtain ⟨t, ht_ne, ht_eq⟩ := hcol_v
      have hopp : ∃ r₁ r₂ : Fin n,
          0 < o.areaForm (C k₂ - C k₁) (C r₁ - C k₁) ∧
          o.areaForm (C k₂ - C k₁) (C r₂ - C k₁) < 0 := by
        let C' := (Polygon.rotate^[k₁.val]) C
        have hC' : C'.IsStrictlyPosConvex o := isStrictlyPosConvex_rotate_iterate k₁.val hC
        have h0 : (finRotate n)^[k₁.val] ⟨0, by have := hC.three_le; omega⟩ = k₁ := by
          rw [finRotate_iterate_apply,
            show (⟨0, by have := hC.three_le; omega⟩ : Fin n) = 0 from rfl, zero_add]
          ext; simp [Nat.mod_eq_of_lt k₁.isLt]
        obtain ⟨k₂', hk₂'⟩ := ((finRotate n).surjective.iterate k₁.val) k₂
        have hk₂'_ne0 : k₂'.val ≠ 0 := fun hv ↦ hne (by
          rw [← hk₂', show k₂' = ⟨0, by have := hC.three_le; omega⟩ from Fin.ext hv, h0])
        have hk₂'_ne1 : k₂'.val ≠ 1 := fun hv ↦ hnot1 <| by
          have h1 : finRotate n ⟨0, by have := hC.three_le; omega⟩ =
              ⟨1, by have := hC.three_le; omega⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; have := hC.three_le; omega)]
          have heq := congrArg ((finRotate n)^[k₁.val])
            (show k₂' = finRotate n ⟨0, by have := hC.three_le; omega⟩ by rw [h1]; exact Fin.ext hv)
          rw [hk₂', ← Function.iterate_succ_apply (finRotate n),
            Function.iterate_succ_apply' (finRotate n), h0] at heq
          exact heq
        have hk₂'_ne_last : k₂'.val ≠ n - 1 := fun hv ↦ hnot2 <| by
          have hlast : finRotate n ⟨n - 1, by have := hC.three_le; omega⟩ =
              ⟨0, by have := hC.three_le; omega⟩ := by
            ext; rw [Fin.coe_finRotate_eq_ite]
            simp [show n - 1 + 1 = n by have := hC.three_le; omega]
          have hstep : finRotate n k₂' = ⟨0, by have := hC.three_le; omega⟩ := by
            have hk_eq : k₂' = ⟨n - 1, by have := hC.three_le; omega⟩ := Fin.ext hv
            exact (congrArg (finRotate n) hk_eq).trans hlast
          have heq := congrArg ((finRotate n)^[k₁.val]) hstep
          have hcomm : (finRotate n)^[k₁.val] (finRotate n k₂') = finRotate n k₂ := by
            rw [← Function.iterate_succ_apply (finRotate n),
              Function.iterate_succ_apply' (finRotate n), hk₂']
          rw [hcomm, h0] at heq
          exact heq.symm
        obtain ⟨m', rfl⟩ : ∃ m', n = m' + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
        let r₁' : Fin (m' + 3) := ⟨m' + 2, by omega⟩
        let r₂' : Fin (m' + 3) := ⟨1, by omega⟩
        have hk2_lt : k₂'.val < m' + 2 := by
          have hlt := k₂'.isLt
          have hne_last : k₂'.val ≠ m' + 2 := by
            have : m' + 3 - 1 = m' + 2 := by omega
            rwa [this] at hk₂'_ne_last
          omega
        have hk2_gt : 1 < k₂'.val := by omega
        have ha1 := hC'.areaForm_vsub_zero_pos (a := k₂') (b := r₁') (by omega)
          (by rw [Fin.lt_def]; exact hk2_lt)
        have ha2 := hC'.areaForm_vsub_zero_pos (a := r₂') (b := k₂') Nat.zero_lt_one
          (by rw [Fin.lt_def]; exact hk2_gt)
        rw [vsub_eq_sub, vsub_eq_sub, rotate_iterate_apply, rotate_iterate_apply,
          rotate_iterate_apply, hk₂', show (0 : Fin (m' + 3)) = ⟨0, by omega⟩ from rfl, h0]
          at ha1 ha2
        refine ⟨(finRotate (m' + 3))^[k₁.val] r₁', (finRotate (m' + 3))^[k₁.val] r₂', ha1, ?_⟩
        rw [o.areaForm_swap]; exact neg_lt_zero.mpr ha2
      obtain ⟨r₁, r₂, hr₁, hr₂⟩ := hopp
      have h1 := hC_ge r₁
      have h2 := hC_ge r₂
      rw [ht_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · nlinarith
      · nlinarith
    rcases hadj with rfl | rfl
    · exact ⟨k₁, hm1, hm2⟩
    · exact ⟨k₂, hm2, hm1⟩
  choose f hf using h_edge_of_two
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    by_contra hne
    have h1a := (hf j₁).1
    have h1b := (hf j₁).2
    have h2a := heq ▸ (hf j₂).1
    have h2b := heq ▸ (hf j₂).2
    have hmid2 : midpoint ℝ (C (f j₁)) (C (finRotate n (f j₁))) ∈
        segment ℝ (Q j₂) (Q (finRotate m j₂)) :=
      (convex_segment (Q j₂) (Q (finRotate m j₂))).midpoint_mem h2a h2b
    have hmid_open : midpoint ℝ (C (f j₁)) (C (finRotate n (f j₁))) ∈
        openSegment ℝ (Q j₁) (Q (finRotate m j₁)) := by
      have hne_end : C (f j₁) ≠ C (finRotate n (f j₁)) :=
        hC.isWeaklyPosConvex.hasNondegenerateEdges (f j₁)
      rw [segment_eq_image] at h1a h1b
      obtain ⟨t₁, ⟨ht₁0, ht₁1⟩, ht₁⟩ := h1a
      obtain ⟨t₂, ⟨ht₂0, ht₂1⟩, ht₂⟩ := h1b
      have ht_ne : t₁ ≠ t₂ := fun h ↦ hne_end (by rw [← ht₁, ← ht₂, h])
      rw [openSegment_eq_image]
      refine ⟨(t₁ + t₂) / 2, ⟨?_, ?_⟩, ?_⟩
      · rcases lt_or_gt_of_ne ht_ne with h | h <;> linarith
      · rcases lt_or_gt_of_ne ht_ne with h | h <;> linarith
      · dsimp only
        rw [midpoint_eq_smul_add, invOf_eq_inv, ← ht₁, ← ht₂]
        module
    have hpos := mem_openEdgeHalfPlane_iff.mp
      (mem_openEdgeHalfPlane_of_mem_openSegment_ne hQconv hne hmid_open)
    have hzero := areaForm_edgeVec_eq_zero_of_mem_segment (o := o) Q j₂ hmid2
    rw [vsub_eq_sub, hzero] at hpos
    exact lt_irrefl 0 hpos
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa only [Fintype.card_fin] using hcard

/-- **Theorem 5 (``)**: for every maximum-perimeter convex polygon `Q`
circumscribed about a strictly positively convex polygon `C`, every side `j` of `Q` contains at
least one and at most two vertices of `C`, and if `C k` is the unique vertex of `C` on side `j`,
then `dist (Q j) (C k) * Real.cot (interiorAngleAt Q j) =
dist (Q (finRotate m j)) (C k) * Real.cot (interiorAngleAt Q (finRotate m j))`.

(In fact, by `IsMaxPerimeterCircumscribed.two_vertices_on_side`, every side contains exactly two
vertices of `C`, so the uniqueness branch holds vacuously.) -/
theorem thm_circum_perim {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o)
    (hQ : IsMaxPerimeterCircumscribed o Q C) (j : Fin m)
    [DecidablePred fun k : Fin n ↦ C k ∈ segment ℝ (Q j) (Q (finRotate m j))] :
    (1 ≤ (Finset.univ.filter fun k : Fin n ↦
        C k ∈ segment ℝ (Q j) (Q (finRotate m j))).card ∧
      (Finset.univ.filter fun k : Fin n ↦
        C k ∈ segment ℝ (Q j) (Q (finRotate m j))).card ≤ 2) ∧
    (∀ k : Fin n,
      (Finset.univ.filter fun r : Fin n ↦
        C r ∈ segment ℝ (Q j) (Q (finRotate m j))) = {k} →
      dist (Q j) (C k) * Real.cot (interiorAngleAt Q j) =
        dist (Q (finRotate m j)) (C k) * Real.cot (interiorAngleAt Q (finRotate m j))) := by
  have hcard := hQ.two_vertices_on_side hC j
  refine ⟨⟨by omega, by omega⟩, fun k hk ↦ ?_⟩
  exfalso
  have h1 := congrArg Finset.card hk
  rw [hcard, Finset.card_singleton] at h1
  omega

end MaximumPerimeter

end Papers.arxiv_2101_03061
