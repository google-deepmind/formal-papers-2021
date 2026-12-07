module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.CircumscribedDefs

import PaperLib.Geometry.Polygon.Convex.FanDissection
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import PaperLib.Geometry.Polygon.Quadrilateral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Star Apexes, Star-Hull Containment, and Boundedness for Circumscribed Polygons

Perimeter-diameter bound, external star apexes `starApex`, star hull `starHull`, universal
containment `Q.hull ℝ ⊆ starHull o C` for every convex polygon `Q` circumscribed about `C`, and
upper boundedness of circumscribed diameter and perimeter sets (Section 4 of `arXiv:2101.03061v3`).

## Main declarations

* `perimeter_le_four_mul_diam`: every strictly positively convex planar polygon `Q` satisfies
  `Q.perimeter ≤ 4 * Metric.diam (Q.hull ℝ)` independently of its vertex count.
* `areaForm_edgeVec_prev_next_pos`, `starApex`, `starApex_def`, `starHull`, `starHull_def`,
  `hull_subset_starHull`, `starApex_mem_line_prev`, `starApex_mem_line_next`,
  `areaForm_edgeVec_starApex_neg`.
* `IsCircumscribedAbout.hull_subset_starHull`, `IsCircumscribedAbout.diam_hull_le_diam_starHull`,
  `bddAbove_circumscribedDiameterSet`, `bddAbove_circumscribedPerimeterSet`.
* `starApex_sub_prev_eq`, `starApex_sub_next_eq`, `starApex_mem_openEdgeHalfPlane_of_nonadj`,
  `starApex_mem_closedEdgeHalfPlane_of_ne`, `starApex_rotate`, `starHull_rotate`.

## Source correspondence

* `arxiv_re_revised.tex` (``,
  ``, lines 400–408, 447–451):
  - Existence/boundedness of `P(C)` and circumscribed diameter:
    `bddAbove_circumscribedPerimeterSet`, `bddAbove_circumscribedDiameterSet`.
  - Star apexes `x_i` and star hull `X = conv {x_i}`: `starApex`, `starHull`,
    `IsCircumscribedAbout.hull_subset_starHull`, `IsCircumscribedAbout.diam_hull_le_diam_starHull`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

/-! ### Section 1: Uniform Perimeter-Diameter Bound for Convex Polygons -/

section PerimeterBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma vertex_cone_decomp {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) (k r : Fin m) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      P r - P k = c₁ • (P ((finRotate m).symm k) - P k) + c₂ • (P (finRotate m k) - P k) ∧
      (r ≠ k → r ≠ (finRotate m).symm k → r ≠ finRotate m k → 0 < c₁ ∧ 0 < c₂) := by
  let p := (finRotate m).symm k
  let q := finRotate m k
  have hpk : finRotate m p = k := (finRotate m).apply_symm_apply k
  have ha : 0 < o.areaForm (P.edgeVec p) (P.edgeVec k) := areaForm_edgeVec_prev_self_pos hP k
  let e₁ := P p - P k
  let e₂ := P q - P k
  have he₁ : e₁ = -P.edgeVec p := by rw [edgeVec_def, hpk, vsub_eq_sub]; dsimp only [e₁]; abel
  have he₂ : e₂ = P.edgeVec k := by rw [edgeVec_def, vsub_eq_sub]
  have ha21 : 0 < o.areaForm e₂ e₁ := by
    rw [he₁, he₂, map_neg, o.areaForm_swap (P.edgeVec k) (P.edgeVec p), neg_neg]; exact ha
  have hli : LinearIndependent ℝ ![e₁, e₂] :=
    o.areaForm_ne_zero_iff_linearIndependent.mp
      (by rw [o.areaForm_swap]; exact neg_ne_zero.mpr ha21.ne')
  have hspan : Submodule.span ℝ (Set.range ![e₁, e₂]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have hmem : P r - P k ∈ Submodule.span ℝ (Set.range ![e₁, e₂]) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [Fin.sum_univ_two] at hc
  have hcomb : P r - P k = c 0 • e₁ + c 1 • e₂ := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
  have hcr1 : o.areaForm (P.edgeVec k) (P r - P k) = c 0 * o.areaForm e₂ e₁ := by
    rw [hcomb, map_add, map_smul, map_smul, ← he₂, o.areaForm_apply_self, smul_zero, add_zero,
      smul_eq_mul]
  have hcr2 : o.areaForm (P.edgeVec p) (P r - P p) =
      c 1 * o.areaForm (P.edgeVec p) (P.edgeVec k) := by
    rw [show P r - P p = (P r - P k) + P.edgeVec p by rw [edgeVec_def, hpk, vsub_eq_sub]; abel,
      map_add, o.areaForm_apply_self, add_zero, hcomb, map_add, map_smul, map_smul, he₁, he₂,
      map_neg, o.areaForm_apply_self, neg_zero, smul_zero, zero_add, smul_eq_mul]
  have hge1 : 0 ≤ o.areaForm (P.edgeVec k) (P r - P k) := by
    have := mem_closedEdgeHalfPlane_iff.mp
      (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane hP.isWeaklyPosConvex
        (P.apply_mem_hull ℝ r)) k)
    rwa [vsub_eq_sub] at this
  have hge2 : 0 ≤ o.areaForm (P.edgeVec p) (P r - P p) := by
    have := mem_closedEdgeHalfPlane_iff.mp
      (mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane hP.isWeaklyPosConvex
        (P.apply_mem_hull ℝ r)) p)
    rwa [vsub_eq_sub] at this
  refine ⟨c 0, c 1, nonneg_of_mul_nonneg_left (hcr1 ▸ hge1) ha21,
    nonneg_of_mul_nonneg_left (hcr2 ▸ hge2) ha, hcomb, fun hrk hrp hrq ↦ ?_⟩
  have hpos1 : 0 < o.areaForm (P.edgeVec k) (P r - P k) :=
    mem_openEdgeHalfPlane_iff.mp (hP.vertex_mem_openEdgeHalfPlane k r hrk hrq)
  have hpos2 : 0 < o.areaForm (P.edgeVec p) (P r - P p) :=
    mem_openEdgeHalfPlane_iff.mp (hP.vertex_mem_openEdgeHalfPlane p r hrp (hpk.symm ▸ hrk))
  exact ⟨pos_of_mul_pos_left (hcr1 ▸ hpos1) ha21.le, pos_of_mul_pos_left (hcr2 ▸ hpos2) ha.le⟩

private lemma inner_local_max_is_global {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) (u : E) (k : Fin m)
    (hl : ⟪u, P ((finRotate m).symm k)⟫ ≤ ⟪u, P k⟫)
    (hr : ⟪u, P (finRotate m k)⟫ ≤ ⟪u, P k⟫) (r : Fin m) : ⟪u, P r⟫ ≤ ⟪u, P k⟫ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcomb, _⟩ := vertex_cone_decomp hP k r
  have hdiff : ⟪u, P r⟫ - ⟪u, P k⟫ =
      c₁ * (⟪u, P ((finRotate m).symm k)⟫ - ⟪u, P k⟫) +
        c₂ * (⟪u, P (finRotate m k)⟫ - ⟪u, P k⟫) := by
    rw [← inner_sub_right, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_right, inner_sub_right]
  nlinarith

private lemma inner_local_min_is_global {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) (u : E) (k : Fin m)
    (hl : ⟪u, P k⟫ ≤ ⟪u, P ((finRotate m).symm k)⟫)
    (hr : ⟪u, P k⟫ ≤ ⟪u, P (finRotate m k)⟫) (r : Fin m) : ⟪u, P k⟫ ≤ ⟪u, P r⟫ := by
  have h := inner_local_max_is_global hP (-u) k
    (by simpa [inner_neg_left] using hl) (by simpa [inner_neg_left] using hr) r
  simpa [inner_neg_left] using h

private lemma inner_global_min_adjacent {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) {u : E} (hu : u ≠ 0)
    (hmin : ∀ r : Fin m, ⟪u, P ⟨0, by have := hP.three_le; omega⟩⟫ ≤ ⟪u, P r⟫)
    {s : Fin m} (hs : ⟪u, P s⟫ = ⟪u, P ⟨0, by have := hP.three_le; omega⟩⟫)
    (hs0 : s ≠ ⟨0, by have := hP.three_le; omega⟩)
    (hs1 : s ≠ finRotate m ⟨0, by have := hP.three_le; omega⟩)
    (hs_prev : s ≠ (finRotate m).symm ⟨0, by have := hP.three_le; omega⟩) : False := by
  let z : Fin m := ⟨0, by have := hP.three_le; omega⟩
  obtain ⟨c₁, c₂, _, _, hcomb, hpos⟩ := vertex_cone_decomp hP z s
  obtain ⟨hc₁, hc₂⟩ := hpos hs0 hs_prev hs1
  have hdiff : ⟪u, P s⟫ - ⟪u, P z⟫ =
      c₁ * (⟪u, P ((finRotate m).symm z)⟫ - ⟪u, P z⟫) +
        c₂ * (⟪u, P (finRotate m z)⟫ - ⟪u, P z⟫) := by
    rw [← inner_sub_right, hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_right, inner_sub_right]
  have hp1 : 0 ≤ ⟪u, P ((finRotate m).symm z)⟫ - ⟪u, P z⟫ := sub_nonneg.mpr (hmin _)
  have hp2 : 0 ≤ ⟪u, P (finRotate m z)⟫ - ⟪u, P z⟫ := sub_nonneg.mpr (hmin _)
  have hz1 : ⟪u, P ((finRotate m).symm z) - P z⟫ = 0 := by rw [inner_sub_right]; nlinarith
  have hz2 : ⟪u, P (finRotate m z) - P z⟫ = 0 := by rw [inner_sub_right]; nlinarith
  let w := o.rightAngleRotation u
  have hli : LinearIndependent ℝ ![u, w] := by
    rw [← o.areaForm_ne_zero_iff_linearIndependent, o.areaForm_rightAngleRotation_right,
      inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hspan : Submodule.span ℝ (Set.range ![u, w]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have horth_mul : ∀ v : E, ⟪u, v⟫ = 0 → ∃ t : ℝ, v = t • w := fun v hv ↦ by
    have hvm : v ∈ Submodule.span ℝ (Set.range ![u, w]) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hvm
    obtain ⟨c, hc⟩ := hvm
    rw [Fin.sum_univ_two] at hc
    have hv_eq : v = c 0 • u + c 1 • w := by
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
    have hc0 : c 0 = 0 := by
      have hi := congrArg (inner ℝ u) hv_eq
      rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm w u, o.inner_rightAngleRotation_self u, mul_zero, add_zero,
        real_inner_self_eq_norm_sq] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
    exact ⟨c 1, by rw [hv_eq, hc0, zero_smul, zero_add]⟩
  obtain ⟨t₁, ht₁⟩ := horth_mul _ hz1
  obtain ⟨t₂, ht₂⟩ := horth_mul _ hz2
  have ha := areaForm_edgeVec_prev_self_pos hP z
  have hpi : finRotate m ((finRotate m).symm z) = z := (finRotate m).apply_symm_apply z
  have heq_a : o.areaForm (P.edgeVec ((finRotate m).symm z)) (P.edgeVec z) =
      -o.areaForm (P ((finRotate m).symm z) - P z) (P (finRotate m z) - P z) := by
    rw [edgeVec_def, edgeVec_def, hpi, vsub_eq_sub, vsub_eq_sub,
      show P z - P ((finRotate m).symm z) = -(P ((finRotate m).symm z) - P z) by abel,
      map_neg, LinearMap.neg_apply]
  have hzero : o.areaForm (t₁ • w) (t₂ • w) = 0 := by
    rw [map_smul, map_smul, LinearMap.smul_apply, o.areaForm_apply_self, smul_zero, smul_zero]
  rw [heq_a, ht₁, ht₂, hzero, neg_zero] at ha
  exact lt_irrefl 0 ha

private lemma sum_abs_inner_edgeVec_le_two_mul_diam_of_min_zero {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} {P : Polygon E m} (hP : P.IsStrictlyPosConvex o) {u : E} (hu : ‖u‖ = 1)
    (hmin0 : ∀ r : Fin m, ⟪u, P ⟨0, by have := hP.three_le; omega⟩⟫ ≤ ⟪u, P r⟫) :
    ∑ k : Fin m, |⟪u, P.edgeVec k⟫| ≤ 2 * Metric.diam (P.hull ℝ) := by
  classical
  have hm3 : 3 ≤ m := hP.three_le
  have : NeZero m := ⟨by omega⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let g : Fin m → ℝ := fun k ↦ ⟪u, P k⟫
  let z : Fin m := ⟨0, by omega⟩
  have hz0 : z = 0 := rfl
  obtain ⟨b_any, _, hb_any_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin m)) g Finset.univ_nonempty
  let M := g b_any
  have hM_ge : ∀ r : Fin m, g r ≤ M := fun r ↦ hb_any_max r (Finset.mem_univ r)
  let B := Finset.univ.filter fun k : Fin m ↦ g k = M
  have hB_ne : B.Nonempty := ⟨b_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let b : Fin m := B.min' hB_ne
  have hb_eq : g b = M := (Finset.mem_filter.mp (B.min'_mem hB_ne)).2
  have hrot_lt : ∀ (k : Fin m) (hk : k.val + 1 < m), finRotate m k = ⟨k.val + 1, hk⟩ :=
    fun k hk ↦ Fin.ext (Fin.coe_finRotate_of_add_one_lt hk)
  have hsym_gt : ∀ (k : Fin m) (_ : 0 < k.val), (finRotate m).symm k = ⟨k.val - 1, by omega⟩ := by
    intro k hk
    have hlt : k.val - 1 + 1 < m := by omega
    apply (finRotate m).symm_apply_eq.mpr
    rw [hrot_lt ⟨k.val - 1, by omega⟩ hlt]; ext; dsimp; omega
  have h0r : finRotate m z = ⟨1, by omega⟩ := hrot_lt z (by dsimp [z]; omega)
  have h0p : (finRotate m).symm z = ⟨m - 1, by omega⟩ := (finRotate m).symm_apply_eq.mpr <| by
    ext; rw [Fin.coe_finRotate_eq_ite]; simp [show m - 1 + 1 = m by omega]; rfl
  have harc1 : ∀ k : Fin m, k.val < b.val → g k ≤ g (finRotate m k) := by
    intro k hkb
    by_contra hlt
    push Not at hlt
    have hk_ne0 : k ≠ z := fun h ↦ by
      rw [h] at hlt; exact not_lt_of_ge (hmin0 (finRotate m z)) hlt
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun hv ↦ hk_ne0 (Fin.ext hv)
    let T := Finset.univ.filter fun j : Fin m ↦ k.val + 1 ≤ j.val ∧ j.val ≤ b.val
    have hT_ne : T.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, le_rfl⟩⟩
    obtain ⟨r, hrT, hr_min⟩ := Finset.exists_min_image T g hT_ne
    have hr_bounds := (Finset.mem_filter.mp hrT).2
    have hr_lt_b : r.val < b.val := by
      have hk1T : (⟨k.val + 1, by omega⟩ : Fin m) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
      have hgk1 : g (⟨k.val + 1, by omega⟩ : Fin m) = g (finRotate m k) := by
        rw [hrot_lt k (by omega)]
      have hrb : g r < g b := calc
        g r ≤ g ⟨k.val + 1, by omega⟩ := hr_min _ hk1T
        _ = g (finRotate m k) := hgk1
        _ < g k := hlt
        _ ≤ M := hM_ge k
        _ = g b := hb_eq.symm
      exact lt_of_le_of_ne hr_bounds.2 fun heq ↦ hrb.ne (congrArg g (Fin.ext heq))
    have hrl : g r ≤ g ((finRotate m).symm r) := by
      rw [hsym_gt r (by omega)]
      by_cases heq : r.val = k.val + 1
      · have hreq : (⟨r.val - 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        have hrk : r = finRotate m k := by rw [hrot_lt k (by omega)]; ext; dsimp; omega
        rw [hreq, hrk]; exact hlt.le
      · exact hr_min ⟨r.val - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
    have hrr : g r ≤ g (finRotate m r) := by
      rw [hrot_lt r (by omega)]
      exact hr_min ⟨r.val + 1, by omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
    have hr_glob : g r = g z :=
      le_antisymm (inner_local_min_is_global hP u r hrl hrr z) (hmin0 r)
    exact inner_global_min_adjacent hP hu_ne hmin0 hr_glob
      (fun h ↦ by have := congrArg Fin.val h; dsimp [z] at this; omega)
      (fun h ↦ by rw [h0r] at h; have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by rw [h0p] at h; have := congrArg Fin.val h; dsimp at this; omega)
  have harc2 : ∀ k : Fin m, b.val ≤ k.val → g (finRotate m k) ≤ g k := by
    intro k hbk
    by_cases hklast : k.val = m - 1
    · have hkr : finRotate m k = z := by
        ext; rw [Fin.coe_finRotate_eq_ite]; simp [show k.val + 1 = m by omega]; rfl
      rw [hkr]; exact hmin0 k
    · by_contra hlt
      push Not at hlt
      have hb_pos : 0 < b.val := by
        refine Nat.pos_of_ne_zero fun hb0 ↦ ?_
        have hbz : b = z := Fin.ext hb0
        have hle : g (finRotate m k) ≤ g z := by rw [← hbz, hb_eq]; exact hM_ge _
        linarith [hmin0 k]
      let T := Finset.univ.filter fun j : Fin m ↦ k.val + 1 ≤ j.val
      have hT_ne : T.Nonempty := ⟨⟨k.val + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      obtain ⟨r, hrT, hr_max⟩ := Finset.exists_max_image T g hT_ne
      have hr_ge : k.val + 1 ≤ r.val := (Finset.mem_filter.mp hrT).2
      have hrl : g ((finRotate m).symm r) ≤ g r := by
        rw [hsym_gt r (by omega)]
        by_cases heq : r.val = k.val + 1
        · have hreq : (⟨r.val - 1, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
          have hrk : r = finRotate m k := by rw [hrot_lt k (by omega)]; ext; dsimp; omega
          rw [hreq, hrk]; exact hlt.le
        · exact hr_max ⟨r.val - 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      have hrr : g (finRotate m r) ≤ g r := by
        by_cases hrlast : r.val = m - 1
        · have hrz : finRotate m r = z := by
            ext; rw [Fin.coe_finRotate_eq_ite]; simp [show r.val + 1 = m by omega]; rfl
          rw [hrz]
          have hgk1 : g (finRotate m k) ≤ g r := by
            rw [hrot_lt k (by omega)]
            exact hr_max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
          linarith [hmin0 k]
        · rw [hrot_lt r (by omega)]
          exact hr_max ⟨r.val + 1, by omega⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      have hr_glob : g r = M :=
        le_antisymm (hM_ge r) (hb_eq ▸ inner_local_max_is_global hP u r hrl hrr b)
      let S := Finset.univ.filter fun j : Fin m ↦ b.val ≤ j.val ∧ j.val ≤ r.val
      have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk, by omega⟩⟩
      obtain ⟨s, hsS, hs_min⟩ := Finset.exists_min_image S g hS_ne
      have hs_bounds := (Finset.mem_filter.mp hsS).2
      have hs_lt_M : g s < M := calc
        g s ≤ g k := hs_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk, by omega⟩)
        _ < g (finRotate m k) := hlt
        _ ≤ M := hM_ge _
      have hs_gt_b : b.val < s.val :=
        lt_of_le_of_ne hs_bounds.1 fun heq ↦ hs_lt_M.ne (hb_eq ▸ congrArg g (Fin.ext heq.symm))
      have hs_lt_r : s.val < r.val :=
        lt_of_le_of_ne hs_bounds.2 fun heq ↦ hs_lt_M.ne (hr_glob ▸ congrArg g (Fin.ext heq))
      have hsl : g s ≤ g ((finRotate m).symm s) := by
        rw [hsym_gt s (by omega)]
        exact hs_min ⟨s.val - 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      have hsr : g s ≤ g (finRotate m s) := by
        rw [hrot_lt s (by omega)]
        exact hs_min ⟨s.val + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
      have hs_glob : g s = g z :=
        le_antisymm (inner_local_min_is_global hP u s hsl hsr z) (hmin0 s)
      exact inner_global_min_adjacent hP hu_ne hmin0 hs_glob
        (fun h ↦ by have := congrArg Fin.val h; dsimp [z] at this; omega)
        (fun h ↦ by rw [h0r] at h; have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by rw [h0p] at h; have := congrArg Fin.val h; dsimp at this; omega)
  have hsum_eq : ∑ k : Fin m, |⟪u, P.edgeVec k⟫| = 2 * (g b - g z) := by
    have hsplit : ∑ k : Fin m, |⟪u, P.edgeVec k⟫| =
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < b.val), (g (finRotate m k) - g k)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < b.val),
          (g k - g (finRotate m k))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ k.val < b.val)]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt := (Finset.mem_filter.mp hk).2
        rw [edgeVec_def, vsub_eq_sub, inner_sub_right]
        exact abs_of_nonneg (sub_nonneg.mpr (harc1 k hlt))
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hge : b.val ≤ k.val := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
        rw [edgeVec_def, vsub_eq_sub, inner_sub_right]
        rw [abs_of_nonpos (sub_nonpos.mpr (harc2 k hge)), neg_sub]
    have htele1 : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < b.val),
        (g (finRotate m k) - g k) = g b - g z := by
      have hgen : ∀ (t : ℕ) (ht : t < m),
          ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < t),
            (g (finRotate m k) - g k) = g ⟨t, ht⟩ - g z := by
        intro t
        induction t with
        | zero => intro ht; simp [z]
        | succ t ih =>
          intro ht
          have hsub : Finset.univ.filter (fun k : Fin m ↦ k.val < t + 1) =
              insert ⟨t, by omega⟩ (Finset.univ.filter (fun k : Fin m ↦ k.val < t)) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          rw [hsub, Finset.sum_insert (by simp), ih (by omega),
            hrot_lt ⟨t, by omega⟩ (by dsimp; omega)]
          ring
      exact hgen b.val b.isLt
    have hsum0 : ∑ k : Fin m, (g (finRotate m k) - g k) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate m) g, sub_self]
    have htele2 : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < b.val),
        (g k - g (finRotate m k)) = g b - g z := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin m ↦ k.val < b.val) (f := fun k ↦ g (finRotate m k) - g k)
      rw [hsum0, htele1] at h1
      have hneg : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < b.val),
          (g k - g (finRotate m k)) =
          -(∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ k.val < b.val),
            (g (finRotate m k) - g k)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [hsplit, htele1, htele2]; ring
  rw [hsum_eq]
  have hdiff : g b - g z ≤ dist (P b) (P z) := by
    calc g b - g z = ⟪u, P b - P z⟫ := by rw [inner_sub_right]
      _ ≤ ‖u‖ * ‖P b - P z‖ := real_inner_le_norm u (P b - P z)
      _ = dist (P b) (P z) := by rw [hu, one_mul, dist_eq_norm]
  have hdiam : dist (P b) (P z) ≤ Metric.diam (P.hull ℝ) :=
    Metric.dist_le_diam_of_mem P.isBounded_hull (P.apply_mem_hull ℝ b) (P.apply_mem_hull ℝ z)
  linarith

private lemma sum_abs_inner_edgeVec_le_two_mul_diam {o : Orientation ℝ E (Fin 2)}
    {m : ℕ} {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) {u : E} (hu : ‖u‖ = 1) :
    ∑ k : Fin m, |⟪u, Q.edgeVec k⟫| ≤ 2 * Metric.diam (Q.hull ℝ) := by
  have hm3 : 3 ≤ m := hQ.three_le
  have : NeZero m := ⟨by omega⟩
  obtain ⟨a, _, ha_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin m)) (fun k ↦ ⟪u, Q k⟫) Finset.univ_nonempty
  let P := (Polygon.rotate^[a.val]) Q
  have hP_conv : ∀ (t : ℕ) (D : Polygon E m), D.IsStrictlyPosConvex o →
      ((Polygon.rotate^[t]) D).IsStrictlyPosConvex o := by
    intro t
    induction t with
    | zero => intro _ h; exact h
    | succ t iht =>
      intro D h; rw [Function.iterate_succ_apply']
      exact (isStrictlyPosConvex_rotate_iff o _).mpr (iht D h)
  have hP_hull : ∀ (t : ℕ) (D : Polygon E m), ((Polygon.rotate^[t]) D).hull ℝ = D.hull ℝ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t iht => intro D; rw [Function.iterate_succ_apply', hull_rotate, iht]
  have hP_apply : ∀ (t : ℕ) (D : Polygon E m) (k : Fin m),
      ((Polygon.rotate^[t]) D) k = D ((finRotate m)^[t] k) := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro D k
      rw [Function.iterate_succ_apply', rotate_apply, iht, ← Function.iterate_succ_apply]
  have hP_edge : ∀ (t : ℕ) (D : Polygon E m) (k : Fin m),
      ((Polygon.rotate^[t]) D).edgeVec k = D.edgeVec ((finRotate m)^[t] k) := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t iht =>
      intro D k
      rw [Function.iterate_succ_apply', edgeVec_rotate, iht, ← Function.iterate_succ_apply]
  have hrot0 : (finRotate m)^[a.val] ⟨0, by omega⟩ = a := by
    have haux : ∀ (t : ℕ) (j : Fin m),
        (finRotate m)^[t] j = j + ⟨t % m, Nat.mod_lt t (NeZero.pos m)⟩ := by
      intro t
      induction t with
      | zero => intro j; simp
      | succ t iht =>
        intro j; rw [Function.iterate_succ_apply', iht, finRotate_apply]
        ext; simp [Fin.val_add, Nat.add_mod, add_assoc]
    rw [haux, show (⟨0, by omega⟩ : Fin m) = 0 from rfl, zero_add]
    ext; simp [Nat.mod_eq_of_lt a.isLt]
  have hmin0 : ∀ r : Fin m, ⟪u, P ⟨0, by omega⟩⟫ ≤ ⟪u, P r⟫ := fun r ↦ by
    rw [hP_apply, hP_apply, hrot0]
    exact ha_min _ (Finset.mem_univ _)
  have hsumP : ∑ k : Fin m, |⟪u, P.edgeVec k⟫| = ∑ k : Fin m, |⟪u, Q.edgeVec k⟫| := by
    have hbij : ∑ k : Fin m, |⟪u, Q.edgeVec ((finRotate m)^[a.val] k)⟫| =
        ∑ k : Fin m, |⟪u, Q.edgeVec k⟫| :=
      Equiv.sum_comp ((finRotate m) ^ a.val) (fun k ↦ |⟪u, Q.edgeVec k⟫|)
    simpa only [P, hP_edge] using hbij
  rw [← hsumP, ← hP_hull a.val Q]
  exact sum_abs_inner_edgeVec_le_two_mul_diam_of_min_zero (hP_conv a.val Q hQ) hu hmin0

/-- Every strictly positively convex planar polygon `Q` has perimeter at most
`4 * Metric.diam (Q.hull ℝ)`, independently of the number of vertices `m`. -/
theorem perimeter_le_four_mul_diam {o : Orientation ℝ E (Fin 2)} {m : ℕ}
    {Q : Polygon E m} (hQ : Q.IsStrictlyPosConvex o) :
    Q.perimeter ≤ 4 * Metric.diam (Q.hull ℝ) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
    rw [Fact.out (p := Module.finrank ℝ E = 2)]; norm_num)
  let b : OrthonormalBasis (Fin 2) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out (p := Module.finrank ℝ E = 2)))
  have hnorm_le : ∀ v : E, ‖v‖ ≤ |⟪b 0, v⟫| + |⟪b 1, v⟫| := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = ⟪b 0, v⟫ ^ 2 + ⟪b 1, v⟫ ^ 2 := by
      have hp := b.sum_sq_inner_right v
      rw [Fin.sum_univ_two] at hp
      exact hp.symm
    have hle : ‖v‖ ^ 2 ≤ (|⟪b 0, v⟫| + |⟪b 1, v⟫|) ^ 2 := by
      rw [hsq, add_sq, sq_abs, sq_abs]
      nlinarith [abs_nonneg ⟪b 0, v⟫, abs_nonneg ⟪b 1, v⟫]
    exact le_of_sq_le_sq hle (by positivity)
  have hper : Q.perimeter = ∑ k : Fin m, ‖Q.edgeVec k‖ := by
    simp only [perimeter_def, edgeLength_def, edgeVec_def, vsub_eq_sub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dist_eq_norm_sub']
  calc Q.perimeter = ∑ k : Fin m, ‖Q.edgeVec k‖ := hper
    _ ≤ ∑ k : Fin m, (|⟪b 0, Q.edgeVec k⟫| + |⟪b 1, Q.edgeVec k⟫|) :=
        Finset.sum_le_sum fun k _ ↦ hnorm_le (Q.edgeVec k)
    _ = (∑ k : Fin m, |⟪b 0, Q.edgeVec k⟫|) + (∑ k : Fin m, |⟪b 1, Q.edgeVec k⟫|) :=
        Finset.sum_add_distrib
    _ ≤ 2 * Metric.diam (Q.hull ℝ) + 2 * Metric.diam (Q.hull ℝ) :=
        add_le_add
          (sum_abs_inner_edgeVec_le_two_mul_diam hQ (b.orthonormal.1 0))
          (sum_abs_inner_edgeVec_le_two_mul_diam hQ (b.orthonormal.1 1))
    _ = 4 * Metric.diam (Q.hull ℝ) := by ring

end PerimeterBound

/-! ### Section 2: Star Apexes, Star-Hull Containment, and Boundedness -/

section StarHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

private lemma oangle_sign_eq_one_of_areaForm_pos' {o : Orientation ℝ E (Fin 2)} {x y : E}
    (h : 0 < o.areaForm x y) : (o.oangle x y).sign = 1 := by
  have hx : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero, LinearMap.zero_apply] at h; exact lt_irrefl 0 h
  have hy : y ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at h; exact lt_irrefl 0 h
  rw [o.areaForm_eq_norm_mul_norm_mul_sin_oangle x y] at h
  have hn : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  exact sign_pos ((mul_pos_iff_of_pos_left hn).mp h)

/-- Under `IsStrictlyPosConvex` and `HasConsecAngleSumGtPi`, edge vectors `(finRotate n).symm i`
and `finRotate n i` have strictly positive `areaForm`, so their supporting lines meet at a unique
external apex. -/
theorem areaForm_edgeVec_prev_next_pos {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    (i : Fin n) :
    0 < o.areaForm (C.edgeVec ((finRotate n).symm i)) (C.edgeVec (finRotate n i)) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  let r := finRotate n q
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have he_p : C.edgeVec p = C i - C p := by rw [edgeVec_def, hpi, vsub_eq_sub]
  have he_i : C.edgeVec i = C q - C i := by rw [edgeVec_def, vsub_eq_sub]
  have he_q : C.edgeVec q = C r - C q := by rw [edgeVec_def, vsub_eq_sub]
  have hp_ne0 : C.edgeVec p ≠ 0 := by
    rw [edgeVec_def, hpi, vsub_ne_zero]
    have hne := (hC.isWeaklyPosConvex.hasNondegenerateEdges p).symm
    rwa [hpi] at hne
  have hi_ne0 : C.edgeVec i ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hC.isWeaklyPosConvex.hasNondegenerateEdges i).symm
  have hq_ne0 : C.edgeVec q ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]; exact (hC.isWeaklyPosConvex.hasNondegenerateEdges q).symm
  have ho_pi : (o.oangle (C.edgeVec p) (C.edgeVec i)).sign = 1 :=
    oangle_sign_eq_one_of_areaForm_pos' (areaForm_edgeVec_prev_self_pos hC i)
  have ho_iq : (o.oangle (C.edgeVec i) (C.edgeVec q)).sign = 1 :=
    oangle_sign_eq_one_of_areaForm_pos' (areaForm_edgeVec_self_next_pos hC i)
  let α : ℝ := EuclideanGeometry.angle (C.edgeVec p) 0 (C.edgeVec i)
  let β : ℝ := EuclideanGeometry.angle (C.edgeVec i) 0 (C.edgeVec q)
  have hα_eq : α = Real.pi - interiorAngleAt C i := by
    rw [interiorAngleAt_def]
    change EuclideanGeometry.angle (C.edgeVec p) 0 (C.edgeVec i) =
      Real.pi - EuclideanGeometry.angle (C p) (C i) (C q)
    have h180 : EuclideanGeometry.angle (C p) (C i) (C i + C.edgeVec p) = Real.pi := by
      rw [EuclideanGeometry.angle_eq_pi_iff_sbtw]
      refine ⟨?_, ?_, ?_⟩
      · rw [Wbtw, affineSegment_eq_segment, segment_eq_image]
        refine ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only
        rw [he_p, show (1 - (2 : ℝ)⁻¹) • C p + (2 : ℝ)⁻¹ • (C i + (C i - C p)) = C i by module]
      · have hne_pi := hC.isWeaklyPosConvex.hasNondegenerateEdges p
        rw [hpi] at hne_pi
        exact hne_pi.symm
      · intro h; rw [eq_comm, add_eq_left] at h; exact hp_ne0 h
    have hpi_ang := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (C q) h180
    have hstr : EuclideanGeometry.angle (C q) (C i) (C i + C.edgeVec p) = α := by
      simp only [α, EuclideanGeometry.angle, vsub_eq_sub, sub_zero, add_sub_cancel_left, ← he_i]
      rw [InnerProductGeometry.angle_comm]
    rw [EuclideanGeometry.angle_comm (C q) (C i) (C p), hstr] at hpi_ang
    linarith
  have hβ_eq : β = Real.pi - interiorAngleAt C q := by
    rw [interiorAngleAt_def]
    have hqp' : (finRotate n).symm q = i := (finRotate n).symm_apply_apply i
    rw [hqp']
    change EuclideanGeometry.angle (C.edgeVec i) 0 (C.edgeVec q) =
      Real.pi - EuclideanGeometry.angle (C i) (C q) (C r)
    have h180 : EuclideanGeometry.angle (C i) (C q) (C q + C.edgeVec i) = Real.pi := by
      rw [EuclideanGeometry.angle_eq_pi_iff_sbtw]
      refine ⟨?_, (hC.isWeaklyPosConvex.hasNondegenerateEdges i).symm, ?_⟩
      · rw [Wbtw, affineSegment_eq_segment, segment_eq_image]
        refine ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp only
        rw [he_i, show (1 - (2 : ℝ)⁻¹) • C i + (2 : ℝ)⁻¹ • (C q + (C q - C i)) = C q by module]
      · intro h; rw [eq_comm, add_eq_left] at h; exact hi_ne0 h
    have hpi_ang := EuclideanGeometry.angle_add_angle_eq_pi_of_angle_eq_pi (C r) h180
    have hstr : EuclideanGeometry.angle (C r) (C q) (C q + C.edgeVec i) = β := by
      simp only [β, EuclideanGeometry.angle, vsub_eq_sub, sub_zero, add_sub_cancel_left, ← he_q]
      rw [InnerProductGeometry.angle_comm]
    rw [EuclideanGeometry.angle_comm (C r) (C q) (C i), hstr] at hpi_ang
    linarith
  have hα_pos : 0 < α := by rw [hα_eq]; linarith [interiorAngleAt_lt_pi hC i]
  have hβ_pos : 0 < β := by rw [hβ_eq]; linarith [interiorAngleAt_lt_pi hC q]
  have hαβ_lt : α + β < Real.pi := by
    rw [hα_eq, hβ_eq]; linarith [hasConsecAngleSumGtPi_iff.mp hAng i]
  have ho_pq : o.oangle (C.edgeVec p) (C.edgeVec q) = ((α + β : ℝ) : Real.Angle) := by
    rw [← o.oangle_add hp_ne0 hi_ne0 hq_ne0,
      o.oangle_eq_angle_of_sign_eq_one ho_pi,
      o.oangle_eq_angle_of_sign_eq_one ho_iq,
      Real.Angle.coe_add]
    simp only [α, β, EuclideanGeometry.angle, vsub_eq_sub, sub_zero]
  rw [o.areaForm_eq_norm_mul_norm_mul_sin_oangle, ho_pq, Real.Angle.sin_coe]
  exact mul_pos (mul_pos (norm_pos_iff.mpr hp_ne0) (norm_pos_iff.mpr hq_ne0))
    (Real.sin_pos_of_pos_of_lt_pi (add_pos hα_pos hβ_pos) hαβ_lt)

/-- The **star apex** `starApex o C i` where the supporting lines of edges `(finRotate n).symm i`
and `finRotate n i` intersect. -/
noncomputable def starApex (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) :
    E :=
  let p := (finRotate n).symm i
  let q := finRotate n i
  let t := o.areaForm (C q - C i) (C.edgeVec q) / o.areaForm (C.edgeVec p) (C.edgeVec q)
  C i + t • C.edgeVec p

/-- Definitional unfolding of `starApex`. -/
theorem starApex_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) :
    starApex o C i =
      C i + (o.areaForm (C (finRotate n i) - C i) (C.edgeVec (finRotate n i)) /
        o.areaForm (C.edgeVec ((finRotate n).symm i)) (C.edgeVec (finRotate n i))) •
        C.edgeVec ((finRotate n).symm i) := by
  rfl

/-- The **star hull** `starHull o C` containing `C` and all external star apexes. -/
noncomputable def starHull (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) : Set E :=
  convexHull ℝ (C.vertexSet ∪ range (starApex o C))

/-- Definitional unfolding of `starHull`. -/
theorem starHull_def (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) :
    starHull o C = convexHull ℝ (C.vertexSet ∪ range (starApex o C)) := by
  rfl

/-- `C.hull ℝ` is contained in `starHull o C`. -/
theorem hull_subset_starHull (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) :
    C.hull ℝ ⊆ starHull o C :=
  convexHull_mono subset_union_left

/-- The star apex `starApex o C i` lies on the affine line of edge `(finRotate n).symm i`. -/
theorem starApex_mem_line_prev (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n)
    (i : Fin n) :
    o.areaForm (C.edgeVec ((finRotate n).symm i))
      (starApex o C i - C ((finRotate n).symm i)) = 0 := by
  let p := (finRotate n).symm i
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have he_p : C i - C p = C.edgeVec p := by rw [edgeVec_def, hpi, vsub_eq_sub]
  rw [starApex_def, show C i + (o.areaForm (C (finRotate n i) - C i) (C.edgeVec (finRotate n i)) /
      o.areaForm (C.edgeVec p) (C.edgeVec (finRotate n i))) • C.edgeVec p - C p =
      (C i - C p) + (o.areaForm (C (finRotate n i) - C i) (C.edgeVec (finRotate n i)) /
        o.areaForm (C.edgeVec p) (C.edgeVec (finRotate n i))) • C.edgeVec p by abel,
    he_p, map_add, map_smul, o.areaForm_apply_self, smul_eq_mul, mul_zero, add_zero]

/-- The star apex `starApex o C i` lies on the affine line of edge `finRotate n i`. -/
theorem starApex_mem_line_next {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) (i : Fin n) :
    o.areaForm (C.edgeVec (finRotate n i)) (starApex o C i - C (finRotate n i)) = 0 := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  let den := o.areaForm (C.edgeVec p) (C.edgeVec q)
  have hden : den ≠ 0 := (areaForm_edgeVec_prev_next_pos hC hAng i).ne'
  rw [starApex_def, show C i + (o.areaForm (C q - C i) (C.edgeVec q) / den) • C.edgeVec p - C q =
      -(C q - C i) + (o.areaForm (C q - C i) (C.edgeVec q) / den) • C.edgeVec p by abel]
  rw [map_add, map_neg, map_smul, smul_eq_mul, o.areaForm_swap (C.edgeVec q) (C q - C i),
    o.areaForm_swap (C.edgeVec q) (C.edgeVec p)]
  change -(-o.areaForm (C q - C i) (C.edgeVec q)) +
      (o.areaForm (C q - C i) (C.edgeVec q) / den) * (-den) = 0
  field_simp [hden]
  ring

/-- The star apex `starApex o C i` lies strictly outside edge `i` of `C`. -/
theorem areaForm_edgeVec_starApex_neg {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    (i : Fin n) :
    o.areaForm (C.edgeVec i) (starApex o C i - C i) < 0 := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  have ha_pi : 0 < o.areaForm (C.edgeVec p) (C.edgeVec i) := areaForm_edgeVec_prev_self_pos hC i
  have hnum : 0 < o.areaForm (C q - C i) (C.edgeVec q) := by
    have := areaForm_edgeVec_self_next_pos hC i
    rwa [edgeVec_def, vsub_eq_sub] at this
  have ht_pos : 0 < o.areaForm (C q - C i) (C.edgeVec q) /
      o.areaForm (C.edgeVec p) (C.edgeVec q) :=
    div_pos hnum (areaForm_edgeVec_prev_next_pos hC hAng i)
  rw [starApex_def, add_sub_cancel_left, map_smul, smul_eq_mul, o.areaForm_swap (C.edgeVec i)]
  exact mul_neg_of_pos_of_neg ht_pos (neg_lt_zero.mpr ha_pi)

/-- `starApex o C i - C ((finRotate n).symm i)` is a `(1 + t)`-multiple of the preceding edge
vector for some `t > 0`. -/
theorem starApex_sub_prev_eq {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) (i : Fin n) :
    ∃ t : ℝ, 0 < t ∧ starApex o C i - C ((finRotate n).symm i) =
      (1 + t) • C.edgeVec ((finRotate n).symm i) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have hnum : 0 < o.areaForm (C q - C i) (C.edgeVec q) := by
    have := areaForm_edgeVec_self_next_pos hC i
    rwa [edgeVec_def, vsub_eq_sub] at this
  let t : ℝ := o.areaForm (C q - C i) (C.edgeVec q) / o.areaForm (C.edgeVec p) (C.edgeVec q)
  refine ⟨t, div_pos hnum (areaForm_edgeVec_prev_next_pos hC hAng i), ?_⟩
  rw [starApex_def, show C i + t • C.edgeVec p - C p = (C i - C p) + t • C.edgeVec p by abel,
    show C i - C p = C.edgeVec p by rw [edgeVec_def, hpi, vsub_eq_sub], add_smul, one_smul]

/-- `C (finRotate n i) - starApex o C i` is a positive multiple of the following edge vector. -/
theorem starApex_sub_next_eq {o : Orientation ℝ E (Fin 2)} {n : ℕ} {C : Polygon E n}
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) (i : Fin n) :
    ∃ s : ℝ, 0 < s ∧ C (finRotate n i) - starApex o C i = s • C.edgeVec (finRotate n i) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  have ha_pi : 0 < o.areaForm (C.edgeVec p) (C.edgeVec i) := areaForm_edgeVec_prev_self_pos hC i
  have hden_pos : 0 < o.areaForm (C.edgeVec p) (C.edgeVec q) :=
    areaForm_edgeVec_prev_next_pos hC hAng i
  let t : ℝ := o.areaForm (C q - C i) (C.edgeVec q) / o.areaForm (C.edgeVec p) (C.edgeVec q)
  let s : ℝ := o.areaForm (C.edgeVec p) (C.edgeVec i) / o.areaForm (C.edgeVec p) (C.edgeVec q)
  refine ⟨s, div_pos ha_pi hden_pos, ?_⟩
  have hli : LinearIndependent ℝ ![C.edgeVec p, C.edgeVec q] :=
    o.areaForm_ne_zero_iff_linearIndependent.mp hden_pos.ne'
  have hspan : Submodule.span ℝ (Set.range ![C.edgeVec p, C.edgeVec q]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have he_mem : C.edgeVec i ∈ Submodule.span ℝ (Set.range ![C.edgeVec p, C.edgeVec q]) :=
    hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at he_mem
  obtain ⟨c, hc⟩ := he_mem
  rw [Fin.sum_univ_two] at hc
  have hcomb : C.edgeVec i = c 0 • C.edgeVec p + c 1 • C.edgeVec q := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
  have hc0 : c 0 = t := by
    have happ := congrArg (fun x ↦ o.areaForm x (C.edgeVec q)) hcomb
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul,
      LinearMap.smul_apply, o.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul,
      edgeVec_def, vsub_eq_sub] at happ
    have hden_ne := hden_pos.ne'
    exact mul_right_cancel₀ hden_ne
      (by linarith [div_mul_cancel₀ (o.areaForm (C q - C i) (C.edgeVec q)) hden_ne])
  have hc1 : c 1 = s := by
    have happ := congrArg (o.areaForm (C.edgeVec p)) hcomb
    rw [map_add, map_smul, map_smul, o.areaForm_apply_self, smul_zero, zero_add,
      smul_eq_mul] at happ
    have hden_ne := hden_pos.ne'
    exact mul_right_cancel₀ hden_ne
      (by linarith [div_mul_cancel₀ (o.areaForm (C.edgeVec p) (C.edgeVec i)) hden_ne])
  rw [hc0, hc1] at hcomb
  rw [starApex_def]
  change C q - (C i + t • C.edgeVec p) = s • C.edgeVec q
  have hci : C.edgeVec i = C q - C i := by rw [edgeVec_def, vsub_eq_sub]
  calc C q - (C i + t • C.edgeVec p)
      = C.edgeVec i - t • C.edgeVec p := by rw [hci]; abel
    _ = (t • C.edgeVec p + s • C.edgeVec q) - t • C.edgeVec p := by rw [hcomb]
    _ = s • C.edgeVec q := by module

private lemma mem_hull_or_exists_out_edge {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (x : E) :
    x ∈ C.hull ℝ ∨ ∃ i : Fin n, o.areaForm (C.edgeVec i) (x - C i) < 0 := by
  by_cases hx : x ∈ C.hull ℝ
  · exact Or.inl hx
  · rw [hC.hull_eq_iInter_closedEdgeHalfPlane, mem_iInter] at hx
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hi
    exact Or.inr ⟨i, lt_of_not_ge hi⟩

private lemma not_out_consec_edges {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {C : Polygon E n} {Q : Polygon E m}
    (hC : C.IsStrictlyPosConvex o) (hQ : IsCircumscribedAbout o Q C)
    (x : E) (hx : x ∈ Q.hull ℝ) (i : Fin n)
    (hi : o.areaForm (C.edgeVec i) (x - C i) < 0)
    (hq_neg : o.areaForm (C.edgeVec (finRotate n i)) (x - C (finRotate n i)) < 0) : False := by
  let q := finRotate n i
  let r := finRotate n q
  have ha_iq : 0 < o.areaForm (C.edgeVec i) (C.edgeVec q) := areaForm_edgeVec_self_next_pos hC i
  have hCq_bd := hQ.vertex_mem_boundary q
  rw [Polygon.boundary, mem_iUnion] at hCq_bd
  obtain ⟨j, hj⟩ := hCq_bd
  have hQ_half : ∀ y ∈ Q.hull ℝ, 0 ≤ o.areaForm (Q.edgeVec j) (y - C q) := fun y hy ↦ by
    have hyj := mem_closedEdgeHalfPlane_iff.mp (mem_iInter.mp
      (hull_subset_iInter_closedEdgeHalfPlane hQ.isStrictlyPosConvex.isWeaklyPosConvex hy) j)
    have hCj : o.areaForm (Q.edgeVec j) (C q - Q j) = 0 := by
      rw [Polygon.edgeSet, affineSegment_eq_segment] at hj
      exact areaForm_edgeVec_eq_zero_of_mem_segment Q j hj
    rw [vsub_eq_sub, show y - Q j = (y - C q) + (C q - Q j) by abel, map_add, hCj, add_zero] at hyj
    exact hyj
  have hCi := hQ_half (C i) (hQ.vertex_mem_hull i)
  have hCr := hQ_half (C r) (hQ.vertex_mem_hull r)
  have hxQ := hQ_half x hx
  let u := C i - C q
  let v := C r - C q
  have hu : u = -C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]; dsimp only [u]; abel
  have hv : v = C.edgeVec q := by rw [edgeVec_def, vsub_eq_sub]
  have huv_pos : 0 < o.areaForm v u := by
    rw [hu, hv, map_neg, o.areaForm_swap (C.edgeVec q) (C.edgeVec i), neg_neg]
    exact ha_iq
  have hli : LinearIndependent ℝ ![u, v] :=
    o.areaForm_ne_zero_iff_linearIndependent.mp
      (by rw [o.areaForm_swap]; exact neg_ne_zero.mpr huv_pos.ne')
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have hx_mem : x - C q ∈ Submodule.span ℝ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
  obtain ⟨c, hc⟩ := hx_mem
  rw [Fin.sum_univ_two] at hc
  have hab : x - C q = c 0 • u + c 1 • v := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
  have ha_neg : c 0 < 0 := by
    have happ := congrArg (o.areaForm (C.edgeVec q)) hab
    rw [map_add, map_smul, map_smul, hu, hv, o.areaForm_apply_self, smul_zero, add_zero,
      map_neg, o.areaForm_swap (C.edgeVec q) (C.edgeVec i), neg_neg, smul_eq_mul] at happ
    rw [happ] at hq_neg
    exact neg_of_mul_neg_left hq_neg ha_iq.le
  have hb_neg : c 1 < 0 := by
    have hx_i : x - C i = (x - C q) + C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]; abel
    rw [hx_i, map_add, o.areaForm_apply_self, add_zero] at hi
    have happ := congrArg (o.areaForm (C.edgeVec i)) hab
    rw [map_add, map_smul, map_smul, hu, hv, map_neg, o.areaForm_apply_self, neg_zero,
      smul_zero, zero_add, smul_eq_mul] at happ
    rw [happ] at hi
    exact neg_of_mul_neg_left hi ha_iq.le
  have happ_j : o.areaForm (Q.edgeVec j) (x - C q) =
      c 0 * o.areaForm (Q.edgeVec j) u + c 1 * o.areaForm (Q.edgeVec j) v := by
    rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [happ_j] at hxQ
  have hju0 : o.areaForm (Q.edgeVec j) u = 0 := by nlinarith
  have hjv0 : o.areaForm (Q.edgeVec j) v = 0 := by nlinarith
  have hQj_ne : Q.edgeVec j ≠ 0 := by
    rw [edgeVec_def, vsub_ne_zero]
    exact (hQ.isStrictlyPosConvex.isWeaklyPosConvex.hasNondegenerateEdges j).symm
  have h_all : ∀ w : E, o.areaForm (Q.edgeVec j) w = 0 := fun w ↦ by
    have hw : w ∈ Submodule.span ℝ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨d, rfl⟩ := hw
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, hju0, hjv0]
  have hj_perp := h_all (o.rightAngleRotation (Q.edgeVec j))
  rw [o.areaForm_rightAngleRotation_right, inner_self_eq_norm_sq_to_K] at hj_perp
  exact hQj_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (by exact_mod_cast hj_perp)))

/-- Every convex polygon circumscribed about `C` has its convex hull contained in `starHull o C`
(Section 4.2 of the paper). -/
theorem IsCircumscribedAbout.hull_subset_starHull {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    Q.hull ℝ ⊆ starHull o C := by
  intro x hx
  rcases mem_hull_or_exists_out_edge hC x with hxC | ⟨i, hi⟩
  · exact Papers.arxiv_2101_03061.hull_subset_starHull o C hxC
  · let p := (finRotate n).symm i
    let q := finRotate n i
    let a := starApex o C i
    have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
    have ha_pi : 0 < o.areaForm (C.edgeVec p) (C.edgeVec i) := areaForm_edgeVec_prev_self_pos hC i
    have ha_iq : 0 < o.areaForm (C.edgeVec i) (C.edgeVec q) := areaForm_edgeVec_self_next_pos hC i
    have ha_neg : o.areaForm (C.edgeVec i) (a - C i) < 0 :=
      areaForm_edgeVec_starApex_neg hC hAng i
    have hxp : 0 ≤ o.areaForm (C.edgeVec p) (x - C p) := by
      by_contra hneg; push Not at hneg
      exact not_out_consec_edges hC hQ x hx p hneg (hpi.symm ▸ hi)
    have hxq : 0 ≤ o.areaForm (C.edgeVec q) (x - C q) := by
      by_contra hneg; push Not at hneg
      exact not_out_consec_edges hC hQ x hx i hi hneg
    let u := C q - C i
    let v := a - C i
    have huv_ne : o.areaForm u v ≠ 0 := by
      change o.areaForm (C.edgeVec i) (a - C i) ≠ 0
      exact ha_neg.ne
    have hli : LinearIndependent ℝ ![u, v] :=
      o.areaForm_ne_zero_iff_linearIndependent.mp huv_ne
    have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
    have hx_mem : x - C i ∈ Submodule.span ℝ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
    obtain ⟨c, hc⟩ := hx_mem
    let l2 := c 0
    let l3 := c 1
    let l1 := 1 - l2 - l3
    have hcomb : x - C i = l2 • u + l3 • v := by
      rw [Fin.sum_univ_two] at hc
      simpa [l2, l3, Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
    have hl3_nonneg : 0 ≤ l3 := by
      have happ := congrArg (o.areaForm (C.edgeVec i)) hcomb
      have hu_eq : u = C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]
      rw [map_add, map_smul, map_smul, hu_eq, o.areaForm_apply_self, smul_zero, zero_add,
        smul_eq_mul] at happ
      have hprod : l3 * o.areaForm (C.edgeVec i) (a - C i) < 0 := by linarith
      exact (pos_of_mul_neg_left hprod ha_neg.le).le
    have hl2_nonneg : 0 ≤ l2 := by
      have hx_p : x - C p = (x - C i) + C.edgeVec p := by
        rw [edgeVec_def, hpi, vsub_eq_sub]; abel
      rw [hx_p, hcomb, map_add, map_add, map_smul, map_smul, o.areaForm_apply_self, add_zero]
        at hxp
      have ha_p : o.areaForm (C.edgeVec p) v = 0 := by
        have h1 : v = (a - C p) - C.edgeVec p := by
          simp only [v, edgeVec_def, hpi, vsub_eq_sub]; abel
        rw [h1, map_sub, o.areaForm_apply_self, sub_zero]
        exact starApex_mem_line_prev o C i
      rw [ha_p, smul_zero, add_zero, smul_eq_mul] at hxp
      have hu_eq : u = C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]
      rw [hu_eq] at hxp
      exact nonneg_of_mul_nonneg_left hxp ha_pi
    have hl1_nonneg : 0 ≤ l1 := by
      have hx_q2 : x - C q = l1 • (C i - C q) + l3 • (a - C q) := by
        calc x - C q = (x - C i) + (C i - C q) := by abel
          _ = l2 • (C q - C i) + l3 • (a - C i) + (C i - C q) := by rw [hcomb]
          _ = l1 • (C i - C q) + l3 • (a - C q) := by simp only [l1]; module
      rw [hx_q2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        starApex_mem_line_next hC hAng i, mul_zero, add_zero] at hxq
      have heq_iq : o.areaForm (C.edgeVec q) (C i - C q) =
          o.areaForm (C.edgeVec i) (C.edgeVec q) := by
        rw [show C i - C q = -C.edgeVec i by rw [edgeVec_def, vsub_eq_sub]; abel,
          map_neg, o.areaForm_swap, neg_neg]
      rw [heq_iq] at hxq
      exact nonneg_of_mul_nonneg_left hxq ha_iq
    have hx_eq : x = l1 • C i + l2 • C q + l3 • a := by
      have : x = C i + (l2 • (C q - C i) + l3 • (a - C i)) := by rw [← hcomb]; abel
      rw [this]; simp only [l1]; module
    have h_in_tri : x ∈ convexHull ℝ ({C i, C q, a} : Set E) := by
      have htri : x = (Finset.univ : Finset (Fin 3)).centerMass ![l1, l2, l3] ![C i, C q, a] := by
        rw [Finset.centerMass, Fin.sum_univ_three, Fin.sum_univ_three]
        have hsum1 : l1 + l2 + l3 = 1 := by simp only [l1]; ring
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum1, inv_one,
          one_smul]
        exact hx_eq
      rw [htri]
      refine Finset.centerMass_mem_convexHull Finset.univ (fun k _ ↦ ?_) ?_ ?_
      · fin_cases k <;> simp [hl1_nonneg, hl2_nonneg, hl3_nonneg]
      · rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change 0 < l1 + l2 + l3
        rw [show l1 + l2 + l3 = 1 by dsimp only [l1]; ring]
        norm_num
      · intro k _
        fin_cases k
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    refine convexHull_mono ?_ h_in_tri
    intro y hy
    rcases hy with rfl | rfl | rfl
    · exact Or.inl (C.apply_mem_vertexSet i)
    · exact Or.inl (C.apply_mem_vertexSet q)
    · exact Or.inr ⟨i, rfl⟩

/-- Any point `x ∈ Q.hull ℝ` lying strictly outside edge `i` of `C` belongs to the triangular
star cap `convexHull ℝ {C i, C (finRotate n i), starApex o C i}`. -/
theorem IsCircumscribedAbout.mem_starCap_of_areaForm_edgeVec_neg {o : Orientation ℝ E (Fin 2)}
    {m n : ℕ} {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) {x : E} (hx : x ∈ Q.hull ℝ)
    {i : Fin n} (hi : o.areaForm (C.edgeVec i) (x - C i) < 0) :
    x ∈ convexHull ℝ ({C i, C (finRotate n i), starApex o C i} : Set E) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  let a := starApex o C i
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have ha_pi : 0 < o.areaForm (C.edgeVec p) (C.edgeVec i) := areaForm_edgeVec_prev_self_pos hC i
  have ha_iq : 0 < o.areaForm (C.edgeVec i) (C.edgeVec q) := areaForm_edgeVec_self_next_pos hC i
  have ha_neg : o.areaForm (C.edgeVec i) (a - C i) < 0 :=
    areaForm_edgeVec_starApex_neg hC hAng i
  have hxp : 0 ≤ o.areaForm (C.edgeVec p) (x - C p) := by
    by_contra hneg; push Not at hneg
    exact not_out_consec_edges hC hQ x hx p hneg (hpi.symm ▸ hi)
  have hxq : 0 ≤ o.areaForm (C.edgeVec q) (x - C q) := by
    by_contra hneg; push Not at hneg
    exact not_out_consec_edges hC hQ x hx i hi hneg
  let u := C q - C i
  let v := a - C i
  have huv_ne : o.areaForm u v ≠ 0 := by
    change o.areaForm (C.edgeVec i) (a - C i) ≠ 0
    exact ha_neg.ne
  have hli : LinearIndependent ℝ ![u, v] :=
    o.areaForm_ne_zero_iff_linearIndependent.mp huv_ne
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have hx_mem : x - C i ∈ Submodule.span ℝ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
  obtain ⟨c, hc⟩ := hx_mem
  let l2 := c 0
  let l3 := c 1
  let l1 := 1 - l2 - l3
  have hcomb : x - C i = l2 • u + l3 • v := by
    rw [Fin.sum_univ_two] at hc
    simpa [l2, l3, Matrix.cons_val_zero, Matrix.cons_val_one] using hc.symm
  have hl3_nonneg : 0 ≤ l3 := by
    have happ := congrArg (o.areaForm (C.edgeVec i)) hcomb
    have hu_eq : u = C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]
    rw [map_add, map_smul, map_smul, hu_eq, o.areaForm_apply_self, smul_zero, zero_add,
      smul_eq_mul] at happ
    have hprod : l3 * o.areaForm (C.edgeVec i) (a - C i) < 0 := by linarith
    exact (pos_of_mul_neg_left hprod ha_neg.le).le
  have hl2_nonneg : 0 ≤ l2 := by
    have hx_p : x - C p = (x - C i) + C.edgeVec p := by
      rw [edgeVec_def, hpi, vsub_eq_sub]; abel
    rw [hx_p, hcomb, map_add, map_add, map_smul, map_smul, o.areaForm_apply_self, add_zero]
      at hxp
    have ha_p : o.areaForm (C.edgeVec p) v = 0 := by
      have h1 : v = (a - C p) - C.edgeVec p := by
        simp only [v, edgeVec_def, hpi, vsub_eq_sub]; abel
      rw [h1, map_sub, o.areaForm_apply_self, sub_zero]
      exact starApex_mem_line_prev o C i
    rw [ha_p, smul_zero, add_zero, smul_eq_mul] at hxp
    have hu_eq : u = C.edgeVec i := by rw [edgeVec_def, vsub_eq_sub]
    rw [hu_eq] at hxp
    exact nonneg_of_mul_nonneg_left hxp ha_pi
  have hl1_nonneg : 0 ≤ l1 := by
    have hx_q2 : x - C q = l1 • (C i - C q) + l3 • (a - C q) := by
      calc x - C q = (x - C i) + (C i - C q) := by abel
        _ = l2 • (C q - C i) + l3 • (a - C i) + (C i - C q) := by rw [hcomb]
        _ = l1 • (C i - C q) + l3 • (a - C q) := by simp only [l1]; module
    rw [hx_q2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      starApex_mem_line_next hC hAng i, mul_zero, add_zero] at hxq
    have heq_iq : o.areaForm (C.edgeVec q) (C i - C q) =
        o.areaForm (C.edgeVec i) (C.edgeVec q) := by
      rw [show C i - C q = -C.edgeVec i by rw [edgeVec_def, vsub_eq_sub]; abel,
        map_neg, o.areaForm_swap, neg_neg]
    rw [heq_iq] at hxq
    exact nonneg_of_mul_nonneg_left hxq ha_iq
  have hx_eq : x = l1 • C i + l2 • C q + l3 • a := by
    have : x = C i + (l2 • (C q - C i) + l3 • (a - C i)) := by rw [← hcomb]; abel
    rw [this]; simp only [l1]; module
  have htri : x = (Finset.univ : Finset (Fin 3)).centerMass ![l1, l2, l3] ![C i, C q, a] := by
    rw [Finset.centerMass, Fin.sum_univ_three, Fin.sum_univ_three]
    have hsum1 : l1 + l2 + l3 = 1 := by simp only [l1]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsum1, inv_one,
      one_smul]
    exact hx_eq
  rw [htri]
  refine Finset.centerMass_mem_convexHull Finset.univ (fun k _ ↦ ?_) ?_ ?_
  · fin_cases k <;> simp [hl1_nonneg, hl2_nonneg, hl3_nonneg]
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    change 0 < l1 + l2 + l3
    rw [show l1 + l2 + l3 = 1 by dsimp only [l1]; ring]
    norm_num
  · intro k _
    fin_cases k
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Any circumscribed polygon has convex-hull diameter at most `Metric.diam (starHull o C)`. -/
theorem IsCircumscribedAbout.diam_hull_le_diam_starHull {o : Orientation ℝ E (Fin 2)} {m n : ℕ}
    {Q : Polygon E m} {C : Polygon E n} (hQ : IsCircumscribedAbout o Q C)
    (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    Metric.diam (Q.hull ℝ) ≤ Metric.diam (starHull o C) := by
  refine Metric.diam_mono (hQ.hull_subset_starHull hC hAng) (isBounded_convexHull.mpr ?_)
  exact (C.finite_vertexSet.union (Set.finite_range (starApex o C))).isBounded

/-- The diameter set of polygons circumscribed about `C` is bounded above. -/
theorem bddAbove_circumscribedDiameterSet {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    BddAbove (circumscribedDiameterSet o C) :=
  ⟨Metric.diam (starHull o C), fun d hd ↦ by
    rcases (mem_circumscribedDiameterSet_iff o C).mp hd with ⟨m, Q, hQ, rfl⟩
    exact hQ.diam_hull_le_diam_starHull hC hAng⟩

/-- The perimeter set of polygons circumscribed about `C` is bounded above (without any bound on
the number of sides of `Q`). -/
theorem bddAbove_circumscribedPerimeterSet {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    BddAbove (circumscribedPerimeterSet o C) :=
  ⟨4 * Metric.diam (starHull o C), fun p hp ↦ by
    rcases (mem_circumscribedPerimeterSet_iff o C).mp hp with ⟨m, Q, hQ, rfl⟩
    exact (perimeter_le_four_mul_diam hQ.isStrictlyPosConvex).trans
      (mul_le_mul_of_nonneg_left (hQ.diam_hull_le_diam_starHull hC hAng) (by norm_num))⟩

/-! ### Section 3: Star-Apex Half-Plane Separation and Rotation Equivariance -/

private lemma areaForm_orthogonal_decomp {o : Orientation ℝ E (Fin 2)} {u : E} (hu : u ≠ 0)
    (a b : E) :
    ‖u‖ ^ 2 * o.areaForm a b =
      ⟪u, a⟫ * o.areaForm u b - o.areaForm u a * ⟪u, b⟫ := by
  let w := o.rightAngleRotation u
  have hli : LinearIndependent ℝ ![u, w] := by
    rw [← o.areaForm_ne_zero_iff_linearIndependent, o.areaForm_rightAngleRotation_right,
      inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hspan : Submodule.span ℝ (Set.range ![u, w]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin]; exact (Fact.out (p := Module.finrank ℝ E = 2)).symm)
  have hdecomp : ∀ z : E, ‖u‖ ^ 2 • z = ⟪u, z⟫ • u + o.areaForm u z • w := fun z ↦ by
    have hz : z ∈ Submodule.span ℝ (Set.range ![u, w]) := hspan ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hwu : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact o.inner_rightAngleRotation_self u
    have huw : o.areaForm u w = ‖u‖ ^ 2 := by
      rw [o.areaForm_rightAngleRotation_right, inner_self_eq_norm_sq_to_K]; rfl
    rw [inner_add_right, inner_smul_right, inner_smul_right, hwu, mul_zero, add_zero,
      inner_self_eq_norm_sq_to_K, map_add, map_smul, map_smul, o.areaForm_apply_self,
      smul_zero, zero_add, smul_eq_mul, huw]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    module
  have ha := hdecomp a
  have hb := hdecomp b
  have hnorm_sq : ‖u‖ ^ 4 * o.areaForm a b =
      o.areaForm (‖u‖ ^ 2 • a) (‖u‖ ^ 2 • b) := by
    have hs1 := congrArg (fun f : E →ₗ[ℝ] ℝ ↦ f (‖u‖ ^ 2 • b)) (o.areaForm.map_smul (‖u‖ ^ 2) a)
    rw [hs1, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [ha, hb] at hnorm_sq
  have hlin1 : (o.areaForm (⟪u, a⟫ • u + o.areaForm u a • w)) (⟪u, b⟫ • u + o.areaForm u b • w) =
      (o.areaForm (⟪u, a⟫ • u)) (⟪u, b⟫ • u + o.areaForm u b • w) +
        (o.areaForm (o.areaForm u a • w)) (⟪u, b⟫ • u + o.areaForm u b • w) := by
    have h1 := o.areaForm.map_add (⟪u, a⟫ • u) (o.areaForm u a • w)
    exact LinearMap.ext_iff.mp h1 (⟪u, b⟫ • u + o.areaForm u b • w)
  have heq1 : (o.areaForm (⟪u, a⟫ • u)) (⟪u, b⟫ • u + o.areaForm u b • w) =
      ⟪u, a⟫ * o.areaForm u b * ‖u‖ ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul, o.areaForm_apply_self,
      smul_zero, zero_add, smul_eq_mul, o.areaForm_rightAngleRotation_right,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  have heq2 : (o.areaForm (o.areaForm u a • w)) (⟪u, b⟫ • u + o.areaForm u b • w) =
      -(o.areaForm u a * ⟪u, b⟫ * ‖u‖ ^ 2) := by
    rw [map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul,
      o.areaForm_rightAngleRotation_left, o.areaForm_apply_self, smul_zero, add_zero, smul_eq_mul,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  rw [hlin1, heq1, heq2] at hnorm_sq
  have hnorm2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hnorm_eq : ‖u‖ ^ 4 * o.areaForm a b =
      ‖u‖ ^ 2 * (⟪u, a⟫ * o.areaForm u b - o.areaForm u a * ⟪u, b⟫) := by
    rw [hnorm_sq]; ring
  exact mul_left_cancel₀ hnorm2 (by linarith)

/-- Cyclic vertex relabelling shifts `starApex` by `finRotate n`. -/
theorem starApex_rotate (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) (i : Fin n) :
    starApex o C.rotate i = starApex o C (finRotate n i) := by
  simp only [starApex_def, rotate_apply, edgeVec_rotate, Equiv.apply_symm_apply]
  have h1 : (finRotate n).symm (finRotate n i) = i := (finRotate n).symm_apply_apply i
  rw [h1]

/-- Cyclic vertex relabelling leaves `starHull` invariant. -/
theorem starHull_rotate (o : Orientation ℝ E (Fin 2)) {n : ℕ} (C : Polygon E n) :
    starHull o C.rotate = starHull o C := by
  simp only [starHull_def, vertexSet_rotate]
  congr 1
  ext x
  simp only [Set.mem_union, mem_vertexSet_iff, Set.mem_range, starApex_rotate]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨finRotate n i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨(finRotate n).symm i, by
        simpa only [Equiv.apply_symm_apply] using hi⟩

private lemma rotate_iter_starApex {n : ℕ} (o : Orientation ℝ E (Fin 2)) :
    ∀ (m : ℕ) (C : Polygon E n) (i : Fin n),
      starApex o ((Polygon.rotate^[m]) C) i = starApex o C ((finRotate n)^[m] i)
  | 0, _, _ => rfl
  | m + 1, C, i => by
    rw [Function.iterate_succ_apply', starApex_rotate, rotate_iter_starApex o m C,
      ← Function.iterate_succ_apply (finRotate n) m i]

private lemma rotate_iter_isStrictlyPosConvex {o : Orientation ℝ E (Fin 2)} {n : ℕ} :
    ∀ (m : ℕ) {C : Polygon E n}, C.IsStrictlyPosConvex o →
      ((Polygon.rotate^[m]) C).IsStrictlyPosConvex o
  | 0, _, h => h
  | m + 1, C, h => by
    rw [Function.iterate_succ_apply']
    exact (isStrictlyPosConvex_rotate_iff o ((Polygon.rotate^[m]) C)).mpr
      (rotate_iter_isStrictlyPosConvex m h)

omit [Fact (finrank ℝ E = 2)] in
private lemma rotate_iter_hasConsecAngleSumGtPi {n : ℕ} :
    ∀ (m : ℕ) {C : Polygon E n}, HasConsecAngleSumGtPi C →
      HasConsecAngleSumGtPi ((Polygon.rotate^[m]) C)
  | 0, _, h => h
  | m + 1, C, h => by
    rw [Function.iterate_succ_apply']
    exact (hasConsecAngleSumGtPi_rotate_iff ((Polygon.rotate^[m]) C)).mpr
      (rotate_iter_hasConsecAngleSumGtPi m h)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma rotate_iter_apply {n : ℕ} :
    ∀ (m : ℕ) (C : Polygon E n) (i : Fin n),
      ((Polygon.rotate^[m]) C) i = C ((finRotate n)^[m] i)
  | 0, _, _ => rfl
  | m + 1, C, i => by
    rw [Function.iterate_succ_apply', rotate_apply, rotate_iter_apply m C,
      ← Function.iterate_succ_apply (finRotate n) m i]

omit [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] in
private lemma rotate_iter_edgeVec {n : ℕ} :
    ∀ (m : ℕ) (C : Polygon E n) (i : Fin n),
      ((Polygon.rotate^[m]) C).edgeVec i = C.edgeVec ((finRotate n)^[m] i)
  | 0, _, _ => rfl
  | m + 1, C, i => by
    rw [Function.iterate_succ_apply', edgeVec_rotate, rotate_iter_edgeVec m C,
      ← Function.iterate_succ_apply (finRotate n) m i]

private lemma finRotate_iterate_zero {n : ℕ} [NeZero n] (k : Fin n) :
    (finRotate n)^[k.val] 0 = k := by
  have hgen : ∀ (m : ℕ) (j : Fin n),
      (finRotate n)^[m] j = j + ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩ := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [Function.iterate_succ_apply', ih, finRotate_apply]
      ext
      simp [Fin.val_add, Nat.add_mod, add_assoc]
  rw [hgen, zero_add]
  ext; simp [Nat.mod_eq_of_lt k.isLt]

private lemma starApex_mem_openEdgeHalfPlane_zero {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    (i : Fin n) (hi0 : i ≠ ⟨0, by have := hC.three_le; omega⟩)
    (hp0 : (finRotate n).symm i ≠ ⟨0, by have := hC.three_le; omega⟩)
    (hq0 : finRotate n i ≠ ⟨0, by have := hC.three_le; omega⟩) :
    0 < o.areaForm (C.edgeVec ⟨0, by have := hC.three_le; omega⟩)
      (starApex o C i - C ⟨0, by have := hC.three_le; omega⟩) := by
  let p := (finRotate n).symm i
  let q := finRotate n i
  let r := finRotate n q
  have hpi : finRotate n p = i := (finRotate n).apply_symm_apply i
  have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
  have : NeZero n := ⟨by omega⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let u := C.edgeVec i0
  let v₁ := C.edgeVec p
  let v₂ := C.edgeVec q
  have hnum : 0 < o.areaForm (C q - C i) v₂ := by
    have := areaForm_edgeVec_self_next_pos hC i
    rwa [edgeVec_def, vsub_eq_sub] at this
  have hden_pos : 0 < o.areaForm v₁ v₂ := areaForm_edgeVec_prev_next_pos hC hAng i
  let t : ℝ := o.areaForm (C q - C i) v₂ / o.areaForm v₁ v₂
  have ht_pos : 0 < t := div_pos hnum hden_pos
  have hi_ne_0r : i ≠ finRotate n i0 := fun h ↦ hp0 ((finRotate n).symm_apply_eq.mpr h)
  have hq_ne_0r : q ≠ finRotate n i0 := fun h ↦ hi0 ((finRotate n).injective h)
  have h_Ci : 0 < o.areaForm u (C i - C i0) :=
    mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i0 i hi0 hi_ne_0r)
  have h_Cq : 0 < o.areaForm u (C q - C i0) :=
    mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i0 q hq0 hq_ne_0r)
  by_cases huv1 : 0 ≤ o.areaForm u v₁
  · have hsub : starApex o C i - C i0 = (C i - C i0) + t • v₁ := by
      rw [starApex_def]; change C i + t • v₁ - C i0 = _; abel
    rw [hsub, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg h_Ci (mul_nonneg ht_pos.le huv1)
  have huv1_neg : o.areaForm u v₁ < 0 := lt_of_not_ge huv1
  by_cases huv2 : o.areaForm u v₂ ≤ 0
  · obtain ⟨s, hs_pos, hs_eq⟩ := starApex_sub_next_eq hC hAng i
    have hsub : starApex o C i - C i0 = (C q - C i0) + (-s) • v₂ := by
      have hs' : starApex o C i - C q = -s • v₂ := by
        rw [neg_smul, ← hs_eq]; abel
      calc starApex o C i - C i0 = (C q - C i0) + (starApex o C i - C q) := by abel
        _ = (C q - C i0) + (-s) • v₂ := by rw [hs']
    rw [hsub, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg h_Cq (by nlinarith)
  · exfalso
    have huv2_pos : 0 < o.areaForm u v₂ := lt_of_not_ge huv2
    have hu_ne : u ≠ 0 := by
      dsimp only [u]; rw [edgeVec_def, vsub_ne_zero]
      exact (hC.isWeaklyPosConvex.hasNondegenerateEdges i0).symm
    let P := C p - C i0
    let Q := C q - C i0
    have hP_pos : 0 < o.areaForm u P := by
      have heq : C i - C i0 = P + v₁ := by simp only [P, v₁, edgeVec_def, hpi, vsub_eq_sub]; abel
      rw [heq, map_add] at h_Ci
      linarith
    have hPv1 : 0 < o.areaForm P v₁ := by
      have hi_gt : (0 : ℕ) < p.val := Nat.pos_of_ne_zero fun hv ↦ hp0 (Fin.ext hv)
      have hpi_lt : p < i := by
        rw [← hpi, Fin.lt_def, Fin.coe_finRotate_eq_ite]
        split_ifs with hlt
        · exfalso
          exact hi0 (by rw [← hpi]; ext; rw [Fin.coe_finRotate_eq_ite]; simp [hlt])
        · omega
      obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
      subst hm
      have ha := hC.areaForm_vsub_zero_pos hi_gt hpi_lt
      have h0eq : (0 : Fin (m + 3)) = i0 := rfl
      rw [vsub_eq_sub, vsub_eq_sub, h0eq, show C i - C i0 = P + v₁ by
        simp only [P, v₁, edgeVec_def, hpi, vsub_eq_sub]; abel, map_add, o.areaForm_apply_self,
        zero_add] at ha
      exact ha
    have hQv2 : 0 < o.areaForm Q v₂ := by
      by_cases hr0 : r = i0
      · have heq : v₂ = -Q := by
          have hr' : finRotate n q = i0 := hr0
          simp only [Q, v₂, edgeVec_def, vsub_eq_sub, hr']; abel
        rw [heq, map_neg] at huv2_pos
        linarith
      · have hq_pos : (0 : ℕ) < q.val := Nat.pos_of_ne_zero fun hv ↦ hq0 (Fin.ext hv)
        have hqr_lt : q < r := by
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
          subst hm
          have hr_ne_last : q ≠ Fin.last m := fun h ↦ hr0 (Fin.ext (by
            have hrf : finRotate (m + 1) q = 0 := by rw [h]; exact finRotate_last
            change (r : ℕ) = (i0 : ℕ)
            have hrm : r = finRotate (m + 1) q := rfl
            rw [hrm, hrf]; rfl))
          simpa [r] using (lt_finRotate_iff_ne_last q).mpr hr_ne_last
        obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
        subst hm
        have ha := hC.areaForm_vsub_zero_pos hq_pos hqr_lt
        have h0eq : (0 : Fin (m + 3)) = i0 := rfl
        rw [vsub_eq_sub, vsub_eq_sub, h0eq, show C r - C i0 = Q + v₂ by
          simp only [Q, v₂, edgeVec_def, vsub_eq_sub]; abel, map_add, o.areaForm_apply_self,
          zero_add] at ha
        exact ha
    have hPQ : 0 < o.areaForm P Q := by
      have hp_pos : (0 : ℕ) < p.val := Nat.pos_of_ne_zero fun hv ↦ hp0 (Fin.ext hv)
      have hpq_lt : p < q := by
        have hpi_lt : p < i := (finRotate_symm_lt_iff_ne_zero i).mpr hi0
        have hiq_lt : i < q := by
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
          subst hm
          have hi_ne_last : i ≠ Fin.last m := fun h ↦ hq0 (Fin.ext (by
            have hqf : finRotate (m + 1) i = 0 := by rw [h]; exact finRotate_last
            change (q : ℕ) = (0 : ℕ)
            have hqm : q = finRotate (m + 1) i := rfl
            rw [hqm, hqf]; rfl))
          simpa [q] using (lt_finRotate_iff_ne_last i).mpr hi_ne_last
        exact hpi_lt.trans hiq_lt
      obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hC.three_le).symm⟩
      subst hm
      have h0eq : (0 : Fin (m + 3)) = i0 := rfl
      simpa [P, Q, vsub_eq_sub, h0eq] using hC.areaForm_vsub_zero_pos hp_pos hpq_lt
    have h1 := areaForm_orthogonal_decomp (o := o) hu_ne P v₁
    have h2 := areaForm_orthogonal_decomp (o := o) hu_ne Q v₂
    have h3 := areaForm_orthogonal_decomp (o := o) hu_ne v₁ v₂
    have h4 := areaForm_orthogonal_decomp (o := o) hu_ne P Q
    have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    have hd1 : 0 < ‖u‖ ^ 2 * o.areaForm P v₁ := mul_pos hu2 hPv1
    have hd2 : 0 < ‖u‖ ^ 2 * o.areaForm Q v₂ := mul_pos hu2 hQv2
    have hd3 : 0 < ‖u‖ ^ 2 * o.areaForm v₁ v₂ := mul_pos hu2 hden_pos
    have hd4 : 0 < ‖u‖ ^ 2 * o.areaForm P Q := mul_pos hu2 hPQ
    rw [h1] at hd1; rw [h2] at hd2; rw [h3] at hd3; rw [h4] at hd4
    have H1 :
        (o.areaForm u P * o.areaForm u Q) *
          (⟪u, v₁⟫ * o.areaForm u v₂ - o.areaForm u v₁ * ⟪u, v₂⟫) +
        (-o.areaForm u v₁ * o.areaForm u v₂) *
          (⟪u, P⟫ * o.areaForm u Q - o.areaForm u P * ⟪u, Q⟫) +
        (o.areaForm u Q * o.areaForm u v₂) *
          (⟪u, P⟫ * o.areaForm u v₁ - o.areaForm u P * ⟪u, v₁⟫) +
        (o.areaForm u P * (-o.areaForm u v₁)) *
          (⟪u, Q⟫ * o.areaForm u v₂ - o.areaForm u Q * ⟪u, v₂⟫) = 0 := by
      ring
    have Ht1 : 0 < (o.areaForm u P * o.areaForm u Q) *
        (⟪u, v₁⟫ * o.areaForm u v₂ - o.areaForm u v₁ * ⟪u, v₂⟫) :=
      mul_pos (mul_pos hP_pos h_Cq) hd3
    have Ht2 : 0 < (-o.areaForm u v₁ * o.areaForm u v₂) *
        (⟪u, P⟫ * o.areaForm u Q - o.areaForm u P * ⟪u, Q⟫) :=
      mul_pos (mul_pos (neg_pos.mpr huv1_neg) huv2_pos) hd4
    have Ht3 : 0 < (o.areaForm u Q * o.areaForm u v₂) *
        (⟪u, P⟫ * o.areaForm u v₁ - o.areaForm u P * ⟪u, v₁⟫) :=
      mul_pos (mul_pos h_Cq huv2_pos) hd1
    have Ht4 : 0 < (o.areaForm u P * (-o.areaForm u v₁)) *
        (⟪u, Q⟫ * o.areaForm u v₂ - o.areaForm u Q * ⟪u, v₂⟫) :=
      mul_pos (mul_pos hP_pos (neg_pos.mpr huv1_neg)) hd2
    linarith

/-- Every star apex `starApex o C i` lies in the open positive half-plane of every edge `k`
not in `{i, (finRotate n).symm i, finRotate n i}`. -/
theorem starApex_mem_openEdgeHalfPlane_of_nonadj {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    {i k : Fin n} (hk1 : k ≠ i) (hk2 : k ≠ (finRotate n).symm i) (hk3 : k ≠ finRotate n i) :
    starApex o C i ∈ C.openEdgeHalfPlane o k := by
  have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
  have : NeZero n := ⟨by omega⟩
  rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
  let C' := (Polygon.rotate^[k.val]) C
  have hC' : C'.IsStrictlyPosConvex o := rotate_iter_isStrictlyPosConvex k.val hC
  have hAng' : HasConsecAngleSumGtPi C' := rotate_iter_hasConsecAngleSumGtPi k.val hAng
  have hsurj : Function.Surjective ((finRotate n)^[k.val]) :=
    (finRotate n).surjective.iterate k.val
  obtain ⟨i', hi'⟩ := hsurj i
  have hrot0 : (finRotate n)^[k.val] 0 = k := finRotate_iterate_zero k
  have hi'0 : i' ≠ 0 := fun h ↦ hk1 (by rw [← hi', h, hrot0])
  have hp'0 : (finRotate n).symm i' ≠ 0 := fun h ↦ by
    have heq := congrArg ((finRotate n)^[k.val]) (congrArg (finRotate n) h)
    rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply (finRotate n),
      Function.iterate_succ_apply' (finRotate n), hrot0] at heq
    rw [hi'] at heq
    exact hk2 ((finRotate n).eq_symm_apply.mpr heq.symm)
  have hq'0 : finRotate n i' ≠ 0 := fun h ↦ by
    have heq := congrArg ((finRotate n)^[k.val]) h
    rw [← Function.iterate_succ_apply (finRotate n),
      Function.iterate_succ_apply' (finRotate n), hrot0, hi'] at heq
    exact hk3 heq.symm
  have h0 := starApex_mem_openEdgeHalfPlane_zero hC' hAng' i' hi'0 hp'0 hq'0
  rw [rotate_iter_edgeVec, rotate_iter_starApex, rotate_iter_apply] at h0
  change 0 < o.areaForm (C.edgeVec ((finRotate n)^[k.val] 0))
    (starApex o C ((finRotate n)^[k.val] i') - C ((finRotate n)^[k.val] 0)) at h0
  rwa [hrot0, hi'] at h0

/-- Every star apex `starApex o C i` lies in the closed positive half-plane of every edge
`k ≠ i`. -/
theorem starApex_mem_closedEdgeHalfPlane_of_ne {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    {i k : Fin n} (hki : k ≠ i) :
    starApex o C i ∈ C.closedEdgeHalfPlane o k := by
  rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub]
  by_cases hk2 : k = (finRotate n).symm i
  · subst hk2; rw [starApex_mem_line_prev]
  · by_cases hk3 : k = finRotate n i
    · subst hk3; rw [starApex_mem_line_next hC hAng]
    · exact (mem_openEdgeHalfPlane_iff.mp
        (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng hki hk2 hk3)).le

end StarHull

end Papers.arxiv_2101_03061
