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

/-!
# Maximum Diameter Convex Polygons Circumscribed About a Convex Polygon

Formalization of Subsection 4.2 (``) and line 404 of Csenge Lili Ködmön and
Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon" (`arXiv:2101.03061v3`):
arbitrary side counts of circumscribed polygons, diameter attainment of `starHull o C` at pairs of
star apexes, and explicit realization by a circumscribed convex `(n - 2)`-gon whenever a maximizing
pair of star apexes is non-consecutive.

## Main declarations

* `exists_circumscribed_of_ge`: a strictly positively convex `n`-gon `C` admits circumscribed
  convex `m`-gons for arbitrarily large `m` (line 404 of `arXiv:2101.03061v3`).
* `forall_mem_starHull_eq_diam_mem_range_starApex` and `exists_starApex_dist_eq_diam_starHull`:
  every diameter pair of `starHull o C` consists of star apexes `starApex o C i`, and at least one
  such pair attains `Metric.diam (starHull o C)`.
* `exists_circumscribed_diam_eq_diam_starHull_of_nonconsec`: whenever a non-consecutive pair of
  star apexes attains `Metric.diam (starHull o C)`, there exists a convex polygon `Q`
  circumscribed about `C` whose convex hull has diameter `Metric.diam (starHull o C)` (and hence
  is maximum-diameter circumscribed).

## Source correspondence

* `arxiv_re_revised.tex` (line 404 and ``,
  lines 447–455):
  - Arbitrarily many sides for circumscribed polygons (line 404): `exists_circumscribed_of_ge`.
  - Diameter endpoints of `X` are vertices of `X` (line 450):
    `forall_mem_starHull_eq_diam_mem_range_starApex`, `exists_starApex_dist_eq_diam_starHull`.
  - Realization of `diam(X)` for non-consecutive star apexes (lines 450–451):
    `exists_circumscribed_diam_eq_diam_starHull_of_nonconsec`.

## Formalization notes

None.
-/

public section

open Module Set Polygon
open scoped EuclideanGeometry Real RealInnerProductSpace

namespace Papers.arxiv_2101_03061

section MaxDiameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

omit [Fact (finrank ℝ E = 2)] in
private lemma strict_convex_comb_dist_lt {a z w : E} {t D : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (haz : a ≠ z) (hD : 0 < D)
    (haD : dist a w ≤ D) (hzD : dist z w ≤ D) :
    dist (t • a + (1 - t) • z) w < D := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hdiff_ne : (a - w) - (z - w) ≠ 0 := by simpa [sub_ne_zero] using haz
  have hnorm_sq : ‖t • (a - w) + (1 - t) • (z - w)‖ ^ 2 =
      t * ‖a - w‖ ^ 2 + (1 - t) * ‖z - w‖ ^ 2 -
        t * (1 - t) * ‖(a - w) - (z - w)‖ ^ 2 := by
    have h1 : ‖t • (a - w) + (1 - t) • (z - w)‖ ^ 2 =
        t ^ 2 * ‖a - w‖ ^ 2 +
          2 * t * (1 - t) * @inner ℝ E _ (a - w) (z - w) +
          (1 - t) ^ 2 * ‖z - w‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have h2 : ‖(a - w) - (z - w)‖ ^ 2 =
        ‖a - w‖ ^ 2 - 2 * @inner ℝ E _ (a - w) (z - w) + ‖z - w‖ ^ 2 := norm_sub_sq_real _ _
    rw [h1, h2]
    ring
  have hsub_eq : t • a + (1 - t) • z - w = t • (a - w) + (1 - t) • (z - w) := by
    calc t • a + (1 - t) • z - w
        = t • a + (1 - t) • z - ((t + (1 - t)) • w) := by rw [add_sub_cancel, one_smul]
      _ = t • (a - w) + (1 - t) • (z - w) := by module
  have hlt_sq : dist (t • a + (1 - t) • z) w ^ 2 < D ^ 2 := by
    rw [dist_eq_norm, hsub_eq, hnorm_sq]
    have ha2 : ‖a - w‖ ^ 2 ≤ D ^ 2 := by
      rw [← dist_eq_norm]
      exact sq_le_sq' (by linarith [dist_nonneg (x := a) (y := w), hD]) haD
    have hz2 : ‖z - w‖ ^ 2 ≤ D ^ 2 := by
      rw [← dist_eq_norm]
      exact sq_le_sq' (by linarith [dist_nonneg (x := z) (y := w), hD]) hzD
    have hpos_term : 0 < t * (1 - t) * ‖(a - w) - (z - w)‖ ^ 2 :=
      mul_pos (mul_pos ht0 h1t) (sq_pos_of_pos (norm_pos_iff.mpr hdiff_ne))
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hD.le hlt_sq

omit [Fact (finrank ℝ E = 2)] in
private lemma mem_finite_of_mem_convexHull_eq_diam {A : Set E} (hA : A.Finite) {x y : E}
    (hx : x ∈ convexHull ℝ A) (hy : y ∈ convexHull ℝ A)
    (hdiam : dist x y = Metric.diam (convexHull ℝ A))
    (hD : 0 < Metric.diam (convexHull ℝ A)) : x ∈ A := by
  classical
  by_contra hxA
  have hbd : Bornology.IsBounded (convexHull ℝ A) := isBounded_convexHull.mpr hA.isBounded
  rw [convexHull_eq_union_convexHull_finite_subsets] at hx
  obtain ⟨s, hsA, hxs⟩ := Set.mem_iUnion₂.mp hx
  rw [Finset.convexHull_eq] at hxs
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hxs
  let s₀ : Finset E := s.filter fun a ↦ 0 < w a
  have hs₀A : (s₀ : Set E) ⊆ A := fun a ha ↦ hsA (Finset.mem_filter.mp ha).1
  have hw₀_pos : ∀ a ∈ s₀, 0 < w a := fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hw₀_sum : ∑ a ∈ s₀, w a = 1 := by
    rw [← hw_sum]
    refine Finset.sum_subset (Finset.filter_subset _ s) fun a ha hna ↦ ?_
    have hle : w a ≤ 0 := not_lt.mp fun hp ↦ hna (Finset.mem_filter.mpr ⟨ha, hp⟩)
    exact le_antisymm hle (hw_nn a ha)
  have hx_eq : s.centerMass w id = ∑ a ∈ s₀, w a • a := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun a ha hna ↦ ?_).symm
    have hle : w a ≤ 0 := not_lt.mp fun hp ↦ hna (Finset.mem_filter.mpr ⟨ha, hp⟩)
    rw [le_antisymm hle (hw_nn a ha), zero_smul]
  have hs₀_ne : s₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hw₀_sum
  obtain ⟨a₀, ha₀⟩ := hs₀_ne
  have ha₀_ne_x : a₀ ≠ ∑ a ∈ s₀, w a • a := fun h ↦ hxA (by rw [hx_eq, ← h]; exact hs₀A ha₀)
  have herase_ne : (s₀.erase a₀).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hs₀_sing : s₀ = {a₀} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨⟨a₀, ha₀⟩, fun a ha ↦ by
        by_contra hne
        exact Finset.notMem_empty a (hemp ▸ Finset.mem_erase.mpr ⟨hne, ha⟩)⟩
    rw [hs₀_sing, Finset.sum_singleton] at hw₀_sum
    exact ha₀_ne_x (by rw [hs₀_sing, Finset.sum_singleton, hw₀_sum, one_smul])
  obtain ⟨a₁, ha₁⟩ := herase_ne
  let t : ℝ := w a₀
  have ht0 : 0 < t := hw₀_pos a₀ ha₀
  have ht1 : t < 1 := by
    have hle : w a₀ + w a₁ ≤ ∑ a ∈ s₀, w a := by
      rw [← Finset.add_sum_erase s₀ w ha₀]
      have h1 : w a₁ ≤ ∑ a ∈ s₀.erase a₀, w a :=
        Finset.single_le_sum (fun a ha ↦ (hw₀_pos a (Finset.mem_of_mem_erase ha)).le) ha₁
      linarith
    linarith [hw₀_pos a₁ (Finset.mem_of_mem_erase ha₁)]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  let w' : E → ℝ := fun a ↦ w a / (1 - t)
  have hw'_sum : ∑ a ∈ s₀.erase a₀, w' a = 1 := by
    dsimp [w']
    rw [← Finset.sum_div]
    rw [← Finset.add_sum_erase s₀ w ha₀] at hw₀_sum
    have hsub : ∑ a ∈ s₀.erase a₀, w a = 1 - t := by dsimp [t]; linarith
    rw [hsub, div_self h1t_pos.ne']
  let z : E := (s₀.erase a₀).centerMass w' id
  have hz_hull : z ∈ convexHull ℝ A := by
    refine convexHull_mono (s := (s₀.erase a₀ : Set E))
      (fun a ha ↦ hs₀A (Finset.mem_of_mem_erase ha)) ?_
    rw [Finset.convexHull_eq]
    exact ⟨w', fun a ha ↦ div_nonneg (hw₀_pos a (Finset.mem_of_mem_erase ha)).le h1t_pos.le,
      hw'_sum, rfl⟩
  have hcomb : ∑ a ∈ s₀, w a • a = t • a₀ + (1 - t) • z := by
    rw [← Finset.add_sum_erase s₀ _ ha₀]
    dsimp [z]
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw'_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [w']
    rw [smul_smul, mul_div_cancel₀ _ h1t_pos.ne']
  have haz : a₀ ≠ z := fun h ↦ by
    apply ha₀_ne_x
    rw [hcomb, ← h, ← add_smul, add_sub_cancel, one_smul]
  have hlt := strict_convex_comb_dist_lt ht0 ht1 haz hD
    (Metric.dist_le_diam_of_mem hbd (subset_convexHull ℝ A (hs₀A ha₀)) hy)
    (Metric.dist_le_diam_of_mem hbd hz_hull hy)
  rw [hx_eq, hcomb] at hdiam
  linarith

private lemma starApex_diam_core {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    0 < Metric.diam (starHull o C) ∧
      ∀ {z w : E}, z ∈ C.vertexSet → w ∈ C.vertexSet ∪ range (starApex o C) →
        dist z w = Metric.diam (starHull o C) → False := by
  have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
  have : NeZero n := ⟨by omega⟩
  let A : Set E := C.vertexSet ∪ range (starApex o C)
  have hA_fin : A.Finite := C.finite_vertexSet.union (Set.finite_range (starApex o C))
  have hdiam_eq : Metric.diam (starHull o C) = Metric.diam A := by
    rw [starHull_def]; exact convexHull_diam A
  have hbdA : Bornology.IsBounded A := hA_fin.isBounded
  have hD_pos : 0 < Metric.diam (starHull o C) := by
    have hne : C 0 ≠ C 1 := by
      have h0 := (hC.isWeaklyPosConvex.hasNondegenerateEdges 0).symm
      have h0r : finRotate n 0 = 1 := by
        ext; rw [Fin.coe_finRotate_of_add_one_lt (by change (0 : ℕ) + 1 < n; omega)]
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [h0r] at h0; exact h0.symm
    rw [hdiam_eq]
    exact lt_of_lt_of_le (dist_pos.mpr hne)
      (Metric.dist_le_diam_of_mem hbdA (Or.inl (C.apply_mem_vertexSet 0))
        (Or.inl (C.apply_mem_vertexSet 1)))
  refine ⟨hD_pos, ?_⟩
  rintro z w ⟨k, rfl⟩ hw hzw
  let p := (finRotate n).symm k
  have hpi : finRotate n p = k := (finRotate n).apply_symm_apply k
  obtain ⟨t, ht_pos, ht⟩ := starApex_sub_prev_eq hC hAng k
  have hstar : starApex o C k = C p + (1 + t) • C.edgeVec p := eq_add_of_sub_eq' ht
  have hCk : C k = C p + C.edgeVec p := by
    have he_p : C k - C p = C.edgeVec p := by rw [edgeVec_def, hpi, vsub_eq_sub]
    rw [← he_p]; abel
  have h1t : 1 + t ≠ 0 := by positivity
  let s : ℝ := 1 / (1 + t)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs1 : s < 1 := by dsimp [s]; rw [div_lt_one (by positivity)]; linarith
  have hsk : (1 - s) • C p + s • starApex o C k = C k := by
    dsimp [s]; rw [hstar, hCk]
    calc (1 - 1 / (1 + t)) • C p + (1 / (1 + t)) • (C p + (1 + t) • C.edgeVec p)
        = (1 - 1 / (1 + t) + 1 / (1 + t)) • C p + ((1 / (1 + t)) * (1 + t)) • C.edgeVec p := by
            module
      _ = C p + C.edgeVec p := by rw [sub_add_cancel, one_div_mul_cancel h1t, one_smul, one_smul]
  have hC_ne : C p ≠ starApex o C k := by
    intro heq
    have hck_eq : C k = C p := by rw [← hsk, ← heq, ← add_smul, sub_add_cancel, one_smul]
    exact hC.isWeaklyPosConvex.hasNondegenerateEdges p (by rw [hpi]; exact hck_eq.symm)
  have hlt := strict_convex_comb_dist_lt (sub_pos.mpr hs1) (by linarith) hC_ne hD_pos
    (by rw [hdiam_eq]; exact Metric.dist_le_diam_of_mem hbdA (Or.inl (C.apply_mem_vertexSet p)) hw)
    (by rw [hdiam_eq]; exact Metric.dist_le_diam_of_mem hbdA (Or.inr ⟨k, rfl⟩) hw)
  rw [sub_sub_cancel, hsk] at hlt
  linarith

/-- **Diameter endpoints of `starHull o C` are star apexes** (Subsection ``,
line 450): if `x, y ∈ starHull o C` satisfy `dist x y = Metric.diam (starHull o C)`, then both `x`
and `y` belong to `range (starApex o C)`. -/
theorem forall_mem_starHull_eq_diam_mem_range_starApex {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    {x y : E} (hx : x ∈ starHull o C) (hy : y ∈ starHull o C)
    (hdiam : dist x y = Metric.diam (starHull o C)) :
    x ∈ range (starApex o C) ∧ y ∈ range (starApex o C) := by
  let A : Set E := C.vertexSet ∪ range (starApex o C)
  have hA_fin : A.Finite := C.finite_vertexSet.union (Set.finite_range (starApex o C))
  obtain ⟨hD_pos, hno_vertex⟩ := starApex_diam_core hC hAng
  rw [starHull_def] at hx hy hdiam hD_pos
  have hxA : x ∈ A := mem_finite_of_mem_convexHull_eq_diam hA_fin hx hy hdiam hD_pos
  have hyA : y ∈ A := mem_finite_of_mem_convexHull_eq_diam hA_fin hy hx
    (by rwa [dist_comm]) hD_pos
  rw [← starHull_def] at hdiam
  rcases hxA with hxC | hxS
  · exact (hno_vertex hxC hyA hdiam).elim
  · rcases hyA with hyC | hyS
    · exact (hno_vertex hyC (Or.inr hxS) (by rwa [dist_comm])).elim
    · exact ⟨hxS, hyS⟩

/-- The diameter of `starHull o C` is attained by a pair of star apexes `starApex o C i` and
`starApex o C j`. -/
theorem exists_starApex_dist_eq_diam_starHull {o : Orientation ℝ E (Fin 2)} {n : ℕ}
    {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C) :
    ∃ i j : Fin n, dist (starApex o C i) (starApex o C j) = Metric.diam (starHull o C) := by
  have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
  have : NeZero n := ⟨by omega⟩
  classical
  let A : Set E := C.vertexSet ∪ range (starApex o C)
  have hA_fin : A.Finite := C.finite_vertexSet.union (Set.finite_range (starApex o C))
  have hdiam_eq : Metric.diam (starHull o C) = Metric.diam A := by
    rw [starHull_def]
    exact convexHull_diam A
  have hA_ne_fin : (hA_fin.toFinset ×ˢ hA_fin.toFinset).Nonempty := by
    refine ⟨(C 0, C 0), Finset.mem_product.mpr ⟨?_, ?_⟩⟩ <;>
      exact hA_fin.mem_toFinset.mpr (Or.inl (C.apply_mem_vertexSet 0))
  obtain ⟨⟨x, y⟩, hxy_mem, hxy_max⟩ :=
    Finset.exists_max_image (hA_fin.toFinset ×ˢ hA_fin.toFinset) (fun p : E × E ↦ dist p.1 p.2)
      hA_ne_fin
  have hx : x ∈ A := hA_fin.mem_toFinset.mp (Finset.mem_product.mp hxy_mem).1
  have hy : y ∈ A := hA_fin.mem_toFinset.mp (Finset.mem_product.mp hxy_mem).2
  have hxy : dist x y = Metric.diam (starHull o C) := by
    rw [hdiam_eq]
    refine le_antisymm (Metric.dist_le_diam_of_mem hA_fin.isBounded hx hy) ?_
    refine Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ ?_
    exact hxy_max (a, b)
      (Finset.mem_product.mpr ⟨hA_fin.mem_toFinset.mpr ha, hA_fin.mem_toFinset.mpr hb⟩)
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := forall_mem_starHull_eq_diam_mem_range_starApex hC hAng
    (starHull_def o C ▸ subset_convexHull ℝ A hx)
    (starHull_def o C ▸ subset_convexHull ℝ A hy) hxy
  exact ⟨i, j, hxy⟩

omit [Fact (finrank ℝ E = 2)] in
private lemma mem_segment_of_sub_smul {A B D : E} {s : ℝ} (hs : 0 < s)
    (hA : A = B - s • (D - B)) : B ∈ segment ℝ A D := by
  rw [segment_eq_image]
  refine ⟨s / (s + 1), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  dsimp only; rw [hA]
  have hden : s + 1 ≠ 0 := by linarith
  calc (1 - s / (s + 1)) • (B - s • (D - B)) + (s / (s + 1)) • D
      = ((1 - s / (s + 1)) + s / (s + 1)) • B +
        (-(1 - s / (s + 1)) * s + s / (s + 1)) • (D - B) := by module
    _ = B := by
        have hc1 : 1 - s / (s + 1) + s / (s + 1) = 1 := by ring
        have hc2 : -(1 - s / (s + 1)) * s + s / (s + 1) = 0 := by field_simp [hden]; ring
        rw [hc1, hc2, one_smul, zero_smul, add_zero]

omit [Fact (finrank ℝ E = 2)] in
private lemma mem_segment_of_add_one_add_smul {A B D : E} {t : ℝ} (ht : 0 < t)
    (hD : D = A + (1 + t) • (B - A)) : B ∈ segment ℝ A D := by
  rw [segment_eq_image]
  refine ⟨1 / (1 + t), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
  dsimp only; rw [hD]
  have hden : 1 + t ≠ 0 := by linarith
  calc (1 - 1 / (1 + t)) • A + (1 / (1 + t)) • (A + (1 + t) • (B - A))
      = (1 - 1 / (1 + t) + 1 / (1 + t)) • A + ((1 / (1 + t)) * (1 + t)) • (B - A) := by module
    _ = B := by
        have hc1 : 1 - 1 / (1 + t) + 1 / (1 + t) = 1 := by ring
        have hc2 : (1 / (1 + t)) * (1 + t) = 1 := by field_simp [hden]
        rw [hc1, hc2, one_smul, one_smul]; abel

omit [Fact (finrank ℝ E = 2)] in
private lemma mem_boundary_of_mem_segment {m : ℕ} (Q : Polygon E m) (s : Fin m) {x : E}
    (hx : x ∈ segment ℝ (Q s) (Q (finRotate m s))) : x ∈ Q.boundary ℝ := by
  rw [Polygon.boundary, mem_iUnion]
  exact ⟨s, by rwa [Polygon.edgeSet, affineSegment_eq_segment]⟩

private lemma exists_circumscribed_diam_eq_two_step {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    (hdiam : dist (starApex o C ⟨0, by have := hC.three_le; omega⟩)
      (starApex o C ⟨2, by have := five_le_of_hasConsecAngleSumGtPi hC hAng; omega⟩) =
        Metric.diam (starHull o C)) :
    ∃ (m : ℕ) (Q : Polygon E m),
      IsCircumscribedAbout o Q C ∧ Metric.diam (Q.hull ℝ) = Metric.diam (starHull o C) := by
  have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
  have : NeZero n := ⟨by omega⟩
  let m := n - 2
  have hm3 : 3 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let Q : Polygon E m := ⟨fun k : Fin m ↦
    if k.val = 0 then starApex o C ⟨0, by omega⟩
    else if k.val = 1 then starApex o C ⟨2, by omega⟩
    else C ⟨k.val + 2, by omega⟩⟩
  have hQ0 : Q ⟨0, by omega⟩ = starApex o C ⟨0, by omega⟩ := rfl
  have hQ1 : Q ⟨1, by omega⟩ = starApex o C ⟨2, by omega⟩ := by
    change (if (1 : ℕ) = 0 then starApex o C ⟨0, by omega⟩
      else if (1 : ℕ) = 1 then starApex o C ⟨2, by omega⟩ else C ⟨1 + 2, by omega⟩) = _
    simp only [Nat.one_ne_zero, ↓reduceIte]
  have hQ_ge2 : ∀ (k : Fin m), 2 ≤ k.val → Q k = C ⟨k.val + 2, by omega⟩ := fun k hk ↦ by
    change (if k.val = 0 then _ else if k.val = 1 then _ else C ⟨k.val + 2, by omega⟩) = _
    have h0 : ¬ k.val = 0 := by omega
    have h1 : ¬ k.val = 1 := by omega
    simp only [h0, h1, ↓reduceIte]
  have hQm_last : Q ⟨m - 1, by omega⟩ = C ⟨n - 1, by omega⟩ := by
    rw [hQ_ge2 ⟨m - 1, by omega⟩ (by dsimp; omega)]
    congr 1; ext; dsimp; omega
  obtain ⟨t0, ht0_pos, ht0⟩ := starApex_sub_prev_eq hC hAng ⟨0, by omega⟩
  obtain ⟨s0, hs0_pos, hs0⟩ := starApex_sub_next_eq hC hAng ⟨0, by omega⟩
  obtain ⟨t2, ht2_pos, ht2⟩ := starApex_sub_prev_eq hC hAng ⟨2, by omega⟩
  obtain ⟨s2, hs2_pos, hs2⟩ := starApex_sub_next_eq hC hAng ⟨2, by omega⟩
  have h0_rot : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
  have h0_prev : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    apply (finRotate n).symm_apply_eq.mpr
    ext; rw [Fin.coe_finRotate_eq_ite]; simp [show (n - 1 : ℕ) + 1 = n by omega]
  have h2_prev : (finRotate n).symm ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
    apply (finRotate n).symm_apply_eq.mpr
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
  have h2_next : finRotate n ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
  have h_e0 : Q.edgeVec ⟨0, by omega⟩ = (s0 + 1 + t2) • C.edgeVec ⟨1, by omega⟩ := by
    have hrot0 : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
    rw [edgeVec_def, hrot0, hQ0, hQ1, vsub_eq_sub]
    rw [h0_rot] at hs0; rw [h2_prev] at ht2
    calc starApex o C ⟨2, by omega⟩ - starApex o C ⟨0, by omega⟩
        = (starApex o C ⟨2, by omega⟩ - C ⟨1, by omega⟩) +
          (C ⟨1, by omega⟩ - starApex o C ⟨0, by omega⟩) := by abel
      _ = (1 + t2) • C.edgeVec ⟨1, by omega⟩ + s0 • C.edgeVec ⟨1, by omega⟩ := by rw [ht2, hs0]
      _ = (s0 + 1 + t2) • C.edgeVec ⟨1, by omega⟩ := by module
  have h_e1 : Q.edgeVec ⟨1, by omega⟩ = (s2 + 1) • C.edgeVec ⟨3, by omega⟩ := by
    have hrot1 : finRotate m ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
    rw [edgeVec_def, hrot1, hQ1, hQ_ge2 ⟨2, by omega⟩ (by dsimp; omega), vsub_eq_sub]
    rw [h2_next] at hs2
    have h3_rot : finRotate n ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
    have he3 : C ⟨4, by omega⟩ - C ⟨3, by omega⟩ = C.edgeVec ⟨3, by omega⟩ := by
      rw [edgeVec_def, h3_rot, vsub_eq_sub]
    calc C ⟨4, by omega⟩ - starApex o C ⟨2, by omega⟩
        = (C ⟨4, by omega⟩ - C ⟨3, by omega⟩) + (C ⟨3, by omega⟩ - starApex o C ⟨2, by omega⟩) := by
          abel
      _ = C.edgeVec ⟨3, by omega⟩ + s2 • C.edgeVec ⟨3, by omega⟩ := by rw [he3, hs2]
      _ = (s2 + 1) • C.edgeVec ⟨3, by omega⟩ := by module
  have h_e_last : Q.edgeVec ⟨m - 1, by omega⟩ = (1 + t0) • C.edgeVec ⟨n - 1, by omega⟩ := by
    have hrot_last : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_eq_ite]; simp [show m - 1 + 1 = m by omega]
    rw [edgeVec_def, hrot_last, hQm_last, hQ0, vsub_eq_sub]
    rw [h0_prev] at ht0
    exact ht0
  have h_e_mid : ∀ (j : Fin m), 2 ≤ j.val → j.val < m - 1 →
      Q.edgeVec j = C.edgeVec ⟨j.val + 2, by omega⟩ := by
    intro j hj2 hj_lt
    have hrot_j : finRotate m j = ⟨j.val + 1, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
    have hrot_C : finRotate n ⟨j.val + 2, by omega⟩ = ⟨j.val + 3, by omega⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp; omega))
    rw [edgeVec_def, hrot_j, hQ_ge2 j hj2, hQ_ge2 ⟨j.val + 1, by omega⟩ (by dsimp; omega),
      edgeVec_def, hrot_C]
  have hQ_conv : Q.IsStrictlyPosConvex o := by
    refine ⟨hm3, fun a b hab hba ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
    let i0m : Fin m := ⟨0, by omega⟩
    let i1m : Fin m := ⟨1, by omega⟩
    let i0n : Fin n := ⟨0, by omega⟩
    let i1n : Fin n := ⟨1, by omega⟩
    let i2n : Fin n := ⟨2, by omega⟩
    let i3n : Fin n := ⟨3, by omega⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = i0m := Fin.ext ha0
      rw [ha_eq, h_e0, hQ0, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine mul_pos (by linarith) ?_
      have hb_ge2 : 2 ≤ b.val := by
        have hb0 : b.val ≠ 0 := fun hv ↦ hab (Fin.ext (by rw [ha_eq]; exact hv))
        have hb1 : b.val ≠ 1 := fun hv ↦ hba (Fin.ext (by
          have hrot0 : finRotate m i0m = i1m := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [i0m]; omega)]
          rw [ha_eq, hrot0]; exact hv))
        omega
      rw [hQ_ge2 b hb_ge2]
      have heq_s : C ⟨b.val + 2, by omega⟩ - starApex o C i0n =
          (C ⟨b.val + 2, by omega⟩ - C i1n) + (C i1n - starApex o C i0n) := by abel
      rw [heq_s, map_add]
      have hs0' : C i1n - starApex o C i0n = s0 • C.edgeVec i1n := by
        have hr0' : finRotate n i0n = i1n := h0_rot
        rw [← hr0']; exact hs0
      rw [hs0', map_smul, o.areaForm_apply_self, smul_zero, add_zero]
      have hne1 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ i1n := by
        intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega
      have hne2 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ finRotate n i1n := by
        intro h; have := congrArg Fin.val h
        rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [i1n]; omega)] at this
        dsimp [i1n] at this; omega
      exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i1n _ hne1 hne2)
    · by_cases ha1 : a.val = 1
      · have ha_eq : a = i1m := Fin.ext ha1
        rw [ha_eq, h_e1, hQ1, map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine mul_pos (by linarith) ?_
        have hrot1 : finRotate m i1m = ⟨2, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [i1m]; omega)]
        have hb_ne2 : b.val ≠ 2 := fun hv ↦ hba (Fin.ext (by rw [ha_eq, hrot1]; exact hv))
        have heq_s : Q b - starApex o C i2n = (Q b - C i3n) + (C i3n - starApex o C i2n) := by abel
        rw [heq_s, map_add]
        have hs2' : C i3n - starApex o C i2n = s2 • C.edgeVec i3n := by
          have hr2' : finRotate n i2n = i3n := h2_next
          rw [← hr2']; exact hs2
        rw [hs2', map_smul, o.areaForm_apply_self, smul_zero, add_zero]
        by_cases hb0 : b.val = 0
        · have hb_eq : b = i0m := Fin.ext hb0
          rw [hb_eq, hQ0]
          exact mem_openEdgeHalfPlane_iff.mp
            (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i0n) (k := i3n)
              (by intro h; have := congrArg Fin.val h; dsimp [i0n, i3n] at this; omega)
              (by rw [h0_prev]; intro h; have := congrArg Fin.val h; dsimp [i3n] at this; omega)
              (by rw [h0_rot]; intro h; have := congrArg Fin.val h; dsimp [i3n] at this; omega))
        · have hb_ge3 : 3 ≤ b.val := by
            have hb1 : b.val ≠ 1 := fun hv ↦ hab (Fin.ext (by rw [ha_eq]; exact hv))
            omega
          rw [hQ_ge2 b (by omega)]
          have hne3 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ i3n := by
            intro h; have := congrArg Fin.val h; dsimp [i3n] at this; omega
          have hne4 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ finRotate n i3n := by
            intro h; have := congrArg Fin.val h
            rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [i3n]; omega)] at this
            dsimp [i3n] at this; omega
          exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i3n _ hne3 hne4)
      · by_cases ha_last : a.val = m - 1
        · have ha_eq : a = ⟨m - 1, by omega⟩ := Fin.ext ha_last
          rw [ha_eq, h_e_last, hQm_last, map_smul, LinearMap.smul_apply, smul_eq_mul]
          refine mul_pos (by linarith) ?_
          have hrot_last : finRotate m ⟨m - 1, by omega⟩ = i0m := by
            ext; rw [Fin.coe_finRotate_eq_ite]; simp [i0m, show m - 1 + 1 = m by omega]
          have hb_ne0 : b.val ≠ 0 := by
            intro hv; apply hba; rw [ha_eq, hrot_last]; exact Fin.ext hv
          by_cases hb1 : b.val = 1
          · have hb_eq : b = i1m := Fin.ext hb1
            rw [hb_eq, hQ1]
            exact mem_openEdgeHalfPlane_iff.mp
              (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i2n) (k := ⟨n - 1, by omega⟩)
                (by intro h; have := congrArg Fin.val h; dsimp [i2n] at this; omega)
                (by rw [h2_prev]; intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega)
                (by rw [h2_next]; intro h; have := congrArg Fin.val h; dsimp [i3n] at this; omega))
          · have hb_ge2 : 2 ≤ b.val := by omega
            have hb_lt : b.val < m - 1 := by
              by_contra hlt
              exact hab (by rw [ha_eq]; exact Fin.ext (by omega))
            rw [hQ_ge2 b hb_ge2]
            have hne_last : (⟨b.val + 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; change b.val + 2 = n - 1 at this; omega
            have hne_0 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ finRotate n ⟨n - 1, by omega⟩ := by
              have hrl : finRotate n ⟨n - 1, by omega⟩ = i0n := by
                ext; rw [Fin.coe_finRotate_eq_ite]; simp [i0n, show n - 1 + 1 = n by omega]
              rw [hrl]; intro h; have := congrArg Fin.val h; dsimp [i0n] at this; omega
            exact mem_openEdgeHalfPlane_iff.mp
              (hC.vertex_mem_openEdgeHalfPlane ⟨n - 1, by omega⟩ _ hne_last hne_0)
        · have ha2 : 2 ≤ a.val := by omega
          have ha_lt : a.val < m - 1 := by omega
          rw [h_e_mid a ha2 ha_lt, hQ_ge2 a ha2]
          let c : Fin n := ⟨a.val + 2, by omega⟩
          have hrot_a : finRotate m a = ⟨a.val + 1, by omega⟩ :=
            Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
          by_cases hb0 : b.val = 0
          · have hb_eq : b = i0m := Fin.ext hb0
            rw [hb_eq, hQ0]
            exact mem_openEdgeHalfPlane_iff.mp
              (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i0n) (k := c)
                (by intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega)
                (by rw [h0_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                (by
                  rw [h0_rot]; intro h; have := congrArg Fin.val h; dsimp [c, i1n] at this
                  omega))
          · by_cases hb1 : b.val = 1
            · have hb_eq : b = i1m := Fin.ext hb1
              rw [hb_eq, hQ1]
              exact mem_openEdgeHalfPlane_iff.mp
                (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i2n) (k := c)
                  (by intro h; have := congrArg Fin.val h; dsimp [c, i2n] at this; omega)
                  (by
                    rw [h2_prev]; intro h; have := congrArg Fin.val h; dsimp [c, i1n] at this
                    omega)
                  (by
                    rw [h2_next]; intro h; have := congrArg Fin.val h; dsimp [c, i3n] at this
                    omega))
            · have hb2 : 2 ≤ b.val := by omega
              rw [hQ_ge2 b hb2]
              have hne1 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ c := by
                intro h; have := congrArg Fin.val h; dsimp [c] at this
                exact hab (Fin.ext (by omega))
              have hne2 : (⟨b.val + 2, by omega⟩ : Fin n) ≠ finRotate n c := by
                have hrc : finRotate n c = ⟨c.val + 1, by dsimp [c]; omega⟩ :=
                  Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [c]; omega))
                rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                exact hba (Fin.ext (by rw [hrot_a]; dsimp; omega))
              exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _ hne1 hne2)
  have hC1_in_e0 : C ⟨1, by omega⟩ ∈ segment ℝ (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) := by
    rw [hQ0, hQ1, segment_eq_image]
    refine ⟨s0 / (s0 + 1 + t2), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    dsimp only
    have heq0 : starApex o C ⟨0, by omega⟩ =
        C ⟨1, by omega⟩ - s0 • C.edgeVec ⟨1, by omega⟩ := by rw [← h0_rot, ← hs0]; abel
    have heq2 : starApex o C ⟨2, by omega⟩ =
        C ⟨1, by omega⟩ + (1 + t2) • C.edgeVec ⟨1, by omega⟩ := by rw [← h2_prev, ← ht2]; abel
    rw [heq0, heq2]
    have hden : s0 + 1 + t2 ≠ 0 := by linarith
    calc (1 - s0 / (s0 + 1 + t2)) • (C ⟨1, by omega⟩ - s0 • C.edgeVec ⟨1, by omega⟩) +
          (s0 / (s0 + 1 + t2)) • (C ⟨1, by omega⟩ + (1 + t2) • C.edgeVec ⟨1, by omega⟩)
        = ((1 - s0 / (s0 + 1 + t2)) + s0 / (s0 + 1 + t2)) • C ⟨1, by omega⟩ +
          (-(1 - s0 / (s0 + 1 + t2)) * s0 + (s0 / (s0 + 1 + t2)) * (1 + t2)) •
            C.edgeVec ⟨1, by omega⟩ := by module
      _ = C ⟨1, by omega⟩ := by
            have hc1 : 1 - s0 / (s0 + 1 + t2) + s0 / (s0 + 1 + t2) = 1 := by ring
            have hc2 : -(1 - s0 / (s0 + 1 + t2)) * s0 + (s0 / (s0 + 1 + t2)) * (1 + t2) = 0 := by
              field_simp [hden]; ring
            rw [hc1, hc2, one_smul, zero_smul, add_zero]
  have hC2_in_e0 : C ⟨2, by omega⟩ ∈ segment ℝ (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) := by
    rw [hQ0, hQ1, segment_eq_image]
    refine ⟨(s0 + 1) / (s0 + 1 + t2),
      ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    dsimp only
    have heq0 : starApex o C ⟨0, by omega⟩ =
        C ⟨1, by omega⟩ - s0 • C.edgeVec ⟨1, by omega⟩ := by rw [← h0_rot, ← hs0]; abel
    have heq2 : starApex o C ⟨2, by omega⟩ =
        C ⟨1, by omega⟩ + (1 + t2) • C.edgeVec ⟨1, by omega⟩ := by rw [← h2_prev, ← ht2]; abel
    have hC2 : C ⟨2, by omega⟩ = C ⟨1, by omega⟩ + C.edgeVec ⟨1, by omega⟩ := by
      have h1_rot : finRotate n ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
      rw [edgeVec_def, h1_rot, vsub_eq_sub]; abel
    rw [heq0, heq2, hC2]
    have hden : s0 + 1 + t2 ≠ 0 := by linarith
    calc (1 - (s0 + 1) / (s0 + 1 + t2)) • (C ⟨1, by omega⟩ - s0 • C.edgeVec ⟨1, by omega⟩) +
          ((s0 + 1) / (s0 + 1 + t2)) • (C ⟨1, by omega⟩ + (1 + t2) • C.edgeVec ⟨1, by omega⟩)
        = ((1 - (s0 + 1) / (s0 + 1 + t2)) + (s0 + 1) / (s0 + 1 + t2)) • C ⟨1, by omega⟩ +
          (-(1 - (s0 + 1) / (s0 + 1 + t2)) * s0 + ((s0 + 1) / (s0 + 1 + t2)) * (1 + t2)) •
            C.edgeVec ⟨1, by omega⟩ := by module
      _ = C ⟨1, by omega⟩ + C.edgeVec ⟨1, by omega⟩ := by
            have hc1 : 1 - (s0 + 1) / (s0 + 1 + t2) + (s0 + 1) / (s0 + 1 + t2) = 1 := by ring
            have hc2 : -(1 - (s0 + 1) / (s0 + 1 + t2)) * s0 +
                ((s0 + 1) / (s0 + 1 + t2)) * (1 + t2) = 1 := by field_simp [hden]; ring
            rw [hc1, hc2, one_smul, one_smul]
  have hC3_in_e1 : C ⟨3, by omega⟩ ∈ segment ℝ (Q ⟨1, by omega⟩) (Q ⟨2, by omega⟩) := by
    rw [hQ1, hQ_ge2 ⟨2, by omega⟩ (by dsimp; omega)]
    refine mem_segment_of_sub_smul hs2_pos ?_
    have h3_rot : finRotate n ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
    have he3 : C ⟨4, by omega⟩ - C ⟨3, by omega⟩ = C.edgeVec ⟨3, by omega⟩ := by
      rw [edgeVec_def, h3_rot, vsub_eq_sub]
    rw [he3, ← h2_next, ← hs2]; abel
  have hC0_in_last : C ⟨0, by omega⟩ ∈ segment ℝ (Q ⟨m - 1, by omega⟩) (Q ⟨0, by omega⟩) := by
    rw [hQm_last, hQ0]
    refine mem_segment_of_add_one_add_smul ht0_pos ?_
    have hr : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_eq_ite]; simp [show n - 1 + 1 = n by omega]
    have he0 : C ⟨0, by omega⟩ - C ⟨n - 1, by omega⟩ = C.edgeVec ⟨n - 1, by omega⟩ := by
      rw [edgeVec_def, hr, vsub_eq_sub]
    rw [he0, ← h0_prev]; exact eq_add_of_sub_eq' ht0
  have hQ_circ : IsCircumscribedAbout o Q C := by
    refine ⟨hQ_conv, fun k ↦ ?_⟩
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      exact mem_boundary_of_mem_segment Q ⟨m - 1, by omega⟩ (by
        have hr : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_eq_ite]; simp [show m - 1 + 1 = m by omega]
        rwa [hr])
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
        exact mem_boundary_of_mem_segment Q ⟨0, by omega⟩ (by
          have hr : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
          rwa [hr])
      · by_cases hk2 : k.val = 2
        · rw [show k = ⟨2, by omega⟩ from Fin.ext hk2]
          exact mem_boundary_of_mem_segment Q ⟨0, by omega⟩ (by
            have hr : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
              ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
            rwa [hr])
        · by_cases hk3 : k.val = 3
          · rw [show k = ⟨3, by omega⟩ from Fin.ext hk3]
            exact mem_boundary_of_mem_segment Q ⟨1, by omega⟩ (by
              have hr : finRotate m ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
                ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
              rwa [hr])
          · let k' : Fin m := ⟨k.val - 2, by omega⟩
            have hCk : C k = Q k' := by
              rw [hQ_ge2 k' (by dsimp [k']; omega)]; congr 1; ext; dsimp [k']; omega
            rw [hCk]
            exact Q.apply_mem_boundary ℝ k'
  refine ⟨m, Q, hQ_circ, le_antisymm (hQ_circ.diam_hull_le_diam_starHull hC hAng) ?_⟩
  rw [← hdiam]
  exact Metric.dist_le_diam_of_mem Q.isBounded_hull (hQ0 ▸ Q.apply_mem_hull ℝ ⟨0, by omega⟩)
    (hQ1 ▸ Q.apply_mem_hull ℝ ⟨1, by omega⟩)

private lemma exists_circumscribed_diam_eq_far {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    {j : Fin n} (hj3 : 3 ≤ j.val) (hjn : j.val ≤ n - 3)
    (hdiam : dist (starApex o C ⟨0, by have := hC.three_le; omega⟩) (starApex o C j) =
      Metric.diam (starHull o C)) :
    ∃ (m : ℕ) (Q : Polygon E m),
      IsCircumscribedAbout o Q C ∧ Metric.diam (Q.hull ℝ) = Metric.diam (starHull o C) := by
  have hn6 : 6 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  let m := n - 2
  have hm4 : 4 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let Q : Polygon E m := ⟨fun k : Fin m ↦
    if k.val = 0 then starApex o C ⟨0, by omega⟩
    else if k.val < j.val - 1 then C ⟨k.val + 1, by omega⟩
    else if k.val = j.val - 1 then starApex o C j
    else C ⟨k.val + 2, by omega⟩⟩
  have hQ0 : Q ⟨0, by omega⟩ = starApex o C ⟨0, by omega⟩ := rfl
  have hQ_mid1 : ∀ k : Fin m, 1 ≤ k.val → k.val < j.val - 1 →
      Q k = C ⟨k.val + 1, by omega⟩ := fun k hk1 hk2 ↦ by
    change (if k.val = 0 then _ else if k.val < j.val - 1 then C ⟨k.val + 1, by omega⟩ else _) = _
    have h0 : ¬ k.val = 0 := by omega
    simp only [h0, hk2, ↓reduceIte]
  have hQj : Q ⟨j.val - 1, by omega⟩ = starApex o C j := by
    change (if j.val - 1 = 0 then _ else if j.val - 1 < j.val - 1 then _ else
      if j.val - 1 = j.val - 1 then starApex o C j else _) = _
    have h0 : ¬ j.val - 1 = 0 := by omega
    have h1 : ¬ j.val - 1 < j.val - 1 := lt_irrefl _
    simp only [h0, h1, ↓reduceIte]
  have hQ_mid2 : ∀ k : Fin m, j.val ≤ k.val → Q k = C ⟨k.val + 2, by omega⟩ := fun k hjk ↦ by
    change (if k.val = 0 then _ else if k.val < j.val - 1 then _ else
      if k.val = j.val - 1 then _ else C ⟨k.val + 2, by omega⟩) = _
    have h0 : ¬ k.val = 0 := by omega
    have h1 : ¬ k.val < j.val - 1 := by omega
    have h2 : ¬ k.val = j.val - 1 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
  obtain ⟨t0, ht0_pos, ht0⟩ := starApex_sub_prev_eq hC hAng ⟨0, by omega⟩
  obtain ⟨s0, hs0_pos, hs0⟩ := starApex_sub_next_eq hC hAng ⟨0, by omega⟩
  obtain ⟨tj, htj_pos, htj⟩ := starApex_sub_prev_eq hC hAng j
  obtain ⟨sj, hsj_pos, hsj⟩ := starApex_sub_next_eq hC hAng j
  have h0_rot : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
  have h0_prev : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    apply (finRotate n).symm_apply_eq.mpr
    ext; rw [Fin.coe_finRotate_eq_ite]; simp [show (n - 1 : ℕ) + 1 = n by omega]
  have hj_prev : (finRotate n).symm j = ⟨j.val - 1, by omega⟩ := by
    apply (finRotate n).symm_apply_eq.mpr
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]; dsimp; omega
  have hj_next : finRotate n j = ⟨j.val + 1, by omega⟩ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
  have h1_rot : finRotate n ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
  have hj1_rot : finRotate n ⟨j.val + 1, by omega⟩ = ⟨j.val + 2, by omega⟩ :=
    Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp; omega))
  have h_e0 : Q.edgeVec ⟨0, by omega⟩ = (s0 + 1) • C.edgeVec ⟨1, by omega⟩ := by
    have hrot0 : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
    rw [edgeVec_def, hrot0, hQ0, hQ_mid1 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      vsub_eq_sub]
    rw [h0_rot] at hs0
    have he1 : C ⟨2, by omega⟩ - C ⟨1, by omega⟩ = C.edgeVec ⟨1, by omega⟩ := by
      rw [edgeVec_def, h1_rot, vsub_eq_sub]
    calc C ⟨2, by omega⟩ - starApex o C ⟨0, by omega⟩
        = (C ⟨2, by omega⟩ - C ⟨1, by omega⟩) +
          (C ⟨1, by omega⟩ - starApex o C ⟨0, by omega⟩) := by abel
      _ = C.edgeVec ⟨1, by omega⟩ + s0 • C.edgeVec ⟨1, by omega⟩ := by rw [he1, hs0]
      _ = (s0 + 1) • C.edgeVec ⟨1, by omega⟩ := by module
  have h_ej_prev : Q.edgeVec ⟨j.val - 2, by omega⟩ =
      (1 + tj) • C.edgeVec ⟨j.val - 1, by omega⟩ := by
    have hrot : finRotate m ⟨j.val - 2, by omega⟩ = ⟨j.val - 1, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by change j.val - 2 + 1 < m; omega)]; dsimp; omega
    have h1j : 1 ≤ (⟨j.val - 2, by omega⟩ : Fin m).val := by change 1 ≤ j.val - 2; omega
    have h2j : (⟨j.val - 2, by omega⟩ : Fin m).val < j.val - 1 := by
      change j.val - 2 < j.val - 1; omega
    rw [edgeVec_def, hrot, hQj, hQ_mid1 ⟨j.val - 2, by omega⟩ h1j h2j, vsub_eq_sub]
    rw [hj_prev] at htj
    have h_eq : (⟨j.val - 2 + 1, by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ := by
      ext; change j.val - 2 + 1 = j.val - 1; omega
    rw [h_eq]; exact htj
  have h_ej : Q.edgeVec ⟨j.val - 1, by omega⟩ = (sj + 1) • C.edgeVec ⟨j.val + 1, by omega⟩ := by
    have hrot : finRotate m ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by change j.val - 1 + 1 < m; omega)]; dsimp; omega
    have hjj : j.val ≤ (⟨j.val, by omega⟩ : Fin m).val := by change j.val ≤ j.val; omega
    rw [edgeVec_def, hrot, hQj, hQ_mid2 ⟨j.val, by omega⟩ hjj, vsub_eq_sub]
    rw [hj_next] at hsj
    have hej1 : C ⟨j.val + 2, by omega⟩ - C ⟨j.val + 1, by omega⟩ =
        C.edgeVec ⟨j.val + 1, by omega⟩ := by
      rw [edgeVec_def, hj1_rot, vsub_eq_sub]
    calc C ⟨j.val + 2, by omega⟩ - starApex o C j
        = (C ⟨j.val + 2, by omega⟩ - C ⟨j.val + 1, by omega⟩) +
          (C ⟨j.val + 1, by omega⟩ - starApex o C j) := by abel
      _ = C.edgeVec ⟨j.val + 1, by omega⟩ + sj • C.edgeVec ⟨j.val + 1, by omega⟩ := by
          rw [hej1, hsj]
      _ = (sj + 1) • C.edgeVec ⟨j.val + 1, by omega⟩ := by module
  have h_e_last : Q.edgeVec ⟨m - 1, by omega⟩ = (1 + t0) • C.edgeVec ⟨n - 1, by omega⟩ := by
    have hrot : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
      ext; rw [Fin.coe_finRotate_eq_ite]; simp [show m - 1 + 1 = m by omega]
    rw [edgeVec_def, hrot, hQ0, hQ_mid2 ⟨m - 1, by omega⟩ (by dsimp; omega), vsub_eq_sub]
    have h_eq : (⟨m - 1 + 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; change m - 1 + 2 = n - 1; omega
    rw [h_eq]; rw [h0_prev] at ht0; exact ht0
  have hQ_conv : Q.IsStrictlyPosConvex o := by
    refine ⟨by omega, fun a b hab hba ↦ ?_⟩
    rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
    let i0m : Fin m := ⟨0, by omega⟩
    let i0n : Fin n := ⟨0, by omega⟩
    let i1n : Fin n := ⟨1, by omega⟩
    by_cases ha0 : a.val = 0
    · have ha_eq : a = i0m := Fin.ext ha0
      rw [ha_eq, h_e0, hQ0, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine mul_pos (by linarith) ?_
      have heq_s : Q b - starApex o C i0n = (Q b - C i1n) + (C i1n - starApex o C i0n) := by abel
      rw [heq_s, map_add]
      have hs0' : C i1n - starApex o C i0n = s0 • C.edgeVec i1n := by
        have hr0' : finRotate n i0n = i1n := h0_rot
        rw [← hr0']; exact hs0
      rw [hs0', map_smul, o.areaForm_apply_self, smul_zero, add_zero]
      have hb0 : b.val ≠ 0 := fun hv ↦ hab (Fin.ext (by rw [ha_eq]; exact hv))
      have hb1 : b.val ≠ 1 := fun hv ↦ hba (Fin.ext (by
        have hrot0 : finRotate m i0m = ⟨1, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp [i0m]; omega)]
        rw [ha_eq, hrot0]; exact hv))
      by_cases hb_lt : b.val < j.val - 1
      · rw [hQ_mid1 b (by omega) hb_lt]
        exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i1n _
          (by intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega)
          (by rw [h1_rot]; intro h; have := congrArg Fin.val h; dsimp at this; omega))
      · by_cases hbj : b.val = j.val - 1
        · rw [show b = ⟨j.val - 1, by omega⟩ from Fin.ext hbj, hQj]
          exact mem_openEdgeHalfPlane_iff.mp
            (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := j) (k := i1n)
              (by intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega)
              (by rw [hj_prev]; intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega)
              (by rw [hj_next]; intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega))
        · rw [hQ_mid2 b (by omega)]
          exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane i1n _
            (by intro h; have := congrArg Fin.val h; dsimp [i1n] at this; omega)
            (by rw [h1_rot]; intro h; have := congrArg Fin.val h; dsimp at this; omega))
    · by_cases ha_j2 : a.val = j.val - 2
      · have ha_eq : a = ⟨j.val - 2, by omega⟩ := Fin.ext ha_j2
        have h1j : 1 ≤ (⟨j.val - 2, by omega⟩ : Fin m).val := by change 1 ≤ j.val - 2; omega
        have h2j : (⟨j.val - 2, by omega⟩ : Fin m).val < j.val - 1 := by
          change j.val - 2 < j.val - 1; omega
        rw [ha_eq, h_ej_prev, hQ_mid1 ⟨j.val - 2, by omega⟩ h1j h2j,
          show (⟨j.val - 2 + 1, by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ by
            ext; change j.val - 2 + 1 = j.val - 1; omega,
          map_smul, LinearMap.smul_apply, smul_eq_mul]
        refine mul_pos (by linarith) ?_
        let c : Fin n := ⟨j.val - 1, by omega⟩
        have hrot_a : finRotate m ⟨j.val - 2, by omega⟩ = ⟨j.val - 1, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_of_add_one_lt (by change j.val - 2 + 1 < m; omega)]
          dsimp; omega
        have hb_ne1 : b.val ≠ j.val - 2 := fun hv ↦ hab (Fin.ext (by rw [ha_eq]; exact hv))
        have hb_ne2 : b.val ≠ j.val - 1 := fun hv ↦ hba (Fin.ext (by rw [ha_eq, hrot_a]; exact hv))
        have hrc_j : finRotate n c = j := by
          change finRotate n ⟨j.val - 1, by omega⟩ = j
          rw [← hj_prev, Equiv.apply_symm_apply]
        by_cases hb0 : b.val = 0
        · rw [show b = i0m from Fin.ext hb0, hQ0]
          exact mem_openEdgeHalfPlane_iff.mp
            (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i0n) (k := c)
              (by intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega)
              (by rw [h0_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
              (by rw [h0_rot]; intro h; have := congrArg Fin.val h; dsimp [c, i1n] at this; omega))
        · by_cases hb_lt : b.val < j.val - 1
          · rw [hQ_mid1 b (by omega) hb_lt]
            exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
              (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
              (by rw [hrc_j]; intro h; have := congrArg Fin.val h; dsimp at this; omega))
          · rw [hQ_mid2 b (by omega)]
            exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
              (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
              (by rw [hrc_j]; intro h; have := congrArg Fin.val h; dsimp at this; omega))
      · by_cases ha_j1 : a.val = j.val - 1
        · have ha_eq : a = ⟨j.val - 1, by omega⟩ := Fin.ext ha_j1
          rw [ha_eq, h_ej, hQj, map_smul, LinearMap.smul_apply, smul_eq_mul]
          refine mul_pos (by linarith) ?_
          let c : Fin n := ⟨j.val + 1, by omega⟩
          have heq_s : Q b - starApex o C j = (Q b - C c) + (C c - starApex o C j) := by abel
          rw [heq_s, map_add]
          have hc_eq : C c - starApex o C j = sj • C.edgeVec c := by
            have hjn_eq : finRotate n j = c := hj_next
            rw [← hjn_eq]; exact hsj
          rw [hc_eq, map_smul, o.areaForm_apply_self, smul_zero, add_zero]
          have hrot_a : finRotate m ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt (by change j.val - 1 + 1 < m; omega)]
            dsimp; omega
          have hb_ne1 : b.val ≠ j.val - 1 := fun hv ↦ hab (Fin.ext (by rw [ha_eq]; exact hv))
          have hb_ne2 : b.val ≠ j.val := fun hv ↦ hba (Fin.ext (by rw [ha_eq, hrot_a]; exact hv))
          by_cases hb0 : b.val = 0
          · rw [show b = i0m from Fin.ext hb0, hQ0]
            exact mem_openEdgeHalfPlane_iff.mp
              (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i0n) (k := c)
                (by intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega)
                (by rw [h0_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                (by
                  rw [h0_rot]; intro h; have := congrArg Fin.val h; dsimp [c, i1n] at this
                  omega))
          · by_cases hb_lt : b.val < j.val - 1
            · rw [hQ_mid1 b (by omega) hb_lt]
              exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                (by rw [hj1_rot]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega))
            · rw [hQ_mid2 b (by omega)]
              exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                (by rw [hj1_rot]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega))
        · by_cases ha_last : a.val = m - 1
          · have ha_eq : a = ⟨m - 1, by omega⟩ := Fin.ext ha_last
            rw [ha_eq, h_e_last, hQ_mid2 ⟨m - 1, by omega⟩ (by dsimp; omega),
              show (⟨m - 1 + 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by
                ext; change m - 1 + 2 = n - 1; omega,
              map_smul, LinearMap.smul_apply, smul_eq_mul]
            refine mul_pos (by linarith) ?_
            let c : Fin n := ⟨n - 1, by omega⟩
            have hrot_a : finRotate m ⟨m - 1, by omega⟩ = i0m := by
              ext; rw [Fin.coe_finRotate_eq_ite]; simp [i0m, show m - 1 + 1 = m by omega]
            have hb_ne0 : b.val ≠ 0 := by
              intro hv; apply hba; rw [ha_eq, hrot_a]; exact Fin.ext hv
            have hb_ne_last : b.val ≠ m - 1 := by
              intro hv; apply hab; rw [ha_eq]; exact Fin.ext hv
            have hrc : finRotate n c = i0n := by
              ext; rw [Fin.coe_finRotate_eq_ite]
              simp [c, i0n, show n - 1 + 1 = n by omega]
            by_cases hb_lt : b.val < j.val - 1
            · rw [hQ_mid1 b (by omega) hb_lt]
              exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                (by rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega))
            · by_cases hbj : b.val = j.val - 1
              · rw [show b = ⟨j.val - 1, by omega⟩ from Fin.ext hbj, hQj]
                exact mem_openEdgeHalfPlane_iff.mp
                  (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := j) (k := c)
                    (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                    (by
                      rw [hj_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                      omega)
                    (by
                      rw [hj_next]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                      omega))
              · rw [hQ_mid2 b (by omega)]
                exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                  (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                  (by rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega))
          · by_cases ha_lt1 : a.val < j.val - 1
            · have ha_rot : finRotate m a = ⟨a.val + 1, by omega⟩ :=
                Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
              have he_a : Q.edgeVec a = C.edgeVec ⟨a.val + 1, by omega⟩ := by
                have h1a : 1 ≤ (⟨a.val + 1, by omega⟩ : Fin m).val := by
                  change 1 ≤ a.val + 1; omega
                have h2a : (⟨a.val + 1, by omega⟩ : Fin m).val < j.val - 1 := by
                  change a.val + 1 < j.val - 1; omega
                have hrc' : finRotate n ⟨a.val + 1, by omega⟩ = ⟨a.val + 1 + 1, by omega⟩ :=
                  Fin.ext (Fin.coe_finRotate_of_add_one_lt (i := (⟨a.val + 1, by omega⟩ : Fin n))
                    (by change a.val + 1 + 1 < n; omega))
                rw [edgeVec_def, ha_rot, hQ_mid1 a (by omega) ha_lt1,
                  hQ_mid1 ⟨a.val + 1, by omega⟩ h1a h2a, edgeVec_def, hrc']
              rw [he_a, hQ_mid1 a (by omega) ha_lt1]
              let c : Fin n := ⟨a.val + 1, by omega⟩
              have hrc : finRotate n c = ⟨c.val + 1, by dsimp [c]; omega⟩ :=
                Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [c]; omega))
              by_cases hb0 : b.val = 0
              · have hQb : Q b = starApex o C i0n := by rw [show b = i0m from Fin.ext hb0, hQ0]
                rw [hQb]
                exact mem_openEdgeHalfPlane_iff.mp
                  (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i0n) (k := c)
                    (by intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega)
                    (by rw [h0_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                    (by
                      rw [h0_rot]; intro h; have := congrArg Fin.val h; dsimp [c, i1n] at this
                      omega))
              · by_cases hb_lt : b.val < j.val - 1
                · rw [hQ_mid1 b (by omega) hb_lt]
                  exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                    (by intro h; have := congrArg Fin.val h; dsimp [c] at this
                        exact hab (Fin.ext (by omega)))
                    (by rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                        apply hba; rw [ha_rot]; exact Fin.ext (by change b.val = a.val + 1; omega)))
                · by_cases hbj : b.val = j.val - 1
                  · have hQb : Q b = starApex o C j := by
                      rw [show b = ⟨j.val - 1, by omega⟩ from Fin.ext hbj, hQj]
                    rw [hQb]
                    exact mem_openEdgeHalfPlane_iff.mp
                      (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := j) (k := c)
                        (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                        (by
                          rw [hj_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                          omega)
                        (by
                          rw [hj_next]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                          omega))
                  · rw [hQ_mid2 b (by omega)]
                    exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                      (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                      (by rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega))
            · have haj : j.val ≤ a.val := by omega
              have ha_rot : finRotate m a = ⟨a.val + 1, by omega⟩ :=
                Fin.ext (Fin.coe_finRotate_of_add_one_lt (by omega))
              have he_a : Q.edgeVec a = C.edgeVec ⟨a.val + 2, by omega⟩ := by
                have hja : j.val ≤ (⟨a.val + 1, by omega⟩ : Fin m).val := by
                  change j.val ≤ a.val + 1; omega
                have hrc' : finRotate n ⟨a.val + 2, by omega⟩ = ⟨a.val + 2 + 1, by omega⟩ :=
                  Fin.ext (Fin.coe_finRotate_of_add_one_lt (i := (⟨a.val + 2, by omega⟩ : Fin n))
                    (by change a.val + 2 + 1 < n; omega))
                rw [edgeVec_def, ha_rot, hQ_mid2 a haj, hQ_mid2 ⟨a.val + 1, by omega⟩ hja,
                  edgeVec_def, hrc']
              rw [he_a, hQ_mid2 a haj]
              let c : Fin n := ⟨a.val + 2, by omega⟩
              have hrc : finRotate n c = ⟨c.val + 1, by dsimp [c]; omega⟩ :=
                Fin.ext (Fin.coe_finRotate_of_add_one_lt (by dsimp [c]; omega))
              by_cases hb0 : b.val = 0
              · have hQb : Q b = starApex o C i0n := by rw [show b = i0m from Fin.ext hb0, hQ0]
                rw [hQb]
                exact mem_openEdgeHalfPlane_iff.mp
                  (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := i0n) (k := c)
                    (by intro h; have := congrArg Fin.val h; dsimp [c, i0n] at this; omega)
                    (by rw [h0_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                    (by
                      rw [h0_rot]; intro h; have := congrArg Fin.val h; dsimp [c, i1n] at this
                      omega))
              · by_cases hb_lt : b.val < j.val - 1
                · rw [hQ_mid1 b (by omega) hb_lt]
                  exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                    (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                    (by rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c] at this; omega))
                · by_cases hbj : b.val = j.val - 1
                  · have hQb : Q b = starApex o C j := by
                      rw [show b = ⟨j.val - 1, by omega⟩ from Fin.ext hbj, hQj]
                    rw [hQb]
                    exact mem_openEdgeHalfPlane_iff.mp
                      (starApex_mem_openEdgeHalfPlane_of_nonadj hC hAng (i := j) (k := c)
                        (by intro h; have := congrArg Fin.val h; dsimp [c] at this; omega)
                        (by
                          rw [hj_prev]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                          omega)
                        (by
                          rw [hj_next]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                          omega))
                  · rw [hQ_mid2 b (by omega)]
                    exact mem_openEdgeHalfPlane_iff.mp (hC.vertex_mem_openEdgeHalfPlane c _
                      (by intro h; have := congrArg Fin.val h; dsimp [c] at this
                          exact hab (Fin.ext (by omega)))
                      (by rw [hrc]; intro h; have := congrArg Fin.val h; dsimp [c] at this
                          apply hba; rw [ha_rot];
                          exact Fin.ext (by change b.val = a.val + 1; omega)))
  have hC1_e0 : C ⟨1, by omega⟩ ∈ segment ℝ (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) := by
    rw [hQ0, hQ_mid1 ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    refine mem_segment_of_sub_smul hs0_pos ?_
    rw [← h0_rot]
    have he1 : C ⟨2, by omega⟩ - C (finRotate n ⟨0, by omega⟩) =
        C.edgeVec (finRotate n ⟨0, by omega⟩) := by
      rw [h0_rot, edgeVec_def, h1_rot, vsub_eq_sub]
    rw [he1]; exact eq_sub_of_add_eq' (by rw [← hs0]; abel)
  have hCj_ej : C j ∈ segment ℝ (Q ⟨j.val - 2, by omega⟩) (Q ⟨j.val - 1, by omega⟩) := by
    have h1j : 1 ≤ (⟨j.val - 2, by omega⟩ : Fin m).val := by change 1 ≤ j.val - 2; omega
    have h2j : (⟨j.val - 2, by omega⟩ : Fin m).val < j.val - 1 := by
      change j.val - 2 < j.val - 1; omega
    rw [hQ_mid1 ⟨j.val - 2, by omega⟩ h1j h2j, hQj]
    refine mem_segment_of_add_one_add_smul htj_pos ?_
    rw [show (⟨j.val - 2 + 1, by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ by
      ext; change j.val - 2 + 1 = j.val - 1; omega]
    have hej : C j - C ((finRotate n).symm j) = C.edgeVec ((finRotate n).symm j) := by
      rw [edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub]
    rw [← hj_prev, hej]; exact eq_add_of_sub_eq' htj
  have hCj1_ej : C ⟨j.val + 1, by omega⟩ ∈
      segment ℝ (Q ⟨j.val - 1, by omega⟩) (Q ⟨j.val, by omega⟩) := by
    have hjj : j.val ≤ (⟨j.val, by omega⟩ : Fin m).val := by change j.val ≤ j.val; omega
    rw [hQj, hQ_mid2 ⟨j.val, by omega⟩ hjj]
    refine mem_segment_of_sub_smul hsj_pos ?_
    have hej1 : C ⟨j.val + 2, by omega⟩ - C (finRotate n j) = C.edgeVec (finRotate n j) := by
      rw [hj_next, edgeVec_def, hj1_rot, vsub_eq_sub]
    rw [← hj_next, hej1]; exact eq_sub_of_add_eq' (by rw [← hsj]; abel)
  have hC0_elast : C ⟨0, by omega⟩ ∈ segment ℝ (Q ⟨m - 1, by omega⟩) (Q ⟨0, by omega⟩) := by
    rw [hQ_mid2 ⟨m - 1, by omega⟩ (by dsimp; omega), hQ0]
    rw [show (⟨m - 1 + 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by
      ext; change m - 1 + 2 = n - 1; omega]
    refine mem_segment_of_add_one_add_smul ht0_pos ?_
    have he0 : C ⟨0, by omega⟩ - C ((finRotate n).symm ⟨0, by omega⟩) =
        C.edgeVec ((finRotate n).symm ⟨0, by omega⟩) := by
      rw [edgeVec_def, Equiv.apply_symm_apply, vsub_eq_sub]
    rw [← h0_prev, he0]; exact eq_add_of_sub_eq' ht0
  have hQ_circ : IsCircumscribedAbout o Q C := by
    refine ⟨hQ_conv, fun k ↦ ?_⟩
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]
      exact mem_boundary_of_mem_segment Q ⟨m - 1, by omega⟩ (by
        have hr : finRotate m ⟨m - 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; rw [Fin.coe_finRotate_eq_ite]; simp [show m - 1 + 1 = m by omega]
        rwa [hr])
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
        exact mem_boundary_of_mem_segment Q ⟨0, by omega⟩ (by
          have hr : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
            ext; rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
          rwa [hr])
      · by_cases hkj : k.val = j.val
        · rw [show k = j from Fin.ext hkj]
          exact mem_boundary_of_mem_segment Q ⟨j.val - 2, by omega⟩ (by
            have hr : finRotate m ⟨j.val - 2, by omega⟩ = ⟨j.val - 1, by omega⟩ := by
              ext; rw [Fin.coe_finRotate_of_add_one_lt (by change j.val - 2 + 1 < m; omega)]
              dsimp; omega
            rwa [hr])
        · by_cases hkj1 : k.val = j.val + 1
          · rw [show k = ⟨j.val + 1, by omega⟩ from Fin.ext hkj1]
            exact mem_boundary_of_mem_segment Q ⟨j.val - 1, by omega⟩ (by
              have hr : finRotate m ⟨j.val - 1, by omega⟩ = ⟨j.val, by omega⟩ := by
                ext; rw [Fin.coe_finRotate_of_add_one_lt (by change j.val - 1 + 1 < m; omega)]
                dsimp; omega
              rwa [hr])
          · by_cases hk_lt : k.val < j.val
            · let k' : Fin m := ⟨k.val - 1, by omega⟩
              have hk'1 : 1 ≤ k'.val := by change 1 ≤ k.val - 1; omega
              have hk'2 : k'.val < j.val - 1 := by change k.val - 1 < j.val - 1; omega
              have hCk : C k = Q k' := by
                rw [hQ_mid1 k' hk'1 hk'2]; congr 1; ext; change k.val = k.val - 1 + 1; omega
              rw [hCk]; exact Q.apply_mem_boundary ℝ k'
            · let k' : Fin m := ⟨k.val - 2, by omega⟩
              have hk' : j.val ≤ k'.val := by change j.val ≤ k.val - 2; omega
              have hCk : C k = Q k' := by
                rw [hQ_mid2 k' hk']; congr 1; ext; change k.val = k.val - 2 + 2; omega
              rw [hCk]; exact Q.apply_mem_boundary ℝ k'
  refine ⟨m, Q, hQ_circ, le_antisymm (hQ_circ.diam_hull_le_diam_starHull hC hAng) ?_⟩
  rw [← hdiam]
  exact Metric.dist_le_diam_of_mem Q.isBounded_hull (hQ0 ▸ Q.apply_mem_hull ℝ ⟨0, by omega⟩)
    (hQj ▸ Q.apply_mem_hull ℝ ⟨j.val - 1, by omega⟩)

private lemma rotate_iter_starApex' {n : ℕ} (o : Orientation ℝ E (Fin 2)) :
    ∀ (m : ℕ) (C : Polygon E n) (i : Fin n),
      starApex o ((Polygon.rotate^[m]) C) i = starApex o C ((finRotate n)^[m] i)
  | 0, _, _ => rfl
  | m + 1, C, i => by
    rw [Function.iterate_succ_apply', starApex_rotate, rotate_iter_starApex' o m C,
      ← Function.iterate_succ_apply (finRotate n) m i]

private lemma rotate_iter_starHull' {n : ℕ} (o : Orientation ℝ E (Fin 2)) :
    ∀ (m : ℕ) (C : Polygon E n), starHull o ((Polygon.rotate^[m]) C) = starHull o C
  | 0, _ => rfl
  | m + 1, C => by
    rw [Function.iterate_succ_apply', starHull_rotate, rotate_iter_starHull' o m C]

private lemma rotate_iter_isStrictlyPosConvex' {o : Orientation ℝ E (Fin 2)} {n : ℕ} :
    ∀ (m : ℕ) {C : Polygon E n}, C.IsStrictlyPosConvex o →
      ((Polygon.rotate^[m]) C).IsStrictlyPosConvex o
  | 0, _, h => h
  | m + 1, C, h => by
    rw [Function.iterate_succ_apply']
    exact (isStrictlyPosConvex_rotate_iff o ((Polygon.rotate^[m]) C)).mpr
      (rotate_iter_isStrictlyPosConvex' m h)

omit [Fact (finrank ℝ E = 2)] in
private lemma rotate_iter_hasConsecAngleSumGtPi' {n : ℕ} :
    ∀ (m : ℕ) {C : Polygon E n}, HasConsecAngleSumGtPi C →
      HasConsecAngleSumGtPi ((Polygon.rotate^[m]) C)
  | 0, _, h => h
  | m + 1, C, h => by
    rw [Function.iterate_succ_apply']
    exact (hasConsecAngleSumGtPi_rotate_iff ((Polygon.rotate^[m]) C)).mpr
      (rotate_iter_hasConsecAngleSumGtPi' m h)

private lemma finRotate_iterate_add {n : ℕ} [NeZero n] :
    ∀ (m : ℕ) (k : Fin n), (finRotate n)^[m] k = k + ⟨m % n, Nat.mod_lt m (NeZero.pos n)⟩
  | 0, k => by simp
  | m + 1, k => by
    rw [Function.iterate_succ_apply', finRotate_iterate_add m k, finRotate_apply]
    ext; simp [Fin.val_add, Nat.add_mod, add_assoc]

/-- If `i` and `j` are non-consecutive indices (`j ≠ i`, `j ≠ finRotate n i`,
`i ≠ finRotate n j`), then there exists a convex polygon `Q` circumscribed about `C` whose
convex hull has diameter `Metric.diam (starHull o C)`, provided `(starApex o C i, starApex o C j)`
attains `Metric.diam (starHull o C)` (Subsection `` of the paper). -/
theorem exists_circumscribed_diam_eq_diam_starHull_of_nonconsec {o : Orientation ℝ E (Fin 2)}
    {n : ℕ} {C : Polygon E n} (hC : C.IsStrictlyPosConvex o) (hAng : HasConsecAngleSumGtPi C)
    {i j : Fin n} (hij : j ≠ i) (hji : j ≠ finRotate n i) (hij' : i ≠ finRotate n j)
    (hdiam : dist (starApex o C i) (starApex o C j) = Metric.diam (starHull o C)) :
    ∃ (m : ℕ) (Q : Polygon E m),
      IsCircumscribedAbout o Q C ∧ Metric.diam (Q.hull ℝ) = Metric.diam (starHull o C) := by
  have hn5 : 5 ≤ n := five_le_of_hasConsecAngleSumGtPi hC hAng
  have : NeZero n := ⟨by omega⟩
  let C' := (Polygon.rotate^[i.val]) C
  have hC' : C'.IsStrictlyPosConvex o := rotate_iter_isStrictlyPosConvex' i.val hC
  have hAng' : HasConsecAngleSumGtPi C' := rotate_iter_hasConsecAngleSumGtPi' i.val hAng
  have hstar' : starHull o C' = starHull o C := rotate_iter_starHull' o i.val C
  have hrot0 : (finRotate n)^[i.val] 0 = i := by
    rw [finRotate_iterate_add, zero_add]; ext; simp [Nat.mod_eq_of_lt i.isLt]
  have hsurj : Function.Surjective ((finRotate n)^[i.val]) :=
    (finRotate n).surjective.iterate i.val
  obtain ⟨j', hj'⟩ := hsurj j
  have hdiam' : dist (starApex o C' 0) (starApex o C' j') = Metric.diam (starHull o C') := by
    rw [rotate_iter_starApex', rotate_iter_starApex', hrot0, hj', hstar', hdiam]
  have hj'0 : j' ≠ 0 := fun h ↦ hij (by rw [← hj', h, hrot0])
  have hj'1 : j' ≠ 1 := fun h ↦ hji <| by
    have h1 : finRotate n 0 = 1 := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by change (0 : ℕ) + 1 < n; omega)]
      simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have heq := congrArg ((finRotate n)^[i.val]) (h.trans h1.symm)
    rw [hj', ← Function.iterate_succ_apply (finRotate n),
      Function.iterate_succ_apply' (finRotate n), hrot0] at heq
    exact heq
  have hj'_last : j' ≠ ⟨n - 1, by omega⟩ := fun h ↦ hij' <| by
    have hr : finRotate n ⟨n - 1, by omega⟩ = 0 := by
      ext; rw [Fin.coe_finRotate_eq_ite]; split_ifs <;> simp at *; omega
    have heq := congrArg ((finRotate n)^[i.val]) (congrArg (finRotate n) h)
    rw [hr, hrot0, ← Function.iterate_succ_apply (finRotate n),
      Function.iterate_succ_apply' (finRotate n), hj'] at heq
    exact heq.symm
  have hj'_ge2 : 2 ≤ j'.val := by
    have h0v : j'.val ≠ 0 := fun hv ↦ hj'0 (Fin.ext hv)
    have h1v : j'.val ≠ 1 := fun hv ↦ hj'1 (Fin.ext (hv.trans (Nat.mod_eq_of_lt (by omega)).symm))
    omega
  have hj'_le : j'.val ≤ n - 2 := by
    have hnv : j'.val ≠ n - 1 := fun hv ↦ hj'_last (Fin.ext hv)
    omega
  have hcirc_iter : ∀ {m : ℕ} {Q : Polygon E m} (k : ℕ) (D : Polygon E n),
      IsCircumscribedAbout o Q ((Polygon.rotate^[k]) D) ↔ IsCircumscribedAbout o Q D := by
    intro m Q k
    induction k with
    | zero => intro D; rfl
    | succ k ihk =>
      intro D
      rw [Function.iterate_succ_apply', isCircumscribedAbout_rotate_right_iff, ihk]
  by_cases hj'2 : j'.val = 2
  · have hj'eq : j' = ⟨2, by omega⟩ := Fin.ext hj'2
    rw [hj'eq] at hdiam'
    obtain ⟨m, Q, hQ, hQd⟩ := exists_circumscribed_diam_eq_two_step hC' hAng' hdiam'
    exact ⟨m, Q, (hcirc_iter i.val C).mp hQ, hstar' ▸ hQd⟩
  · by_cases hj'_n2 : j'.val = n - 2
    · let C'' := (Polygon.rotate^[j'.val]) C'
      have hC'' : C''.IsStrictlyPosConvex o := rotate_iter_isStrictlyPosConvex' j'.val hC'
      have hAng'' : HasConsecAngleSumGtPi C'' := rotate_iter_hasConsecAngleSumGtPi' j'.val hAng'
      have hstar'' : starHull o C'' = starHull o C' := rotate_iter_starHull' o j'.val C'
      have hrot_j : (finRotate n)^[j'.val] ⟨0, by omega⟩ = j' := by
        rw [finRotate_iterate_add, show (⟨0, by omega⟩ : Fin n) = 0 from rfl, zero_add]
        ext; simp [Nat.mod_eq_of_lt j'.isLt]
      have hrot_2 : (finRotate n)^[j'.val] ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
        rw [finRotate_iterate_add]; ext; simp only [Fin.val_add]
        rw [Nat.mod_eq_of_lt j'.isLt, hj'_n2]
        have : 2 + (n - 2) = n := by omega
        rw [this, Nat.mod_self]
      have hdiam'' : dist (starApex o C'' ⟨0, by omega⟩) (starApex o C'' ⟨2, by omega⟩) =
          Metric.diam (starHull o C'') := by
        have hs1 : starApex o C'' ⟨0, by omega⟩ = starApex o C' j' := by
          rw [rotate_iter_starApex', hrot_j]
        have hs2 : starApex o C'' ⟨2, by omega⟩ = starApex o C' ⟨0, by omega⟩ := by
          rw [rotate_iter_starApex', hrot_2]
        rw [hs1, hs2, hstar'', dist_comm]
        exact hdiam'
      obtain ⟨m, Q, hQ, hQd⟩ := exists_circumscribed_diam_eq_two_step hC'' hAng'' hdiam''
      exact ⟨m, Q, (hcirc_iter i.val C).mp ((hcirc_iter j'.val C').mp hQ),
        hstar' ▸ hstar'' ▸ hQd⟩
    · obtain ⟨m, Q, hQ, hQd⟩ :=
        exists_circumscribed_diam_eq_far hC' hAng' (by omega) (by omega) hdiam'
      exact ⟨m, Q, (hcirc_iter i.val C).mp hQ, hstar' ▸ hQd⟩

end MaxDiameter

end Papers.arxiv_2101_03061
