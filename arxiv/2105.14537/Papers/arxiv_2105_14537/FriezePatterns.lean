module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.FareyTriangulation
public import Papers.arxiv_2105_14537.IdealExtrema

import Mathlib.Tactic

/-!
# Triangulated Polygons, Frieze Patterns, Bipartite Graphs, and Frieze Indices

Formalization of Remark 5.5 (`fib.tex:1296–1320`) and Remark 5.11
with (5.12)--(5.13) (`fib.tex:1418–1451`) of Section 5 of Shai Haran,
*Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- Remark 5.5: `IdealSet.triangulatedPolygon`,
  `IdealSet.volume_real_triangulatedPolygon`, `IdealSet.friezePattern`,
  `IdealSet.mem_maxSet_iff_friezePattern_eq_one`, `IdealSet.eq_of_friezePattern_eq`,
  `IdealSet.vertexFinset`, `IdealSet.bipartiteEdges`,
  `IdealSet.card_bipartiteEdges_filter_fst_eq_friezePattern`,
  `IdealSet.card_bipartiteEdges_filter_snd_eq_three`, `IdealSet.sum_friezePattern`.
- Remark 5.11: `IdealSet.friezeNegIndex`, `IdealSet.friezePosIndex`,
  `IdealSet.vertex_pred_eq_negFinElem`, `IdealSet.vertex_succ_eq_posFinElem`,
  `IdealSet.mem_maxSet_iff_friezeIndex_eq_zero`, `IdealSet.mem_Phi_iff_friezeIndex_pos`,
  `IdealSet.friezePattern_eq_add_friezeIndices`.
- Equations (5.12)--(5.13): `IdealSet.exists_negFin_chain`, `IdealSet.exists_posFin_chain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Part 1: Triangulated Polygons and Area -/

private def triLinearMap (u w : FareyVertex) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prod ((u.x : ℝ) • LinearMap.fst ℝ ℝ ℝ + (w.x : ℝ) • LinearMap.snd ℝ ℝ ℝ)
    ((u.y : ℝ) • LinearMap.fst ℝ ℝ ℝ + (w.y : ℝ) • LinearMap.snd ℝ ℝ ℝ)

private lemma triLinearMap_apply (u w : FareyVertex) (t : ℝ × ℝ) :
    triLinearMap u w t = (t.1 * u.x + t.2 * w.x, t.1 * u.y + t.2 * w.y) := by
  simp [triLinearMap, mul_comm]

private lemma det_triLinearMap (u w : FareyVertex) :
    LinearMap.det (triLinearMap u w) = (u.det w : ℝ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triLinearMap_apply, FareyVertex.det_def]; ring

private def unitTriSet : Set (ℝ × ℝ) :=
  {t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 | 1 ≤ t.1 + t.2}

private noncomputable def triCLE {u w : FareyVertex} (h : IsFareyEdge u w) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ((triLinearMap u w).equivOfDetNeZero (by
    rw [det_triLinearMap, (isFareyEdge_def u w).mp h]; norm_num)).toContinuousLinearEquiv

private lemma volume_affine_line_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    MeasureTheory.volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    rw [show {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {c / a} ×ˢ Set.univ from by
        ext ⟨x, y⟩; simp [hb, eq_div_iff ha, mul_comm],
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_singleton, zero_mul]
  · have hm : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
      (isClosed_eq ((continuous_const.mul continuous_fst).add
        (continuous_const.mul continuous_snd)) continuous_const).measurableSet
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply hm]
    simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = {(c - a * x) / b} from
      fun x ↦ by ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        eq_div_iff hb]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]

private lemma volume_sdiff_interior_triangle (v : PosRatPair) :
    MeasureTheory.volume (v.triangle \ interior v.triangle) = 0 := by
  let e := triCLE v.isFareyEdge_lower_upper
  have he_app : ∀ t : ℝ × ℝ, e.toHomeomorph t =
      (t.1 * v.lowerVertex.x + t.2 * v.upperVertex.x,
        t.1 * v.lowerVertex.y + t.2 * v.upperVertex.y) := fun t ↦ by
    simp [e, triCLE, LinearMap.equivOfDetNeZero, triLinearMap_apply]
  have hv : v.triangle = e.toHomeomorph '' unitTriSet := by
    rw [PosRatPair.triangle_def]; ext p
    simp only [fareyEdgeTriangle_def, unitTriSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    exact ⟨fun ⟨t₁, ht₁, t₂, ht₂, hsum, h⟩ ↦
        ⟨(t₁, t₂), ⟨⟨ht₁, ht₂⟩, hsum⟩, (he_app _).trans h.symm⟩,
      fun ⟨⟨t₁, t₂⟩, ⟨⟨ht₁, ht₂⟩, hsum⟩, h⟩ ↦ ⟨t₁, ht₁, t₂, ht₂, hsum, h.symm.trans (he_app _)⟩⟩
  have hi : interior v.triangle = e.toHomeomorph '' interior unitTriSet := by
    rw [hv, ← Homeomorph.image_interior]
  let U : Set (ℝ × ℝ) := {t | 0 < t.1 ∧ t.1 < 1 ∧ 0 < t.2 ∧ t.2 < 1 ∧ 1 < t.1 + t.2}
  have hU_sub : U ⊆ interior unitTriSet := interior_maximal
    (fun t ht ↦ ⟨⟨⟨ht.1.le, ht.2.1.le⟩, ⟨ht.2.2.1.le, ht.2.2.2.1.le⟩⟩, ht.2.2.2.2.le⟩)
    ((isOpen_lt continuous_const continuous_fst).inter <|
      (isOpen_lt continuous_fst continuous_const).inter <|
      (isOpen_lt continuous_const continuous_snd).inter <|
      (isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))
  let u := v.lowerVertex; let w := v.upperVertex
  have hdetR : (u.x : ℝ) * w.y - u.y * w.x = 1 := by
    exact_mod_cast isFareyEdge_iff.mp v.isFareyEdge_lower_upper
  have hsub : v.triangle \ interior v.triangle ⊆
      {p : ℝ × ℝ | (w.y : ℝ) * p.1 + (-(w.x : ℝ)) * p.2 = 0} ∪
      {p : ℝ × ℝ | (w.y : ℝ) * p.1 + (-(w.x : ℝ)) * p.2 = 1} ∪
      {p : ℝ × ℝ | (-(u.y : ℝ)) * p.1 + (u.x : ℝ) * p.2 = 0} ∪
      {p : ℝ × ℝ | (-(u.y : ℝ)) * p.1 + (u.x : ℝ) * p.2 = 1} ∪
      {p : ℝ × ℝ | ((w.y : ℝ) - u.y) * p.1 + ((u.x : ℝ) - w.x) * p.2 = 1} := by
    rintro p ⟨hpv, hpi⟩
    rw [hv] at hpv; rcases hpv with ⟨t, ⟨⟨⟨h01, h11⟩, ⟨h02, h12⟩⟩, hsum⟩, rfl⟩
    have ht1 : (w.y : ℝ) * (e.toHomeomorph t).1 + (-(w.x : ℝ)) * (e.toHomeomorph t).2 = t.1 := by
      rw [he_app t]; dsimp; linear_combination t.1 * hdetR
    have ht2 : (-(u.y : ℝ)) * (e.toHomeomorph t).1 + (u.x : ℝ) * (e.toHomeomorph t).2 = t.2 := by
      rw [he_app t]; dsimp; linear_combination t.2 * hdetR
    have htsum : ((w.y : ℝ) - u.y) * (e.toHomeomorph t).1 +
        ((u.x : ℝ) - w.x) * (e.toHomeomorph t).2 = t.1 + t.2 := by linarith
    by_contra hnone
    simp only [Set.mem_union, Set.mem_ofPred_eq, ht1, ht2, htsum, not_or] at hnone
    rcases hnone with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact hpi (hi ▸ ⟨t, hU_sub ⟨lt_of_le_of_ne h01 (Ne.symm h1), lt_of_le_of_ne h11 h2,
      lt_of_le_of_ne h02 (Ne.symm h3), lt_of_le_of_ne h12 h4,
      lt_of_le_of_ne hsum (Ne.symm h5)⟩, rfl⟩)
  have hne : ∀ (a b : ℝ), (a = 0 → b = 0 → False) → a ≠ 0 ∨ b ≠ 0 := fun a b h ↦ by
    by_cases ha : a = 0 <;> [exact Or.inr (fun hb ↦ h ha hb); exact Or.inl ha]
  have h1 := hne (w.y : ℝ) (-(w.x : ℝ)) fun ha hb ↦ by
    rw [ha, neg_eq_zero.mp hb] at hdetR; norm_num at hdetR
  have h2 := hne (-(u.y : ℝ)) (u.x : ℝ) fun ha hb ↦ by
    rw [neg_eq_zero.mp ha, hb] at hdetR; norm_num at hdetR
  have h3 := hne ((w.y : ℝ) - u.y) ((u.x : ℝ) - w.x) fun ha hb ↦ by
    rw [sub_eq_zero.mp ha, sub_eq_zero.mp hb] at hdetR; linarith
  exact MeasureTheory.measure_mono_null hsub <| MeasureTheory.measure_union_null
    (MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null (volume_affine_line_eq_zero h1)
        (volume_affine_line_eq_zero h1)) (volume_affine_line_eq_zero h2))
      (volume_affine_line_eq_zero h2)) (volume_affine_line_eq_zero h3)

private lemma volume_eq_of_subset_null_sdiff {A B : Set (ℝ × ℝ)} (hsub : A ⊆ B)
    (hnull : MeasureTheory.volume (B \ A) = 0) : MeasureTheory.volume B = MeasureTheory.volume A :=
  le_antisymm ((MeasureTheory.measure_mono fun x h ↦ by
    by_cases hA : x ∈ A <;> simp [hA, h]).trans
    ((MeasureTheory.measure_union_le A (B \ A)).trans (by rw [hnull, add_zero])))
    (MeasureTheory.measure_mono hsub)

/-- The triangulated polygon $\Delta(c) = \bigcup_{v \in c} \Delta_v \subseteq \mathbb{R}^2$
associated to a $\lideal$-set $c \in \mathcal{C}$ (Remark 5.5). -/
@[expose]
noncomputable def triangulatedPolygon (c : IdealSet) : Set (ℝ × ℝ) := ⋃ v ∈ c.carrier, v.triangle

lemma triangulatedPolygon_def (c : IdealSet) :
    c.triangulatedPolygon = ⋃ v ∈ c.carrier, v.triangle := rfl

@[simp, grind =] lemma mem_triangulatedPolygon {c : IdealSet} {p : ℝ × ℝ} :
    p ∈ c.triangulatedPolygon ↔ ∃ v ∈ c, p ∈ v.triangle := by simp [triangulatedPolygon_def]

@[simp, grind =] lemma triangulatedPolygon_empty : empty.triangulatedPolygon = ∅ := by ext p; simp

/-- The Lebesgue area of the triangulated polygon $\Delta(c)$ equals $\frac{1}{2} \# c$
(Remark 5.5). -/
theorem volume_real_triangulatedPolygon (c : IdealSet) :
    MeasureTheory.volume.real c.triangulatedPolygon = (c.card : ℝ) / 2 := by
  let I : Set (ℝ × ℝ) := ⋃ v ∈ c.carrier, interior v.triangle
  have hvol_eq : MeasureTheory.volume c.triangulatedPolygon = MeasureTheory.volume I :=
    volume_eq_of_subset_null_sdiff (Set.iUnion₂_mono fun _ _ ↦ interior_subset) <|
      MeasureTheory.measure_mono_null (fun p ⟨hp, hpI⟩ ↦ by
          rcases mem_triangulatedPolygon.mp hp with ⟨v, hv, hpv⟩
          exact Set.mem_iUnion₂.mpr ⟨v, hv, hpv, fun hpi ↦ hpI (Set.mem_iUnion₂.mpr ⟨v, hv, hpi⟩)⟩)
        ((MeasureTheory.measure_biUnion_null_iff c.carrier.countable_toSet).mpr
          fun v _ ↦ volume_sdiff_interior_triangle v)
  have hvolI : MeasureTheory.volume I =
      ∑ v ∈ c.carrier, MeasureTheory.volume (interior v.triangle) :=
    MeasureTheory.measure_biUnion_finset (pairwise_disjoint_interior_triangle.set_pairwise _)
      fun _ _ ↦ isOpen_interior.measurableSet
  have hvol_v : ∀ v : PosRatPair,
      MeasureTheory.volume (interior v.triangle) = ENNReal.ofReal (1 / 2) := fun v ↦ by
    have hreal : MeasureTheory.volume.real v.triangle = 1 / 2 :=
      v.isFareyEdge_lower_upper.volume_real_fareyEdgeTriangle
    have hne_top : MeasureTheory.volume v.triangle ≠ ⊤ := fun htop ↦ by
      rw [MeasureTheory.measureReal_def, htop, ENNReal.toReal_top] at hreal; norm_num at hreal
    rw [(volume_eq_of_subset_null_sdiff interior_subset
      (volume_sdiff_interior_triangle v)).symm, ← hreal, MeasureTheory.measureReal_def,
      ENNReal.ofReal_toReal hne_top]
  rw [MeasureTheory.measureReal_def, hvol_eq, hvolI, Finset.sum_congr rfl fun v _ ↦ hvol_v v,
    Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num), ← card_def]
  ring

/-! ### Part 2: Frieze Patterns, Uniqueness, and Bipartite Graphs -/

/-- Lattice characterization of `FareyVertex` membership in `v.triangle`:
$u \in \Delta_v \iff u = v_- \lor u = v \lor u = v_+$. -/
lemma toRealProd_mem_triangle_iff (u : FareyVertex) (v : PosRatPair) :
    u.toRealProd ∈ v.triangle ↔
      u = v.lowerVertex ∨ u = (v : FareyVertex) ∨ u = v.upperVertex := by
  have hnat := Set.ext_iff.mp v.isFareyEdge_lower_upper.nat_mem_fareyEdgeTriangle_eq (u.x, u.y)
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    PosRatPair.mediant_isFareyEdge_lower_upper] at hnat
  rw [PosRatPair.triangle_def, FareyVertex.toRealProd_def, hnat]; simp [FareyVertex.ext_iff]

/-- Positive-fin characterization via lower Farey neighbor: $v \in f_w^+ \iff v_- = w$. -/
lemma mem_posFin_iff_lowerVertex_eq {v w : PosRatPair} :
    v ∈ w.posFin ↔ v.lowerVertex = (w : FareyVertex) := by
  constructor
  · rw [PosRatPair.posFin_def]; rintro ⟨k, rfl⟩
    rw [PosRatPair.lowerVertex_def, PosRatPair.posFinAt_eq_sl2Nat, sl2NatEquivPosRatPair_apply,
      PosRatPair.toSL2Nat_one_act, PosRatPair.zero_act_gMinus_pow, ← PosRatPair.lowerVertex_def,
      PosRatPair.lowerVertex_upperChild]
  · intro hlow
    have hv1 : v ≠ PosRatPair.one := fun h ↦
      PosRatPair.toVertex_ne_zero w (by rw [← hlow, h, PosRatPair.lowerVertex_one])
    have hfin : v ∈ w.finSet := by
      rw [← PosRatPair.offsprings_union_fatherPreimage_eq_finSet]
      cases hs : v.cfSignBool
      · exact Or.inl ⟨hv1, PosRatPair.toVertex_injective
          (by rw [PosRatPair.toVertex_mother_of_ne_one hv1, hs]; exact hlow)⟩
      · exact Or.inr ⟨hv1, by rw [PosRatPair.father_def, hs]; simpa using hlow⟩
    rw [PosRatPair.finSet_def] at hfin
    refine hfin.elim id fun hn ↦ absurd (PosRatPair.toVertex_lt_toVertex.mp ?_)
      (PosRatPair.lt_of_mem_negFin hn).not_gt
    rw [← hlow]; simpa [PosRatPair.mediant_isFareyEdge_lower_upper] using
      v.isFareyEdge_lower_upper.lt_mediant

/-- Negative-fin characterization via upper Farey neighbor: $v \in f_w^- \iff v_+ = w$. -/
lemma mem_negFin_iff_upperVertex_eq {v w : PosRatPair} :
    v ∈ w.negFin ↔ v.upperVertex = (w : FareyVertex) := by
  constructor
  · rw [PosRatPair.negFin_def]; rintro ⟨k, rfl⟩
    rw [PosRatPair.upperVertex_def, PosRatPair.negFinAt_eq_sl2Nat, sl2NatEquivPosRatPair_apply,
      PosRatPair.toSL2Nat_one_act, PosRatPair.infty_act_gPlus_pow, ← PosRatPair.upperVertex_def,
      PosRatPair.upperVertex_lowerChild]
  · intro hup
    have hv1 : v ≠ PosRatPair.one := fun h ↦
      PosRatPair.toVertex_ne_infty w (by rw [← hup, h, PosRatPair.upperVertex_one])
    have hfin : v ∈ w.finSet := by
      rw [← PosRatPair.offsprings_union_fatherPreimage_eq_finSet]
      cases hs : v.cfSignBool
      · exact Or.inr ⟨hv1, by rw [PosRatPair.father_def, hs]; simpa using hup⟩
      · exact Or.inl ⟨hv1, PosRatPair.toVertex_injective
          (by rw [PosRatPair.toVertex_mother_of_ne_one hv1, hs]; exact hup)⟩
    rw [PosRatPair.finSet_def] at hfin
    refine hfin.elim (fun hp ↦ absurd (PosRatPair.toVertex_lt_toVertex.mp ?_)
      (PosRatPair.lt_of_mem_posFin hp).not_gt) id
    rw [← hup]; simpa [PosRatPair.mediant_isFareyEdge_lower_upper] using
      v.isFareyEdge_lower_upper.mediant_lt

/-- The frieze pattern entry $f(c)_j = \# \{v \in c \mid c_j \in \Delta_v\}$ associated to
$c \in \mathcal{C}_m$ and boundary index $j \in \mathrm{Fin}(m + 1)$ (Remark 5.5). -/
@[expose] noncomputable def friezePattern (c : IdealSet) (j : Fin (c.m + 1)) : ℕ := by
  classical
  exact (c.carrier.filter fun v ↦ (c.vertex j).toRealProd ∈ v.triangle).card

lemma friezePattern_eq_card_filter (c : IdealSet) (j : Fin (c.m + 1)) :
    c.friezePattern j = (c.carrier.filter fun v : PosRatPair ↦ c.vertex j = v.lowerVertex ∨
      c.vertex j = (v : FareyVertex) ∨ c.vertex j = v.upperVertex).card := by
  rw [friezePattern]
  exact congrArg Finset.card (Finset.ext fun v ↦ by simp [toRealProd_mem_triangle_iff])

lemma friezePattern_eq_ncard (c : IdealSet) (j : Fin (c.m + 1)) :
    c.friezePattern j =
      {v ∈ (c.carrier : Set PosRatPair) | (c.vertex j).toRealProd ∈ v.triangle}.ncard := by
  classical
  rw [friezePattern, ← Set.ncard_coe_finset]; congr 1; ext v; simp

@[simp, grind =] lemma friezePattern_empty (j : Fin (empty.m + 1)) : empty.friezePattern j = 0 := by
  rw [friezePattern_eq_card_filter]; simp

private lemma negFinAt_succ (v : PosRatPair) (k : ℕ) :
    v.negFinAt (k + 1) = (v.negFinAt k).upperChild := by
  apply sl2NatEquivPosRatPair.symm.injective
  change (v.negFinAt (k + 1)).toSL2Nat = (v.negFinAt k).upperChild.toSL2Nat
  rw [PosRatPair.toSL2Nat_upperChild, PosRatPair.negFinAt_eq_sl2Nat,
    PosRatPair.negFinAt_eq_sl2Nat, sl2NatEquivPosRatPair_apply, sl2NatEquivPosRatPair_apply,
    PosRatPair.toSL2Nat_one_act, PosRatPair.toSL2Nat_one_act, pow_succ', mul_assoc]

private lemma posFinAt_succ (v : PosRatPair) (k : ℕ) :
    v.posFinAt (k + 1) = (v.posFinAt k).lowerChild := by
  apply sl2NatEquivPosRatPair.symm.injective
  change (v.posFinAt (k + 1)).toSL2Nat = (v.posFinAt k).lowerChild.toSL2Nat
  rw [PosRatPair.toSL2Nat_lowerChild, PosRatPair.posFinAt_eq_sl2Nat,
    PosRatPair.posFinAt_eq_sl2Nat, sl2NatEquivPosRatPair_apply, sl2NatEquivPosRatPair_apply,
    PosRatPair.toSL2Nat_one_act, PosRatPair.toSL2Nat_one_act, pow_succ', mul_assoc]

private lemma treeLE_negFinAt_of_le (v : PosRatPair) {a b : ℕ} (hab : a ≤ b) :
    (v.negFinAt a).TreeLE (v.negFinAt b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact PosRatPair.treeLE_refl _
  | succ d ih =>
    rw [← add_assoc, negFinAt_succ]
    exact PosRatPair.treeLE_trans ih ((PosRatPair.treeLE_def _ _).mpr
      ⟨1, PosRatPair.mother_upperChild _⟩)

private lemma treeLE_posFinAt_of_le (v : PosRatPair) {a b : ℕ} (hab : a ≤ b) :
    (v.posFinAt a).TreeLE (v.posFinAt b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact PosRatPair.treeLE_refl _
  | succ d ih =>
    rw [← add_assoc, posFinAt_succ]
    exact PosRatPair.treeLE_trans ih ((PosRatPair.treeLE_def _ _).mpr
      ⟨1, PosRatPair.mother_lowerChild _⟩)

/-- Maximal-leaf characterization via the frieze pattern (Remark 5.5): for
$c_j = v \in c$, $v \in c^{\max} \iff f(c)_j = 1$. -/
theorem mem_maxSet_iff_friezePattern_eq_one (c : IdealSet) {j : Fin (c.m + 1)}
    {v : PosRatPair} (hv : v ∈ c) (hj : c.vertex j = (v : FareyVertex)) :
    v ∈ c.maxSet ↔ c.friezePattern j = 1 := by
  rw [friezePattern_eq_card_filter, mem_maxSet]
  let S := c.carrier.filter fun w : PosRatPair ↦
    c.vertex j = w.lowerVertex ∨ c.vertex j = (w : FareyVertex) ∨ c.vertex j = w.upperVertex
  have hmemS : ∀ w : PosRatPair, w ∈ S ↔ w ∈ c ∧ (w ∈ v.posFin ∨ w = v ∨ w ∈ v.negFin) :=
    fun w ↦ by
      simp only [S, Finset.mem_filter, mem_carrier, hj]
      rw [eq_comm (a := (v : FareyVertex)) (b := w.lowerVertex),
        eq_comm (a := (v : FareyVertex)) (b := (w : FareyVertex)), PosRatPair.toVertex_inj,
        eq_comm (a := (v : FareyVertex)) (b := w.upperVertex),
        ← mem_posFin_iff_lowerVertex_eq, ← mem_negFin_iff_upperVertex_eq]
  constructor
  · rintro ⟨_, hup, hlo⟩
    have hsingle : S = {v} := by
      ext w; rw [hmemS, Finset.mem_singleton]
      refine ⟨fun ⟨hw, h⟩ ↦ ?_, fun h ↦ h.symm ▸ ⟨hv, Or.inr (Or.inl rfl)⟩⟩
      rcases h with hp | rfl | hn
      · rw [PosRatPair.posFin_def] at hp; rcases hp with ⟨k, rfl⟩
        exact absurd (c.closed_tree hw (by simpa using treeLE_posFinAt_of_le v (Nat.zero_le k)))
          hup
      · rfl
      · rw [PosRatPair.negFin_def] at hn; rcases hn with ⟨k, rfl⟩
        exact absurd (c.closed_tree hw (by simpa using treeLE_negFinAt_of_le v (Nat.zero_le k)))
          hlo
    change S.card = 1; rw [hsingle, Finset.card_singleton]
  · intro hcard
    have hcard2 : ∀ {w : PosRatPair}, w ≠ v → w ∈ S → False := fun {w} hne hwS ↦ by
      have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨(hmemS v).mpr ⟨hv, Or.inr (Or.inl rfl)⟩, Finset.singleton_subset_iff.mpr hwS⟩)
      rw [Finset.card_pair hne.symm, hcard] at hle; omega
    exact ⟨hv, fun hup ↦ hcard2 v.lt_upperChild.ne' ((hmemS _).mpr ⟨hup, Or.inl
        (mem_posFin_iff_lowerVertex_eq.mpr v.lowerVertex_upperChild)⟩),
      fun hlo ↦ hcard2 v.lowerChild_lt.ne ((hmemS _).mpr ⟨hlo, Or.inr (Or.inr
        (mem_negFin_iff_upperVertex_eq.mpr v.upperVertex_lowerChild))⟩)⟩

private lemma interior_bounds_of_vertex_eq {c : IdealSet} {i : Fin (c.m + 1)}
    {v : PosRatPair} (hi : c.vertex i = (v : FareyVertex)) : 0 < i.1 ∧ i.1 < c.m := by
  refine ⟨?_, ?_⟩
  · by_contra h0; have : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [this, c.vertex_zero] at hi; exact PosRatPair.toVertex_ne_zero v hi.symm
  · by_contra hm; have : i = Fin.last c.m := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [this, c.vertex_last] at hi; exact PosRatPair.toVertex_ne_infty v hi.symm

private lemma eraseMax_vertex_eq {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet)
    {j : Fin (c.m + 1)} (hj : c.vertex j = (v : FareyVertex)) (k : Fin ((c.eraseMax hv).m + 1)) :
    (c.eraseMax hv).vertex k = c.vertex ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
      have := Nat.lt_of_lt_of_eq k.2 (by rw [m_eraseMax])
      have := c.one_le_m; split_ifs <;> omega⟩ := by
  let c' := c.eraseMax hv
  have hm_pos : 1 ≤ c.card := Finset.card_pos.mpr ⟨v, maxSet_subset c hv⟩
  have hm_eq : c'.m + 1 = c.m := by rw [m_eraseMax, m_def, ← card_def]; omega
  let f : Fin (c'.m + 1) → Fin (c.m + 1) := fun r ↦ ⟨if r.1 < j.1 then r.1 else r.1 + 1, by
    have := r.2; split_ifs <;> omega⟩
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp [f]; simp only [Fin.lt_def]; split_ifs <;> omega
  have hf_ne : ∀ r, f r ≠ j := fun r hr ↦ by
    have := congrArg Fin.val hr; dsimp [f] at this; split_ifs at this <;> omega
  have hlist_eq : c'.vertexList = List.ofFn fun r ↦ c.vertex (f r) := by
    apply List.SortedLT.eq_of_mem_iff c'.sortedLT_vertexList
    · rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
      intro a b _ _ hab; simp only [List.getElem_ofFn]; exact c.strictMono_vertex (hf_mono hab)
    intro u
    simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_nil_iff, or_false, mem_sortedList, c', mem_eraseMax, List.mem_ofFn]
    constructor
    · rintro (rfl | ⟨w, ⟨hne, hwc⟩, rfl⟩ | rfl)
      · exact ⟨⟨0, Nat.succ_pos _⟩, by simp [f, (interior_bounds_of_vertex_eq hj).1]⟩
      · obtain ⟨r, hr⟩ := c.mem_range_vertex_iff.mpr (Or.inr (Or.inr ⟨w, hwc, rfl⟩))
        have hrj : r ≠ j := fun h ↦ hne (PosRatPair.toVertex_injective (hr.symm.trans (h ▸ hj)))
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrj) with hlt | hgt
        · exact ⟨⟨r.1, by rw [hm_eq]; have := (interior_bounds_of_vertex_eq hj).2; omega⟩,
            by simp [f, hlt, hr]⟩
        · exact ⟨⟨r.1 - 1, by rw [hm_eq]; omega⟩, by
            have heq : (⟨r.1 - 1 + 1, by omega⟩ : Fin (c.m + 1)) = r := Fin.ext (by simp; omega)
            simp [f, show ¬ r.1 - 1 < j.1 by omega, heq, hr]⟩
      · exact ⟨Fin.last c'.m, by
          have hf_last : f (Fin.last c'.m) = Fin.last c.m := by
            have := (interior_bounds_of_vertex_eq hj).2
            exact Fin.ext (by simp [f, show ¬ c'.m < j.1 by omega, hm_eq])
          rw [hf_last, c.vertex_last]⟩
    · rintro ⟨r, rfl⟩
      have hne_v : c.vertex (f r) ≠ (v : FareyVertex) :=
        fun h ↦ hf_ne r (c.vertex_injective (h.trans hj.symm))
      rcases c.mem_range_vertex_iff.mp (Set.mem_range_self (f r)) with h0 | hi | ⟨w, hwc, hweq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inr hi)
      · exact Or.inr (Or.inl ⟨w, ⟨fun h ↦ hne_v (hweq ▸ h ▸ rfl), hwc⟩, hweq⟩)
  have hget := congrArg (fun l : List FareyVertex ↦ l[k.1]?) hlist_eq
  rw [List.getElem?_eq_getElem (by rw [length_vertexList]; exact k.2),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact k.2), Option.some.injEq,
    List.getElem_ofFn] at hget
  exact hget

private lemma eraseMax_adjacent_eq_lower_upper {c : IdealSet} {v : PosRatPair}
    (hv : v ∈ c.maxSet) {j : Fin (c.m + 1)} (hj : c.vertex j = (v : FareyVertex)) :
    c.vertex ⟨j.1 - 1, by omega⟩ = v.lowerVertex ∧
      c.vertex ⟨j.1 + 1, by have := (interior_bounds_of_vertex_eq hj).2; omega⟩ =
        v.upperVertex := by
  obtain ⟨hj0, hjm⟩ := interior_bounds_of_vertex_eq hj
  have hadj := (c.mem_maxSet_iff_adjacent_treeLT (maxSet_subset c hv) hj).mp hv
  constructor
  · let iL : Fin c.m := ⟨j.1 - 1, by omega⟩
    have hsuccL : c.vertex iL.succ = c.vertex j := congrArg c.vertex (Fin.ext (by simp [iL]; omega))
    rcases ((c.isFareyEdge_vertex iL).treeLT_dichotomy fun ⟨_, hi⟩ ↦
        PosRatPair.toVertex_ne_infty v (hj ▸ hsuccL ▸ hi)).1 with ⟨_, w', hw', hlo⟩ | ⟨hR, _⟩
    · exact (PosRatPair.toVertex_injective (hw'.symm.trans (hsuccL ▸ hj))) ▸ hlo
    · exact absurd (hsuccL ▸ hadj.2.2) (FareyVertex.treeLT_asymm hR)
  · rcases ((c.isFareyEdge_vertex ⟨j.1, hjm⟩).treeLT_dichotomy fun ⟨hz, _⟩ ↦
        PosRatPair.toVertex_ne_zero v (hj ▸ hz)).1 with ⟨hL, _⟩ | ⟨_, u', hu', hup⟩
    · exact absurd hadj.1.2 (FareyVertex.treeLT_asymm hL)
    · exact (PosRatPair.toVertex_injective (hu'.symm.trans hj)) ▸ hup

private lemma eraseMax_friezePattern_eq {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet)
    {j : Fin (c.m + 1)} (hj : c.vertex j = (v : FareyVertex)) (k : Fin ((c.eraseMax hv).m + 1)) :
    c.friezePattern ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
        have := Nat.lt_of_lt_of_eq k.2 (by rw [m_eraseMax])
        have := c.one_le_m; split_ifs <;> omega⟩ =
      (c.eraseMax hv).friezePattern k + if k.1 = j.1 - 1 ∨ k.1 = j.1 then 1 else 0 := by
  classical
  obtain ⟨hj0, hjm⟩ := interior_bounds_of_vertex_eq hj
  let c' := c.eraseMax hv
  let idx : Fin (c.m + 1) := ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
    have := Nat.lt_of_lt_of_eq k.2 (by rw [m_eraseMax]); have := c.one_le_m; split_ifs <;> omega⟩
  have hvk : c'.vertex k = c.vertex idx := eraseMax_vertex_eq hv hj k
  have hadj := eraseMax_adjacent_eq_lower_upper hv hj
  have hlow_eq : c'.vertex ⟨j.1 - 1, by rw [m_eraseMax]; omega⟩ = v.lowerVertex := by
    rw [eraseMax_vertex_eq hv hj]; simp [show j.1 - 1 < j.1 by omega, hadj.1]
  have hup_eq : c'.vertex ⟨j.1, by rw [m_eraseMax]; omega⟩ = v.upperVertex := by
    rw [eraseMax_vertex_eq hv hj]; simp [hadj.2]
  have hnot_v : c'.vertex k ≠ (v : FareyVertex) := fun heq ↦ by
    rcases c'.mem_range_vertex_iff.mp (Set.mem_range_self k) with h0 | hi | ⟨w, hw, hweq⟩
    · exact PosRatPair.toVertex_ne_zero v (heq.symm.trans h0)
    · exact PosRatPair.toVertex_ne_infty v (heq.symm.trans hi)
    · exact ((mem_eraseMax hv).mp hw).1 (PosRatPair.toVertex_injective (hweq.trans heq))
  have hmem_tri : (c'.vertex k).toRealProd ∈ v.triangle ↔ k.1 = j.1 - 1 ∨ k.1 = j.1 := by
    rw [toRealProd_mem_triangle_iff]
    refine ⟨fun h ↦ h.elim (fun hl ↦ Or.inl (congrArg Fin.val (c'.vertex_injective
      (hl.trans hlow_eq.symm)))) (fun h' ↦ h'.elim (fun hm ↦ absurd hm hnot_v)
        fun hu ↦ Or.inr (congrArg Fin.val (c'.vertex_injective (hu.trans hup_eq.symm)))),
      fun h ↦ h.elim (fun hk1 ↦ Or.inl (by rw [← hlow_eq]; congr 1; exact Fin.ext hk1))
        fun hk2 ↦ Or.inr (Or.inr (by rw [← hup_eq]; congr 1; exact Fin.ext hk2))⟩
  rw [friezePattern, friezePattern]
  have hfilt : c'.carrier.filter (fun w ↦ (c'.vertex k).toRealProd ∈ w.triangle) =
      (c.carrier.filter (fun w ↦ (c.vertex idx).toRealProd ∈ w.triangle)).erase v := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase, mem_carrier, hvk]
    change (w ∈ c.eraseMax hv ∧ _) ↔ _; rw [mem_eraseMax]; tauto
  by_cases htri : (c'.vertex k).toRealProd ∈ v.triangle
  · simp only [hmem_tri.mp htri, ↓reduceIte]; rw [hfilt]
    exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨maxSet_subset c hv, hvk ▸ htri⟩)).symm
  · have hnot : v ∉ c.carrier.filter (fun w ↦ (c.vertex idx).toRealProd ∈ w.triangle) :=
      fun h ↦ htri (hvk ▸ (Finset.mem_filter.mp h).2)
    simp only [mt hmem_tri.mpr htri, ↓reduceIte, add_zero]
    rw [hfilt, Finset.erase_eq_of_notMem hnot]

/-- Uniqueness of $\lideal$-sets from their frieze pattern (Remark 5.5): two ideals
$c_1, c_2 \in \mathcal{C}_m$ with the same frieze pattern $f(c_1) = f(c_2)$ are equal. -/
theorem eq_of_friezePattern_eq {c₁ c₂ : IdealSet} (hm : c₁.m = c₂.m)
    (hf : ∀ j : Fin (c₁.m + 1),
      c₁.friezePattern j = c₂.friezePattern ⟨j.1, by have := j.2; omega⟩) : c₁ = c₂ := by
  suffices aux : ∀ n : ℕ, ∀ a b : IdealSet, a.card = n → (hm' : a.m = b.m) →
      (∀ j : Fin (a.m + 1), a.friezePattern j = b.friezePattern ⟨j.1, by have := j.2; omega⟩) →
      a = b from aux c₁.card c₁ c₂ rfl hm hf
  intro n; induction n with
  | zero =>
    intro a b ha hm' _
    have hb : b.card = 0 := by rw [m_def, m_def, ← card_def, ← card_def] at hm'; omega
    ext v; simp [Finset.card_eq_zero.mp ha, Finset.card_eq_zero.mp hb]
  | succ n ih =>
    intro a b ha hm' hf'
    obtain ⟨v₁, hv₁⟩ := maxSet_nonempty (Finset.card_pos.mp (by rw [← card_def, ha]; omega))
    obtain ⟨j, hj⟩ := a.mem_range_vertex_iff.mpr (Or.inr (Or.inr ⟨v₁, maxSet_subset a hv₁, rfl⟩))
    obtain ⟨hj0, hjm⟩ := interior_bounds_of_vertex_eq hj
    let j₂ : Fin (b.m + 1) := ⟨j.1, by omega⟩
    obtain ⟨v₂, hv₂_mem, hj₂⟩ := b.vertex_posRat_of_ne (i := j₂)
      (Fin.ne_of_val_ne (by simp only [j₂, Fin.val_zero]; omega))
      (Fin.ne_of_val_ne (by simp only [j₂, Fin.val_last]; omega))
    have hv₂ : v₂ ∈ b.maxSet := (b.mem_maxSet_iff_friezePattern_eq_one hv₂_mem hj₂.symm).mpr <|
      (hf' j).symm.trans ((a.mem_maxSet_iff_friezePattern_eq_one (maxSet_subset a hv₁) hj).mp hv₁)
    let a' := a.eraseMax hv₁; let b' := b.eraseMax hv₂
    have hm'' : a'.m = b'.m := by simp [a', b', hm']
    have hc'_eq : a' = b' := ih a' b' (by rw [card_eraseMax, ha]; omega) hm'' fun k ↦ by
      let k₂ : Fin (b'.m + 1) := ⟨k.1, by rw [← hm'']; exact k.2⟩
      have h1 := eraseMax_friezePattern_eq hv₁ hj k
      have h2 := eraseMax_friezePattern_eq hv₂ hj₂.symm k₂
      have h12 : a.friezePattern ⟨if k.1 < j.1 then k.1 else k.1 + 1, by
            have := Nat.lt_of_lt_of_eq k.2 (by rw [m_eraseMax])
            have := a.one_le_m; split_ifs <;> omega⟩ =
          b.friezePattern ⟨if k₂.1 < j₂.1 then k₂.1 else k₂.1 + 1, by
            have := Nat.lt_of_lt_of_eq k₂.2 (by rw [m_eraseMax])
            have := b.one_le_m; split_ifs <;> omega⟩ :=
        (hf' _).trans (congrArg b.friezePattern (Fin.ext rfl))
      rw [h1, h2] at h12
      simp only [k₂, j₂] at h12
      exact Nat.add_right_cancel h12
    have hadj₁ := eraseMax_adjacent_eq_lower_upper hv₁ hj
    have hadj₂ := eraseMax_adjacent_eq_lower_upper hv₂ hj₂.symm
    have hveq : ∀ {x y : IdealSet} (h : x = y) (i₁ : Fin (x.m + 1)) (i₂ : Fin (y.m + 1)),
        i₁.1 = i₂.1 → x.vertex i₁ = y.vertex i₂ := fun h i₁ i₂ hij ↦ by
      subst h; exact congrArg _ (Fin.ext hij)
    have hv_low : v₁.lowerVertex = v₂.lowerVertex := by
      rw [← hadj₁.1, ← hadj₂.1]
      have h1 := eraseMax_vertex_eq hv₁ hj ⟨j.1 - 1, by rw [m_eraseMax]; omega⟩
      have h2 := eraseMax_vertex_eq hv₂ hj₂.symm ⟨j.1 - 1, by rw [m_eraseMax]; omega⟩
      simp only [j₂, show j.1 - 1 < j.1 by omega, ↓reduceIte] at h1 h2
      rw [← h1, ← h2]; exact hveq hc'_eq _ _ rfl
    have hv_up : v₁.upperVertex = v₂.upperVertex := by
      rw [← hadj₁.2, ← hadj₂.2]
      have h1 := eraseMax_vertex_eq hv₁ hj ⟨j.1, by rw [m_eraseMax]; omega⟩
      have h2 := eraseMax_vertex_eq hv₂ hj₂.symm ⟨j.1, by rw [m_eraseMax]; omega⟩
      simp only [j₂, lt_irrefl, ↓reduceIte] at h1 h2
      rw [← h1, ← h2]; exact hveq hc'_eq _ _ rfl
    have hv_eq : v₁ = v₂ := by
      have hm₁ := congrArg (fun p ↦ (p.x, p.y)) v₁.mediant_isFareyEdge_lower_upper
      have hm₂ := congrArg (fun p ↦ (p.x, p.y)) v₂.mediant_isFareyEdge_lower_upper
      simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, Prod.mk.injEq] at hm₁ hm₂
      ext <;> [rw [← hm₁.1, ← hm₂.1, hv_low, hv_up]; rw [← hm₁.2, ← hm₂.2, hv_low, hv_up]]
    ext w; by_cases hw : w = v₁
    · subst hw; exact iff_of_true (maxSet_subset a hv₁) (hv_eq ▸ hv₂_mem)
    · have hmem' : w ∈ a' ↔ w ∈ b' := by rw [hc'_eq]
      simpa [a', b', mem_eraseMax, hw, show w ≠ v₂ from hv_eq ▸ hw] using hmem'

/-- Boundary vertex finset $c \amalg \{\underline{0}, \underline{\infty}\} \subseteq \mathcal{G}_0$
of a $\lideal$-set (Remark 5.5). -/
@[expose] def vertexFinset (c : IdealSet) : Finset FareyVertex :=
  insert FareyVertex.zero (insert FareyVertex.infty (c.carrier.image PosRatPair.toVertex))

lemma vertexFinset_def (c : IdealSet) : c.vertexFinset =
    insert FareyVertex.zero (insert FareyVertex.infty (c.carrier.image PosRatPair.toVertex)) := rfl

@[simp, grind =] lemma mem_vertexFinset {c : IdealSet} {u : FareyVertex} :
    u ∈ c.vertexFinset ↔ u = FareyVertex.zero ∨ u = FareyVertex.infty ∨
      ∃ v ∈ c, (v : FareyVertex) = u := by simp [vertexFinset_def]

lemma mem_vertexFinset_iff_mem_range_vertex {c : IdealSet} {u : FareyVertex} :
    u ∈ c.vertexFinset ↔ u ∈ Set.range c.vertex := mem_vertexFinset.trans mem_range_vertex_iff.symm

lemma vertex_mem_vertexFinset (c : IdealSet) (j : Fin (c.m + 1)) : c.vertex j ∈ c.vertexFinset :=
  mem_vertexFinset_iff_mem_range_vertex.mpr (Set.mem_range_self j)

lemma image_univ_vertex_eq_vertexFinset (c : IdealSet) :
    Finset.univ.image c.vertex = c.vertexFinset := by
  ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact mem_vertexFinset_iff_mem_range_vertex.symm

lemma card_vertexFinset (c : IdealSet) : c.vertexFinset.card = c.m + 1 := by
  rw [← image_univ_vertex_eq_vertexFinset, Finset.card_image_of_injective _ c.vertex_injective,
    Finset.card_fin]

/-- Bipartite graph edge finset $\mathbb{B}(c) = \{(v', v) \in (c \amalg \{\underline{0},
\underline{\infty}\}) \times c \mid v' \in \Delta_v\}$ (Remark 5.5). -/
@[expose] noncomputable def bipartiteEdges (c : IdealSet) : Finset (FareyVertex × PosRatPair) := by
  classical
  exact (c.vertexFinset ×ˢ c.carrier).filter fun e ↦ e.1.toRealProd ∈ e.2.triangle

@[simp, grind =] lemma mem_bipartiteEdges {c : IdealSet} {e : FareyVertex × PosRatPair} :
    e ∈ c.bipartiteEdges ↔ e.1 ∈ c.vertexFinset ∧ e.2 ∈ c ∧ e.1.toRealProd ∈ e.2.triangle := by
  classical
  simp only [bipartiteEdges, Finset.mem_filter, Finset.mem_product, mem_carrier, and_assoc]

/-- Fiber degree of $\pi_0$ at $c_j$ (Remark 5.5): $\# \pi_0^{-1}(c_j) = f(c)_j$ for
every $j \in \mathrm{Fin}(m + 1)$. -/
theorem card_bipartiteEdges_filter_fst_eq_friezePattern (c : IdealSet) (j : Fin (c.m + 1)) :
    (c.bipartiteEdges.filter fun e ↦ e.1 = c.vertex j).card = c.friezePattern j := by
  classical
  rw [friezePattern]
  refine Finset.card_nbij' Prod.snd (fun v ↦ (c.vertex j, v)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e he; simp only [Finset.mem_coe, Finset.mem_filter, mem_bipartiteEdges] at he ⊢
    exact ⟨he.1.2.1, he.2 ▸ he.1.2.2⟩
  · intro v hv; simp only [Finset.mem_coe, Finset.mem_filter, mem_bipartiteEdges] at hv ⊢
    exact ⟨⟨c.vertex_mem_vertexFinset j, hv.1, hv.2⟩, trivial⟩
  · intro e he; simp only [Finset.mem_coe, Finset.mem_filter] at he; exact Prod.ext he.2.symm rfl

private lemma lowerVertex_mem_vertexFinset (c : IdealSet) {v : PosRatPair} (hv : v ∈ c) :
    v.lowerVertex ∈ c.vertexFinset := by
  rw [mem_vertexFinset]
  rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair v.lowerVertex with h0 | hi | ⟨u, hu⟩
  · exact Or.inl h0
  · exact absurd hi v.lowerVertex_ne_infty
  · have hlt := v.lowerVertex_treeLT
    rw [hu, FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe] at hlt
    exact Or.inr (Or.inr ⟨u, c.closed_tree hv hlt.1, hu.symm⟩)

private lemma upperVertex_mem_vertexFinset (c : IdealSet) {v : PosRatPair} (hv : v ∈ c) :
    v.upperVertex ∈ c.vertexFinset := by
  rw [mem_vertexFinset]
  rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair v.upperVertex with h0 | hi | ⟨u, hu⟩
  · exact absurd h0 v.upperVertex_ne_zero
  · exact Or.inr (Or.inl hi)
  · have hlt := v.upperVertex_treeLT
    rw [hu, FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe] at hlt
    exact Or.inr (Or.inr ⟨u, c.closed_tree hv hlt.1, hu.symm⟩)

/-- Fiber degree of $\pi_1$ at $v \in c$ (Remark 5.5): $\# \pi_1^{-1}(v) = 3$ for
every $v \in c$. -/
theorem card_bipartiteEdges_filter_snd_eq_three (c : IdealSet) {v : PosRatPair} (hv : v ∈ c) :
    (c.bipartiteEdges.filter fun e ↦ e.2 = v).card = 3 := by
  have hfilt : c.bipartiteEdges.filter (fun e ↦ e.2 = v) =
      {(v.lowerVertex, v), ((v : FareyVertex), v), (v.upperVertex, v)} := by
    ext ⟨u, w⟩
    simp only [Finset.mem_filter, mem_bipartiteEdges, toRealProd_mem_triangle_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hu⟩, rfl⟩; rcases hu with rfl | rfl | rfl <;> tauto
    · rintro (⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩) <;> rw [hu, hw]
      · exact ⟨⟨c.lowerVertex_mem_vertexFinset hv, hv, Or.inl rfl⟩, rfl⟩
      · exact ⟨⟨mem_vertexFinset.mpr (Or.inr (Or.inr ⟨v, hv, rfl⟩)), hv, Or.inr (Or.inl rfl)⟩, rfl⟩
      · exact ⟨⟨c.upperVertex_mem_vertexFinset hv, hv, Or.inr (Or.inr rfl)⟩, rfl⟩
  have hlt1 : v.lowerVertex < (v : FareyVertex) := by
    simpa [PosRatPair.mediant_isFareyEdge_lower_upper] using v.isFareyEdge_lower_upper.lt_mediant
  have hlt2 : (v : FareyVertex) < v.upperVertex := by
    simpa [PosRatPair.mediant_isFareyEdge_lower_upper] using v.isFareyEdge_lower_upper.mediant_lt
  rw [hfilt, Finset.card_insert_of_notMem (by simp [hlt1.ne, (hlt1.trans hlt2).ne]),
    Finset.card_insert_of_notMem (by simp [hlt2.ne]), Finset.card_singleton]

/-- Total frieze sum (Remark 5.5): $\sum_{j=0}^m f(c)_j = 3 \# c$. -/
theorem sum_friezePattern (c : IdealSet) :
    ∑ j : Fin (c.m + 1), c.friezePattern j = 3 * c.card := by
  have h1 : ∑ j : Fin (c.m + 1), c.friezePattern j = c.bipartiteEdges.card := by
    rw [Finset.sum_congr rfl fun j _ ↦ (c.card_bipartiteEdges_filter_fst_eq_friezePattern j).symm,
      ← Finset.sum_image (f := fun u ↦ (c.bipartiteEdges.filter fun e ↦ e.1 = u).card)
        (fun a _ b _ h ↦ c.vertex_injective h), image_univ_vertex_eq_vertexFinset]
    exact (Finset.card_eq_sum_card_fiberwise fun e he ↦ (mem_bipartiteEdges.mp he).1).symm
  have h2 : c.bipartiteEdges.card = 3 * c.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := c.carrier)
        fun e he ↦ (mem_bipartiteEdges.mp he).2.1,
      Finset.sum_congr rfl fun v hv ↦ c.card_bipartiteEdges_filter_snd_eq_three hv,
      Finset.sum_const, smul_eq_mul, mul_comm, card_def]
  exact h1.trans h2

/-! ### Part 3: Frieze Indices and Fin Chains -/

/-- Negative frieze index $n(c)_i^- = \# (c \cap f_{c_i}^-)$ for interior vertices $c_i \in c$
and $0$ at the boundary endpoints (Remark 5.11). -/
@[expose] noncomputable def friezeNegIndex (c : IdealSet) (i : Fin (c.m + 1)) : ℕ := by
  classical
  exact if h : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y then
    let v : PosRatPair := ⟨(c.vertex i).x, (c.vertex i).y, h.1, h.2, (c.vertex i).coprime⟩
    (c.carrier.filter fun w ↦ w ∈ v.negFin).card
  else 0

/-- Positive frieze index $n(c)_i^+ = \# (c \cap f_{c_i}^+)$ for interior vertices $c_i \in c$
and $0$ at the boundary endpoints (Remark 5.11). -/
@[expose] noncomputable def friezePosIndex (c : IdealSet) (i : Fin (c.m + 1)) : ℕ := by
  classical
  exact if h : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y then
    let v : PosRatPair := ⟨(c.vertex i).x, (c.vertex i).y, h.1, h.2, (c.vertex i).coprime⟩
    (c.carrier.filter fun w ↦ w ∈ v.posFin).card
  else 0

@[simp, grind =] lemma friezeNegIndex_zero (c : IdealSet) : c.friezeNegIndex 0 = 0 := by
  classical
  simp [friezeNegIndex, c.vertex_zero]

@[simp, grind =] lemma friezeNegIndex_last (c : IdealSet) :
    c.friezeNegIndex (Fin.last c.m) = 0 := by
  classical
  simp [friezeNegIndex, c.vertex_last]

@[simp, grind =] lemma friezePosIndex_zero (c : IdealSet) : c.friezePosIndex 0 = 0 := by
  classical
  simp [friezePosIndex, c.vertex_zero]

@[simp, grind =] lemma friezePosIndex_last (c : IdealSet) :
    c.friezePosIndex (Fin.last c.m) = 0 := by
  classical
  simp [friezePosIndex, c.vertex_last]

lemma friezeNegIndex_eq_card_filter (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) :
    c.friezeNegIndex i = (c.carrier.filter fun w ↦ w.upperVertex = (v : FareyVertex)).card := by
  classical
  have hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y := by rw [hi]; exact ⟨v.x_pos, v.y_pos⟩
  have hv : (⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩ : PosRatPair) =
      v := PosRatPair.toVertex_injective (by ext <;> simp [hi])
  rw [friezeNegIndex]; split_ifs
  dsimp only; rw [hv]; congr 1; ext w; simp only [Finset.mem_filter, mem_negFin_iff_upperVertex_eq]

lemma friezePosIndex_eq_card_filter (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) :
    c.friezePosIndex i = (c.carrier.filter fun w ↦ w.lowerVertex = (v : FareyVertex)).card := by
  classical
  have hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y := by rw [hi]; exact ⟨v.x_pos, v.y_pos⟩
  have hv : (⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩ : PosRatPair) =
      v := PosRatPair.toVertex_injective (by ext <;> simp [hi])
  rw [friezePosIndex]; split_ifs
  dsimp only; rw [hv]; congr 1; ext w; simp only [Finset.mem_filter, mem_posFin_iff_lowerVertex_eq]

lemma friezeNegIndex_eq_ncard (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) :
    c.friezeNegIndex i = ((c.carrier : Set PosRatPair) ∩ v.negFin).ncard := by
  rw [friezeNegIndex_eq_card_filter c hi, ← Set.ncard_coe_finset]; congr 1; ext w
  simp only [Finset.mem_coe, Finset.mem_filter, mem_carrier, Set.mem_inter_iff,
    mem_negFin_iff_upperVertex_eq]

lemma friezePosIndex_eq_ncard (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) :
    c.friezePosIndex i = ((c.carrier : Set PosRatPair) ∩ v.posFin).ncard := by
  rw [friezePosIndex_eq_card_filter c hi, ← Set.ncard_coe_finset]; congr 1; ext w
  simp only [Finset.mem_coe, Finset.mem_filter, mem_carrier, Set.mem_inter_iff,
    mem_posFin_iff_lowerVertex_eq]

private lemma negFinElem_zero (v : PosRatPair) : v.negFinElem 0 = v.lowerVertex := by ext <;> simp
private lemma posFinElem_zero (v : PosRatPair) : v.posFinElem 0 = v.upperVertex := by ext <;> simp

private lemma strictMono_negFinAt (v : PosRatPair) : StrictMono v.negFinAt :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [negFinAt_succ]; exact PosRatPair.lt_upperChild _

private lemma strictAnti_posFinAt (v : PosRatPair) : StrictAnti v.posFinAt :=
  strictAnti_nat_of_succ_lt fun k ↦ by rw [posFinAt_succ]; exact PosRatPair.lowerChild_lt _

private lemma strictMono_negFinElem (v : PosRatPair) : StrictMono v.negFinElem :=
  strictMono_nat_of_lt_succ fun k ↦ FareyVertex.lt_iff_det_pos.mpr <| by
    have h := isFareyEdge_iff.mp v.isFareyEdge_lowerVertex_self
    simp only [FareyVertex.det_def, PosRatPair.negFinElem_x, PosRatPair.negFinElem_y,
      PosRatPair.toVertex_x, PosRatPair.toVertex_y] at *
    push_cast
    rw [show ((v.lowerVertex.x : ℤ) + k * v.x) * (v.lowerVertex.y + (k + 1) * v.y) -
      (v.lowerVertex.y + k * v.y) * (v.lowerVertex.x + (k + 1) * v.x) =
      (v.lowerVertex.x : ℤ) * v.y - v.lowerVertex.y * v.x by ring, h]
    exact Int.one_pos

private lemma strictAnti_posFinElem (v : PosRatPair) : StrictAnti v.posFinElem :=
  strictAnti_nat_of_succ_lt fun k ↦ FareyVertex.lt_iff_det_pos.mpr <| by
    have h := isFareyEdge_iff.mp v.isFareyEdge_self_upperVertex
    simp only [FareyVertex.det_def, PosRatPair.posFinElem_x, PosRatPair.posFinElem_y,
      PosRatPair.toVertex_x, PosRatPair.toVertex_y] at *
    push_cast
    rw [show ((v.upperVertex.x : ℤ) + (k + 1) * v.x) * (v.upperVertex.y + k * v.y) -
      (v.upperVertex.y + (k + 1) * v.y) * (v.upperVertex.x + k * v.x) =
      (v.x : ℤ) * v.upperVertex.y - v.y * v.upperVertex.x by ring, h]
    exact Int.one_pos

private lemma lowerVertex_and_upperVertex_negFinAt (v : PosRatPair) (k : ℕ) :
    (v.negFinAt k).lowerVertex = v.negFinElem k ∧
      (v.negFinAt k).upperVertex = (v : FareyVertex) := by
  induction k with
  | zero => simp [negFinElem_zero]
  | succ k ih =>
    rw [negFinAt_succ, PosRatPair.lowerVertex_upperChild, PosRatPair.upperVertex_upperChild,
      PosRatPair.toVertex_negFinAt, ih.2]; exact ⟨rfl, rfl⟩

private lemma lowerVertex_and_upperVertex_posFinAt (v : PosRatPair) (k : ℕ) :
    (v.posFinAt k).lowerVertex = (v : FareyVertex) ∧
      (v.posFinAt k).upperVertex = v.posFinElem k := by
  induction k with
  | zero => simp [posFinElem_zero]
  | succ k ih =>
    rw [posFinAt_succ, PosRatPair.lowerVertex_lowerChild, PosRatPair.upperVertex_lowerChild,
      PosRatPair.toVertex_posFinAt, ih.1]; exact ⟨rfl, rfl⟩

private lemma lt_card_filter_of_chain (c : IdealSet) {P : PosRatPair → Prop} [DecidablePred P]
    (f : ℕ → PosRatPair) (hinj : Function.Injective f)
    (hmono : ∀ {a b : ℕ}, a ≤ b → (f a).TreeLE (f b))
    (hiff : ∀ w : PosRatPair, P w ↔ ∃ k : ℕ, f k = w) (k : ℕ) :
    k < (c.carrier.filter P).card ↔ f k ∈ c := by
  classical
  let K : Finset ℕ := (Finset.range (c.card + 1)).filter fun r ↦ f r ∈ c
  have hK_mem : ∀ r : ℕ, r ∈ K ↔ f r ∈ c := fun r ↦ by
    simp only [K, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]; intro hr
    have hle := Finset.card_le_card (Finset.image_subset_iff.mpr fun a ha ↦
      c.closed_tree hr (hmono (Nat.le_of_lt_succ (Finset.mem_range.mp ha))))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range, ← card_def] at hle; omega
  have hK_card : K.card = (c.carrier.filter P).card :=
    Finset.card_bij (fun r _ ↦ f r)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨(hK_mem r).mp hr, (hiff _).mpr ⟨r, rfl⟩⟩)
      (fun _ _ _ _ h ↦ hinj h) fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hwc, hPw⟩
        rcases (hiff w).mp hPw with ⟨r, rfl⟩; exact ⟨r, (hK_mem r).mpr hwc, rfl⟩
  have hK_range : K = Finset.range K.card := by
    symm; refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) (by simp)
    rw [Finset.mem_range] at hm; by_contra hmK
    have hle := Finset.card_le_card fun x hx ↦ Finset.mem_range.mpr <| by_contra fun hge ↦
      hmK ((hK_mem m).mpr (c.closed_tree ((hK_mem x).mp hx) (hmono (not_lt.mp hge))))
    rw [Finset.card_range] at hle; omega
  rw [← hK_card, ← hK_mem k]; conv_rhs => rw [hK_range]
  exact Finset.mem_range.symm

/-- Membership equivalence for negative fin elements: $v_- + (k + 1) v \in c \iff k < n(c)_i^-$. -/
lemma lt_friezeNegIndex_iff (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) (k : ℕ) : k < c.friezeNegIndex i ↔ v.negFinAt k ∈ c := by
  rw [friezeNegIndex_eq_card_filter c hi]
  exact lt_card_filter_of_chain c v.negFinAt (strictMono_negFinAt v).injective
    (fun hab ↦ treeLE_negFinAt_of_le v hab)
    (fun w ↦ by rw [← mem_negFin_iff_upperVertex_eq, PosRatPair.negFin_def, Set.mem_range]) k

/-- Membership equivalence for positive fin elements: $v_+ + (k + 1) v \in c \iff k < n(c)_i^+$. -/
lemma lt_friezePosIndex_iff (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) (k : ℕ) : k < c.friezePosIndex i ↔ v.posFinAt k ∈ c := by
  rw [friezePosIndex_eq_card_filter c hi]
  exact lt_card_filter_of_chain c v.posFinAt (strictAnti_posFinAt v).injective
    (fun hab ↦ treeLE_posFinAt_of_le v hab)
    (fun w ↦ by rw [← mem_posFin_iff_lowerVertex_eq, PosRatPair.posFin_def, Set.mem_range]) k

private lemma negFinElem_mem_range_vertex (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) {k : ℕ} (hk : k ≤ c.friezeNegIndex i) :
    v.negFinElem k ∈ Set.range c.vertex := by
  cases k with
  | zero =>
    rw [negFinElem_zero]
    exact c.mem_vertexFinset_iff_mem_range_vertex.mp (c.lowerVertex_mem_vertexFinset hv)
  | succ k =>
    rw [← PosRatPair.toVertex_negFinAt]
    exact c.mem_range_vertex_iff.mpr (Or.inr (Or.inr
      ⟨v.negFinAt k, (c.lt_friezeNegIndex_iff hi k).mp (by omega), rfl⟩))

private lemma posFinElem_mem_range_vertex (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) {k : ℕ} (hk : k ≤ c.friezePosIndex i) :
    v.posFinElem k ∈ Set.range c.vertex := by
  cases k with
  | zero =>
    rw [posFinElem_zero]
    exact c.mem_vertexFinset_iff_mem_range_vertex.mp (c.upperVertex_mem_vertexFinset hv)
  | succ k =>
    rw [← PosRatPair.toVertex_posFinAt]
    exact c.mem_range_vertex_iff.mpr (Or.inr (Or.inr
      ⟨v.posFinAt k, (c.lt_friezePosIndex_iff hi k).mp (by omega), rfl⟩))

/-- Predecessor boundary vertex formula (Remark 5.11): for $c_i = v \in c$,
$c_{i - 1} = v_- + n(c)_i^- \cdot v$. -/
theorem vertex_pred_eq_negFinElem (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    c.vertex ⟨i.1 - 1, by omega⟩ = v.negFinElem (c.friezeNegIndex i) := by
  set n := c.friezeNegIndex i
  obtain ⟨r, hr⟩ := negFinElem_mem_range_vertex c hv hi (le_refl n)
  have hlt_v : c.vertex r < c.vertex i := by
    rw [hr, hi, PosRatPair.negFinElem_def]
    exact (v.isFareyEdge_lowerVertex_self.isFareyEdge_addMulRight n).lt
  have hi0 := (interior_bounds_of_vertex_eq hi).1
  have hri : r.1 ≤ i.1 - 1 := by have := c.strictMono_vertex.lt_iff_lt.mp hlt_v; omega
  rcases eq_or_lt_of_le hri with heq | hlt
  · exact (congrArg c.vertex (Fin.ext heq)).symm.trans hr
  · exfalso; have hjm := (interior_bounds_of_vertex_eq hi).2
    let j : Fin (c.m + 1) := ⟨i.1 - 1, by omega⟩
    obtain ⟨u, hu, hju⟩ := c.vertex_posRat_of_ne (i := j)
      (Fin.ne_of_val_ne (by simp only [j, Fin.val_zero]; omega))
      (Fin.ne_of_val_ne (by simp only [j, Fin.val_last]; omega))
    exact ((c.lt_friezeNegIndex_iff hi n).not.mp (lt_irrefl n)) <| c.closed_tree hu <|
      treeLE_of_between_lower_upper
        (by
          rw [(lowerVertex_and_upperVertex_negFinAt v n).1, ← hr, hju]
          exact c.strictMono_vertex hlt)
        (by
          rw [(lowerVertex_and_upperVertex_negFinAt v n).2, ← hi, hju]
          exact c.strictMono_vertex (Fin.lt_def.mpr (by dsimp [j]; omega)))

/-- Successor boundary vertex formula (Remark 5.11): for $c_i = v \in c$,
$c_{i + 1} = v_+ + n(c)_i^+ \cdot v$. -/
theorem vertex_succ_eq_posFinElem (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) (hlt : i.1 < c.m) :
    c.vertex ⟨i.1 + 1, by omega⟩ = v.posFinElem (c.friezePosIndex i) := by
  set n := c.friezePosIndex i
  obtain ⟨r, hr⟩ := posFinElem_mem_range_vertex c hv hi (le_refl n)
  have hv_lt : c.vertex i < c.vertex r := by
    rw [hr, hi, PosRatPair.posFinElem_def]
    exact (v.isFareyEdge_self_upperVertex.isFareyEdge_addMulLeft n).lt
  have hir : i.1 + 1 ≤ r.1 := by have := c.strictMono_vertex.lt_iff_lt.mp hv_lt; omega
  rcases eq_or_lt_of_le hir with heq | hlt'
  · exact (congrArg c.vertex (Fin.ext heq)).trans hr
  · exfalso; let j : Fin (c.m + 1) := ⟨i.1 + 1, by omega⟩; have hr_lt := r.isLt
    obtain ⟨u, hu, hju⟩ := c.vertex_posRat_of_ne (i := j)
      (Fin.ne_of_val_ne (by simp only [j, Fin.val_zero]; omega))
      (Fin.ne_of_val_ne (by simp only [j, Fin.val_last]; have : i.1 + 1 < r.1 := hlt'; omega))
    exact ((c.lt_friezePosIndex_iff hi n).not.mp (lt_irrefl n)) <| c.closed_tree hu <|
      treeLE_of_between_lower_upper
        (by
          rw [(lowerVertex_and_upperVertex_posFinAt v n).1, ← hi, hju]
          exact c.strictMono_vertex (Fin.lt_def.mpr (by dsimp [j]; omega)))
        (by
          rw [(lowerVertex_and_upperVertex_posFinAt v n).2, ← hr, hju]
          exact c.strictMono_vertex hlt')

/-- Maximal-leaf characterization via frieze indices (Remark 5.11): for $c_i = v \in c$,
$v \in c^{\max} \iff n(c)_i^- = 0 \land n(c)_i^+ = 0$. -/
theorem mem_maxSet_iff_friezeIndex_eq_zero (c : IdealSet) {i : Fin (c.m + 1)}
    {v : PosRatPair} (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    v ∈ c.maxSet ↔ c.friezeNegIndex i = 0 ∧ c.friezePosIndex i = 0 := by
  have hneg : c.friezeNegIndex i = 0 ↔ v.lowerChild ∉ c := by
    rw [← PosRatPair.negFinAt_zero, ← c.lt_friezeNegIndex_iff hi 0]; omega
  have hpos : c.friezePosIndex i = 0 ↔ v.upperChild ∉ c := by
    rw [← PosRatPair.posFinAt_zero, ← c.lt_friezePosIndex_iff hi 0]; omega
  rw [mem_maxSet, hneg, hpos]; tauto

/-- Local-minimum characterization via frieze indices (Remark 5.11): for $c_i = v \in c$,
$v \in \Phi c \iff n(c)_i^- > 0 \land n(c)_i^+ > 0$. -/
theorem mem_Phi_iff_friezeIndex_pos (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    v ∈ c.Phi ↔ 0 < c.friezeNegIndex i ∧ 0 < c.friezePosIndex i := by
  have hneg : 0 < c.friezeNegIndex i ↔ v.lowerChild ∈ c := by
    rw [c.lt_friezeNegIndex_iff hi 0, PosRatPair.negFinAt_zero]
  have hpos : 0 < c.friezePosIndex i ↔ v.upperChild ∈ c := by
    rw [c.lt_friezePosIndex_iff hi 0, PosRatPair.posFinAt_zero]
  rw [mem_Phi, hneg, hpos]; tauto

/-- Frieze pattern decomposition into frieze indices (Remark 5.11): for $c_i = v \in c$,
$f(c)_i = 1 + n(c)_i^+ + n(c)_i^-$. -/
theorem friezePattern_eq_add_friezeIndices (c : IdealSet) {i : Fin (c.m + 1)}
    {v : PosRatPair} (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    c.friezePattern i = 1 + c.friezePosIndex i + c.friezeNegIndex i := by
  rw [friezePattern_eq_card_filter, friezePosIndex_eq_card_filter c hi,
    friezeNegIndex_eq_card_filter c hi]
  let A := c.carrier.filter fun w ↦ w.lowerVertex = (v : FareyVertex)
  let B := c.carrier.filter fun w ↦ w.upperVertex = (v : FareyVertex)
  have hsplit : (c.carrier.filter fun w : PosRatPair ↦ c.vertex i = w.lowerVertex ∨
      c.vertex i = (w : FareyVertex) ∨ c.vertex i = w.upperVertex) = {v} ∪ A ∪ B := by
    ext w
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, mem_carrier, hi]
    rw [eq_comm (a := (v : FareyVertex)) (b := w.lowerVertex),
      eq_comm (a := (v : FareyVertex)) (b := (w : FareyVertex)), PosRatPair.toVertex_inj,
      eq_comm (a := (v : FareyVertex)) (b := w.upperVertex)]
    exact ⟨fun ⟨hw, h⟩ ↦ by rcases h with h | rfl | h <;> tauto,
      fun h ↦ by rcases h with (rfl | ⟨hw, h⟩) | ⟨hw, h⟩ <;> tauto⟩
  have hvA : v ∉ A := fun h ↦ (PosRatPair.lt_of_mem_posFin
    (mem_posFin_iff_lowerVertex_eq.mpr (Finset.mem_filter.mp h).2)).ne rfl
  have hvB : v ∉ B := fun h ↦ (PosRatPair.lt_of_mem_negFin
    (mem_negFin_iff_upperVertex_eq.mpr (Finset.mem_filter.mp h).2)).ne' rfl
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦
    (PosRatPair.lt_of_mem_posFin (mem_posFin_iff_lowerVertex_eq.mpr
      (Finset.mem_filter.mp hwA).2)).asymm
      (PosRatPair.lt_of_mem_negFin (mem_negFin_iff_upperVertex_eq.mpr
        (Finset.mem_filter.mp hwB).2))
  rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton_left.mpr hvB, hAB⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hvA), Finset.card_singleton]

/-- Negative fin chain inside the boundary path ((5.12)): if $c_i = v \in c$ and
$n = n(c)_i^- > 0$, there exist strictly increasing boundary indices
$i_0 < i_1 < \dots < i_n = i - 1$ with $c_{i_k} = v_- + k \cdot v$. -/
theorem exists_negFin_chain (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) (hn : 0 < c.friezeNegIndex i) :
    ∃ iIdx : Fin (c.friezeNegIndex i + 1) → Fin (c.m + 1),
      StrictMono iIdx ∧ iIdx (Fin.last (c.friezeNegIndex i)) = ⟨i.1 - 1, by omega⟩ ∧
      ∀ k : Fin (c.friezeNegIndex i + 1), c.vertex (iIdx k) = v.negFinElem k := by
  classical
  obtain ⟨n₀, hn₀⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hmem : ∀ k : Fin (c.friezeNegIndex i + 1), v.negFinElem k ∈ Set.range c.vertex := fun k ↦
    negFinElem_mem_range_vertex c hv hi (Nat.le_of_lt_succ k.2)
  refine ⟨fun k ↦ (hmem k).choose, fun k₁ k₂ hk ↦ c.strictMono_vertex.lt_iff_lt.mp ?_, ?_,
    fun k ↦ (hmem k).choose_spec⟩
  · rw [(hmem k₁).choose_spec, (hmem k₂).choose_spec]; exact strictMono_negFinElem v hk
  · apply c.vertex_injective
    have heq1 : c.vertex ((hmem (Fin.last (c.friezeNegIndex i))).choose) =
        (v.negFinAt n₀ : FareyVertex) := by
      rw [(hmem _).choose_spec, Fin.val_last, hn₀, ← PosRatPair.toVertex_negFinAt]
    have heq2 : c.vertex ⟨i.1 - 1, by omega⟩ = (v.negFinAt n₀ : FareyVertex) := by
      rw [c.vertex_pred_eq_negFinElem hv hi, hn₀, ← PosRatPair.toVertex_negFinAt]
    exact heq1.trans heq2.symm

/-- Positive fin chain inside the boundary path ((5.13)): if $c_i = v \in c$ and
$n = n(c)_i^+ > 0$, there exist strictly decreasing boundary indices
$j_0 > j_1 > \dots > j_n = i + 1$ with $c_{j_k} = v_+ + k \cdot v$. -/
theorem exists_posFin_chain (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) (hlt : i.1 < c.m)
    (hn : 0 < c.friezePosIndex i) :
    ∃ jIdx : Fin (c.friezePosIndex i + 1) → Fin (c.m + 1),
      StrictAnti jIdx ∧ jIdx (Fin.last (c.friezePosIndex i)) = ⟨i.1 + 1, by omega⟩ ∧
      ∀ k : Fin (c.friezePosIndex i + 1), c.vertex (jIdx k) = v.posFinElem k := by
  classical
  obtain ⟨n₀, hn₀⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hmem : ∀ k : Fin (c.friezePosIndex i + 1), v.posFinElem k ∈ Set.range c.vertex := fun k ↦
    posFinElem_mem_range_vertex c hv hi (Nat.le_of_lt_succ k.2)
  refine ⟨fun k ↦ (hmem k).choose, fun k₁ k₂ hk ↦ c.strictMono_vertex.lt_iff_lt.mp ?_, ?_,
    fun k ↦ (hmem k).choose_spec⟩
  · rw [(hmem k₁).choose_spec, (hmem k₂).choose_spec]; exact strictAnti_posFinElem v hk
  · apply c.vertex_injective
    have heq1 : c.vertex ((hmem (Fin.last (c.friezePosIndex i))).choose) =
        (v.posFinAt n₀ : FareyVertex) := by
      rw [(hmem _).choose_spec, Fin.val_last, hn₀, ← PosRatPair.toVertex_posFinAt]
    have heq2 : c.vertex ⟨i.1 + 1, by omega⟩ = (v.posFinAt n₀ : FareyVertex) := by
      rw [c.vertex_succ_eq_posFinElem hv hi hlt, hn₀, ← PosRatPair.toVertex_posFinAt]
    exact heq1.trans heq2.symm

end IdealSet

end Papers.arxiv_2105_14537
