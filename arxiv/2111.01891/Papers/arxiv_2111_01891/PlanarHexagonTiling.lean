module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01891.SpanningLattice
public import Mathlib.Data.Set.Card

/-!
# Open-Leg Transversality and Planar Hexagon Tiling

Formalizes open legs `metricTripodOpenLegs`, transverse self-intersection regularity
(`ImmersedTripod.HasOnlyTransverseSelfIntersections`, `HasOnlyTransverseSelfIntersections`), the
open-leg self-intersection set `selfIntersectionSet`, the fundamental open convex hexagon tiling
(`hexRegion`, `hexRegion_tiling_iff`), and the unique cyclic parallelogram decomposition
(`existsUnique_cyclic_parallelogram`) on `ℝ × ℝ \ (ℤ² + stdTripod2 p)`.

## Source correspondence

Formalizes the open-leg transversality and planar hexagon tiling ingredients of
`\label{sec:triprop}` ("Counting intersections and regions", `\label{prop:intersections}`,
lines 447–511) of `Tripods_on_the_Torus_v7.tex`
(`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Pointwise
open EuclideanGeometry

namespace Papers.arxiv_2111_01891

namespace TorusTripod

section OpenLegsAndTransversality

/-- The union of the three open legs of `metricTripodGraph ℓ` (excluding `0` and endpoints). -/
def metricTripodOpenLegs (ℓ : Fin 3 → ℝ) : Set (metricTripodGraph ℓ) :=
  {x : metricTripodGraph ℓ | x.1 ≠ 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint ℓ i}

/-- Definitional formula for `metricTripodOpenLegs`. -/
theorem metricTripodOpenLegs_def (ℓ : Fin 3 → ℝ) :
    metricTripodOpenLegs ℓ =
      {x : metricTripodGraph ℓ | x.1 ≠ 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint ℓ i} := by rfl

/-- Membership characterization for `metricTripodOpenLegs`. -/
@[simp, grind =] theorem mem_metricTripodOpenLegs_iff {ℓ : Fin 3 → ℝ} {x : metricTripodGraph ℓ} :
    x ∈ metricTripodOpenLegs ℓ ↔ x.1 ≠ 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint ℓ i := by rfl

/-- Radial open-interval characterization of `metricTripodOpenLegs ℓ` when `0 < ℓ i`. -/
theorem mem_metricTripodOpenLegs_iff_exists_Ioo {ℓ : Fin 3 → ℝ} (hℓ : ∀ i, 0 < ℓ i)
    (x : metricTripodGraph ℓ) :
    x ∈ metricTripodOpenLegs ℓ ↔
      ∃ i : Fin 3, ∃ s ∈ Set.Ioo 0 (ℓ i), x.1 = (s : ℂ) * tripodLegVec i := by
  rw [mem_metricTripodOpenLegs_iff]; constructor
  · rintro ⟨hne0, hne_end⟩; obtain ⟨i, s, hs, hx⟩ := mem_metricTripodGraph_iff.mp x.2
    exact ⟨i, s, ⟨lt_of_le_of_ne hs.1 fun h ↦ hne0 (by simp [hx, ← h]),
      lt_of_le_of_ne hs.2 fun h ↦ hne_end i (by rw [hx, h, metricTripodEndpoint_def])⟩, hx⟩
  · rintro ⟨i, s, hs, hx⟩
    refine ⟨fun h0 ↦ ?_, fun j hj ↦ ?_⟩
    · have hn := congrArg norm (hx.symm.trans h0)
      simp [Complex.norm_real, Real.norm_of_nonneg hs.1.le] at hn; linarith [hs.1]
    · rw [hx, metricTripodEndpoint_def] at hj
      obtain ⟨_, rfl | rfl⟩ := (smul_tripodLegVec_eq_iff hs.1.le (hℓ j).le).mp hj <;>
        linarith [hs.1, hs.2]

/-- An immersed tripod `t` has only transverse self-intersections if its two degree-`3`
vertices (`t.immersion 0` and `0`) are distinct and disjoint from all open legs, and every
open-leg coincidence occurs between distinct `120°` legs with multiplicity at most `2` (no triple
points). -/
def ImmersedTripod.HasOnlyTransverseSelfIntersections {Λ : Submodule ℤ ℂ}
    (t : ImmersedTripod Λ) : Prop :=
  let x₀ : metricTripodGraph t.lengths :=
    ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t.lengths_pos i).le)⟩
  t.immersion x₀ ≠ 0 ∧
    (∀ x ∈ metricTripodOpenLegs t.lengths, t.immersion x ≠ 0 ∧ t.immersion x ≠ t.immersion x₀) ∧
    (∀ x ∈ metricTripodOpenLegs t.lengths, ∀ y ∈ metricTripodOpenLegs t.lengths,
      x ≠ y → t.immersion x = t.immersion y →
        (∀ i : Fin 3, ∀ s₁ ∈ Set.Ioo 0 (t.lengths i), ∀ s₂ ∈ Set.Ioo 0 (t.lengths i),
          x.1 = (s₁ : ℂ) * tripodLegVec i → y.1 = (s₂ : ℂ) * tripodLegVec i → False) ∧
        (∀ z ∈ metricTripodOpenLegs t.lengths, t.immersion z = t.immersion x → z = x ∨ z = y))

/-- Definitional formula for `ImmersedTripod.HasOnlyTransverseSelfIntersections`. -/
theorem ImmersedTripod.hasOnlyTransverseSelfIntersections_def {Λ : Submodule ℤ ℂ}
    (t : ImmersedTripod Λ) :
    t.HasOnlyTransverseSelfIntersections ↔
      let x₀ : metricTripodGraph t.lengths :=
        ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t.lengths_pos i).le)⟩
      t.immersion x₀ ≠ 0 ∧
        (∀ x ∈ metricTripodOpenLegs t.lengths,
          t.immersion x ≠ 0 ∧ t.immersion x ≠ t.immersion x₀) ∧
        (∀ x ∈ metricTripodOpenLegs t.lengths, ∀ y ∈ metricTripodOpenLegs t.lengths,
          x ≠ y → t.immersion x = t.immersion y →
            (∀ i : Fin 3, ∀ s₁ ∈ Set.Ioo 0 (t.lengths i), ∀ s₂ ∈ Set.Ioo 0 (t.lengths i),
              x.1 = (s₁ : ℂ) * tripodLegVec i → y.1 = (s₂ : ℂ) * tripodLegVec i → False) ∧
            (∀ z ∈ metricTripodOpenLegs t.lengths,
              t.immersion z = t.immersion x → z = x ∨ z = y)) := by rfl

private lemma openLegs_map_of_isometryEquiv {ℓ₁ ℓ₂ : Fin 3 → ℝ}
    (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i) (ψ : metricTripodGraph ℓ₁ ≃ᵢ metricTripodGraph ℓ₂)
    (h0 : ψ ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₁ i).le)⟩ =
      ⟨0, zero_mem_metricTripodGraph (fun i ↦ (h₂ i).le)⟩) (x : metricTripodGraph ℓ₁) :
    ψ x ∈ metricTripodOpenLegs ℓ₂ ↔ x ∈ metricTripodOpenLegs ℓ₁ := by
  obtain ⟨σ, hlen, hψ_map⟩ := perm_of_isometryEquiv_metricTripodGraph h₁ h₂ ψ h0
  rw [mem_metricTripodOpenLegs_iff_exists_Ioo h₁, mem_metricTripodOpenLegs_iff_exists_Ioo h₂]
  refine ⟨fun ⟨j, s, hs, hy⟩ ↦ ?_, fun ⟨i, s, hs, hx⟩ ↦ ⟨σ i, s, by rwa [← hlen i], by
    rw [show x = ⟨_, mem_metricTripodGraph_iff.mpr ⟨i, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩⟩ from
      Subtype.ext hx, hψ_map i s ⟨hs.1.le, hs.2.le⟩]⟩⟩
  have hs' : s ∈ Set.Icc 0 (ℓ₁ (σ.symm j)) :=
    ⟨hs.1.le, by rw [hlen (σ.symm j), σ.apply_symm_apply]; exact hs.2.le⟩
  have hmap := hψ_map (σ.symm j) s hs'; rw [σ.apply_symm_apply] at hmap
  exact ⟨σ.symm j, s, by simpa [hlen (σ.symm j)] using hs,
    congrArg Subtype.val (ψ.injective (Subtype.ext (hy.trans hmap.symm)))⟩

private lemma transverse_imp_of_tripodEquiv {Λ : Submodule ℤ ℂ} {t₁ t₂ : ImmersedTripod Λ}
    (h : TripodEquiv t₁ t₂) (ht₁ : t₁.HasOnlyTransverseSelfIntersections) :
    t₂.HasOnlyTransverseSelfIntersections := by
  obtain ⟨ψ, h0, himm⟩ := h
  obtain ⟨σ, hlen, hψ_map⟩ :=
    perm_of_isometryEquiv_metricTripodGraph t₁.lengths_pos t₂.lengths_pos ψ h0
  have hback (y) (hy : y ∈ metricTripodOpenLegs t₂.lengths) :
      ψ.symm y ∈ metricTripodOpenLegs t₁.lengths := by
    rwa [← openLegs_map_of_isometryEquiv t₁.lengths_pos t₂.lengths_pos ψ h0, ψ.apply_symm_apply]
  have himm_symm (y) : t₂.immersion y = t₁.immersion (ψ.symm y) := by simpa using himm (ψ.symm y)
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at ht₁ ⊢
  obtain ⟨h0_ne, hopen_ne, hdouble⟩ := ht₁
  have hx₀ : t₂.immersion ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₂.lengths_pos i).le)⟩ =
      t₁.immersion ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₁.lengths_pos i).le)⟩ := by
    rw [← h0, himm]
  refine ⟨hx₀ ▸ h0_ne, fun y hy ↦ by rw [himm_symm y, hx₀]; exact hopen_ne _ (hback y hy),
    fun x hx y hy hxy heq ↦ ?_⟩
  obtain ⟨hnocol, hnotri⟩ := hdouble (ψ.symm x) (hback x hx) (ψ.symm y) (hback y hy)
    (fun hEq ↦ hxy (ψ.symm.injective hEq)) (by rwa [← himm_symm, ← himm_symm])
  refine ⟨fun j s₁ hs₁ s₂ hs₂ hxs₁ hys₂ ↦ ?_, fun z hz hzeq ↦
    (hnotri _ (hback z hz) (by rwa [← himm_symm, ← himm_symm])).imp
      (fun h ↦ ψ.symm.injective h) (fun h ↦ ψ.symm.injective h)⟩
  have hval (w) (s : ℝ) (hs : s ∈ Set.Ioo 0 (t₁.lengths (σ.symm j)))
      (hw : w.1 = (s : ℂ) * tripodLegVec j) :
      (ψ.symm w).1 = (s : ℂ) * tripodLegVec (σ.symm j) := by
    have hm := hψ_map (σ.symm j) s ⟨hs.1.le, hs.2.le⟩; rw [σ.apply_symm_apply j] at hm
    exact congrArg Subtype.val (ψ.symm_apply_eq.mpr (Subtype.ext (hm.trans hw.symm)).symm)
  exact hnocol (σ.symm j) s₁ (by simpa [hlen] using hs₁) s₂ (by simpa [hlen] using hs₂)
    (hval x s₁ (by simpa [hlen] using hs₁) hxs₁) (hval y s₂ (by simpa [hlen] using hs₂) hys₂)

/-- Geometric transverse self-intersection predicate on `TorusTripod Λ`. -/
def HasOnlyTransverseSelfIntersections {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : Prop :=
  Quotient.lift ImmersedTripod.HasOnlyTransverseSelfIntersections
    (fun _ _ h ↦ propext ⟨transverse_imp_of_tripodEquiv h,
      transverse_imp_of_tripodEquiv ((equivalence_tripodEquiv Λ).symm h)⟩) ⅄

/-- Representative characterization of `HasOnlyTransverseSelfIntersections`. -/
@[simp] theorem hasOnlyTransverseSelfIntersections_mk_iff {Λ : Submodule ℤ ℂ}
    (t : ImmersedTripod Λ) :
    HasOnlyTransverseSelfIntersections (Quotient.mk (tripodEquivSetoid Λ) t) ↔
      t.HasOnlyTransverseSelfIntersections := by rfl

private lemma selfIntersectionSet_sub_of_tripodEquiv {Λ : Submodule ℤ ℂ}
    {t₁ t₂ : ImmersedTripod Λ} (h : TripodEquiv t₁ t₂) :
    {q : FlatTorus Λ | ∃ x ∈ metricTripodOpenLegs t₁.lengths,
      ∃ y ∈ metricTripodOpenLegs t₁.lengths, x ≠ y ∧ t₁.immersion x = q ∧ t₁.immersion y = q} ⊆
    {q : FlatTorus Λ | ∃ x ∈ metricTripodOpenLegs t₂.lengths,
      ∃ y ∈ metricTripodOpenLegs t₂.lengths,
        x ≠ y ∧ t₂.immersion x = q ∧ t₂.immersion y = q} := by
  obtain ⟨ψ, h0, himm⟩ := h; rintro q ⟨x, hx, y, hy, hxy, rfl, hyeq⟩
  exact ⟨ψ x, (openLegs_map_of_isometryEquiv t₁.lengths_pos t₂.lengths_pos ψ h0 x).mpr hx,
    ψ y, (openLegs_map_of_isometryEquiv t₁.lengths_pos t₂.lengths_pos ψ h0 y).mpr hy,
    fun heq ↦ hxy (ψ.injective heq), himm x, (himm y).trans hyeq⟩

/-- Set of open-leg self-intersection points of `⅄` on `FlatTorus Λ`. -/
def selfIntersectionSet {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : Set (FlatTorus Λ) :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦
    {q : FlatTorus Λ | ∃ x ∈ metricTripodOpenLegs t.lengths,
      ∃ y ∈ metricTripodOpenLegs t.lengths, x ≠ y ∧ t.immersion x = q ∧ t.immersion y = q})
    (fun _ _ h ↦ Set.Subset.antisymm (selfIntersectionSet_sub_of_tripodEquiv h)
      (selfIntersectionSet_sub_of_tripodEquiv ((equivalence_tripodEquiv Λ).symm h))) ⅄

/-- Representative evaluation of `selfIntersectionSet`. -/
@[simp] theorem selfIntersectionSet_mk {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    selfIntersectionSet (Quotient.mk (tripodEquivSetoid Λ) t) =
      {q : FlatTorus Λ | ∃ x ∈ metricTripodOpenLegs t.lengths,
        ∃ y ∈ metricTripodOpenLegs t.lengths,
          x ≠ y ∧ t.immersion x = q ∧ t.immersion y = q} := by rfl

/-- Every self-intersection point lies in `⅄.image`. -/
theorem selfIntersectionSet_subset_image {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) :
    selfIntersectionSet ⅄ ⊆ ⅄.image := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  rintro q ⟨x, _, _, _, _, rfl, _⟩; rw [image_mk]; exact ⟨x, rfl⟩

/-- Under `HasOnlyTransverseSelfIntersections ⅄`, neither degree-`3` vertex is a double point. -/
theorem vertices_notMem_selfIntersectionSet {Λ : Submodule ℤ ℂ} {⅄ : TorusTripod Λ}
    (htr : HasOnlyTransverseSelfIntersections ⅄) :
    (0 : FlatTorus Λ) ∉ selfIntersectionSet ⅄ ∧ ⅄.tripodPoint ∉ selfIntersectionSet ⅄ := by
  induction ⅄ using Quotient.inductionOn with | h t =>
  rw [hasOnlyTransverseSelfIntersections_mk_iff,
    ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htr
  rw [selfIntersectionSet_mk, tripodPoint_mk]
  exact ⟨fun ⟨x, hx, _, _, _, hx0, _⟩ ↦ (htr.2.1 x hx).1 hx0,
    fun ⟨x, hx, _, _, _, hxp, _⟩ ↦ (htr.2.1 x hx).2 hxp⟩

end OpenLegsAndTransversality

section HexagonAndParallelograms

/-- Cast an integer lattice point `ℤ × ℤ` into `ℝ × ℝ`. -/
@[expose] def intVec2 (m : ℤ × ℤ) : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))

/-- Evaluation of `intVec2`. -/
@[simp] theorem intVec2_apply (m : ℤ × ℤ) : intVec2 m = ((m.1 : ℝ), (m.2 : ℝ)) := by rfl

/-- Standard reference triangle corners `(0, 0), (1, 0), (0, 1)` in `ℝ × ℝ`. -/
@[expose] def corner2 : Fin 3 → ℝ × ℝ | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1)

/-- Corner values of `corner2`. -/
@[simp] theorem corner2_zero : corner2 0 = (0, 0) := by rfl

/-- Corner `1` of `corner2`. -/
@[simp] theorem corner2_one : corner2 1 = (1, 0) := by rfl

/-- Corner `2` of `corner2`. -/
@[simp] theorem corner2_two : corner2 2 = (0, 1) := by rfl

/-- Leg direction vector from `p` to `corner2 i` in normalized lattice coordinates. -/
@[expose] def legVec2 (p : ℝ × ℝ) (i : Fin 3) : ℝ × ℝ := corner2 i - p

/-- Evaluation of `legVec2`. -/
@[simp] theorem legVec2_apply (p : ℝ × ℝ) (i : Fin 3) : legVec2 p i = corner2 i - p := by rfl

/-- Closed standard tripod centered at `p` with endpoints at `(0, 0), (1, 0), (0, 1)`. -/
@[expose] def stdTripod2 (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∃ i : Fin 3, ∃ r ∈ Set.Icc (0 : ℝ) 1, q = p + r • legVec2 p i}

/-- Definitional formula for `stdTripod2`. -/
theorem stdTripod2_def (p : ℝ × ℝ) : stdTripod2 p =
    {q : ℝ × ℝ | ∃ i : Fin 3, ∃ r ∈ Set.Icc (0 : ℝ) 1, q = p + r • legVec2 p i} := by rfl

/-- An integer strictly between `-1` and `1` in `ℝ` equals `0`. -/
theorem int_eq_zero_of_abs_lt_one {n : ℤ} (h1 : -1 < (n : ℝ)) (h2 : (n : ℝ) < 1) :
    n = 0 := by
  have : (-1 : ℤ) < n := by exact_mod_cast h1
  have : n < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- Open unit-square coordinate bounds along open tripod legs in `stdTripod2`. -/
theorem stdTripod2_coord_mem_Ioo {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) (i : Fin 3) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < (p + r • legVec2 p i).1 ∧ (p + r • legVec2 p i).1 < 1 ∧
      0 < (p + r • legVec2 p i).2 ∧ (p + r • legVec2 p i).2 < 1 := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    simp only [legVec2_apply, corner2_zero, corner2_one, corner2_two, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The standard tripod centered in the open unit simplex embeds modulo `ℤ × ℤ`. -/
theorem stdTripod2_embedded_mod_int {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) {i j : Fin 3} {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) {m : ℤ × ℤ}
    (hm : (p + r • legVec2 p i) - (p + u • legVec2 p j) = intVec2 m) :
    (r = 0 ∧ u = 0) ∨ (i = j ∧ r = u) := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := stdTripod2_coord_mem_Ioo hs₁ hs₂ hs₀ i hr0 hr1
  obtain ⟨ux0, ux1, uy0, uy1⟩ := stdTripod2_coord_mem_Ioo hs₁ hs₂ hs₀ j hu0 hu1
  have hm1 := (congrArg Prod.fst hm).symm; have hm2 := (congrArg Prod.snd hm).symm
  dsimp [intVec2] at hm1 hm2 hx0 hx1 hy0 hy1 ux0 ux1 uy0 uy1
  have hm1_0 : m.1 = 0 := int_eq_zero_of_abs_lt_one (by linarith) (by linarith)
  have hm2_0 : m.2 = 0 := int_eq_zero_of_abs_lt_one (by linarith) (by linarith)
  rw [hm1_0, Int.cast_zero] at hm1; rw [hm2_0, Int.cast_zero] at hm2
  fin_cases i <;> fin_cases j <;> simp [legVec2, corner2] at hm1 hm2 <;>
    first
    | exact Or.inl ⟨by nlinarith, by nlinarith⟩
    | (rcases eq_or_lt_of_le hr0 with rfl | _
       · exact Or.inl ⟨rfl, by nlinarith⟩
       · exact Or.inr ⟨rfl, by nlinarith⟩)

/-- Three linear functionals defining the fundamental hexagon tiling of `ℝ × ℝ \ (ℤ² + Y)`. -/
def hexF (p : ℝ × ℝ) : Fin 3 → (ℝ × ℝ) →ₗ[ℝ] ℝ
  | 0 => p.2 • LinearMap.fst ℝ ℝ ℝ - p.1 • LinearMap.snd ℝ ℝ ℝ
  | 1 => p.2 • LinearMap.fst ℝ ℝ ℝ + (1 - p.1) • LinearMap.snd ℝ ℝ ℝ
  | 2 => (1 - p.2) • LinearMap.fst ℝ ℝ ℝ + p.1 • LinearMap.snd ℝ ℝ ℝ

/-- Evaluation of `hexF p 0`. -/
theorem hexF_zero_apply (p q : ℝ × ℝ) : hexF p 0 q = p.2 * q.1 - p.1 * q.2 := by simp [hexF]

/-- Evaluation of `hexF p 1`. -/
theorem hexF_one_apply (p q : ℝ × ℝ) : hexF p 1 q = p.2 * q.1 + (1 - p.1) * q.2 := by
  simp [hexF]

/-- Evaluation of `hexF p 2`. -/
theorem hexF_two_apply (p q : ℝ × ℝ) : hexF p 2 q = (1 - p.2) * q.1 + p.1 * q.2 := by
  simp [hexF]

/-- Linear syzygy and coordinate recovery identities among `hexF p 0, 1, 2`. -/
theorem hexF_rel (p q : ℝ × ℝ) :
    (1 - p.1 - p.2) * hexF p 0 q = p.2 * hexF p 2 q - p.1 * hexF p 1 q ∧
      hexF p 1 q - hexF p 0 q = q.2 ∧ hexF p 2 q + hexF p 0 q = q.1 := by
  rw [hexF_zero_apply, hexF_one_apply, hexF_two_apply]; exact ⟨by ring, by ring, by ring⟩

/-- Lower bounds of the open hexagon `hexRegion p` in the three `hexF` coordinates. -/
def hexLower (p : ℝ × ℝ) : Fin 3 → ℝ | 0 => -p.1 | 1 => p.2 | 2 => p.1

/-- Values of `hexLower`. -/
@[simp] theorem hexLower_zero (p : ℝ × ℝ) : hexLower p 0 = -p.1 := by rfl

/-- Value of `hexLower` at `1`. -/
@[simp] theorem hexLower_one (p : ℝ × ℝ) : hexLower p 1 = p.2 := by rfl

/-- Value of `hexLower` at `2`. -/
@[simp] theorem hexLower_two (p : ℝ × ℝ) : hexLower p 2 = p.1 := by rfl

/-- Upper bounds of the open hexagon `hexRegion p` in the three `hexF` coordinates. -/
def hexUpper (p : ℝ × ℝ) : Fin 3 → ℝ | 0 => p.2 | 1 => 1 - p.1 + p.2 | 2 => 1 - p.2 + p.1

/-- Value of `hexUpper` at `0`. -/
@[simp] theorem hexUpper_zero (p : ℝ × ℝ) : hexUpper p 0 = p.2 := by rfl

/-- Value of `hexUpper` at `1`. -/
@[simp] theorem hexUpper_one (p : ℝ × ℝ) : hexUpper p 1 = 1 - p.1 + p.2 := by rfl

/-- Value of `hexUpper` at `2`. -/
@[simp] theorem hexUpper_two (p : ℝ × ℝ) : hexUpper p 2 = 1 - p.2 + p.1 := by rfl

/-- Fundamental open convex hexagon in `ℝ × ℝ \ (ℤ² + stdTripod2 p)`. -/
@[expose] def hexRegion (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | ∀ j : Fin 3, hexLower p j < hexF p j q ∧ hexF p j q < hexUpper p j}

/-- Membership characterization of `hexRegion`. -/
@[simp] theorem mem_hexRegion_iff {p q : ℝ × ℝ} :
    q ∈ hexRegion p ↔ ∀ j : Fin 3, hexLower p j < hexF p j q ∧ hexF p j q < hexUpper p j := by
  rfl

private lemma hexRegion_eq_iInter (p : ℝ × ℝ) :
    hexRegion p = ⋂ j : Fin 3, (hexF p j) ⁻¹' Set.Ioo (hexLower p j) (hexUpper p j) := by
  ext; simp [hexRegion]

/-- `hexRegion p` is open in `ℝ × ℝ`. -/
theorem isOpen_hexRegion (p : ℝ × ℝ) : IsOpen (hexRegion p) :=
  hexRegion_eq_iInter p ▸ isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage (hexF p j).continuous_of_finiteDimensional

/-- `hexRegion p` is convex in `ℝ × ℝ`. -/
theorem convex_hexRegion (p : ℝ × ℝ) : Convex ℝ (hexRegion p) :=
  hexRegion_eq_iInter p ▸ convex_iInter fun j ↦ (convex_Ioo _ _).linear_preimage (hexF p j)

private lemma hexRegion_coord_bounds {p q : ℝ × ℝ} (hq : q ∈ hexRegion p) :
    0 < q.1 ∧ q.1 < 1 + p.1 ∧ 0 < q.2 ∧ q.2 < 1 + p.2 := by
  have ⟨h0a, h0b⟩ := hq 0; have ⟨h1a, h1b⟩ := hq 1; have ⟨h2a, h2b⟩ := hq 2
  dsimp [hexLower, hexUpper] at h0a h0b h1a h1b h2a h2b
  obtain ⟨_, hy, hx⟩ := hexF_rel p q
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Integer translates of `hexRegion p` are pairwise disjoint. -/
theorem hexRegion_disjoint_int {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) {q : ℝ × ℝ} {m₁ m₂ : ℤ × ℤ}
    (hq₁ : q - intVec2 m₁ ∈ hexRegion p) (hq₂ : q - intVec2 m₂ ∈ hexRegion p) :
    m₁ = m₂ := by
  let x := q - intVec2 m₁; let k : ℤ × ℤ := (m₁.1 - m₂.1, m₁.2 - m₂.2)
  have hx₂ : x + intVec2 k ∈ hexRegion p := by convert hq₂ using 1; ext <;> simp [x, k, intVec2]
  obtain ⟨bx0, bx1, by0, by1⟩ := hexRegion_coord_bounds hq₁
  obtain ⟨cx0, cx1, cy0, cy1⟩ := hexRegion_coord_bounds hx₂
  have hk1_lt2 : (-2 : ℤ) < k.1 ∧ k.1 < 2 :=
    ⟨by exact_mod_cast (by dsimp [intVec2] at cx0; linarith : (-2 : ℝ) < k.1),
     by exact_mod_cast (by dsimp [intVec2] at cx1; linarith : (k.1 : ℝ) < 2)⟩
  have hk2_lt2 : (-2 : ℤ) < k.2 ∧ k.2 < 2 :=
    ⟨by exact_mod_cast (by dsimp [intVec2] at cy0; linarith : (-2 : ℝ) < k.2),
     by exact_mod_cast (by dsimp [intVec2] at cy1; linarith : (k.2 : ℝ) < 2)⟩
  have ⟨g0a, g0b⟩ := hx₂ 0; have ⟨g1a, g1b⟩ := hx₂ 1; have ⟨g2a, g2b⟩ := hx₂ 2
  have ⟨f0a, f0b⟩ := hq₁ 0; have ⟨f1a, f1b⟩ := hq₁ 1; have ⟨f2a, f2b⟩ := hq₁ 2
  dsimp [hexLower, hexUpper] at f0a f0b f1a f1b f2a f2b g0a g0b g1a g1b g2a g2b
  rw [map_add, hexF_zero_apply p (intVec2 k)] at g0a g0b
  rw [map_add, hexF_one_apply p (intVec2 k)] at g1a g1b
  rw [map_add, hexF_two_apply p (intVec2 k)] at g2a g2b
  dsimp only [intVec2] at g0a g0b g1a g1b g2a g2b
  have hk0 : k = (0, 0) := by
    rcases (by omega : k.1 = -1 ∨ k.1 = 0 ∨ k.1 = 1) with hk1 | hk1 | hk1 <;>
      rcases (by omega : k.2 = -1 ∨ k.2 = 0 ∨ k.2 = 1) with hk2 | hk2 | hk2 <;>
      rw [hk1, hk2] at g0a g0b g1a g1b g2a g2b <;> norm_num at g0a g0b g1a g1b g2a g2b <;>
      first | exact Prod.ext hk1 hk2 | (exfalso; linarith)
  ext <;> [have := congrArg Prod.fst hk0; have := congrArg Prod.snd hk0] <;>
    (dsimp [k] at this; omega)

private lemma hexRegion_disjoint_stdTripod2 {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) {q : ℝ × ℝ} (hq : q ∈ hexRegion p) (m : ℤ × ℤ) :
    q - intVec2 m ∉ stdTripod2 p := by
  rintro ⟨i, r, ⟨hr0, hr1⟩, heq⟩
  obtain ⟨bx0, bx1, by0, by1⟩ := hexRegion_coord_bounds hq
  have hpr : 0 ≤ (p + r • legVec2 p i).1 ∧ (p + r • legVec2 p i).1 ≤ 1 ∧
      0 ≤ (p + r • legVec2 p i).2 ∧ (p + r • legVec2 p i).2 ≤ 1 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp only [legVec2_apply, corner2_zero, corner2_one, corner2_two, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hx_eq := congrArg Prod.fst heq; have hy_eq := congrArg Prod.snd heq
  dsimp [intVec2] at hx_eq hy_eq hpr
  have hm1_b : (-1 : ℤ) < m.1 ∧ m.1 < 2 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < m.1),
     by exact_mod_cast (by linarith : (m.1 : ℝ) < 2)⟩
  have hm2_b : (-1 : ℤ) < m.2 ∧ m.2 < 2 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < m.2),
     by exact_mod_cast (by linarith : (m.2 : ℝ) < 2)⟩
  have ⟨f0a, f0b⟩ := hq 0; have ⟨f1a, f1b⟩ := hq 1; have ⟨f2a, f2b⟩ := hq 2
  dsimp [hexLower, hexUpper] at f0a f0b f1a f1b f2a f2b
  rw [eq_add_of_sub_eq' heq] at f0a f0b f1a f1b f2a f2b
  fin_cases i <;> rcases (by omega : m.1 = 0 ∨ m.1 = 1) with hm1 | hm1 <;>
    rcases (by omega : m.2 = 0 ∨ m.2 = 1) with hm2 | hm2 <;>
    simp [intVec2, hm1, hm2, hexF, legVec2, corner2] at f0a f0b f1a f1b f2a f2b <;> nlinarith

/-- Recovery of leg `1` parameterization from `hexF p 1 q = p.2`. -/
theorem leg1_of_hexF {p q : ℝ × ℝ} (hs₂ : 0 < p.2) (h1 : hexF p 1 q = p.2) :
    q = p + (hexF p 0 q / p.2) • legVec2 p 1 := by
  rw [hexF_one_apply] at h1; rw [hexF_zero_apply]
  ext <;> simp [legVec2, corner2]
  · field_simp [hs₂.ne']; linear_combination p.1 * h1
  · field_simp [hs₂.ne']; linear_combination h1

/-- Recovery of leg `2` parameterization from `hexF p 2 q = p.1`. -/
theorem leg2_of_hexF {p q : ℝ × ℝ} (hs₁ : 0 < p.1) (h2 : hexF p 2 q = p.1) :
    q = p + (-hexF p 0 q / p.1) • legVec2 p 2 := by
  rw [hexF_two_apply] at h2; rw [hexF_zero_apply]
  ext <;> simp [legVec2, corner2]
  · field_simp [hs₁.ne']; linear_combination h2
  · field_simp [hs₁.ne']; linear_combination p.2 * h2

/-- Recovery of leg `0` parameterization along integer-shifted boundary faces of `hexRegion p`. -/
theorem leg0_shift_of_hexF {p q : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2) :
    (hexF p 0 q = -p.1 →
      q - intVec2 (0, 1) = p + ((1 - p.1 + p.2 - hexF p 1 q) / p.2) • legVec2 p 0) ∧
    (hexF p 0 q = p.2 →
      q - intVec2 (1, 0) = p + ((1 - p.2 + p.1 - hexF p 2 q) / p.1) • legVec2 p 0) := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;>
    [rw [hexF_zero_apply] at h0; rw [hexF_zero_apply] at h0] <;>
    [rw [hexF_one_apply]; rw [hexF_two_apply]] <;>
    (ext <;> simp [intVec2, legVec2, corner2])
  · field_simp [hs₂.ne']; linear_combination (1 - p.1) * h0
  · field_simp [hs₂.ne']; linear_combination -h0
  · field_simp [hs₁.ne']; linear_combination h0
  · field_simp [hs₁.ne']; linear_combination -(1 - p.2) * h0

/-- `ℤ × ℤ`-translates of `hexRegion p` tile `(ℝ × ℝ) \ (ℤ² + stdTripod2 p)` uniquely. -/
theorem hexRegion_tiling_iff {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) (q : ℝ × ℝ) :
    (∀ m : ℤ × ℤ, q - intVec2 m ∉ stdTripod2 p) ↔
      ∃! m : ℤ × ℤ, q - intVec2 m ∈ hexRegion p := by
  constructor
  · intro hnot
    let k₀ : ℤ × ℤ := (⌊q.1⌋, ⌊q.2⌋); let a : ℝ × ℝ := q - intVec2 k₀
    have ha0 : 0 ≤ a.1 ∧ a.1 < 1 := ⟨sub_nonneg.mpr (Int.floor_le q.1), Int.fract_lt_one q.1⟩
    have ha1 : 0 ≤ a.2 ∧ a.2 < 1 := ⟨sub_nonneg.mpr (Int.floor_le q.2), Int.fract_lt_one q.2⟩
    have ha_not0 : a ∉ stdTripod2 p := fun hn ↦ hnot k₀ (by simpa [a])
    have hf_rel := hexF_rel p a
    have hf0_b : -p.1 < hexF p 0 a ∧ hexF p 0 a < p.2 := by
      rw [hexF_zero_apply]; exact ⟨by nlinarith, by nlinarith⟩
    have hf1_u : hexF p 1 a < 1 - p.1 + p.2 := by rw [hexF_one_apply]; nlinarith
    have hf2_u : hexF p 2 a < 1 - p.2 + p.1 := by rw [hexF_two_apply]; nlinarith
    have hex_shift (m : ℤ × ℤ) :
        hexF p 0 (a - intVec2 m) = hexF p 0 a - (p.2 * m.1 - p.1 * m.2) ∧
        hexF p 1 (a - intVec2 m) = hexF p 1 a - (p.2 * m.1 + (1 - p.1) * m.2) ∧
        hexF p 2 (a - intVec2 m) = hexF p 2 a - ((1 - p.2) * m.1 + p.1 * m.2) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [map_sub] <;>
        [rw [hexF_zero_apply p (intVec2 m)]; rw [hexF_one_apply p (intVec2 m)];
          rw [hexF_two_apply p (intVec2 m)]] <;> rfl
    have hex_neg (hf0_neg : hexF p 0 a < 0) (hf2 : hexF p 2 a ≤ p.1) :
        a - intVec2 (-1, 0) ∈ hexRegion p := by
      have hf2_lt : hexF p 2 a < p.1 := lt_of_le_of_ne hf2 fun heq2 ↦ ha_not0 ⟨2,
        -hexF p 0 a / p.1, ⟨div_nonneg (by linarith) hs₁.le, (div_le_one hs₁).mpr (by linarith)⟩,
        leg2_of_hexF hs₁ heq2⟩
      have ha2_pos : 0 < a.2 := by rw [hexF_zero_apply] at hf0_neg; nlinarith
      have hf1_pos : 0 < hexF p 1 a := by rw [hexF_one_apply]; nlinarith
      have hf1_lt : hexF p 1 a < 1 - p.1 := by nlinarith [hf_rel.1]
      obtain ⟨s0, s1, s2⟩ := hex_shift (-1, 0)
      intro j; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [hexLower_zero, hexUpper_zero, s0]; push_cast; exact ⟨by linarith, by linarith⟩
      · rw [hexLower_one, hexUpper_one, s1]; push_cast; exact ⟨by linarith, by linarith⟩
      · rw [hexLower_two, hexUpper_two, s2]; push_cast; exact ⟨by linarith, by linarith⟩
    suffices hex : ∃ n : ℤ × ℤ, a - intVec2 n ∈ hexRegion p by
      obtain ⟨n, hn⟩ := hex
      have hkn : q - intVec2 (k₀.1 + n.1, k₀.2 + n.2) ∈ hexRegion p := by
        convert hn using 1; ext <;> simp [a, intVec2] <;> ring
      exact ⟨(k₀.1 + n.1, k₀.2 + n.2), hkn,
        fun m' hm' ↦ hexRegion_disjoint_int hs₁ hs₂ hs₀ hm' hkn⟩
    by_cases hf1 : p.2 < hexF p 1 a
    · by_cases hf2 : p.1 < hexF p 2 a
      · refine ⟨(0, 0), fun j ↦ ?_⟩
        rw [show a - intVec2 (0, 0) = a by ext <;> simp [intVec2]]
        exact match j with | 0 => hf0_b | 1 => ⟨hf1, hf1_u⟩ | 2 => ⟨hf2, hf2_u⟩
      · push Not at hf2; exact ⟨(-1, 0), hex_neg (by nlinarith [hf_rel.1]) hf2⟩
    · push Not at hf1
      rcases lt_trichotomy (hexF p 0 a) 0 with hf0_neg | hf0_zero | hf0_pos
      · exact ⟨(-1, 0), hex_neg hf0_neg (by nlinarith [hf_rel.1])⟩
      · exfalso
        refine ha_not0 ⟨0, 1 - hexF p 1 a / p.2, ⟨sub_nonneg.mpr ((div_le_one hs₂).mpr hf1),
          by have : 0 ≤ hexF p 1 a := by rw [hexF_one_apply]; nlinarith
             linarith [div_nonneg this hs₂.le]⟩, ?_⟩
        rw [hexF_zero_apply] at hf0_zero; rw [hexF_one_apply]
        ext <;> simp only [legVec2_apply, corner2_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
          (field_simp [hs₂.ne']; nlinarith)
      · have hf1_lt : hexF p 1 a < p.2 := lt_of_le_of_ne hf1 fun heq1 ↦ ha_not0 ⟨1,
          hexF p 0 a / p.2, ⟨div_nonneg hf0_pos.le hs₂.le, (div_le_one hs₂).mpr (by linarith)⟩,
          leg1_of_hexF hs₂ heq1⟩
        have ha1_pos : 0 < a.1 := by rw [hexF_zero_apply] at hf0_pos; nlinarith
        have hf2_pos : 0 < hexF p 2 a := by rw [hexF_two_apply]; nlinarith
        have hf2_lt : hexF p 2 a < 1 - p.2 := by nlinarith [hf_rel.1]
        obtain ⟨s0, s1, s2⟩ := hex_shift (0, -1)
        refine ⟨(0, -1), fun j ↦ ?_⟩
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · rw [hexLower_zero, hexUpper_zero, s0]; push_cast; exact ⟨by linarith, by linarith⟩
        · rw [hexLower_one, hexUpper_one, s1]; push_cast; exact ⟨by linarith, by linarith⟩
        · rw [hexLower_two, hexUpper_two, s2]; push_cast; exact ⟨by linarith, by linarith⟩
  · rintro ⟨m, hm, _⟩ m' hm'
    exact hexRegion_disjoint_stdTripod2 hs₁ hs₂ hs₀ hm (m'.1 - m.1, m'.2 - m.2)
      (by convert hm' using 1; ext <;> simp [intVec2])

/-- Cyclic successor on `Fin 3`. -/
@[expose] def nextFin3 : Fin 3 → Fin 3 | 0 => 1 | 1 => 2 | 2 => 0

/-- Cyclic successor at `0`. -/
@[simp] theorem nextFin3_zero : nextFin3 0 = 1 := by rfl

/-- Cyclic successor at `1`. -/
@[simp] theorem nextFin3_one : nextFin3 1 = 2 := by rfl

/-- Cyclic successor at `2`. -/
@[simp] theorem nextFin3_two : nextFin3 2 = 0 := by rfl

private def cyclicShiftInt : Fin 3 → ℤ × ℤ | 0 => (-1, 0) | 1 => (0, -1) | 2 => (0, 0)

private lemma parallelogram_in_hexRegion_and_sector {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) (k : Fin 3) {r u : ℝ} (hr : r ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1) :
    let q := (p + (r • legVec2 p k - u • legVec2 p (nextFin3 k))) - intVec2 (cyclicShiftInt k)
    q ∈ hexRegion p ∧ match k with
      | 0 => 0 < hexF p 0 q ∧ hexF p 1 q < 2 * p.2
      | 1 => 2 * p.2 < hexF p 1 q ∧ 2 * p.1 < hexF p 2 q
      | 2 => hexF p 0 q < 0 ∧ hexF p 2 q < 2 * p.1 := by
  obtain ⟨hr0, hr1⟩ := hr; obtain ⟨hu0, hu1⟩ := hu
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [hexLower_zero, hexLower_one, hexLower_two, hexUpper_zero, hexUpper_one,
        hexUpper_two, nextFin3_zero, nextFin3_one, nextFin3_two, intVec2_apply, cyclicShiftInt,
        legVec2_apply, corner2_zero, corner2_one, corner2_two, map_sub, map_add, map_smul,
        smul_eq_mul, hexF_zero_apply, hexF_one_apply, hexF_two_apply, Int.cast_neg, Int.cast_one,
        Int.cast_zero];
       exact ⟨by nlinarith, by nlinarith⟩)
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [nextFin3_zero, nextFin3_one, nextFin3_two, intVec2_apply, cyclicShiftInt,
        legVec2_apply, corner2_zero, corner2_one, corner2_two, map_sub, map_add, map_smul,
        smul_eq_mul, hexF_zero_apply, hexF_one_apply, hexF_two_apply, Int.cast_neg, Int.cast_one,
        Int.cast_zero];
       exact ⟨by nlinarith, by nlinarith⟩)

/-- Unique cyclic parallelogram decomposition for lattice coset representatives disjoint from
`stdTripod2`. -/
theorem existsUnique_cyclic_parallelogram {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) {δ : ℝ × ℝ}
    (hδ_pos : ∀ m : ℤ × ℤ, (p + δ) - intVec2 m ∉ stdTripod2 p)
    (hδ_neg : ∀ m : ℤ × ℤ, (p - δ) - intVec2 m ∉ stdTripod2 p) :
    ∃! x : Fin 3 × (ℤ × ℤ) × ℝ × ℝ,
      x.2.2.1 ∈ Set.Ioo 0 1 ∧ x.2.2.2 ∈ Set.Ioo 0 1 ∧
        δ - intVec2 x.2.1 =
          x.2.2.1 • legVec2 p x.1 - x.2.2.2 • legVec2 p (nextFin3 x.1) := by
  obtain ⟨m₀, hm₀, hm₀_uniq⟩ := (hexRegion_tiling_iff hs₁ hs₂ hs₀ (p + δ)).mp hδ_pos
  let q := (p + δ) - intVec2 m₀
  have ⟨f0a, f0b⟩ := hm₀ 0; have ⟨f1a, f1b⟩ := hm₀ 1; have ⟨f2a, f2b⟩ := hm₀ 2
  dsimp [hexLower, hexUpper] at f0a f0b f1a f1b f2a f2b
  have hrel := hexF_rel p q; have hs0_pos : 0 < 1 - p.1 - p.2 := by linarith
  have hrel_shift : (1 - p.1 - p.2) * hexF p 0 q =
      p.2 * (hexF p 2 q - 2 * p.1) - p.1 * (hexF p 1 q - 2 * p.2) := by linarith [hrel.1]
  have hnot_neg (m : ℤ × ℤ) (i : Fin 3) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (heq : q - p - intVec2 m = -u • legVec2 p i) : False :=
    hδ_neg (-m₀.1 - m.1, -m₀.2 - m.2) ⟨i, u, hu, by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      ext <;> dsimp [q, intVec2] at h1 h2 ⊢ <;> push_cast <;> linarith⟩
  let Sol := ∃ k : Fin 3, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
    q - p + intVec2 (cyclicShiftInt k) = r • legVec2 p k - u • legVec2 p (nextFin3 k)
  have case0 (h0 : 0 < hexF p 0 q) (h1 : hexF p 1 q < 2 * p.2) : Sol :=
    ⟨0, 2 - hexF p 1 q / p.2, ⟨by rw [sub_pos, div_lt_iff₀ hs₂]; linarith,
      by linarith [(lt_div_iff₀ hs₂).mpr (by linarith : 1 * p.2 < hexF p 1 q)]⟩,
      1 - hexF p 0 q / p.2,
      ⟨sub_pos.mpr ((div_lt_one hs₂).mpr f0b), by linarith [div_pos h0 hs₂]⟩,
      by rw [hexF_zero_apply, hexF_one_apply]; ext <;>
        simp only [nextFin3_zero, intVec2_apply, cyclicShiftInt, legVec2_apply, corner2_zero,
          corner2_one, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
        (field_simp [hs₂.ne']; ring)⟩
  have case1 (h1 : 2 * p.2 < hexF p 1 q) (h2 : 2 * p.1 < hexF p 2 q) : Sol :=
    ⟨1, (hexF p 2 q - 2 * p.1) / (1 - p.1 - p.2),
      ⟨div_pos (by linarith) hs0_pos, (div_lt_one hs0_pos).mpr (by linarith)⟩,
      (1 - p.1 + p.2 - hexF p 1 q) / (1 - p.1 - p.2),
      ⟨div_pos (by linarith) hs0_pos, (div_lt_one hs0_pos).mpr (by linarith)⟩,
      by rw [hexF_one_apply, hexF_two_apply]; ext <;>
        simp only [nextFin3_one, intVec2_apply, cyclicShiftInt, legVec2_apply, corner2_one,
          corner2_two, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
        (field_simp [hs0_pos.ne']; ring)⟩
  have case2 (h0 : hexF p 0 q < 0) (h2 : hexF p 2 q < 2 * p.1) : Sol :=
    ⟨2, -hexF p 0 q / p.1, ⟨div_pos (by linarith) hs₁, (div_lt_one hs₁).mpr (by linarith)⟩,
      hexF p 2 q / p.1 - 1, ⟨by rw [sub_pos, lt_div_iff₀ hs₁]; linarith,
        by rw [sub_lt_iff_lt_add, div_lt_iff₀ hs₁]; linarith⟩,
      by rw [hexF_zero_apply, hexF_two_apply]; ext <;>
        simp only [nextFin3_two, intVec2_apply, cyclicShiftInt, legVec2_apply, corner2_two,
          corner2_zero, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, smul_eq_mul, Int.cast_zero] <;>
        (field_simp [hs₁.ne']; ring)⟩
  have hexists : Sol := by
    rcases lt_trichotomy (hexF p 0 q) 0 with h0_lt | h0_eq | h0_gt
    · rcases lt_trichotomy (hexF p 2 q) (2 * p.1) with h2_lt | h2_eq | h2_gt
      · exact case2 h0_lt h2_lt
      · exfalso; refine hnot_neg (0, 1) 2 (1 + hexF p 0 q / p.1)
          ⟨by linarith [(lt_div_iff₀ hs₁).mpr (by linarith : (-1) * p.1 < hexF p 0 q)],
           by linarith [div_neg_of_neg_of_pos h0_lt hs₁]⟩ ?_
        have hq1 : 2 * p.1 + (p.2 * q.1 - p.1 * q.2) = q.1 := by
          rw [← hexF_zero_apply]; linarith [hrel.2.2, h2_eq]
        rw [hexF_zero_apply]; ext <;> simp [intVec2, legVec2, corner2]
        · field_simp [hs₁.ne']; linear_combination -hq1
        · field_simp [hs₁.ne']; linear_combination -p.2 * hq1
      · exact case1 (by nlinarith [hrel_shift]) h2_gt
    · by_cases h1 : 2 * p.2 < hexF p 1 q
      · exact case1 h1 (by nlinarith [hrel_shift])
      · exfalso; push Not at h1
        refine hnot_neg (0, 0) 0 (hexF p 1 q / p.2 - 1)
          ⟨by linarith [(lt_div_iff₀ hs₂).mpr (by linarith : 1 * p.2 < hexF p 1 q)],
           by linarith [(div_le_iff₀ hs₂).mpr h1]⟩ ?_
        have hq2 : hexF p 1 q = q.2 := by linarith [hrel.2.1, h0_eq]
        rw [hexF_zero_apply] at h0_eq; rw [hq2]
        ext <;> simp [intVec2, legVec2, corner2] <;> field_simp [hs₂.ne'] <;>
          [linear_combination h0_eq; ring]
    · rcases lt_trichotomy (hexF p 1 q) (2 * p.2) with h1_lt | h1_eq | h1_gt
      · exact case0 h0_gt h1_lt
      · exfalso; refine hnot_neg (1, 0) 1 (1 - hexF p 0 q / p.2)
          ⟨by linarith [(div_lt_one hs₂).mpr f0b], by linarith [div_pos h0_gt hs₂]⟩ ?_
        have hq2 : 2 * p.2 - (p.2 * q.1 - p.1 * q.2) = q.2 := by
          rw [← hexF_zero_apply]; linarith [hrel.2.1, h1_eq]
        rw [hexF_zero_apply]; ext <;> simp [intVec2, legVec2, corner2]
        · field_simp [hs₂.ne']; linear_combination -p.1 * hq2
        · field_simp [hs₂.ne']; linear_combination -hq2
      · exact case1 h1_gt (by nlinarith [hrel_shift])
  obtain ⟨k, r, hr, u, hu, hku⟩ := hexists
  let m_ans : ℤ × ℤ := (m₀.1 - (cyclicShiftInt k).1, m₀.2 - (cyclicShiftInt k).2)
  refine ⟨(k, m_ans, r, u),
    ⟨hr, hu, by rw [← hku]; ext <;> simp [q, m_ans, intVec2] <;> ring⟩, ?_⟩
  rintro ⟨k', m', r', u'⟩ ⟨hr', hu', heq'⟩
  have hpar' := parallelogram_in_hexRegion_and_sector hs₁ hs₂ hs₀ k' hr' hu'
  have hpar := parallelogram_in_hexRegion_and_sector hs₁ hs₂ hs₀ k hr hu
  have hq_k' : (p + (r' • legVec2 p k' - u' • legVec2 p (nextFin3 k'))) -
      intVec2 (cyclicShiftInt k') =
      (p + δ) - intVec2 (m'.1 + (cyclicShiftInt k').1, m'.2 + (cyclicShiftInt k').2) := by
    rw [eq_add_of_sub_eq' heq']; ext <;> simp [intVec2] <;> ring
  have hq_k : (p + (r • legVec2 p k - u • legVec2 p (nextFin3 k))) -
      intVec2 (cyclicShiftInt k) = q := by
    ext <;> [have h := congrArg Prod.fst hku; have h := congrArg Prod.snd hku] <;>
      (dsimp at h ⊢; linarith)
  have hm_sum := hm₀_uniq (m'.1 + (cyclicShiftInt k').1, m'.2 + (cyclicShiftInt k').2)
    (by dsimp only []; rw [← hq_k']; exact hpar'.1)
  have hq_k'_eq_q : (p + (r' • legVec2 p k' - u' • legVec2 p (nextFin3 k'))) -
      intVec2 (cyclicShiftInt k') = q := by rw [hq_k', hm_sum]
  have hsec' := hpar'.2; rw [hq_k'_eq_q] at hsec'; have hsec := hpar.2; rw [hq_k] at hsec
  have hk_eq : k' = k := by
    fin_cases k' <;> fin_cases k <;> try rfl
    all_goals dsimp at hsec' hsec; exfalso; linarith
  subst hk_eq
  have hm'_eq : m' = m_ans := by
    ext <;> [have := congrArg Prod.fst hm_sum; have := congrArg Prod.snd hm_sum] <;>
      (dsimp [m_ans]; omega)
  subst hm'_eq
  have hru_eq : r' • legVec2 p k' - u' • legVec2 p (nextFin3 k') =
      r • legVec2 p k' - u • legVec2 p (nextFin3 k') := by
    have h1 := congrArg Prod.fst hq_k'_eq_q; have h2 := congrArg Prod.snd hq_k'_eq_q
    exact (Prod.ext (by dsimp at h1 ⊢; linarith) (by dsimp at h2 ⊢; linarith)).symm.trans hku
  have hd1 := congrArg Prod.fst hru_eq; have hd2 := congrArg Prod.snd hru_eq
  have hru : r' = r ∧ u' = u := by
    fin_cases k' <;> dsimp [nextFin3, legVec2, corner2] at hd1 hd2 <;>
      exact ⟨by nlinarith, by nlinarith⟩
  rw [hru.1, hru.2]

end HexagonAndParallelograms

end TorusTripod

end Papers.arxiv_2111_01891
