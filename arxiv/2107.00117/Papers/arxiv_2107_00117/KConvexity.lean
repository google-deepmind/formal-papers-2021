module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.PolarityHorizon
public import Mathlib.Analysis.Convex.Topology

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# $K$-Epigraphs, $K$-Convexity, $K$-Closedness, $\{0\}$-Convex Maps, and $K$-Minorants

This module formalizes $K$-epigraphs, $K$-convexity, $K$-closedness, affine and $\{0\}$-convex
maps, and $K$-minorants/$K$-majorants from Section 3, Section 3.1, and Section 4.2 of
`arXiv:2107.00117v1` under standard Lean axioms.

## Main declarations

- Extended maps: `domMap`, `graphMap`, `rangeMap`, `snd_image_graphMap_eq_rangeMap`,
  `extendFromDom`, `domMap_extendFromDom`, `rangeMap_extendFromDom_eq_range`, `liftTotal`.
- $K$-epigraphs, $K$-convexity, and $K$-closedness: `kEpigraph`, `kEpigraph_eq_graphMap_add`,
  `IsProperMap`, `kEpigraph_nonempty_iff_isProperMap`, `IsKConvex`, `IsKClosed`,
  `isKConvex_iff_secant`, `isKConvex_extendFromDom_iff`, `isKClosed_liftTotal_of_continuous`,
  `kEpigraph_mono`, `kEpigraph_ssubset_of_ssubset`, `eq_of_kEpigraph_eq`,
  `eq_of_kEpigraph_eq_closedConvexHull`, `kEpigraph_eq_add_of_subset`, `IsKConvex.mono`,
  `IsKClosed.isClosed_cone`, `IsKConvex.convex_cone`, `kEpigraph_eq_kEpigraph_iff`,
  `kEpigraph_iInter`, `isKClosed_iInter`, `isKConvex_iInter`, `isKConvex_iInter_iff`,
  `kEpigraph_sInter`, `isKClosed_sInter`, `isKConvex_sInter`, `isKConvex_sInter_iff`.
- Affine and $\{0\}$-convex maps: `IsAffineOn`, `isAffineOn_iff_exists_basepoint`,
  `isAffineOn_iff_exists_affineMap`, `isAffineOn_iff_combo`, `isKConvex_zero_extendFromDom_iff`,
  `isKConvex_zero_liftTotal_iff`.
- $K$-majorants and $K$-minorants: `IsKMajorantOn`, `IsKMinorantOn`, `IsKMinorant`.

## Source correspondence

- Section 3 (lines 471–562 and 657–676 of `arXiv:2107.00117v1`):
  Definition 8, Lemma 9, Lemma 10, Proposition 11, Proposition 12, and Lemma 15.
- Section 3.1 (lines 699–791 of `arXiv:2107.00117v1`): `IsAffineOn`,
  Lemma 17, Proposition 18, and Corollary 19.
- Section 4.2 (Definition 39, lines 1283–1301 of `arXiv:2107.00117v1`):
  `IsKMajorantOn`, `IsKMinorantOn`, `IsKMinorant`.

## Formalization Notes

None in this module (in Definition 39, line 1284, the clerical typo $K \subset \mathbb{E}_1$ for
the cone ordering differences in $\mathbb{E}_2$ is typed in $E_2$).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Extended vector-valued maps and domain extensions -/

section ExtendedMaps
variable {E₁ E₂ : Type*}

/-- The effective domain `{x | F x ≠ ⊤}` of `F : E₁ → WithTop E₂`. -/
def domMap (F : E₁ → WithTop E₂) : Set E₁ := {x | F x ≠ ⊤}
/-- Definitional equality for `domMap`. -/
lemma domMap_def (F : E₁ → WithTop E₂) : domMap F = {x | F x ≠ ⊤} := by rfl
@[simp, grind =] lemma mem_domMap_iff {F : E₁ → WithTop E₂} {x : E₁} :
    x ∈ domMap F ↔ F x ≠ ⊤ := by rfl
private theorem mem_domMap_iff_exists {F : E₁ → WithTop E₂} {x : E₁} :
    x ∈ domMap F ↔ ∃ y : E₂, F x = (y : WithTop E₂) :=
  WithTop.ne_top_iff_exists.trans (exists_congr fun _ ↦ eq_comm)

/-- The graph `{(x, y) | F x = y}` of `F : E₁ → WithTop E₂`. -/
def graphMap (F : E₁ → WithTop E₂) : Set (E₁ × E₂) := {p | F p.1 = (p.2 : WithTop E₂)}
/-- Definitional equality for `graphMap`. -/
lemma graphMap_def (F : E₁ → WithTop E₂) :
    graphMap F = {p | F p.1 = (p.2 : WithTop E₂)} := by rfl
@[simp, grind =] lemma mem_graphMap_iff {F : E₁ → WithTop E₂} {p : E₁ × E₂} :
    p ∈ graphMap F ↔ F p.1 = (p.2 : WithTop E₂) := by rfl

/-- The finite-value range `{y | ∃ x, F x = y}` of `F : E₁ → WithTop E₂`. -/
def rangeMap (F : E₁ → WithTop E₂) : Set E₂ := {y : E₂ | ∃ x, F x = (y : WithTop E₂)}
/-- Definitional equality for `rangeMap`. -/
lemma rangeMap_def (F : E₁ → WithTop E₂) :
    rangeMap F = {y : E₂ | ∃ x, F x = (y : WithTop E₂)} := by rfl
@[simp, grind =] lemma mem_rangeMap_iff {F : E₁ → WithTop E₂} {y : E₂} :
    y ∈ rangeMap F ↔ ∃ x, F x = (y : WithTop E₂) := by rfl
/-- Projecting `graphMap F` onto the second factor yields `rangeMap F`. -/
theorem snd_image_graphMap_eq_rangeMap (F : E₁ → WithTop E₂) :
    Prod.snd '' graphMap F = rangeMap F := by ext y; simp [Prod.exists]

/-- Extends `f : D → E₂` to `E₁ → WithTop E₂` by setting it to `⊤` outside `D`. -/
noncomputable def extendFromDom (D : Set E₁) (f : D → E₂) (x : E₁) : WithTop E₂ := by
  classical exact if hx : x ∈ D then (f ⟨x, hx⟩ : WithTop E₂) else ⊤
/-- Definitional equality for `extendFromDom`. -/
lemma extendFromDom_def (D : Set E₁) (f : D → E₂) :
    extendFromDom D f = fun x ↦
      have := Classical.propDecidable (x ∈ D)
      if hx : x ∈ D then (f ⟨x, hx⟩ : WithTop E₂) else ⊤ := by rfl
/-- Value of `extendFromDom D f` at `x ∈ D`. -/
theorem extendFromDom_apply_of_mem {D : Set E₁} (f : D → E₂) {x : E₁} (hx : x ∈ D) :
    extendFromDom D f x = (f ⟨x, hx⟩ : WithTop E₂) := by
  rw [extendFromDom_def]; dsimp only; split_ifs; rfl
/-- Value of `extendFromDom D f` at `x ∉ D`. -/
theorem extendFromDom_apply_of_notMem {D : Set E₁} (f : D → E₂) {x : E₁} (hx : x ∉ D) :
    extendFromDom D f x = ⊤ := by rw [extendFromDom_def]; dsimp only; split_ifs; rfl
@[simp] private theorem extendFromDom_eq_coe_iff {D : Set E₁} {f : D → E₂} {x : E₁} {y : E₂} :
    extendFromDom D f x = (y : WithTop E₂) ↔ ∃ hx : x ∈ D, f ⟨x, hx⟩ = y := by
  by_cases hx : x ∈ D
  · rw [extendFromDom_apply_of_mem f hx, WithTop.coe_inj]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [extendFromDom_apply_of_notMem f hx, hx]
@[simp] theorem domMap_extendFromDom (D : Set E₁) (f : D → E₂) :
    domMap (extendFromDom D f) = D := by
  ext x; by_cases hx : x ∈ D <;>
    simp [hx, extendFromDom_apply_of_mem, extendFromDom_apply_of_notMem]
/-- Membership in `graphMap (extendFromDom D f)`. -/
theorem mem_graphMap_extendFromDom_iff {D : Set E₁} {f : D → E₂} {p : E₁ × E₂} :
    p ∈ graphMap (extendFromDom D f) ↔ ∃ hx : p.1 ∈ D, f ⟨p.1, hx⟩ = p.2 := by simp
/-- The finite-value range of `extendFromDom D f` equals `Set.range f`. -/
theorem rangeMap_extendFromDom_eq_range (D : Set E₁) (f : D → E₂) :
    rangeMap (extendFromDom D f) = Set.range f := by ext y; simp [Subtype.exists]

/-- Lifts a total map `f : E₁ → E₂` to `E₁ → WithTop E₂`. -/
def liftTotal (f : E₁ → E₂) (x : E₁) : WithTop E₂ := (f x : WithTop E₂)
/-- Definitional equality for `liftTotal`. -/
lemma liftTotal_def (f : E₁ → E₂) : liftTotal f = fun x ↦ (f x : WithTop E₂) := by rfl
@[simp] lemma liftTotal_apply (f : E₁ → E₂) (x : E₁) :
    liftTotal f x = (f x : WithTop E₂) := by rfl
@[simp] theorem domMap_liftTotal (f : E₁ → E₂) : domMap (liftTotal f) = Set.univ := by ext x; simp
/-- Membership in `graphMap (liftTotal f)`. -/
theorem mem_graphMap_liftTotal_iff {f : E₁ → E₂} {p : E₁ × E₂} :
    p ∈ graphMap (liftTotal f) ↔ f p.1 = p.2 := by simp
@[simp] theorem rangeMap_liftTotal (f : E₁ → E₂) :
    rangeMap (liftTotal f) = Set.range f := by ext y; simp

/-- An extended map `F : E₁ → WithTop E₂` is *proper* if `domMap F` is nonempty. -/
def IsProperMap (F : E₁ → WithTop E₂) : Prop := (domMap F).Nonempty
/-- Definitional equality for `IsProperMap`. -/
lemma isProperMap_def (F : E₁ → WithTop E₂) : IsProperMap F = (domMap F).Nonempty := by rfl
@[simp, grind =] lemma isProperMap_iff {F : E₁ → WithTop E₂} :
    IsProperMap F ↔ (domMap F).Nonempty := by rfl
/-- `extendFromDom D f` is proper iff `D` is nonempty. -/
theorem isProperMap_extendFromDom_iff (D : Set E₁) (f : D → E₂) :
    IsProperMap (extendFromDom D f) ↔ D.Nonempty := by simp
/-- Every total map on a nonempty domain lifts to a proper map. -/
theorem isProperMap_liftTotal [Nonempty E₁] (f : E₁ → E₂) : IsProperMap (liftTotal f) := by simp

end ExtendedMaps

/-! ### $K$-epigraphs, properness, $K$-convexity, and $K$-closedness -/

section KEpigraphAddGroup
variable {E₁ E₂ : Type*} [AddCommGroup E₂]

/-- The $K$-epigraph `{(x, y) | ∃ y₀, F x = y₀ ∧ y₀ ≤_K y}` of `F : E₁ → WithTop E₂`. -/
def kEpigraph (K : Set E₂) (F : E₁ → WithTop E₂) : Set (E₁ × E₂) :=
  {p | ∃ y₀ : E₂, F p.1 = (y₀ : WithTop E₂) ∧ coneLE K y₀ p.2}
/-- Definitional equality for `kEpigraph`. -/
lemma kEpigraph_def (K : Set E₂) (F : E₁ → WithTop E₂) :
    kEpigraph K F = {p | ∃ y₀ : E₂, F p.1 = (y₀ : WithTop E₂) ∧ coneLE K y₀ p.2} := by rfl
@[simp, grind =] lemma mem_kEpigraph_iff {K : Set E₂} {F : E₁ → WithTop E₂} {p : E₁ × E₂} :
    p ∈ kEpigraph K F ↔ ∃ y₀ : E₂, F p.1 = (y₀ : WithTop E₂) ∧ coneLE K y₀ p.2 := by rfl
/-- Membership in `kEpigraph K (extendFromDom D f)`. -/
theorem mem_kEpigraph_extendFromDom_iff {K : Set E₂} {D : Set E₁} {f : D → E₂} {p : E₁ × E₂} :
    p ∈ kEpigraph K (extendFromDom D f) ↔ ∃ hx : p.1 ∈ D, coneLE K (f ⟨p.1, hx⟩) p.2 := by
  simp [coneLE_iff]
/-- Membership in `kEpigraph K (liftTotal f)`. -/
theorem mem_kEpigraph_liftTotal_iff {K : Set E₂} {f : E₁ → E₂} {p : E₁ × E₂} :
    p ∈ kEpigraph K (liftTotal f) ↔ coneLE K (f p.1) p.2 := by simp [coneLE_iff]

/-- Minkowski-sum decomposition `kEpigraph K F = graphMap F + ({0} ×ˢ K)`. -/
theorem kEpigraph_eq_graphMap_add [AddCommGroup E₁] (K : Set E₂) (F : E₁ → WithTop E₂) :
    kEpigraph K F = graphMap F + ({0} ×ˢ K) := by
  ext ⟨x, y⟩
  simp only [mem_kEpigraph_iff, coneLE_iff, Set.mem_add, Prod.exists, mem_graphMap_iff,
    Set.mem_prod, Set.mem_singleton_iff, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨fun ⟨y₀, hy₀, hk⟩ ↦ ⟨x, y₀, hy₀, 0, y - y₀, ⟨rfl, hk⟩, add_zero x, add_sub_cancel y₀ y⟩,
    ?_⟩
  rintro ⟨_, y₀, hy₀, _, k, ⟨rfl, hk⟩, rfl, rfl⟩; rw [add_zero] at *; exact ⟨y₀, hy₀, by simpa⟩

/-- Monotonicity of `kEpigraph` in the cone argument. -/
theorem kEpigraph_mono {K₁ K₂ : Set E₂} (h : K₁ ⊆ K₂) (F : E₁ → WithTop E₂) :
    kEpigraph K₁ F ⊆ kEpigraph K₂ F :=
  fun _ ⟨y₀, hy₀, hk⟩ ↦ ⟨y₀, hy₀, coneLE_iff.mpr (h (coneLE_iff.mp hk))⟩

private theorem subset_of_kEpigraph_subset {K₁ K₂ : Set E₂} {F : E₁ → WithTop E₂}
    (hF : IsProperMap F) (h : kEpigraph K₁ F ⊆ kEpigraph K₂ F) : K₁ ⊆ K₂ := by
  obtain ⟨x₀, hx₀⟩ := hF; obtain ⟨y₀, hy₀⟩ := mem_domMap_iff_exists.mp hx₀; intro k hk
  obtain ⟨y', hy', hk₂⟩ := h (⟨y₀, hy₀, by simp [hk]⟩ : (x₀, y₀ + k) ∈ kEpigraph K₁ F)
  rw [hy₀, WithTop.coe_inj] at hy'; subst hy'; simpa using hk₂

/-- Strict inclusion of cones yields strict inclusion of $K$-epigraphs for any proper map `F`. -/
theorem kEpigraph_ssubset_of_ssubset {K₁ K₂ : Set E₂} {F : E₁ → WithTop E₂} (hF : IsProperMap F)
    (h : K₁ ⊂ K₂) : kEpigraph K₁ F ⊂ kEpigraph K₂ F :=
  ⟨kEpigraph_mono h.1 F, fun hsub ↦ h.2 (subset_of_kEpigraph_subset hF hsub)⟩

/-- For a proper map `F`, equality of $K$-epigraphs forces equality of the cones. -/
theorem eq_of_kEpigraph_eq {K₁ K₂ : Set E₂} {F : E₁ → WithTop E₂} (hF : IsProperMap F)
    (h : kEpigraph K₁ F = kEpigraph K₂ F) : K₁ = K₂ :=
  (subset_of_kEpigraph_subset hF h.le).antisymm (subset_of_kEpigraph_subset hF h.symm.le)

/-- For a nonempty index type `ι`, `kEpigraph` commutes with indexed intersections of cones. -/
theorem kEpigraph_iInter {ι : Sort*} [Nonempty ι] (K : ι → Set E₂) (F : E₁ → WithTop E₂) :
    kEpigraph (⋂ i, K i) F = ⋂ i, kEpigraph (K i) F := by
  ext p; simp only [mem_kEpigraph_iff, coneLE_iff, Set.mem_iInter]
  refine ⟨fun ⟨y₀, hy₀, hk⟩ i ↦ ⟨y₀, hy₀, hk i⟩, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨y₀, hy₀, -⟩ := h i₀
  refine ⟨y₀, hy₀, fun i ↦ ?_⟩
  obtain ⟨yᵢ, hyᵢ, hkᵢ⟩ := h i; rw [hy₀, WithTop.coe_inj] at hyᵢ; subst hyᵢ; exact hkᵢ

/-- For a nonempty family `S` of subsets of `E₂`, `kEpigraph` commutes with `⋂₀ S`. -/
theorem kEpigraph_sInter {S : Set (Set E₂)} (hS : S.Nonempty) (F : E₁ → WithTop E₂) :
    kEpigraph (⋂₀ S) F = ⋂ K ∈ S, kEpigraph K F := by
  have : Nonempty S := hS.to_subtype
  rw [Set.sInter_eq_iInter, kEpigraph_iInter, Set.biInter_eq_iInter]

end KEpigraphAddGroup

section KEpigraphTopology
variable {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂] [AddCommGroup E₂]

/-- A map `F : E₁ → WithTop E₂` is *$K$-closed* if `kEpigraph K F` is closed. -/
def IsKClosed (K : Set E₂) (F : E₁ → WithTop E₂) : Prop := IsClosed (kEpigraph K F)
/-- Definitional equality for `IsKClosed`. -/
lemma isKClosed_def (K : Set E₂) (F : E₁ → WithTop E₂) :
    IsKClosed K F = IsClosed (kEpigraph K F) := by rfl
@[simp, grind =] lemma isKClosed_iff {K : Set E₂} {F : E₁ → WithTop E₂} :
    IsKClosed K F ↔ IsClosed (kEpigraph K F) := by rfl

/-- If `F : E₁ → WithTop E₂` is proper and $K$-closed, then `K` is closed. -/
theorem IsKClosed.isClosed_cone [ContinuousAdd E₂] {K : Set E₂} {F : E₁ → WithTop E₂}
    (hprop : IsProperMap F) (hcl : IsKClosed K F) : IsClosed K := by
  obtain ⟨x₀, hx₀⟩ := hprop; obtain ⟨y₀, hy₀⟩ := mem_domMap_iff_exists.mp hx₀
  have hpre : (fun y : E₂ ↦ (x₀, y₀ + y)) ⁻¹' kEpigraph K F = K := by ext y; simp [hy₀]
  rw [← hpre]; exact hcl.preimage (continuous_const.prodMk (continuous_const.add continuous_id))

/-- A continuous total map `f : E₁ → E₂` is $K$-closed for any closed set `K`. -/
theorem isKClosed_liftTotal_of_continuous [ContinuousSub E₂] {K : Set E₂} (hK : IsClosed K)
    {f : E₁ → E₂} (hf : Continuous f) : IsKClosed K (liftTotal f) := by
  rw [isKClosed_iff]
  have hEq : kEpigraph K (liftTotal f) = (fun p : E₁ × E₂ ↦ p.2 - f p.1) ⁻¹' K := by ext p; simp
  rw [hEq]; exact hK.preimage (continuous_snd.sub (hf.comp continuous_fst))

/-- $K$-closedness is preserved under nonempty indexed intersections of cones. -/
theorem isKClosed_iInter {ι : Sort*} [Nonempty ι] {K : ι → Set E₂} {F : E₁ → WithTop E₂}
    (h : ∀ i, IsKClosed (K i) F) : IsKClosed (⋂ i, K i) F := by
  rw [isKClosed_iff, kEpigraph_iInter]; exact isClosed_iInter h

/-- $K$-closedness is preserved under nonempty `sInter` intersections of cones. -/
theorem isKClosed_sInter {S : Set (Set E₂)} (hS : S.Nonempty) {F : E₁ → WithTop E₂}
    (h : ∀ K ∈ S, IsKClosed K F) : IsKClosed (⋂₀ S) F := by
  rw [isKClosed_iff, kEpigraph_sInter hS]; exact isClosed_biInter h

/-- For a proper map `F`, at most one cone `K` satisfies
`kEpigraph K F = closedConvexHull ℝ (graphMap F)`. -/
theorem eq_of_kEpigraph_eq_closedConvexHull [AddCommGroup E₁] [Module ℝ E₁] [Module ℝ E₂]
    {F : E₁ → WithTop E₂} (hF : IsProperMap F) {K₁ K₂ : Set E₂}
    (h₁ : kEpigraph K₁ F = closedConvexHull ℝ (graphMap F))
    (h₂ : kEpigraph K₂ F = closedConvexHull ℝ (graphMap F)) : K₁ = K₂ :=
  eq_of_kEpigraph_eq hF (h₁.trans h₂.symm)

end KEpigraphTopology

section KEpigraphModule
variable {E₁ E₂ : Type*} [AddCommGroup E₂] [Module ℝ E₂]

/-- When `K` is a cone, `graphMap F ⊆ kEpigraph K F`. -/
theorem graphMap_subset_kEpigraph {K : Set E₂} (hK : IsCone K) (F : E₁ → WithTop E₂) :
    graphMap F ⊆ kEpigraph K F := fun p hp ↦ ⟨p.2, hp, coneLE_refl hK p.2⟩

/-- For a cone `K`, `kEpigraph K F` is nonempty iff `F` is proper. -/
theorem kEpigraph_nonempty_iff_isProperMap {K : Set E₂} (hK : IsCone K) {F : E₁ → WithTop E₂} :
    (kEpigraph K F).Nonempty ↔ IsProperMap F := by
  rw [isProperMap_iff]
  refine ⟨fun ⟨⟨x, _⟩, y₀, hy₀, _⟩ ↦ ⟨x, mem_domMap_iff_exists.mpr ⟨y₀, hy₀⟩⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := mem_domMap_iff_exists.mp hx; exact ⟨(x, y₀), y₀, hy₀, coneLE_refl hK y₀⟩

/-- When `K` is a pointed cone, two maps have the same $K$-epigraph iff they are equal. -/
theorem kEpigraph_eq_kEpigraph_iff {K : Set E₂} (hK : IsPointedCone K) {F G : E₁ → WithTop E₂} :
    kEpigraph K F = kEpigraph K G ↔ F = G := by
  refine ⟨fun hEq ↦ funext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  cases hFx : F x with
  | top =>
    cases hGx : G x with
    | top => rfl
    | coe y₂ =>
      have hpG : (x, y₂) ∈ kEpigraph K G := ⟨y₂, hGx, coneLE_refl hK.isCone y₂⟩
      rw [← hEq] at hpG; obtain ⟨_, hy₁, -⟩ := hpG
      exact absurd (hFx.symm.trans hy₁) WithTop.top_ne_coe
  | coe y₁ =>
    have hpF : (x, y₁) ∈ kEpigraph K F := ⟨y₁, hFx, coneLE_refl hK.isCone y₁⟩
    rw [hEq] at hpF; obtain ⟨y₂, hy₂, hle₂₁⟩ := hpF
    have hpG : (x, y₂) ∈ kEpigraph K G := ⟨y₂, hy₂, coneLE_refl hK.isCone y₂⟩
    rw [← hEq] at hpG; obtain ⟨y₁', hy₁', hle₁₂⟩ := hpG
    rw [hFx, WithTop.coe_inj] at hy₁'; subst hy₁'
    rw [hy₂, WithTop.coe_inj]; exact (eq_iff_coneLE_and_coneLE hK).mpr ⟨hle₂₁, hle₁₂⟩

/-- Any indexed intersection of cones is a cone. -/
theorem isCone_iInter {ι : Sort*} {K : ι → Set E₂} (hK : ∀ i, IsCone (K i)) :
    IsCone (⋂ i, K i) :=
  isCone_iff.mpr ⟨⟨0, Set.mem_iInter.mpr fun i ↦ (hK i).zero_mem⟩, fun _ hx _ ht ↦
    Set.mem_iInter.mpr fun i ↦ (hK i).smul_mem (Set.mem_iInter.mp hx i) ht⟩

/-- Any set-indexed intersection of cones is a cone. -/
theorem isCone_sInter {S : Set (Set E₂)} (hS : ∀ K ∈ S, IsCone K) : IsCone (⋂₀ S) :=
  isCone_iff.mpr ⟨⟨0, Set.mem_sInter.mpr fun K hK ↦ (hS K hK).zero_mem⟩, fun _ hx _ ht ↦
    Set.mem_sInter.mpr fun K hK ↦ (hS K hK).smul_mem (Set.mem_sInter.mp hx K hK) ht⟩

/-- If `K₁ ⊆ K₂` where `K₁` is a cone and `K₂` is a convex cone, then
`kEpigraph K₂ F = kEpigraph K₁ F + ({0} ×ˢ K₂)`. -/
theorem kEpigraph_eq_add_of_subset [AddCommGroup E₁] {K₁ K₂ : Set E₂} (hK₁ : IsCone K₁)
    (hK₂ : IsCone K₂) (hconv₂ : Convex ℝ K₂) (hsub : K₁ ⊆ K₂) (F : E₁ → WithTop E₂) :
    kEpigraph K₂ F = kEpigraph K₁ F + ({0} ×ˢ K₂) := by
  have hprod : (({0} : Set E₁) ×ˢ K₁) + (({0} : Set E₁) ×ˢ K₂) = ({0} : Set E₁) ×ˢ K₂ := by
    ext ⟨x, y⟩
    simp only [Set.mem_add, Prod.exists, Set.mem_prod, Set.mem_singleton_iff, Prod.mk_add_mk,
      Prod.mk.injEq]
    exact ⟨fun ⟨_, y₁, ⟨hx₁, hy₁⟩, _, y₂, ⟨hx₂, hy₂⟩, hxs, hys⟩ ↦
      ⟨by rw [← hxs, hx₁, hx₂, add_zero], hys ▸ hK₂.add_mem hconv₂ (hsub hy₁) hy₂⟩,
      fun ⟨hx, hy₂⟩ ↦ ⟨0, 0, ⟨rfl, hK₁.zero_mem⟩, 0, y, ⟨rfl, hy₂⟩, hx ▸ add_zero (0 : E₁),
        zero_add y⟩⟩
  rw [kEpigraph_eq_graphMap_add K₁ F, add_assoc, hprod, ← kEpigraph_eq_graphMap_add K₂ F]

variable [AddCommGroup E₁] [Module ℝ E₁]

/-- A map `F : E₁ → WithTop E₂` is *$K$-convex* if `kEpigraph K F` is convex. -/
def IsKConvex (K : Set E₂) (F : E₁ → WithTop E₂) : Prop := Convex ℝ (kEpigraph K F)
/-- Definitional equality for `IsKConvex`. -/
lemma isKConvex_def (K : Set E₂) (F : E₁ → WithTop E₂) :
    IsKConvex K F = Convex ℝ (kEpigraph K F) := by rfl
@[simp, grind =] lemma isKConvex_iff {K : Set E₂} {F : E₁ → WithTop E₂} :
    IsKConvex K F ↔ Convex ℝ (kEpigraph K F) := by rfl

/-- If `F : E₁ → WithTop E₂` is proper and $K$-convex, then `K` is convex. -/
theorem IsKConvex.convex_cone {K : Set E₂} {F : E₁ → WithTop E₂} (hprop : IsProperMap F)
    (hconv : IsKConvex K F) : Convex ℝ K := by
  obtain ⟨x₀, hx₀⟩ := hprop; obtain ⟨y₀, hy₀⟩ := mem_domMap_iff_exists.mp hx₀
  intro k₁ hk₁ k₂ hk₂ a b ha hb hab
  obtain ⟨y', hy', hk⟩ := hconv (⟨y₀, hy₀, by simp [hk₁]⟩ : (x₀, y₀ + k₁) ∈ kEpigraph K F)
    (⟨y₀, hy₀, by simp [hk₂]⟩ : (x₀, y₀ + k₂) ∈ kEpigraph K F) ha hb hab
  have hfst : (a • (x₀, y₀ + k₁) + b • (x₀, y₀ + k₂)).1 = x₀ := by
    change a • x₀ + b • x₀ = x₀; rw [← add_smul, hab, one_smul]
  have hsnd : (a • (x₀, y₀ + k₁) + b • (x₀, y₀ + k₂)).2 = y₀ + (a • k₁ + b • k₂) := by
    change a • (y₀ + k₁) + b • (y₀ + k₂) = y₀ + (a • k₁ + b • k₂)
    rw [show a • (y₀ + k₁) + b • (y₀ + k₂) = (a + b) • y₀ + (a • k₁ + b • k₂) by module, hab,
      one_smul]
  rw [hfst, hy₀, WithTop.coe_inj] at hy'; subst hy'
  rw [coneLE_iff, hsnd, add_sub_cancel_left] at hk; exact hk

private theorem IsKConvex.convex_domMap {K : Set E₂} (hK : IsCone K) {F : E₁ → WithTop E₂}
    (hconv : IsKConvex K F) : Convex ℝ (domMap F) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨yx, hyx⟩ := mem_domMap_iff_exists.mp hx; obtain ⟨yy, hyy⟩ := mem_domMap_iff_exists.mp hy
  obtain ⟨yz, hyz, -⟩ := hconv (⟨yx, hyx, coneLE_refl hK yx⟩ : (x, yx) ∈ kEpigraph K F)
    (⟨yy, hyy, coneLE_refl hK yy⟩ : (y, yy) ∈ kEpigraph K F) ha hb hab
  exact mem_domMap_iff_exists.mpr ⟨yz, hyz⟩

/-- Secant characterization of $K$-convexity for a proper map `F : E₁ → WithTop E₂`. -/
theorem isKConvex_iff_secant {K : Set E₂} (hK : IsCone K) {F : E₁ → WithTop E₂}
    (hF : IsProperMap F) :
    IsKConvex K F ↔ Convex ℝ K ∧ Convex ℝ (domMap F) ∧
      ∀ x y (yx yy : E₂), F x = (yx : WithTop E₂) → F y = (yy : WithTop E₂) →
        ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∃ yz : E₂,
          F (α • x + (1 - α) • y) = (yz : WithTop E₂) ∧ coneLE K yz (α • yx + (1 - α) • yy) := by
  refine ⟨fun hconv ↦ ⟨hconv.convex_cone hF, hconv.convex_domMap hK, fun x y yx yy hyx hyy α hα ↦
    hconv (⟨yx, hyx, coneLE_refl hK yx⟩ : (x, yx) ∈ kEpigraph K F)
      (⟨yy, hyy, coneLE_refl hK yy⟩ : (y, yy) ∈ kEpigraph K F)
      hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩, ?_⟩
  rintro ⟨hKconv, _, hsec⟩ ⟨x, vx⟩ ⟨yx, hyx, hk_x⟩ ⟨y, vy⟩ ⟨yy, hyy, hk_y⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using (⟨yy, hyy, hk_y⟩ : (y, vy) ∈ kEpigraph K F)
  · rcases hb.eq_or_lt with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using (⟨yx, hyx, hk_x⟩ : (x, vx) ∈ kEpigraph K F)
    · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
      have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_pos, by linarith⟩
      obtain ⟨yz, hyz, hk_z⟩ := hsec x y yx yy hyx hyy a ha_mem
      refine ⟨yz, hyz, ?_⟩; rw [coneLE_iff] at hk_x hk_y hk_z ⊢
      have hk_comb : a • (vx - yx) + (1 - a) • (vy - yy) ∈ K :=
        hKconv hk_x hk_y ha_pos.le (sub_nonneg.mpr ha_mem.2.le) (add_sub_cancel a 1)
      change (a • vx + (1 - a) • vy) - yz ∈ K
      rw [show (a • vx + (1 - a) • vy) - yz =
          (a • (vx - yx) + (1 - a) • (vy - yy)) + ((a • yx + (1 - a) • yy) - yz) by module]
      exact hK.add_mem hKconv hk_comb hk_z

/-- Secant characterization of $K$-convexity for `f : D → E₂` on a nonempty convex domain `D`. -/
theorem isKConvex_extendFromDom_iff {D : Set E₁} (hD : Convex ℝ D) (hne : D.Nonempty)
    {K : Set E₂} (hK : IsCone K) {f : D → E₂} :
    IsKConvex K (extendFromDom D f) ↔ Convex ℝ K ∧
      ∀ (x y : D) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1),
        coneLE K (f ⟨α • (x : E₁) + (1 - α) • (y : E₁),
          hD x.2 y.2 hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩)
          (α • f x + (1 - α) • f y) := by
  rw [isKConvex_iff_secant hK ((isProperMap_extendFromDom_iff D f).mpr hne), domMap_extendFromDom]
  refine and_congr_right fun _ ↦ ?_; simp only [hD, true_and, extendFromDom_eq_coe_iff]
  constructor
  · intro h x y α hα
    obtain ⟨_, ⟨_, rfl⟩, hle⟩ := h x.1 y.1 (f x) (f y) ⟨x.2, rfl⟩ ⟨y.2, rfl⟩ α hα; exact hle
  · rintro h x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩ α hα
    have hmem : α • x + (1 - α) • y ∈ D :=
      hD hx hy hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)
    exact ⟨f ⟨α • x + (1 - α) • y, hmem⟩, ⟨hmem, rfl⟩, h ⟨x, hx⟩ ⟨y, hy⟩ α hα⟩

/-- Monotonicity of $K$-convexity under enlargement from a cone `K₁` to a convex cone `K₂`. -/
theorem IsKConvex.mono {K₁ K₂ : Set E₂} {F : E₁ → WithTop E₂} (hK₁ : IsCone K₁) (hK₂ : IsCone K₂)
    (hconv₂ : Convex ℝ K₂) (hsub : K₁ ⊆ K₂) (hF : IsKConvex K₁ F) : IsKConvex K₂ F := by
  rw [isKConvex_iff, kEpigraph_eq_add_of_subset hK₁ hK₂ hconv₂ hsub F]
  exact hF.add ((convex_singleton (0 : E₁)).prod hconv₂)

/-- $K$-convexity is preserved under nonempty indexed intersections of cones. -/
theorem isKConvex_iInter {ι : Sort*} [Nonempty ι] {K : ι → Set E₂} {F : E₁ → WithTop E₂}
    (h : ∀ i, IsKConvex (K i) F) : IsKConvex (⋂ i, K i) F := by
  rw [isKConvex_iff, kEpigraph_iInter]; exact convex_iInter h

/-- For a nonempty family of convex cones `K i`, `F` is `(⋂ i, K i)`-convex iff `F` is
`(K i)`-convex for all `i`. -/
theorem isKConvex_iInter_iff {ι : Sort*} [Nonempty ι] {K : ι → Set E₂}
    (hcone : ∀ i, IsCone (K i)) (hconv : ∀ i, Convex ℝ (K i)) {F : E₁ → WithTop E₂} :
    IsKConvex (⋂ i, K i) F ↔ ∀ i, IsKConvex (K i) F :=
  ⟨fun h i ↦ h.mono (isCone_iInter hcone) (hcone i) (hconv i) (Set.iInter_subset K i),
    isKConvex_iInter⟩

/-- $K$-convexity is preserved under nonempty `sInter` intersections of cones. -/
theorem isKConvex_sInter {S : Set (Set E₂)} (hS : S.Nonempty) {F : E₁ → WithTop E₂}
    (h : ∀ K ∈ S, IsKConvex K F) : IsKConvex (⋂₀ S) F := by
  rw [isKConvex_iff, kEpigraph_sInter hS]; exact convex_iInter₂ h

/-- For a nonempty set `S` of convex cones, `F` is `(⋂₀ S)`-convex iff `F` is `K`-convex for
every `K ∈ S`. -/
theorem isKConvex_sInter_iff {S : Set (Set E₂)} (hS : S.Nonempty) (hcone : ∀ K ∈ S, IsCone K)
    (hconv : ∀ K ∈ S, Convex ℝ K) {F : E₁ → WithTop E₂} :
    IsKConvex (⋂₀ S) F ↔ ∀ K ∈ S, IsKConvex K F :=
  ⟨fun h K hK ↦ h.mono (isCone_sInter hcone) (hcone K hK) (hconv K hK)
    (Set.sInter_subset_of_mem hK), isKConvex_sInter hS⟩

end KEpigraphModule

/-! ### Affine and `{0}`-convex functions -/

section ZeroConvexAndAffine
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- A map `F : A → E₂` on an affine subspace `A` is *affine* if around every basepoint `x₀ : A`
it has the form `x ↦ L (x - x₀) + b` for `L : A.direction →ₗ[ℝ] E₂` and `b : E₂`. -/
def IsAffineOn (A : AffineSubspace ℝ E₁) (F : A → E₂) : Prop :=
  ∀ x₀ : A, ∃ (L : A.direction →ₗ[ℝ] E₂) (b : E₂),
    ∀ x : A, F x = L ⟨(x : E₁) - (x₀ : E₁), AffineSubspace.vsub_mem_direction x.2 x₀.2⟩ + b
/-- Definitional equality for `IsAffineOn`. -/
lemma isAffineOn_def (A : AffineSubspace ℝ E₁) (F : A → E₂) :
    IsAffineOn A F = (∀ x₀ : A, ∃ (L : A.direction →ₗ[ℝ] E₂) (b : E₂), ∀ x : A,
      F x = L ⟨(x : E₁) - (x₀ : E₁), AffineSubspace.vsub_mem_direction x.2 x₀.2⟩ + b) := by rfl
@[simp, grind =] lemma isAffineOn_iff {A : AffineSubspace ℝ E₁} {F : A → E₂} :
    IsAffineOn A F ↔ ∀ x₀ : A, ∃ (L : A.direction →ₗ[ℝ] E₂) (b : E₂), ∀ x : A,
      F x = L ⟨(x : E₁) - (x₀ : E₁), AffineSubspace.vsub_mem_direction x.2 x₀.2⟩ + b := by rfl

private abbrev dirSub {A : AffineSubspace ℝ E₁} (x x₀ : A) : A.direction :=
  ⟨(x : E₁) - (x₀ : E₁), AffineSubspace.vsub_mem_direction x.2 x₀.2⟩

/-- On a nonempty affine subspace `A`, `IsAffineOn A F` holds iff the representation holds at a
single basepoint `x₀ : A`. -/
theorem isAffineOn_iff_exists_basepoint {A : AffineSubspace ℝ E₁} (hA : (A : Set E₁).Nonempty)
    {F : A → E₂} :
    IsAffineOn A F ↔ ∃ (x₀ : A) (L : A.direction →ₗ[ℝ] E₂) (b : E₂), ∀ x : A,
      F x = L ⟨(x : E₁) - (x₀ : E₁), AffineSubspace.vsub_mem_direction x.2 x₀.2⟩ + b := by
  refine ⟨fun h ↦ let ⟨x₀, hx₀⟩ := hA; ⟨⟨x₀, hx₀⟩, h ⟨x₀, hx₀⟩⟩, ?_⟩
  rintro ⟨x₁, L, b, hF⟩ x₀; refine ⟨L, L (dirSub x₀ x₁) + b, fun x ↦ ?_⟩
  have hsplit : dirSub x x₁ = dirSub x x₀ + dirSub x₀ x₁ :=
    Subtype.ext (sub_add_sub_cancel (x : E₁) (x₀ : E₁) (x₁ : E₁)).symm
  change F x = L (dirSub x x₀) + (L (dirSub x₀ x₁) + b)
  rw [hF x, show (⟨(x : E₁) - (x₁ : E₁), _⟩ : A.direction) = dirSub x x₁ from rfl, hsplit,
    map_add, add_assoc]

/-- A map `F : A → E₂` on an affine subspace `A` is affine iff it extends to `G : E₁ →ᵃ[ℝ] E₂`. -/
theorem isAffineOn_iff_exists_affineMap {A : AffineSubspace ℝ E₁} {F : A → E₂} :
    IsAffineOn A F ↔ ∃ G : E₁ →ᵃ[ℝ] E₂, ∀ x : A, F x = G x := by
  constructor
  · intro hF
    by_cases hA : (A : Set E₁).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hA; obtain ⟨L, b, hL⟩ := hF ⟨x₀, hx₀⟩
      obtain ⟨L', hL'⟩ := LinearMap.exists_extend L
      refine ⟨L'.toAffineMap + AffineMap.const ℝ E₁ (b - L' x₀), fun x ↦ ?_⟩
      have hsub : L' ((x : E₁) - x₀) = L (dirSub x ⟨x₀, hx₀⟩) := by
        simpa using LinearMap.congr_fun hL' (dirSub x ⟨x₀, hx₀⟩)
      rw [hL x]; change L (dirSub x ⟨x₀, hx₀⟩) + b = L' (x : E₁) + (b - L' x₀)
      rw [← hsub, map_sub]; abel
    · exact ⟨AffineMap.const ℝ E₁ 0, fun x ↦ absurd ⟨x.1, x.2⟩ hA⟩
  · rintro ⟨G, hG⟩ x₀; refine ⟨G.linear.comp A.direction.subtype, G x₀, fun x ↦ ?_⟩
    rw [hG x]
    conv_lhs => rw [show (x : E₁) = ((x : E₁) - (x₀ : E₁)) +ᵥ (x₀ : E₁) from
      (sub_add_cancel _ _).symm]
    rw [AffineMap.map_vadd]; rfl

/-- Any real affine combination `t • x + (1 - t) • y` of `x, y ∈ A` lies in `A`. -/
theorem affineCombo_mem {A : AffineSubspace ℝ E₁} {x y : E₁} (hx : x ∈ A) (hy : y ∈ A)
    (t : ℝ) : t • x + (1 - t) • y ∈ A := by
  rw [show t • x + (1 - t) • y = AffineMap.lineMap y x t by
    rw [AffineMap.lineMap_apply_module, add_comm]]
  exact AffineMap.lineMap_mem t hy hx

private abbrev affCombo {A : AffineSubspace ℝ E₁} (x y : A) (t : ℝ) : A :=
  ⟨t • (x : E₁) + (1 - t) • (y : E₁), affineCombo_mem x.2 y.2 t⟩

private theorem IsAffineOn.map_combo {A : AffineSubspace ℝ E₁} {F : A → E₂} (hF : IsAffineOn A F)
    (x y : A) (t : ℝ) : F (affCombo x y t) = t • F x + (1 - t) • F y := by
  obtain ⟨L, b, hL⟩ := hF y
  have hvec : dirSub (affCombo x y t) y = t • dirSub x y := by ext; dsimp; module
  have hy0 : dirSub y y = 0 := Subtype.ext (sub_self (y : E₁))
  rw [hL, hL x, hL y]; change L (dirSub (affCombo x y t) y) + b = _
  rw [hvec, map_smul, show (⟨(y : E₁) - (y : E₁), _⟩ : A.direction) = dirSub y y from rfl, hy0,
    map_zero, zero_add]; module

/-- Characterization of `IsAffineOn A F` by convex combinations `t • x + (1 - t) • y` for
`t ∈ (0, 1)`. -/
theorem isAffineOn_iff_combo {A : AffineSubspace ℝ E₁} {F : A → E₂} :
    IsAffineOn A F ↔ ∀ x y : A, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      F ⟨t • (x : E₁) + (1 - t) • (y : E₁), affineCombo_mem x.2 y.2 t⟩ =
        t • F x + (1 - t) • F y := by
  refine ⟨fun hF x y t _ ↦ hF.map_combo x y t, fun hIoo ↦ ?_⟩
  have hgt1 : ∀ x y : A, ∀ t : ℝ, 1 < t → F (affCombo x y t) = t • F x + (1 - t) • F y :=
      fun x y t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht
    let z : A := affCombo x y t
    have hz_eq : affCombo z y (1 / t) = x := by
      ext; dsimp [z]
      rw [smul_add, smul_smul, smul_smul, one_div_mul_cancel ht_pos.ne', one_smul, add_assoc,
        ← add_smul, show 1 / t * (1 - t) + (1 - 1 / t) = 0 by field_simp [ht_pos.ne']; ring,
        zero_smul, add_zero]
    have hstep := hIoo z y (1 / t) ⟨by positivity, (div_lt_one ht_pos).mpr ht⟩
    change F (affCombo z y (1 / t)) = _ at hstep; rw [hz_eq] at hstep
    have hmul := congrArg (fun v : E₂ ↦ t • v) hstep
    rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel ht_pos.ne', one_smul,
      show t * (1 - 1 / t) = t - 1 by field_simp [ht_pos.ne']] at hmul
    rw [eq_sub_of_add_eq hmul.symm]; module
  have hAll : ∀ x y : A, ∀ t : ℝ, F (affCombo x y t) = t • F x + (1 - t) • F y := fun x y t ↦ by
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · rw [show affCombo x y t = affCombo y x (1 - t) by ext; simp [add_comm],
        hgt1 y x (1 - t) (by linarith)]; simp [add_comm]
    · rw [show affCombo x y 0 = y by ext; simp]; simp
    · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
      · exact hIoo x y t ⟨ht_pos, ht_lt1⟩
      · rw [show affCombo x y 1 = x by ext; simp]; simp
      · exact hgt1 x y t ht_gt1
  intro x₀
  let pt : A.direction → A := fun v ↦ ⟨(v : E₁) + (x₀ : E₁), by
    simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 x₀.2⟩
  let L_fun : A.direction → E₂ := fun v ↦ F (pt v) - F x₀
  have hL_smul : ∀ (t : ℝ) (v : A.direction), L_fun (t • v) = t • L_fun v := fun t v ↦ by
    dsimp [L_fun]
    rw [show pt (t • v) = affCombo (pt v) x₀ t by ext; dsimp [pt]; module, hAll (pt v) x₀ t]
    module
  have hL_add : ∀ u v : A.direction, L_fun (u + v) = L_fun u + L_fun v := fun u v ↦ by
    have hmid : L_fun (u + v) =
        (1 / 2 : ℝ) • L_fun ((2 : ℝ) • u) + (1 / 2 : ℝ) • L_fun ((2 : ℝ) • v) := by
      dsimp [L_fun]
      rw [show pt (u + v) = affCombo (pt ((2 : ℝ) • u)) (pt ((2 : ℝ) • v)) (1 / 2) by
        ext; dsimp [pt]; module, hAll (pt ((2 : ℝ) • u)) (pt ((2 : ℝ) • v)) (1 / 2)]; module
    rw [hmid, hL_smul 2 u, hL_smul 2 v]; module
  refine ⟨{ toFun := L_fun, map_add' := hL_add, map_smul' := hL_smul }, F x₀, fun x ↦ ?_⟩
  have hx_pt : pt (dirSub x x₀) = x := Subtype.ext (sub_add_cancel (x : E₁) (x₀ : E₁))
  change F x = F (pt (dirSub x x₀)) - F x₀ + F x₀; rw [hx_pt, sub_add_cancel]

/-- The singleton `{0}` is a cone. -/
theorem isCone_singleton_zero : IsCone ({0} : Set E₂) :=
  isCone_iff.mpr ⟨⟨0, rfl⟩, fun _ hx _ _ ↦ by rw [Set.mem_singleton_iff.mp hx, smul_zero]; rfl⟩
/-- The singleton `{0}` is a pointed cone. -/
theorem isPointedCone_singleton_zero : IsPointedCone ({0} : Set E₂) :=
  isPointedCone_iff.mpr ⟨isCone_singleton_zero, by simp⟩

/-- A map `F : D → E₂` on a nonempty convex set `D` is `{0}`-convex iff it is the restriction of
an affine map `G : affineSpan ℝ D → E₂`. -/
theorem isKConvex_zero_extendFromDom_iff {D : Set E₁} (hD : Convex ℝ D) (hne : D.Nonempty)
    {F : D → E₂} :
    IsKConvex ({0} : Set E₂) (extendFromDom D F) ↔
      ∃ G : affineSpan ℝ D → E₂,
        IsAffineOn (affineSpan ℝ D) G ∧ ∀ x : D, F x = G ⟨x.1, subset_affineSpan ℝ D x.2⟩ := by
  classical
  rw [isKConvex_extendFromDom_iff hD hne isCone_singleton_zero]
  simp only [convex_singleton (0 : E₂), true_and, coneLE_iff, Set.mem_singleton_iff, sub_eq_zero]
  constructor
  · intro hF_ioo
    have hF_icc : ∀ (x y : D) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        F ⟨t • (x : E₁) + (1 - t) • (y : E₁),
          hD x.2 y.2 ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)⟩ =
          t • F x + (1 - t) • F y := fun x y t ht0 ht1 ↦ by
      rcases ht0.eq_or_lt with rfl | ht_pos
      · simp
      · rcases ht1.eq_or_lt with rfl | ht_lt1
        · simp
        · exact (hF_ioo x y t ⟨ht_pos, ht_lt1⟩).symm
    have hscale : ∀ (x y : D) (p q c : ℝ), 0 ≤ p → 0 ≤ q → 0 < c → p + q = c →
        ∃ w : D, c • (w : E₁) = p • (x : E₁) + q • (y : E₁) ∧ c • F w = p • F x + q • F y := by
      intro x y p q c hp hq hc hpq
      have hp0 : 0 ≤ p / c := div_nonneg hp hc.le
      have hp1 : p / c ≤ 1 := (div_le_one hc).mpr (by linarith)
      have hsub : 1 - p / c = q / c := by field_simp [hc.ne']; linarith
      let w : D := ⟨(p / c) • (x : E₁) + (1 - p / c) • (y : E₁),
        hD x.2 y.2 hp0 (sub_nonneg.mpr hp1) (add_sub_cancel _ _)⟩
      refine ⟨w, ?_, ?_⟩
      · dsimp [w]; rw [hsub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc.ne',
          mul_div_cancel₀ _ hc.ne']
      · rw [show F w = _ from hF_icc x y (p / c) hp0 hp1, hsub, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
    have hex_rep : ∀ z : affineSpan ℝ D, ∃ (α β : ℝ) (x y : D),
        0 ≤ α ∧ 0 ≤ β ∧ α - β = 1 ∧ (z : E₁) = α • (x : E₁) - β • (y : E₁) := fun z ↦ by
      have hz : (z : E₁) ∈ (affineSpan ℝ D : Set E₁) := z.2; rw [affineSpan_eq_sub_combo hD] at hz
      obtain ⟨α, β, x, hx, y, hy, hα, hβ, hαβ, hzeq⟩ := hz
      exact ⟨α, β, ⟨x, hx⟩, ⟨y, hy⟩, hα, hβ, hαβ, hzeq⟩
    have hwd : ∀ (α β α' β' : ℝ) (x y x' y' : D),
        0 ≤ α → 0 ≤ β → α - β = 1 → 0 ≤ α' → 0 ≤ β' → α' - β' = 1 →
        α • (x : E₁) - β • (y : E₁) = α' • (x' : E₁) - β' • (y' : E₁) →
        α • F x - β • F y = α' • F x' - β' • F y' := by
      intro α β α' β' x y x' y' hα hβ hαβ hα' hβ' hα'β' heq
      have hΔ : 0 < α + β' := by linarith
      obtain ⟨w₁, hw₁_vec, hw₁_F⟩ := hscale x y' α β' (α + β') hα hβ' hΔ rfl
      obtain ⟨w₂, hw₂_vec, hw₂_F⟩ := hscale x' y α' β (α + β') hα' hβ hΔ (by linarith)
      have hw_eq : w₁ = w₂ := by
        ext; have hsmul : (α + β') • (w₁ : E₁) = (α + β') • (w₂ : E₁) := by
          rw [hw₁_vec, hw₂_vec, show α • (x : E₁) + β' • (y' : E₁) =
            (α • (x : E₁) - β • (y : E₁)) + (β • (y : E₁) + β' • (y' : E₁)) by abel, heq]; abel
        simpa [smul_smul, inv_mul_cancel₀ hΔ.ne'] using
          congrArg (fun v : E₁ ↦ (α + β')⁻¹ • v) hsmul
      have hF_sum : α • F x + β' • F y' = α' • F x' + β • F y := by rw [← hw₁_F, ← hw₂_F, hw_eq]
      rw [show α • F x - β • F y = (α • F x + β' • F y') - (β • F y + β' • F y') by abel,
        hF_sum]; abel
    choose αf βf xf yf hrep using hex_rep
    let G : affineSpan ℝ D → E₂ := fun z ↦ αf z • F (xf z) - βf z • F (yf z)
    have hG_rep : ∀ (z : affineSpan ℝ D) (α β : ℝ) (x y : D),
        0 ≤ α → 0 ≤ β → α - β = 1 → (z : E₁) = α • (x : E₁) - β • (y : E₁) →
        G z = α • F x - β • F y := fun z α β x y hα hβ hαβ hzeq ↦ by
      obtain ⟨hα0, hβ0, hαβ0, hzeq0⟩ := hrep z
      exact hwd (αf z) (βf z) α β (xf z) (yf z) x y hα0 hβ0 hαβ0 hα hβ hαβ (hzeq0.symm.trans hzeq)
    refine ⟨G, isAffineOn_iff_combo.mpr fun z z' t ht ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hα, hβ, hαβ, hz⟩ := hrep z; obtain ⟨hα', hβ', hα'β', hz'⟩ := hrep z'
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      let a : ℝ := t * αf z + (1 - t) * αf z'
      let b : ℝ := t * βf z + (1 - t) * βf z'
      have ha_nn : 0 ≤ a := add_nonneg (mul_nonneg ht.1.le hα) (mul_nonneg h1t_pos.le hα')
      have hb_nn : 0 ≤ b := add_nonneg (mul_nonneg ht.1.le hβ) (mul_nonneg h1t_pos.le hβ')
      have hab : a - b = 1 := by
        rw [show a - b = t * (αf z - βf z) + (1 - t) * (αf z' - βf z') by dsimp [a, b]; ring,
          hαβ, hα'β']; ring
      have ha_pos : 0 < a := by linarith
      obtain ⟨u, hau_vec, hau_F⟩ := hscale (xf z) (xf z') (t * αf z) ((1 - t) * αf z') a
        (mul_nonneg ht.1.le hα) (mul_nonneg h1t_pos.le hα') ha_pos rfl
      rcases hb_nn.eq_or_lt with hb0 | hb_pos
      · obtain ⟨hβ0, hβ'0⟩ : βf z = 0 ∧ βf z' = 0 :=
          ⟨by nlinarith [ht.1, hb0.symm, mul_nonneg ht.1.le hβ, mul_nonneg h1t_pos.le hβ'],
            by nlinarith [ht.1, hb0.symm, mul_nonneg ht.1.le hβ, mul_nonneg h1t_pos.le hβ']⟩
        have hp_vec : t • (z : E₁) + (1 - t) • (z' : E₁) =
            a • (u : E₁) - (0 : ℝ) • (yf z : E₁) := by rw [hz, hz', hβ0, hβ'0, hau_vec]; module
        rw [hG_rep (affCombo z z' t) a 0 u (yf z) ha_nn le_rfl (by linarith) hp_vec,
          zero_smul, sub_zero, hau_F]
        dsimp [G]; rw [hβ0, hβ'0]; module
      · obtain ⟨v, hbv_vec, hbv_F⟩ := hscale (yf z) (yf z') (t * βf z) ((1 - t) * βf z') b
          (mul_nonneg ht.1.le hβ) (mul_nonneg h1t_pos.le hβ') hb_pos rfl
        have hp_vec : t • (z : E₁) + (1 - t) • (z' : E₁) = a • (u : E₁) - b • (v : E₁) := by
          rw [hz, hz', hau_vec, hbv_vec]; module
        rw [hG_rep (affCombo z z' t) a b u v ha_nn hb_pos.le hab hp_vec, hau_F, hbv_F]
        dsimp [G]; module
    · symm; simpa using hG_rep ⟨x.1, subset_affineSpan ℝ D x.2⟩ 1 0 x x zero_le_one le_rfl
        (sub_zero 1) (by simp)
  · rintro ⟨G, hG_aff, hFG⟩ x y α hα
    have hcombo := (isAffineOn_iff_combo.mp hG_aff)
      ⟨x.1, subset_affineSpan ℝ D x.2⟩ ⟨y.1, subset_affineSpan ℝ D y.2⟩ α hα
    rw [hFG x, hFG y, hFG ⟨α • (x : E₁) + (1 - α) • (y : E₁),
      hD x.2 y.2 hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩]
    exact hcombo.symm

/-- A total map `F : E₁ → E₂` is `{0}`-convex iff it is affine. -/
theorem isKConvex_zero_liftTotal_iff {F : E₁ → E₂} :
    IsKConvex ({0} : Set E₂) (liftTotal F) ↔ ∃ G : E₁ →ᵃ[ℝ] E₂, ∀ x, F x = G x := by
  have hlift : liftTotal F =
      extendFromDom (Set.univ : Set E₁) (fun x : (Set.univ : Set E₁) ↦ F x.1) := by
    ext x; rw [liftTotal_apply, extendFromDom_apply_of_mem _ (Set.mem_univ x)]
  rw [hlift, isKConvex_zero_extendFromDom_iff convex_univ ⟨0, Set.mem_univ 0⟩]
  exact ⟨fun ⟨G₀, hG₀, hFG₀⟩ ↦ let ⟨G, hG⟩ := isAffineOn_iff_exists_affineMap.mp hG₀
    ⟨G, fun x ↦ (hFG₀ ⟨x, Set.mem_univ x⟩).trans (hG _)⟩,
    fun ⟨G, hFG⟩ ↦ ⟨fun z ↦ G z.1, isAffineOn_iff_exists_affineMap.mpr ⟨G, fun _ ↦ rfl⟩,
      fun x ↦ hFG x.1⟩⟩

end ZeroConvexAndAffine

/-! ### $K$-majorants and $K$-minorants -/

section MajorantsMinorants
variable {E₁ E₂ : Type*} [AddCommGroup E₂]

/-- A map `G : E₁ → E₂` is a *$K$-majorant* of `F : E₁ → WithTop E₂` on `S ⊆ E₁` if
`S ⊆ domMap F` and `F x ≤_K G x` for all `x ∈ S`. -/
def IsKMajorantOn (K : Set E₂) (F : E₁ → WithTop E₂) (S : Set E₁) (G : E₁ → E₂) : Prop :=
  S ⊆ domMap F ∧ ∀ x ∈ S, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K y (G x)
/-- Definitional equality for `IsKMajorantOn`. -/
lemma isKMajorantOn_def (K : Set E₂) (F : E₁ → WithTop E₂) (S : Set E₁) (G : E₁ → E₂) :
    IsKMajorantOn K F S G =
      (S ⊆ domMap F ∧ ∀ x ∈ S, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K y (G x)) := by rfl
@[simp, grind =] lemma isKMajorantOn_iff {K : Set E₂} {F : E₁ → WithTop E₂} {S : Set E₁}
    {G : E₁ → E₂} : IsKMajorantOn K F S G ↔
      S ⊆ domMap F ∧ ∀ x ∈ S, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K y (G x) := by rfl

/-- A map `G : E₁ → E₂` is a *$K$-minorant* of `F : E₁ → WithTop E₂` on `S ⊆ E₁` if
`S ⊆ domMap F` and `G x ≤_K F x` for all `x ∈ S`. -/
def IsKMinorantOn (K : Set E₂) (F : E₁ → WithTop E₂) (S : Set E₁) (G : E₁ → E₂) : Prop :=
  S ⊆ domMap F ∧ ∀ x ∈ S, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K (G x) y
/-- Definitional equality for `IsKMinorantOn`. -/
lemma isKMinorantOn_def (K : Set E₂) (F : E₁ → WithTop E₂) (S : Set E₁) (G : E₁ → E₂) :
    IsKMinorantOn K F S G =
      (S ⊆ domMap F ∧ ∀ x ∈ S, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K (G x) y) := by rfl
@[simp, grind =] lemma isKMinorantOn_iff {K : Set E₂} {F : E₁ → WithTop E₂} {S : Set E₁}
    {G : E₁ → E₂} : IsKMinorantOn K F S G ↔
      S ⊆ domMap F ∧ ∀ x ∈ S, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K (G x) y := by rfl

/-- A map `G : E₁ → E₂` is a *$K$-minorant* of `F` if it is a $K$-minorant on `domMap F`. -/
def IsKMinorant (K : Set E₂) (F : E₁ → WithTop E₂) (G : E₁ → E₂) : Prop :=
  IsKMinorantOn K F (domMap F) G
/-- Definitional equality for `IsKMinorant`. -/
lemma isKMinorant_def (K : Set E₂) (F : E₁ → WithTop E₂) (G : E₁ → E₂) :
    IsKMinorant K F G = IsKMinorantOn K F (domMap F) G := by rfl
@[simp, grind =] lemma isKMinorant_iff {K : Set E₂} {F : E₁ → WithTop E₂} {G : E₁ → E₂} :
    IsKMinorant K F G ↔
      ∀ x ∈ domMap F, ∃ y : E₂, F x = (y : WithTop E₂) ∧ coneLE K (G x) y := by
  rw [isKMinorant_def, isKMinorantOn_iff]; simp

end MajorantsMinorants

end Papers.arxiv_2107_00117

end
