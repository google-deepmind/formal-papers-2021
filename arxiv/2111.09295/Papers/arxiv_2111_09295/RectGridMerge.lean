module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.RectGridDefs

import Mathlib.Tactic

/-!
# Merging `ProcessLowerStars` on 2D Cubulated Rectangles

This module formalizes the two-rectangle merging theorem (`ThmRef{NEJ}`) for the
`ProcessLowerStars` algorithm on 2D cubulated rectangles, together with its vertical transpose,
directional neighborhood equivalences for distributed 2D digital image processing, and a genuine
2D digital image non-vacuity and naive-merge counterexample witness, from Section 3 of Douglas
Lenseth and Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric
parallelization"*, `arXiv:2111.09295v2`, under standard Lean axioms.

## Main declarations

- **Subcomplex lower-star uniqueness and star invariance**:
  `unique_lowerStar_vertex`, `mem_processLowerStars_iff_lowerStarPairs_of_subcomplex`, and
  `lowerStarPairs_eq_of_subcomplex_star_eq`.
- **Horizontal two-rectangle merge (`ThmRef{NEJ}`)**:
  `rectNbhd_inter_horiz_eq_cubicalNbhd`, `rectNbhd_horiz_inter_eq_inter_rectNbhd_horiz`,
  `processLowerStars_rect_subset_union_horiz`, `processLowerStars_rect_mistakes_eq_horiz`,
  `processLowerStars_rect_merge`, and `processLowerStars_rect_merge_horiz`.
- **Vertical two-rectangle merge (vertical transpose)**:
  `rectNbhd_inter_vert_eq_cubicalNbhd`, `rectNbhd_vert_inter_eq_inter_rectNbhd_vert`,
  `processLowerStars_rect_subset_union_vert`, `processLowerStars_rect_mistakes_eq_vert`,
  `processLowerStars_rect_merge_vert_cubicalNbhd`, and `processLowerStars_rect_merge_vert`.
- **2D digital image naive-merge failure and non-vacuity witness**:
  `rect_merge_digitalImage_witness`.

## Source correspondence

- Section 3 (`stubbornly.tex`, lines 789–803), Theorem `NEJ`:
  `processLowerStars_rect_subset_union_horiz`, `processLowerStars_rect_mistakes_eq_horiz`,
  `processLowerStars_rect_merge`, `processLowerStars_rect_merge_horiz`, and
  `rect_merge_digitalImage_witness`. Note that `a < b < c < d` and `e ≤ f` sharpen the stated
  condition `d - a ≥ 4` down to the exact boundary requirement `d - a ≥ 3`, while immediately
  covering all cases with `d - a ≥ 4`.
- Vertical transpose and directional `[1, 0]`/`[0, 1]` neighborhood identities for Section 4
  Algorithm 2 (`stubbornly.tex`, lines 819–885): `rectNbhd_inter_horiz_eq_cubicalNbhd`,
  `rectNbhd_horiz_inter_eq_inter_rectNbhd_horiz`, `rectNbhd_inter_vert_eq_cubicalNbhd`,
  `rectNbhd_vert_inter_eq_inter_rectNbhd_vert`, `processLowerStars_rect_merge_vert_cubicalNbhd`,
  and `processLowerStars_rect_merge_vert`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09295

section SubcomplexLowerStars

private theorem vertexSet_mono {ι : Type*} {L K : CubicalComplex ι} (hLK : L ≤ K) :
    L.vertexSet ⊆ K.vertexSet := fun _ hv ↦
  CubicalComplex.mem_vertexSet_iff.mpr (hLK (CubicalComplex.mem_vertexSet_iff.mp hv))

private theorem lowerStar_mono {ι : Type*} {L K : CubicalComplex ι} (hLK : L ≤ K)
    {g : (ι → Bool) → ℝ} {x : ι → Bool} :
    lowerStar L g x ⊆ lowerStar K g x := fun _ h ↦
  ⟨hLK h.1, h.2.1, h.2.2⟩

/-- When `g` is injective on `K.vertexSet`, any cell lying in the lower stars of `x₁` in `L₁ ≤ K`
and `x₂` in `L₂ ≤ K` determines a unique maximizing vertex `x₁ = x₂`. -/
theorem unique_lowerStar_vertex {ι : Type*} {K L₁ L₂ : CubicalComplex ι}
    (hL₁ : L₁ ≤ K) (hL₂ : L₂ ≤ K) {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet)
    {x₁ x₂ : ι → Bool} (hx₁ : x₁ ∈ L₁.vertexSet) (hx₂ : x₂ ∈ L₂.vertexSet)
    {σ : Subcube ι} (hσ₁ : σ ∈ lowerStar L₁ g x₁) (hσ₂ : σ ∈ lowerStar L₂ g x₂) :
    x₁ = x₂ := by
  obtain ⟨_, _, huniq⟩ := exists_unique_mem_lowerStar hg (hL₁ hσ₁.1)
  have h1 := huniq x₁ ⟨vertexSet_mono hL₁ hx₁, lowerStar_mono hL₁ hσ₁⟩
  have h2 := huniq x₂ ⟨vertexSet_mono hL₂ hx₂, lowerStar_mono hL₂ hσ₂⟩
  exact h1.trans h2.symm

/-- For any subcomplex `L ≤ K` and any vertex `x ∈ L.vertexSet` maximizing `g` on `p.face` in `K`,
a pair `p` belongs to `processLowerStars L g` iff it is generated in `lowerStarPairs L g x`. -/
theorem mem_processLowerStars_iff_lowerStarPairs_of_subcomplex {ι : Type*}
    {K L : CubicalComplex ι} (hLK : L ≤ K) {g : (ι → Bool) → ℝ}
    (hg : Set.InjOn g K.vertexSet) {x : ι → Bool} (hxL : x ∈ L.vertexSet)
    {p : CubicalCellPair ι} (hface : p.face ∈ lowerStar K g x) :
    p ∈ processLowerStars L g ↔ p ∈ lowerStarPairs L g x := by
  constructor
  · intro hpL
    obtain ⟨x', hx'L, hpx'⟩ := mem_processLowerStars_iff.mp hpL
    have hface' := (mem_lowerStar_of_mem_lowerStarPairs hx'L hpx').1
    obtain rfl : x' = x := unique_lowerStar_vertex hLK le_rfl hg hx'L (vertexSet_mono hLK hxL)
      hface' hface
    exact hpx'
  · intro hpx
    exact mem_processLowerStars_iff.mpr ⟨x, hxL, hpx⟩

/-- Two subcomplexes of `K` with identical cubical `1`-stars at `x` produce identical
`ProcessLowerStars` matchings on the lower star of `x`. -/
theorem lowerStarPairs_eq_of_subcomplex_star_eq {ι : Type*} {K L₁ L₂ : CubicalComplex ι}
    (hL₁ : L₁ ≤ K) {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet) {x : ι → Bool}
    (hstar : cubicalStar L₁ (CubicalComplex.point x) = cubicalStar L₂ (CubicalComplex.point x)) :
    lowerStarPairs L₁ g x = lowerStarPairs L₂ g x :=
  lowerStarPairs_eq_of_star_eq (hg.mono (vertexSet_mono hL₁)) hstar fun _ _ ↦ rfl

/-- Unified star-cover criterion characterizing exact merging of `processLowerStars` without patch
enlargement: yields containment in the naive union, exact characterization of boundary mistakes as
`V(U ⊓ W) \ V(N)`, and the corrected merge identity. -/
private theorem processLowerStars_merge_of_star_cover {ι : Type*}
    {K U W N : CubicalComplex ι} (hUK : U ≤ K) (hWK : W ≤ K) (hNK : N ≤ K) (hIN : U ⊓ W ≤ N)
    {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet)
    (hKcover : ∀ x ∈ K.vertexSet,
      (x ∈ U.vertexSet ∧ cubicalStar U (CubicalComplex.point x) =
        cubicalStar K (CubicalComplex.point x)) ∨
      (x ∈ W.vertexSet ∧ cubicalStar W (CubicalComplex.point x) =
        cubicalStar K (CubicalComplex.point x)))
    (hUcover : ∀ x ∈ U.vertexSet,
      cubicalStar U (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∨
      (x ∈ (U ⊓ W).vertexSet ∧ cubicalStar U (CubicalComplex.point x) =
        cubicalStar (U ⊓ W) (CubicalComplex.point x)))
    (hWcover : ∀ x ∈ W.vertexSet,
      cubicalStar W (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∨
      (x ∈ (U ⊓ W).vertexSet ∧ cubicalStar W (CubicalComplex.point x) =
        cubicalStar (U ⊓ W) (CubicalComplex.point x)))
    (hIcover : ∀ x ∈ (U ⊓ W).vertexSet,
      cubicalStar N (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∧
      (cubicalStar (U ⊓ W) (CubicalComplex.point x) = cubicalStar N (CubicalComplex.point x) ∨
       cubicalStar (U ⊓ W) (CubicalComplex.point x) = cubicalStar U (CubicalComplex.point x) ∨
       cubicalStar (U ⊓ W) (CubicalComplex.point x) = cubicalStar W (CubicalComplex.point x))) :
    processLowerStars K g ⊆ processLowerStars U g ∪ processLowerStars W g ∧
    (processLowerStars U g ∪ processLowerStars W g) \ processLowerStars K g =
      processLowerStars (U ⊓ W) g \ processLowerStars N g ∧
    processLowerStars K g =
      (processLowerStars U g ∪ processLowerStars W g) \
        (processLowerStars (U ⊓ W) g \ processLowerStars N g) := by
  have hIK : U ⊓ W ≤ K := inf_le_left.trans hUK
  have hsub : processLowerStars K g ⊆ processLowerStars U g ∪ processLowerStars W g := by
    intro p hpK
    obtain ⟨x, hxK, hpx⟩ := mem_processLowerStars_iff.mp hpK
    rcases hKcover x hxK with ⟨hxU, hst⟩ | ⟨hxW, hst⟩
    · left
      rw [mem_processLowerStars_iff]
      exact ⟨x, hxU, (lowerStarPairs_eq_of_subcomplex_star_eq hUK hg hst).symm ▸ hpx⟩
    · right
      rw [mem_processLowerStars_iff]
      exact ⟨x, hxW, (lowerStarPairs_eq_of_subcomplex_star_eq hWK hg hst).symm ▸ hpx⟩
  have hmist : (processLowerStars U g ∪ processLowerStars W g) \ processLowerStars K g =
      processLowerStars (U ⊓ W) g \ processLowerStars N g := by
    have hbranch : ∀ {A : CubicalComplex ι} (hAK : A ≤ K),
        (∀ x ∈ A.vertexSet,
          cubicalStar A (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∨
          (x ∈ (U ⊓ W).vertexSet ∧ cubicalStar A (CubicalComplex.point x) =
            cubicalStar (U ⊓ W) (CubicalComplex.point x))) →
        ∀ {p : CubicalCellPair ι}, p ∈ processLowerStars A g → p ∉ processLowerStars K g →
          p ∈ processLowerStars (U ⊓ W) g ∧ p ∉ processLowerStars N g := by
      intro A hAK hAcover p hpA hpK
      obtain ⟨x, hxA, hpx⟩ := mem_processLowerStars_iff.mp hpA
      rcases hAcover x hxA with hst | ⟨hxI, hst⟩
      · exfalso
        exact hpK (mem_processLowerStars_iff.mpr ⟨x, vertexSet_mono hAK hxA,
          lowerStarPairs_eq_of_subcomplex_star_eq hAK hg hst ▸ hpx⟩)
      · have hpxI : p ∈ lowerStarPairs (U ⊓ W) g x :=
          lowerStarPairs_eq_of_subcomplex_star_eq hAK hg hst ▸ hpx
        refine ⟨mem_processLowerStars_iff.mpr ⟨x, hxI, hpxI⟩, fun hpN ↦ hpK ?_⟩
        have hfaceK := lowerStar_mono hIK (mem_lowerStar_of_mem_lowerStarPairs hxI hpxI).1
        have hpxN := (mem_processLowerStars_iff_lowerStarPairs_of_subcomplex hNK hg
          (vertexSet_mono hIN hxI) hfaceK).mp hpN
        exact mem_processLowerStars_iff.mpr ⟨x, vertexSet_mono hIK hxI,
          lowerStarPairs_eq_of_subcomplex_star_eq hNK hg (hIcover x hxI).1 ▸ hpxN⟩
    ext p
    simp only [Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hpU | hpW, hpK⟩
      · exact hbranch hUK hUcover hpU hpK
      · exact hbranch hWK hWcover hpW hpK
    · rintro ⟨hpI, hpN⟩
      obtain ⟨x, hxI, hpxI⟩ := mem_processLowerStars_iff.mp hpI
      have hfaceK := lowerStar_mono hIK (mem_lowerStar_of_mem_lowerStarPairs hxI hpxI).1
      obtain ⟨hstNK, hstI⟩ := hIcover x hxI
      have hnotK : p ∉ processLowerStars K g := fun hpK ↦ by
        have hpxK := (mem_processLowerStars_iff_lowerStarPairs_of_subcomplex le_rfl hg
          (vertexSet_mono hIK hxI) hfaceK).mp hpK
        exact hpN (mem_processLowerStars_iff.mpr ⟨x, vertexSet_mono hIN hxI,
          (lowerStarPairs_eq_of_subcomplex_star_eq hNK hg hstNK).symm ▸ hpxK⟩)
      refine ⟨?_, hnotK⟩
      rcases hstI with hstIN | hstIU | hstIW
      · exfalso
        exact hpN (mem_processLowerStars_iff.mpr ⟨x, vertexSet_mono hIN hxI,
          lowerStarPairs_eq_of_subcomplex_star_eq hIK hg hstIN ▸ hpxI⟩)
      · left
        exact mem_processLowerStars_iff.mpr ⟨x, vertexSet_mono inf_le_left hxI,
          lowerStarPairs_eq_of_subcomplex_star_eq hIK hg hstIU ▸ hpxI⟩
      · right
        exact mem_processLowerStars_iff.mpr ⟨x, vertexSet_mono inf_le_right hxI,
          lowerStarPairs_eq_of_subcomplex_star_eq hIK hg hstIW ▸ hpxI⟩
  refine ⟨hsub, hmist, ?_⟩
  rw [← hmist]
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · intro hpK
    exact ⟨hsub hpK, fun h ↦ h.2 hpK⟩
  · rintro ⟨hpUW, hnot⟩
    by_contra hpK
    exact hnot ⟨hpUW, hpK⟩

end SubcomplexLowerStars

section HorizontalRectMerge

/-- For two horizontally overlapping 2D rectangles sharing the vertical range `[e, f]`, the
directional `(1, 0)`-neighborhood of their intersection inside the union equals its isotropic
`1`-neighborhood. -/
theorem rectNbhd_inter_horiz_eq_cubicalNbhd {a b c d e f : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hef : e ≤ f) :
    rectNbhd (rectComplex a d e f) (rectComplex a c e f ⊓ rectComplex b d e f) 1 0 =
      cubicalNbhd (rectComplex a d e f) (rectComplex a c e f ⊓ rectComplex b d e f) 1 := by
  have hinf : rectComplex a c e f ⊓ rectComplex b d e f = rectComplex b c e f := by
    rw [rectComplex_inf, max_eq_right hab, min_eq_left hcd, max_self, min_self]
  rw [hinf, rectNbhd_rectComplex hab hbc hcd le_rfl hef le_rfl 1 0,
    cubicalNbhd_rectComplex hab hbc hcd le_rfl hef le_rfl 1]
  congr 1 <;> omega

/-- The directional `(1, 0)`-neighborhood of a horizontal intersection equals the intersection of
the directional `(1, 0)`-neighborhoods of the two horizontally overlapping rectangles. -/
theorem rectNbhd_horiz_inter_eq_inter_rectNbhd_horiz {a b c d e f : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hef : e ≤ f) :
    rectNbhd (rectComplex a d e f) (rectComplex a c e f ⊓ rectComplex b d e f) 1 0 =
      rectNbhd (rectComplex a d e f) (rectComplex a c e f) 1 0 ⊓
        rectNbhd (rectComplex a d e f) (rectComplex b d e f) 1 0 := by
  have hinf : rectComplex a c e f ⊓ rectComplex b d e f = rectComplex b c e f := by
    rw [rectComplex_inf, max_eq_right hab, min_eq_left hcd, max_self, min_self]
  rw [hinf, rectNbhd_rectComplex hab hbc hcd le_rfl hef le_rfl 1 0,
    rectNbhd_rectComplex le_rfl (hab.trans hbc) hcd le_rfl hef le_rfl 1 0,
    rectNbhd_rectComplex hab (hbc.trans hcd) le_rfl le_rfl hef le_rfl 1 0,
    rectComplex_inf]
  congr 1 <;> omega

private theorem rect_horiz_merge_bundle {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hef : e ≤ f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    let K := rectComplex a d e f
    let U := rectComplex a c e f
    let W := rectComplex b d e f
    let N := cubicalNbhd K (U ⊓ W) 1
    processLowerStars K g ⊆ processLowerStars U g ∪ processLowerStars W g ∧
    (processLowerStars U g ∪ processLowerStars W g) \ processLowerStars K g =
      processLowerStars (U ⊓ W) g \ processLowerStars N g ∧
    processLowerStars K g =
      (processLowerStars U g ∪ processLowerStars W g) \
        (processLowerStars (U ⊓ W) g \ processLowerStars N g) := by
  intro K U W N
  have hUK : U ≤ K := rectComplex_mono le_rfl hcd.le le_rfl le_rfl
  have hWK : W ≤ K := rectComplex_mono hab.le le_rfl le_rfl le_rfl
  have hIK : U ⊓ W ≤ K := inf_le_left.trans hUK
  have hNK : N ≤ K := cubicalNbhd_le_self hIK 1
  have hIN : U ⊓ W ≤ N := le_cubicalNbhd_self hIK 1
  have hinf : U ⊓ W = rectComplex b c e f := by
    rw [rectComplex_inf, max_eq_right hab.le, min_eq_left hcd.le, max_self, min_self]
  have hN : N = rectComplex (b - 1) (c + 1) e f := by
    change cubicalNbhd K (U ⊓ W) 1 = _
    rw [hinf, cubicalNbhd_rectComplex hab.le hbc.le hcd.le le_rfl hef le_rfl 1]
    congr 1 <;> omega
  refine processLowerStars_merge_of_star_cover hUK hWK hNK hIN hg ?_ ?_ ?_ ?_
  · intro x hxK
    obtain ⟨i, j, hai, hid, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxK
    by_cases hic : i < c
    · left
      refine ⟨mem_vertexSet_rectComplex_iff.mpr ⟨i, j, hai, hic.le, hej, hjf, rfl⟩, ?_⟩
      rw [cubicalStar_point_rectComplex hai hic.le hej hjf,
        cubicalStar_point_rectComplex hai hid hej hjf]
      congr 1; omega
    · right
      refine ⟨mem_vertexSet_rectComplex_iff.mpr ⟨i, j, by omega, hid, hej, hjf, rfl⟩, ?_⟩
      rw [cubicalStar_point_rectComplex (by omega) hid hej hjf,
        cubicalStar_point_rectComplex hai hid hej hjf]
      congr 1; omega
  · intro x hxU
    obtain ⟨i, j, hai, hic, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxU
    by_cases hlt : i < c
    · left
      rw [cubicalStar_point_rectComplex hai hic hej hjf,
        cubicalStar_point_rectComplex hai (hic.trans hcd.le) hej hjf]
      congr 1; omega
    · right
      obtain rfl : c = i := by omega
      refine ⟨hinf ▸ mem_vertexSet_rectComplex_iff.mpr ⟨c, j, hbc.le, le_rfl, hej, hjf, rfl⟩, ?_⟩
      rw [hinf, cubicalStar_point_rectComplex hai le_rfl hej hjf,
        cubicalStar_point_rectComplex hbc.le le_rfl hej hjf]
      congr 1; omega
  · intro x hxW
    obtain ⟨i, j, hbi, hid, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxW
    by_cases hlt : b < i
    · left
      rw [cubicalStar_point_rectComplex hbi hid hej hjf,
        cubicalStar_point_rectComplex (hab.le.trans hbi) hid hej hjf]
      congr 1; omega
    · right
      obtain rfl : b = i := by omega
      refine ⟨hinf ▸ mem_vertexSet_rectComplex_iff.mpr ⟨b, j, le_rfl, hbc.le, hej, hjf, rfl⟩, ?_⟩
      rw [hinf, cubicalStar_point_rectComplex le_rfl hid hej hjf,
        cubicalStar_point_rectComplex le_rfl hbc.le hej hjf]
      congr 1; omega
  · intro x hxI
    rw [hinf] at hxI
    obtain ⟨i, j, hbi, hic, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxI
    constructor
    · rw [hN, cubicalStar_point_rectComplex (by omega) (by omega) hej hjf,
        cubicalStar_point_rectComplex (by omega) (by omega) hej hjf]
      congr 1 <;> omega
    · by_cases hltb : b < i
      · by_cases hltc : i < c
        · left
          rw [hinf, hN, cubicalStar_point_rectComplex hbi hic hej hjf,
            cubicalStar_point_rectComplex (by omega) (by omega) hej hjf]
          congr 1 <;> omega
        · right; left
          obtain rfl : i = c := by omega
          rw [hinf, cubicalStar_point_rectComplex hbc.le le_rfl hej hjf,
            cubicalStar_point_rectComplex (by omega) le_rfl hej hjf]
          congr 1; omega
      · right; right
        obtain rfl : i = b := by omega
        rw [hinf, cubicalStar_point_rectComplex le_rfl hbc.le hej hjf,
          cubicalStar_point_rectComplex le_rfl (by omega) hej hjf]
        congr 1; omega

/-- Without enlarging either patch, every `ProcessLowerStars` pair on the horizontal union
`[a, d] × [e, f]` already appears in `processLowerStars U g ∪ processLowerStars W g`. -/
theorem processLowerStars_rect_subset_union_horiz {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hef : e ≤ f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g ⊆
      processLowerStars (rectComplex a c e f) g ∪
        processLowerStars (rectComplex b d e f) g :=
  (rect_horiz_merge_bundle hab hbc hcd hef hg).1

/-- Exact characterization of boundary mistakes in the horizontal naive merge: the pairs in
`V(U) ∪ V(W)` absent from `V(K)` are precisely `V(U ⊓ W) \ V((U ⊓ W)[1])`. -/
theorem processLowerStars_rect_mistakes_eq_horiz {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hef : e ≤ f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    (processLowerStars (rectComplex a c e f) g ∪
        processLowerStars (rectComplex b d e f) g) \
      processLowerStars (rectComplex a d e f) g =
      processLowerStars (rectComplex a c e f ⊓ rectComplex b d e f) g \
        processLowerStars
          (cubicalNbhd (rectComplex a d e f) (rectComplex a c e f ⊓ rectComplex b d e f) 1) g :=
  (rect_horiz_merge_bundle hab hbc hcd hef hg).2.1

/-- **Two-Rectangle Merging Theorem for `ProcessLowerStars` (`ThmRef{NEJ}`)**: for nested integers
`a < b < c < d` (in particular whenever `4 ≤ d - a` with `a < b < c < d`) and `e ≤ f`, writing
`K = [a, d] × [e, f]`, `U = [a, c] × [e, f]`, and `W = [b, d] × [e, f]`, `ProcessLowerStars`
merges without enlarging `U` or `W` via
`V(K) = (V(U) ∪ V(W)) \ (V(U ⊓ W) \ V((U ⊓ W)[1]))`. -/
theorem processLowerStars_rect_merge {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hef : e ≤ f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g =
      (processLowerStars (rectComplex a c e f) g ∪
        processLowerStars (rectComplex b d e f) g) \
      (processLowerStars (rectComplex a c e f ⊓ rectComplex b d e f) g \
        processLowerStars
          (cubicalNbhd (rectComplex a d e f) (rectComplex a c e f ⊓ rectComplex b d e f) 1) g) :=
  (rect_horiz_merge_bundle hab hbc hcd hef hg).2.2

/-- Horizontal two-rectangle merge formula expressed with the directional `(1, 0)`-neighborhood
`(U ⊓ W)[1, 0]` used in the distributed 2D digital image algorithm. -/
theorem processLowerStars_rect_merge_horiz {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hef : e ≤ f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g =
      (processLowerStars (rectComplex a c e f) g ∪
        processLowerStars (rectComplex b d e f) g) \
      (processLowerStars (rectComplex a c e f ⊓ rectComplex b d e f) g \
        processLowerStars
          (rectNbhd (rectComplex a d e f) (rectComplex a c e f ⊓ rectComplex b d e f) 1 0) g) := by
  rw [rectNbhd_inter_horiz_eq_cubicalNbhd hab.le hbc.le hcd.le hef]
  exact processLowerStars_rect_merge hab hbc hcd hef hg

end HorizontalRectMerge

section VerticalRectMerge

/-- For two vertically overlapping 2D rectangles sharing the horizontal range `[a, d]`, the
directional `(0, 1)`-neighborhood of their intersection inside the union equals its isotropic
`1`-neighborhood. -/
theorem rectNbhd_inter_vert_eq_cubicalNbhd {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e ≤ e₁) (hef₁ : e₁ ≤ f₁) (hf : f₁ ≤ f) :
    rectNbhd (rectComplex a d e f) (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) 0 1 =
      cubicalNbhd (rectComplex a d e f) (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) 1 := by
  have hinf : rectComplex a d e f₁ ⊓ rectComplex a d e₁ f = rectComplex a d e₁ f₁ := by
    rw [rectComplex_inf, max_self, min_self, max_eq_right he, min_eq_left hf]
  rw [hinf, rectNbhd_rectComplex le_rfl had le_rfl he hef₁ hf 0 1,
    cubicalNbhd_rectComplex le_rfl had le_rfl he hef₁ hf 1]
  congr 1 <;> omega

/-- The directional `(0, 1)`-neighborhood of a vertical intersection equals the intersection of
the directional `(0, 1)`-neighborhoods of the two vertically overlapping rectangles. -/
theorem rectNbhd_vert_inter_eq_inter_rectNbhd_vert {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e ≤ e₁) (hef₁ : e₁ ≤ f₁) (hf : f₁ ≤ f) :
    rectNbhd (rectComplex a d e f) (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) 0 1 =
      rectNbhd (rectComplex a d e f) (rectComplex a d e f₁) 0 1 ⊓
        rectNbhd (rectComplex a d e f) (rectComplex a d e₁ f) 0 1 := by
  have hinf : rectComplex a d e f₁ ⊓ rectComplex a d e₁ f = rectComplex a d e₁ f₁ := by
    rw [rectComplex_inf, max_self, min_self, max_eq_right he, min_eq_left hf]
  rw [hinf, rectNbhd_rectComplex le_rfl had le_rfl he hef₁ hf 0 1,
    rectNbhd_rectComplex le_rfl had le_rfl le_rfl (he.trans hef₁) hf 0 1,
    rectNbhd_rectComplex le_rfl had le_rfl he (hef₁.trans hf) le_rfl 0 1,
    rectComplex_inf]
  congr 1 <;> omega

private theorem rect_vert_merge_bundle {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e < e₁) (hef₁ : e₁ < f₁) (hf : f₁ < f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    let K := rectComplex a d e f
    let U := rectComplex a d e f₁
    let W := rectComplex a d e₁ f
    let N := cubicalNbhd K (U ⊓ W) 1
    processLowerStars K g ⊆ processLowerStars U g ∪ processLowerStars W g ∧
    (processLowerStars U g ∪ processLowerStars W g) \ processLowerStars K g =
      processLowerStars (U ⊓ W) g \ processLowerStars N g ∧
    processLowerStars K g =
      (processLowerStars U g ∪ processLowerStars W g) \
        (processLowerStars (U ⊓ W) g \ processLowerStars N g) := by
  intro K U W N
  have hUK : U ≤ K := rectComplex_mono le_rfl le_rfl le_rfl hf.le
  have hWK : W ≤ K := rectComplex_mono le_rfl le_rfl he.le le_rfl
  have hIK : U ⊓ W ≤ K := inf_le_left.trans hUK
  have hNK : N ≤ K := cubicalNbhd_le_self hIK 1
  have hIN : U ⊓ W ≤ N := le_cubicalNbhd_self hIK 1
  have hinf : U ⊓ W = rectComplex a d e₁ f₁ := by
    rw [rectComplex_inf, max_self, min_self, max_eq_right he.le, min_eq_left hf.le]
  have hN : N = rectComplex a d (e₁ - 1) (f₁ + 1) := by
    change cubicalNbhd K (U ⊓ W) 1 = _
    rw [hinf, cubicalNbhd_rectComplex le_rfl had le_rfl he.le hef₁.le hf.le 1]
    congr 1 <;> omega
  refine processLowerStars_merge_of_star_cover hUK hWK hNK hIN hg ?_ ?_ ?_ ?_
  · intro x hxK
    obtain ⟨i, j, hai, hid, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxK
    by_cases hjf₁ : j < f₁
    · left
      refine ⟨mem_vertexSet_rectComplex_iff.mpr ⟨i, j, hai, hid, hej, hjf₁.le, rfl⟩, ?_⟩
      rw [cubicalStar_point_rectComplex hai hid hej hjf₁.le,
        cubicalStar_point_rectComplex hai hid hej hjf]
      congr 1; omega
    · right
      refine ⟨mem_vertexSet_rectComplex_iff.mpr ⟨i, j, hai, hid, by omega, hjf, rfl⟩, ?_⟩
      rw [cubicalStar_point_rectComplex hai hid (by omega) hjf,
        cubicalStar_point_rectComplex hai hid hej hjf]
      congr 1; omega
  · intro x hxU
    obtain ⟨i, j, hai, hid, hej, hjf₁, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxU
    by_cases hlt : j < f₁
    · left
      rw [cubicalStar_point_rectComplex hai hid hej hjf₁,
        cubicalStar_point_rectComplex hai hid hej (hjf₁.trans hf.le)]
      congr 1; omega
    · right
      obtain rfl : f₁ = j := by omega
      refine ⟨hinf ▸ mem_vertexSet_rectComplex_iff.mpr ⟨i, f₁, hai, hid, hef₁.le, le_rfl, rfl⟩, ?_⟩
      rw [hinf, cubicalStar_point_rectComplex hai hid hej le_rfl,
        cubicalStar_point_rectComplex hai hid hef₁.le le_rfl]
      congr 1; omega
  · intro x hxW
    obtain ⟨i, j, hai, hid, he₁j, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxW
    by_cases hlt : e₁ < j
    · left
      rw [cubicalStar_point_rectComplex hai hid he₁j hjf,
        cubicalStar_point_rectComplex hai hid (he.le.trans he₁j) hjf]
      congr 1; omega
    · right
      obtain rfl : e₁ = j := by omega
      refine ⟨hinf ▸ mem_vertexSet_rectComplex_iff.mpr ⟨i, e₁, hai, hid, le_rfl, hef₁.le, rfl⟩, ?_⟩
      rw [hinf, cubicalStar_point_rectComplex hai hid le_rfl hjf,
        cubicalStar_point_rectComplex hai hid le_rfl hef₁.le]
      congr 1; omega
  · intro x hxI
    rw [hinf] at hxI
    obtain ⟨i, j, hai, hid, he₁j, hjf₁, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxI
    constructor
    · rw [hN, cubicalStar_point_rectComplex hai hid (by omega) (by omega),
        cubicalStar_point_rectComplex hai hid (by omega) (by omega)]
      congr 1 <;> omega
    · by_cases hlte : e₁ < j
      · by_cases hltf : j < f₁
        · left
          rw [hinf, hN, cubicalStar_point_rectComplex hai hid he₁j hjf₁,
            cubicalStar_point_rectComplex hai hid (by omega) (by omega)]
          congr 1 <;> omega
        · right; left
          obtain rfl : j = f₁ := by omega
          rw [hinf, cubicalStar_point_rectComplex hai hid hef₁.le le_rfl,
            cubicalStar_point_rectComplex hai hid (by omega) le_rfl]
          congr 1; omega
      · right; right
        obtain rfl : j = e₁ := by omega
        rw [hinf, cubicalStar_point_rectComplex hai hid le_rfl hef₁.le,
          cubicalStar_point_rectComplex hai hid le_rfl (by omega)]
        congr 1; omega

/-- Without enlarging either patch, every `ProcessLowerStars` pair on the vertical union
`[a, d] × [e, f]` already appears in `processLowerStars U g ∪ processLowerStars W g`. -/
theorem processLowerStars_rect_subset_union_vert {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e < e₁) (hef₁ : e₁ < f₁) (hf : f₁ < f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g ⊆
      processLowerStars (rectComplex a d e f₁) g ∪
        processLowerStars (rectComplex a d e₁ f) g :=
  (rect_vert_merge_bundle had he hef₁ hf hg).1

/-- Exact characterization of boundary mistakes in the vertical naive merge: the pairs in
`V(U) ∪ V(W)` absent from `V(K)` are precisely `V(U ⊓ W) \ V((U ⊓ W)[1])`. -/
theorem processLowerStars_rect_mistakes_eq_vert {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e < e₁) (hef₁ : e₁ < f₁) (hf : f₁ < f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    (processLowerStars (rectComplex a d e f₁) g ∪
        processLowerStars (rectComplex a d e₁ f) g) \
      processLowerStars (rectComplex a d e f) g =
      processLowerStars (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) g \
        processLowerStars
          (cubicalNbhd (rectComplex a d e f) (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) 1) g :=
  (rect_vert_merge_bundle had he hef₁ hf hg).2.1

/-- Vertical transpose of the two-rectangle merging theorem for `ProcessLowerStars` with the
isotropic `1`-neighborhood `(U ⊓ W)[1]`. -/
theorem processLowerStars_rect_merge_vert_cubicalNbhd {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e < e₁) (hef₁ : e₁ < f₁) (hf : f₁ < f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g =
      (processLowerStars (rectComplex a d e f₁) g ∪
        processLowerStars (rectComplex a d e₁ f) g) \
      (processLowerStars (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) g \
        processLowerStars
          (cubicalNbhd (rectComplex a d e f) (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) 1) g) :=
  (rect_vert_merge_bundle had he hef₁ hf hg).2.2

/-- Vertical transpose of the two-rectangle merging theorem for `ProcessLowerStars`, expressed with
the directional `(0, 1)`-neighborhood `(U ⊓ W)[0, 1]` used in the distributed 2D digital image
algorithm. -/
theorem processLowerStars_rect_merge_vert {a d e e₁ f₁ f : ℕ}
    (had : a ≤ d) (he : e < e₁) (hef₁ : e₁ < f₁) (hf : f₁ < f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g =
      (processLowerStars (rectComplex a d e f₁) g ∪
        processLowerStars (rectComplex a d e₁ f) g) \
      (processLowerStars (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) g \
        processLowerStars
          (rectNbhd (rectComplex a d e f)
            (rectComplex a d e f₁ ⊓ rectComplex a d e₁ f) 0 1) g) := by
  rw [rectNbhd_inter_vert_eq_cubicalNbhd had he.le hef₁.le hf.le]
  exact processLowerStars_rect_merge_vert_cubicalNbhd had he hef₁ hf hg

end VerticalRectMerge

section DigitalImageWitness

private theorem pathVertex_apply_eq (n k : ℕ) : pathVertex n k = decide (k < n) := rfl

private theorem rectHorizEdge_isFiniteDim (i j : ℕ) : (rectHorizEdge i j).IsFiniteDim := by
  rw [rectHorizEdge_def, Subcube.isFiniteDim_sumEquivProd_iff, OrderIso.apply_symm_apply]
  exact ⟨pathEdge_isFiniteDim i, Subcube.isFiniteDim_vertex _⟩

private theorem rectHorizEdge_injective : Function.Injective2 rectHorizEdge := by
  intro i₁ j₁ i₂ j₂ h
  rw [rectHorizEdge_def, rectHorizEdge_def] at h
  have hp := Subcube.sumEquivProd.symm.injective h
  exact ⟨pathEdge_injective (Prod.mk.inj hp).1,
    pathVertex_injective (Subcube.vertex_injective (Prod.mk.inj hp).2)⟩

private theorem vertex_rectVertex_ne_rectHorizEdge (i₁ j₁ i₂ j₂ : ℕ) :
    Subcube.vertex (rectVertex i₁ j₁) ≠ rectHorizEdge i₂ j₂ := by
  intro h
  have hdim := congrArg Subcube.dim h
  rw [Subcube.dim_vertex, rectHorizEdge_dim] at hdim
  omega

private theorem mem_verts_rectHorizEdge_iff (i j : ℕ) (v : ℕ ⊕ ℕ → Bool) :
    v ∈ (rectHorizEdge i j).verts ↔ v = rectVertex i j ∨ v = rectVertex (i + 1) j := by
  rw [rectHorizEdge_def, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq,
    mem_verts_pathEdge_iff, Subcube.verts_vertex, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · left; ext z; cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
    · right; ext z; cases z with
      | inl k => simpa [rectVertex_inl] using congrFun h1 k
      | inr k => simpa [rectVertex_inr] using congrFun h2 k
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (funext fun k ↦ rectVertex_inl i j k),
        funext fun k ↦ rectVertex_inr i j k⟩
    · exact ⟨Or.inr (funext fun k ↦ rectVertex_inl (i + 1) j k),
        funext fun k ↦ rectVertex_inr (i + 1) j k⟩

private theorem rectVertex_le_rectHorizEdge_left (i j : ℕ) :
    Subcube.vertex (rectVertex i j) ≤ rectHorizEdge i j :=
  Subcube.vertex_le_iff.mpr ((mem_verts_rectHorizEdge_iff i j _).mpr (Or.inl rfl))

private theorem rectVertex_le_rectHorizEdge_right (i j : ℕ) :
    Subcube.vertex (rectVertex (i + 1) j) ≤ rectHorizEdge i j :=
  Subcube.vertex_le_iff.mpr ((mem_verts_rectHorizEdge_iff i j _).mpr (Or.inr rfl))

private theorem lex_irrefl_and_asymm_2d : ∀ l₁ l₂ : List ℝ,
    List.Lex (· < ·) l₁ l₂ → ¬ (List.Lex (· < ·) l₂ l₁ ∨ l₁ = l₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h1
    cases h1
    rintro (h2 | h2)
    · cases h2
    · exact absurd h2 (fun h ↦ by cases h)
  | cons x xs ih =>
    intro l₂ h1
    cases l₂ with
    | nil => cases h1
    | cons y ys =>
      rintro (h2 | h2)
      · cases h1 with
        | rel hxy => cases h2 with | rel hyx => linarith | cons => linarith
        | cons hxs =>
          cases h2 with
          | rel hyx => linarith
          | cons hys => exact ih ys hxs (Or.inl hys)
      · rcases List.cons.inj h2 with ⟨rfl, rfl⟩
        cases h1 with
        | rel hxx => exact lt_irrefl x hxx
        | cons hxs => exact ih xs hxs (Or.inr rfl)

private theorem lowerStarPairs_singleton_edge {ι : Type*} {K : CubicalComplex ι}
    {g : (ι → Bool) → ℝ} {x : ι → Bool} {e : Subcube ι}
    (hedim : e.dim = 1) (hle : Subcube.vertex x ≤ e)
    (hlow : lowerStar K g x = {Subcube.vertex x, e}) :
    lowerStarPairs K g x =
      {⟨Subcube.vertex x, e, hle, by rw [hedim, Subcube.dim_vertex]⟩} := by
  classical
  set L : Finset (Subcube ι) := {Subcube.vertex x, e}
  have hlowL : lowerStar K g x = (L : Set (Subcube ι)) := by simpa [L] using hlow
  rw [lowerStarPairs_eq_of_finset hlowL]
  have hvx : Subcube.vertex x ∈ L := Finset.mem_insert_self _ _
  have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {e} := by
    ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hs⟩ <;> [simp at hs; rfl]
    · rintro rfl; exact ⟨Or.inr rfl, hedim⟩
  have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty := ⟨e, hc1 ▸ Finset.mem_singleton_self _⟩
  have hmin : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 = e :=
    Finset.mem_singleton.mp (hc1 ▸ minCellByG_mem (g := g) h1)
  have hpair : Subcube.vertex x ≤ minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1 := by
    rw [hmin]; exact ⟨hle, by rw [hedim, Subcube.dim_vertex]⟩
  rw [runLowerStarFinset_of_nonempty g x L hvx h1 hpair]
  dsimp only
  set used₀ : Finset (Subcube ι) :=
    insert (Subcube.vertex x) {minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1}
  have hpq1 : readyCofacesIn L used₀ (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
    ext z
    simp only [mem_readyCofacesIn, L, used₀, hmin, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) _ hdim _
    · exact absurd hdim (by simp [hedim])
    · rw [hedim] at hdim; omega
  have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1) = ∅ := by
    rw [hmin, hc1, Finset.erase_singleton]
  rw [hpq1, hpq0, runLowerStarLoop_eq_done g L used₀ ∅ ∅ _ ∅
    ⟨Finset.empty_subset _, Finset.empty_subset _⟩ Finset.not_nonempty_empty
    Finset.not_nonempty_empty]
  simp only [Finset.coe_singleton]
  congr 1; ext1 <;> [rfl; exact hmin]

private theorem lowerStarPairs_pair_edges {ι : Type*} {K : CubicalComplex ι}
    {g : (ι → Bool) → ℝ} {x : ι → Bool} {e₁ e₂ : Subcube ι}
    (hne : e₁ ≠ e₂) (hd₁ : e₁.dim = 1) (hd₂ : e₂.dim = 1) (hle₁ : Subcube.vertex x ≤ e₁)
    (hlow : lowerStar K g x = {Subcube.vertex x, e₁, e₂})
    (hlt : List.Lex (· < ·) (cellSignature g e₁) (cellSignature g e₂)) :
    lowerStarPairs K g x =
      {⟨Subcube.vertex x, e₁, hle₁, by rw [hd₁, Subcube.dim_vertex]⟩} := by
  classical
  set L : Finset (Subcube ι) := {Subcube.vertex x, e₁, e₂}
  have hlowL : lowerStar K g x = (L : Set (Subcube ι)) := by simpa [L] using hlow
  rw [lowerStarPairs_eq_of_finset hlowL]
  have hvx : Subcube.vertex x ∈ L := Finset.mem_insert_self _ _
  have hc1 : L.filter (fun σ ↦ σ.dim = 1) = {e₁, e₂} := by
    ext σ; simp only [L, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hs⟩
      · simp at hs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hd₁⟩
      · exact ⟨Or.inr (Or.inr rfl), hd₂⟩
  have he₁_mem : e₁ ∈ L.filter (fun σ ↦ σ.dim = 1) := hc1 ▸ Finset.mem_insert_self _ _
  have h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty := ⟨e₁, he₁_mem⟩
  have hmin : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 = e₁ := by
    have hm : minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∈ ({e₁, e₂} : Finset (Subcube ι)) := by
      rw [← hc1]; exact minCellByG_mem (g := g) h1
    rcases Finset.mem_insert.mp hm with h | h
    · exact h
    · exfalso
      have h2 := Finset.mem_singleton.mp h
      have hle' := minCellByG_min (g := g) h1 he₁_mem
      rw [h2] at hle'
      exact lex_irrefl_and_asymm_2d _ _ hlt (hle'.imp id Eq.symm)
  have hpair : Subcube.vertex x ≤ minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1 := by
    rw [hmin]; exact ⟨hle₁, by rw [hd₁, Subcube.dim_vertex]⟩
  rw [runLowerStarFinset_of_nonempty g x L hvx h1 hpair]
  dsimp only
  set τ₀ := minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1
  set used₀ : Finset (Subcube ι) := insert (Subcube.vertex x) {τ₀}
  have hpq1 : readyCofacesIn L used₀ τ₀ = ∅ := by
    ext z
    simp only [mem_readyCofacesIn, L, used₀, τ₀, hmin, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) _ hdim _
    · exact absurd hdim (by simp [hd₁])
    · rw [hd₁] at hdim; omega
    · rw [hd₁, hd₂] at hdim; omega
  have hpq0 : (L.filter fun σ ↦ σ.dim = 1).erase τ₀ = {e₂} := by
    rw [show τ₀ = e₁ from hmin, hc1]
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hz, h⟩ ↦ h.resolve_left hz, fun h ↦ by subst h; exact ⟨hne.symm, Or.inr rfl⟩⟩
  rw [hpq1, hpq0]
  have hve₂ : e₂ ≠ Subcube.vertex x := fun h ↦ by
    have := congrArg Subcube.dim h; rw [hd₂, Subcube.dim_vertex] at this; omega
  have hsub0 : (∅ : Finset (Subcube ι)) ⊆ L \ used₀ ∧ ({e₂} : Finset (Subcube ι)) ⊆ L \ used₀ := by
    refine ⟨Finset.empty_subset _, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)⟩
    · simp [L]
    · simp only [used₀, τ₀, hmin, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hve₂, hne.symm⟩
  have hpq0ne : ({e₂} : Finset (Subcube ι)).Nonempty := Finset.singleton_nonempty _
  rw [runLowerStarLoop_eq_step2 g L used₀ ∅ {e₂} _ ∅ hsub0 Finset.not_nonempty_empty hpq0ne]
  have hmin2 : minCellByG g ({e₂} : Finset (Subcube ι)) hpq0ne = e₂ :=
    Finset.mem_singleton.mp (minCellByG_mem (g := g) hpq0ne)
  rw [hmin2, Finset.erase_singleton]
  have hpq1' : readyCofacesIn L (insert e₂ used₀) e₂ = ∅ := by
    ext z
    simp only [mem_readyCofacesIn, L, used₀, τ₀, hmin, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl | rfl) _ hdim _
    · exact absurd hdim (by simp [hd₂])
    · rw [hd₁, hd₂] at hdim; omega
    · rw [hd₂] at hdim; omega
  rw [hpq1', runLowerStarLoop_eq_done g L (insert e₂ used₀) ∅ ∅ _ _
    ⟨Finset.empty_subset _, Finset.empty_subset _⟩ Finset.not_nonempty_empty
    Finset.not_nonempty_empty]
  simp only [Finset.coe_singleton]
  congr 1; ext1 <;> [rfl; exact hmin]

private theorem cellSignature_two_verts {ι : Type*} {g : (ι → Bool) → ℝ} {e : Subcube ι}
    (hfin : e.IsFiniteDim) {u v : ι → Bool} (hvu : g v < g u)
    (hvert : ∀ z, z ∈ e.verts ↔ z = u ∨ z = v) :
    cellSignature g e = [g u, g v] := by
  classical
  let instV : Fintype e.verts := (verts_finite_of_isFiniteDim hfin).fintype
  rw [cellSignature_of_isFiniteDim g hfin instV]
  have hv : @Set.toFinset _ e.verts instV = {u, v} := by
    ext z
    rw [@Set.mem_toFinset _ _ instV, hvert]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  set s : Finset ℝ := {g u, g v}
  have himg : (@Set.toFinset _ e.verts instV).image g = s := by
    rw [hv]
    ext r
    simp only [s, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨u, Or.inl rfl, rfl⟩
      · exact ⟨v, Or.inr rfl, rfl⟩
  rw [himg]
  have hpair := s.pairwise_sort (· ≥ ·)
  have hnodup : (s.sort (· ≥ ·)).Nodup := s.sort_nodup _
  have hmem : ∀ r, r ∈ s.sort (· ≥ ·) ↔ r = g u ∨ r = g v := fun r ↦ by
    simp only [s, Finset.mem_sort, Finset.mem_insert, Finset.mem_singleton]
  generalize hl : s.sort (· ≥ ·) = l at hpair hnodup hmem
  rcases l with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, rs⟩⟩⟩
  · exact absurd ((hmem (g u)).mpr (Or.inl rfl)) (by simp)
  · have h1 := (hmem (g u)).mpr (Or.inl rfl)
    have h2 := (hmem (g v)).mpr (Or.inr rfl)
    simp only [List.mem_singleton] at h1 h2
    linarith
  · have h1 := (hmem r₁).mp (by simp)
    have h2 := (hmem r₂).mp (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hnodup.1.1
    · rfl
    · exfalso
      have hrel : g v ≥ g u := (List.pairwise_cons.mp hpair).1 (g u) (by simp)
      linarith
    · exact absurd rfl hnodup.1.1
  · exfalso
    have h1 := (hmem r₁).mp (by simp)
    have h2 := (hmem r₂).mp (by simp)
    have h3 := (hmem r₃).mp (by simp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> tauto

/-- **2D Digital Image Naive-Merge Failure and Non-Vacuity Witness**: on the genuine 2D cubulated
rectangle `K = [0, 4] × [0, 1]` (containing four `2`-dimensional pixel cells, with `U = [0, 3] ×
[0, 1]` and `W = [1, 4] × [0, 1]` overlapping on two `2`-cells including `rectCell2D 1 0`) and an
injective grayscale function `g` with profile `0, 1, 3, 4, 2` on row `j = 0` and `+10` on row
`j = 1`, the naive merge `V(U) ∪ V(W)` strictly differs from `V(K)` due to the boundary mistake
`((3, 0) ≤ [2, 3] × {0}) ∈ V(U) \ V(K)`, while `processLowerStars_rect_merge` recovers `V(K)`
exactly. -/
theorem rect_merge_digitalImage_witness :
    let K : CubicalComplex (ℕ ⊕ ℕ) := rectComplex 0 4 0 1
    let U : CubicalComplex (ℕ ⊕ ℕ) := rectComplex 0 3 0 1
    let W : CubicalComplex (ℕ ⊕ ℕ) := rectComplex 1 4 0 1
    let g : (ℕ ⊕ ℕ → Bool) → ℝ := fun v ↦
      (if v (Sum.inl 0) = false then 0
       else if v (Sum.inl 1) = false then 1
       else if v (Sum.inl 2) = false then 3
       else if v (Sum.inl 3) = false then 4
       else 2) +
      (if v (Sum.inr 0) = true then 10 else 0)
    U ⊔ W = K ∧
    rectCell2D 1 0 ∈ U ⊓ W ∧
    Set.InjOn g K.vertexSet ∧
    processLowerStars K g ≠ processLowerStars U g ∪ processLowerStars W g ∧
    processLowerStars K g =
      (processLowerStars U g ∪ processLowerStars W g) \
        (processLowerStars (U ⊓ W) g \ processLowerStars (cubicalNbhd K (U ⊓ W) 1) g) := by
  intro K U W g
  have hval : ∀ i j : ℕ, i ≤ 4 → j ≤ 1 →
      g (rectVertex i j) =
        (if i = 0 then (0 : ℝ) else if i = 1 then 1 else if i = 2 then 3
         else if i = 3 then 4 else 2) + (if j = 1 then 10 else 0) := by
    intro i j hi hj
    dsimp only [g]
    simp only [rectVertex_inl, rectVertex_inr, pathVertex_apply_eq]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> norm_num
  have hg : Set.InjOn g K.vertexSet := by
    intro x hx y hy hxy
    obtain ⟨i₁, j₁, _, hi₁, _, hj₁, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hx
    obtain ⟨i₂, j₂, _, hi₂, _, hj₂, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hy
    rw [hval i₁ j₁ hi₁ hj₁, hval i₂ j₂ hi₂ hj₂] at hxy
    rcases (by omega : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 ∨ i₁ = 4) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : j₁ = 0 ∨ j₁ = 1) with rfl | rfl <;>
      rcases (by omega : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 ∨ i₂ = 4) with
          rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : j₂ = 0 ∨ j₂ = 1) with rfl | rfl <;>
      first | rfl | (norm_num at hxy)
  have hsup : U ⊔ W = K := rectComplex_sup_horiz (by omega) (by omega) (by omega) 0 1
  have hpix : rectCell2D 1 0 ∈ U ⊓ W := by
    rw [CubicalComplex.mem_inf_iff, rectCell2D_mem_rectComplex_iff, rectCell2D_mem_rectComplex_iff]
    omega
  have hmerge := processLowerStars_rect_merge (a := 0) (b := 1) (c := 3) (d := 4)
    (e := 0) (f := 1) (by omega) (by omega) (by omega) (by omega) hg
  refine ⟨hsup, hpix, hg, ?_, hmerge⟩
  have hlow_char : ∀ {d : ℕ}, 3 ≤ d → d ≤ 4 → ∀ σ : Subcube (ℕ ⊕ ℕ),
      σ ∈ lowerStar (rectComplex 0 d 0 1) g (rectVertex 3 0) ↔
        σ = Subcube.vertex (rectVertex 3 0) ∨ σ = rectHorizEdge 2 0 ∨
          (d = 4 ∧ σ = rectHorizEdge 3 0) := by
    intro d h3d hd4 σ
    rw [mem_lowerStar_iff, CubicalComplex.mem_cells_iff, mem_rectComplex_iff,
      mem_pathComplex_iff, mem_pathComplex_iff]
    have hσeq : σ = Subcube.sumEquivProd.symm
        ((Subcube.sumEquivProd σ).1, (Subcube.sumEquivProd σ).2) :=
      (Subcube.sumEquivProd.symm_apply_apply σ).symm
    constructor
    · rintro ⟨⟨hc₁, hc₂⟩, hv30, hmax⟩
      have hv_split : pathVertex 3 ∈ (Subcube.sumEquivProd σ).1.verts ∧
          pathVertex 0 ∈ (Subcube.sumEquivProd σ).2.verts := by
        rw [hσeq, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq] at hv30
        have h1 : rectVertex 3 0 ∘ Sum.inl = pathVertex 3 := funext fun k ↦ rectVertex_inl 3 0 k
        have h2 : rectVertex 3 0 ∘ Sum.inr = pathVertex 0 := funext fun k ↦ rectVertex_inr 3 0 k
        exact ⟨h1 ▸ hv30.1, h2 ▸ hv30.2⟩
      have hc₂_eq : (Subcube.sumEquivProd σ).2 = Subcube.vertex (pathVertex 0) := by
        rcases hc₂ with ⟨j, _, hj, h2⟩ | ⟨j, _, hj, h2⟩
        · rw [h2, Subcube.verts_vertex, Set.mem_singleton_iff, pathVertex_inj_iff] at hv_split
          obtain rfl : j = 0 := hv_split.2.symm
          exact h2
        · exfalso
          obtain rfl : j = 0 := by omega
          have hv31 : rectVertex 3 1 ∈ σ.verts := by
            rw [hσeq, Subcube.verts_sumEquivProd_symm, Set.mem_ofPred_eq]
            have h1 : rectVertex 3 1 ∘ Sum.inl = pathVertex 3 :=
              funext fun k ↦ rectVertex_inl 3 1 k
            have h2' : rectVertex 3 1 ∘ Sum.inr = pathVertex 1 :=
              funext fun k ↦ rectVertex_inr 3 1 k
            refine ⟨h1.symm ▸ hv_split.1, ?_⟩
            rw [h2, mem_verts_pathEdge_iff]
            exact Or.inr h2'
          have hle := hmax (rectVertex 3 1) hv31
          rw [hval 3 1 (by omega) (by omega), hval 3 0 (by omega) (by omega)] at hle
          norm_num at hle
      rcases hc₁ with ⟨i, _, hi, h1⟩ | ⟨i, _, hi, h1⟩
      · rw [h1, Subcube.verts_vertex, Set.mem_singleton_iff, pathVertex_inj_iff] at hv_split
        obtain rfl : i = 3 := hv_split.1.symm
        left
        rw [hσeq, h1, hc₂_eq, ← vertex_sumElim_eq_sumEquivProd_symm, ← rectVertex_def]
      · rw [h1, mem_verts_pathEdge_iff, pathVertex_inj_iff, pathVertex_inj_iff] at hv_split
        rcases hv_split.1 with hi3 | hi3
        · obtain rfl : i = 3 := hi3.symm
          right; right
          refine ⟨by omega, ?_⟩
          rw [hσeq, h1, hc₂_eq, ← rectHorizEdge_def]
        · obtain rfl : i = 2 := by omega
          right; left
          rw [hσeq, h1, hc₂_eq, ← rectHorizEdge_def]
    · rintro (rfl | rfl | ⟨rfl, rfl⟩)
      · refine ⟨⟨Or.inl ⟨3, by omega, h3d, ?_⟩, Or.inl ⟨0, le_rfl, by omega, ?_⟩⟩, by simp, ?_⟩
        · rw [rectVertex_def, vertex_sumElim_eq_sumEquivProd_symm, OrderIso.apply_symm_apply]
        · rw [rectVertex_def, vertex_sumElim_eq_sumEquivProd_symm, OrderIso.apply_symm_apply]
        · intro y hy
          rw [Subcube.verts_vertex, Set.mem_singleton_iff] at hy
          rw [hy]
      · refine ⟨⟨Or.inr ⟨2, by omega, by omega, ?_⟩, Or.inl ⟨0, le_rfl, by omega, ?_⟩⟩,
            (mem_verts_rectHorizEdge_iff 2 0 _).mpr (Or.inr rfl), fun y hy ↦ ?_⟩
        · rw [rectHorizEdge_def, OrderIso.apply_symm_apply]
        · rw [rectHorizEdge_def, OrderIso.apply_symm_apply]
        · rcases (mem_verts_rectHorizEdge_iff 2 0 y).mp hy with rfl | rfl
          · rw [hval 2 0 (by omega) (by omega), hval 3 0 (by omega) (by omega)]; norm_num
          · exact le_rfl
      · refine ⟨⟨Or.inr ⟨3, by omega, by omega, ?_⟩, Or.inl ⟨0, le_rfl, by omega, ?_⟩⟩,
            (mem_verts_rectHorizEdge_iff 3 0 _).mpr (Or.inl rfl), fun y hy ↦ ?_⟩
        · rw [rectHorizEdge_def, OrderIso.apply_symm_apply]
        · rw [rectHorizEdge_def, OrderIso.apply_symm_apply]
        · rcases (mem_verts_rectHorizEdge_iff 3 0 y).mp hy with rfl | rfl
          · exact le_rfl
          · rw [hval 4 0 (by omega) (by omega), hval 3 0 (by omega) (by omega)]; norm_num
  let p_err : CubicalCellPair (ℕ ⊕ ℕ) :=
    ⟨Subcube.vertex (rectVertex 3 0), rectHorizEdge 2 0, rectVertex_le_rectHorizEdge_right 2 0,
      by rw [rectHorizEdge_dim, Subcube.dim_vertex]⟩
  have hlowU : lowerStar U g (rectVertex 3 0) =
      {Subcube.vertex (rectVertex 3 0), rectHorizEdge 2 0} := by
    ext σ
    simp only [U, hlow_char (d := 3) le_rfl (by omega), Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ⟨h34, _⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hlowK : lowerStar K g (rectVertex 3 0) =
      {Subcube.vertex (rectVertex 3 0), rectHorizEdge 3 0, rectHorizEdge 2 0} := by
    ext σ
    simp only [K, hlow_char (d := 4) (by omega) le_rfl, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hpU : p_err ∈ processLowerStars U g := by
    refine mem_processLowerStars_iff.mpr ⟨rectVertex 3 0,
      mem_vertexSet_rectComplex_iff.mpr ⟨3, 0, by omega, le_rfl, le_rfl, by omega, rfl⟩, ?_⟩
    rw [lowerStarPairs_singleton_edge (rectHorizEdge_dim 2 0)
      (rectVertex_le_rectHorizEdge_right 2 0) hlowU]
    exact Set.mem_singleton p_err
  have hpK_not : p_err ∉ processLowerStars K g := by
    have hfaceK : p_err.face ∈ lowerStar K g (rectVertex 3 0) :=
      hlowK ▸ Set.mem_insert _ _
    rw [mem_processLowerStars_iff_lowerStarPairs_of_subcomplex le_rfl hg
      (mem_vertexSet_rectComplex_iff.mpr ⟨3, 0, by omega, by omega, le_rfl, by omega, rfl⟩)
      hfaceK]
    have hsig3 : cellSignature g (rectHorizEdge 3 0) = [4, 2] := by
      have hv3 := hval 3 0 (by omega) (by omega)
      have hv4 := hval 4 0 (by omega) (by omega)
      norm_num at hv3 hv4
      rw [← hv3, ← hv4]
      exact cellSignature_two_verts (rectHorizEdge_isFiniteDim 3 0) (by linarith)
        (mem_verts_rectHorizEdge_iff 3 0)
    have hsig2 : cellSignature g (rectHorizEdge 2 0) = [4, 3] := by
      have hv3 := hval 3 0 (by omega) (by omega)
      have hv2 := hval 2 0 (by omega) (by omega)
      norm_num at hv3 hv2
      rw [← hv3, ← hv2]
      exact cellSignature_two_verts (rectHorizEdge_isFiniteDim 2 0) (by linarith)
        fun z ↦ (mem_verts_rectHorizEdge_iff 2 0 z).trans or_comm
    have hlex : List.Lex (· < ·) (cellSignature g (rectHorizEdge 3 0))
        (cellSignature g (rectHorizEdge 2 0)) := by
      rw [hsig3, hsig2]
      exact List.Lex.cons (List.Lex.rel (by norm_num))
    have hne : rectHorizEdge 3 0 ≠ rectHorizEdge 2 0 := fun h ↦ by
      have := (rectHorizEdge_injective h).1; omega
    rw [lowerStarPairs_pair_edges hne (rectHorizEdge_dim 3 0) (rectHorizEdge_dim 2 0)
      (rectVertex_le_rectHorizEdge_left 3 0) hlowK hlex, Set.mem_singleton_iff]
    intro heq
    exact hne (congrArg CubicalCellPair.coface heq).symm
  intro heq
  exact hpK_not (heq ▸ Or.inl hpU)

end DigitalImageWitness

end Papers.arxiv_2111_09295
