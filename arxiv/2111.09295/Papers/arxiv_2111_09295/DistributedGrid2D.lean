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
public import Papers.arxiv_2111_09295.NerveDecompositions

import Mathlib.Tactic

/-!
# Distributed Planar Grid Decomposition and Nerve Invariance (`SecRef{PA}`)

This module formalizes the geometric grid decomposition and Figure 2 nerve invariance properties
from Section 4 (`\SecRef{Distributed ProcessLowerStars algorithm on a 2D digital image}{PA}`,
`stubbornly.tex`, lines 805–834, and Figure 2, `grid.png`) of
Douglas Lenseth and Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn
geometric parallelization"*, `arXiv:2111.09295v2`, under standard Lean axioms. Algorithm 2 and its
exactness proofs are formalized in `Papers.arxiv-2111.09295.DistributedGridAlgo` and its
errata counterexamples in `Papers.arxiv-2111.09295.DistributedGridErrata`.

## Main declarations

- **Grid subdivision, patches, and memory-constrained partitioning**:
  `GridSubdivision`, `gridComplex`, `rawPatch`, `enlargedPatch`, `enlargedPatch_eq`,
  `iSup_rawPatch_eq`, `rawPatch_2cell_partition`, `enlargedPatch_horiz_overlap_2cell`,
  `enlargedPatch_vert_overlap_2cell`, `rectComplex_pixelCount`, and
  `exists_gridSubdivision_of_pixel_bound`.
- **Prefix unions, clearance, and Figure 2 nerve theorems**:
  `horizStripPrefix`, `horizStrip`, `stripInterPrefix`, `vertEnlargedStripInterPrefix`,
  `vertStripPrefix`, `horizStrip_nbhd_inf_eq_bot`, `rowVertexCover`, `rowNbhdVertexCover`,
  `isSimplicialTree_rowVertexCover`, `nerve_rowNbhdVertexCover_eq`,
  `oneSkeleton_nerve_rowNbhdVertexCover_eq`, `patchVertexCover`, `patchNbhdVertexCover`,
  `nerve_patchNbhdVertexCover_eq`, and `oneSkeleton_nerve_patchNbhdVertexCover_eq`.

## Source correspondence

- Grid subdivision, `P_{i,j}^\#`, `P_{i,j} = P_{i,j}^\#[1, 1]`, and memory bound
  (`stubbornly.tex`, lines 817–820): `GridSubdivision`, `rawPatch`, `enlargedPatch`,
  `rawPatch_2cell_partition`, `exists_gridSubdivision_of_pixel_bound`.
- Prefix unions `P_{i,j}^*`, `(P_{i,j} ∩ P_{i,j+1})^*`, `(P_{i,j}[0,1] ∩ P_{i,j+1}[0,1])^*`
  (`stubbornly.tex`, lines 820–824): `horizStripPrefix`, `stripInterPrefix`,
  `vertEnlargedStripInterPrefix`.
- Figure 2 (`grid.png`, `stubbornly.tex`, lines 826–834): `horizStrip_nbhd_inf_eq_bot`,
  `isSimplicialTree_rowVertexCover`, `nerve_rowNbhdVertexCover_eq`,
  `nerve_patchNbhdVertexCover_eq`.

## Formalization Notes

None (Algorithm 2 pseudocode errata are documented in `DistributedGridAlgo.lean` and proved in
`DistributedGridErrata.lean`).
-/

public section

namespace Papers.arxiv_2111_09295

section LocalRectMerging

private theorem mem_processLowerStars_iff_of_lowerStar {ι : Type*}
    {K A : CubicalComplex ι} (hAK : A ≤ K) {g : (ι → Bool) → ℝ}
    (hg : Set.InjOn g K.vertexSet) {p : CubicalCellPair ι} {x : ι → Bool}
    (hxK : x ∈ K.vertexSet) (hlow : p.face ∈ lowerStar K g x) :
    p ∈ processLowerStars A g ↔ x ∈ A.vertexSet ∧ p ∈ lowerStarPairs A g x := by
  rw [mem_processLowerStars_iff]
  refine ⟨?_, fun ⟨hxA, hpx⟩ ↦ ⟨x, hxA, hpx⟩⟩
  rintro ⟨x', hx'A, hpx'⟩
  have hlow' := (mem_lowerStar_of_mem_lowerStarPairs hx'A hpx').1
  have hxx' : x' = x := (exists_unique_mem_lowerStar hg hlow.1).unique
    ⟨CubicalComplex.vertexSet_mono hAK hx'A, hAK hlow'.1, hlow'.2.1, hlow'.2.2⟩ ⟨hxK, hlow⟩
  exact hxx' ▸ ⟨hx'A, hpx'⟩

private theorem processLowerStars_merge_of_star_cases {ι : Type*}
    {K U W I I₁ : CubicalComplex ι}
    (hUK : U ≤ K) (hWK : W ≤ K) (hIK : I ≤ K) (hI1K : I₁ ≤ K)
    {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet)
    (hcases : ∀ x ∈ K.vertexSet,
      (x ∈ U.vertexSet ∧ x ∉ W.vertexSet ∧ x ∉ I.vertexSet ∧
        cubicalStar U (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x)) ∨
      (x ∉ U.vertexSet ∧ x ∈ W.vertexSet ∧ x ∉ I.vertexSet ∧
        cubicalStar W (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x)) ∨
      (x ∈ U.vertexSet ∧ x ∈ W.vertexSet ∧ x ∈ I.vertexSet ∧ x ∈ I₁.vertexSet ∧
        cubicalStar I₁ (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∧
        ((cubicalStar U (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∧
          cubicalStar W (CubicalComplex.point x) = cubicalStar I (CubicalComplex.point x)) ∨
         (cubicalStar W (CubicalComplex.point x) = cubicalStar K (CubicalComplex.point x) ∧
          cubicalStar U (CubicalComplex.point x) = cubicalStar I (CubicalComplex.point x))))) :
    processLowerStars K g =
      (processLowerStars U g ∪ processLowerStars W g) \
        (processLowerStars I g \ processLowerStars I₁ g) := by
  have lspEq : ∀ {A B : CubicalComplex ι} {x : ι → Bool}, A ≤ K →
      cubicalStar A (CubicalComplex.point x) = cubicalStar B (CubicalComplex.point x) →
      lowerStarPairs A g x = lowerStarPairs B g x := fun hAK hst ↦
    lowerStarPairs_eq_of_star_eq (hg.mono (CubicalComplex.vertexSet_mono hAK)) hst fun _ _ ↦ rfl
  ext p
  simp only [Set.mem_sdiff, Set.mem_union]
  by_cases hpf : p.face ∈ K
  · obtain ⟨x, hxK, hlow⟩ := (exists_unique_mem_lowerStar hg hpf).exists
    rw [mem_processLowerStars_iff_of_lowerStar le_rfl hg hxK hlow,
      mem_processLowerStars_iff_of_lowerStar hUK hg hxK hlow,
      mem_processLowerStars_iff_of_lowerStar hWK hg hxK hlow,
      mem_processLowerStars_iff_of_lowerStar hIK hg hxK hlow,
      mem_processLowerStars_iff_of_lowerStar hI1K hg hxK hlow]
    rcases hcases x hxK with ⟨hU, hW, hI, hst⟩ | ⟨hU, hW, hI, hst⟩ |
      ⟨hU, hW, hI, hI1, hst1, ⟨hstU, hstW⟩ | ⟨hstW, hstU⟩⟩
    · simp [hxK, hU, hW, hI, lspEq hUK hst]
    · simp [hxK, hU, hW, hI, lspEq hWK hst]
    · simp only [hxK, hU, hW, hI, hI1, true_and, lspEq hI1K hst1, lspEq hUK hstU, lspEq hWK hstW]
      tauto
    · simp only [hxK, hU, hW, hI, hI1, true_and, lspEq hI1K hst1, lspEq hWK hstW, lspEq hUK hstU]
      tauto
  · have hnot : ∀ {A : CubicalComplex ι}, A ≤ K → p ∉ processLowerStars A g := by
      intro A hAK hpA
      obtain ⟨x, hxA, hpx⟩ := mem_processLowerStars_iff.mp hpA
      exact hpf (hAK (mem_lowerStar_of_mem_lowerStarPairs hxA hpx).1.1)
    simp [hnot le_rfl, hnot hUK, hnot hWK]

private theorem processLowerStars_rectComplex_horiz_merge {a b c d e f : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g =
      (processLowerStars (rectComplex a c e f) g ∪
        processLowerStars (rectComplex b d e f) g) \
      (processLowerStars (rectComplex b c e f) g \
        processLowerStars (rectComplex (b - 1) (c + 1) e f) g) := by
  refine processLowerStars_merge_of_star_cases
    (rectComplex_mono le_rfl (by omega) le_rfl le_rfl)
    (rectComplex_mono (by omega) le_rfl le_rfl le_rfl)
    (rectComplex_mono (by omega) (by omega) le_rfl le_rfl)
    (rectComplex_mono (by omega) (by omega) le_rfl le_rfl) hg ?_
  intro x hxK
  obtain ⟨i, j, hai, hid, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxK
  have hv : ∀ {p q : ℕ},
      rectVertex i j ∈ (rectComplex p q e f).vertexSet ↔ p ≤ i ∧ i ≤ q := fun {p q} ↦ by
    rw [mem_vertexSet_rectComplex_iff]
    exact ⟨fun ⟨_, _, h1, h2, _, _, heq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := rectVertex_injective heq; exact ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨i, j, h1, h2, hej, hjf, rfl⟩⟩
  have hst : ∀ {p₁ p₂ q₁ q₂ : ℕ}, p₁ ≤ i → i ≤ p₂ → q₁ ≤ i → i ≤ q₂ →
      max p₁ (i - 1) = max q₁ (i - 1) → min p₂ (i + 1) = min q₂ (i + 1) →
      cubicalStar (rectComplex p₁ p₂ e f) (CubicalComplex.point (rectVertex i j)) =
        cubicalStar (rectComplex q₁ q₂ e f) (CubicalComplex.point (rectVertex i j)) :=
    fun hp1 hp2 hq1 hq2 hm1 hm2 ↦ by
      rw [cubicalStar_point_rectComplex hp1 hp2 hej hjf,
        cubicalStar_point_rectComplex hq1 hq2 hej hjf, hm1, hm2]
  by_cases hib : i < b
  · exact Or.inl ⟨hv.mpr ⟨hai, by omega⟩, by rw [hv]; omega, by rw [hv]; omega,
      hst hai (by omega) hai hid rfl (by omega)⟩
  · by_cases hic : i < c
    · exact Or.inr (Or.inr ⟨hv.mpr ⟨hai, by omega⟩, hv.mpr ⟨by omega, hid⟩,
        hv.mpr ⟨by omega, by omega⟩, hv.mpr ⟨by omega, by omega⟩,
        hst (by omega) (by omega) hai hid (by omega) (by omega),
        Or.inl ⟨hst hai (by omega) hai hid rfl (by omega),
          hst (by omega) hid (by omega) (by omega) rfl (by omega)⟩⟩)
    · by_cases hieqc : i = c
      · exact Or.inr (Or.inr ⟨hv.mpr ⟨hai, by omega⟩, hv.mpr ⟨by omega, hid⟩,
          hv.mpr ⟨by omega, by omega⟩, hv.mpr ⟨by omega, by omega⟩,
          hst (by omega) (by omega) hai hid (by omega) (by omega),
          Or.inr ⟨hst (by omega) hid hai hid (by omega) rfl,
            hst hai (by omega) (by omega) (by omega) (by omega) rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨by rw [hv]; omega, hv.mpr ⟨by omega, hid⟩, by rw [hv]; omega,
          hst (by omega) hid hai hid (by omega) rfl⟩)

private theorem processLowerStars_rectComplex_vert_merge {a d e g₀ h₀ f : ℕ}
    (heg : e < g₀) (hgh : g₀ < h₀) (hhf : h₀ < f)
    {g : (ℕ ⊕ ℕ → Bool) → ℝ} (hg : Set.InjOn g (rectComplex a d e f).vertexSet) :
    processLowerStars (rectComplex a d e f) g =
      (processLowerStars (rectComplex a d e h₀) g ∪
        processLowerStars (rectComplex a d g₀ f) g) \
      (processLowerStars (rectComplex a d g₀ h₀) g \
        processLowerStars (rectComplex a d (g₀ - 1) (h₀ + 1)) g) := by
  refine processLowerStars_merge_of_star_cases
    (rectComplex_mono le_rfl le_rfl le_rfl (by omega))
    (rectComplex_mono le_rfl le_rfl (by omega) le_rfl)
    (rectComplex_mono le_rfl le_rfl (by omega) (by omega))
    (rectComplex_mono le_rfl le_rfl (by omega) (by omega)) hg ?_
  intro x hxK
  obtain ⟨i, j, hai, hid, hej, hjf, rfl⟩ := mem_vertexSet_rectComplex_iff.mp hxK
  have hv : ∀ {p q : ℕ},
      rectVertex i j ∈ (rectComplex a d p q).vertexSet ↔ p ≤ j ∧ j ≤ q := fun {p q} ↦ by
    rw [mem_vertexSet_rectComplex_iff]
    exact ⟨fun ⟨_, _, _, _, h1, h2, heq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := rectVertex_injective heq; exact ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨i, j, hai, hid, h1, h2, rfl⟩⟩
  have hst : ∀ {p₁ p₂ q₁ q₂ : ℕ}, p₁ ≤ j → j ≤ p₂ → q₁ ≤ j → j ≤ q₂ →
      max p₁ (j - 1) = max q₁ (j - 1) → min p₂ (j + 1) = min q₂ (j + 1) →
      cubicalStar (rectComplex a d p₁ p₂) (CubicalComplex.point (rectVertex i j)) =
        cubicalStar (rectComplex a d q₁ q₂) (CubicalComplex.point (rectVertex i j)) :=
    fun hp1 hp2 hq1 hq2 hm1 hm2 ↦ by
      rw [cubicalStar_point_rectComplex hai hid hp1 hp2,
        cubicalStar_point_rectComplex hai hid hq1 hq2, hm1, hm2]
  by_cases hjg : j < g₀
  · exact Or.inl ⟨hv.mpr ⟨hej, by omega⟩, by rw [hv]; omega, by rw [hv]; omega,
      hst hej (by omega) hej hjf rfl (by omega)⟩
  · by_cases hjh : j < h₀
    · exact Or.inr (Or.inr ⟨hv.mpr ⟨hej, by omega⟩, hv.mpr ⟨by omega, hjf⟩,
        hv.mpr ⟨by omega, by omega⟩, hv.mpr ⟨by omega, by omega⟩,
        hst (by omega) (by omega) hej hjf (by omega) (by omega),
        Or.inl ⟨hst hej (by omega) hej hjf rfl (by omega),
          hst (by omega) hjf (by omega) (by omega) rfl (by omega)⟩⟩)
    · by_cases hjeqh : j = h₀
      · exact Or.inr (Or.inr ⟨hv.mpr ⟨hej, by omega⟩, hv.mpr ⟨by omega, hjf⟩,
          hv.mpr ⟨by omega, by omega⟩, hv.mpr ⟨by omega, by omega⟩,
          hst (by omega) (by omega) hej hjf (by omega) (by omega),
          Or.inr ⟨hst (by omega) hjf hej hjf (by omega) rfl,
            hst hej (by omega) (by omega) (by omega) (by omega) rfl⟩⟩)
      · exact Or.inr (Or.inl ⟨by rw [hv]; omega, hv.mpr ⟨by omega, hjf⟩, by rw [hv]; omega,
          hst (by omega) hjf hej hjf (by omega) rfl⟩)

end LocalRectMerging

section GridSubdivision

/-- A cubical grid subdivision of `[xs 0, xs m] × [ys 0, ys ℓ]` into `m` columns and `ℓ` rows
with minimum patch side length at least `3`, ensuring nonempty `2`-cell overlaps of adjacent
`[1, 1]`-enlarged patches and disjointness of non-adjacent rows and columns. -/
structure GridSubdivision where
  /-- Number of horizontal columns. -/
  m : ℕ
  /-- Number of vertical rows. -/
  ℓ : ℕ
  /-- Horizontal breakpoint sequence. -/
  xs : ℕ → ℕ
  /-- Vertical breakpoint sequence. -/
  ys : ℕ → ℕ
  /-- At least one column. -/
  hm : 1 ≤ m
  /-- At least one row. -/
  hℓ : 1 ≤ ℓ
  /-- Horizontal breakpoints increase by at least `3` across each column. -/
  hxs : ∀ i, i < m → xs i + 3 ≤ xs (i + 1)
  /-- Vertical breakpoints increase by at least `3` across each row. -/
  hys : ∀ j, j < ℓ → ys j + 3 ≤ ys (j + 1)

private theorem step_le_of_spacing {n c : ℕ} {hs : ℕ → ℕ}
    (hstep : ∀ k, k < n → hs k + c ≤ hs (k + 1)) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    hs a + c * (b - a) ≤ hs b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hstep (a + d) (by omega)
    have h2 := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    have hmul : c * (a + d + 1 - a) = c * (a + d - a) + c := by
      have : a + d + 1 - a = (a + d - a) + 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    omega

theorem GridSubdivision.xs_step_le (G : GridSubdivision) {i₁ i₂ : ℕ}
    (h12 : i₁ ≤ i₂) (h2m : i₂ ≤ G.m) : G.xs i₁ + 3 * (i₂ - i₁) ≤ G.xs i₂ :=
  step_le_of_spacing G.hxs h12 h2m

theorem GridSubdivision.ys_step_le (G : GridSubdivision) {j₁ j₂ : ℕ}
    (h12 : j₁ ≤ j₂) (h2ℓ : j₂ ≤ G.ℓ) : G.ys j₁ + 3 * (j₂ - j₁) ≤ G.ys j₂ :=
  step_le_of_spacing G.hys h12 h2ℓ

/-- Ambient 2D cubulated image complex `[xs 0, xs m] × [ys 0, ys ℓ]`. -/
def gridComplex (G : GridSubdivision) : CubicalComplex (ℕ ⊕ ℕ) :=
  rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (G.ys G.ℓ)

theorem gridComplex_def (G : GridSubdivision) :
    gridComplex G = rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (G.ys G.ℓ) := by rfl

/-- Disjoint-pixel raw patch `P_{i, j}^\# = [xs i, xs (i + 1)] × [ys j, ys (j + 1)]`. -/
def rawPatch (G : GridSubdivision) (i j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  rectComplex (G.xs i) (G.xs (i + 1)) (G.ys j) (G.ys (j + 1))

theorem rawPatch_def (G : GridSubdivision) (i j : ℕ) :
    rawPatch G i j = rectComplex (G.xs i) (G.xs (i + 1)) (G.ys j) (G.ys (j + 1)) := by rfl

/-- Enlarged overlapping patch `P_{i, j} = P_{i, j}^\#[1, 1]` inside `gridComplex G`. -/
def enlargedPatch (G : GridSubdivision) (i j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  rectNbhd (gridComplex G) (rawPatch G i j) 1 1

theorem enlargedPatch_def (G : GridSubdivision) (i j : ℕ) :
    enlargedPatch G i j = rectNbhd (gridComplex G) (rawPatch G i j) 1 1 := by rfl

/-- Left horizontal coordinate of the enlarged patch `P_{i, j}`. -/
def patchLoX (G : GridSubdivision) (i : ℕ) : ℕ := max (G.xs 0) (G.xs i - 1)

/-- Right horizontal coordinate of the enlarged patch `P_{i, j}`. -/
def patchHiX (G : GridSubdivision) (i : ℕ) : ℕ := min (G.xs G.m) (G.xs (i + 1) + 1)

/-- Bottom vertical coordinate of the enlarged patch `P_{i, j}`. -/
def patchLoY (G : GridSubdivision) (j : ℕ) : ℕ := max (G.ys 0) (G.ys j - 1)

/-- Top vertical coordinate of the enlarged patch `P_{i, j}`. -/
def patchHiY (G : GridSubdivision) (j : ℕ) : ℕ := min (G.ys G.ℓ) (G.ys (j + 1) + 1)

theorem patchLoX_def (G : GridSubdivision) (i : ℕ) :
    patchLoX G i = max (G.xs 0) (G.xs i - 1) := by rfl

theorem patchHiX_def (G : GridSubdivision) (i : ℕ) :
    patchHiX G i = min (G.xs G.m) (G.xs (i + 1) + 1) := by rfl

theorem patchLoY_def (G : GridSubdivision) (j : ℕ) :
    patchLoY G j = max (G.ys 0) (G.ys j - 1) := by rfl

theorem patchHiY_def (G : GridSubdivision) (j : ℕ) :
    patchHiY G j = min (G.ys G.ℓ) (G.ys (j + 1) + 1) := by rfl

theorem patchLoX_zero (G : GridSubdivision) : patchLoX G 0 = G.xs 0 := by simp [patchLoX]

theorem patchLoX_of_pos (G : GridSubdivision) {i : ℕ} (hi0 : 0 < i) (him : i ≤ G.m) :
    patchLoX G i = G.xs i - 1 := by
  have := G.xs_step_le (Nat.zero_le i) him; simp only [patchLoX]; omega

theorem patchHiX_last (G : GridSubdivision) : patchHiX G (G.m - 1) = G.xs G.m := by
  have := G.hm; simp only [patchHiX, show G.m - 1 + 1 = G.m by omega]; omega

theorem patchHiX_of_lt (G : GridSubdivision) {i : ℕ} (hi : i + 1 < G.m) :
    patchHiX G i = G.xs (i + 1) + 1 := by
  have := G.xs_step_le (show i + 1 ≤ G.m by omega) le_rfl; simp only [patchHiX]; omega

theorem patchLoY_zero (G : GridSubdivision) : patchLoY G 0 = G.ys 0 := by simp [patchLoY]

theorem patchLoY_of_pos (G : GridSubdivision) {j : ℕ} (hj0 : 0 < j) (hjℓ : j ≤ G.ℓ) :
    patchLoY G j = G.ys j - 1 := by
  have := G.ys_step_le (Nat.zero_le j) hjℓ; simp only [patchLoY]; omega

theorem patchHiY_last (G : GridSubdivision) : patchHiY G (G.ℓ - 1) = G.ys G.ℓ := by
  have := G.hℓ; simp only [patchHiY, show G.ℓ - 1 + 1 = G.ℓ by omega]; omega

theorem patchHiY_of_lt (G : GridSubdivision) {j : ℕ} (hj : j + 1 < G.ℓ) :
    patchHiY G j = G.ys (j + 1) + 1 := by
  have := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl; simp only [patchHiY]; omega

/-- Closed-form rectangle representation of `enlargedPatch G i j`. -/
theorem enlargedPatch_eq (G : GridSubdivision) {i j : ℕ} (hi : i < G.m) (hj : j < G.ℓ) :
    enlargedPatch G i j =
      rectComplex (patchLoX G i) (patchHiX G i) (patchLoY G j) (patchHiY G j) := by
  have := G.xs_step_le (Nat.zero_le i) (by omega)
  have := G.hxs i hi
  have := G.xs_step_le (show i + 1 ≤ G.m by omega) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j hj
  have := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl
  rw [enlargedPatch_def, gridComplex_def, rawPatch_def,
    rectNbhd_rectComplex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  rfl

private theorem biSup_range_one {ι : Type*} (F : ℕ → CubicalComplex ι) :
    (⨆ k ∈ Finset.range 1, F k) = F 0 := by
  ext c; simp

private theorem biSup_range_succ {ι : Type*} (F : ℕ → CubicalComplex ι) (n : ℕ) :
    (⨆ k ∈ Finset.range (n + 1), F k) = (⨆ k ∈ Finset.range n, F k) ⊔ F n := by
  ext c
  simp only [CubicalComplex.mem_iSup_iff, CubicalComplex.mem_sup_iff, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hck⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact Or.inl ⟨k, hlt, hck⟩
    · exact Or.inr hck
  · rintro (⟨k, hk, hck⟩ | hcn)
    · exact ⟨k, Nat.lt_succ_of_lt hk, hck⟩
    · exact ⟨n, Nat.lt_succ_self n, hcn⟩

private theorem iSup_pathComplex_breakpoints {n : ℕ} (hs : ℕ → ℕ) (hn : 1 ≤ n)
    (hmono : ∀ k, k < n → hs k ≤ hs (k + 1)) :
    (⨆ k ∈ Finset.range n, pathComplex (hs k) (hs (k + 1))) = pathComplex (hs 0) (hs n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact biSup_range_one _
    · rw [biSup_range_succ, ih hk (fun j hj ↦ hmono j (by omega))]
      have h0k : hs 0 ≤ hs k := by
        have := step_le_of_spacing (c := 0) (fun j hj ↦ by simpa using hmono j hj)
          (Nat.zero_le k) (by omega)
        simpa using this
      exact pathComplex_sup h0k le_rfl (hmono k (Nat.lt_succ_self k))

/-- The raw patches `rawPatch G i j` cover `gridComplex G`. -/
theorem iSup_rawPatch_eq (G : GridSubdivision) :
    (⨆ i ∈ Finset.range G.m, ⨆ j ∈ Finset.range G.ℓ, rawPatch G i j) = gridComplex G := by
  have hx := iSup_pathComplex_breakpoints G.xs G.hm (fun i hi ↦ by have := G.hxs i hi; omega)
  have hy := iSup_pathComplex_breakpoints G.ys G.hℓ (fun j hj ↦ by have := G.hys j hj; omega)
  ext c
  rw [CubicalComplex.mem_iSup_iff, gridComplex_def, mem_rectComplex_iff, ← hx, ← hy]
  simp only [CubicalComplex.mem_iSup_iff, rawPatch_def, mem_rectComplex_iff]
  exact ⟨fun ⟨i, hi, j, hj, h1, h2⟩ ↦ ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩,
    fun ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ ↦ ⟨i, hi, j, hj, h1, h2⟩⟩

private theorem exists_unique_interval_of_step {n : ℕ} {hs : ℕ → ℕ}
    (hstep : ∀ k, k < n → hs k + 3 ≤ hs (k + 1)) {x : ℕ}
    (hlo : hs 0 ≤ x) (hhi : x < hs n) :
    ∃! k : ℕ, k < n ∧ hs k ≤ x ∧ x < hs (k + 1) := by
  have hex : ∃ k : ℕ, k < n ∧ hs k ≤ x ∧ x < hs (k + 1) := by
    induction n with
    | zero => omega
    | succ r ih =>
      by_cases hxr : x < hs r
      · obtain ⟨k, hkr, hk1, hk2⟩ := ih (fun j hj ↦ hstep j (by omega)) hxr
        exact ⟨k, by omega, hk1, hk2⟩
      · exact ⟨r, Nat.lt_succ_self r, by omega, hhi⟩
  obtain ⟨k, hkn, hk1, hk2⟩ := hex
  refine ⟨k, ⟨hkn, hk1, hk2⟩, ?_⟩
  rintro k' ⟨hk'n, hk'1, hk'2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := step_le_of_spacing hstep (show k' + 1 ≤ k by omega) (by omega); omega
  · have := step_le_of_spacing hstep (show k + 1 ≤ k' by omega) (by omega); omega

/-- The raw patches `rawPatch G i j` partition the `2`-cells (pixels) of `gridComplex G`. -/
theorem rawPatch_2cell_partition (G : GridSubdivision) {x y : ℕ}
    (hxy : rectCell2D x y ∈ gridComplex G) :
    ∃! p : Fin G.m × Fin G.ℓ, rectCell2D x y ∈ rawPatch G p.1.1 p.2.1 := by
  rw [gridComplex_def, rectCell2D_mem_rectComplex_iff] at hxy
  obtain ⟨i, ⟨him, hi1, hi2⟩, hiuniq⟩ := exists_unique_interval_of_step G.hxs hxy.1.1 hxy.1.2
  obtain ⟨j, ⟨hjℓ, hj1, hj2⟩, hjuniq⟩ := exists_unique_interval_of_step G.hys hxy.2.1 hxy.2.2
  refine ⟨(⟨i, him⟩, ⟨j, hjℓ⟩), ?_, ?_⟩
  · dsimp only; rw [rawPatch_def, rectCell2D_mem_rectComplex_iff]; exact ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  · rintro ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ hmem
    dsimp only at hmem; rw [rawPatch_def, rectCell2D_mem_rectComplex_iff] at hmem
    obtain rfl := hiuniq i' ⟨hi', hmem.1.1, hmem.1.2⟩
    obtain rfl := hjuniq j' ⟨hj', hmem.2.1, hmem.2.2⟩
    rfl

/-- Horizontally adjacent enlarged patches share at least one `2`-cell (pixel). -/
theorem enlargedPatch_horiz_overlap_2cell (G : GridSubdivision) {i j : ℕ}
    (hi : i + 1 < G.m) (hj : j < G.ℓ) :
    rectCell2D (G.xs (i + 1)) (G.ys j) ∈
      enlargedPatch G i j ⊓ enlargedPatch G (i + 1) j := by
  rw [enlargedPatch_eq G (by omega) hj, enlargedPatch_eq G hi hj,
    CubicalComplex.mem_inf_iff, rectCell2D_mem_rectComplex_iff, rectCell2D_mem_rectComplex_iff]
  have := G.xs_step_le (Nat.zero_le i) (by omega)
  have := G.hxs i (by omega)
  have := G.hxs (i + 1) hi
  have := G.xs_step_le (show i + 1 + 1 ≤ G.m by omega) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j hj
  have := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl
  simp only [patchLoX, patchHiX, patchLoY, patchHiY]
  omega

/-- Vertically adjacent enlarged patches share at least one `2`-cell (pixel). -/
theorem enlargedPatch_vert_overlap_2cell (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    rectCell2D (G.xs i) (G.ys (j + 1)) ∈
      enlargedPatch G i j ⊓ enlargedPatch G i (j + 1) := by
  rw [enlargedPatch_eq G hi (by omega), enlargedPatch_eq G hi hj,
    CubicalComplex.mem_inf_iff, rectCell2D_mem_rectComplex_iff, rectCell2D_mem_rectComplex_iff]
  have := G.xs_step_le (Nat.zero_le i) (by omega)
  have := G.hxs i hi
  have := G.xs_step_le (show i + 1 ≤ G.m by omega) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j (by omega)
  have := G.hys (j + 1) hj
  have := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
  simp only [patchLoX, patchHiX, patchLoY, patchHiY]
  omega

private theorem rectComplex_twoCells_eq_image {a d e f : ℕ} :
    {c ∈ (rectComplex a d e f).cells | c.dim = 2} =
      (fun p : ℕ × ℕ ↦ rectCell2D p.1 p.2) '' ((Finset.Ico a d ×ˢ Finset.Ico e f : Finset _) :
        Set (ℕ × ℕ)) := by
  ext c
  simp only [Set.mem_ofPred_eq, CubicalComplex.mem_cells_iff, mem_rectComplex_iff,
    Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hdim⟩
    have hc_eq : c = Subcube.sumEquivProd.symm
        ((Subcube.sumEquivProd c).1, (Subcube.sumEquivProd c).2) :=
      (Subcube.sumEquivProd.symm_apply_apply c).symm
    rw [mem_pathComplex_iff] at h1 h2
    have hfin1 : (Subcube.sumEquivProd c).1.IsFiniteDim :=
      (pathComplex a d).isFiniteDim_of_mem (mem_pathComplex_iff.mpr h1)
    have hfin2 : (Subcube.sumEquivProd c).2.IsFiniteDim :=
      (pathComplex e f).isFiniteDim_of_mem (mem_pathComplex_iff.mpr h2)
    have hdim_add : c.dim = (Subcube.sumEquivProd c).1.dim + (Subcube.sumEquivProd c).2.dim := by
      conv_lhs => rw [hc_eq]
      exact hfin1.dim_sumEquivProd_symm hfin2
    rcases h1 with ⟨x, _, _, hx⟩ | ⟨x, hax, hxd, hx⟩ <;>
      rcases h2 with ⟨y, _, _, hy⟩ | ⟨y, hey, hyf, hy⟩
    · rw [hx, hy, Subcube.dim_vertex, Subcube.dim_vertex] at hdim_add; omega
    · rw [hx, hy, Subcube.dim_vertex, pathEdge_dim] at hdim_add; omega
    · rw [hx, hy, pathEdge_dim, Subcube.dim_vertex] at hdim_add; omega
    · exact ⟨(x, y), ⟨⟨hax, hxd⟩, ⟨hey, hyf⟩⟩, by rw [rectCell2D_def, ← hx, ← hy, ← hc_eq]⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨hax, hxd⟩, ⟨hey, hyf⟩⟩, rfl⟩
    exact ⟨mem_rectComplex_iff.mp
      (rectCell2D_mem_rectComplex_iff.mpr ⟨⟨hax, hxd⟩, ⟨hey, hyf⟩⟩), rectCell2D_dim x y⟩

/-- The number of `2`-cells (pixels) in `rectComplex a d e f` equals `(d - a) * (f - e)`. -/
theorem rectComplex_pixelCount (a d e f : ℕ) :
    ({c ∈ (rectComplex a d e f).cells | c.dim = 2} : Set (Subcube (ℕ ⊕ ℕ))).ncard =
      (d - a) * (f - e) := by
  rw [rectComplex_twoCells_eq_image, Set.ncard_image_of_injective _ (fun p₁ p₂ h ↦ by
    have ⟨h1, h2⟩ := rectCell2D_injective h; exact Prod.ext h1 h2), Set.ncard_coe_finset]
  simp [Finset.card_product]

/-- **Memory-Constrained Grid Partitioning**: given a `W × H` digital image (`W ≥ 3`, `H ≥ 3`)
with `D = W * H > N` pixels and memory capacity `N ≥ 25`, there exists a `GridSubdivision` of
`rectComplex 0 W 0 H` into `m * ℓ` raw patches satisfying `m * ℓ > D / N` and such that every
raw patch contains at most `N` pixels (`2`-cells). -/
theorem exists_gridSubdivision_of_pixel_bound {W H N : ℕ}
    (hW : 3 ≤ W) (hH : 3 ≤ H) (hN : 25 ≤ N) (hDN : N < W * H) :
    ∃ G : GridSubdivision,
      gridComplex G = rectComplex 0 W 0 H ∧
      (W * H) / N < G.m * G.ℓ ∧
      ∀ i < G.m, ∀ j < G.ℓ,
        ({c ∈ (rawPatch G i j).cells | c.dim = 2} : Set (Subcube (ℕ ⊕ ℕ))).ncard ≤ N := by
  set m := W / 3
  set ℓ := H / 3
  have hm : 1 ≤ m := Nat.div_pos hW (by omega)
  have hℓ : 1 ≤ ℓ := Nat.div_pos hH (by omega)
  let xs : ℕ → ℕ := fun i ↦ if i < m then 3 * i else W
  let ys : ℕ → ℕ := fun j ↦ if j < ℓ then 3 * j else H
  let G : GridSubdivision := ⟨m, ℓ, xs, ys, hm, hℓ,
    fun i hi ↦ by dsimp only [xs]; split_ifs <;> omega,
    fun j hj ↦ by dsimp only [ys]; split_ifs <;> omega⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · have hxs0 : G.xs 0 = 0 := by dsimp [G, xs]; split_ifs <;> omega
    have hxsm : G.xs G.m = W := by dsimp [G, xs]; simp
    have hys0 : G.ys 0 = 0 := by dsimp [G, ys]; split_ifs <;> omega
    have hysℓ : G.ys G.ℓ = H := by dsimp [G, ys]; simp
    rw [gridComplex_def, hxs0, hxsm, hys0, hysℓ]
  · refine Nat.div_lt_of_lt_mul ?_
    have hW5 : W ≤ 5 * m := by omega
    have hH5 : H ≤ 5 * ℓ := by omega
    have hmℓ_pos : 1 ≤ m * ℓ := Nat.mul_pos hm hℓ
    have hge2 : 2 ≤ m ∨ 2 ≤ ℓ := by
      by_contra hnot; push Not at hnot
      have : W ≤ 5 := by omega
      have : H ≤ 5 := by omega
      nlinarith
    rcases hge2 with hm2 | hℓ2
    · have : W * H ≤ (4 * m) * (5 * ℓ) := Nat.mul_le_mul (by omega) hH5; nlinarith
    · have : W * H ≤ (5 * m) * (4 * ℓ) := Nat.mul_le_mul hW5 (by omega); nlinarith
  · intro i hi j hj
    rw [rawPatch_def, rectComplex_pixelCount]
    have hdx : G.xs (i + 1) - G.xs i ≤ 5 := by dsimp only [G, xs]; split_ifs <;> omega
    have hdy : G.ys (j + 1) - G.ys j ≤ 5 := by dsimp only [G, ys]; split_ifs <;> omega
    nlinarith

end GridSubdivision

section PrefixUnionsAndNerves

/-- Horizontal prefix union `P_{i, j}^* = ⋃_{k ≤ i} P_{k, j}` moving across row `j`. -/
def horizStripPrefix (G : GridSubdivision) (i j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  ⨆ k ∈ Finset.range (i + 1), enlargedPatch G k j

/-- Full `j`-th horizontal strip `P_{m - 1, j}^*`. -/
def horizStrip (G : GridSubdivision) (j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  horizStripPrefix G (G.m - 1) j

/-- Horizontal prefix union `(P_{i, j} ∩ P_{i, j + 1})^*` along the overlap of rows `j` and
`j + 1`. -/
def stripInterPrefix (G : GridSubdivision) (i j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  ⨆ k ∈ Finset.range (i + 1), enlargedPatch G k j ⊓ enlargedPatch G k (j + 1)

/-- Horizontal prefix union `(P_{i, j}[0, 1] ∩ P_{i, j + 1}[0, 1])^*` along the vertically
enlarged overlap of rows `j` and `j + 1`. -/
def vertEnlargedStripInterPrefix (G : GridSubdivision) (i j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  ⨆ k ∈ Finset.range (i + 1),
    rectNbhd (gridComplex G) (enlargedPatch G k j) 0 1 ⊓
      rectNbhd (gridComplex G) (enlargedPatch G k (j + 1)) 0 1

/-- Vertical prefix union of the first `j + 1` horizontal strips `⋃_{r ≤ j} horizStrip G r`. -/
def vertStripPrefix (G : GridSubdivision) (j : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  ⨆ r ∈ Finset.range (j + 1), horizStrip G r

private theorem rectComplex_biSup_horiz (G : GridSubdivision) {i : ℕ} (hi : i < G.m)
    (e f : ℕ) :
    (⨆ k ∈ Finset.range (i + 1), rectComplex (patchLoX G k) (patchHiX G k) e f) =
      rectComplex (G.xs 0) (patchHiX G i) e f := by
  induction i with
  | zero =>
    rw [biSup_range_one, patchLoX_zero]
  | succ i ih =>
    rw [biSup_range_succ, ih (by omega), patchHiX_of_lt G (i := i) hi,
      patchLoX_of_pos G (i := i + 1) (Nat.zero_lt_succ i) (by omega)]
    have := G.xs_step_le (Nat.zero_le (i + 1)) (by omega)
    have := G.hxs (i + 1) hi
    have := G.xs_step_le (show i + 1 + 1 ≤ G.m by omega) le_rfl
    exact rectComplex_sup_horiz (by omega) (by omega)
      (by simp only [patchHiX]; omega) e f

private theorem cubicalComplex_biSup_congr {ι : Type*} {s : Finset ℕ}
    {F₁ F₂ : ℕ → CubicalComplex ι} (h : ∀ k ∈ s, F₁ k = F₂ k) :
    (⨆ k ∈ s, F₁ k) = ⨆ k ∈ s, F₂ k := by
  ext c
  simp only [CubicalComplex.mem_iSup_iff]
  exact ⟨fun ⟨k, hk, hc⟩ ↦ ⟨k, hk, h k hk ▸ hc⟩,
    fun ⟨k, hk, hc⟩ ↦ ⟨k, hk, (h k hk).symm ▸ hc⟩⟩

/-- Closed-form rectangle representation of `horizStripPrefix G i j`. -/
theorem horizStripPrefix_eq (G : GridSubdivision) {i j : ℕ} (hi : i < G.m) (hj : j < G.ℓ) :
    horizStripPrefix G i j =
      rectComplex (G.xs 0) (patchHiX G i) (patchLoY G j) (patchHiY G j) := by
  rw [horizStripPrefix,
    cubicalComplex_biSup_congr fun k hk ↦ enlargedPatch_eq G
      (lt_of_lt_of_le (Finset.mem_range.mp hk) hi) hj]
  exact rectComplex_biSup_horiz G hi (patchLoY G j) (patchHiY G j)

/-- Closed-form rectangle representation of `horizStrip G j`. -/
theorem horizStrip_eq (G : GridSubdivision) {j : ℕ} (hj : j < G.ℓ) :
    horizStrip G j =
      rectComplex (G.xs 0) (G.xs G.m) (patchLoY G j) (patchHiY G j) := by
  have := G.hm; rw [horizStrip, horizStripPrefix_eq G (by omega) hj, patchHiX_last]

/-- Closed-form rectangle representation of `enlargedPatch G i j ⊓ enlargedPatch G i (j + 1)`. -/
theorem enlargedPatch_vert_inter_eq (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    enlargedPatch G i j ⊓ enlargedPatch G i (j + 1) =
      rectComplex (patchLoX G i) (patchHiX G i) (G.ys (j + 1) - 1) (G.ys (j + 1) + 1) := by
  rw [enlargedPatch_eq G hi (by omega), enlargedPatch_eq G hi hj, rectComplex_inf,
    patchHiY_of_lt G (j := j) hj,
    patchLoY_of_pos G (j := j + 1) (Nat.zero_lt_succ j) (by omega)]
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j (by omega)
  have := G.hys (j + 1) hj
  have := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
  simp only [patchLoY, patchHiY]
  congr 1 <;> omega

/-- Closed-form rectangle representation of `stripInterPrefix G i j`. -/
theorem stripInterPrefix_eq (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    stripInterPrefix G i j =
      rectComplex (G.xs 0) (patchHiX G i) (G.ys (j + 1) - 1) (G.ys (j + 1) + 1) := by
  rw [stripInterPrefix,
    cubicalComplex_biSup_congr fun k hk ↦ enlargedPatch_vert_inter_eq G
      (lt_of_lt_of_le (Finset.mem_range.mp hk) hi) hj]
  exact rectComplex_biSup_horiz G hi (G.ys (j + 1) - 1) (G.ys (j + 1) + 1)

/-- Closed-form rectangle representation of the vertically enlarged overlap
`P_{i, j}[0, 1] ⊓ P_{i, j + 1}[0, 1]`. -/
theorem enlargedPatch_vertNbhd_inter_eq (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    rectNbhd (gridComplex G) (enlargedPatch G i j) 0 1 ⊓
      rectNbhd (gridComplex G) (enlargedPatch G i (j + 1)) 0 1 =
      rectComplex (patchLoX G i) (patchHiX G i) (G.ys (j + 1) - 2) (G.ys (j + 1) + 2) := by
  have := G.xs_step_le (Nat.zero_le i) (by omega)
  have := G.hxs i hi
  have := G.xs_step_le (show i + 1 ≤ G.m by omega) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j (by omega)
  have := G.hys (j + 1) hj
  have := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
  rw [enlargedPatch_eq G hi (by omega), enlargedPatch_eq G hi hj, gridComplex_def,
    rectNbhd_rectComplex (by simp only [patchLoX]; omega)
      (by simp only [patchLoX, patchHiX]; omega) (by simp only [patchHiX]; omega)
      (by simp only [patchLoY]; omega) (by simp only [patchLoY, patchHiY]; omega)
      (by simp only [patchHiY]; omega),
    rectNbhd_rectComplex (by simp only [patchLoX]; omega)
      (by simp only [patchLoX, patchHiX]; omega) (by simp only [patchHiX]; omega)
      (by simp only [patchLoY]; omega) (by simp only [patchLoY, patchHiY]; omega)
      (by simp only [patchHiY]; omega),
    rectComplex_inf]
  simp only [Nat.sub_zero, Nat.add_zero, patchLoX, patchHiX, patchLoY, patchHiY]
  congr 1 <;> omega

/-- Closed-form rectangle representation of `vertEnlargedStripInterPrefix G i j`. -/
theorem vertEnlargedStripInterPrefix_eq (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j + 1 < G.ℓ) :
    vertEnlargedStripInterPrefix G i j =
      rectComplex (G.xs 0) (patchHiX G i) (G.ys (j + 1) - 2) (G.ys (j + 1) + 2) := by
  rw [vertEnlargedStripInterPrefix,
    cubicalComplex_biSup_congr fun k hk ↦ enlargedPatch_vertNbhd_inter_eq G
      (lt_of_lt_of_le (Finset.mem_range.mp hk) hi) hj]
  exact rectComplex_biSup_horiz G hi (G.ys (j + 1) - 2) (G.ys (j + 1) + 2)

/-- Closed-form rectangle representation of `vertStripPrefix G j`. -/
theorem vertStripPrefix_eq (G : GridSubdivision) {j : ℕ} (hj : j < G.ℓ) :
    vertStripPrefix G j =
      rectComplex (G.xs 0) (G.xs G.m) (G.ys 0) (patchHiY G j) := by
  induction j with
  | zero =>
    rw [vertStripPrefix, biSup_range_one, horizStrip_eq G hj, patchLoY_zero]
  | succ j ih =>
    rw [vertStripPrefix, biSup_range_succ]
    change vertStripPrefix G j ⊔ horizStrip G (j + 1) = _
    rw [ih (by omega), horizStrip_eq G hj, patchHiY_of_lt G (j := j) hj,
      patchLoY_of_pos G (j := j + 1) (Nat.zero_lt_succ j) (by omega)]
    have := G.ys_step_le (Nat.zero_le (j + 1)) (by omega)
    have := G.hys (j + 1) hj
    have := G.ys_step_le (show j + 1 + 1 ≤ G.ℓ by omega) le_rfl
    exact rectComplex_sup_vert (G.xs 0) (G.xs G.m) (by omega) (by omega)
      (by simp only [patchHiY]; omega)

theorem vertStripPrefix_last (G : GridSubdivision) :
    vertStripPrefix G (G.ℓ - 1) = gridComplex G := by
  have := G.hℓ; rw [vertStripPrefix_eq G (by omega), patchHiY_last, gridComplex_def]

private theorem rectComplex_eq_bot_of_gt_y {a d e f : ℕ} (h : f < e) :
    rectComplex a d e f = ⊥ := by
  ext c
  simp only [mem_rectComplex_iff, CubicalComplex.mem_bot_iff, iff_false, not_and]
  intro _ hc2; rw [mem_pathComplex_iff] at hc2
  rcases hc2 with ⟨y, h1, h2, _⟩ | ⟨y, h1, h2, _⟩ <;> omega

/-- **Row Clearance**: whenever adjacent vertical breakpoints have spacing at least `2 * δ + 3`,
the `δ`-enlargements of non-adjacent horizontal strips (`j₁ + 2 ≤ j₂`) have empty intersection. -/
theorem horizStrip_nbhd_inf_eq_bot (G : GridSubdivision) {δ j₁ j₂ : ℕ}
    (hysδ : ∀ j, j < G.ℓ → G.ys j + (2 * δ + 3) ≤ G.ys (j + 1))
    (hgap : j₁ + 2 ≤ j₂) (hj₂ : j₂ < G.ℓ) :
    cubicalNbhd (gridComplex G) (horizStrip G j₁) δ ⊓
      cubicalNbhd (gridComplex G) (horizStrip G j₂) δ = ⊥ := by
  have := G.xs_step_le (Nat.zero_le G.m) le_rfl
  have := G.ys_step_le (Nat.zero_le j₁) (by omega)
  have := G.ys_step_le (show j₁ + 1 ≤ G.ℓ by omega) le_rfl
  have := G.hys j₁ (by omega)
  have := G.ys_step_le (Nat.zero_le j₂) (by omega)
  have := G.ys_step_le (show j₂ + 1 ≤ G.ℓ by omega) le_rfl
  have := G.hys j₂ hj₂
  have hsep := step_le_of_spacing hysδ (show j₁ + 1 ≤ j₂ by omega) (by omega)
  have hgap2 : 1 ≤ j₂ - (j₁ + 1) := by omega
  rw [horizStrip_eq G (by omega), horizStrip_eq G hj₂, gridComplex_def,
    cubicalNbhd_rectComplex le_rfl (by omega) le_rfl (by simp only [patchLoY]; omega)
      (by simp only [patchLoY, patchHiY]; omega) (by simp only [patchHiY]; omega),
    cubicalNbhd_rectComplex le_rfl (by omega) le_rfl (by simp only [patchLoY]; omega)
      (by simp only [patchLoY, patchHiY]; omega) (by simp only [patchHiY]; omega),
    rectComplex_inf]
  refine rectComplex_eq_bot_of_gt_y ?_
  have hsep' : G.ys (j₁ + 1) + (2 * δ + 3) ≤ G.ys j₂ := by nlinarith
  have hhi1 : patchHiY G j₁ = G.ys (j₁ + 1) + 1 := patchHiY_of_lt G (j := j₁) (by omega)
  have hlo2 : patchLoY G j₂ = G.ys j₂ - 1 := patchLoY_of_pos G (j := j₂) (by omega) (by omega)
  have hlt_inner : patchHiY G j₁ + δ < patchLoY G j₂ - δ := by rw [hhi1, hlo2]; omega
  exact lt_of_le_of_lt (min_le_left _ _)
    (lt_of_le_of_lt (min_le_right _ _)
      (hlt_inner.trans_le ((le_max_right _ _).trans (le_max_right _ _))))

/-- Vertex-set covering of `gridComplex G` by horizontal strips `horizStrip G j`. -/
def rowVertexCover (G : GridSubdivision) (j : Fin G.ℓ) : Set (ℕ ⊕ ℕ → Bool) :=
  (horizStrip G j.1).vertexSet

/-- Vertex-set covering of `gridComplex G` by `δ`-enlarged horizontal strips. -/
def rowNbhdVertexCover (G : GridSubdivision) (δ : ℕ) (j : Fin G.ℓ) : Set (ℕ ⊕ ℕ → Bool) :=
  (cubicalNbhd (gridComplex G) (horizStrip G j.1) δ).vertexSet

private theorem rowVertexCover_nonempty (G : GridSubdivision) (j : Fin G.ℓ) :
    (rowVertexCover G j).Nonempty := by
  refine ⟨rectVertex (G.xs 0) (G.ys j.1), ?_⟩
  rw [rowVertexCover, horizStrip_eq G j.2, mem_vertexSet_rectComplex_iff]
  have := G.xs_step_le (Nat.zero_le G.m) le_rfl
  have := G.ys_step_le (Nat.zero_le j.1) (by omega)
  have := G.hys j.1 j.2
  have := G.ys_step_le (show j.1 + 1 ≤ G.ℓ by omega) le_rfl
  exact ⟨G.xs 0, G.ys j.1, le_rfl, by omega, by simp only [patchLoY]; omega,
    by simp only [patchHiY]; omega, rfl⟩

private theorem rowVertexCover_inter_adj (G : GridSubdivision) {j₁ j₂ : Fin G.ℓ}
    (hadj : j₁.1 + 1 = j₂.1) :
    (rowVertexCover G j₁ ∩ rowVertexCover G j₂).Nonempty := by
  refine ⟨rectVertex (G.xs 0) (G.ys j₂.1), ?_, ?_⟩
  · rw [rowVertexCover, horizStrip_eq G j₁.2, mem_vertexSet_rectComplex_iff, ← hadj]
    have := G.xs_step_le (Nat.zero_le G.m) le_rfl
    have := G.ys_step_le (Nat.zero_le j₁.1) (by omega)
    have := G.hys j₁.1 j₁.2
    have := G.ys_step_le (show j₁.1 + 1 ≤ G.ℓ by omega) le_rfl
    exact ⟨G.xs 0, G.ys (j₁.1 + 1), le_rfl, by omega, by simp only [patchLoY]; omega,
      by simp only [patchHiY]; omega, rfl⟩
  · rw [rowVertexCover, horizStrip_eq G j₂.2, mem_vertexSet_rectComplex_iff]
    have := G.xs_step_le (Nat.zero_le G.m) le_rfl
    have := G.ys_step_le (Nat.zero_le j₂.1) (by omega)
    have := G.hys j₂.1 j₂.2
    have := G.ys_step_le (show j₂.1 + 1 ≤ G.ℓ by omega) le_rfl
    exact ⟨G.xs 0, G.ys j₂.1, le_rfl, by omega, by simp only [patchLoY]; omega,
      by simp only [patchHiY]; omega, rfl⟩

private theorem horizStrip_le_gridComplex (G : GridSubdivision) {j : ℕ} (hj : j < G.ℓ) :
    horizStrip G j ≤ gridComplex G := by
  rw [horizStrip_eq G hj, gridComplex_def]
  have := G.xs_step_le (Nat.zero_le G.m) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j hj
  have := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl
  exact rectComplex_mono le_rfl le_rfl (by simp only [patchLoY]; omega)
    (by simp only [patchHiY]; omega)

private theorem rowNbhdVertexCover_inter_nonempty_iff (G : GridSubdivision) {δ : ℕ}
    (hysδ : ∀ j, j < G.ℓ → G.ys j + (2 * δ + 3) ≤ G.ys (j + 1)) (j₁ j₂ : Fin G.ℓ) :
    (rowNbhdVertexCover G δ j₁ ∩ rowNbhdVertexCover G δ j₂).Nonempty ↔
      j₁.1 ≤ j₂.1 + 1 ∧ j₂.1 ≤ j₁.1 + 1 := by
  have hsub : ∀ j : Fin G.ℓ, rowVertexCover G j ⊆ rowNbhdVertexCover G δ j := fun j ↦
    CubicalComplex.vertexSet_mono (le_cubicalNbhd_self (horizStrip_le_gridComplex G j.2) δ)
  constructor
  · rintro ⟨v, hv₁, hv₂⟩
    by_contra hfar
    rcases (by omega : j₁.1 + 2 ≤ j₂.1 ∨ j₂.1 + 2 ≤ j₁.1) with h12 | h21
    · have hmem : v ∈ (cubicalNbhd (gridComplex G) (horizStrip G j₁.1) δ ⊓
          cubicalNbhd (gridComplex G) (horizStrip G j₂.1) δ).vertexSet := by
        rw [CubicalComplex.vertexSet_inf]; exact ⟨hv₁, hv₂⟩
      rw [horizStrip_nbhd_inf_eq_bot G hysδ h12 j₂.2, CubicalComplex.vertexSet_bot] at hmem
      exact hmem
    · have hmem : v ∈ (cubicalNbhd (gridComplex G) (horizStrip G j₂.1) δ ⊓
          cubicalNbhd (gridComplex G) (horizStrip G j₁.1) δ).vertexSet := by
        rw [CubicalComplex.vertexSet_inf]; exact ⟨hv₂, hv₁⟩
      rw [horizStrip_nbhd_inf_eq_bot G hysδ h21 j₁.2, CubicalComplex.vertexSet_bot] at hmem
      exact hmem
  · intro hclose
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    · obtain ⟨v, hv1, hv2⟩ := rowVertexCover_inter_adj G (by omega : j₁.1 + 1 = j₂.1)
      exact ⟨v, hsub j₁ hv1, hsub j₂ hv2⟩
    · obtain rfl := Fin.ext heq
      obtain ⟨v, hv⟩ := rowVertexCover_nonempty G j₁
      exact ⟨v, hsub j₁ hv, hsub j₁ hv⟩
    · obtain ⟨v, hv2, hv1⟩ := rowVertexCover_inter_adj G (by omega : j₂.1 + 1 = j₁.1)
      exact ⟨v, hsub j₁ hv1, hsub j₂ hv2⟩

private theorem rowVertexCover_inter_nonempty_iff (G : GridSubdivision) (j₁ j₂ : Fin G.ℓ) :
    (rowVertexCover G j₁ ∩ rowVertexCover G j₂).Nonempty ↔
      j₁.1 ≤ j₂.1 + 1 ∧ j₂.1 ≤ j₁.1 + 1 := by
  have h := rowNbhdVertexCover_inter_nonempty_iff G (δ := 0) (by simpa using G.hys) j₁ j₂
  simpa only [rowNbhdVertexCover, rowVertexCover, cubicalNbhd_zero] using h

/-- The $1$-skeleton of the nerve of the row covering is the path graph on `Fin G.ℓ`. -/
theorem oneSkeleton_nerve_rowVertexCover_adj (G : GridSubdivision) (j₁ j₂ : Fin G.ℓ) :
    (PreAbstractSimplicialComplex.nerve Set.univ (rowVertexCover G)).oneSkeleton.Adj j₁ j₂ ↔
      j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1 := by
  rw [oneSkeleton_nerve_adj_iff, rowVertexCover_inter_nonempty_iff]
  constructor
  · rintro ⟨hne, h1, h2⟩; have : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h); omega
  · rintro (h | h) <;> exact ⟨fun heq ↦ by rw [heq] at h; omega, by omega, by omega⟩

/-- The covering of `gridComplex G` by horizontal strips is a simplicial tree whose nerve is a
path (triangulation of an interval). -/
theorem isSimplicialTree_rowVertexCover (G : GridSubdivision) :
    IsSimplicialTree (rowVertexCover G) := by
  rw [isSimplicialTree_iff_isSimplicialTreeNonempty (rowVertexCover_nonempty G)]
  refine ⟨rowVertexCover_nonempty G, ⟨?_, ?_⟩, ?_⟩
  · intro s hs3 ⟨v, hv⟩
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set jmin := s.min' hne; set jmax := s.max' hne
    have hsub : s.image Fin.val ⊆ Finset.Icc jmin.1 jmax.1 := fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le s j hj, Finset.le_max' s j hj⟩
    have hcard : s.card ≤ jmax.1 + 1 - jmin.1 := by
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective s Fin.val_injective, Nat.card_Icc] at h1
    have hclose := (rowVertexCover_inter_nonempty_iff G jmin jmax).mp
      ⟨v, Set.mem_iInter₂.mp hv jmin (Finset.min'_mem s hne),
        Set.mem_iInter₂.mp hv jmax (Finset.max'_mem s hne)⟩
    omega
  · exact isAcyclic_of_level_parent
      (PreAbstractSimplicialComplex.nerve Set.univ (rowVertexCover G)).oneSkeleton Fin.val
      (fun _ _ hadj ↦ (oneSkeleton_nerve_rowVertexCover_adj G _ _).mp hadj)
      (fun _ _ _ _ h1 _ h2 ↦ Fin.ext (by omega))
  · exact isTree_of_level_parent
      (PreAbstractSimplicialComplex.nerve Set.univ (rowVertexCover G)).oneSkeleton
      Fin.val ⟨0, G.hℓ⟩ rfl (fun _ hv ↦ Fin.ext hv)
      (fun _ _ hadj ↦ (oneSkeleton_nerve_rowVertexCover_adj G _ _).mp hadj)
      (fun _ _ _ _ h1 _ h2 ↦ Fin.ext (by omega))
      (fun v hne ↦ by
        have hv0 : 0 < v.1 := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
        refine ⟨⟨v.1 - 1, by omega⟩,
          (oneSkeleton_nerve_rowVertexCover_adj G _ _).mpr (Or.inl ?_), ?_⟩ <;>
          (dsimp only; omega))

/-- Under row spacing `≥ 2 * δ + 3`, the `δ`-enlarged horizontal strips have the exact same
simplicial nerve as the original horizontal strips. -/
theorem nerve_rowNbhdVertexCover_eq (G : GridSubdivision) {δ : ℕ}
    (hysδ : ∀ j, j < G.ℓ → G.ys j + (2 * δ + 3) ≤ G.ys (j + 1)) :
    PreAbstractSimplicialComplex.nerve Set.univ (rowNbhdVertexCover G δ) =
      PreAbstractSimplicialComplex.nerve Set.univ (rowVertexCover G) := by
  ext s
  change s ∈ PreAbstractSimplicialComplex.nerve Set.univ (rowNbhdVertexCover G δ) ↔
    s ∈ PreAbstractSimplicialComplex.nerve Set.univ (rowVertexCover G)
  rw [mem_nerve_univ_iff, mem_nerve_univ_iff]
  refine and_congr_right fun hne ↦ ?_
  have hsub : ∀ j : Fin G.ℓ, rowVertexCover G j ⊆ rowNbhdVertexCover G δ j := fun j ↦
    CubicalComplex.vertexSet_mono (le_cubicalNbhd_self (horizStrip_le_gridComplex G j.2) δ)
  constructor
  · rintro ⟨v, hv⟩
    set jmin := s.min' hne; set jmax := s.max' hne
    have hclose := (rowNbhdVertexCover_inter_nonempty_iff G hysδ jmin jmax).mp
      ⟨v, Set.mem_iInter₂.mp hv jmin (Finset.min'_mem s hne),
        Set.mem_iInter₂.mp hv jmax (Finset.max'_mem s hne)⟩
    have hle : jmin.1 ≤ jmax.1 := Finset.min'_le s jmax (Finset.max'_mem s hne)
    by_cases heq : jmin = jmax
    · obtain ⟨w, hw⟩ := rowVertexCover_nonempty G jmin
      refine ⟨w, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      have : j = jmin := le_antisymm (heq ▸ Finset.le_max' s j hj) (Finset.min'_le s j hj)
      exact this ▸ hw
    · have hadj : jmin.1 + 1 = jmax.1 := by
        have : jmin.1 ≠ jmax.1 := fun h ↦ heq (Fin.ext h); omega
      obtain ⟨w, hw1, hw2⟩ := rowVertexCover_inter_adj G hadj
      refine ⟨w, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      have h1 : jmin.1 ≤ j.1 := Finset.min'_le s j hj
      have h2 : j.1 ≤ jmax.1 := Finset.le_max' s j hj
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exact (Fin.ext h.symm : j = jmin) ▸ hw1
      · exact (Fin.ext (by omega) : j = jmax) ▸ hw2
  · rintro ⟨v, hv⟩
    exact ⟨v, Set.mem_iInter₂.mpr fun j hj ↦ hsub j (Set.mem_iInter₂.mp hv j hj)⟩

/-- Under row spacing `≥ 2 * δ + 3`, the `δ`-enlarged horizontal strips have the exact same
nerve $1$-skeleton as the original horizontal strips. -/
theorem oneSkeleton_nerve_rowNbhdVertexCover_eq (G : GridSubdivision) {δ : ℕ}
    (hysδ : ∀ j, j < G.ℓ → G.ys j + (2 * δ + 3) ≤ G.ys (j + 1)) :
    (PreAbstractSimplicialComplex.nerve Set.univ (rowNbhdVertexCover G δ)).oneSkeleton =
      (PreAbstractSimplicialComplex.nerve Set.univ (rowVertexCover G)).oneSkeleton :=
  congrArg PreAbstractSimplicialComplex.oneSkeleton (nerve_rowNbhdVertexCover_eq G hysδ)

/-- Vertex-set covering of `gridComplex G` by individual enlarged patches `P_{i, j}`. -/
def patchVertexCover (G : GridSubdivision) (p : Fin G.m × Fin G.ℓ) : Set (ℕ ⊕ ℕ → Bool) :=
  (enlargedPatch G p.1.1 p.2.1).vertexSet

/-- Vertex-set covering of `gridComplex G` by `δ`-enlarged patches `P_{i, j}[δ, δ]`. -/
def patchNbhdVertexCover (G : GridSubdivision) (δ : ℕ) (p : Fin G.m × Fin G.ℓ) :
    Set (ℕ ⊕ ℕ → Bool) :=
  (cubicalNbhd (gridComplex G) (enlargedPatch G p.1.1 p.2.1) δ).vertexSet

private theorem enlargedPatch_le_gridComplex (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j < G.ℓ) : enlargedPatch G i j ≤ gridComplex G := by
  rw [enlargedPatch_eq G hi hj, gridComplex_def]
  have := G.xs_step_le (Nat.zero_le i) (by omega)
  have := G.hxs i hi; have := G.xs_step_le (show i + 1 ≤ G.m by omega) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j hj; have := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl
  exact rectComplex_mono (by simp only [patchLoX]; omega) (by simp only [patchHiX]; omega)
    (by simp only [patchLoY]; omega) (by simp only [patchHiY]; omega)

private theorem patchNbhd_eq (G : GridSubdivision) {i j : ℕ}
    (hi : i < G.m) (hj : j < G.ℓ) (δ : ℕ) :
    cubicalNbhd (gridComplex G) (enlargedPatch G i j) δ =
      rectComplex (max (G.xs 0) (patchLoX G i - δ)) (min (G.xs G.m) (patchHiX G i + δ))
        (max (G.ys 0) (patchLoY G j - δ)) (min (G.ys G.ℓ) (patchHiY G j + δ)) := by
  have := G.xs_step_le (Nat.zero_le i) (by omega)
  have := G.hxs i hi; have := G.xs_step_le (show i + 1 ≤ G.m by omega) le_rfl
  have := G.ys_step_le (Nat.zero_le j) (by omega)
  have := G.hys j hj; have := G.ys_step_le (show j + 1 ≤ G.ℓ by omega) le_rfl
  rw [enlargedPatch_eq G hi hj, gridComplex_def,
    cubicalNbhd_rectComplex (by simp only [patchLoX]; omega)
      (by simp only [patchLoX, patchHiX]; omega) (by simp only [patchHiX]; omega)
      (by simp only [patchLoY]; omega) (by simp only [patchLoY, patchHiY]; omega)
      (by simp only [patchHiY]; omega)]

/-- Under horizontal and vertical spacing `≥ 2 * δ + 3`, the `δ`-enlargement of the 2D patch
covering `P_{i, j}` has the exact same simplicial nerve as the patch covering itself. -/
theorem nerve_patchNbhdVertexCover_eq (G : GridSubdivision) {δ : ℕ}
    (hxsδ : ∀ i, i < G.m → G.xs i + (2 * δ + 3) ≤ G.xs (i + 1))
    (hysδ : ∀ j, j < G.ℓ → G.ys j + (2 * δ + 3) ≤ G.ys (j + 1)) :
    PreAbstractSimplicialComplex.nerve Set.univ (patchNbhdVertexCover G δ) =
      PreAbstractSimplicialComplex.nerve Set.univ (patchVertexCover G) := by
  ext s
  change s ∈ PreAbstractSimplicialComplex.nerve Set.univ (patchNbhdVertexCover G δ) ↔
    s ∈ PreAbstractSimplicialComplex.nerve Set.univ (patchVertexCover G)
  rw [mem_nerve_univ_iff, mem_nerve_univ_iff]
  refine and_congr_right fun hne ↦ ?_
  have hsub : ∀ p : Fin G.m × Fin G.ℓ,
      patchVertexCover G p ⊆ patchNbhdVertexCover G δ p := fun p ↦
    CubicalComplex.vertexSet_mono
      (le_cubicalNbhd_self (enlargedPatch_le_gridComplex G p.1.2 p.2.2) δ)
  constructor
  · rintro ⟨v, hv⟩
    have hneX := hne.image Prod.fst; have hneY := hne.image Prod.snd
    set imin := (s.image Prod.fst).min' hneX; set imax := (s.image Prod.fst).max' hneX
    set jmin := (s.image Prod.snd).min' hneY; set jmax := (s.image Prod.snd).max' hneY
    obtain ⟨p_loX, hp_loX, himin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hneX)
    obtain ⟨p_hiX, hp_hiX, himax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hneX)
    obtain ⟨p_loY, hp_loY, hjmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hneY)
    obtain ⟨p_hiY, hp_hiY, hjmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ hneY)
    have hmem_v : ∀ p ∈ s, ∃ x y,
        max (G.xs 0) (patchLoX G p.1.1 - δ) ≤ x ∧ x ≤ min (G.xs G.m) (patchHiX G p.1.1 + δ) ∧
        max (G.ys 0) (patchLoY G p.2.1 - δ) ≤ y ∧ y ≤ min (G.ys G.ℓ) (patchHiY G p.2.1 + δ) ∧
        v = rectVertex x y := fun p hp ↦ by
      have hvp := Set.mem_iInter₂.mp hv p hp
      rwa [patchNbhdVertexCover, patchNbhd_eq G p.1.2 p.2.2 δ, mem_vertexSet_rectComplex_iff] at hvp
    obtain ⟨x, y, _, hx2, _, _, hv_eq⟩ := hmem_v p_loX hp_loX
    obtain ⟨_, _, hx'1, _, _, _, hv_eq'⟩ := hmem_v p_hiX hp_hiX
    obtain ⟨rfl, rfl⟩ := rectVertex_injective (hv_eq.symm.trans hv_eq')
    obtain ⟨_, _, _, _, _, hy2, hv_eq2⟩ := hmem_v p_loY hp_loY
    obtain ⟨rfl, rfl⟩ := rectVertex_injective (hv_eq.symm.trans hv_eq2)
    obtain ⟨_, _, _, _, hy'1, _, hv_eq3⟩ := hmem_v p_hiY hp_hiY
    obtain ⟨rfl, rfl⟩ := rectVertex_injective (hv_eq.symm.trans hv_eq3)
    have himin' : p_loX.1.1 = imin.1 := congrArg Fin.val himin_eq
    have himax' : p_hiX.1.1 = imax.1 := congrArg Fin.val himax_eq
    have hjmin' : p_loY.2.1 = jmin.1 := congrArg Fin.val hjmin_eq
    have hjmax' : p_hiY.2.1 = jmax.1 := congrArg Fin.val hjmax_eq
    have hcloseX : imax.1 ≤ imin.1 + 1 := by
      by_contra hfar
      have himin_lt : imin.1 + 1 < imax.1 := by omega
      have hsep := step_le_of_spacing hxsδ himin_lt.le imax.2.le
      have h1 : 1 ≤ imax.1 - (imin.1 + 1) := by omega
      have hlo := patchLoX_of_pos G (i := imax.1) (by omega) imax.2.le
      have hhi := patchHiX_of_lt G (i := imin.1) (lt_trans himin_lt imax.2)
      have hx_hi : x ≤ G.xs (imin.1 + 1) + 1 + δ := by
        rw [← hhi, ← himin']; exact hx2.trans (min_le_right _ _)
      have hx_lo : G.xs imax.1 - 1 - δ ≤ x := by
        rw [← hlo, ← himax']; exact (le_max_right _ _).trans hx'1
      have hgap : G.xs (imin.1 + 1) + (2 * δ + 3) ≤ G.xs imax.1 :=
        le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1) _) hsep
      have : False := by
        revert hx_hi hx_lo hgap
        generalize G.xs (imin.1 + 1) = a; generalize G.xs imax.1 = b
        intro ha hb hab; omega
      exact this
    have hcloseY : jmax.1 ≤ jmin.1 + 1 := by
      by_contra hfar
      have hjmin_lt : jmin.1 + 1 < jmax.1 := by omega
      have hsep := step_le_of_spacing hysδ hjmin_lt.le jmax.2.le
      have h1 : 1 ≤ jmax.1 - (jmin.1 + 1) := by omega
      have hlo := patchLoY_of_pos G (j := jmax.1) (by omega) jmax.2.le
      have hhi := patchHiY_of_lt G (j := jmin.1) (lt_trans hjmin_lt jmax.2)
      have hy_hi : y ≤ G.ys (jmin.1 + 1) + 1 + δ := by
        rw [← hhi, ← hjmin']; exact hy2.trans (min_le_right _ _)
      have hy_lo : G.ys jmax.1 - 1 - δ ≤ y := by
        rw [← hlo, ← hjmax']; exact (le_max_right _ _).trans hy'1
      have hgap : G.ys (jmin.1 + 1) + (2 * δ + 3) ≤ G.ys jmax.1 :=
        le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1) _) hsep
      have : False := by
        revert hy_hi hy_lo hgap
        generalize G.ys (jmin.1 + 1) = a; generalize G.ys jmax.1 = b
        intro ha hb hab; omega
      exact this
    refine ⟨rectVertex (G.xs imax.1) (G.ys jmax.1), Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    rw [patchVertexCover, enlargedPatch_eq G p.1.2 p.2.2, mem_vertexSet_rectComplex_iff]
    have hpX1 : imin.1 ≤ p.1.1 := Finset.min'_le _ p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hpX2 : p.1.1 ≤ imax.1 := Finset.le_max' _ p.1 (Finset.mem_image_of_mem Prod.fst hp)
    have hpY1 : jmin.1 ≤ p.2.1 := Finset.min'_le _ p.2 (Finset.mem_image_of_mem Prod.snd hp)
    have hpY2 : p.2.1 ≤ jmax.1 := Finset.le_max' _ p.2 (Finset.mem_image_of_mem Prod.snd hp)
    clear_value imin imax jmin jmax
    have hxs0 := G.xs_step_le (Nat.zero_le p.1.1) p.1.2.le
    have hxs_p := G.hxs p.1.1 p.1.2
    have hxs_p1 := G.xs_step_le (show p.1.1 + 1 ≤ G.m by omega) le_rfl
    have hxs_pim := G.xs_step_le hpX2 imax.2.le
    have hxs_imm := G.xs_step_le imax.2.le le_rfl
    have hxs_im1 := G.hxs imax.1 imax.2
    have hys0 := G.ys_step_le (Nat.zero_le p.2.1) p.2.2.le
    have hys_p := G.hys p.2.1 p.2.2
    have hys_p1 := G.ys_step_le (show p.2.1 + 1 ≤ G.ℓ by omega) le_rfl
    have hys_pjm := G.ys_step_le hpY2 jmax.2.le
    have hys_jmℓ := G.ys_step_le jmax.2.le le_rfl
    have hys_jm1 := G.hys jmax.1 jmax.2
    have hx_lo_bound : patchLoX G p.1.1 ≤ G.xs imax.1 := by
      simp only [patchLoX]; revert hxs0 hxs_pim
      generalize G.xs 0 = a; generalize G.xs p.1.1 = b; generalize G.xs imax.1 = c; omega
    have hy_lo_bound : patchLoY G p.2.1 ≤ G.ys jmax.1 := by
      simp only [patchLoY]; revert hys0 hys_pjm
      generalize G.ys 0 = a; generalize G.ys p.2.1 = b; generalize G.ys jmax.1 = c; omega
    refine ⟨G.xs imax.1, G.ys jmax.1, hx_lo_bound, ?_, hy_lo_bound, ?_, rfl⟩
    · simp only [patchHiX]
      rcases Nat.eq_or_lt_of_le hpX2 with h | h
      · rw [← h]
        exact le_min (by omega) (by omega)
      · rw [show p.1.1 + 1 = imax.1 by omega]
        exact le_min (by omega) (Nat.le_succ _)
    · simp only [patchHiY]
      rcases Nat.eq_or_lt_of_le hpY2 with h | h
      · rw [← h]
        exact le_min (by omega) (by omega)
      · rw [show p.2.1 + 1 = jmax.1 by omega]
        exact le_min (by omega) (Nat.le_succ _)
  · rintro ⟨v, hv⟩
    exact ⟨v, Set.mem_iInter₂.mpr fun p hp ↦ hsub p (Set.mem_iInter₂.mp hv p hp)⟩

/-- Under horizontal and vertical spacing `≥ 2 * δ + 3`, the `δ`-enlargement of the 2D patch
covering `P_{i, j}` has the exact same nerve $1$-skeleton as the patch covering itself. -/
theorem oneSkeleton_nerve_patchNbhdVertexCover_eq (G : GridSubdivision) {δ : ℕ}
    (hxsδ : ∀ i, i < G.m → G.xs i + (2 * δ + 3) ≤ G.xs (i + 1))
    (hysδ : ∀ j, j < G.ℓ → G.ys j + (2 * δ + 3) ≤ G.ys (j + 1)) :
    (PreAbstractSimplicialComplex.nerve Set.univ (patchNbhdVertexCover G δ)).oneSkeleton =
      (PreAbstractSimplicialComplex.nerve Set.univ (patchVertexCover G)).oneSkeleton :=
  congrArg PreAbstractSimplicialComplex.oneSkeleton
    (nerve_patchNbhdVertexCover_eq G hxsδ hysδ)

end PrefixUnionsAndNerves

end Papers.arxiv_2111_09295
