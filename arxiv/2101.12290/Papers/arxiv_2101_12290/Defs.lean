module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Crossing
public import PaperLib.Combinatorics.Matroid.SparsePaving
public import PaperLib.Combinatorics.OrientedMatroid.UnderlyingMatroid.Orientable

import PaperLib.Combinatorics.Matroid.Representable
import Mathlib.LinearAlgebra.Dimension.Finrank


/-!
# Definitions, Paving Minor Closure, and Hansen's Configuration (`arXiv:2101.12290v1` §1)

This module formalizes the foundational definitions and Section 1 preliminaries of Lamar Chidiac
and Winfried Hochstättler's *Independent Hyperplanes in Oriented Paving Matroids*
(`arXiv:2101.12290v1`): pseudoline arrangements and simple intersection points, simple, independent,
and multiple hyperplanes, uniform and paving matroid characterizations, minor closure of paving
matroids, and Hansen's $6$-point rank-$4$ non-paving orientable configuration with no independent
hyperplanes (yet possessing simple hyperplanes).

## Main declarations

- `Papers.arxiv_2101_12290.IsPseudolineArrangement`,
  `Papers.arxiv_2101_12290.IsSimplePoint`:
  Definition 1 (pseudoline arrangements and simple intersection points on canonical
  `TopologicalSpace.IsCrossingPseudolineArrangement` and `LineArrangement` carriers).
- `Papers.arxiv_2101_12290.IsSimpleHyperplane`,
  `Papers.arxiv_2101_12290.IsIndepHyperplane`,
  `Papers.arxiv_2101_12290.IsMultipleHyperplane`:
  Definition 2 (simple, independent, and multiple hyperplanes of a matroid `M`), with
  characterizations (`isIndepHyperplane_iff_forall_isFlat_sdiff`,
  `isIndepHyperplane_iff_ncard_eq_rank_sub_one`) and inclusion
  `IsIndepHyperplane.isSimpleHyperplane`.
- `Papers.arxiv_2101_12290.unifOn_isBase_iff_ncard`,
  `Papers.arxiv_2101_12290.isPaving_iff_circuit_ncard_eq_rank_or_add_one`,
  `Papers.arxiv_2101_12290.isPaving_iff_forall_isFlat_codim_two`,
  `Papers.arxiv_2101_12290.isPaving_minor`:
  Definition 3 (uniform and paving matroids, codimension-`2` flat characterization) and
  Proposition 1 (minor closure of paving matroids).
- `Papers.arxiv_2101_12290.hansenPoints`,
  `Papers.arxiv_2101_12290.hansenMatroid`,
  `Papers.arxiv_2101_12290.hansenMatroid_rank`,
  `Papers.arxiv_2101_12290.hansenMatroid_isOrientable`,
  `Papers.arxiv_2101_12290.hansenMatroid_simple`,
  `Papers.arxiv_2101_12290.not_isPaving_hansenMatroid`,
  `Papers.arxiv_2101_12290.hansenMatroid_no_indepHyperplane`,
  `Papers.arxiv_2101_12290.hansenMatroid_exists_simpleHyperplane`:
  Hansen's $6$-point configuration (Figure 1, two skew $3$-point lines in
  $\mathbb{R}^3$) as an orientable, simple, non-paving matroid of rank `4` with zero independent
  hyperplanes and at least one simple hyperplane.

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex` (Section 1):

- Section 1 Definition 1 (pseudoline arrangements and simple points): `IsPseudolineArrangement`,
  `isPseudolineArrangement_iff_not_isPencil`, `IsSimplePoint`, `isSimplePoint_iff_ordinaryVertices`,
  `ncard_isSimplePoint_eq_pointCountOfMultiplicity`.
- Section 1 Definition 2 (simple/independent/multiple hyperplanes): `IsSimpleHyperplane`,
  `IsIndepHyperplane`, `IsMultipleHyperplane`, `isIndepHyperplane_iff_forall_isFlat_sdiff`,
  `isIndepHyperplane_iff_ncard_eq_rank_sub_one`.
- Section 1 Definition 3 (uniform and paving matroids): `unifOn_isBase_iff_ncard`,
  `isPaving_iff_circuit_ncard_eq_rank_or_add_one`, `isPaving_iff_forall_isFlat_codim_two`.
- Section 1 Figure 1 and Hansen's remark: `hansenPoints`, `hansenMatroid`,
  `hansenMatroid_rank`, `hansenMatroid_isOrientable`, `hansenMatroid_simple`,
  `not_isPaving_hansenMatroid`, `hansenMatroid_no_indepHyperplane`,
  `hansenMatroid_exists_simpleHyperplane`.
- Section 1 Proposition 1: `isPaving_minor`.

## Formalization notes

None in Section 1 definitions or Proposition 1. (Section 1
Theorem 1 and Section 2 are covered in `MainTheorem.lean`, `Application.lean`, and `UnitCube.lean`.)
-/

public section

open Set Matroid

namespace Papers.arxiv_2101_12290

/-! ### 0. Pseudoline Arrangements and Simple Points (Definition 1) -/

section Pseudolines

variable {X : Type*} {𝒜 : Set (Set X)} {p : X}

/-- **Definition 1**: An *arrangement of pseudolines* is a finite crossing pseudoline arrangement
in a space homeomorphic to the real projective plane whose common intersection `⋂₀ 𝒜` is empty
(i.e. a non-pencil arrangement). -/
def IsPseudolineArrangement [TopologicalSpace X] (𝒜 : Set (Set X)) : Prop :=
  𝒜.Finite ∧ TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧ ⋂₀ 𝒜 = ∅

/-- Unfolded definition of `IsPseudolineArrangement`. -/
theorem isPseudolineArrangement_def [TopologicalSpace X] (𝒜 : Set (Set X)) :
    IsPseudolineArrangement 𝒜 =
      (𝒜.Finite ∧ TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧ ⋂₀ 𝒜 = ∅) := by rfl

/-- Characterization of `IsPseudolineArrangement`. -/
@[simp, grind =]
theorem isPseudolineArrangement_iff [TopologicalSpace X] :
    IsPseudolineArrangement 𝒜 ↔
      𝒜.Finite ∧ TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧ ⋂₀ 𝒜 = ∅ := by rfl

/-- An arrangement `𝒜` satisfies `IsPseudolineArrangement 𝒜` if and only if it is a finite
non-pencil crossing pseudoline arrangement (`¬ LineArrangement.IsPencil 𝒜`). -/
theorem isPseudolineArrangement_iff_not_isPencil [TopologicalSpace X] :
    IsPseudolineArrangement 𝒜 ↔
      𝒜.Finite ∧ TopologicalSpace.IsCrossingPseudolineArrangement 𝒜 ∧
        ¬ LineArrangement.IsPencil 𝒜 := by
  rw [isPseudolineArrangement_iff, LineArrangement.isPencil_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [eq_empty_iff_forall_notMem]
  simp only [mem_sInter, not_exists, not_forall]

/-- **Definition 1**: A *simple point* (ordinary point) of an arrangement `𝒜` is a point incident
with exactly `2` curves of `𝒜`. -/
def IsSimplePoint (𝒜 : Set (Set X)) (p : X) : Prop :=
  p ∈ LineArrangement.vertices 𝒜 ∧ LineArrangement.multiplicity 𝒜 p = 2

/-- Unfolded definition of `IsSimplePoint`. -/
theorem isSimplePoint_def (𝒜 : Set (Set X)) (p : X) :
    IsSimplePoint 𝒜 p =
      (p ∈ LineArrangement.vertices 𝒜 ∧ LineArrangement.multiplicity 𝒜 p = 2) := by rfl

/-- Characterization of `IsSimplePoint`. -/
@[simp, grind =]
theorem isSimplePoint_iff :
    IsSimplePoint 𝒜 p ↔
      p ∈ LineArrangement.vertices 𝒜 ∧ LineArrangement.multiplicity 𝒜 p = 2 := by rfl

/-- A point is a simple point of `𝒜` if and only if it belongs to
`LineArrangement.ordinaryVertices 𝒜`. -/
theorem isSimplePoint_iff_ordinaryVertices :
    IsSimplePoint 𝒜 p ↔ p ∈ LineArrangement.ordinaryVertices 𝒜 := by
  rw [isSimplePoint_iff, LineArrangement.ordinaryVertices_def,
    LineArrangement.mem_verticesOfMultiplicity_iff]

/-- The number of simple points of `𝒜` equals `LineArrangement.pointCountOfMultiplicity 𝒜 2`. -/
theorem ncard_isSimplePoint_eq_pointCountOfMultiplicity :
    {p : X | IsSimplePoint 𝒜 p}.ncard = LineArrangement.pointCountOfMultiplicity 𝒜 2 := by
  have heq : {p : X | IsSimplePoint 𝒜 p} = LineArrangement.ordinaryVertices 𝒜 := by
    ext p
    exact isSimplePoint_iff_ordinaryVertices
  rw [heq, LineArrangement.ncard_ordinaryVertices_eq]

end Pseudolines

/-! ### 1. Simple, Independent, and Multiple Hyperplanes (Definition 2) -/

section HyperplaneKinds

variable {α : Type*} {M : Matroid α} {H : Set α}

/-- A hyperplane `H` of a matroid `M` is *simple* if there exists `e ∈ H` such that `H \ {e}` is
a flat of `M`. -/
def IsSimpleHyperplane (M : Matroid α) (H : Set α) : Prop :=
  M.IsHyperplane H ∧ ∃ e ∈ H, M.IsFlat (H \ {e})

/-- Unfolded definition of `IsSimpleHyperplane`. -/
theorem isSimpleHyperplane_def (M : Matroid α) (H : Set α) :
    IsSimpleHyperplane M H = (M.IsHyperplane H ∧ ∃ e ∈ H, M.IsFlat (H \ {e})) := by rfl

/-- Characterization of `IsSimpleHyperplane`. -/
@[simp, grind =]
theorem isSimpleHyperplane_iff :
    IsSimpleHyperplane M H ↔ M.IsHyperplane H ∧ ∃ e ∈ H, M.IsFlat (H \ {e}) := by rfl

/-- Every simple hyperplane of `M` is a hyperplane of `M`. -/
lemma IsSimpleHyperplane.isHyperplane (hH : IsSimpleHyperplane M H) : M.IsHyperplane H := hH.1

/-- A hyperplane `H` of a matroid `M` is *independent* if `H` is independent in `M`. -/
def IsIndepHyperplane (M : Matroid α) (H : Set α) : Prop :=
  M.IsHyperplane H ∧ M.Indep H

/-- Unfolded definition of `IsIndepHyperplane`. -/
theorem isIndepHyperplane_def (M : Matroid α) (H : Set α) :
    IsIndepHyperplane M H = (M.IsHyperplane H ∧ M.Indep H) := by rfl

/-- Characterization of `IsIndepHyperplane`. -/
@[simp, grind =]
theorem isIndepHyperplane_iff :
    IsIndepHyperplane M H ↔ M.IsHyperplane H ∧ M.Indep H := by rfl

/-- Every independent hyperplane of `M` is a hyperplane of `M`. -/
lemma IsIndepHyperplane.isHyperplane (hH : IsIndepHyperplane M H) : M.IsHyperplane H := hH.1

/-- Every independent hyperplane of `M` is independent in `M`. -/
lemma IsIndepHyperplane.indep (hH : IsIndepHyperplane M H) : M.Indep H := hH.2

/-- A hyperplane `H` of a matroid `M` is *multiple* if it is not simple. -/
def IsMultipleHyperplane (M : Matroid α) (H : Set α) : Prop :=
  M.IsHyperplane H ∧ ¬ IsSimpleHyperplane M H

/-- Unfolded definition of `IsMultipleHyperplane`. -/
theorem isMultipleHyperplane_def (M : Matroid α) (H : Set α) :
    IsMultipleHyperplane M H = (M.IsHyperplane H ∧ ¬ IsSimpleHyperplane M H) := by rfl

/-- Characterization of `IsMultipleHyperplane`. -/
@[simp, grind =]
theorem isMultipleHyperplane_iff :
    IsMultipleHyperplane M H ↔ M.IsHyperplane H ∧ ¬ IsSimpleHyperplane M H := by rfl

/-- Every multiple hyperplane of `M` is a hyperplane of `M`. -/
lemma IsMultipleHyperplane.isHyperplane (hH : IsMultipleHyperplane M H) : M.IsHyperplane H := hH.1

/-- A hyperplane `H` is independent if and only if `H \ {e}` is a flat for every `e ∈ H`. -/
theorem isIndepHyperplane_iff_forall_isFlat_sdiff (hH : M.IsHyperplane H) :
    IsIndepHyperplane M H ↔ ∀ e ∈ H, M.IsFlat (H \ {e}) := by
  rw [isIndepHyperplane_iff, and_iff_right hH]
  refine ⟨fun hI e he ↦ ?_, fun hflat ↦ ?_⟩
  · rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_)
      (M.subset_closure _ (sdiff_subset.trans hH.subset_ground))
    have hxH : x ∈ H := hH.isFlat.closure ▸
      M.closure_subset_closure (sdiff_subset : H \ {e} ⊆ H) hx
    refine ⟨hxH, fun hxe ↦ ?_⟩
    subst hxe
    have hnot := (hI.sdiff {x}).notMem_closure_iff_of_notMem (fun h ↦ h.2 rfl)
      (hH.subset_ground he)
    have hins : insert x (H \ {x}) = H := insert_sdiff_singleton.trans (insert_eq_of_mem he)
    rw [← hins] at hI
    exact (hnot.mpr hI) hx
  · by_contra hnot
    have hdep : M.Dep H := (not_indep_iff hH.subset_ground).mp hnot
    obtain ⟨C, hCH, hC⟩ := hdep.exists_isCircuit_subset
    obtain ⟨e, heC⟩ := hC.nonempty
    have hecl : e ∈ M.closure (C \ {e}) := hC.mem_closure_sdiff_singleton_of_mem heC
    have heclH : e ∈ M.closure (H \ {e}) :=
      M.closure_subset_closure (sdiff_subset_sdiff_left hCH) hecl
    have heMem : e ∈ H \ {e} := (hflat e (hCH heC)).closure ▸ heclH
    exact heMem.2 rfl

/-- In a finite matroid `M`, a hyperplane `H` is independent if and only if `H.ncard = M.rank - 1`.
-/
theorem isIndepHyperplane_iff_ncard_eq_rank_sub_one [M.Finite] (hH : M.IsHyperplane H) :
    IsIndepHyperplane M H ↔ H.ncard = M.rank - 1 := by
  rw [isIndepHyperplane_iff, and_iff_right hH]
  have hrk : M.rk H + 1 = M.rank := (Matroid.isHyperplane_iff_rk_add_one_eq_rank.mp hH).2
  have hHfin : H.Finite := M.set_finite H hH.subset_ground
  refine ⟨fun hI ↦ ?_, fun hcard ↦ ?_⟩
  · rw [← hI.rk_eq_ncard]
    omega
  · rw [← M.nullity_eq_zero_iff_indep hH.subset_ground hHfin, M.nullity_def,
      inter_eq_self_of_subset_left hH.subset_ground, hcard]
    omega

/-- Every nonempty independent hyperplane is a simple hyperplane. -/
theorem IsIndepHyperplane.isSimpleHyperplane (hH : IsIndepHyperplane M H) (hne : H.Nonempty) :
    IsSimpleHyperplane M H :=
  let ⟨e, he⟩ := hne
  ⟨hH.isHyperplane, e, he, (isIndepHyperplane_iff_forall_isFlat_sdiff hH.isHyperplane).mp hH e he⟩

/-- In a finite matroid of rank at least `2`, every independent hyperplane is simple. -/
theorem IsIndepHyperplane.isSimpleHyperplane_of_two_le_rank [M.Finite] (hr : 2 ≤ M.rank)
    (hH : IsIndepHyperplane M H) : IsSimpleHyperplane M H := by
  refine hH.isSimpleHyperplane (nonempty_of_ncard_ne_zero ?_)
  rw [(isIndepHyperplane_iff_ncard_eq_rank_sub_one hH.isHyperplane).mp hH]
  omega

end HyperplaneKinds

/-! ### 2. Uniform and Paving Matroids and Minor Closure (Definition 3 & Proposition 1) -/

section PavingMinor

/-- **Definition 3 (Uniform Matroids)**: In the uniform matroid `Matroid.unifOn E r` on a finite
ground set `E` with `r ≤ E.ncard`, the bases are precisely the subsets `B ⊆ E` of size `r`. -/
theorem unifOn_isBase_iff_ncard {α : Type*} {E B : Set α} (hE : E.Finite) {r : ℕ}
    (hr : r ≤ E.ncard) :
    (Matroid.unifOn E r).IsBase B ↔ B ⊆ E ∧ B.ncard = r := by
  have hrE : (r : ℕ∞) ≤ E.encard := by
    rw [← hE.cast_ncard_eq]
    exact_mod_cast hr
  rw [Matroid.unifOn_isBase_iff_of_le hrE]
  refine and_congr_right fun hBE ↦ ?_
  rw [← (hE.subset hBE).cast_ncard_eq, Nat.cast_inj]

/-- **Definition 3 (Paving Matroids)**: A finite matroid `M` is paving if and only if every circuit
`C` of `M` has cardinality `M.rank` or `M.rank + 1`. -/
theorem isPaving_iff_circuit_ncard_eq_rank_or_add_one {α : Type*} {M : Matroid α} [M.Finite] :
    M.IsPaving ↔ ∀ C, M.IsCircuit C → C.ncard = M.rank ∨ C.ncard = M.rank + 1 := by
  rw [Matroid.isPaving_iff_forall_ncard_ge_rank]
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · have hge := h C hC
    obtain ⟨e, he⟩ := hC.nonempty
    have hind : M.Indep (C \ {e}) := hC.sdiff_singleton_indep he
    have hfin : C.Finite := M.set_finite C hC.subset_ground
    have hle : (C \ {e}).ncard ≤ M.rank := by
      rw [← hind.rk_eq_ncard]
      exact M.rk_le_rank _
    have hdiff : (C \ {e}).ncard + 1 = C.ncard := by
      rw [ncard_sdiff_singleton_of_mem he]
      exact Nat.sub_add_cancel ((Set.ncard_pos hfin).mpr ⟨e, he⟩)
    omega
  · rcases h C hC with h1 | h2 <;> omega

/-- **Definition 3 (Codimension-`2` Flat Characterization)**: For a finite simple matroid `M` of
rank `2 ≤ M.rank`, `M` is paving if and only if no `M.rank - 1` elements of `M.E` lie in a common
flat `F` of codimension `2` (`M.rk F + 2 = M.rank`). -/
theorem isPaving_iff_forall_isFlat_codim_two {α : Type*} {M : Matroid α} [M.Finite] [M.Simple]
    (hr : 2 ≤ M.rank) :
    M.IsPaving ↔ ∀ F, M.IsFlat F → M.rk F + 2 = M.rank → F.ncard + 2 ≤ M.rank := by
  constructor
  · intro hP F hF hrkF
    have hFfin : F.Finite := M.set_finite F hF.subset_ground
    by_contra! hgt
    have hsub_le : M.rank - 1 ≤ F.ncard := by omega
    obtain ⟨I, hIF, hIcard⟩ := exists_subset_card_eq hsub_le
    have hIE : I ⊆ M.E := hIF.trans hF.subset_ground
    have hIfin : I.Finite := hFfin.subset hIF
    have hind : M.Indep I := hP.indep_of_ncard_lt_rank hIE hIfin (by omega)
    have hrkI : I.ncard ≤ M.rk F := by
      rw [← hind.rk_eq_ncard]
      exact M.rk_mono hIF
    omega
  · intro hcodim
    rw [Matroid.isPaving_iff_forall_ncard_ge_rank]
    intro C hC
    by_contra! hlt
    have hCfin : C.Finite := M.set_finite C hC.subset_ground
    have hC3 : 3 ≤ C.ncard := by
      have h3 : (3 : ℕ∞) ≤ C.encard := hC.three_le_encard
      rw [← hCfin.cast_ncard_eq] at h3
      exact_mod_cast h3
    obtain ⟨e, he⟩ := hC.nonempty
    have hind : M.Indep (C \ {e}) := hC.sdiff_singleton_indep he
    have hrk_sdiff : M.rk (C \ {e}) = C.ncard - 1 := by
      rw [hind.rk_eq_ncard, ncard_sdiff_singleton_of_mem he]
    have hcl : C ⊆ M.closure (C \ {e}) := fun x hx ↦ by
      by_cases hxe : x = e
      · subst hxe
        exact hC.mem_closure_sdiff_singleton_of_mem he
      · exact M.subset_closure (C \ {e}) (sdiff_subset.trans hC.subset_ground) ⟨hx, hxe⟩
    obtain ⟨B₀, hB₀, hsubB₀⟩ := hind.exists_isBase_superset
    have hB₀fin : B₀.Finite := M.set_finite B₀ hB₀.subset_ground
    have hB₀card : B₀.ncard = M.rank := hB₀.ncard_eq_rank
    have hsdiff_card : (B₀ \ (C \ {e})).ncard = M.rank - (C.ncard - 1) := by
      rw [ncard_sdiff hsubB₀ hCfin.sdiff, hB₀card, ncard_sdiff_singleton_of_mem he]
    obtain ⟨K, hKB₀, hKcard⟩ :=
      exists_subset_card_eq (s := B₀ \ (C \ {e})) (n := M.rank - 1 - C.ncard) (by omega)
    set J := (C \ {e}) ∪ K
    have hJB₀ : J ⊆ B₀ := union_subset hsubB₀ (hKB₀.trans sdiff_subset)
    have hJind : M.Indep J := hB₀.indep.subset hJB₀
    have hJdj : Disjoint (C \ {e}) K := disjoint_sdiff_right.mono_right hKB₀
    have hJcard : J.ncard = M.rank - 2 := by
      rw [ncard_union_eq hJdj (hCfin.sdiff) (hB₀fin.subset (hKB₀.trans sdiff_subset)),
        ncard_sdiff_singleton_of_mem he, hKcard]
      omega
    set F := M.closure (C ∪ K)
    have hF : M.IsFlat F := M.isFlat_closure _
    have hFJ : F = M.closure J := by
      apply Subset.antisymm
      · refine M.closure_subset_closure_of_subset_closure (union_subset ?_ ?_)
        · exact hcl.trans (M.closure_mono subset_union_left)
        · exact (M.subset_closure K (subset_union_right.trans (hJB₀.trans hB₀.subset_ground))).trans
            (M.closure_mono subset_union_right)
      · exact M.closure_mono (union_subset_union_left K sdiff_subset)
    have hrkF : M.rk F + 2 = M.rank := by
      rw [hFJ, M.rk_closure_eq, hJind.rk_eq_ncard, hJcard]
      omega
    have hcard_le := hcodim F hF hrkF
    have hCK_sub : C ∪ K ⊆ F :=
      M.subset_closure (C ∪ K) (union_subset hC.subset_ground
        ((hKB₀.trans sdiff_subset).trans hB₀.subset_ground))
    have hCK_dj : Disjoint C K := by
      refine disjoint_left.mpr fun x hxC hxK ↦ ?_
      by_cases hxe : x = e
      · subst hxe
        have heB₀ : x ∈ B₀ := (hKB₀ hxK).1
        have hCe : C ⊆ insert x (C \ {x}) := fun y hy ↦ by
          by_cases hyx : y = x
          · exact hyx ▸ mem_insert x (C \ {x})
          · exact mem_insert_of_mem x ⟨hy, hyx⟩
        have hCind : M.Indep C :=
          (hB₀.indep.subset (insert_subset heB₀ hsubB₀)).subset hCe
        exact hC.dep.not_indep hCind
      · exact (hKB₀ hxK).2 ⟨hxC, hxe⟩
    have hCK_card : (C ∪ K).ncard = M.rank - 1 := by
      rw [ncard_union_eq hCK_dj hCfin (hB₀fin.subset (hKB₀.trans sdiff_subset)), hKcard]
      omega
    have hCK_le : (C ∪ K).ncard ≤ F.ncard :=
      ncard_le_ncard hCK_sub (M.set_finite F (M.closure_subset_ground _))
    omega

/-- **Proposition 1**: The class of finite-rank paving matroids is
closed under taking minors (`Matroid.IsPaving.minor`). -/
theorem isPaving_minor {α : Type*} {M N : Matroid α} [RankFinite M] (hP : M.IsPaving)
    (hNM : N ≤m M) : N.IsPaving :=
  hP.minor hNM

end PavingMinor

/-! ### 3. Hansen's 6-Point Configuration (Figure 1) -/

section HansenConfiguration

/-- Homogeneous coordinates `(x, y, z, 1) ∈ ℝ⁴` of the `6` points in Hansen's configuration
(Figure 1): `(0,0,0), (0,-1,0), (0,-1/2,0)` on one line and `(0,0,-1), (-1/2,0,-1), (-1,0,-1)`
on a skew line. -/
noncomputable def hansenPoints : Fin 6 → (Fin 4 → ℝ)
  | 0 => ![0, 0, 0, 1]
  | 1 => ![0, -1, 0, 1]
  | 2 => ![0, -1 / 2, 0, 1]
  | 3 => ![0, 0, -1, 1]
  | 4 => ![-1 / 2, 0, -1, 1]
  | 5 => ![-1, 0, -1, 1]

@[simp]
theorem hansenPoints_zero : hansenPoints 0 = ![0, 0, 0, 1] := by rfl
@[simp]
theorem hansenPoints_one : hansenPoints 1 = ![0, -1, 0, 1] := by rfl
@[simp]
theorem hansenPoints_two : hansenPoints 2 = ![0, -1 / 2, 0, 1] := by rfl
@[simp]
theorem hansenPoints_three : hansenPoints 3 = ![0, 0, -1, 1] := by rfl
@[simp]
theorem hansenPoints_four : hansenPoints 4 = ![-1 / 2, 0, -1, 1] := by rfl
@[simp]
theorem hansenPoints_five : hansenPoints 5 = ![-1, 0, -1, 1] := by rfl

/-- The rank-`4` real-representable matroid on `Fin 6` corresponding to Hansen's `6`-point
configuration (Figure 1). -/
noncomputable def hansenMatroid : Matroid (Fin 6) :=
  Matroid.vectorMatroid ℝ hansenPoints Set.univ

/-- Unfolded definition of `hansenMatroid`. -/
theorem hansenMatroid_def :
    hansenMatroid = Matroid.vectorMatroid ℝ hansenPoints Set.univ := by rfl

/-- Ground set of `hansenMatroid`. -/
@[simp]
theorem hansenMatroid_ground : hansenMatroid.E = Set.univ := by rfl

/-- Finiteness of `hansenMatroid`. -/
instance instFiniteHansenMatroid : hansenMatroid.Finite := ⟨Set.finite_univ⟩

private lemma hansen_indep_0135 : hansenMatroid.Indep ({0, 1, 3, 5} : Set (Fin 6)) := by
  rw [hansenMatroid_def, Matroid.vectorMatroid_indep_iff]
  refine ⟨subset_univ _, ?_⟩
  let f : Fin 4 → ({0, 1, 3, 5} : Set (Fin 6)) :=
    ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩]
  let e : Fin 4 ≃ ({0, 1, 3, 5} : Set (Fin 6)) :=
    { toFun := f
      invFun := fun x ↦
        if x.1 = 0 then 0 else if x.1 = 1 then 1 else if x.1 = 3 then 2 else 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        rcases hx with rfl | rfl | rfl | rfl <;> rfl) }
  rw [← linearIndependent_equiv e]
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  have h2 := congr_fun hc 2
  have h3 := congr_fun hc 3
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Fin.sum_univ_four, Function.comp_apply, e, f] at h0 h1 h2 h3
  norm_num [hansenPoints] at h0 h1 h2 h3
  fin_cases i <;> dsimp <;> linarith

/-- `hansenMatroid` has rank `4`. -/
theorem hansenMatroid_rank : hansenMatroid.rank = 4 := by
  have hle : hansenMatroid.rank ≤ 4 := by
    rw [hansenMatroid_def, Matroid.vectorMatroid_rank_eq_finrank]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hge : 4 ≤ hansenMatroid.rank := by
    have hcard : ({0, 1, 3, 5} : Set (Fin 6)).ncard = 4 := by
      rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide),
        ncard_insert_of_notMem (by decide), ncard_singleton]
    rw [← hcard, ← hansen_indep_0135.rk_eq_ncard]
    exact hansenMatroid.rk_le_rank _
  omega

/-- `hansenMatroid` is orientable (as it is represented over `ℝ`). -/
theorem hansenMatroid_isOrientable : hansenMatroid.IsOrientable :=
  (Matroid.IsRepresentableOver.of_vectorMatroid hansenMatroid_def).isOrientable

private lemma linearIndependent_pair_of_ne_fin4 {x y : Fin 4 → ℝ} (hx3 : x 3 = 1) (hy3 : y 3 = 1)
    (hne : x ≠ y) : LinearIndependent ℝ ![x, y] := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h3 := congr_fun hc 3
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, hx3, hy3, mul_one, Pi.zero_apply] at h3
  have hsum : ∀ k : Fin 4, c 0 * x k + c 1 * y k = 0 := fun k ↦ by
    simpa [Fin.sum_univ_two] using congr_fun hc k
  have hc0 : c 0 = 0 := by
    by_contra hnz
    apply hne
    ext k
    have hk := hsum k
    have hc1 : c 1 = -c 0 := by linarith
    rw [hc1] at hk
    have hdiff : c 0 * (x k - y k) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
  fin_cases i
  · exact hc0
  · dsimp; linarith

private lemma hansenPoints_injective : Function.Injective hansenPoints := by
  let tag : Fin 6 → ℤ × ℤ × ℤ :=
    ![(0, 0, 0), (0, -2, 0), (0, -1, 0), (0, 0, -1), (-1, 0, -1), (-2, 0, -1)]
  have htag : ∀ i : Fin 6,
      hansenPoints i 0 = ((tag i).1 : ℝ) / 2 ∧
      hansenPoints i 1 = ((tag i).2.1 : ℝ) / 2 ∧
      hansenPoints i 2 = ((tag i).2.2 : ℝ) := fun i ↦ match i with
    | 0 => by norm_num [hansenPoints, tag]
    | 1 => by norm_num [hansenPoints, tag]
    | 2 => by norm_num [hansenPoints, tag]
    | 3 => by norm_num [hansenPoints, tag]
    | 4 => by norm_num [hansenPoints, tag]
    | 5 => by norm_num [hansenPoints, tag]
  intro a b hab
  have h0 : ((tag a).1 : ℝ) / 2 = ((tag b).1 : ℝ) / 2 :=
    (htag a).1.symm.trans ((congr_fun hab 0).trans (htag b).1)
  have h1 : ((tag a).2.1 : ℝ) / 2 = ((tag b).2.1 : ℝ) / 2 :=
    (htag a).2.1.symm.trans ((congr_fun hab 1).trans (htag b).2.1)
  have h2 : ((tag a).2.2 : ℝ) = (tag b).2.2 :=
    (htag a).2.2.symm.trans ((congr_fun hab 2).trans (htag b).2.2)
  have ht : tag a = tag b :=
    Prod.ext (Int.cast_injective (by linarith : ((tag a).1 : ℝ) = (tag b).1))
      (Prod.ext (Int.cast_injective (by linarith : ((tag a).2.1 : ℝ) = (tag b).2.1))
        (Int.cast_injective h2))
  exact (by decide : Function.Injective tag) ht

/-- `hansenMatroid` is simple (all pairs of points are distinct and hence independent). -/
theorem hansenMatroid_simple : hansenMatroid.Simple := by
  rw [Matroid.simple_iff_loopless_and_forall_pair_indep]
  have ha3 : ∀ e : Fin 6, hansenPoints e 3 = 1 := fun e ↦ by
    fin_cases e <;> norm_num [hansenPoints]
  have hsing_indep : ∀ e : Fin 6, hansenMatroid.Indep ({e} : Set (Fin 6)) := fun e ↦ by
    rw [hansenMatroid_def, Matroid.vectorMatroid_indep_iff]
    refine ⟨subset_univ _, Fintype.linearIndependent_iff.mpr fun c hc ⟨x, hx⟩ ↦ ?_⟩
    have huniv : (Finset.univ : Finset ({e} : Set (Fin 6))) = {⟨e, rfl⟩} := by
      ext ⟨y, hy⟩
      simp [mem_singleton_iff.mp hy]
    have h3 := congr_fun hc 3
    simp only [Finset.sum_apply, huniv, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, ha3 e, mul_one] at h3
    obtain rfl : x = e := hx
    exact h3
  refine ⟨Matroid.loopless_iff_forall_isNonloop.mpr fun e _ ↦
    Matroid.indep_singleton.mp (hsing_indep e), fun a b _ _ ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; rw [pair_eq_singleton]; exact hsing_indep a
  · rw [hansenMatroid_def, Matroid.vectorMatroid_indep_iff]
    refine ⟨subset_univ _, ?_⟩
    let g : Fin 2 ≃ ({a, b} : Set (Fin 6)) :=
      { toFun := fun i ↦ if i = 0 then ⟨a, mem_insert _ _⟩
          else ⟨b, mem_insert_of_mem _ (mem_singleton _)⟩
        invFun := fun x ↦ if x.1 = a then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [Ne.symm hab]
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
          rcases mem_insert_iff.mp hx with rfl | hxb
          · simp
          · obtain rfl : x = b := mem_singleton_iff.mp hxb
            simp [Ne.symm hab]) }
    rw [← linearIndependent_equiv g]
    have hcomp : (fun x : ({a, b} : Set (Fin 6)) ↦ hansenPoints x.1) ∘ g =
        ![hansenPoints a, hansenPoints b] := by
      ext i k
      fin_cases i <;> simp [g]
    rw [hcomp]
    exact linearIndependent_pair_of_ne_fin4 (ha3 a) (ha3 b) (hansenPoints_injective.ne hab)

private lemma hansen_not_indep_012 : ¬ hansenMatroid.Indep ({0, 1, 2} : Set (Fin 6)) := by
  intro hind
  rw [hansenMatroid_def, Matroid.vectorMatroid_indep_iff] at hind
  have hdep := Fintype.linearIndependent_iff.mp hind.2
    (fun x ↦ if x.1 = 2 then (-2 : ℝ) else 1) (by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have huniv : (Finset.univ : Finset ({0, 1, 2} : Set (Fin 6))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          true_iff]
        fin_cases x <;> simp_all
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      fin_cases k <;> norm_num [hansenPoints]) ⟨0, by decide⟩
  norm_num at hdep

private lemma hansen_not_indep_345 : ¬ hansenMatroid.Indep ({3, 4, 5} : Set (Fin 6)) := by
  intro hind
  rw [hansenMatroid_def, Matroid.vectorMatroid_indep_iff] at hind
  have hdep := Fintype.linearIndependent_iff.mp hind.2
    (fun x ↦ if x.1 = 4 then (-2 : ℝ) else 1) (by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have huniv : (Finset.univ : Finset ({3, 4, 5} : Set (Fin 6))) =
          {⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          true_iff]
        fin_cases x <;> simp_all
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      fin_cases k <;> norm_num [hansenPoints]) ⟨3, by decide⟩
  norm_num at hdep

/-- `hansenMatroid` is not paving because `{0, 1, 2}` is a dependent `3`-element set
(`{0, 1, 2}` forms a `3`-point line in rank `4`). -/
theorem not_isPaving_hansenMatroid : ¬ hansenMatroid.IsPaving := by
  intro hP
  refine hansen_not_indep_012 (hP.indep_of_ncard_lt_rank (subset_univ _) (Set.toFinite _) ?_)
  rw [hansenMatroid_rank, ncard_insert_of_notMem (by decide),
    ncard_insert_of_notMem (by decide), ncard_singleton]
  decide

private lemma hansen_span_mid {p q m : Fin 6} {H : Set (Fin 6)} (hH : hansenMatroid.IsFlat H)
    (hpq : p ≠ q) (hpm : p ≠ m) (hqm : q ≠ m)
    (hrel : hansenPoints p + hansenPoints q = (2 : ℝ) • hansenPoints m)
    (h2 : 2 ≤ (H ∩ {p, q, m}).ncard) : ({p, q, m} : Set (Fin 6)) ⊆ H := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    (one_lt_ncard (Set.toFinite (H ∩ {p, q, m}))).mp (by omega)
  have hmem_span : ∀ z ∈ H, hansenPoints z ∈ Submodule.span ℝ (hansenPoints '' H) :=
    fun _ hz ↦ Submodule.subset_span (mem_image_of_mem _ hz)
  have hcl_mem : ∀ x, hansenPoints x ∈ Submodule.span ℝ (hansenPoints '' H) → x ∈ H := by
    intro x hx
    rw [← hH.closure, hansenMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ]
    exact ⟨mem_univ x, hx⟩
  intro x hx
  by_cases hxa : x = a
  · exact hxa ▸ ha.1
  · by_cases hxb : x = b
    · exact hxb ▸ hb.1
    · have hrest : ∀ y ∈ ({p, q, m} : Set (Fin 6)), y ≠ x → y ∈ H := fun y hy hyx ↦ by
        rcases ha.2 with ha' | ha' | ha' <;> rcases hb.2 with hb' | hb' | hb' <;>
          rcases hx with hx' | hx' | hx' <;> rcases hy with hy' | hy' | hy'
        all_goals first
          | exact absurd (ha'.trans hb'.symm) hab
          | exact absurd (hx'.trans ha'.symm) hxa
          | exact absurd (hx'.trans hb'.symm) hxb
          | exact absurd (hy'.trans hx'.symm) hyx
          | exact (ha'.trans hy'.symm) ▸ ha.1
          | exact (hb'.trans hy'.symm) ▸ hb.1
      rcases hx with hxp | hxq | hxm
      · have hq : q ∈ H := hrest q (by simp) (hxp ▸ hpq.symm)
        have hm : m ∈ H := hrest m (by simp) (hxp ▸ hpm.symm)
        have hp_eq : hansenPoints p = (2 : ℝ) • hansenPoints m - hansenPoints q := by
          rw [← hrel]; abel
        exact hxp ▸ hcl_mem p (hp_eq ▸ Submodule.sub_mem _
          (Submodule.smul_mem _ _ (hmem_span m hm)) (hmem_span q hq))
      · have hp : p ∈ H := hrest p (by simp) (hxq ▸ hpq)
        have hm : m ∈ H := hrest m (by simp) (hxq ▸ hqm.symm)
        have hq_eq : hansenPoints q = (2 : ℝ) • hansenPoints m - hansenPoints p := by
          rw [← hrel]; abel
        exact hxq ▸ hcl_mem q (hq_eq ▸ Submodule.sub_mem _
          (Submodule.smul_mem _ _ (hmem_span m hm)) (hmem_span p hp))
      · have hp : p ∈ H := hrest p (by simp) (hxm ▸ hpm)
        have hq : q ∈ H := hrest q (by simp) (hxm ▸ hqm)
        have hm_eq : hansenPoints m = (1 / 2 : ℝ) • (hansenPoints p + hansenPoints q) := by
          rw [hrel, smul_smul]; norm_num
        exact hxm ▸ hcl_mem m (hm_eq ▸ Submodule.smul_mem _ _
          (Submodule.add_mem _ (hmem_span p hp) (hmem_span q hq)))

/-- **Hansen's Counterexample (Figure 1)**: `hansenMatroid` has no independent hyperplanes. -/
theorem hansenMatroid_no_indepHyperplane (H : Set (Fin 6)) :
    ¬ IsIndepHyperplane hansenMatroid H := by
  intro hH
  have hcard : H.ncard = 3 := by
    rw [(isIndepHyperplane_iff_ncard_eq_rank_sub_one hH.isHyperplane).mp hH, hansenMatroid_rank]
  have hunion : H = (H ∩ {0, 1, 2}) ∪ (H ∩ {3, 4, 5}) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    fin_cases x <;> tauto
  have hsum : (H ∩ {0, 1, 2}).ncard + (H ∩ {3, 4, 5}).ncard = 3 := by
    have hdj : Disjoint (H ∩ {0, 1, 2}) (H ∩ {3, 4, 5}) :=
      disjoint_left.mpr fun x h1 h2 ↦ by
        rcases h1.2 with rfl | rfl | rfl <;> rcases h2.2 with h | h | h <;> cases h
    rw [← ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _), ← hunion, hcard]
  rcases le_or_gt 2 (H ∩ {0, 1, 2}).ncard with h12 | h34
  · have hrel : hansenPoints 0 + hansenPoints 1 = (2 : ℝ) • hansenPoints 2 := by
      ext k; fin_cases k <;> norm_num [hansenPoints]
    exact hansen_not_indep_012 (hH.indep.subset
      (hansen_span_mid hH.isHyperplane.isFlat (by decide) (by decide) (by decide) hrel h12))
  · have h34' : 2 ≤ (H ∩ {3, 5, 4}).ncard := by
      rw [show ({3, 5, 4} : Set (Fin 6)) = {3, 4, 5} by ext x; simp; tauto]
      omega
    have hrel : hansenPoints 3 + hansenPoints 5 = (2 : ℝ) • hansenPoints 4 := by
      ext k; fin_cases k <;> norm_num [hansenPoints]
    have hsub354 :=
      hansen_span_mid hH.isHyperplane.isFlat (by decide) (by decide) (by decide) hrel h34'
    have hsub : ({3, 4, 5} : Set (Fin 6)) ⊆ H := fun x hx ↦
      hsub354 (by rcases hx with rfl | rfl | rfl <;> simp)
    exact hansen_not_indep_345 (hH.indep.subset hsub)

/-- **Hansen's Simple Hyperplane Remark**: Although `hansenMatroid` has no independent hyperplanes,
it possesses simple hyperplanes (for instance `{0, 1, 2, 3}`, whose removal of `3` leaves the
`3`-point line `{0, 1, 2}`). -/
theorem hansenMatroid_exists_simpleHyperplane :
    ∃ H : Set (Fin 6), IsSimpleHyperplane hansenMatroid H := by
  let H : Set (Fin 6) := {0, 1, 2, 3}
  have h013 : hansenMatroid.Indep ({0, 1, 3} : Set (Fin 6)) :=
    hansen_indep_0135.subset fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp
  have hcard013 : ({0, 1, 3} : Set (Fin 6)).ncard = 3 := by
    rw [ncard_insert_of_notMem (by decide), ncard_insert_of_notMem (by decide), ncard_singleton]
  have hflatH : hansenMatroid.IsFlat H := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_) (hansenMatroid.subset_closure H (subset_univ H))
    rw [hansenMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ] at hx
    rcases hx with ⟨_, hspan⟩
    have hx0 : hansenPoints x 0 = 0 := by
      have hzero : ∀ y ∈ hansenPoints '' H, y 0 = 0 := by
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl <;> norm_num [hansenPoints]
      refine Submodule.span_induction (p := fun v _ ↦ v 0 = 0) hzero rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hspan
    fin_cases x <;> simp_all [H, hansenPoints]
  have hflatL : hansenMatroid.IsFlat (H \ {3}) := by
    have hdiff_eq : H \ {3} = ({0, 1, 2} : Set (Fin 6)) := by
      ext x; fin_cases x <;> simp [H]
    rw [hdiff_eq, Matroid.isFlat_iff_closure_eq]
    refine Subset.antisymm (fun x hx ↦ ?_) (hansenMatroid.subset_closure _ (subset_univ _))
    rw [hansenMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ] at hx
    rcases hx with ⟨_, hspan⟩
    have hx2 : hansenPoints x 2 = 0 := by
      have hzero : ∀ y ∈ hansenPoints '' ({0, 1, 2} : Set (Fin 6)), y 2 = 0 := by
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with rfl | rfl | rfl <;> norm_num [hansenPoints]
      refine Submodule.span_induction (p := fun v _ ↦ v 2 = 0) hzero rfl
        (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hspan
    fin_cases x <;> simp_all [hansenPoints]
  have hrkH : hansenMatroid.rk H + 1 = hansenMatroid.rank := by
    have hge : 3 ≤ hansenMatroid.rk H := by
      rw [← hcard013, ← h013.rk_eq_ncard]
      exact hansenMatroid.rk_mono fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp [H]
    have hnot5 : (5 : Fin 6) ∉ hansenMatroid.closure H := by
      rw [hflatH.closure]
      decide
    have hlt : hansenMatroid.rk H < hansenMatroid.rank := by
      have hle := hansenMatroid.rk_le_rank H
      refine lt_of_le_of_ne hle fun heq ↦ hnot5 ?_
      have hrk5 : hansenMatroid.rk (insert 5 H) = hansenMatroid.rk H := by
        have hle5 := hansenMatroid.rk_le_rank (insert 5 H)
        have hge5 := hansenMatroid.rk_mono (subset_insert 5 H)
        omega
      exact (hansenMatroid.mem_closure_iff_rk_insert_eq (hansenMatroid.isRkFinite_set H)
        (mem_univ 5)).mpr hrk5
    rw [hansenMatroid_rank] at hlt ⊢
    omega
  exact ⟨H, Matroid.isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hflatH, hrkH⟩, 3, by simp [H], hflatL⟩

end HansenConfiguration

end Papers.arxiv_2101_12290
