module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Leuchtner, Carlos M. Nicolas, Andrew
   Suk, "A note on visible islands", arXiv:2109.00022 (v3), https://arxiv.org/abs/2109.00022.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.HortonSet.Basic
public import PaperLib.Geometry.Euclidean.PointVisibility.Planar

import Mathlib.Analysis.Convex.Between
import Mathlib.Tactic.Linarith

/-!
# Visible Islands and Visible-Island Ramsey Bounds

This module formalizes the visible-island definitions, structural obstructions, Problem 1
(``), and base-case Ramsey bounds from Sophie Leuchtner, Carlos M. Nicolás, and
Andrew Suk, *A note on visible islands* (`arXiv:2109.00022v3`), proved under standard Lean axioms
on `EuclideanSpace ℝ (Fin 2)` and `EuclideanGeometry` visibility carriers.

## Main declarations

* `Papers.arxiv_2109_00022.IsVisibleIslandIn`: visible islands (`IsPairwiseVisibleIn P S ∧
  IsIslandIn P S`), with intrinsic characterization, lifting along intermediate islands
  (`IsVisibleIslandIn.of_isIslandIn`), implication `isVisibleIslandIn_of_isKHoleIn` that every
  `k`-hole is a visible island, sub-island extraction, and collinear-triplet convex-hull
  obstructions.
* `Papers.arxiv_2109_00022.HasVisibleIslandRamseyBound`: existence of the visible-island Ramsey
  threshold `n(k, ℓ)` (``), equivalence between exact-cardinality (`P.card = n`) and
  lower-bound (`n ≤ P.card`) formulations, implication to
  `EuclideanGeometry.BigLineBigCliqueConjectureAt`, and antimonotonicity in `k` and `ℓ`.
* `Papers.arxiv_2109_00022.hasCollinearSubset_or_visibleIsland_of_ell_le_three`,
  `Papers.arxiv_2109_00022.hasVisibleIslandRamseyBound_of_ell_le_three`,
  `Papers.arxiv_2109_00022.exists_card_eq_pred_no_three_collinear_no_visibleIsland`,
  `Papers.arxiv_2109_00022.hasVisibleIslandRamseyBound_of_k_le_three`: sharp `n(k, ℓ) = k`
  theorem for `ℓ ≤ 3` (with `k - 1` sharpness witness at `ℓ = 3`) and existence of `n(k, ℓ)` for
  `k ≤ 3`.

## Source correspondence

* Abstract & Section 1 (`main.tex`, lines 79–102,
  ``): `IsVisibleIslandIn`, `isVisibleIslandIn_of_isKHoleIn`,
  `HasVisibleIslandRamseyBound`, `hasCollinearSubset_or_visibleIsland_of_ell_le_three`,
  `hasVisibleIslandRamseyBound_of_ell_le_three`,
  `exists_card_eq_pred_no_three_collinear_no_visibleIsland`,
  `hasVisibleIslandRamseyBound_of_k_le_three`.
* Section 2 (`main.tex`, lines 138–142):
  `IsVisibleIslandIn.not_triple_subset_convexHull`,
  `IsVisibleIslandIn.not_triple_subset_convexHull_of_mem_openSegment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_00022

open EuclideanGeometry

/-! ### Visible islands in finite point sets -/

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `S` of a finite point set `P` is a *visible island* in `P` if `S` is pairwise visible
in `P` and `S` is an island in `P` (`\mathrm{conv}(S) \cap P = S`). -/
def IsVisibleIslandIn (P S : Finset E) : Prop :=
  IsPairwiseVisibleIn P S ∧ IsIslandIn P S

theorem isVisibleIslandIn_def (P S : Finset E) :
    IsVisibleIslandIn P S ↔ IsPairwiseVisibleIn P S ∧ IsIslandIn P S := by
  rfl

@[grind =]
theorem isVisibleIslandIn_iff {P S : Finset E} :
    IsVisibleIslandIn P S ↔ IsPairwiseVisibleIn P S ∧ IsIslandIn P S := by
  rfl

/-- Pairwise-visibility projection of `IsVisibleIslandIn`. -/
theorem IsVisibleIslandIn.isPairwiseVisibleIn {P S : Finset E} (h : IsVisibleIslandIn P S) :
    IsPairwiseVisibleIn P S := by
  exact h.1

/-- Island projection of `IsVisibleIslandIn`. -/
theorem IsVisibleIslandIn.isIslandIn {P S : Finset E} (h : IsVisibleIslandIn P S) :
    IsIslandIn P S := by
  exact h.2

/-- Ambient-subset projection of `IsVisibleIslandIn`. -/
theorem IsVisibleIslandIn.subset_ambient {P S : Finset E} (h : IsVisibleIslandIn P S) : S ⊆ P :=
  h.2.subset_ambient

/-- Every visible island `S` in `P` is pairwise visible in itself. -/
theorem IsVisibleIslandIn.isPairwiseVisibleIn_self {P S : Finset E} (h : IsVisibleIslandIn P S) :
    IsPairwiseVisibleIn S S :=
  h.isPairwiseVisibleIn.mono_ambient (Finset.Subset.refl S) h.subset_ambient

/-- Intrinsic characterization: `S` is a visible island in `P` if and only if `S` is an island in
`P` and `S` is pairwise visible in itself. -/
theorem isVisibleIslandIn_iff_isIslandIn_and_self {P S : Finset E} :
    IsVisibleIslandIn P S ↔ IsIslandIn P S ∧ IsPairwiseVisibleIn S S :=
  ⟨fun h ↦ ⟨h.isIslandIn, h.isPairwiseVisibleIn_self⟩,
   fun ⟨hisl, hvis⟩ ↦ ⟨hisl.isPairwiseVisibleIn_of_isPairwiseVisibleIn hvis, hisl⟩⟩

/-- Lifting visible islands along an intermediate island: if `Q` is an island in `P` and `S` is a
visible island in `Q`, then `S` is a visible island in `P`. -/
theorem IsVisibleIslandIn.of_isIslandIn {P Q S : Finset E}
    (hQS : IsVisibleIslandIn Q S) (hPQ : IsIslandIn P Q) : IsVisibleIslandIn P S :=
  ⟨hPQ.isPairwiseVisibleIn_of_isPairwiseVisibleIn hQS.isPairwiseVisibleIn,
    hPQ.trans hQS.isIslandIn⟩

@[simp]
theorem isVisibleIslandIn_empty (P : Finset E) : IsVisibleIslandIn P ∅ :=
  ⟨isPairwiseVisibleIn_empty P, isIslandIn_empty P⟩

@[simp]
theorem isVisibleIslandIn_singleton {P : Finset E} {p : E} :
    IsVisibleIslandIn P {p} ↔ p ∈ P := by
  simp [IsVisibleIslandIn]

/-- Two points `{p, q}` form a visible island in `P` if and only if `AreVisibleIn P p q`. -/
theorem isVisibleIslandIn_pair_iff {P : Finset E} [DecidableEq E] {p q : E} :
    IsVisibleIslandIn P {p, q} ↔ AreVisibleIn P p q := by
  rw [isVisibleIslandIn_iff]
  constructor
  · exact fun h ↦ isPairwiseVisibleIn_pair_iff.mp h.1
  · intro h
    refine ⟨isPairwiseVisibleIn_pair_iff.mpr h, isIslandIn_iff.mpr ?_⟩
    refine ⟨Finset.insert_subset_iff.mpr ⟨h.left_mem, Finset.singleton_subset_iff.mpr h.right_mem⟩,
      ?_⟩
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]
    exact (areVisibleIn_iff_segment_inter_eq.mp h).2.2

/-- Every `k`-hole `Q` in `P` is a visible island in `P`. -/
theorem isVisibleIslandIn_of_isKHoleIn {k : ℕ} {P Q : Finset E} (h : IsKHoleIn k P Q) :
    IsVisibleIslandIn P Q :=
  ⟨h.isPairwiseVisibleIn, h.isIslandIn⟩

/-- Collinear-triplet convex-hull obstruction: if `{q, u, v}` are three pairwise distinct collinear
points in `P` and `S` is a visible island in `P`, then `{q, u, v}` is not contained in
`convexHull ℝ ↑S`. -/
theorem IsVisibleIslandIn.not_triple_subset_convexHull {P S : Finset E}
    (hS : IsVisibleIslandIn P S) {q u v : E}
    (hqP : q ∈ P) (huP : u ∈ P) (hvP : v ∈ P)
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v)
    (hcol : Collinear ℝ ({q, u, v} : Set E)) :
    ¬ ({q, u, v} : Set E) ⊆ convexHull ℝ (S : Set E) := by
  intro hconv
  refine hS.isPairwiseVisibleIn.not_collinear_triple_subset hqP huP hvP hqu hqv huv hcol ?_
  intro x hx
  have hxconv : x ∈ convexHull ℝ (S : Set E) := hconv hx
  rcases hx with rfl | rfl | rfl
  · exact hS.isIslandIn.mem_of_mem_convexHull hqP hxconv
  · exact hS.isIslandIn.mem_of_mem_convexHull huP hxconv
  · exact hS.isIslandIn.mem_of_mem_convexHull hvP hxconv

/-- Open-segment variant of `IsVisibleIslandIn.not_triple_subset_convexHull`: if `q, u, v ∈ P` with
`q ≠ v` and `u ∈ openSegment ℝ q v`, then `{q, u, v}` is not contained in `convexHull ℝ ↑S` for any
visible island `S` in `P`. -/
theorem IsVisibleIslandIn.not_triple_subset_convexHull_of_mem_openSegment {P S : Finset E}
    (hS : IsVisibleIslandIn P S) {q u v : E}
    (hqP : q ∈ P) (huP : u ∈ P) (hvP : v ∈ P) (hqv : q ≠ v)
    (hu : u ∈ openSegment ℝ q v) :
    ¬ ({q, u, v} : Set E) ⊆ convexHull ℝ (S : Set E) := by
  intro hconv
  refine hS.isPairwiseVisibleIn.not_triple_subset_of_mem_openSegment huP hqv hu ?_
  intro x hx
  have hxconv : x ∈ convexHull ℝ (S : Set E) := hconv hx
  rcases hx with rfl | rfl | rfl
  · exact hS.isIslandIn.mem_of_mem_convexHull hqP hxconv
  · exact hS.isIslandIn.mem_of_mem_convexHull huP hxconv
  · exact hS.isIslandIn.mem_of_mem_convexHull hvP hxconv

end General

/-! ### Planar sub-island extraction and visible-island Ramsey bounds -/

/-- Every planar visible island `S` in `P` contains a visible island `S' ⊆ S` in `P` of every
cardinality `m ≤ S.card`. -/
theorem IsVisibleIslandIn.exists_subset_card_eq
    {P S : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsVisibleIslandIn P S) {m : ℕ}
    (hm : m ≤ S.card) :
    ∃ S' ⊆ S, S'.card = m ∧ IsVisibleIslandIn P S' := by
  obtain ⟨S', hcard, hisl⟩ := exists_isIslandIn_card_eq hm
  exact ⟨S', hisl.subset_ambient, hcard,
    h.isPairwiseVisibleIn.subset hisl.subset_ambient, h.isIslandIn.trans hisl⟩

/-- Existence of the visible-island Ramsey threshold `n(k, ℓ)` (``): there exists an
integer `n` such that every `n`-element planar point set `P` contains either `ℓ` collinear points
or a visible island of size `k`. -/
def HasVisibleIslandRamseyBound (k ℓ : ℕ) : Prop :=
  ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
    HasCollinearSubset ℓ P ∨
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S

theorem hasVisibleIslandRamseyBound_def (k ℓ : ℕ) :
    HasVisibleIslandRamseyBound k ℓ ↔
      ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        HasCollinearSubset ℓ P ∨
          ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  rfl

@[simp, grind =]
theorem hasVisibleIslandRamseyBound_iff {k ℓ : ℕ} :
    HasVisibleIslandRamseyBound k ℓ ↔
      ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
        HasCollinearSubset ℓ P ∨
          ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  rfl

/-- Equivalence between exact-size (`P.card = n`) and lower-bound (`n ≤ P.card`) formulations of
`HasVisibleIslandRamseyBound`. -/
theorem hasVisibleIslandRamseyBound_iff_forall_le_card {k ℓ : ℕ} :
    HasVisibleIslandRamseyBound k ℓ ↔
      ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ P.card →
        HasCollinearSubset ℓ P ∨
          ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  rw [hasVisibleIslandRamseyBound_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun P hcard ↦ ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, fun P hcard ↦ hn P hcard.ge⟩⟩
  obtain ⟨Q, hQcard, hPQ⟩ := exists_isIslandIn_card_eq hcard
  rcases hn Q hQcard with hcol | ⟨S, hScard, hvis⟩
  · exact Or.inl (hcol.mono hPQ.subset_ambient)
  · exact Or.inr ⟨S, hScard, hvis.of_isIslandIn hPQ⟩

/-- Every visible-island Ramsey bound implies `BigLineBigCliqueConjectureAt k ℓ`. -/
theorem HasVisibleIslandRamseyBound.bigLineBigCliqueConjectureAt {k ℓ : ℕ}
    (h : HasVisibleIslandRamseyBound k ℓ) : BigLineBigCliqueConjectureAt k ℓ := by
  obtain ⟨n, hn⟩ := hasVisibleIslandRamseyBound_iff_forall_le_card.mp h
  refine bigLineBigCliqueConjectureAt_iff.mpr ⟨n, fun P hcard ↦ ?_⟩
  rcases hn P hcard with hcol | ⟨S, hScard, hvis⟩
  · exact Or.inl hcol
  · exact Or.inr ⟨S, hvis.subset_ambient, hScard, hvis.isPairwiseVisibleIn⟩

/-- Antimonotonicity of `HasVisibleIslandRamseyBound` in `k`. -/
theorem HasVisibleIslandRamseyBound.anti_left {k₁ k₂ ℓ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasVisibleIslandRamseyBound k₂ ℓ) : HasVisibleIslandRamseyBound k₁ ℓ := by
  rw [hasVisibleIslandRamseyBound_iff] at h ⊢
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun P hcard ↦ ?_⟩
  rcases hn P hcard with hcol | ⟨S, hScard, hvis⟩
  · exact Or.inl hcol
  · obtain ⟨S', _, hS'card, hS'vis⟩ := hvis.exists_subset_card_eq (hScard ▸ hk)
    exact Or.inr ⟨S', hS'card, hS'vis⟩

/-- Antimonotonicity of `HasVisibleIslandRamseyBound` in `ℓ`. -/
theorem HasVisibleIslandRamseyBound.anti_right {k ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    (h : HasVisibleIslandRamseyBound k ℓ₂) : HasVisibleIslandRamseyBound k ℓ₁ := by
  rw [hasVisibleIslandRamseyBound_iff] at h ⊢
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun P hcard ↦ ?_⟩
  rcases hn P hcard with hcol | hvis
  · exact Or.inl (hcol.anti_left hℓ)
  · exact Or.inr hvis

/-- Sharp `n(k, ℓ) = k` theorem for `ℓ ≤ 3`: every finite planar point set `P` of size at least `k`
contains either `ℓ` collinear points or a visible island of size `k`. -/
theorem hasCollinearSubset_or_visibleIsland_of_ell_le_three {k ℓ : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ≤ 3) (hcard : k ≤ P.card) :
    HasCollinearSubset ℓ P ∨
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  by_cases hℓ2 : ℓ ≤ 2
  · by_cases hℓP : ℓ ≤ P.card
    · exact Or.inl (hasCollinearSubset_of_le_two hℓ2 hℓP)
    · have hno3 : ¬ HasCollinearSubset 3 P := by
        rw [hasCollinearSubset_iff]
        rintro ⟨L, hLP, hLcard, _⟩
        have hle := Finset.card_le_card hLP
        omega
      obtain ⟨S, hScard, hisl⟩ := exists_isIslandIn_card_eq hcard
      exact Or.inr ⟨S, hScard,
        (isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three hno3).subset hisl.subset_ambient,
        hisl⟩
  · have hℓ3 : ℓ = 3 := by omega
    subst hℓ3
    by_cases hcol : HasCollinearSubset 3 P
    · exact Or.inl hcol
    · obtain ⟨S, hScard, hisl⟩ := exists_isIslandIn_card_eq hcard
      exact Or.inr ⟨S, hScard,
        (isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three hcol).subset hisl.subset_ambient,
        hisl⟩

/-- Sharp `n(k, 3) = k` specialization: every planar point set `P` with `k ≤ P.card` contains
either `3` collinear points or a visible island of size `k`. -/
theorem hasCollinearSubset_three_or_visibleIsland {k : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hcard : k ≤ P.card) :
    HasCollinearSubset 3 P ∨
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S :=
  hasCollinearSubset_or_visibleIsland_of_ell_le_three (le_refl 3) hcard

/-- Existence of `n(k, ℓ)` (witnessed by `n = k`) for all `ℓ ≤ 3` and `k : ℕ`. -/
theorem hasVisibleIslandRamseyBound_of_ell_le_three {k ℓ : ℕ} (hℓ : ℓ ≤ 3) :
    HasVisibleIslandRamseyBound k ℓ :=
  hasVisibleIslandRamseyBound_iff.mpr
    ⟨k, fun _ hcard ↦ hasCollinearSubset_or_visibleIsland_of_ell_le_three hℓ hcard.ge⟩

/-- Sharpness of `n(k, 3) = k`: for every `k ≥ 1`, there exists a `(k - 1)`-element planar point
set containing neither `3` collinear points nor a visible island of size `k`. -/
theorem exists_card_eq_pred_no_three_collinear_no_visibleIsland {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = k - 1 ∧ ¬ HasCollinearSubset 3 P ∧
        ¬ ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = k ∧ IsVisibleIslandIn P S := by
  have hle : k - 1 ≤ (hortonSet k).card := by
    rw [hortonSet_card]
    have hpow : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  obtain ⟨P, hPcard, hPisl⟩ := exists_isIslandIn_card_eq hle
  refine ⟨P, hPcard, fun hcol ↦ hortonSet_not_hasCollinearSubset_three k
    (hcol.mono hPisl.subset_ambient), ?_⟩
  rintro ⟨S, hScard, hvis⟩
  have hleS : S.card ≤ P.card := Finset.card_le_card hvis.subset_ambient
  omega

/-- Existence of `n(k, ℓ)` for all `k ≤ 3` and `ℓ : ℕ`. -/
theorem hasVisibleIslandRamseyBound_of_k_le_three {k ℓ : ℕ} (hk : k ≤ 3) :
    HasVisibleIslandRamseyBound k ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | _
  · refine hasVisibleIslandRamseyBound_iff.mpr
      ⟨0, fun P _ ↦ Or.inl (hasCollinearSubset_iff.mpr
        ⟨∅, Finset.empty_subset P, Finset.card_empty, ?_⟩)⟩
    rw [Finset.coe_empty]
    exact collinear_empty ℝ (V := EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  rw [hasVisibleIslandRamseyBound_iff_forall_le_card]
  refine ⟨max k ℓ, fun P hcard ↦ ?_⟩
  have hkP : k ≤ P.card := (le_max_left k ℓ).trans hcard
  have hℓP : ℓ ≤ P.card := (le_max_right k ℓ).trans hcard
  by_cases hcol_all : Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨L, hLP, hLcard⟩ := Finset.exists_subset_card_eq hℓP
    exact Or.inl (hasCollinearSubset_iff.mpr
      ⟨L, hLP, hLcard, hcol_all.subset (Finset.coe_subset.mpr hLP)⟩)
  · by_cases hk1 : k ≤ 1
    · obtain ⟨S, hScard, hisl⟩ := exists_isIslandIn_card_eq hkP
      exact Or.inr ⟨S, hScard,
        isPairwiseVisibleIn_of_card_le_one hisl.subset_ambient (hScard ▸ hk1), hisl⟩
    · obtain ⟨Q, hQ⟩ := exists_isKHoleIn_three_of_not_collinear hcol_all
      obtain ⟨S, _, hScard, hSvis⟩ :=
        (isVisibleIslandIn_of_isKHoleIn hQ).exists_subset_card_eq (hQ.card_eq ▸ hk)
      exact Or.inr ⟨S, hScard, hSvis⟩

end Papers.arxiv_2109_00022
