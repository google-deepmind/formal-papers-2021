module

public import Papers.arxiv_2109_09372.HexCarbonNanosheet

/-!
# Degree Counts, Layer Matching, and Independent Transversal on Hexagonal Carbon Nanosheets

This module develops the degree, edge-count, matching, and independent-transversal structure of the
`r`-layer hexagonal carbon nanosheet `hexCarbonNanosheet r` for Section 5 of:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

Building on `Papers.arxiv_2109_09372.HexCarbonNanosheet`, we formalize:

1. **Vertex degrees, boundary count, and edge count**:
   for `1 ≤ r`, `degree x = 2 ↔ hexLayer x = 2 * r - 2` (`degree_hexCarbonNanosheet_eq_two_iff`),
   every vertex has degree `2` or `3` (`degree_hexCarbonNanosheet_eq_two_or_three`),
   there are `6 * r` degree-`2` boundary vertices (`card_hexCarbonNanosheet_deg_two`), and
   `hexCarbonNanosheet r` has `9 * r ^ 2 - 3 * r` edges (`card_edgeFinset_hexCarbonNanosheet`).
2. **Canonical layer matching `M` (`hexCarbonMatching r`)**:
   the matching
   `M = {xy ∈ E(G) : d(x, C) = 2k and d(y, C) = 2k + 1, k ∈ {0, ..., r - 1}}`
   (`mem_hexCarbonMatching_iff`, `mem_hexCarbonMatching_dist_iff`), proof that `M` is a matching
   (`isMatchingSet_hexCarbonMatching`), matched-vertex characterization
   `x ∈ edgeMatchingVerts (hexCarbonMatching r) ↔ hexLayer x < 2 * r - 2`
   (`mem_edgeMatchingVerts_hexCarbonMatching_iff`), the exact silicon degree invariant
   `degree x + matchingLeafCount (hexCarbonMatching r) x = 4`
   (`degree_add_matchingLeafCount_hexCarbonMatching`), and exact cardinality
   `(hexCarbonMatching r).card = 3 * (r ^ 2 - r)` (`card_hexCarbonMatching`).
3. **Odd-layer independent transversal `M'` (`hexCarbonIndepTransversal r`)**:
   the set `{x ∈ V(G) : Odd (hexLayer x)}` of odd-layer vertices is contained in
   `edgeMatchingVerts (hexCarbonMatching r)` (`hexCarbonIndepTransversal_subset`), is independent in
   `hexCarbonNanosheet r` (`isIndepSet_hexCarbonIndepTransversal`), and meets every edge of
   `hexCarbonMatching r` in a unique endpoint (`forall_inter_card_eq_one_hexCarbonMatching`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `degree_hexCarbonNanosheet_eq_two_iff`, `degree_hexCarbonNanosheet_eq_two_or_three`,
  `card_hexCarbonNanosheet_deg_two`, `card_edgeFinset_hexCarbonNanosheet`.
* `hexCarbonMatching`, `hexCarbonMatching_def`, `mem_hexCarbonMatching_iff`,
  `mem_hexCarbonMatching_dist_iff`, `isMatchingSet_hexCarbonMatching`,
  `mem_edgeMatchingVerts_hexCarbonMatching_iff`, `matchingLeafCount_hexCarbonMatching`,
  `degree_add_matchingLeafCount_hexCarbonMatching`, `card_hexCarbonMatching`.
* `hexCarbonIndepTransversal`, `hexCarbonIndepTransversal_def`, `mem_hexCarbonIndepTransversal_iff`,
  `hexCarbonIndepTransversal_subset`, `isIndepSet_hexCarbonIndepTransversal`,
  `forall_inter_card_eq_one_hexCarbonMatching`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 5, lines 329–341):

* Degree and edge structure of the `r`-layer hexagonal carbon nanosheet (lines 308–341):
  `degree_hexCarbonNanosheet_eq_two_iff`, `degree_hexCarbonNanosheet_eq_two_or_three`,
  `card_hexCarbonNanosheet_deg_two`, `card_edgeFinset_hexCarbonNanosheet`.
* Layer matching `M` and cardinality `|M| = 3(r² - r)` (lines 336 and 341):
  `hexCarbonMatching`, `mem_hexCarbonMatching_iff`, `mem_hexCarbonMatching_dist_iff`,
  `isMatchingSet_hexCarbonMatching`, `mem_edgeMatchingVerts_hexCarbonMatching_iff`,
  `matchingLeafCount_hexCarbonMatching`, `degree_add_matchingLeafCount_hexCarbonMatching`,
  `card_hexCarbonMatching`.
* Odd-layer independent transversal `M' = {x ∈ V(M) : d(x, C) odd}` (line 337):
  `hexCarbonIndepTransversal`, `hexCarbonIndepTransversal_subset`,
  `isIndepSet_hexCarbonIndepTransversal`, `forall_inter_card_eq_one_hexCarbonMatching`.
-/

public section

namespace Papers.arxiv_2109_09372

open SimpleGraph

/-! ### 1. Degree Characterization, Boundary Count, and Edge Count -/

section DegreeAndEdges

/-- For `1 ≤ r`, a vertex `x : HexCarbonVertex r` has degree `2` in `hexCarbonNanosheet r` if and
only if it lies on the boundary layer `hexLayer x = 2 * r - 2`. -/
theorem degree_hexCarbonNanosheet_eq_two_iff {r : ℕ} (hr : 1 ≤ r) (x : HexCarbonVertex r) :
    (hexCarbonNanosheet r).degree x = 2 ↔ hexLayer x = 2 * r - 2 := by
  rw [degree_hexCarbonNanosheet_eq_ite hr x]
  split_ifs with h <;> simp [h]

/-- For `1 ≤ r`, every vertex of `hexCarbonNanosheet r` has degree `2` or `3`. -/
theorem degree_hexCarbonNanosheet_eq_two_or_three {r : ℕ} (hr : 1 ≤ r)
    (x : HexCarbonVertex r) :
    (hexCarbonNanosheet r).degree x = 2 ∨ (hexCarbonNanosheet r).degree x = 3 := by
  rw [degree_hexCarbonNanosheet_eq_ite hr x]
  split_ifs <;> simp

/-- For `1 ≤ r`, `hexCarbonNanosheet r` has exactly `6 * r` boundary vertices of degree `2`. -/
theorem card_hexCarbonNanosheet_deg_two {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter fun x : HexCarbonVertex r ↦
        (hexCarbonNanosheet r).degree x = 2).card = 6 * r := by
  have hfilt : (Finset.univ.filter fun x : HexCarbonVertex r ↦
      (hexCarbonNanosheet r).degree x = 2) =
      Finset.univ.filter fun x : HexCarbonVertex r ↦ hexLayer x = 2 * r - 2 := by
    ext x
    simp [degree_hexCarbonNanosheet_eq_two_iff hr x]
  rw [hfilt, ← Fintype.card_coe]
  have hcard : Fintype.card (Finset.univ.filter fun x : HexCarbonVertex r ↦
      hexLayer x = 2 * r - 2) =
      Fintype.card {x : HexCarbonVertex r // hexLayer x = 2 * r - 2} :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_congr (hexBoundaryEquiv r hr)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- For `1 ≤ r`, the `r`-layer hexagonal carbon nanosheet has `9 * r ^ 2 - 3 * r` edges. -/
theorem card_edgeFinset_hexCarbonNanosheet {r : ℕ} (hr : 1 ≤ r) :
    (hexCarbonNanosheet r).edgeFinset.card = 9 * r ^ 2 - 3 * r := by
  have hhand := (hexCarbonNanosheet r).sum_degrees_eq_twice_card_edges
  let deg2 := Finset.univ.filter fun x : HexCarbonVertex r ↦ (hexCarbonNanosheet r).degree x = 2
  let deg3 := Finset.univ.filter fun x : HexCarbonVertex r ↦
    ¬ ((hexCarbonNanosheet r).degree x = 2)
  have hsplit : ∑ x : HexCarbonVertex r, (hexCarbonNanosheet r).degree x =
      ∑ x ∈ deg2, (hexCarbonNanosheet r).degree x +
        ∑ x ∈ deg3, (hexCarbonNanosheet r).degree x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : HexCarbonVertex r ↦ (hexCarbonNanosheet r).degree x = 2)]
  have hsum2 : ∑ x ∈ deg2, (hexCarbonNanosheet r).degree x = 2 * deg2.card := by
    calc ∑ x ∈ deg2, (hexCarbonNanosheet r).degree x
        = ∑ _x ∈ deg2, 2 := Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
      _ = 2 * deg2.card := by simp [mul_comm]
  have hsum3 : ∑ x ∈ deg3, (hexCarbonNanosheet r).degree x = 3 * deg3.card := by
    calc ∑ x ∈ deg3, (hexCarbonNanosheet r).degree x
        = ∑ _x ∈ deg3, 3 := Finset.sum_congr rfl fun x hx ↦ by
          have hne := (Finset.mem_filter.mp hx).2
          exact (degree_hexCarbonNanosheet_eq_two_or_three hr x).resolve_left hne
      _ = 3 * deg3.card := by simp [mul_comm]
  have hcard_split : deg2.card + deg3.card = 6 * r ^ 2 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_hexCarbonVertex]
  have hdeg2 : deg2.card = 6 * r := card_hexCarbonNanosheet_deg_two hr
  have hr2 : r ≤ r ^ 2 := by nlinarith
  omega

end DegreeAndEdges

/-! ### 2. Canonical Layer Matching `hexCarbonMatching` -/

section LayerMatching

/-- Canonical matching `M = {xy ∈ E(G) : d(x, C) = 2k and d(y, C) = 2k + 1}` on the `r`-layer
hexagonal carbon nanosheet `hexCarbonNanosheet r` (expressed via `hexLayer`, which equals
`hexDistToCenter r` for `1 ≤ r`). -/
@[expose] def hexCarbonMatching (r : ℕ) : Finset (Sym2 (HexCarbonVertex r)) :=
  (hexCarbonNanosheet r).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun x y ↦
      ((hexLayer x % 2 == 0) && (hexLayer y == hexLayer x + 1)) ||
        ((hexLayer y % 2 == 0) && (hexLayer x == hexLayer y + 1)),
      fun x y ↦ by dsimp only; rw [Bool.or_comm]⟩ e = true

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexCarbonMatching`. -/
theorem hexCarbonMatching_def (r : ℕ) :
    hexCarbonMatching r = (hexCarbonNanosheet r).edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun x y ↦
        ((hexLayer x % 2 == 0) && (hexLayer y == hexLayer x + 1)) ||
          ((hexLayer y % 2 == 0) && (hexLayer x == hexLayer y + 1)),
        fun x y ↦ by dsimp only; rw [Bool.or_comm]⟩ e = true := rfl

/-- Membership characterization for edges `s(x, y)` in `hexCarbonMatching r`. -/
@[simp, grind =] theorem mem_hexCarbonMatching_iff {r : ℕ} {x y : HexCarbonVertex r} :
    s(x, y) ∈ hexCarbonMatching r ↔ (hexCarbonNanosheet r).Adj x y ∧
      ((Even (hexLayer x) ∧ hexLayer y = hexLayer x + 1) ∨
        (Even (hexLayer y) ∧ hexLayer x = hexLayer y + 1)) := by
  simp [hexCarbonMatching, Nat.even_iff]

/-- Distance-based characterization of `hexCarbonMatching r` for `1 ≤ r`, matching the paper's
definition `{xy ∈ E(G) : d(x, C) = 2k and d(y, C) = 2k + 1, k ∈ {0, ..., r - 1}}`. -/
theorem mem_hexCarbonMatching_dist_iff {r : ℕ} (hr : 1 ≤ r) {x y : HexCarbonVertex r} :
    s(x, y) ∈ hexCarbonMatching r ↔ (hexCarbonNanosheet r).Adj x y ∧
      ∃ k : ℕ, k < r ∧
        ((hexDistToCenter r x = 2 * k ∧ hexDistToCenter r y = 2 * k + 1) ∨
          (hexDistToCenter r y = 2 * k ∧ hexDistToCenter r x = 2 * k + 1)) := by
  rw [mem_hexCarbonMatching_iff, hexDistToCenter_eq_hexLayer hr x,
    hexDistToCenter_eq_hexLayer hr y]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨⟨k, hk⟩, hy⟩ | ⟨⟨k, hk⟩, hx⟩)
    · have hle := hexLayer_le hr y
      refine ⟨k, by omega, Or.inl ⟨by omega, by omega⟩⟩
    · have hle := hexLayer_le hr x
      refine ⟨k, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨k, _, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact Or.inl ⟨⟨k, by omega⟩, by omega⟩
    · exact Or.inr ⟨⟨k, by omega⟩, by omega⟩

private lemma hexCarbonMatching_unique_other {r : ℕ} (hr : 1 ≤ r)
    {z w₁ w₂ : HexCarbonVertex r}
    (h₁ : s(z, w₁) ∈ hexCarbonMatching r) (h₂ : s(z, w₂) ∈ hexCarbonMatching r) :
    w₁ = w₂ := by
  rw [mem_hexCarbonMatching_iff] at h₁ h₂
  rcases h₁ with ⟨hadj₁, ⟨hz₁, hw₁⟩ | ⟨hw₁, hz₁⟩⟩ <;>
    rcases h₂ with ⟨hadj₂, ⟨hz₂, hw₂⟩ | ⟨hw₂, hz₂⟩⟩
  · have hlt : hexLayer z < 2 * r - 2 := by have := hexLayer_le hr w₁; omega
    obtain ⟨u, _, hu_uniq⟩ := (hexLayer_adj_of_even hr hz₁).2.1 hlt
    exact (hu_uniq w₁ ⟨hadj₁, hw₁⟩).trans (hu_uniq w₂ ⟨hadj₂, hw₂⟩).symm
  · exfalso
    obtain ⟨m, hm⟩ := hz₁; obtain ⟨n, hn⟩ := hw₂
    omega
  · exfalso
    obtain ⟨m, hm⟩ := hw₁; obtain ⟨n, hn⟩ := hz₂
    omega
  · have hod : Odd (hexLayer z) := by
      obtain ⟨m, hm⟩ := hw₁
      exact ⟨m, by omega⟩
    obtain ⟨u, _, hu_uniq⟩ := (hexLayer_adj_of_odd hr hod).2.2
    exact (hu_uniq w₁ ⟨hadj₁, hz₁.symm⟩).trans (hu_uniq w₂ ⟨hadj₂, hz₂.symm⟩).symm

/-- For `1 ≤ r`, `hexCarbonMatching r` is a valid matching in `hexCarbonNanosheet r`. -/
theorem isMatchingSet_hexCarbonMatching {r : ℕ} (hr : 1 ≤ r) :
    (hexCarbonNanosheet r).IsMatchingSet
      (hexCarbonMatching r : Set (Sym2 (HexCarbonVertex r))) := by
  rw [isMatchingSet_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · have he' : e ∈ hexCarbonMatching r := Finset.mem_coe.mp he
    exact (hexCarbonNanosheet r).mem_edgeFinset.mp (Finset.mem_filter.mp he').1
  · dsimp only
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have he₁' : e₁ ∈ hexCarbonMatching r := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ hexCarbonMatching r := Finset.mem_coe.mp he₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    have hpair₁ : ∃ w₁, s(a₁, b₁) = s(z, w₁) := by
      rcases Sym2.mem_iff.mp hz₁ with rfl | rfl
      · exact ⟨b₁, rfl⟩
      · exact ⟨a₁, Sym2.eq_swap⟩
    have hpair₂ : ∃ w₂, s(a₂, b₂) = s(z, w₂) := by
      rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
      · exact ⟨b₂, rfl⟩
      · exact ⟨a₂, Sym2.eq_swap⟩
    obtain ⟨w₁, hw₁⟩ := hpair₁
    obtain ⟨w₂, hw₂⟩ := hpair₂
    rw [hw₁] at he₁'; rw [hw₂] at he₂'
    have hw_eq := hexCarbonMatching_unique_other hr he₁' he₂'
    exact hne (hw₁.trans (hw_eq ▸ hw₂.symm))

/-- For `1 ≤ r`, a vertex of `hexCarbonNanosheet r` is covered by `hexCarbonMatching r` if and
only if it is an interior vertex (`hexLayer x < 2 * r - 2`). -/
theorem mem_edgeMatchingVerts_hexCarbonMatching_iff {r : ℕ} (hr : 1 ≤ r)
    {x : HexCarbonVertex r} :
    x ∈ edgeMatchingVerts (hexCarbonMatching r) ↔ hexLayer x < 2 * r - 2 := by
  rw [mem_edgeMatchingVerts_iff]
  constructor
  · rintro ⟨e, he, hxe⟩
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨_, hlay⟩ := mem_hexCarbonMatching_iff.mp he
    rcases Sym2.mem_iff.mp hxe with rfl | rfl
    · rcases hlay with ⟨_, hb⟩ | ⟨⟨m, hm⟩, ha⟩
      · have := hexLayer_le hr b; omega
      · have := hexLayer_le hr x; omega
    · rcases hlay with ⟨⟨m, hm⟩, hb⟩ | ⟨_, ha⟩
      · have := hexLayer_le hr x; omega
      · have := hexLayer_le hr a; omega
  · intro hlt
    rcases Nat.even_or_odd (hexLayer x) with hev | hod
    · obtain ⟨y, ⟨hxy, hlay⟩, -⟩ := (hexLayer_adj_of_even hr hev).2.1 hlt
      exact ⟨s(x, y), mem_hexCarbonMatching_iff.mpr ⟨hxy, Or.inl ⟨hev, hlay⟩⟩,
        Sym2.mem_mk_left x y⟩
    · obtain ⟨y, ⟨hxy, hlay⟩, -⟩ := (hexLayer_adj_of_odd hr hod).2.2
      obtain ⟨m, hm⟩ := hod
      have hevy : Even (hexLayer y) := ⟨m, by omega⟩
      exact ⟨s(x, y), mem_hexCarbonMatching_iff.mpr ⟨hxy, Or.inr ⟨hevy, hlay.symm⟩⟩,
        Sym2.mem_mk_left x y⟩

/-- Leaf attachment multiplicity `matchingLeafCount (hexCarbonMatching r) x`: `2` on the
`6 * r` boundary vertices (`hexLayer x = 2 * r - 2`) and `1` on interior vertices. -/
theorem matchingLeafCount_hexCarbonMatching {r : ℕ} (hr : 1 ≤ r) (x : HexCarbonVertex r) :
    matchingLeafCount (hexCarbonMatching r) x =
      if hexLayer x = 2 * r - 2 then 2 else 1 := by
  have hle := hexLayer_le hr x
  by_cases hbd : hexLayer x = 2 * r - 2
  · have hnmem : x ∉ edgeMatchingVerts (hexCarbonMatching r) := by
      rw [mem_edgeMatchingVerts_hexCarbonMatching_iff hr]
      omega
    simp [matchingLeafCount_of_notMem hnmem, hbd]
  · have hmem : x ∈ edgeMatchingVerts (hexCarbonMatching r) :=
      (mem_edgeMatchingVerts_hexCarbonMatching_iff hr).mpr (by omega)
    simp [matchingLeafCount_of_mem hmem, hbd]

/-- Every vertex `x : HexCarbonVertex r` (`1 ≤ r`) attains total degree `4` when attaching
`matchingLeafCount (hexCarbonMatching r) x` pendant leaves (so in particular `≠ 2`). -/
theorem degree_add_matchingLeafCount_hexCarbonMatching {r : ℕ} (hr : 1 ≤ r)
    (x : HexCarbonVertex r) :
    (hexCarbonNanosheet r).degree x + matchingLeafCount (hexCarbonMatching r) x = 4 := by
  rw [degree_hexCarbonNanosheet_eq_ite hr x, matchingLeafCount_hexCarbonMatching hr x]
  split_ifs <;> decide

/-- For `1 ≤ r`, the layer matching `hexCarbonMatching r` has cardinality `3 * (r ^ 2 - r)`. -/
theorem card_hexCarbonMatching {r : ℕ} (hr : 1 ≤ r) :
    (hexCarbonMatching r).card = 3 * (r ^ 2 - r) := by
  have hM := (isMatchingSet_hexCarbonMatching hr).card_edgeMatchingVerts
  have hcompl : Finset.univ \ edgeMatchingVerts (hexCarbonMatching r) =
      Finset.univ.filter fun x : HexCarbonVertex r ↦ (hexCarbonNanosheet r).degree x = 2 := by
    ext x
    have hle := hexLayer_le hr x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_edgeMatchingVerts_hexCarbonMatching_iff hr, degree_hexCarbonNanosheet_eq_two_iff hr]
    omega
  have hsplit : (Finset.univ \ edgeMatchingVerts (hexCarbonMatching r)).card +
      (edgeMatchingVerts (hexCarbonMatching r)).card = 6 * r ^ 2 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      card_hexCarbonVertex]
  rw [hM, hcompl, card_hexCarbonNanosheet_deg_two hr] at hsplit
  have hr2 : r ≤ r ^ 2 := by nlinarith
  have hmul : 3 * (r ^ 2 - r) = 3 * r ^ 2 - 3 * r := Nat.mul_sub_left_distrib 3 (r ^ 2) r
  omega

end LayerMatching

/-! ### 3. Odd-Layer Independent Transversal `M'` -/

section IndependentTransversal

/-- The canonical odd-layer set `M' = {x ∈ V(M) : d(x, C) is odd}` for `hexCarbonMatching r`. -/
@[expose] def hexCarbonIndepTransversal (r : ℕ) : Finset (HexCarbonVertex r) :=
  Finset.univ.filter fun x ↦ hexLayer x % 2 = 1

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexCarbonIndepTransversal`. -/
theorem hexCarbonIndepTransversal_def (r : ℕ) :
    hexCarbonIndepTransversal r = Finset.univ.filter fun x ↦ hexLayer x % 2 = 1 := rfl

/-- Membership characterization for `Papers.arxiv_2109_09372.hexCarbonIndepTransversal`. -/
@[simp, grind =] theorem mem_hexCarbonIndepTransversal_iff {r : ℕ} {x : HexCarbonVertex r} :
    x ∈ hexCarbonIndepTransversal r ↔ Odd (hexLayer x) := by
  simp [hexCarbonIndepTransversal, Nat.odd_iff]

/-- Every odd-layer vertex is covered by `hexCarbonMatching r`. -/
theorem hexCarbonIndepTransversal_subset {r : ℕ} (hr : 1 ≤ r) :
    hexCarbonIndepTransversal r ⊆ edgeMatchingVerts (hexCarbonMatching r) := by
  intro x hx
  rw [mem_hexCarbonIndepTransversal_iff] at hx
  rw [mem_edgeMatchingVerts_hexCarbonMatching_iff hr]
  exact (hexLayer_adj_of_odd hr hx).1

/-- For `1 ≤ r`, `hexCarbonIndepTransversal r` is an independent set in `hexCarbonNanosheet r`. -/
theorem isIndepSet_hexCarbonIndepTransversal {r : ℕ} (hr : 1 ≤ r) :
    (hexCarbonNanosheet r).IsIndepSet (hexCarbonIndepTransversal r : Set (HexCarbonVertex r)) := by
  intro x hx y hy _ hxy
  rw [Finset.mem_coe, mem_hexCarbonIndepTransversal_iff] at hx hy
  rcases (hexLayer_adj_of_odd hr hx).2.1 y hxy with h | h
  · obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy; omega
  · obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy; omega

/-- Every edge in `hexCarbonMatching r` meets `hexCarbonIndepTransversal r` in a unique
endpoint. -/
theorem forall_inter_card_eq_one_hexCarbonMatching {r : ℕ} :
    ∀ e ∈ hexCarbonMatching r, (e.toFinset ∩ hexCarbonIndepTransversal r).card = 1 := by
  intro e he
  induction e using Sym2.ind with | _ x y =>
  obtain ⟨hadj, ⟨hx_ev, hy_eq⟩ | ⟨hy_ev, hx_eq⟩⟩ := mem_hexCarbonMatching_iff.mp he
  · have hx_n : x ∉ hexCarbonIndepTransversal r := by
      rw [mem_hexCarbonIndepTransversal_iff]
      obtain ⟨m, hm⟩ := hx_ev; rintro ⟨n, hn⟩; omega
    have hy_in : y ∈ hexCarbonIndepTransversal r := by
      rw [mem_hexCarbonIndepTransversal_iff]
      obtain ⟨m, hm⟩ := hx_ev; exact ⟨m, by omega⟩
    have hinter : s(x, y).toFinset ∩ hexCarbonIndepTransversal r = {y} := by
      ext z
      simp only [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hz, hzM⟩ ↦ hz.elim (fun hzx ↦ (hx_n (hzx ▸ hzM)).elim) id, ?_⟩
      rintro rfl
      exact ⟨Or.inr rfl, hy_in⟩
    rw [hinter, Finset.card_singleton]
  · have hy_n : y ∉ hexCarbonIndepTransversal r := by
      rw [mem_hexCarbonIndepTransversal_iff]
      obtain ⟨m, hm⟩ := hy_ev; rintro ⟨n, hn⟩; omega
    have hx_in : x ∈ hexCarbonIndepTransversal r := by
      rw [mem_hexCarbonIndepTransversal_iff]
      obtain ⟨m, hm⟩ := hy_ev; exact ⟨m, by omega⟩
    have hinter : s(x, y).toFinset ∩ hexCarbonIndepTransversal r = {x} := by
      ext z
      simp only [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hz, hzM⟩ ↦ hz.elim id (fun hzy ↦ (hy_n (hzy ▸ hzM)).elim), ?_⟩
      rintro rfl
      exact ⟨Or.inl rfl, hx_in⟩
    rw [hinter, Finset.card_singleton]

end IndependentTransversal

end Papers.arxiv_2109_09372
