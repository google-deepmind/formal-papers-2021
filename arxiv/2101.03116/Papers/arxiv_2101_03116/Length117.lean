module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Kotsireas, Christoph Koutschan,
   "Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)", arXiv:2101.03116v3,
   https://arxiv.org/abs/2101.03116, DOI: https://doi.org/10.1002/jcd.21806. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03116.OrbitCertification

/-!
# Legendre Pairs of Length 117: Subgroups, Orbits, and Dihedral Symmetries

This module formalizes the subgroup classification, orbit decompositions, combinatorial
search-space cardinalities, and dihedral symmetry reductions at length $\ell = 117 = 3 \cdot 39$,
proved under standard Lean axioms:

1. Classification and pairwise distinctness of all four order-$3$ subgroups of
   $(\mathbb{Z}/117\mathbb{Z})^\times$: $H_1 = \{1, 16, 22\}$, $H_2 = \{1, 40, 79\}$,
   $H_3 = \{1, 55, 100\}$, and $H_4 = \{1, 61, 94\}$.
2. Nonzero orbit counts and binomial search-space sizes across $H_1, H_2, H_3, H_4$, including the
   explicit $38 + 2$ orbit table for $H_1$ and all six block-size $59$ and $58$ cases for $H_3$.
3. Dihedral $K_{2,2}$ four-cycle symmetry via $A \mapsto \rho(\sigma(A))$, Case (II) $K_{4,4}$
   bipartite symmetry across $\{A, \sigma^{39}(A), \rho(\sigma(A)), \rho(\sigma^{40}(A))\}$, and
   the $\sigma^{-39}$ bridge from first-type Case (II) sequences into Case (I).

See `Papers.arxiv_2101_03116.Length117Pairs` for the explicit `H₁` and `H₄` Legendre pairs of
length `117` and the resulting Hadamard matrices of order `236`.

## Main declarations

- `Papers.arxiv_2101_03116.order3Subgroup117H1`, `Papers.arxiv_2101_03116.subgroup117H2`,
  `Papers.arxiv_2101_03116.subgroup117H3`, `Papers.arxiv_2101_03116.subgroup117H4`,
  `Papers.arxiv_2101_03116.subgroup117_pairwise_ne`,
  `Papers.arxiv_2101_03116.card_eq_three_iff_subgroup117`
- `Papers.arxiv_2101_03116.expectedOrbits117H1`,
  `Papers.arxiv_2101_03116.orbits_and_searchSpace_117_H1`,
  `Papers.arxiv_2101_03116.orbits_117_H2`,
  `Papers.arxiv_2101_03116.orbits_and_searchSpace_117_H3`,
  `Papers.arxiv_2101_03116.orbits_and_searchSpace_117_H4`
- `Papers.arxiv_2101_03116.k22_four_cycle_of_isLegendrePair`,
  `Papers.arxiv_2101_03116.k44_bipartite_of_isLegendrePair`,
  `Papers.arxiv_2101_03116.caseII_117_k44_searchSpace_invariance`,
  `Papers.arxiv_2101_03116.caseII_to_caseI_shiftInt_neg_39`

## Source correspondence

- `arXiv:2101.03116v3`, Section 4.1 (``, `main.tex:441-599`):
  - Order-$3$ subgroups (`main.tex:449-455`): `order3Subgroup117H1`, `subgroup117H2`,
    `subgroup117H3`, `subgroup117H4`, `listOrder3Triples_117`, `subgroup117_pairwise_ne`,
    `card_eq_three_iff_subgroup117`.
  - Section 4.1.1 (``, `main.tex:457-556`): `expectedOrbits117H1`,
    `expectedSize3Orbits117H1`, `fastNonzeroOrbits_117_H1_eq`, `fastThreeOrbitReps_117_H1_eq`,
    `orbits_and_searchSpace_117_H1`, `k22_four_cycle_of_isLegendrePair`,
    `reverse_shift_one_seqOfZModSupport_orbitUnion`, `reverse_shift_one_orbitUnion_117_caseI`,
    `k44_bipartite_of_isLegendrePair`, `reverse_shift_succ_div_three_orbitUnion`,
    `caseII_117_k44_searchSpace_invariance`, `caseII_to_caseI_shiftInt_neg_39` (with the explicit
    `H₁` Legendre pairs formalized in `Papers.arxiv_2101_03116.Length117Pairs`).
  - Sections 4.1.2--4.1.4 (`main.tex:559-599`): `orbits_117_H2`, `orbits_and_searchSpace_117_H3`,
    `orbits_and_searchSpace_117_H4` (with the explicit `H₄` Legendre pairs and order-`236`
    Hadamard matrices formalized in `Papers.arxiv_2101_03116.Length117Pairs`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq PaperLib

/-! ### Order-Three Subgroups of `(ZMod 117)ˣ` -/

/-- First order-`3` subgroup `H₁ = {1, 16, 22}` of `(ZMod 117)ˣ` with exposed triple witness. -/
def order3Subgroup117H1 : Subgroup (ZMod 117)ˣ :=
  subgroupOfOrder3Triple 117 16 22 (rfl : checkOrder3Triple 117 16 22 = true)

/-- Definitional expansion of `order3Subgroup117H1`. -/
theorem order3Subgroup117H1_def :
    order3Subgroup117H1 =
      subgroupOfOrder3Triple 117 16 22 (rfl : checkOrder3Triple 117 16 22 = true) := by rfl

/-- Explicit `Fintype` instance on `order3Subgroup117H1`. -/
noncomputable instance instFintypeOrder3Subgroup117H1 : Fintype order3Subgroup117H1 :=
  Fintype.ofFinite order3Subgroup117H1

/-- Second order-`3` subgroup `H₂ = {1, 40, 79}` of `(ZMod 117)ˣ`. -/
def subgroup117H2 : Subgroup (ZMod 117)ˣ :=
  subgroupOfOrder3Triple 117 40 79 (rfl : checkOrder3Triple 117 40 79 = true)

/-- Definitional expansion of `subgroup117H2`. -/
theorem subgroup117H2_def :
    subgroup117H2 =
      subgroupOfOrder3Triple 117 40 79 (rfl : checkOrder3Triple 117 40 79 = true) := by rfl

/-- Explicit `Fintype` instance on `subgroup117H2`. -/
noncomputable instance instFintypeSubgroup117H2 : Fintype subgroup117H2 :=
  Fintype.ofFinite subgroup117H2

/-- Third order-`3` subgroup `H₃ = {1, 55, 100}` of `(ZMod 117)ˣ`. -/
def subgroup117H3 : Subgroup (ZMod 117)ˣ :=
  subgroupOfOrder3Triple 117 55 100 (rfl : checkOrder3Triple 117 55 100 = true)

/-- Definitional expansion of `subgroup117H3`. -/
theorem subgroup117H3_def :
    subgroup117H3 =
      subgroupOfOrder3Triple 117 55 100 (rfl : checkOrder3Triple 117 55 100 = true) := by rfl

/-- Explicit `Fintype` instance on `subgroup117H3`. -/
noncomputable instance instFintypeSubgroup117H3 : Fintype subgroup117H3 :=
  Fintype.ofFinite subgroup117H3

/-- Fourth order-`3` subgroup `H₄ = {1, 61, 94}` of `(ZMod 117)ˣ`. -/
def subgroup117H4 : Subgroup (ZMod 117)ˣ :=
  subgroupOfOrder3Triple 117 61 94 (rfl : checkOrder3Triple 117 61 94 = true)

/-- Definitional expansion of `subgroup117H4`. -/
theorem subgroup117H4_def :
    subgroup117H4 =
      subgroupOfOrder3Triple 117 61 94 (rfl : checkOrder3Triple 117 61 94 = true) := by rfl

/-- Explicit `Fintype` instance on `subgroup117H4`. -/
noncomputable instance instFintypeSubgroup117H4 : Fintype subgroup117H4 :=
  Fintype.ofFinite subgroup117H4

/-- Exhaustive enumeration of all verified order-`3` generator pairs in `(ZMod 117)ˣ`. -/
theorem listOrder3Triples_117 :
    listOrder3Triples 117 = [(16, 22), (40, 79), (55, 100), (61, 94)] := by rfl

/-- The four order-`3` subgroups `H₁, H₂, H₃, H₄` of `(ZMod 117)ˣ` are pairwise distinct. -/
theorem subgroup117_pairwise_ne :
    order3Subgroup117H1 ≠ subgroup117H2 ∧ order3Subgroup117H1 ≠ subgroup117H3 ∧
      order3Subgroup117H1 ≠ subgroup117H4 ∧ subgroup117H2 ≠ subgroup117H3 ∧
      subgroup117H2 ≠ subgroup117H4 ∧ subgroup117H3 ≠ subgroup117H4 := by
  rw [order3Subgroup117H1_def, subgroup117H2_def, subgroup117H3_def, subgroup117H4_def]
  exact ⟨fun h ↦ absurd (subgroupOfOrder3Triple_injective (ℓ := 117) (p := (16, 22))
      (q := (40, 79)) rfl rfl h) (by decide),
    fun h ↦ absurd (subgroupOfOrder3Triple_injective (ℓ := 117) (p := (16, 22))
      (q := (55, 100)) rfl rfl h) (by decide),
    fun h ↦ absurd (subgroupOfOrder3Triple_injective (ℓ := 117) (p := (16, 22))
      (q := (61, 94)) rfl rfl h) (by decide),
    fun h ↦ absurd (subgroupOfOrder3Triple_injective (ℓ := 117) (p := (40, 79))
      (q := (55, 100)) rfl rfl h) (by decide),
    fun h ↦ absurd (subgroupOfOrder3Triple_injective (ℓ := 117) (p := (40, 79))
      (q := (61, 94)) rfl rfl h) (by decide),
    fun h ↦ absurd (subgroupOfOrder3Triple_injective (ℓ := 117) (p := (55, 100))
      (q := (61, 94)) rfl rfl h) (by decide)⟩

/-- Classification of order-`3` subgroups of `(ZMod 117)ˣ`: a subgroup `H` has cardinality `3`
if and only if `H` is one of `order3Subgroup117H1`, `subgroup117H2`, `subgroup117H3`, or
`subgroup117H4`. -/
theorem card_eq_three_iff_subgroup117 (H : Subgroup (ZMod 117)ˣ) [Fintype H] :
    Fintype.card H = 3 ↔
      H = order3Subgroup117H1 ∨ H = subgroup117H2 ∨ H = subgroup117H3 ∨ H = subgroup117H4 := by
  rw [order3Subgroup_iff_exists_mem_listOrder3Triples, listOrder3Triples_117,
    order3Subgroup117H1_def, subgroup117H2_def, subgroup117H3_def, subgroup117H4_def]
  refine ⟨fun ⟨p, hp_mem, hp, hH⟩ ↦ ?_, fun hH ↦ ?_⟩
  · subst hH; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]
  · rcases hH with rfl | rfl | rfl | rfl
    exacts [⟨(16, 22), by decide, rfl, rfl⟩, ⟨(40, 79), by decide, rfl, rfl⟩,
      ⟨(55, 100), by decide, rfl, rfl⟩, ⟨(61, 94), by decide, rfl, rfl⟩]

/-! ### Orbit Structure and Combinatorial Search Spaces Across `H₁, H₂, H₃, H₄` -/

/-- Explicit list of all `40` nonzero orbits (`38` of size `3` and `2` of size `1`) of
`H₁ = {1, 16, 22}` on `ZMod 117`, sorted by minimum element. -/
@[expose] def expectedOrbits117H1 : List (List ℕ) :=
  [[1, 16, 22], [2, 32, 44], [3, 48, 66], [4, 64, 88], [5, 80, 110],
   [6, 15, 96], [7, 37, 112], [8, 11, 59], [9, 27, 81], [10, 43, 103],
   [12, 30, 75], [13, 52, 91], [14, 74, 107], [17, 23, 38], [18, 45, 54],
   [19, 67, 70], [20, 86, 89], [21, 102, 111], [24, 33, 60], [25, 49, 82],
   [26, 65, 104], [28, 31, 97], [29, 53, 113], [34, 46, 76], [35, 68, 92],
   [36, 90, 108], [39], [40, 55, 61], [41, 71, 83], [42, 87, 105],
   [47, 50, 98], [51, 69, 114], [56, 62, 77], [57, 84, 93], [58, 106, 109],
   [63, 72, 99], [73, 85, 115], [78], [79, 94, 100], [95, 101, 116]]

/-- Explicit list of the `38` size-`3` nonzero orbits of `H₁ = {1, 16, 22}` on `ZMod 117`. -/
@[expose] def expectedSize3Orbits117H1 : List (List ℕ) :=
  expectedOrbits117H1.filter fun o ↦ o.length == 3

/-- Verification that `fastNonzeroOrbits 117 16 22` and its size-`3` and size-`1` slices match
the explicit `38 + 2` orbit table of `H₁ = {1, 16, 22}`. -/
theorem fastNonzeroOrbits_117_H1_eq :
    fastNonzeroOrbits 117 16 22 = expectedOrbits117H1 ∧
      fastNonzeroOrbitsOfSize 117 16 22 3 = expectedSize3Orbits117H1 ∧
      fastNonzeroOrbitsOfSize 117 16 22 1 = [[39], [78]] ∧
      expectedSize3Orbits117H1.length = 38 :=
  ⟨beq_iff_eq.mp rfl, beq_iff_eq.mp rfl, beq_iff_eq.mp rfl, rfl⟩

/-- Minimum-element representatives of the `38` size-`3` orbits of `H₁ = {1, 16, 22}` in
ascending order. -/
theorem fastThreeOrbitReps_117_H1_eq :
    fastThreeOrbitReps 117 16 22 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 24,
       25, 26, 28, 29, 34, 35, 36, 40, 41, 42, 47, 51, 56, 57, 58, 63, 73, 79, 95] :=
  beq_iff_eq.mp rfl

private lemma choose_mul_choose_eq {a b c d : ℕ} :
    Nat.choose a b * Nat.choose c d = Nat.fastChoose a b * Nat.fastChoose c d := by
  rw [Nat.fastChoose_eq_choose, Nat.fastChoose_eq_choose]

/-- Orbit counts (`38` of size `3` and `2` of size `1`, namely `{39}` and `{78}`) and Case (I) /
Case (II) search-space sizes for `H₁ = {1, 16, 22}` on `ZMod 117`. -/
theorem orbits_and_searchSpace_117_H1 :
    ((nonzeroOrbits 117 order3Subgroup117H1).filter fun O ↦ O.card = 3).card = 38 ∧
      ((nonzeroOrbits 117 order3Subgroup117H1).filter fun O ↦ O.card = 1).card = 2 ∧
      orbitOfUnitSubgroup order3Subgroup117H1 (39 : ZMod 117) = {39} ∧
      orbitOfUnitSubgroup order3Subgroup117H1 (78 : ZMod 117) = {78} ∧
      2 * 1 + 19 * 3 = 59 ∧ Nat.choose 2 2 * Nat.choose 38 19 = 35345263800 ∧
      1 * 1 + 19 * 3 = 58 ∧ Nat.choose 2 1 * Nat.choose 38 19 = 70690527600 := by
  have h1 : checkOrder3Triple 117 16 22 = true := rfl
  refine ⟨?_, ?_, ?_, ?_, rfl, choose_mul_choose_eq.trans rfl, rfl,
    choose_mul_choose_eq.trans rfl⟩
  · rw [order3Subgroup117H1_def, ← fastNonzeroOrbitCount_eq_card_filter h1]; rfl
  · rw [order3Subgroup117H1_def, ← fastNonzeroOrbitCount_eq_card_filter h1]; rfl
  · rw [orbitOfUnitSubgroup_def, order3Subgroup117H1_def, orbitUnion_subgroupOfOrder3Triple h1]
    decide
  · rw [orbitOfUnitSubgroup_def, order3Subgroup117H1_def, orbitUnion_subgroupOfOrder3Triple h1]
    decide

/-- Orbit counts for `H₂ = {1, 40, 79}` on `ZMod 117`: `38` nonzero orbits of size `1` and `26`
nonzero orbits of size `3`. -/
theorem orbits_117_H2 :
    ((nonzeroOrbits 117 subgroup117H2).filter fun O ↦ O.card = 1).card = 38 ∧
      ((nonzeroOrbits 117 subgroup117H2).filter fun O ↦ O.card = 3).card = 26 := by
  have h2 : checkOrder3Triple 117 40 79 = true := rfl
  rw [subgroup117H2_def]
  exact ⟨(fastNonzeroOrbitCount_eq_card_filter h2 1).symm.trans rfl,
    (fastNonzeroOrbitCount_eq_card_filter h2 3).symm.trans rfl⟩

/-- Orbit counts (`8` of size `1` and `36` of size `3`) and all six block-size `59` and `58`
binomial search-space cardinalities for `H₃ = {1, 55, 100}` on `ZMod 117`. -/
theorem orbits_and_searchSpace_117_H3 :
    ((nonzeroOrbits 117 subgroup117H3).filter fun O ↦ O.card = 1).card = 8 ∧
      ((nonzeroOrbits 117 subgroup117H3).filter fun O ↦ O.card = 3).card = 36 ∧
      (8 * 1 + 17 * 3 = 59 ∧ Nat.choose 8 8 * Nat.choose 36 17 = 8597496600) ∧
      (5 * 1 + 18 * 3 = 59 ∧ Nat.choose 8 5 * Nat.choose 36 18 = 508207576800) ∧
      (2 * 1 + 19 * 3 = 59 ∧ Nat.choose 8 2 * Nat.choose 36 19 = 240729904800) ∧
      (7 * 1 + 17 * 3 = 58 ∧ Nat.choose 8 7 * Nat.choose 36 17 = 68779972800) ∧
      (4 * 1 + 18 * 3 = 58 ∧ Nat.choose 8 4 * Nat.choose 36 18 = 635259471000) ∧
      (1 * 1 + 19 * 3 = 58 ∧ Nat.choose 8 1 * Nat.choose 36 19 = 68779972800) := by
  have h3 : checkOrder3Triple 117 55 100 = true := rfl
  rw [subgroup117H3_def]
  exact ⟨(fastNonzeroOrbitCount_eq_card_filter h3 1).symm.trans rfl,
    (fastNonzeroOrbitCount_eq_card_filter h3 3).symm.trans rfl,
    ⟨rfl, choose_mul_choose_eq.trans rfl⟩, ⟨rfl, choose_mul_choose_eq.trans rfl⟩,
    ⟨rfl, choose_mul_choose_eq.trans rfl⟩, ⟨rfl, choose_mul_choose_eq.trans rfl⟩,
    ⟨rfl, choose_mul_choose_eq.trans rfl⟩, ⟨rfl, choose_mul_choose_eq.trans rfl⟩⟩

/-- Orbit counts (`38` of size `3` and `2` of size `1`, namely `{39}` and `{78}`) and search-space
sizes for `H₄ = {1, 61, 94}` on `ZMod 117`. -/
theorem orbits_and_searchSpace_117_H4 :
    ((nonzeroOrbits 117 subgroup117H4).filter fun O ↦ O.card = 3).card = 38 ∧
      ((nonzeroOrbits 117 subgroup117H4).filter fun O ↦ O.card = 1).card = 2 ∧
      orbitOfUnitSubgroup subgroup117H4 (39 : ZMod 117) = {39} ∧
      orbitOfUnitSubgroup subgroup117H4 (78 : ZMod 117) = {78} ∧
      Nat.choose 2 2 * Nat.choose 38 19 = 35345263800 ∧
      Nat.choose 2 1 * Nat.choose 38 19 = 70690527600 := by
  have h4 : checkOrder3Triple 117 61 94 = true := rfl
  refine ⟨?_, ?_, ?_, ?_, choose_mul_choose_eq.trans rfl, choose_mul_choose_eq.trans rfl⟩
  · rw [subgroup117H4_def, ← fastNonzeroOrbitCount_eq_card_filter h4]; rfl
  · rw [subgroup117H4_def, ← fastNonzeroOrbitCount_eq_card_filter h4]; rfl
  · rw [orbitOfUnitSubgroup_def, subgroup117H4_def, orbitUnion_subgroupOfOrder3Triple h4]; decide
  · rw [orbitOfUnitSubgroup_def, subgroup117H4_def, orbitUnion_subgroupOfOrder3Triple h4]; decide

/-! ### Dihedral `K_{2,2}`, `K_{4,4}`, and `shiftInt (-39)` Symmetries -/

/-- From any Legendre pair `(a, b)` of length `ℓ`, setting `c = reverse (shift 1 a)` and
`d = reverse (shift 1 b)` produces a four-cycle `(a, b)`, `(b, c)`, `(c, d)`, `(d, a)` of
Legendre pairs (forming a complete bipartite graph `K_{2,2}`). -/
theorem k22_four_cycle_of_isLegendrePair {ℓ : ℕ} {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    let c := reverse (shift 1 a)
    let d := reverse (shift 1 b)
    IsLegendrePair a b ∧ IsLegendrePair b c ∧ IsLegendrePair c d ∧ IsLegendrePair d a :=
  ⟨h, (h.symm.shift_right 1).reverse_right,
    (((h.shift_left 1).reverse_left).shift_right 1).reverse_right,
    (h.symm.shift_left 1).reverse_left⟩

/-- Applying `reverse (shift 1 ·)` to `seqOfZModSupport (orbitUnion H reps) posSign` yields
`seqOfZModSupport (orbitUnion H (reps.image (- ·))) posSign`, preserving support cardinality and
non-membership of `0`. -/
theorem reverse_shift_one_seqOfZModSupport_orbitUnion {ℓ : ℕ} [NeZero ℓ]
    (H : Subgroup (ZMod ℓ)ˣ) (reps : Finset (ZMod ℓ)) (posSign : Bool) :
    reverse (shift 1 (seqOfZModSupport (orbitUnion H reps) posSign)) =
        seqOfZModSupport (orbitUnion H (reps.image (- ·))) posSign ∧
      (orbitUnion H (reps.image (- ·))).card = (orbitUnion H reps).card ∧
      ((0 : ZMod ℓ) ∉ orbitUnion H reps →
        (0 : ZMod ℓ) ∉ orbitUnion H (reps.image (- ·))) := by
  refine ⟨by rw [reverse_shift_one_seqOfZModSupport, image_neg_orbitUnion],
    by rw [← image_neg_orbitUnion, Finset.card_image_of_injective _ neg_injective], ?_⟩
  rw [← image_neg_orbitUnion, Finset.mem_image]
  exact fun h0 ⟨y, hy, hy0⟩ ↦ h0 (neg_eq_zero.mp hy0 ▸ hy)

/-- At length `117`, `reverse (shift 1 ·)` preserves the Case (I) `H`-orbit search space: if
`S = orbitUnion H reps` omits `0` and contains both `39` and `78`, then
`orbitUnion H (reps.image (- ·))` has the same cardinality, omits `0`, and contains `39` and
`78`. -/
theorem reverse_shift_one_orbitUnion_117_caseI (H : Subgroup (ZMod 117)ˣ)
    (reps : Finset (ZMod 117)) (h0 : (0 : ZMod 117) ∉ orbitUnion H reps)
    (h39 : (39 : ZMod 117) ∈ orbitUnion H reps) (h78 : (78 : ZMod 117) ∈ orbitUnion H reps) :
    let S' := orbitUnion H (reps.image (- ·))
    reverse (shift 1 (seqOfZModSupport (orbitUnion H reps) true)) = seqOfZModSupport S' true ∧
      S'.card = (orbitUnion H reps).card ∧
      (0 : ZMod 117) ∉ S' ∧ (39 : ZMod 117) ∈ S' ∧ (78 : ZMod 117) ∈ S' := by
  rcases reverse_shift_one_seqOfZModSupport_orbitUnion H reps true with ⟨hseq, hcard, h0'⟩
  refine ⟨hseq, hcard, h0' h0, ?_, ?_⟩ <;> rw [← image_neg_orbitUnion, Finset.mem_image]
  exacts [⟨78, h78, by decide⟩, ⟨39, h39, by decide⟩]

private lemma isLegendrePair_left_of_mem_k44 {ℓ : ℕ} (m : ℕ) {a b a' : Fin ℓ → ℤ}
    (h : IsLegendrePair a b)
    (ha' : a' ∈ [a, shift m a, reverse (shift 1 a), reverse (shift (m + 1) a)]) :
    IsLegendrePair a' b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl
  exacts [h, h.shift_left m, (h.shift_left 1).reverse_left, (h.shift_left (m + 1)).reverse_left]

/-- For any Legendre pair `(a, b)` of length `ℓ` and any shift `m : ℕ`, all four sequences in
`[a, shift m a, reverse (shift 1 a), reverse (shift (m + 1) a)]` share the same periodic
autocorrelation values as `a`, and pairing any of them with any of
`[b, shift m b, reverse (shift 1 b), reverse (shift (m + 1) b)]` yields `16` Legendre pairs
(forming a complete bipartite graph `K_{4,4}`). -/
theorem k44_bipartite_of_isLegendrePair {ℓ : ℕ} (m : ℕ) {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) :
    (∀ a' ∈ [a, shift m a, reverse (shift 1 a), reverse (shift (m + 1) a)],
      ∀ s : ℕ, paf a' s = paf a s) ∧
      (∀ a' ∈ [a, shift m a, reverse (shift 1 a), reverse (shift (m + 1) a)],
        ∀ b' ∈ [b, shift m b, reverse (shift 1 b), reverse (shift (m + 1) b)],
          IsLegendrePair a' b') := by
  refine ⟨fun a' ha' s ↦ ?_, fun a' ha' b' hb' ↦
    (isLegendrePair_left_of_mem_k44 m (isLegendrePair_left_of_mem_k44 m h ha').symm hb').symm⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl <;> simp [paf_reverse, paf_shift]

/-- When `ℓ = 3 * m` (`0 < m`) and every `h ∈ H` is `1 (mod 3)`, `reverse (shift (m + 1) ·)` maps
`seqOfZModSupport (orbitUnion H reps) posSign` to the `H`-orbit sequence generated by
`reps.image (fun r ↦ -(r + m))`. -/
theorem reverse_shift_succ_div_three_orbitUnion {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m)
    (H : Subgroup (ZMod ℓ)ˣ) (hmod : ∀ h ∈ H, ((h : (ZMod ℓ)ˣ) : ZMod ℓ).val % 3 = 1)
    (reps : Finset (ZMod ℓ)) (posSign : Bool) :
    reverse (shift (m + 1) (seqOfZModSupport (orbitUnion H reps) posSign)) =
      seqOfZModSupport (orbitUnion H (reps.image fun r ↦ -(r + (m : ZMod ℓ)))) posSign := by
  have : NeZero ℓ := ⟨by omega⟩
  rw [add_comm m 1, shift_add, shift_seqOfZModSupport,
    image_add_div_three_orbitUnion hℓ H hmod reps,
    reverse_shift_one_seqOfZModSupport, image_neg_orbitUnion, Finset.image_image]
  rfl

private lemma eval_seqOfZModSupport_false_at_117 (U : Finset (ZMod 117)) :
    seqOfZModSupport U false 38 = (if (39 : ZMod 117) ∈ U then -1 else 1) ∧
      seqOfZModSupport U false 77 = (if (78 : ZMod 117) ∈ U then -1 else 1) ∧
      seqOfZModSupport U false 116 = (if (0 : ZMod 117) ∈ U then -1 else 1) := by
  have h38 : oneBasedZMod (38 : Fin 117) = 39 := by decide
  have h77 : oneBasedZMod (77 : Fin 117) = 78 := by decide
  have h116 : oneBasedZMod (116 : Fin 117) = 0 := by decide
  rw [seqOfZModSupport_false_apply, seqOfZModSupport_false_apply, seqOfZModSupport_false_apply,
    h38, h77, h116]
  exact ⟨rfl, rfl, rfl⟩

/-- Case (II) `K_{4,4}` search-space invariance at `ℓ = 117`: for any `H ≤ (ZMod 117)ˣ` with
`h ≡ 1 (mod 3)` and any first-type Case (II) orbit union `S = orbitUnion H reps` satisfying
`0 ∉ S`, `39 ∈ S`, `78 ∉ S`, `a = seqOfZModSupport S false` has `1`-based entries
`(A_{39}, A_{78}, A_{117}) = (-1, 1, 1)`, while `shift 39 a`, `reverse (shift 1 a)`, and
`reverse (shift 40 a)` remain `H`-orbit sequences in the Case (II) search space. -/
theorem caseII_117_k44_searchSpace_invariance (H : Subgroup (ZMod 117)ˣ)
    (hmod : ∀ h ∈ H, ((h : (ZMod 117)ˣ) : ZMod 117).val % 3 = 1) (reps : Finset (ZMod 117))
    (h0 : (0 : ZMod 117) ∉ orbitUnion H reps) (h39 : (39 : ZMod 117) ∈ orbitUnion H reps)
    (h78 : (78 : ZMod 117) ∉ orbitUnion H reps) :
    let S := orbitUnion H reps
    let a := seqOfZModSupport S false
    let S₁ := orbitUnion H (reps.image (· + 39))
    let S₂ := orbitUnion H (reps.image (- ·))
    let S₃ := orbitUnion H (reps.image fun r ↦ -(r + 39))
    (a 38, a 77, a 116) = (-1, 1, 1) ∧
      shift 39 a = seqOfZModSupport S₁ false ∧
      S₁.card = S.card ∧ (0 : ZMod 117) ∉ S₁ ∧ (39 : ZMod 117) ∉ S₁ ∧ (78 : ZMod 117) ∈ S₁ ∧
      (shift 39 a 38, shift 39 a 77, shift 39 a 116) = (1, -1, 1) ∧
      reverse (shift 1 a) = seqOfZModSupport S₂ false ∧
      S₂.card = S.card ∧ (0 : ZMod 117) ∉ S₂ ∧ (39 : ZMod 117) ∉ S₂ ∧ (78 : ZMod 117) ∈ S₂ ∧
      reverse (shift 40 a) = seqOfZModSupport S₃ false ∧
      S₃.card = S.card ∧ (0 : ZMod 117) ∉ S₃ ∧ (39 : ZMod 117) ∈ S₃ ∧ (78 : ZMod 117) ∉ S₃ := by
  dsimp only
  have hS1_eq : (orbitUnion H reps).image (· + (39 : ZMod 117)) =
      orbitUnion H (reps.image (· + 39)) := by
    simpa using image_add_div_three_orbitUnion (by rfl : 117 = 3 * 39) H hmod reps
  have hS1_0 : (0 : ZMod 117) ∉ orbitUnion H (reps.image (· + 39)) := by
    rw [← hS1_eq, Finset.mem_image]; rintro ⟨y, hy, hy0⟩
    have hy78 : y = 78 := by
      calc y = y + ((39 : ZMod 117) + 78) := by
              rw [show ((39 : ZMod 117) + 78) = 0 by decide, add_zero]
        _ = (y + 39) + 78 := (add_assoc y 39 78).symm
        _ = 78 := by rw [hy0, zero_add]
    exact h78 (hy78 ▸ hy)
  have hS1_39 : (39 : ZMod 117) ∉ orbitUnion H (reps.image (· + 39)) := by
    rw [← hS1_eq, Finset.mem_image]; rintro ⟨y, hy, hy39⟩
    exact h0 ((add_right_cancel (b := (39 : ZMod 117)) (hy39.trans (zero_add 39).symm)) ▸ hy)
  have hS1_78 : (78 : ZMod 117) ∈ orbitUnion H (reps.image (· + 39)) := by
    rw [← hS1_eq, Finset.mem_image]; exact ⟨39, h39, by decide⟩
  have hsh39 : shift 39 (seqOfZModSupport (orbitUnion H reps) false) =
      seqOfZModSupport (orbitUnion H (reps.image (· + 39))) false := by
    rw [shift_seqOfZModSupport, Nat.cast_ofNat, hS1_eq]
  have hS3_eq : (orbitUnion H (reps.image (· + 39))).image (- ·) =
      orbitUnion H (reps.image fun r ↦ -(r + 39)) := by
    rw [image_neg_orbitUnion, Finset.image_image]; rfl
  rcases eval_seqOfZModSupport_false_at_117 (orbitUnion H reps) with ⟨ha38, ha77, ha116⟩
  rcases eval_seqOfZModSupport_false_at_117 (orbitUnion H (reps.image (· + 39))) with
    ⟨hb38, hb77, hb116⟩
  refine ⟨?_, hsh39, ?_, hS1_0, hS1_39, hS1_78, ?_, ?_, ?_,
    (reverse_shift_one_seqOfZModSupport_orbitUnion H reps false).2.2 h0, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [ha38, ha77, ha116, ite_eq_left_iff.mpr fun hc ↦ absurd h39 hc,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h78, ite_eq_right_iff.mpr fun hc ↦ absurd hc h0]
  · rw [← hS1_eq, Finset.card_image_of_injective _ (add_left_injective _)]
  · rw [hsh39, hb38, hb77, hb116, ite_eq_right_iff.mpr fun hc ↦ absurd hc hS1_39,
      ite_eq_left_iff.mpr fun hc ↦ absurd hS1_78 hc,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hS1_0]
  · rw [reverse_shift_one_seqOfZModSupport, image_neg_orbitUnion]
  · rw [← image_neg_orbitUnion, Finset.card_image_of_injective _ neg_injective]
  · rw [← image_neg_orbitUnion, Finset.mem_image]; rintro ⟨y, hy, hy39⟩
    have hy78 : y = 78 :=
      (neg_neg y).symm.trans ((congrArg Neg.neg hy39).trans (by decide : -(39 : ZMod 117) = 78))
    exact h78 (hy78 ▸ hy)
  · rw [← image_neg_orbitUnion, Finset.mem_image]; exact ⟨39, h39, by decide⟩
  · exact reverse_shift_succ_div_three_orbitUnion (by decide : 0 < 39) rfl H hmod reps false
  · rw [← hS3_eq, Finset.card_image_of_injective _ neg_injective, ← hS1_eq,
      Finset.card_image_of_injective _ (add_left_injective _)]
  · rw [← hS3_eq, Finset.mem_image]; exact fun ⟨y, hy, hy0⟩ ↦ hS1_0 (neg_eq_zero.mp hy0 ▸ hy)
  · rw [← hS3_eq, Finset.mem_image]; exact ⟨78, hS1_78, by decide⟩
  · rw [← hS3_eq, Finset.mem_image]; rintro ⟨y, hy, hy78⟩
    have hy39 : y = 39 :=
      (neg_neg y).symm.trans ((congrArg Neg.neg hy78).trans (by decide : -(78 : ZMod 117) = 39))
    exact hS1_39 (hy39 ▸ hy)

private lemma compl_orbitUnion_eq_orbitUnion_compl {ℓ : ℕ} [NeZero ℓ]
    (H : Subgroup (ZMod ℓ)ˣ) (R : Finset (ZMod ℓ)) :
    (orbitUnion H R)ᶜ = orbitUnion H (orbitUnion H R)ᶜ := by
  ext x; simp only [Finset.mem_compl, mem_orbitUnion_iff]
  refine ⟨fun hx ↦ ⟨x, hx, 1, H.one_mem, by simp⟩, fun ⟨r, hr, h, hh, hrx⟩ hx ↦ hr ?_⟩
  rcases hx with ⟨r₀, hr₀, h₀, hh₀, hr₀x⟩
  refine ⟨r₀, hr₀, h⁻¹ * h₀, H.mul_mem (H.inv_mem hh) hh₀, ?_⟩
  rw [Units.val_mul, mul_assoc, hr₀x, ← hrx, ← mul_assoc, Units.inv_mul, one_mul]

private lemma seqOfZModSupport_false_eq_compl_true {ℓ : ℕ} [NeZero ℓ] (U : Finset (ZMod ℓ)) :
    seqOfZModSupport U false = seqOfZModSupport Uᶜ true := by
  funext i; by_cases hi : oneBasedZMod i ∈ U <;> simp [hi]

/-- Exact Case (II) to Case (I) bridge via `shiftInt (-39)`: for any first-type Case (II) sequence
`a = seqOfZModSupport S false` (`S = orbitUnion H reps`, `0 ∉ S`, `39 ∈ S`, `78 ∉ S`), shifting by
`-39` yields `seqOfZModSupport T true` on `T = (S.image (· - 39))ᶜ`, which is a union of nonzero
`H`-orbits containing both `39` and `78` (`(A'_{39}, A'_{78}, A'_{117}) = (1, 1, -1)`), with
`T.card = 59` whenever `S.card = 58`. -/
theorem caseII_to_caseI_shiftInt_neg_39 (H : Subgroup (ZMod 117)ˣ)
    (hmod : ∀ h ∈ H, ((h : (ZMod 117)ˣ) : ZMod 117).val % 3 = 1) (reps : Finset (ZMod 117))
    (h0 : (0 : ZMod 117) ∉ orbitUnion H reps) (h39 : (39 : ZMod 117) ∈ orbitUnion H reps)
    (h78 : (78 : ZMod 117) ∉ orbitUnion H reps) :
    let S := orbitUnion H reps
    let a := seqOfZModSupport S false
    let T := (S.image (· - (39 : ZMod 117)))ᶜ
    shiftInt (-39) a = seqOfZModSupport T true ∧
      supportPos (shiftInt (-39) a) = T ∧ T = orbitUnion H T ∧
      (0 : ZMod 117) ∉ T ∧ (39 : ZMod 117) ∈ T ∧ (78 : ZMod 117) ∈ T ∧
      (shiftInt (-39) a 38, shiftInt (-39) a 77, shiftInt (-39) a 116) = (1, 1, -1) ∧
      (S.card = 58 → T.card = 59) := by
  dsimp only
  set S := orbitUnion H reps
  set T := (S.image (· - (39 : ZMod 117)))ᶜ
  have hidx_eq : ∀ i : Fin 117,
      (((i.val : ℤ) - -39).emod (117 : ℕ)).toNat = (i.val + 117 - 78 % 117) % 117 := by decide
  have hshift78 :
      shiftInt (-39) (seqOfZModSupport S false) = shift 78 (seqOfZModSupport S false) := by
    funext i; rw [shiftInt_apply, shift_apply]
    exact congrArg (seqOfZModSupport S false) (Fin.ext (hidx_eq i))
  have h78_eq_sub39 : (· + ((78 : ℕ) : ZMod 117)) = (· - (39 : ZMod 117)) := by
    funext x; rw [sub_eq_add_neg]; exact congrArg (x + ·) (by decide)
  have hseq : shiftInt (-39) (seqOfZModSupport S false) = seqOfZModSupport T true := by
    rw [hshift78, shift_seqOfZModSupport, h78_eq_sub39, seqOfZModSupport_false_eq_compl_true]
  have hsub_eq_addtwice : S.image (· - (39 : ZMod 117)) =
      (S.image (· + (39 : ZMod 117))).image (· + (39 : ZMod 117)) := by
    rw [Finset.image_image]; congr 1; funext x; dsimp only [Function.comp_apply]
    rw [sub_eq_add_neg, add_assoc]; exact congrArg (x + ·) (by decide)
  have hT_orb : T = orbitUnion H T := by
    have h1 : S.image (· + (39 : ZMod 117)) = orbitUnion H (reps.image (· + 39)) := by
      simpa using image_add_div_three_orbitUnion (by rfl : 117 = 3 * 39) H hmod reps
    have h2 : (orbitUnion H (reps.image (· + 39))).image (· + (39 : ZMod 117)) =
        orbitUnion H ((reps.image (· + 39)).image (· + 39)) := by
      simpa using image_add_div_three_orbitUnion (by rfl : 117 = 3 * 39) H hmod
        (reps.image (· + 39))
    dsimp only [T]; rw [hsub_eq_addtwice, h1, h2]; exact compl_orbitUnion_eq_orbitUnion_compl H _
  have hT0 : (0 : ZMod 117) ∉ T := by
    rw [Finset.mem_compl, not_not, Finset.mem_image]; exact ⟨39, h39, sub_self 39⟩
  have hT39 : (39 : ZMod 117) ∈ T := by
    rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨y, hy, hy39⟩
    have hy78 : y = 78 := (sub_add_cancel y 39).symm.trans
      ((congrArg (· + (39 : ZMod 117)) hy39).trans (by decide : (39 : ZMod 117) + 39 = 78))
    exact h78 (hy78 ▸ hy)
  have hT78 : (78 : ZMod 117) ∈ T := by
    rw [Finset.mem_compl, Finset.mem_image]; rintro ⟨y, hy, hy78⟩
    have hy0 : y = 0 := (sub_add_cancel y 39).symm.trans
      ((congrArg (· + (39 : ZMod 117)) hy78).trans (by decide : (78 : ZMod 117) + 39 = 0))
    exact h0 (hy0 ▸ hy)
  have hidx38 : oneBasedZMod (38 : Fin 117) = 39 := by decide
  have hidx77 : oneBasedZMod (77 : Fin 117) = 78 := by decide
  have hidx116 : oneBasedZMod (116 : Fin 117) = 0 := by decide
  refine ⟨hseq, by rw [hseq, supportPos_seqOfZModSupport_true], hT_orb, hT0, hT39, hT78, ?_,
    fun hcard ↦ ?_⟩
  · rw [hseq, seqOfZModSupport_true_apply, seqOfZModSupport_true_apply,
      seqOfZModSupport_true_apply, hidx38, hidx77, hidx116,
      ite_eq_left_iff.mpr fun hc ↦ absurd hT39 hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd hT78 hc,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hT0]
  · have hcompl := Finset.card_compl (S.image (· - (39 : ZMod 117)))
    rwa [ZMod.card 117, Finset.card_image_of_injective S sub_left_injective, hcard] at hcompl

end Papers.arxiv_2101_03116

end
