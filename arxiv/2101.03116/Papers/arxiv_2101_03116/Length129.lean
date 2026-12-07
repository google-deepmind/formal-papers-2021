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

public import Papers.arxiv_2101_03116.CubicSpectrum
public import Papers.arxiv_2101_03116.OrbitCertification

import Mathlib.Data.ZMod.Basic

/-!
# Legendre Pairs of Length 129 and Order-260 Hadamard Matrices

This module formalizes the classification of order-$3$ multiplier orbits, cubic power spectral
density reduction, and explicit constructions of Legendre pairs of length $\ell = 129 = 3 \cdot 43$
and Hadamard matrices of order $260$, proved under standard Lean axioms:

1. Uniqueness of the order-$3$ subgroup $H = \{1, 49, 79\}$ in $(\mathbb{Z} / 129\mathbb{Z})^\times$
   (`subgroup129H`, `listOrder3Triples_129`, `card_eq_three_iff_eq_subgroup129H`).
2. Complete decomposition of $(\mathbb{Z} / 129\mathbb{Z}) \setminus \{0\}$ into $42$ orbits of
   size $3$ and $2$ singleton orbits $\{43\}, \{86\}$ (`expectedOrbits129`,
   `nonzeroOrbitCount_129`, `fastNonzeroOrbits_129`), together with the exact search-space
   cardinality $\binom{2}{2} \cdot \binom{42}{21} = 538{,}257{,}874{,}440$ (`searchSpaceSize_129`).
3. Combined cubic PSD and multiplier-orbit spectrum reduction narrowing the five initial candidate
   pairs $\{[4, 256], [16, 244], [52, 208], [64, 196], [112, 148]\}$ at frequency $m = 43$ to
   $\{[4, 256], [112, 148]\}$ (`orbitCountMod3_129`, `fastOrbitCompatibleCubicPsd_129_take8`,
   `cubicPsdSortedSpectrum_129_filter_orbitCompatible`,
   `mem_reducedSpectrum_129_of_orbit_isLegendrePair`).
4. Certification of two distinct Legendre pairs `(seq129A, seq129B1)` and `(seq129A, seq129B2)`
   sharing a common first sequence, their `subgroup129H`-multiplier invariance, exact spectral
   values $\mathrm{PSD}(A, 43) = 148$ and $\mathrm{PSD}(B, 43) = 112$, and the resulting
   Hadamard matrices of order $2 \cdot 129 + 2 = 260$ (`exists_legendrePair_129`,
   `exists_hadamard_260`).

## Main declarations

- `Papers.arxiv_2101_03116.subgroup129H`,
  `Papers.arxiv_2101_03116.listOrder3Triples_129`,
  `Papers.arxiv_2101_03116.mem_subgroup129H_iff_val`,
  `Papers.arxiv_2101_03116.card_eq_three_iff_eq_subgroup129H`
- `Papers.arxiv_2101_03116.expectedSize3Orbits129`,
  `Papers.arxiv_2101_03116.expectedSize1Orbits129`,
  `Papers.arxiv_2101_03116.expectedOrbits129`,
  `Papers.arxiv_2101_03116.nonzeroOrbitCount_129`,
  `Papers.arxiv_2101_03116.fastNonzeroOrbits_129`,
  `Papers.arxiv_2101_03116.searchSpaceSize_129`
- `Papers.arxiv_2101_03116.orbitCountMod3_129`,
  `Papers.arxiv_2101_03116.fastOrbitCompatibleCubicPsd_129_take8`,
  `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_129_filter_orbitCompatible`,
  `Papers.arxiv_2101_03116.mem_reducedSpectrum_129_of_orbit_isLegendrePair`
- `Papers.arxiv_2101_03116.seq129A`,
  `Papers.arxiv_2101_03116.seq129B1`,
  `Papers.arxiv_2101_03116.seq129B2`,
  `Papers.arxiv_2101_03116.isLegendrePair_seq129A_seq129B1`,
  `Papers.arxiv_2101_03116.isLegendrePair_seq129A_seq129B2`,
  `Papers.arxiv_2101_03116.seq129B1_ne_seq129B2`,
  `Papers.arxiv_2101_03116.psd_seq129_43`,
  `Papers.arxiv_2101_03116.exists_legendrePair_129`,
  `Papers.arxiv_2101_03116.exists_hadamard_260`

## Source correspondence

- `arXiv:2101.03116v3`, Section 4.2 (``, `main.tex:602-657`):
  - Initial 5-pair cubic PSD spectrum at $\ell = 129, m = 43$ (`main.tex:605-609`):
    `cubicPsdSortedSpectrum_129` (imported from `CubicSpectrum`) and
    `cubicPsdSortedSpectrum_129_filter_orbitCompatible`.
  - Unique order-$3$ subgroup $H = \{1, 49, 79\} \le \mathbb{Z}_{129}^\star$ (`main.tex:610-613`):
    `subgroup129H`, `listOrder3Triples_129`, `mem_subgroup129H_iff_val`,
    `card_eq_three_iff_eq_subgroup129H`.
  - Orbit decomposition into $42$ size-$3$ orbits and $2$ size-$1$ orbits $\{43\}, \{86\}$, and
    search-space cardinality $\binom{2}{2}\binom{42}{21} = 538{,}257{,}874{,}440$
    (`main.tex:614-639`): `expectedSize3Orbits129`, `expectedSize1Orbits129`, `expectedOrbits129`,
    `nonzeroOrbitCount_129`, `singleton_orbits_129`, `fastNonzeroOrbits_129`,
    `searchSpaceSize_129`.
  - Two explicit length-$129$ Legendre pairs sharing $I_A$, their $[148, 112]$ spectral values at
    frequency $43$, and order-$260$ Hadamard matrices (`main.tex:644-652`): `reps129A`,
    `reps129B1`, `reps129B2`, `seq129A`, `seq129B1`, `seq129B2`,
    `isLegendrePair_seq129A_seq129B1`, `isLegendrePair_seq129A_seq129B2`, `seq129B1_ne_seq129B2`,
    `isSeqMultiplier_seq129`, `isHadamard_twoCirculantHadamard_seq129A_seq129B1`,
    `isHadamard_twoCirculantHadamard_seq129A_seq129B2`, `psd_seq129_43`,
    `exists_legendrePair_129`, `exists_hadamard_260`.
  - Orbit-compatible PSD values $4, 76, 112, 148, 256, 292, 364, 400, \dots$ reducing the
    admissible spectrum to $\{[4, 256], [112, 148]\}$ (`main.tex:652-657`):
    `orbitCountMod3_129`, `fastOrbitCompatibleCubicPsd_129_take8`,
    `cubicPsdSortedSpectrum_129_filter_orbitCompatible`,
    `mem_reducedSpectrum_129_of_orbit_isLegendrePair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq PaperLib

/-! ### Unique Order-3 Subgroup `H = {1, 49, 79}` of `(ZMod 129)ˣ` -/

private lemma checkOrder3Triple_129 : checkOrder3Triple 129 49 79 = true := rfl

/-- The unique order-`3` subgroup `H = {1, 49, 79}` of `(ZMod 129)ˣ`. -/
def subgroup129H : Subgroup (ZMod 129)ˣ :=
  subgroupOfOrder3Triple 129 49 79 checkOrder3Triple_129

/-- Definitional expansion of `subgroup129H`. -/
theorem subgroup129H_def :
    subgroup129H = subgroupOfOrder3Triple 129 49 79 (by rfl) := by rfl

/-- Explicit `Fintype` instance on `subgroup129H`. -/
noncomputable instance instFintypeSubgroup129H : Fintype subgroup129H :=
  Fintype.ofFinite subgroup129H

/-- Enumeration of order-`3` generator pairs in `(ZMod 129)ˣ` yields solely `(49, 79)`. -/
theorem listOrder3Triples_129 : listOrder3Triples 129 = [(49, 79)] := rfl

/-- A unit in `(ZMod 129)ˣ` belongs to `subgroup129H` if and only if its canonical residue in
`{0, ..., 128}` is `1`, `49`, or `79`. -/
theorem mem_subgroup129H_iff_val {u : (ZMod 129)ˣ} :
    u ∈ subgroup129H ↔
      (u : ZMod 129).val = 1 ∨ (u : ZMod 129).val = 49 ∨ (u : ZMod 129).val = 79 := by
  have hv1 : (((1 : (ZMod 129)ˣ) : ZMod 129)).val = 1 := rfl
  rw [subgroup129H_def, mem_subgroupOfOrder3Triple_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact Or.inl hv1
    · exact Or.inr (Or.inl (val_unitOfOrder3Left 129 49 79 checkOrder3Triple_129))
    · exact Or.inr (Or.inr (val_unitOfOrder3Right 129 49 79 checkOrder3Triple_129))
  · rintro (h | h | h)
    · exact Or.inl (Units.ext (ZMod.val_injective 129 (h.trans hv1.symm)))
    · exact Or.inr (Or.inl (Units.ext (ZMod.val_injective 129
        (h.trans (val_unitOfOrder3Left 129 49 79 checkOrder3Triple_129).symm))))
    · exact Or.inr (Or.inr (Units.ext (ZMod.val_injective 129
        (h.trans (val_unitOfOrder3Right 129 49 79 checkOrder3Triple_129).symm))))

/-- Uniqueness of the order-`3` subgroup in `(ZMod 129)ˣ`: a subgroup `H ≤ (ZMod 129)ˣ` has
cardinality `3` if and only if `H = subgroup129H`. -/
theorem card_eq_three_iff_eq_subgroup129H (H : Subgroup (ZMod 129)ˣ) [Fintype H] :
    Fintype.card H = 3 ↔ H = subgroup129H := by
  rw [order3Subgroup_iff_exists_mem_listOrder3Triples, listOrder3Triples_129]
  simp only [List.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨(49, 79), rfl, checkOrder3Triple_129, rfl⟩

/-- The subgroup `subgroup129H` has cardinality `3`. -/
theorem card_subgroup129H : Fintype.card subgroup129H = 3 :=
  (card_eq_three_iff_eq_subgroup129H subgroup129H).mpr rfl

/-! ### Explicit `42 + 2` Nonzero Orbits and Search-Space Cardinality -/

/-- The `42` size-`3` nonzero orbits of `H = {1, 49, 79}` acting on `ZMod 129`, ordered by their
minimum canonical representative. -/
@[expose] def expectedSize3Orbits129 : List (List ℕ) :=
  [[1, 49, 79], [2, 29, 98], [3, 18, 108], [4, 58, 67], [5, 8, 116], [6, 36, 87],
   [7, 37, 85], [9, 54, 66], [10, 16, 103], [11, 23, 95], [12, 45, 72], [13, 121, 124],
   [14, 41, 74], [15, 24, 90], [17, 53, 59], [19, 28, 82], [20, 32, 77], [21, 111, 126],
   [22, 46, 61], [25, 40, 64], [26, 113, 119], [27, 33, 69], [30, 48, 51], [31, 100, 127],
   [34, 106, 118], [35, 38, 56], [39, 105, 114], [42, 93, 123], [44, 92, 122], [47, 101, 110],
   [50, 80, 128], [52, 97, 109], [55, 88, 115], [57, 84, 117], [60, 96, 102], [62, 71, 125],
   [63, 75, 120], [65, 89, 104], [68, 83, 107], [70, 76, 112], [73, 91, 94], [78, 81, 99]]

/-- The `2` singleton nonzero orbits `{43}` and `{86}` of `H = {1, 49, 79}` acting on
`ZMod 129`. -/
@[expose] def expectedSize1Orbits129 : List (List ℕ) :=
  [[43], [86]]

/-- All `44` nonzero orbits of `H = {1, 49, 79}` on `{1, ..., 128}`, sorted in ascending order of
their minimum elements. -/
@[expose] def expectedOrbits129 : List (List ℕ) :=
  [[1, 49, 79], [2, 29, 98], [3, 18, 108], [4, 58, 67], [5, 8, 116], [6, 36, 87],
   [7, 37, 85], [9, 54, 66], [10, 16, 103], [11, 23, 95], [12, 45, 72], [13, 121, 124],
   [14, 41, 74], [15, 24, 90], [17, 53, 59], [19, 28, 82], [20, 32, 77], [21, 111, 126],
   [22, 46, 61], [25, 40, 64], [26, 113, 119], [27, 33, 69], [30, 48, 51], [31, 100, 127],
   [34, 106, 118], [35, 38, 56], [39, 105, 114], [42, 93, 123], [43], [44, 92, 122],
   [47, 101, 110], [50, 80, 128], [52, 97, 109], [55, 88, 115], [57, 84, 117], [60, 96, 102],
   [62, 71, 125], [63, 75, 120], [65, 89, 104], [68, 83, 107], [70, 76, 112], [73, 91, 94],
   [78, 81, 99], [86]]

/-- The action of `subgroup129H` on `(ZMod 129) \ {0}` has exactly `42` orbits of size `3` and
`2` orbits of size `1`. -/
theorem nonzeroOrbitCount_129 :
    ((nonzeroOrbits 129 subgroup129H).filter fun O ↦ O.card = 3).card = 42 ∧
    ((nonzeroOrbits 129 subgroup129H).filter fun O ↦ O.card = 1).card = 2 := by
  rw [subgroup129H_def, ← fastNonzeroOrbitCount_eq_card_filter checkOrder3Triple_129 3,
    ← fastNonzeroOrbitCount_eq_card_filter checkOrder3Triple_129 1]
  exact ⟨rfl, rfl⟩

/-- The elements `43` and `86` in `ZMod 129` are fixed points of `subgroup129H`, forming the two
singleton nonzero orbits `{43}` and `{86}`. -/
theorem singleton_orbits_129 :
    orbitOfUnitSubgroup subgroup129H (43 : ZMod 129) = {(43 : ZMod 129)} ∧
    orbitOfUnitSubgroup subgroup129H (86 : ZMod 129) = {(86 : ZMod 129)} := by
  rw [subgroup129H_def, orbitOfUnitSubgroup_def, orbitOfUnitSubgroup_def,
    orbitUnion_subgroupOfOrder3Triple, orbitUnion_subgroupOfOrder3Triple]
  decide

/-- Verification of the explicit `44`-orbit decomposition `expectedOrbits129` (`42` size-`3`
orbits and `2` singleton orbits) against `fastNonzeroOrbits 129 49 79`. -/
theorem fastNonzeroOrbits_129 :
    expectedOrbits129.length = 44 ∧
    fastNonzeroOrbits 129 49 79 = expectedOrbits129 ∧
    fastNonzeroOrbitsOfSize 129 49 79 3 = expectedSize3Orbits129 ∧
    fastNonzeroOrbitsOfSize 129 49 79 1 = expectedSize1Orbits129 :=
  ⟨rfl, beq_iff_eq.mp rfl, beq_iff_eq.mp rfl, beq_iff_eq.mp rfl⟩

/-- Exact cardinality `C(2, 2) * C(42, 21) = 538,257,874,440` of the orbit-subset search space
choosing `2` size-`1` orbits and `21` size-`3` orbits (total support size `65 = (129 + 1) / 2`). -/
theorem searchSpaceSize_129 :
    21 * 3 + 2 * 1 = 65 ∧ (129 + 1) / 2 = 65 ∧
      Nat.choose 2 2 * Nat.choose 42 21 = 538257874440 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← Nat.fastChoose_eq_choose, ← Nat.fastChoose_eq_choose]
  rfl

/-! ### Cubic PSD and Multiplier-Orbit Spectrum Reduction -/

/-- Exact mod-`3` nonzero orbit counts for `subgroup129H` acting on `ZMod 129`: the two singleton
orbits `{43}` and `{86}` lie in residue classes `1` and `2` modulo `3`, while the `42` size-`3`
orbits split equally as `14 + 14 + 14` across all three residue classes. -/
theorem orbitCountMod3_129 :
    orbitCountMod3 129 subgroup129H 1 0 = 0 ∧
    orbitCountMod3 129 subgroup129H 1 1 = 1 ∧
    orbitCountMod3 129 subgroup129H 1 2 = 1 ∧
    orbitCountMod3 129 subgroup129H 3 0 = 14 ∧
    orbitCountMod3 129 subgroup129H 3 1 = 14 ∧
    orbitCountMod3 129 subgroup129H 3 2 = 14 := by
  simp only [subgroup129H_def, ← fastOrbitCountMod3_eq_orbitCountMod3 checkOrder3Triple_129]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The sorted list of `subgroup129H`-compatible `PSD(A, 43)` values begins with
`[4, 76, 112, 148, 256, 292, 364, 400]` for both orbit-size profiles `[(1, 2), (3, 21)]` and
`[(1, 1), (3, 21)]`, and both profiles produce the identical candidate set. -/
theorem fastOrbitCompatibleCubicPsd_129_take8 :
    (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).take 8 =
      [4, 76, 112, 148, 256, 292, 364, 400] ∧
    fastOrbitCompatibleCubicPsd 129 49 79 [(1, 1), (3, 21)] =
      fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)] :=
  ⟨rfl, beq_iff_eq.mp rfl⟩

/-- Filtering `cubicPsdSortedSpectrum 129 = [(4, 256), (16, 244), (52, 208), (64, 196), (112, 148)]`
by membership of both entries in `orbitCompatibleCubicPsd 129 subgroup129H [(1, 2), (3, 21)]`
leaves only `[(4, 256), (112, 148)]`, ruling out `(16, 244)`, `(52, 208)`, and `(64, 196)`. -/
theorem cubicPsdSortedSpectrum_129_filter_orbitCompatible :
    (cubicPsdSortedSpectrum 129).filter
      (fun p ↦ (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem p.1 &&
        (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem p.2) =
      [(4, 256), (112, 148)] ∧
    ∀ p ∈ cubicPsdSortedSpectrum 129,
      (p.1 ∈ orbitCompatibleCubicPsd 129 subgroup129H [(1, 2), (3, 21)] ∧
        p.2 ∈ orbitCompatibleCubicPsd 129 subgroup129H [(1, 2), (3, 21)]) ↔
        p = (4, 256) ∨ p = (112, 148) := by
  have hfilt : (cubicPsdSortedSpectrum 129).filter
      (fun p ↦ (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem p.1 &&
        (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem p.2) =
      [(4, 256), (112, 148)] := rfl
  refine ⟨hfilt, fun p hp ↦ ?_⟩
  have helem : ∀ z : ℕ,
      z ∈ fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)] ↔
        (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem z = true := fun z ↦ by
    rw [List.elem_eq_mem, decide_eq_true_eq]
  rw [subgroup129H_def, ← toFinset_fastOrbitCompatibleCubicPsd_eq checkOrder3Triple_129,
    List.mem_toFinset, List.mem_toFinset, helem p.1, helem p.2, ← Bool.and_eq_true]
  calc ((fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem p.1 &&
        (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem p.2) = true
      ↔ p ∈ (cubicPsdSortedSpectrum 129).filter
          (fun q ↦ (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem q.1 &&
            (fastOrbitCompatibleCubicPsd 129 49 79 [(1, 2), (3, 21)]).elem q.2) :=
        ⟨fun hb ↦ List.mem_filter.mpr ⟨hp, hb⟩, fun hm ↦ (List.mem_filter.mp hm).2⟩
    _ ↔ p ∈ [(4, 256), (112, 148)] := by rw [hfilt]
    _ ↔ p = (4, 256) ∨ p = (112, 148) := by simp

private lemma card_eq_one_or_three_of_mem_nonzeroOrbits_129 {O : Finset (ZMod 129)}
    (hO : O ∈ nonzeroOrbits 129 subgroup129H) : O.card = 1 ∨ O.card = 3 := by
  rcases mem_nonzeroOrbits_iff.mp hO with ⟨x, _, rfl⟩
  have hpos : 1 ≤ (orbitOfUnitSubgroup subgroup129H x).card :=
    Finset.one_le_card.mpr ⟨x, self_mem_orbitOfUnitSubgroup subgroup129H x⟩
  have hle : (orbitOfUnitSubgroup subgroup129H x).card ≤ 3 := by
    rw [orbitOfUnitSubgroup_eq_univ_image]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_subgroup129H])
  have hne2 : (orbitOfUnitSubgroup subgroup129H x).card ≠ 2 := fun h2 ↦ by
    have hmem2 : orbitOfUnitSubgroup subgroup129H x ∈
        (nonzeroOrbits 129 subgroup129H).filter (fun Q ↦ Q.card = 2) :=
      Finset.mem_filter.mpr ⟨hO, h2⟩
    have hcard0 : ((nonzeroOrbits 129 subgroup129H).filter fun Q ↦ Q.card = 2).card = 0 := by
      rw [subgroup129H_def, ← fastNonzeroOrbitCount_eq_card_filter checkOrder3Triple_129 2]
      rfl
    exact Finset.card_ne_zero_of_mem hmem2 hcard0
  omega

private lemma cubicPsdNat_mem_compat_129 {𝒪 : Finset (Finset (ZMod 129))}
    (h𝒪 : 𝒪 ⊆ nonzeroOrbits 129 subgroup129H)
    (h1 : (𝒪.filter fun O ↦ O.card = 1).card = 2 ∨ (𝒪.filter fun O ↦ O.card = 1).card = 1)
    (h3 : (𝒪.filter fun O ↦ O.card = 3).card = 21) (posSign : Bool) :
    cubicPsdNat (compressOfEq 3 43 rfl (seqOfZModSupport (𝒪.biUnion id) posSign)) ∈
      orbitCompatibleCubicPsd 129 subgroup129H [(1, 2), (3, 21)] := by
  have hmod : ∀ h ∈ subgroup129H, ((h : (ZMod 129)ˣ) : ZMod 129).val % 3 = 1 := fun h hh ↦ by
    rcases mem_subgroup129H_iff_val.mp hh with hv | hv | hv <;> omega
  have hcov : ∀ O ∈ 𝒪, O.card = 1 ∨ O.card = 3 :=
    fun O hO ↦ card_eq_one_or_three_of_mem_nonzeroOrbits_129 (h𝒪 hO)
  rcases h1 with h1_two | h1_one
  · refine cubicPsdNat_mem_orbitCompatibleCubicPsd (by decide : 0 < 43) (rfl : 129 = 3 * 43)
      subgroup129H hmod h𝒪 [(1, 2), (3, 21)] (by decide) ?_ (fun O hO ↦ by simpa using hcov O hO)
      posSign
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h1_two
    · exact h3
  · have heq_set : orbitCompatibleCubicPsd 129 subgroup129H [(1, 1), (3, 21)] =
        orbitCompatibleCubicPsd 129 subgroup129H [(1, 2), (3, 21)] := by
      rw [subgroup129H_def, ← toFinset_fastOrbitCompatibleCubicPsd_eq checkOrder3Triple_129,
        ← toFinset_fastOrbitCompatibleCubicPsd_eq checkOrder3Triple_129,
        fastOrbitCompatibleCubicPsd_129_take8.2]
    rw [← heq_set]
    refine cubicPsdNat_mem_orbitCompatibleCubicPsd (by decide : 0 < 43) (rfl : 129 = 3 * 43)
      subgroup129H hmod h𝒪 [(1, 1), (3, 21)] (by decide) ?_ (fun O hO ↦ by simpa using hcov O hO)
      posSign
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h1_one
    · exact h3

private lemma mem_pair_of_mem_sorted_and_compat {pa pb : ℕ} {S : Finset ℕ} {L : List (ℕ × ℕ)}
    (hspec : (min pa pb, max pa pb) ∈ L)
    (hfilt : ∀ p ∈ L, (p.1 ∈ S ∧ p.2 ∈ S) ↔ p = (4, 256) ∨ p = (112, 148))
    (ha : pa ∈ S) (hb : pb ∈ S) :
    (min pa pb, max pa pb) ∈ ({(4, 256), (112, 148)} : Finset (ℕ × ℕ)) := by
  have hmin : min pa pb ∈ S := (min_choice pa pb).elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ hb)
  have hmax : max pa pb ∈ S := (max_choice pa pb).elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ hb)
  exact Finset.mem_insert.mpr (((hfilt _ hspec).mp ⟨hmin, hmax⟩).imp id Finset.mem_singleton.mpr)

/-- Soundness of the combined spectrum reduction at length `129`: for any Legendre pair `(a, b)`
built from `𝒪_A, 𝒪_B ⊆ nonzeroOrbits 129 subgroup129H` using `21` orbits of size `3` and either
`2` or `1` orbits of size `1`, the sorted pair of `43`-rd cubic PSD values must belong to
`{(4, 256), (112, 148)}`. -/
theorem mem_reducedSpectrum_129_of_orbit_isLegendrePair
    {𝒪_A 𝒪_B : Finset (Finset (ZMod 129))} {posA posB : Bool}
    (hOA : 𝒪_A ⊆ nonzeroOrbits 129 subgroup129H)
    (hOB : 𝒪_B ⊆ nonzeroOrbits 129 subgroup129H)
    (h1A : (𝒪_A.filter fun O ↦ O.card = 1).card = 2 ∨
      (𝒪_A.filter fun O ↦ O.card = 1).card = 1)
    (h3A : (𝒪_A.filter fun O ↦ O.card = 3).card = 21)
    (h1B : (𝒪_B.filter fun O ↦ O.card = 1).card = 2 ∨
      (𝒪_B.filter fun O ↦ O.card = 1).card = 1)
    (h3B : (𝒪_B.filter fun O ↦ O.card = 3).card = 21)
    (hlp : IsLegendrePair (seqOfZModSupport (𝒪_A.biUnion id) posA)
      (seqOfZModSupport (𝒪_B.biUnion id) posB)) :
    let 𝒜 := compressOfEq 3 43 rfl (seqOfZModSupport (𝒪_A.biUnion id) posA)
    let ℬ := compressOfEq 3 43 rfl (seqOfZModSupport (𝒪_B.biUnion id) posB)
    (min (cubicPsdNat 𝒜) (cubicPsdNat ℬ), max (cubicPsdNat 𝒜) (cubicPsdNat ℬ)) ∈
      ({(4, 256), (112, 148)} : Finset (ℕ × ℕ)) :=
  mem_pair_of_mem_sorted_and_compat
    (min_max_mem_cubicPsdSortedSpectrum_of_isLegendrePair (m := 43) hlp rfl)
    cubicPsdSortedSpectrum_129_filter_orbitCompatible.2
    (cubicPsdNat_mem_compat_129 hOA h1A h3A posA)
    (cubicPsdNat_mem_compat_129 hOB h1B h3B posB)

/-! ### Explicit Length-129 Legendre Pairs, PSD `[148, 112]`, and Order-260 Hadamard Matrices -/

/-- Shared orbit-representative set `I_A` for both explicit length-`129` Legendre pairs. -/
@[expose] def reps129A : List ℕ :=
  [1, 2, 5, 13, 17, 19, 21, 22, 25, 26, 27, 34, 39, 43, 50, 55, 60, 62, 63, 68, 73, 78, 86]

/-- First partner orbit-representative set `I_{B,1}` for `reps129A`. -/
@[expose] def reps129B1 : List ℕ :=
  [1, 3, 11, 12, 13, 17, 21, 26, 31, 34, 35, 42, 43, 47, 50, 52, 57, 60, 62, 68, 70, 78, 86]

/-- Second partner orbit-representative set `I_{B,2}` for `reps129A`. -/
@[expose] def reps129B2 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 10, 11, 12, 17, 19, 20, 21, 22, 27, 30, 34, 43, 50, 57, 70, 73, 86]

/-- Common first `{-1, +1}`-sequence of length `129` generated by `subgroup129H`-orbits of
`reps129A`. -/
noncomputable def seq129A : Fin 129 → ℤ :=
  seqOfZModSupport
    (orbitUnion subgroup129H (reps129A.map (fun x : ℕ ↦ (x : ZMod 129))).toFinset) true

/-- Definitional expansion of `seq129A`. -/
theorem seq129A_def :
    seq129A = seqOfZModSupport
      (orbitUnion subgroup129H (reps129A.map (fun x : ℕ ↦ (x : ZMod 129))).toFinset) true := by rfl

/-- First partner `{-1, +1}`-sequence of length `129` generated by `subgroup129H`-orbits of
`reps129B1`. -/
noncomputable def seq129B1 : Fin 129 → ℤ :=
  seqOfZModSupport
    (orbitUnion subgroup129H (reps129B1.map (fun x : ℕ ↦ (x : ZMod 129))).toFinset) true

/-- Definitional expansion of `seq129B1`. -/
theorem seq129B1_def :
    seq129B1 = seqOfZModSupport
      (orbitUnion subgroup129H (reps129B1.map (fun x : ℕ ↦ (x : ZMod 129))).toFinset) true := by
  rfl

/-- Second partner `{-1, +1}`-sequence of length `129` generated by `subgroup129H`-orbits of
`reps129B2`. -/
noncomputable def seq129B2 : Fin 129 → ℤ :=
  seqOfZModSupport
    (orbitUnion subgroup129H (reps129B2.map (fun x : ℕ ↦ (x : ZMod 129))).toFinset) true

/-- Definitional expansion of `seq129B2`. -/
theorem seq129B2_def :
    seq129B2 = seqOfZModSupport
      (orbitUnion subgroup129H (reps129B2.map (fun x : ℕ ↦ (x : ZMod 129))).toFinset) true := by
  rfl

private lemma length_simpleMap {α β : Type*} (f : α → β) :
    ∀ xs : List α, (simpleMap f xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_simpleMap f xs)

private lemma all_simpleMap {α β : Type*} (f : α → β) (p : β → Bool) :
    ∀ xs : List α, (simpleMap f xs).all p = xs.all (p ∘ f)
  | [] => rfl
  | x :: xs => by simp [simpleMap, all_simpleMap f p xs]

private lemma fastOrbitSeqList_length (ℓ u₁ u₂ : ℕ) (reps : List ℕ) (posSign : Bool) :
    (fastOrbitSeqList ℓ u₁ u₂ reps posSign).length = ℓ := by
  rw [fastOrbitSeqList_def, length_simpleMap, List.length_range]

private lemma fastOrbitSeqList_all_sign (ℓ u₁ u₂ : ℕ) (reps : List ℕ) (posSign : Bool) :
    (fastOrbitSeqList ℓ u₁ u₂ reps posSign).all (fun x ↦ (x == 1) || (x == -1)) = true := by
  rw [fastOrbitSeqList_def, all_simpleMap, List.all_eq_true]
  intro _ _; dsimp only [Function.comp_def]; cases posSign <;> split_ifs <;> rfl

private lemma fastDotIntAux_nil_right (acc : ℤ) :
    ∀ xs : List ℤ, fastDotIntAux acc xs [] = acc
  | [] | _ :: _ => rfl

private lemma fastDotIntAux_add_acc :
    ∀ (acc : ℤ) (xs ys : List ℤ),
      fastDotIntAux acc xs ys = acc + fastDotIntAux 0 xs ys
  | acc, [], _ => by simp [fastDotIntAux]
  | acc, _ :: _, [] => by simp [fastDotIntAux_nil_right]
  | acc, x :: xs, y :: ys => by
    rw [fastDotIntAux, fastDotIntAux, fastDotIntAux_add_acc (acc + x * y),
      fastDotIntAux_add_acc (0 + x * y)]; omega

private lemma fastDotIntAux_take_drop :
    ∀ (n : ℕ) (acc : ℤ) (xs ys : List ℤ),
      fastDotIntAux acc xs ys =
        fastDotIntAux (fastDotIntAux acc (xs.take n) (ys.take n)) (xs.drop n) (ys.drop n)
  | 0, _, _, _ | _ + 1, _, [], _ => by simp [fastDotIntAux]
  | _ + 1, _, _ :: _, [] => by simp [fastDotIntAux_nil_right]
  | n + 1, acc, x :: xs, y :: ys => by
    simp only [List.take_succ_cons, List.drop_succ_cons, fastDotIntAux]
    exact fastDotIntAux_take_drop n (acc + x * y) xs ys

private def fastHalfDot (n : ℕ) (xs ys : List ℤ) : ℤ :=
  fastDotInt (xs.take n) (ys.take n) + fastDotInt (xs.drop n) (ys.drop n)

private lemma fastHalfDot_eq_fastDotInt (n : ℕ) (xs ys : List ℤ) :
    fastHalfDot n xs ys = fastDotInt xs ys := by
  rw [fastHalfDot, fastDotInt_def, fastDotInt_def, fastDotInt_def,
    fastDotIntAux_take_drop n 0 xs ys,
    fastDotIntAux_add_acc (fastDotIntAux 0 (xs.take n) (ys.take n))]

private def fastQuadDot (xs ys : List ℤ) : ℤ :=
  fastHalfDot 32 (xs.take 64) (ys.take 64) + fastHalfDot 32 (xs.drop 64) (ys.drop 64)

private lemma fastQuadDot_eq_fastDotInt (xs ys : List ℤ) :
    fastQuadDot xs ys = fastDotInt xs ys := by
  rw [fastQuadDot, fastHalfDot_eq_fastDotInt, fastHalfDot_eq_fastDotInt,
    ← fastHalfDot, fastHalfDot_eq_fastDotInt]

private lemma range_add_all (a b : ℕ) (p : ℕ → Bool) :
    (List.range (a + b)).all p =
      ((List.range a).all p && (List.range b).all (fun j ↦ p (a + j))) := by
  rw [List.range_add, List.all_append, List.all_map]; rfl

private def checkShiftChunk16 (start : ℕ) (xs ys : List ℤ) : Bool :=
  (List.range 16).all fun j ↦
    let s := start + j + 1
    fastQuadDot xs (xs.drop s ++ xs.take s) + fastQuadDot ys (ys.drop s ++ ys.take s) == -2

private lemma fastIsLegendrePairBool_of_chunks_129 {xs ys : List ℤ}
    (hlx : xs.length = 129) (hly : ys.length = 129)
    (hsx : xs.all (fun x ↦ (x == 1) || (x == -1)) = true)
    (hsy : ys.all (fun y ↦ (y == 1) || (y == -1)) = true)
    (h0 : checkShiftChunk16 0 xs ys = true) (h16 : checkShiftChunk16 16 xs ys = true)
    (h32 : checkShiftChunk16 32 xs ys = true) (h48 : checkShiftChunk16 48 xs ys = true) :
    fastIsLegendrePairBool xs ys = true := by
  rw [fastIsLegendrePairBool_def, hlx, hly, hsx, hsy]
  simp only [beq_self_eq_true, Bool.true_and, show (129 - 1) / 2 = 32 + 32 from rfl,
    ← fastQuadDot_eq_fastDotInt]
  rw [range_add_all 32 32, show (32 : ℕ) = 16 + 16 from rfl,
    range_add_all 16 16, range_add_all 16 16]
  have eq0 : ((List.range 16).all fun k ↦
      fastQuadDot xs (xs.drop (k + 1) ++ xs.take (k + 1)) +
        fastQuadDot ys (ys.drop (k + 1) ++ ys.take (k + 1)) == -2) =
      checkShiftChunk16 0 xs ys := by simp only [checkShiftChunk16, zero_add]
  have eq16 : ((List.range 16).all fun j ↦
      fastQuadDot xs (xs.drop (16 + j + 1) ++ xs.take (16 + j + 1)) +
        fastQuadDot ys (ys.drop (16 + j + 1) ++ ys.take (16 + j + 1)) == -2) =
      checkShiftChunk16 16 xs ys := rfl
  have eq32 : ((List.range 16).all fun j ↦
      fastQuadDot xs (xs.drop (16 + 16 + j + 1) ++ xs.take (16 + 16 + j + 1)) +
        fastQuadDot ys (ys.drop (16 + 16 + j + 1) ++ ys.take (16 + 16 + j + 1)) == -2) =
      checkShiftChunk16 32 xs ys := rfl
  have eq48 : ((List.range 16).all fun j ↦
      fastQuadDot xs (xs.drop (16 + 16 + (16 + j) + 1) ++ xs.take (16 + 16 + (16 + j) + 1)) +
        fastQuadDot ys (ys.drop (16 + 16 + (16 + j) + 1) ++ ys.take (16 + 16 + (16 + j) + 1)) ==
        -2) = checkShiftChunk16 48 xs ys := by simp only [checkShiftChunk16, ← add_assoc]
  rw [eq0, eq16, eq32, eq48, h0, h16, h32, h48]; rfl

private lemma cert_129_pair1 :
    IsLegendrePair seq129A seq129B1 ∧
      (∀ t ∈ subgroup129H, IsSeqMultiplier seq129A t ∧ IsSeqMultiplier seq129B1 t) ∧
      (twoCirculantHadamard seq129A seq129B1).IsHadamard ∧
      ∀ m (hℓ : 129 = 3 * m),
        cubicPsdNat (compressOfEq 3 m hℓ seq129A) =
          fastCubicPsdSeqList m (fastOrbitSeqList 129 49 79 reps129A true) ∧
        cubicPsdNat (compressOfEq 3 m hℓ seq129B1) =
          fastCubicPsdSeqList m (fastOrbitSeqList 129 49 79 reps129B1 true) := by
  have hcert := fastIsLegendrePairBool_of_chunks_129
    (fastOrbitSeqList_length 129 49 79 reps129A true)
    (fastOrbitSeqList_length 129 49 79 reps129B1 true)
    (fastOrbitSeqList_all_sign 129 49 79 reps129A true)
    (fastOrbitSeqList_all_sign 129 49 79 reps129B1 true) rfl rfl rfl rfl
  simpa only [seq129A_def, seq129B1_def, subgroup129H_def] using
    certify_reps_legendrePair checkOrder3Triple_129 reps129A reps129B1 true hcert

private lemma cert_129_pair2 :
    IsLegendrePair seq129A seq129B2 ∧
      (∀ t ∈ subgroup129H, IsSeqMultiplier seq129A t ∧ IsSeqMultiplier seq129B2 t) ∧
      (twoCirculantHadamard seq129A seq129B2).IsHadamard ∧
      ∀ m (hℓ : 129 = 3 * m),
        cubicPsdNat (compressOfEq 3 m hℓ seq129A) =
          fastCubicPsdSeqList m (fastOrbitSeqList 129 49 79 reps129A true) ∧
        cubicPsdNat (compressOfEq 3 m hℓ seq129B2) =
          fastCubicPsdSeqList m (fastOrbitSeqList 129 49 79 reps129B2 true) := by
  have hcert := fastIsLegendrePairBool_of_chunks_129
    (fastOrbitSeqList_length 129 49 79 reps129A true)
    (fastOrbitSeqList_length 129 49 79 reps129B2 true)
    (fastOrbitSeqList_all_sign 129 49 79 reps129A true)
    (fastOrbitSeqList_all_sign 129 49 79 reps129B2 true) rfl rfl rfl rfl
  simpa only [seq129A_def, seq129B2_def, subgroup129H_def] using
    certify_reps_legendrePair checkOrder3Triple_129 reps129A reps129B2 true hcert

/-- The pair `(seq129A, seq129B1)` is a Legendre pair of length `129`. -/
theorem isLegendrePair_seq129A_seq129B1 : IsLegendrePair seq129A seq129B1 :=
  cert_129_pair1.1

/-- The pair `(seq129A, seq129B2)` is a Legendre pair of length `129`. -/
theorem isLegendrePair_seq129A_seq129B2 : IsLegendrePair seq129A seq129B2 :=
  cert_129_pair2.1

/-- The two partner sequences `seq129B1` and `seq129B2` are distinct, witnessing a multi-partner
family sharing `seq129A`. -/
theorem seq129B1_ne_seq129B2 : seq129B1 ≠ seq129B2 := by
  intro heq
  have hlist : fastOrbitSeqList 129 49 79 reps129B1 true =
      fastOrbitSeqList 129 49 79 reps129B2 true := by
    rw [← ofFn_seqOfZModSupport_orbitUnion_eq checkOrder3Triple_129,
      ← ofFn_seqOfZModSupport_orbitUnion_eq checkOrder3Triple_129,
      ← subgroup129H_def, ← seq129B1_def, ← seq129B2_def, heq]
  have h1 : (fastOrbitSeqList 129 49 79 reps129B1 true).getD 1 0 =
      (fastOrbitSeqList 129 49 79 reps129B2 true).getD 1 0 :=
    congrArg (fun l ↦ l.getD 1 0) hlist
  exact nomatch (rfl : (-1 : ℤ) =
    (fastOrbitSeqList 129 49 79 reps129B1 true).getD 1 0).trans
    (h1.trans (rfl : (fastOrbitSeqList 129 49 79 reps129B2 true).getD 1 0 = 1))

/-- Every element `t ∈ subgroup129H` is a sequence multiplier of `seq129A`, `seq129B1`, and
`seq129B2`. -/
theorem isSeqMultiplier_seq129 :
    ∀ t ∈ subgroup129H,
      IsSeqMultiplier seq129A t ∧ IsSeqMultiplier seq129B1 t ∧ IsSeqMultiplier seq129B2 t :=
  fun t ht ↦ ⟨(cert_129_pair1.2.1 t ht).1, (cert_129_pair1.2.1 t ht).2,
    (cert_129_pair2.2.1 t ht).2⟩

/-- The two-circulant construction applied to `(seq129A, seq129B1)` yields a Hadamard matrix of
order `2 * 129 + 2 = 260`. -/
theorem isHadamard_twoCirculantHadamard_seq129A_seq129B1 :
    (twoCirculantHadamard seq129A seq129B1).IsHadamard :=
  cert_129_pair1.2.2.1

/-- The two-circulant construction applied to `(seq129A, seq129B2)` yields a Hadamard matrix of
order `2 * 129 + 2 = 260`. -/
theorem isHadamard_twoCirculantHadamard_seq129A_seq129B2 :
    (twoCirculantHadamard seq129A seq129B2).IsHadamard :=
  cert_129_pair2.2.2.1

/-- Exact `43`-rd power spectral density evaluations `PSD(A, 43) = 148`, `PSD(B_1, 43) = 112`,
and `PSD(B_2, 43) = 112` for both certified length-`129` Legendre pairs. -/
theorem psd_seq129_43 :
    psd seq129A 43 = 148 ∧ psd seq129B1 43 = 112 ∧ psd seq129B2 43 = 112 := by
  have hcub1 := cert_129_pair1.2.2.2 43 rfl
  have hcub2 := cert_129_pair2.2.2.2 43 rfl
  have hcA : cubicPsdNat (compressOfEq 3 43 rfl seq129A) = 148 :=
    hcub1.1.trans rfl
  have hcB1 : cubicPsdNat (compressOfEq 3 43 rfl seq129B1) = 112 :=
    hcub1.2.trans rfl
  have hcB2 : cubicPsdNat (compressOfEq 3 43 rfl seq129B2) = 112 :=
    hcub2.2.trans rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [psd_div_three_eq_cubicPsdNat (by decide) (rfl : 129 = 3 * 43), hcA]; norm_num
  · rw [psd_div_three_eq_cubicPsdNat (by decide) (rfl : 129 = 3 * 43), hcB1]; norm_num
  · rw [psd_div_three_eq_cubicPsdNat (by decide) (rfl : 129 = 3 * 43), hcB2]; norm_num

/-- Existence of Legendre pairs of length `129` (in fact two distinct pairs sharing their first
sequence with `[PSD(A, 43), PSD(B, 43)] = [148, 112]`). -/
theorem exists_legendrePair_129 :
    ∃ a b₁ b₂ : Fin 129 → ℤ,
      b₁ ≠ b₂ ∧ IsLegendrePair a b₁ ∧ IsLegendrePair a b₂ ∧
        psd a 43 = 148 ∧ psd b₁ 43 = 112 ∧ psd b₂ 43 = 112 :=
  ⟨seq129A, seq129B1, seq129B2, seq129B1_ne_seq129B2,
    isLegendrePair_seq129A_seq129B1, isLegendrePair_seq129A_seq129B2,
    psd_seq129_43.1, psd_seq129_43.2.1, psd_seq129_43.2.2⟩

/-- Existence of a Hadamard matrix of order `260 = 2 * 129 + 2`. -/
theorem exists_hadamard_260 :
    ∃ H : Matrix (Fin 260) (Fin 260) ℤ, H.IsHadamard :=
  ⟨twoCirculantHadamard seq129A seq129B1, isHadamard_twoCirculantHadamard_seq129A_seq129B1⟩

end Papers.arxiv_2101_03116

end
