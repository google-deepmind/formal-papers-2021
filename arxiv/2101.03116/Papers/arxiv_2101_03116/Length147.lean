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

import Mathlib.Tactic.FinCases

/-!
# Legendre Pairs of Length 147

Formalizes Section 4.3 (``, `main.tex:665-721`) of `arXiv:2101.03116v3` on
Legendre pairs of length $\ell = 147 = 3 \cdot 49$ under standard Lean axioms: uniqueness of the
order-`3` subgroup `H = {1, 67, 79}` of `(ZMod 147)ˣ`, the `50`-orbit decomposition (`48` of size
`3` and `{49}, {98}` of size `1`) and `32`-trillion search space, the combined Algorithm 1 and
Algorithm 2 reduction from `6` candidate PSD pairs to `{(4, 292), (148, 148)}`, and certification
of the explicit `[148, 148]` Legendre pair and all three `[4, 292]` LexRank Legendre pairs.

## Main declarations

- `Papers.arxiv_2101_03116.subgroup147H`, `Papers.arxiv_2101_03116.listOrder3Triples_147`,
  `Papers.arxiv_2101_03116.card_eq_three_iff_eq_subgroup147H`
- `Papers.arxiv_2101_03116.expectedOrbits147`, `Papers.arxiv_2101_03116.fastNonzeroOrbits_147`,
  `Papers.arxiv_2101_03116.card_nonzeroOrbits_147_size_three`,
  `Papers.arxiv_2101_03116.card_nonzeroOrbits_147_size_one`,
  `Papers.arxiv_2101_03116.nonzeroOrbits_147_size_one_eq`,
  `Papers.arxiv_2101_03116.card_nonzeroOrbits_147`,
  `Papers.arxiv_2101_03116.searchSpaceCard_147`
- `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_147_orbitFilter_two`,
  `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_147_orbitFilter_one`,
  `Papers.arxiv_2101_03116.orbitCompatible_cubicPsdSortedSpectrum_147_iff`,
  `Papers.arxiv_2101_03116.mem_reducedSpectrum_147_of_orbit_isLegendrePair`
- `Papers.arxiv_2101_03116.reps147A0`, `Papers.arxiv_2101_03116.reps147B0`,
  `Papers.arxiv_2101_03116.seq147A0`, `Papers.arxiv_2101_03116.seq147B0`,
  `Papers.arxiv_2101_03116.reps147_pair0_toFinset_eq_fastLexChosenReps`,
  `Papers.arxiv_2101_03116.legendrePair_147_148_148`,
  `Papers.arxiv_2101_03116.lexRanks147_4_292`, `Papers.arxiv_2101_03116.seq147A_4_292`,
  `Papers.arxiv_2101_03116.seq147B_4_292`, `Papers.arxiv_2101_03116.legendrePairs_147_4_292`,
  `Papers.arxiv_2101_03116.seq147_4_292_injective`,
  `Papers.arxiv_2101_03116.realizes_both_compatible_psd_147`,
  `Papers.arxiv_2101_03116.exists_legendrePair_147`,
  `Papers.arxiv_2101_03116.exists_hadamard_296`

## Source correspondence

- `arXiv:2101.03116v3`, Section 4.3 (``):
  - `main.tex:672-676`: `subgroup147H`, `listOrder3Triples_147`,
    `card_eq_three_iff_eq_subgroup147H`, `mod_three_subgroup147H`.
  - `main.tex:677-699, 720`: `expectedOrbits147`, `fastNonzeroOrbits_147`,
    `card_nonzeroOrbits_147_size_three`, `card_nonzeroOrbits_147_size_one`,
    `nonzeroOrbits_147_size_one_eq`, `card_nonzeroOrbits_147`, `orbitCountMod3_147`,
    `searchSpaceCard_147`.
  - `main.tex:668-676`: `cubicPsdSortedSpectrum_147_orbitFilter_two`,
    `cubicPsdSortedSpectrum_147_orbitFilter_one`, `orbitCompatible_cubicPsdSortedSpectrum_147_iff`,
    `mem_reducedSpectrum_147_of_orbit_isLegendrePair`.
  - `main.tex:701-719`: `reps147A0`, `reps147B0`, `seq147A0`, `seq147B0`,
    `reps147_pair0_toFinset_eq_fastLexChosenReps`, `legendrePair_147_148_148`, `lexRanks147_4_292`,
    `seq147A_4_292`, `seq147B_4_292`, `legendrePairs_147_4_292`, `seq147_4_292_injective`,
    `realizes_both_compatible_psd_147`, `exists_legendrePair_147`, `exists_hadamard_296`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq PaperLib

/-! ### Unique Order-3 Subgroup `H = {1, 67, 79}` of `(ZMod 147)ˣ` -/

/-- Unique order-`3` subgroup `H = {1, 67, 79}` of `(ZMod 147)ˣ`. -/
@[expose] def subgroup147H : Subgroup (ZMod 147)ˣ := subgroupOfOrder3Triple 147 67 79 (by rfl)

/-- Definitional expansion of `subgroup147H` as `subgroupOfOrder3Triple 147 67 79`. -/
theorem subgroup147H_def : subgroup147H = subgroupOfOrder3Triple 147 67 79 (by rfl) := rfl

/-- Explicit `Fintype` instance on `subgroup147H`. -/
instance instFintypeSubgroup147H : Fintype subgroup147H :=
  instFintypeSubgroupOfOrder3Triple 147 67 79 (by rfl)

/-- The subgroup `subgroup147H` has cardinality `3`. -/
theorem card_subgroup147H : Fintype.card subgroup147H = 3 :=
  card_subgroupOfOrder3Triple 147 67 79 (by rfl)

/-- Exhaustive enumeration confirms `(67, 79)` is the unique order-`3` generator pair in
`(ZMod 147)ˣ`. -/
theorem listOrder3Triples_147 : listOrder3Triples 147 = [(67, 79)] := rfl

/-- A subgroup `H ≤ (ZMod 147)ˣ` has cardinality `3` if and only if `H = subgroup147H`. -/
theorem card_eq_three_iff_eq_subgroup147H (H : Subgroup (ZMod 147)ˣ) [Fintype H] :
    Fintype.card H = 3 ↔ H = subgroup147H := by
  rw [order3Subgroup_iff_exists_mem_listOrder3Triples, listOrder3Triples_147]
  refine ⟨fun ⟨p, hp_mem, _, hH⟩ ↦ ?_, fun hH ↦ ⟨(67, 79), by simp, by rfl, hH⟩⟩
  simp only [List.mem_singleton] at hp_mem; subst hp_mem; exact hH

/-- Every element of `subgroup147H` is congruent to `1` modulo `3`. -/
theorem mod_three_subgroup147H :
    ∀ h ∈ subgroup147H, ((h : (ZMod 147)ˣ) : ZMod 147).val % 3 = 1 :=
  (isCyclic_and_mod_three_of_card_three (ℓ := 147) ⟨49, rfl⟩ subgroup147H card_subgroup147H).2

/-! ### Explicit `50`-Orbit Decomposition and `32`-Trillion Search Space -/

/-- Explicit sorted table of the `50` nonzero orbits of `{1, 67, 79}` acting on `ZMod 147`. -/
@[expose] def expectedOrbits147 : List (List ℕ) :=
  [[1, 67, 79], [2, 11, 134], [3, 54, 90], [4, 22, 121], [5, 41, 101],
   [6, 33, 108], [7, 28, 112], [8, 44, 95], [9, 15, 123], [10, 55, 82],
   [12, 66, 69], [13, 136, 145], [14, 56, 77], [16, 43, 88], [17, 20, 110],
   [18, 30, 99], [19, 31, 97], [21, 42, 84], [23, 53, 71], [24, 132, 138],
   [25, 58, 64], [26, 125, 143], [27, 45, 75], [29, 32, 86], [34, 40, 73],
   [35, 119, 140], [36, 51, 60], [37, 127, 130], [38, 47, 62], [39, 114, 141],
   [46, 106, 142], [48, 117, 129], [49], [50, 116, 128], [52, 103, 139],
   [57, 93, 144], [59, 104, 131], [61, 115, 118], [63, 105, 126], [65, 92, 137],
   [68, 80, 146], [70, 91, 133], [72, 102, 120], [74, 107, 113], [76, 94, 124],
   [78, 81, 135], [83, 89, 122], [85, 100, 109], [87, 96, 111], [98]]

/-- Exact verification that `fastNonzeroOrbits 147 67 79` equals `expectedOrbits147`, with `[49]`
and `[98]` as the two size-`1` orbits and `48` size-`3` orbits. -/
theorem fastNonzeroOrbits_147 :
    fastNonzeroOrbits 147 67 79 = expectedOrbits147 ∧ expectedOrbits147.length = 50 ∧
      fastNonzeroOrbitsOfSize 147 67 79 1 = [[49], [98]] ∧
      (fastThreeOrbitReps 147 67 79).length = 48 :=
  ⟨beq_iff_eq.mp rfl, rfl, rfl, rfl⟩

/-- The subgroup `subgroup147H` induces `48` nonzero orbits of cardinality `3` on `ZMod 147`. -/
theorem card_nonzeroOrbits_147_size_three :
    ((nonzeroOrbits 147 subgroup147H).filter fun O ↦ O.card = 3).card = 48 := by
  rw [subgroup147H_def, ← fastNonzeroOrbitCount_eq_card_filter (by rfl)]; rfl

/-- The subgroup `subgroup147H` induces `2` nonzero orbits of cardinality `1` on `ZMod 147`. -/
theorem card_nonzeroOrbits_147_size_one :
    ((nonzeroOrbits 147 subgroup147H).filter fun O ↦ O.card = 1).card = 2 := by
  rw [subgroup147H_def, ← fastNonzeroOrbitCount_eq_card_filter (by rfl)]; rfl

/-- The two singleton nonzero orbits of `subgroup147H` on `ZMod 147` are `{49}` and `{98}`. -/
theorem nonzeroOrbits_147_size_one_eq :
    (nonzeroOrbits 147 subgroup147H).filter (fun O ↦ O.card = 1) =
      {{(49 : ZMod 147)}, {(98 : ZMod 147)}} := by
  have horb49 : orbitOfUnitSubgroup subgroup147H (49 : ZMod 147) = {(49 : ZMod 147)} := by
    rw [orbitOfUnitSubgroup_def, subgroup147H_def, orbitUnion_subgroupOfOrder3Triple]
    simp [show (67 : ZMod 147) * 49 = 49 by decide, show (79 : ZMod 147) * 49 = 49 by decide]
  have horb98 : orbitOfUnitSubgroup subgroup147H (98 : ZMod 147) = {(98 : ZMod 147)} := by
    rw [orbitOfUnitSubgroup_def, subgroup147H_def, orbitUnion_subgroupOfOrder3Triple]
    simp [show (67 : ZMod 147) * 98 = 98 by decide, show (79 : ZMod 147) * 98 = 98 by decide]
  refine (Finset.eq_of_subset_of_card_le (fun O hO ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hO with rfl | h98
    · exact Finset.mem_filter.mpr ⟨mem_nonzeroOrbits_iff.mpr
        ⟨(49 : ZMod 147), by decide, horb49⟩, Finset.card_singleton _⟩
    · rw [Finset.mem_singleton.mp h98]
      exact Finset.mem_filter.mpr ⟨mem_nonzeroOrbits_iff.mpr
        ⟨(98 : ZMod 147), by decide, horb98⟩, Finset.card_singleton _⟩
  · rw [card_nonzeroOrbits_147_size_one, Finset.card_pair]
    exact fun h ↦ absurd (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self _)) (by decide)

private lemma card_eq_one_or_three_of_mem_nonzeroOrbits_147 {O : Finset (ZMod 147)}
    (hO : O ∈ nonzeroOrbits 147 subgroup147H) : O.card = 1 ∨ O.card = 3 := by
  rcases mem_nonzeroOrbits_iff.mp hO with ⟨x, _, rfl⟩
  have hpos : 1 ≤ (orbitOfUnitSubgroup subgroup147H x).card :=
    Finset.one_le_card.mpr ⟨x, self_mem_orbitOfUnitSubgroup subgroup147H x⟩
  have hle3 : (orbitOfUnitSubgroup subgroup147H x).card ≤ 3 := by
    rw [orbitOfUnitSubgroup_eq_univ_image]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_subgroup147H])
  have hne2 : (orbitOfUnitSubgroup subgroup147H x).card ≠ 2 := fun h2 ↦ by
    have hcard2 : ((nonzeroOrbits 147 subgroup147H).filter fun U ↦ U.card = 2).card = 0 := by
      rw [subgroup147H_def, ← fastNonzeroOrbitCount_eq_card_filter (by rfl)]; rfl
    have hmem2 : orbitOfUnitSubgroup subgroup147H x ∈
        (nonzeroOrbits 147 subgroup147H).filter fun U ↦ U.card = 2 :=
      Finset.mem_filter.mpr ⟨hO, h2⟩
    rw [Finset.card_eq_zero] at hcard2; simp [hcard2] at hmem2
  omega

/-- The subgroup `subgroup147H` has `50` nonzero orbits on `ZMod 147`. -/
theorem card_nonzeroOrbits_147 : (nonzeroOrbits 147 subgroup147H).card = 50 := by
  let F₁ := (nonzeroOrbits 147 subgroup147H).filter fun O ↦ O.card = 1
  let F₃ := (nonzeroOrbits 147 subgroup147H).filter fun O ↦ O.card = 3
  have hunion : nonzeroOrbits 147 subgroup147H = F₁ ∪ F₃ := by
    ext O; simp only [F₁, F₃, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ (card_eq_one_or_three_of_mem_nonzeroOrbits_147 h).elim
      (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h3 ↦ Or.inr ⟨h, h3⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint F₁ F₃ := Finset.disjoint_left.mpr fun O h1 h3 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_nonzeroOrbits_147_size_one,
    card_nonzeroOrbits_147_size_three]

/-- Exact modulo-`3` orbit counts `orbitCountMod3 147 subgroup147H s j` for sizes `s ∈ {1, 3}`. -/
theorem orbitCountMod3_147 :
    orbitCountMod3 147 subgroup147H 1 0 = 0 ∧ orbitCountMod3 147 subgroup147H 1 1 = 1 ∧
    orbitCountMod3 147 subgroup147H 1 2 = 1 ∧ orbitCountMod3 147 subgroup147H 3 0 = 16 ∧
    orbitCountMod3 147 subgroup147H 3 1 = 16 ∧ orbitCountMod3 147 subgroup147H 3 2 = 16 := by
  have h147 : checkOrder3Triple 147 67 79 = true := by rfl
  simp only [subgroup147H_def, ← fastOrbitCountMod3_eq_orbitCountMod3 h147]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact cardinality `32247603683100` of the search space choosing both size-`1` orbits and `24`
of the `48` size-`3` orbits of `subgroup147H`. -/
theorem searchSpaceCard_147 : Nat.choose 2 2 * Nat.choose 48 24 = 32247603683100 := by
  rw [← Nat.fastChoose_eq_choose, ← Nat.fastChoose_eq_choose]; rfl

/-! ### Orbit-Compatible Reduction of the Length-`147` Cubic PSD Spectrum -/

/-- Filtering `cubicPsdSortedSpectrum 147` by `fastOrbitCompatibleCubicPsd` for `[(1, 2), (3, 24)]`
retains only `(4, 292)` and `(148, 148)`. -/
theorem cubicPsdSortedSpectrum_147_orbitFilter_two :
    (cubicPsdSortedSpectrum 147).filter (fun p ↦
      (fastOrbitCompatibleCubicPsd 147 67 79 [(1, 2), (3, 24)]).elem p.1 &&
      (fastOrbitCompatibleCubicPsd 147 67 79 [(1, 2), (3, 24)]).elem p.2) =
      [(4, 292), (148, 148)] := rfl

/-- Filtering `cubicPsdSortedSpectrum 147` by `fastOrbitCompatibleCubicPsd` for `[(1, 1), (3, 24)]`
likewise retains only `(4, 292)` and `(148, 148)`. -/
theorem cubicPsdSortedSpectrum_147_orbitFilter_one :
    (cubicPsdSortedSpectrum 147).filter (fun p ↦
      (fastOrbitCompatibleCubicPsd 147 67 79 [(1, 1), (3, 24)]).elem p.1 &&
      (fastOrbitCompatibleCubicPsd 147 67 79 [(1, 1), (3, 24)]).elem p.2) =
      [(4, 292), (148, 148)] := rfl

private lemma mem_orbitCompatibleCubicPsd_147_iff (sc : List (ℕ × ℕ)) (P : ℕ) :
    P ∈ orbitCompatibleCubicPsd 147 subgroup147H sc ↔
      (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem P = true := by
  rw [subgroup147H_def, ← toFinset_fastOrbitCompatibleCubicPsd_eq (by rfl),
    List.mem_toFinset, List.elem_eq_mem, decide_eq_true_eq]

private lemma elem_fastOrbitCompatibleCubicPsd_147_flags {sc : List (ℕ × ℕ)}
    (hsc : sc = [(1, 2), (3, 24)] ∨ sc = [(1, 1), (3, 24)]) :
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 4 = true ∧
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 292 = true ∧
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 148 = true ∧
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 28 = false ∧
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 52 = false ∧
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 100 = false ∧
    (fastOrbitCompatibleCubicPsd 147 67 79 sc).elem 124 = false := by
  rcases hsc with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Propositional characterization of orbit-compatible pairs in `cubicPsdSortedSpectrum 147`: for
`sc₁, sc₂ ∈ {[(1, 2), (3, 24)], [(1, 1), (3, 24)]}`, a pair in `cubicPsdSortedSpectrum 147` has
compatible components if and only if it equals `(4, 292)` or `(148, 148)`. -/
theorem orbitCompatible_cubicPsdSortedSpectrum_147_iff {sc₁ sc₂ : List (ℕ × ℕ)}
    (hsc₁ : sc₁ = [(1, 2), (3, 24)] ∨ sc₁ = [(1, 1), (3, 24)])
    (hsc₂ : sc₂ = [(1, 2), (3, 24)] ∨ sc₂ = [(1, 1), (3, 24)]) (p : ℕ × ℕ) :
    (p ∈ cubicPsdSortedSpectrum 147 ∧
      p.1 ∈ orbitCompatibleCubicPsd 147 subgroup147H sc₁ ∧
      p.2 ∈ orbitCompatibleCubicPsd 147 subgroup147H sc₂) ↔
      p = (4, 292) ∨ p = (148, 148) := by
  have hf₁ := elem_fastOrbitCompatibleCubicPsd_147_flags hsc₁
  have hf₂ := elem_fastOrbitCompatibleCubicPsd_147_flags hsc₂
  rw [cubicPsdSortedSpectrum_147, mem_orbitCompatibleCubicPsd_147_iff,
    mem_orbitCompatibleCubicPsd_147_iff]
  refine ⟨fun ⟨hp, hp1, _⟩ ↦ ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · rw [hf₁.2.2.2.1] at hp1; cases hp1
    · rw [hf₁.2.2.2.2.1] at hp1; cases hp1
    · rw [hf₁.2.2.2.2.2.1] at hp1; cases hp1
    · rw [hf₁.2.2.2.2.2.2] at hp1; cases hp1
    · exact Or.inr rfl
  · rintro (rfl | rfl); exacts [⟨by simp, hf₁.1, hf₂.2.1⟩, ⟨by simp, hf₁.2.2.1, hf₂.2.2.1⟩]

/-- Soundness of the combined cubic-spectrum and multiplier-orbit reduction at length `147`: for
any Legendre pair `(a, b)` of length `147 = 3 * 49` formed from orbit families
`𝒪_A, 𝒪_B ⊆ nonzeroOrbits 147 subgroup147H` with size counts in
`{[(1, 2), (3, 24)], [(1, 1), (3, 24)]}`, the sorted cubic PSD pair belongs to
`{(4, 292), (148, 148)}`. -/
theorem mem_reducedSpectrum_147_of_orbit_isLegendrePair
    {𝒪_A 𝒪_B : Finset (Finset (ZMod 147))}
    (h𝒪_A : 𝒪_A ⊆ nonzeroOrbits 147 subgroup147H) (h𝒪_B : 𝒪_B ⊆ nonzeroOrbits 147 subgroup147H)
    {scA scB : List (ℕ × ℕ)}
    (hscA : scA = [(1, 2), (3, 24)] ∨ scA = [(1, 1), (3, 24)])
    (hscB : scB = [(1, 2), (3, 24)] ∨ scB = [(1, 1), (3, 24)])
    (hcountA : ∀ p ∈ scA, (𝒪_A.filter fun O ↦ O.card = p.1).card = p.2)
    (hcountB : ∀ p ∈ scB, (𝒪_B.filter fun O ↦ O.card = p.1).card = p.2)
    {posSignA posSignB : Bool} {a b : Fin 147 → ℤ}
    (ha : a = seqOfZModSupport (𝒪_A.biUnion id) posSignA)
    (hb : b = seqOfZModSupport (𝒪_B.biUnion id) posSignB) (hlp : IsLegendrePair a b) :
    let hℓ : 147 = 3 * 49 := rfl
    (min (cubicPsdNat (compressOfEq 3 49 hℓ a)) (cubicPsdNat (compressOfEq 3 49 hℓ b)),
      max (cubicPsdNat (compressOfEq 3 49 hℓ a)) (cubicPsdNat (compressOfEq 3 49 hℓ b))) ∈
      ({(4, 292), (148, 148)} : Finset (ℕ × ℕ)) := by
  dsimp only; have hℓ : 147 = 3 * 49 := rfl
  have hmem : ∀ {𝒪 : Finset (Finset (ZMod 147))} {sc : List (ℕ × ℕ)} (s : Bool) (u : Fin 147 → ℤ),
      𝒪 ⊆ nonzeroOrbits 147 subgroup147H → (sc = [(1, 2), (3, 24)] ∨ sc = [(1, 1), (3, 24)]) →
      (∀ p ∈ sc, (𝒪.filter fun O ↦ O.card = p.1).card = p.2) →
      u = seqOfZModSupport (𝒪.biUnion id) s →
      cubicPsdNat (compressOfEq 3 49 hℓ u) ∈ orbitCompatibleCubicPsd 147 subgroup147H sc := by
    intro 𝒪 sc s u h𝒪 hsc hcnt hu; rw [hu]
    refine cubicPsdNat_mem_orbitCompatibleCubicPsd (by decide) hℓ subgroup147H
      mod_three_subgroup147H h𝒪 sc (by rcases hsc with rfl | rfl <;> decide) hcnt (fun O hO ↦ ?_) s
    have hc := card_eq_one_or_three_of_mem_nonzeroOrbits_147 (h𝒪 hO)
    rcases hsc with rfl | rfl <;> simp [hc]
  have hspec := min_max_mem_cubicPsdSortedSpectrum_of_isLegendrePair hlp hℓ
  have hmemA := hmem posSignA a h𝒪_A hscA hcountA ha
  have hmemB := hmem posSignB b h𝒪_B hscB hcountB hb
  set pa := cubicPsdNat (compressOfEq 3 49 hℓ a); set pb := cubicPsdNat (compressOfEq 3 49 hℓ b)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hle : pa ≤ pb
  · rw [min_eq_left hle, max_eq_right hle] at hspec ⊢
    exact (orbitCompatible_cubicPsdSortedSpectrum_147_iff hscA hscB (pa, pb)).mp
      ⟨hspec, hmemA, hmemB⟩
  · have hle' : pb ≤ pa := Nat.le_of_not_le hle
    rw [min_eq_right hle', max_eq_left hle'] at hspec ⊢
    exact (orbitCompatible_cubicPsdSortedSpectrum_147_iff hscB hscA (pb, pa)).mp
      ⟨hspec, hmemB, hmemA⟩

/-! ### Explicit `[148, 148]` Legendre Pair and Three `[4, 292]` LexRank Pairs -/

private lemma fastDotIntAux_append :
    ∀ (xs₁ ys₁ xs₂ ys₂ : List ℤ) (acc : ℤ), xs₁.length = ys₁.length →
      fastDotIntAux acc (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
        fastDotIntAux (fastDotIntAux acc xs₁ ys₁) xs₂ ys₂
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _, h | [], _ :: _, _, _, _, h => by simp at h
  | x :: xs₁, y :: ys₁, xs₂, ys₂, acc, h =>
    fastDotIntAux_append xs₁ ys₁ xs₂ ys₂ (acc + x * y) (Nat.succ.inj h)

private lemma fastDotIntAux_add_acc :
    ∀ (xs ys : List ℤ) (a b : ℤ), fastDotIntAux (a + b) xs ys = a + fastDotIntAux b xs ys
  | [], _, _, _ | _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, a, b => by
    change fastDotIntAux (a + b + x * y) xs ys = a + fastDotIntAux (b + x * y) xs ys
    rw [add_assoc]; exact fastDotIntAux_add_acc xs ys a (b + x * y)

private lemma split_fastDotInt (m : ℕ) {xs ys : List ℤ} (hlen : xs.length = ys.length) :
    fastDotInt (xs.take m) (ys.take m) + fastDotInt (xs.drop m) (ys.drop m) =
      fastDotInt xs ys := by
  have htake : (xs.take m).length = (ys.take m).length := by simp [hlen]
  change _ = fastDotIntAux 0 xs ys
  conv_rhs => rw [← List.take_append_drop m xs, ← List.take_append_drop m ys]
  rw [fastDotIntAux_append _ _ _ _ 0 htake,
    show fastDotIntAux 0 (xs.take m) (ys.take m) = fastDotInt (xs.take m) (ys.take m) + 0 from
      (add_zero _).symm, fastDotIntAux_add_acc]; rfl

private def dot37 (xs ys : List ℤ) : ℤ :=
  fastDotInt (xs.take 37) (ys.take 37) + fastDotInt (xs.drop 37) (ys.drop 37)

private def dot147 (xs ys : List ℤ) : ℤ :=
  dot37 (xs.take 74) (ys.take 74) + dot37 (xs.drop 74) (ys.drop 74)

private lemma dot147_eq_fastDotInt {xs ys : List ℤ} (hlen : xs.length = ys.length) :
    dot147 xs ys = fastDotInt xs ys := by
  dsimp only [dot147, dot37]
  rw [split_fastDotInt 37 (by simp [hlen]), split_fastDotInt 37 (by simp [hlen])]
  exact split_fastDotInt 74 hlen

private def checkLP147 (xs ys : List ℤ) : Bool :=
  let isSign (x : ℤ) : Bool := (x == 1) || (x == -1)
  let pafOk (k : ℕ) : Bool :=
    let s := k + 1
    dot147 xs (xs.drop s ++ xs.take s) + dot147 ys (ys.drop s ++ ys.take s) == -2
  ((xs.take 74).length == 74) && ((xs.drop 74).length == 73) &&
  ((ys.take 74).length == 74) && ((ys.drop 74).length == 73) &&
  (xs.take 74).all isSign && (xs.drop 74).all isSign &&
  (ys.take 74).all isSign && (ys.drop 74).all isSign &&
  (List.range 37).all pafOk && (List.range 36).all (fun j ↦ pafOk (j + 37))

private lemma fastIsLegendrePairBool_of_checkLP147 {xs ys : List ℤ}
    (h : checkLP147 xs ys = true) : fastIsLegendrePairBool xs ys = true := by
  change ((xs.length == ys.length) && (xs.length % 2 == 1) &&
    xs.all (fun x ↦ (x == 1) || (x == -1)) && ys.all (fun y ↦ (y == 1) || (y == -1)) &&
    (List.range ((xs.length - 1) / 2)).all fun k ↦
      let s := k + 1
      fastDotInt xs (xs.drop s ++ xs.take s) + fastDotInt ys (ys.drop s ++ ys.take s) == -2) = true
  simp only [checkLP147, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨htx, hdx⟩, hty⟩, hdy⟩, hsx1⟩, hsx2⟩, hsy1⟩, hsy2⟩, hp1⟩, hp2⟩
  have hlx : xs.length = 147 := by
    have hl := congrArg List.length (List.take_append_drop 74 xs)
    rw [List.length_append, htx, hdx] at hl; omega
  have hly : ys.length = 147 := by
    have hl := congrArg List.length (List.take_append_drop 74 ys)
    rw [List.length_append, hty, hdy] at hl; omega
  have hallx : xs.all (fun x ↦ (x == 1) || (x == -1)) = true := by
    rw [← List.take_append_drop 74 xs, List.all_append, hsx1, hsx2]; rfl
  have hally : ys.all (fun y ↦ (y == 1) || (y == -1)) = true := by
    rw [← List.take_append_drop 74 ys, List.all_append, hsy1, hsy2]; rfl
  simp only [Bool.and_eq_true, beq_iff_eq, hlx, hly, hallx, hally, List.all_eq_true,
    List.mem_range, true_and]
  intro k hk
  simp only [List.all_eq_true, List.mem_range] at hp1 hp2
  have hzx : xs.length = (xs.drop (k + 1) ++ xs.take (k + 1)).length := by simp [hlx]; omega
  have hzy : ys.length = (ys.drop (k + 1) ++ ys.take (k + 1)).length := by simp [hly]; omega
  rw [← dot147_eq_fastDotInt hzx, ← dot147_eq_fastDotInt hzy]
  by_cases hk37 : k < 37
  · exact beq_iff_eq.mp (hp1 k hk37)
  · have hsub : k - 37 + 37 = k := by omega
    simpa [hsub] using beq_iff_eq.mp (hp2 (k - 37) (by omega))

private def cert147Bool (repsA repsB : List ℕ) (pA pB : ℕ) : Bool :=
  let xs := fastOrbitSeqList 147 67 79 repsA true
  let ys := fastOrbitSeqList 147 67 79 repsB true
  checkLP147 xs ys && (fastCubicPsdSeqList 49 xs == pA) && (fastCubicPsdSeqList 49 ys == pB)

private lemma fastIsLegendrePairBool_of_cert147Bool {repsA repsB : List ℕ} {pA pB : ℕ}
    (h : cert147Bool repsA repsB pA pB = true) :
    fastIsLegendrePairBool (fastOrbitSeqList 147 67 79 repsA true)
        (fastOrbitSeqList 147 67 79 repsB true) = true ∧
      fastCubicPsdSeqList 49 (fastOrbitSeqList 147 67 79 repsA true) = pA ∧
      fastCubicPsdSeqList 49 (fastOrbitSeqList 147 67 79 repsB true) = pB := by
  simp only [cert147Bool, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fastIsLegendrePairBool_of_checkLP147 h.1.1, h.1.2, h.2⟩

private lemma lt_threeOrbitReps_choose_147 {r : ℕ} (h : r < Nat.choose 48 24) :
    r < (fastThreeOrbitReps 147 67 79).length.choose 24 := by
  have hlen : (fastThreeOrbitReps 147 67 79).length = 48 := rfl; rwa [hlen]

/-- Explicit orbit-representative index list `I_A` for the `[148, 148]` Legendre pair. -/
@[expose] def reps147A0 : List ℕ :=
  [1, 2, 3, 5, 7, 8, 10, 14, 16, 17, 19, 21, 27, 35, 38, 39, 49, 52, 57, 61, 70, 72, 74, 83, 87,
   98]

/-- Explicit orbit-representative index list `I_B` for the `[148, 148]` Legendre pair. -/
@[expose] def reps147B0 : List ℕ :=
  [1, 2, 6, 7, 9, 10, 12, 16, 17, 19, 23, 24, 26, 35, 39, 46, 48, 49, 50, 59, 65, 68, 70, 78, 85,
   98]

/-- First `{-1, +1}`-sequence `A` of length `147` generated by `reps147A0`. -/
noncomputable def seq147A0 : Fin 147 → ℤ :=
  seqOfZModSupport
    (orbitUnion subgroup147H (reps147A0.map (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true

/-- Definitional expansion of `seq147A0`. -/
theorem seq147A0_def :
    seq147A0 = seqOfZModSupport
      (orbitUnion subgroup147H (reps147A0.map (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true := by
  rfl

/-- Second `{-1, +1}`-sequence `B` of length `147` generated by `reps147B0`. -/
noncomputable def seq147B0 : Fin 147 → ℤ :=
  seqOfZModSupport
    (orbitUnion subgroup147H (reps147B0.map (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true

/-- Definitional expansion of `seq147B0`. -/
theorem seq147B0_def :
    seq147B0 = seqOfZModSupport
      (orbitUnion subgroup147H (reps147B0.map (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true := by
  rfl

private lemma toFinset_map_eq_of_perm_bool {α : Type*} [DecidableEq α] {l₁ l₂ : List ℕ}
    (h₁ : l₁.all (fun x ↦ l₂.elem x) = true) (h₂ : l₂.all (fun x ↦ l₁.elem x) = true)
    (f : ℕ → α) : (l₁.map f).toFinset = (l₂.map f).toFinset := by
  ext y; simp only [List.mem_toFinset, List.mem_map]
  simp only [List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h₁ h₂
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, h₁ x hx, hfx⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨x, h₂ x hx, hfx⟩⟩

/-- Exact agreement of `(reps147A0, reps147B0)` as `ZMod 147` representative finsets (and sorted
lists) with `fastLexChosenReps 147 67 79 [49, 98] 24` at `(2279447240326, 6981583007090)`. -/
theorem reps147_pair0_toFinset_eq_fastLexChosenReps :
    sortDedupNat (fastLexChosenReps 147 67 79 [49, 98] 24 2279447240326) = reps147A0 ∧
    sortDedupNat (fastLexChosenReps 147 67 79 [49, 98] 24 6981583007090) = reps147B0 ∧
    (reps147A0.map (fun x : ℕ ↦ (x : ZMod 147))).toFinset =
      ((fastLexChosenReps 147 67 79 [49, 98] 24 2279447240326).map
        (fun x : ℕ ↦ (x : ZMod 147))).toFinset ∧
    (reps147B0.map (fun x : ℕ ↦ (x : ZMod 147))).toFinset =
      ((fastLexChosenReps 147 67 79 [49, 98] 24 6981583007090).map
        (fun x : ℕ ↦ (x : ZMod 147))).toFinset :=
  ⟨rfl, rfl, toFinset_map_eq_of_perm_bool rfl rfl _, toFinset_map_eq_of_perm_bool rfl rfl _⟩

/-- Rank bounds `2279447240326 < Nat.choose 48 24` and `6981583007090 < Nat.choose 48 24`. -/
theorem rank147_pair0_lt_choose :
    2279447240326 < Nat.choose 48 24 ∧ 6981583007090 < Nat.choose 48 24 :=
  ⟨lt_choose_of_lt_fastChoose (by decide), lt_choose_of_lt_fastChoose (by decide)⟩

private lemma cert_147_pair0_eval : cert147Bool reps147A0 reps147B0 148 148 = true := rfl

/-- Complete certification of the `[148, 148]` Legendre pair `(seq147A0, seq147B0)` of length
`147`: Legendre-pair property, `subgroup147H`-multiplier invariance, order-`296` two-circulant
Hadamard matrix, lexicographic-rank round-trip `(2279447240326, 6981583007090)`, and exact PSD
values `psd seq147A0 49 = 148` and `psd seq147B0 49 = 148`. -/
theorem legendrePair_147_148_148 :
    IsLegendrePair seq147A0 seq147B0 ∧
      (∀ t ∈ subgroup147H, IsSeqMultiplier seq147A0 t ∧ IsSeqMultiplier seq147B0 t) ∧
      (twoCirculantHadamard seq147A0 seq147B0).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 48 24 2279447240326) = 2279447240326 ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 48 24 6981583007090) = 6981583007090 ∧
      cubicPsdNat (compressOfEq 3 49 rfl seq147A0) = 148 ∧
      cubicPsdNat (compressOfEq 3 49 rfl seq147B0) = 148 ∧
      psd seq147A0 49 = 148 ∧ psd seq147B0 49 = 148 := by
  rcases reps147_pair0_toFinset_eq_fastLexChosenReps with ⟨_, _, hfinA, hfinB⟩
  rcases fastIsLegendrePairBool_of_cert147Bool cert_147_pair0_eval with ⟨hsp0, hcpA0, hcpB0⟩
  have hseqA : fastOrbitSeqList 147 67 79
      (fastLexChosenReps 147 67 79 [49, 98] 24 2279447240326) true =
      fastOrbitSeqList 147 67 79 reps147A0 true := by
    rw [← ofFn_seqOfZModSupport_orbitUnion_eq (by rfl), ← hfinA,
      ofFn_seqOfZModSupport_orbitUnion_eq (by rfl)]
  have hseqB : fastOrbitSeqList 147 67 79
      (fastLexChosenReps 147 67 79 [49, 98] 24 6981583007090) true =
      fastOrbitSeqList 147 67 79 reps147B0 true := by
    rw [← ofFn_seqOfZModSupport_orbitUnion_eq (by rfl), ← hfinB,
      ofFn_seqOfZModSupport_orbitUnion_eq (by rfl)]
  have hbool : fastIsLegendrePairBool
      (fastOrbitSeqList 147 67 79 (fastLexChosenReps 147 67 79 [49, 98] 24 2279447240326) true)
      (fastOrbitSeqList 147 67 79 (fastLexChosenReps 147 67 79 [49, 98] 24 6981583007090) true) =
      true := by rw [hseqA, hseqB]; exact hsp0
  rcases certify_lex_legendrePair (ℓ := 147) (u₁ := 67) (u₂ := 79) (by rfl) [49, 98] 24
      2279447240326 6981583007090 true
      (lt_threeOrbitReps_choose_147 rank147_pair0_lt_choose.1)
      (lt_threeOrbitReps_choose_147 rank147_pair0_lt_choose.2) hbool with
    ⟨hlp, hmul, hhad, _, _, hcub⟩
  have ha_eq : seq147A0 = seqOfZModSupport (orbitUnion subgroup147H
      ((fastLexChosenReps 147 67 79 [49, 98] 24 2279447240326).map
        (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true := by rw [seq147A0_def, hfinA]
  have hb_eq : seq147B0 = seqOfZModSupport (orbitUnion subgroup147H
      ((fastLexChosenReps 147 67 79 [49, 98] 24 6981583007090).map
        (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true := by rw [seq147B0_def, hfinB]
  rw [← subgroup147H_def, ← ha_eq, ← hb_eq] at hlp hmul hhad hcub
  rcases hcub 49 rfl with ⟨hcubA, hcubB⟩
  have hcA : cubicPsdNat (compressOfEq 3 49 rfl seq147A0) = 148 := by rw [hcubA, hseqA, hcpA0]
  have hcB : cubicPsdNat (compressOfEq 3 49 rfl seq147B0) = 148 := by rw [hcubB, hseqB, hcpB0]
  refine ⟨hlp, hmul, hhad,
    Finset.lexRank_fastLexUnrankFinset rank147_pair0_lt_choose.1,
    Finset.lexRank_fastLexUnrankFinset rank147_pair0_lt_choose.2,
    hcA, hcB, ?_, ?_⟩
  · rw [psd_div_three_eq_cubicPsdNat (m := 49) (by decide) rfl seq147A0, hcA]; norm_num
  · rw [psd_div_three_eq_cubicPsdNat (m := 49) (by decide) rfl seq147B0, hcB]; norm_num

/-- Table of the three lexicographic-rank pairs realizing `[PSD(A, 49), PSD(B, 49)] = [4, 292]`
at length `147`. -/
@[expose] def lexRanks147_4_292 : Fin 3 → ℕ × ℕ
  | 0 => (1685512212865, 3612702197526)
  | 1 => (2926263388957, 265692014998)
  | 2 => (4357037511235, 3728601853735)

private def explicitReps147A : Fin 3 → List ℕ
  | 0 => [49, 98, 1, 2, 3, 4, 9, 14, 16, 19, 23, 27, 29, 34, 36, 37, 38, 50, 57, 59, 61, 68, 72,
          76, 78, 87]
  | 1 => [49, 98, 1, 2, 3, 6, 7, 10, 14, 21, 27, 34, 35, 37, 39, 48, 50, 57, 59, 61, 65, 68, 70,
          78, 83, 85]
  | 2 => [49, 98, 1, 2, 4, 5, 7, 9, 10, 14, 18, 19, 23, 24, 35, 38, 46, 48, 50, 52, 57, 59, 63,
          70, 78, 87]

private def explicitReps147B : Fin 3 → List ℕ
  | 0 => [49, 98, 1, 2, 3, 8, 12, 13, 14, 18, 24, 25, 26, 27, 34, 35, 37, 39, 46, 50, 52, 63, 70,
          76, 78, 87]
  | 1 => [49, 98, 1, 2, 3, 4, 5, 6, 9, 12, 13, 16, 18, 23, 24, 27, 29, 35, 38, 39, 48, 59, 65, 70,
          76, 83]
  | 2 => [49, 98, 1, 2, 3, 10, 12, 18, 24, 26, 27, 29, 35, 37, 46, 48, 50, 57, 59, 61, 65, 68, 70,
          72, 83, 87]

private lemma fastLexChosenReps_147_eq (k : Fin 3) :
    fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).1 = explicitReps147A k ∧
    fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).2 = explicitReps147B k := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

private lemma cert_147_4_292_eval0 :
    cert147Bool (explicitReps147A 0) (explicitReps147B 0) 4 292 = true := rfl
private lemma cert_147_4_292_eval1 :
    cert147Bool (explicitReps147A 1) (explicitReps147B 1) 4 292 = true := rfl
private lemma cert_147_4_292_eval2 :
    cert147Bool (explicitReps147A 2) (explicitReps147B 2) 4 292 = true := rfl

/-- Left sequence `A_k` of the `k`-th `[4, 292]` Legendre pair of length `147`. -/
noncomputable def seq147A_4_292 (k : Fin 3) : Fin 147 → ℤ :=
  seqOfZModSupport (orbitUnion subgroup147H
    ((fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).1).map
      (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true

/-- Definitional expansion of `seq147A_4_292`. -/
theorem seq147A_4_292_def (k : Fin 3) :
    seq147A_4_292 k = seqOfZModSupport (orbitUnion subgroup147H
      ((fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).1).map
        (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true := by rfl

/-- Right sequence `B_k` of the `k`-th `[4, 292]` Legendre pair of length `147`. -/
noncomputable def seq147B_4_292 (k : Fin 3) : Fin 147 → ℤ :=
  seqOfZModSupport (orbitUnion subgroup147H
    ((fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).2).map
      (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true

/-- Definitional expansion of `seq147B_4_292`. -/
theorem seq147B_4_292_def (k : Fin 3) :
    seq147B_4_292 k = seqOfZModSupport (orbitUnion subgroup147H
      ((fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).2).map
        (fun x : ℕ ↦ (x : ZMod 147))).toFinset) true := by rfl

/-- Both rank coordinates of `lexRanks147_4_292 k` are strictly bounded by `Nat.choose 48 24`. -/
theorem lexRanks147_4_292_lt_choose (k : Fin 3) :
    (lexRanks147_4_292 k).1 < Nat.choose 48 24 ∧ (lexRanks147_4_292 k).2 < Nat.choose 48 24 := by
  fin_cases k <;>
    exact ⟨lt_choose_of_lt_fastChoose (by decide), lt_choose_of_lt_fastChoose (by decide)⟩

/-- Certification of all three `[4, 292]` Legendre pairs `(seq147A_4_292 k, seq147B_4_292 k)` of
length `147`: Legendre-pair property, `subgroup147H`-multiplier invariance, order-`296`
two-circulant Hadamard matrix, lexicographic-rank round-trip, and exact PSD values
`psd (seq147A_4_292 k) 49 = 4` and `psd (seq147B_4_292 k) 49 = 292`. -/
theorem legendrePairs_147_4_292 (k : Fin 3) :
    IsLegendrePair (seq147A_4_292 k) (seq147B_4_292 k) ∧
      (∀ t ∈ subgroup147H,
        IsSeqMultiplier (seq147A_4_292 k) t ∧ IsSeqMultiplier (seq147B_4_292 k) t) ∧
      (twoCirculantHadamard (seq147A_4_292 k) (seq147B_4_292 k)).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 48 24 (lexRanks147_4_292 k).1) =
        (lexRanks147_4_292 k).1 ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 48 24 (lexRanks147_4_292 k).2) =
        (lexRanks147_4_292 k).2 ∧
      cubicPsdNat (compressOfEq 3 49 rfl (seq147A_4_292 k)) = 4 ∧
      cubicPsdNat (compressOfEq 3 49 rfl (seq147B_4_292 k)) = 292 ∧
      psd (seq147A_4_292 k) 49 = 4 ∧ psd (seq147B_4_292 k) 49 = 292 := by
  rcases fastLexChosenReps_147_eq k with ⟨hrA, hrB⟩
  have hcertB : cert147Bool (explicitReps147A k) (explicitReps147B k) 4 292 = true := by
    fin_cases k
    · exact cert_147_4_292_eval0
    · exact cert_147_4_292_eval1
    · exact cert_147_4_292_eval2
  rcases fastIsLegendrePairBool_of_cert147Bool hcertB with ⟨hsp, hcpA, hcpB⟩
  have hbool : fastIsLegendrePairBool
      (fastOrbitSeqList 147 67 79
        (fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).1) true)
      (fastOrbitSeqList 147 67 79
        (fastLexChosenReps 147 67 79 [49, 98] 24 (lexRanks147_4_292 k).2) true) = true := by
    rw [hrA, hrB]; exact hsp
  rcases certify_lex_legendrePair (ℓ := 147) (u₁ := 67) (u₂ := 79) (by rfl) [49, 98] 24
      (lexRanks147_4_292 k).1 (lexRanks147_4_292 k).2 true
      (lt_threeOrbitReps_choose_147 (lexRanks147_4_292_lt_choose k).1)
      (lt_threeOrbitReps_choose_147 (lexRanks147_4_292_lt_choose k).2) hbool with
    ⟨hlp, hmul, hhad, _, _, hcub⟩
  rw [← subgroup147H_def, ← seq147A_4_292_def k, ← seq147B_4_292_def k] at hlp hmul hhad hcub
  rcases hcub 49 rfl with ⟨hcubA, hcubB⟩
  have hcA : cubicPsdNat (compressOfEq 3 49 rfl (seq147A_4_292 k)) = 4 := by
    rw [hcubA, hrA, hcpA]
  have hcB : cubicPsdNat (compressOfEq 3 49 rfl (seq147B_4_292 k)) = 292 := by
    rw [hcubB, hrB, hcpB]
  refine ⟨hlp, hmul, hhad,
    Finset.lexRank_fastLexUnrankFinset (lexRanks147_4_292_lt_choose k).1,
    Finset.lexRank_fastLexUnrankFinset (lexRanks147_4_292_lt_choose k).2,
    hcA, hcB, ?_, ?_⟩
  · rw [psd_div_three_eq_cubicPsdNat (m := 49) (by decide) rfl (seq147A_4_292 k), hcA]; norm_num
  · rw [psd_div_three_eq_cubicPsdNat (m := 49) (by decide) rfl (seq147B_4_292 k), hcB]; norm_num

/-- The three `[4, 292]` Legendre pairs `(seq147A_4_292 k, seq147B_4_292 k)` are pairwise distinct
as sequence pairs on `Fin 147`. -/
theorem seq147_4_292_injective :
    Function.Injective (fun k : Fin 3 ↦ (seq147A_4_292 k, seq147B_4_292 k)) := by
  intro i j hij
  have ha : (List.ofFn (seq147A_4_292 i)).take 10 = (List.ofFn (seq147A_4_292 j)).take 10 :=
    congrArg (fun p ↦ (List.ofFn p.1).take 10) hij
  rw [seq147A_4_292_def, seq147A_4_292_def, subgroup147H_def,
    ofFn_seqOfZModSupport_orbitUnion_eq (by rfl),
    ofFn_seqOfZModSupport_orbitUnion_eq (by rfl),
    (fastLexChosenReps_147_eq i).1, (fastLexChosenReps_147_eq j).1] at ha
  have hbeq : ((fastOrbitSeqList 147 67 79 (explicitReps147A i) true).take 10 ==
    (fastOrbitSeqList 147 67 79 (explicitReps147A j) true).take 10) = true := beq_iff_eq.mpr ha
  fin_cases i <;> fin_cases j <;> first | rfl | cases hbeq

/-- Both orbit-compatible cubic PSD pairs `(4, 292)` and `(148, 148)` at length `147` are realized
by explicit `subgroup147H`-invariant Legendre pairs of length `147`. -/
theorem realizes_both_compatible_psd_147 {p : ℕ × ℕ}
    (hp : p ∈ ({(4, 292), (148, 148)} : Finset (ℕ × ℕ))) :
    ∃ a b : Fin 147 → ℤ, IsLegendrePair a b ∧
      (∀ t ∈ subgroup147H, IsSeqMultiplier a t ∧ IsSeqMultiplier b t) ∧
      cubicPsdNat (compressOfEq 3 49 rfl a) = p.1 ∧
      cubicPsdNat (compressOfEq 3 49 rfl b) = p.2 := by
  rcases Finset.mem_insert.mp hp with rfl | h148
  · rcases legendrePairs_147_4_292 0 with ⟨hlp, hmul, _, _, _, hcA, hcB, _, _⟩
    exact ⟨seq147A_4_292 0, seq147B_4_292 0, hlp, hmul, hcA, hcB⟩
  · rw [Finset.mem_singleton.mp h148]
    rcases legendrePair_147_148_148 with ⟨hlp, hmul, _, _, _, hcA, hcB, _, _⟩
    exact ⟨seq147A0, seq147B0, hlp, hmul, hcA, hcB⟩

/-- Existence of a Legendre pair of length `147`. -/
theorem exists_legendrePair_147 : ∃ a b : Fin 147 → ℤ, IsLegendrePair a b :=
  ⟨seq147A0, seq147B0, legendrePair_147_148_148.1⟩

/-- Existence of an integer Hadamard matrix of order `296 = 2 * 147 + 2`. -/
theorem exists_hadamard_296 : ∃ H : Matrix (Fin 296) (Fin 296) ℤ, H.IsHadamard :=
  ⟨twoCirculantHadamard seq147A0 seq147B0, legendrePair_147_148_148.2.2.1⟩

end Papers.arxiv_2101_03116

end
