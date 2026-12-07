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

public import Papers.arxiv_2101_03116.ConstantPAF
public import Papers.arxiv_2101_03116.OrbitCertification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Legendre Pairs of Length 133 and Order-268 Hadamard Matrices

This module formalizes Section 4.4 (``, `main.tex:724-780`) of `arXiv:2101.03116v3`
on Legendre pairs of length $\ell = 133 = 7 \cdot 19$ under standard Lean axioms:

1. Construction and cardinality of the order-$3$ subgroup $H = \{1, 11, 121\} \le
   (\mathbb{Z} / 133\mathbb{Z})^\times$ (`subgroup133H`), alongside the full list of all four
   order-$3$ subgroups of $(\mathbb{Z} / 133\mathbb{Z})^\times$ (`listOrder3Triples_133`).
2. Decomposition of $(\mathbb{Z} / 133\mathbb{Z}) \setminus \{0\}$ into $44$ orbits of size $3$
   (and $0$ singleton nonzero orbits), together with the combinatorial search-space cardinality
   $\binom{44}{22} = 2{,}104{,}098{,}963{,}720$ (`nonzeroOrbitCount_133`, `searchSpaceCard_133`).
3. Certification of all five explicit LexRank Legendre pairs `(seq133A k, seq133B k)` (`k : Fin 5`)
   encoding the positions of the $-1$ entries (`posSign = false`), their `subgroup133H`-multiplier
   invariance, their pairwise distinctness (`seq133_injective`), the resulting Hadamard matrices of
   order $2 \cdot 133 + 2 = 268$, and their constant-PAF $19$-compressions of length $7$ explaining
   the exact integer decimated PSD values `[176, 92]`, `[92, 176]`, `[36, 232]`, `[92, 176]`, and
   `[92, 176]` at frequencies $19, 38, 57$ via Proposition 1 (`proposition_integer_psd`).
4. Explicit verification of the compressed sequences $\mathcal{A}, \mathcal{B}$, constant PAF
   values, and second power sums for the third and fifth length-$133$ Legendre pairs
   (`pair133_third_compression_psd`, `pair133_fifth_compression_psd`), and existence theorems
   `exists_legendrePair_133` and `exists_hadamard_268`.

## Main declarations

- `Papers.arxiv_2101_03116.subgroup133H`, `Papers.arxiv_2101_03116.listOrder3Triples_133`,
  `Papers.arxiv_2101_03116.mem_subgroup133H_iff_val`,
  `Papers.arxiv_2101_03116.card_subgroup133H`
- `Papers.arxiv_2101_03116.fastNonzeroOrbits_133`,
  `Papers.arxiv_2101_03116.nonzeroOrbitCount_133`,
  `Papers.arxiv_2101_03116.card_nonzeroOrbits_133`,
  `Papers.arxiv_2101_03116.searchSpaceCard_133`
- `Papers.arxiv_2101_03116.lexRanks133`,
  `Papers.arxiv_2101_03116.expectedPsd19Pair133`,
  `Papers.arxiv_2101_03116.seq133A`, `Papers.arxiv_2101_03116.seq133B`,
  `Papers.arxiv_2101_03116.certify_pair133`, `Papers.arxiv_2101_03116.seq133_injective`,
  `Papers.arxiv_2101_03116.pair133_third_compression_psd`,
  `Papers.arxiv_2101_03116.pair133_fifth_compression_psd`,
  `Papers.arxiv_2101_03116.exists_legendrePair_133`,
  `Papers.arxiv_2101_03116.exists_hadamard_268`

## Source correspondence

- `arXiv:2101.03116v3`, Section 4.4 (``, `main.tex:724-780`):
  - Subgroup $H = \{1, 11, 121\} \le \mathbb{Z}_{133}^\star$, $44$ size-$3$ orbits, and search space
    $\binom{44}{22} = 2{,}104{,}098{,}963{,}720$ (`main.tex:727-729`): `subgroup133H`,
    `listOrder3Triples_133`, `fastNonzeroOrbits_133`, `nonzeroOrbitCount_133`,
    `card_nonzeroOrbits_133`, `searchSpaceCard_133`.
  - Five LexRank Legendre pairs encoding $-1$ positions and Hadamard matrices of order $268$
    (`main.tex:729-739`): `lexRanks133`, `seq133A`, `seq133B`, `certify_pair133`,
    `seq133_injective`, `exists_legendrePair_133`, `exists_hadamard_268`.
  - Decimated integer PSD values at $19, 38, 57$ and $19$-compression explanations for pairs 3
    and 5 (`main.tex:741-780`): `expectedPsd19Pair133`, `certify_pair133`,
    `pair133_third_compression_psd`, `pair133_fifth_compression_psd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq PaperLib

/-! ### Order-3 Subgroup `H = {1, 11, 121}` of `(ZMod 133)ˣ` and Its `44` Size-3 Orbits -/

/-- The order-`3` subgroup `H = {1, 11, 121}` of `(ZMod 133)ˣ`. -/
@[expose] def subgroup133H : Subgroup (ZMod 133)ˣ :=
  subgroupOfOrder3Triple 133 11 121 (by rfl)

/-- Definitional expansion of `subgroup133H`. -/
theorem subgroup133H_def :
    subgroup133H = subgroupOfOrder3Triple 133 11 121 (by rfl) := by rfl

/-- Explicit `Fintype` instance on `subgroup133H`. -/
instance instFintypeSubgroup133H : Fintype subgroup133H :=
  instFintypeSubgroupOfOrder3Triple 133 11 121 (by rfl)

/-- The subgroup `subgroup133H` has cardinality `3`. -/
theorem card_subgroup133H : Fintype.card subgroup133H = 3 :=
  card_subgroupOfOrder3Triple 133 11 121 (by rfl)

/-- Enumeration of all order-`3` generator pairs in `(ZMod 133)ˣ`. -/
theorem listOrder3Triples_133 :
    listOrder3Triples 133 = [(11, 121), (30, 102), (39, 58), (64, 106)] := rfl

/-- Membership in `subgroup133H` in terms of canonical residues in `{0, ..., 132}`. -/
theorem mem_subgroup133H_iff_val {u : (ZMod 133)ˣ} :
    u ∈ subgroup133H ↔
      (u : ZMod 133).val = 1 ∨ (u : ZMod 133).val = 11 ∨ (u : ZMod 133).val = 121 := by
  have hv1 : (((1 : (ZMod 133)ˣ) : ZMod 133)).val = 1 := rfl
  rw [subgroup133H_def, mem_subgroupOfOrder3Triple_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl)
    · exact Or.inl hv1
    · exact Or.inr (Or.inl (val_unitOfOrder3Left 133 11 121 (by rfl)))
    · exact Or.inr (Or.inr (val_unitOfOrder3Right 133 11 121 (by rfl)))
  · rintro (h | h | h)
    · exact Or.inl (Units.ext (ZMod.val_injective 133 (h.trans hv1.symm)))
    · exact Or.inr (Or.inl (Units.ext (ZMod.val_injective 133
        (h.trans (val_unitOfOrder3Left 133 11 121 (by rfl)).symm))))
    · exact Or.inr (Or.inr (Units.ext (ZMod.val_injective 133
        (h.trans (val_unitOfOrder3Right 133 11 121 (by rfl)).symm))))

/-- Computable orbit decomposition check: `{1, 11, 121}` induces `44` nonzero orbits on
`ZMod 133`, all of size `3` (`0` singleton orbits). -/
theorem fastNonzeroOrbits_133 :
    (fastNonzeroOrbits 133 11 121).length = 44 ∧
      (fastNonzeroOrbitsOfSize 133 11 121 3).length = 44 ∧
      fastNonzeroOrbitsOfSize 133 11 121 1 = [] ∧
      (fastThreeOrbitReps 133 11 121).length = 44 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The subgroup `subgroup133H` induces `44` nonzero orbits of size `3` and `0` nonzero orbits of
size `1` on `ZMod 133`. -/
theorem nonzeroOrbitCount_133 :
    ((nonzeroOrbits 133 subgroup133H).filter fun O ↦ O.card = 3).card = 44 ∧
      ((nonzeroOrbits 133 subgroup133H).filter fun O ↦ O.card = 1).card = 0 := by
  rw [subgroup133H_def, ← fastNonzeroOrbitCount_eq_card_filter (by rfl) 3,
    ← fastNonzeroOrbitCount_eq_card_filter (by rfl) 1]
  exact ⟨rfl, rfl⟩

private lemma card_eq_three_of_mem_nonzeroOrbits_133 {O : Finset (ZMod 133)}
    (hO : O ∈ nonzeroOrbits 133 subgroup133H) : O.card = 3 := by
  rcases mem_nonzeroOrbits_iff.mp hO with ⟨x, _, rfl⟩
  have hpos : 1 ≤ (orbitOfUnitSubgroup subgroup133H x).card :=
    Finset.one_le_card.mpr ⟨x, self_mem_orbitOfUnitSubgroup subgroup133H x⟩
  have hle : (orbitOfUnitSubgroup subgroup133H x).card ≤ 3 := by
    rw [orbitOfUnitSubgroup_eq_univ_image]
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_subgroup133H])
  have hne1 : (orbitOfUnitSubgroup subgroup133H x).card ≠ 1 := fun h1 ↦ by
    have hmem1 : orbitOfUnitSubgroup subgroup133H x ∈
        (nonzeroOrbits 133 subgroup133H).filter (fun Q ↦ Q.card = 1) :=
      Finset.mem_filter.mpr ⟨hO, h1⟩
    exact Finset.card_ne_zero_of_mem hmem1 nonzeroOrbitCount_133.2
  have hne2 : (orbitOfUnitSubgroup subgroup133H x).card ≠ 2 := fun h2 ↦ by
    have hmem2 : orbitOfUnitSubgroup subgroup133H x ∈
        (nonzeroOrbits 133 subgroup133H).filter (fun Q ↦ Q.card = 2) :=
      Finset.mem_filter.mpr ⟨hO, h2⟩
    have hcard0 : ((nonzeroOrbits 133 subgroup133H).filter fun Q ↦ Q.card = 2).card = 0 := by
      rw [subgroup133H_def, ← fastNonzeroOrbitCount_eq_card_filter (by rfl) 2]
      rfl
    exact Finset.card_ne_zero_of_mem hmem2 hcard0
  omega

/-- Every nonzero orbit of `subgroup133H` has size `3`, giving `44` nonzero orbits in total. -/
theorem card_nonzeroOrbits_133 : (nonzeroOrbits 133 subgroup133H).card = 44 := by
  have hfilt : (nonzeroOrbits 133 subgroup133H).filter (fun O ↦ O.card = 3) =
      nonzeroOrbits 133 subgroup133H :=
    Finset.filter_true_of_mem fun O hO ↦ card_eq_three_of_mem_nonzeroOrbits_133 hO
  rw [← hfilt]; exact nonzeroOrbitCount_133.1

/-- Exact cardinality `C(44, 22) = 2,104,098,963,720` of the search space choosing `22` of the
`44` size-`3` orbits (covering `66 = (133 - 1) / 2` positions of `-1`). -/
theorem searchSpaceCard_133 :
    22 * 3 = 66 ∧ (133 - 1) / 2 = 66 ∧ Nat.choose 44 22 = 2104098963720 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [← Nat.fastChoose_eq_choose]; rfl

/-! ### Five Explicit LexRank Legendre Pairs of Length `133` and Hadamard Matrices of Order `268` -/

/-- Table of the five lexicographic-rank pairs in `{0, ..., Nat.choose 44 22 - 1}` encoding the
`-1`-orbit positions (`posSign = false`) for the five length-`133` Legendre pairs. -/
@[expose] def lexRanks133 : Fin 5 → ℕ × ℕ
  | 0 => (128572618842, 210086022915)
  | 1 => (17644506807, 41167368128)
  | 2 => (179364459458, 27235734754)
  | 3 => (213277890206, 251235525902)
  | 4 => (272147218211, 279717372516)

/-- Expected decimated integer PSD pair `(PSD(A, 19), PSD(B, 19))` at multiples of `19` for each
of the five length-`133` Legendre pairs. -/
@[expose] def expectedPsd19Pair133 : Fin 5 → ℕ × ℕ
  | 0 => (176, 92)
  | 1 => (92, 176)
  | 2 => (36, 232)
  | 3 => (92, 176)
  | 4 => (92, 176)

private def explicitReps133A : Fin 5 → List ℕ
  | 0 => [1, 2, 3, 5, 6, 8, 9, 14, 15, 17, 18, 27, 28, 30, 46, 57, 59, 60, 67, 70, 80, 81]
  | 1 => [1, 2, 3, 4, 5, 6, 9, 15, 16, 17, 19, 24, 27, 28, 30, 34, 36, 47, 56, 60, 68, 80]
  | 2 => [1, 2, 3, 6, 7, 8, 10, 12, 15, 16, 17, 23, 29, 35, 47, 56, 59, 69, 70, 71, 80, 81]
  | 3 => [1, 2, 3, 7, 8, 9, 17, 19, 20, 24, 27, 29, 30, 34, 35, 40, 45, 47, 59, 60, 71, 81]
  | 4 => [1, 2, 4, 5, 6, 12, 17, 18, 19, 24, 27, 29, 30, 36, 40, 46, 48, 56, 58, 59, 69, 70]

private def explicitReps133B : Fin 5 → List ℕ
  | 0 => [1, 2, 3, 7, 8, 9, 10, 12, 18, 23, 24, 27, 28, 30, 46, 47, 57, 67, 68, 69, 80, 81]
  | 1 => [1, 2, 3, 4, 5, 8, 12, 17, 20, 27, 28, 29, 35, 36, 40, 45, 47, 48, 58, 59, 67, 68]
  | 2 => [1, 2, 3, 4, 5, 7, 8, 14, 23, 27, 28, 30, 45, 48, 56, 58, 60, 67, 68, 70, 80, 81]
  | 3 => [1, 2, 4, 5, 6, 7, 9, 10, 15, 16, 27, 28, 36, 46, 48, 56, 57, 58, 69, 71, 80, 81]
  | 4 => [1, 2, 4, 5, 7, 8, 14, 15, 17, 18, 19, 30, 34, 36, 40, 45, 46, 48, 60, 67, 70, 71]

private def masks133 : Fin 5 → ℕ × ℕ
  | 0 => (10632395647987536861400708369340368198216, 6710402667470250178960788433520893485112)
  | 1 => (8622513288678899597628519522750745426624, 7034998509465363424055875984345517192032)
  | 2 => (8113645618081413164271189204609334649112, 10222406734067706198366335582102170360608)
  | 3 => (9323906932096000266582300779397248121400, 9824265887595384353332335438061075638404)
  | 4 => (5738187215935423320129794470233341752260, 9579698845926626898634719151479090354980)

private def maskSeqList133 (mask : ℕ) : List ℤ :=
  simpleMap (fun i ↦ if Nat.testBit mask i then 1 else -1) (List.range 133)

/-- First `{-1, +1}`-sequence `A_k : Fin 133 → ℤ` of the `k`-th explicit length-`133` Legendre
pair, where `lexRanks133 k` encodes the `-1`-orbit positions under `subgroup133H`. -/
noncomputable def seq133A (k : Fin 5) : Fin 133 → ℤ :=
  seqOfZModSupport (orbitUnion subgroup133H
    ((fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).1).map
      (fun x : ℕ ↦ (x : ZMod 133))).toFinset) false

/-- Definitional expansion of `seq133A`. -/
theorem seq133A_def (k : Fin 5) :
    seq133A k = seqOfZModSupport (orbitUnion subgroup133H
      ((fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).1).map
        (fun x : ℕ ↦ (x : ZMod 133))).toFinset) false := by rfl

/-- Second `{-1, +1}`-sequence `B_k : Fin 133 → ℤ` of the `k`-th explicit length-`133` Legendre
pair, where `lexRanks133 k` encodes the `-1`-orbit positions under `subgroup133H`. -/
noncomputable def seq133B (k : Fin 5) : Fin 133 → ℤ :=
  seqOfZModSupport (orbitUnion subgroup133H
    ((fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).2).map
      (fun x : ℕ ↦ (x : ZMod 133))).toFinset) false

/-- Definitional expansion of `seq133B`. -/
theorem seq133B_def (k : Fin 5) :
    seq133B k = seqOfZModSupport (orbitUnion subgroup133H
      ((fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).2).map
        (fun x : ℕ ↦ (x : ZMod 133))).toFinset) false := by rfl

/-- Both rank coordinates of `lexRanks133 k` lie strictly below `Nat.choose 44 22`. -/
theorem lexRanks133_lt_choose (k : Fin 5) :
    (lexRanks133 k).1 < Nat.choose 44 22 ∧ (lexRanks133 k).2 < Nat.choose 44 22 := by
  fin_cases k <;>
    exact ⟨lt_choose_of_lt_fastChoose (by decide), lt_choose_of_lt_fastChoose (by decide)⟩

private lemma lt_threeOrbitReps_choose_133 {r : ℕ} (h : r < Nat.choose 44 22) :
    r < (fastThreeOrbitReps 133 11 121).length.choose 22 := by
  have hlen : (fastThreeOrbitReps 133 11 121).length = 44 := rfl; rwa [hlen]

private lemma fastLexChosenReps_133_eq (k : Fin 5) :
    fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).1 = explicitReps133A k ∧
    fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).2 = explicitReps133B k := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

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

private def dot33 (xs ys : List ℤ) : ℤ :=
  fastDotInt (xs.take 34) (ys.take 34) + fastDotInt (xs.drop 34) (ys.drop 34)

private def dot133 (xs ys : List ℤ) : ℤ :=
  dot33 (xs.take 67) (ys.take 67) + dot33 (xs.drop 67) (ys.drop 67)

private lemma dot133_eq_fastDotInt {xs ys : List ℤ} (hlen : xs.length = ys.length) :
    dot133 xs ys = fastDotInt xs ys := by
  dsimp only [dot133, dot33]
  rw [split_fastDotInt 34 (by simp [hlen]), split_fastDotInt 34 (by simp [hlen])]
  exact split_fastDotInt 67 hlen

private def checkLP133 (xs ys : List ℤ) : Bool :=
  let isSign (x : ℤ) : Bool := (x == 1) || (x == -1)
  let pafOk (k : ℕ) : Bool :=
    let s := k + 1
    dot133 xs (xs.drop s ++ xs.take s) + dot133 ys (ys.drop s ++ ys.take s) == -2
  ((xs.take 67).length == 67) && ((xs.drop 67).length == 66) &&
  ((ys.take 67).length == 67) && ((ys.drop 67).length == 66) &&
  (xs.take 67).all isSign && (xs.drop 67).all isSign &&
  (ys.take 67).all isSign && (ys.drop 67).all isSign &&
  (List.range 33).all pafOk && (List.range 33).all (fun j ↦ pafOk (j + 33))

private lemma fastIsLegendrePairBool_of_checkLP133 {xs ys : List ℤ}
    (h : checkLP133 xs ys = true) : fastIsLegendrePairBool xs ys = true := by
  change ((xs.length == ys.length) && (xs.length % 2 == 1) &&
    xs.all (fun x ↦ (x == 1) || (x == -1)) && ys.all (fun y ↦ (y == 1) || (y == -1)) &&
    (List.range ((xs.length - 1) / 2)).all fun k ↦
      let s := k + 1
      fastDotInt xs (xs.drop s ++ xs.take s) + fastDotInt ys (ys.drop s ++ ys.take s) == -2) = true
  simp only [checkLP133, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨htx, hdx⟩, hty⟩, hdy⟩, hsx1⟩, hsx2⟩, hsy1⟩, hsy2⟩, hp1⟩, hp2⟩
  have hlx : xs.length = 133 := by
    have hl := congrArg List.length (List.take_append_drop 67 xs)
    rw [List.length_append, htx, hdx] at hl; omega
  have hly : ys.length = 133 := by
    have hl := congrArg List.length (List.take_append_drop 67 ys)
    rw [List.length_append, hty, hdy] at hl; omega
  have hallx : xs.all (fun x ↦ (x == 1) || (x == -1)) = true := by
    rw [← List.take_append_drop 67 xs, List.all_append, hsx1, hsx2]; rfl
  have hally : ys.all (fun y ↦ (y == 1) || (y == -1)) = true := by
    rw [← List.take_append_drop 67 ys, List.all_append, hsy1, hsy2]; rfl
  simp only [Bool.and_eq_true, beq_iff_eq, hlx, hly, hallx, hally, List.all_eq_true,
    List.mem_range, true_and]
  intro k hk
  simp only [List.all_eq_true, List.mem_range] at hp1 hp2
  have hzx : xs.length = (xs.drop (k + 1) ++ xs.take (k + 1)).length := by simp [hlx]; omega
  have hzy : ys.length = (ys.drop (k + 1) ++ ys.take (k + 1)).length := by simp [hly]; omega
  rw [← dot133_eq_fastDotInt hzx, ← dot133_eq_fastDotInt hzy]
  by_cases hk33 : k < 33
  · exact beq_iff_eq.mp (hp1 k hk33)
  · have hsub : k - 33 + 33 = k := by omega
    simpa [hsub] using beq_iff_eq.mp (hp2 (k - 33) (by omega))

private def certGoal133 (k : Fin 5) : Prop :=
  let xs := maskSeqList133 (masks133 k).1
  let ys := maskSeqList133 (masks133 k).2
  let cA := listCompressInt 7 19 xs
  let cB := listCompressInt 7 19 ys
  (fastOrbitSeqList 133 11 121 (explicitReps133A k) false == xs) = true ∧
  (fastOrbitSeqList 133 11 121 (explicitReps133B k) false == ys) = true ∧
  checkLP133 xs ys = true ∧
  listIsConstPAFBool cA = true ∧
  listIsConstPAFBool cB = true ∧
  listPowerSumTwoInt cA - listPafInt cA 1 = ((expectedPsd19Pair133 k).1 : ℤ) ∧
  listPowerSumTwoInt cB - listPafInt cB 1 = ((expectedPsd19Pair133 k).2 : ℤ)

private lemma cert133_0 : certGoal133 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma cert133_1 : certGoal133 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma cert133_2 : certGoal133 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma cert133_3 : certGoal133 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma cert133_4 : certGoal133 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete certification of all five explicit LexRank Legendre pairs `(seq133A k, seq133B k)`
of length `133 = 7 * 19`:
- Legendre-pair property `IsLegendrePair (seq133A k) (seq133B k)`;
- `subgroup133H`-multiplier invariance;
- order-`268` two-circulant Hadamard matrix
  `(twoCirculantHadamard (seq133A k) (seq133B k)).IsHadamard`;
- lexicographic-rank round-trip under `Finset.lexRank` to `lexRanks133 k`;
- constant-PAF `19`-compression of length `7`;
- exact integer decimated PSD values at frequencies `19`, `38`, and `57` equal to
  `expectedPsd19Pair133 k` via `proposition_integer_psd`. -/
theorem certify_pair133 (k : Fin 5) :
    IsLegendrePair (seq133A k) (seq133B k) ∧
      (∀ t ∈ subgroup133H, IsSeqMultiplier (seq133A k) t ∧ IsSeqMultiplier (seq133B k) t) ∧
      (twoCirculantHadamard (seq133A k) (seq133B k)).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 44 22 (lexRanks133 k).1) = (lexRanks133 k).1 ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 44 22 (lexRanks133 k).2) = (lexRanks133 k).2 ∧
      (∀ r, 1 ≤ r → r ≤ 3 →
        paf (compressOfEq 7 19 rfl (seq133A k)) r = paf (compressOfEq 7 19 rfl (seq133A k)) 1) ∧
      (∀ r, 1 ≤ r → r ≤ 3 →
        paf (compressOfEq 7 19 rfl (seq133B k)) r = paf (compressOfEq 7 19 rfl (seq133B k)) 1) ∧
      psd (seq133A k) 19 = ((expectedPsd19Pair133 k).1 : ℝ) ∧
      psd (seq133A k) 38 = ((expectedPsd19Pair133 k).1 : ℝ) ∧
      psd (seq133A k) 57 = ((expectedPsd19Pair133 k).1 : ℝ) ∧
      psd (seq133B k) 19 = ((expectedPsd19Pair133 k).2 : ℝ) ∧
      psd (seq133B k) 38 = ((expectedPsd19Pair133 k).2 : ℝ) ∧
      psd (seq133B k) 57 = ((expectedPsd19Pair133 k).2 : ℝ) := by
  have hc : certGoal133 k := by
    fin_cases k
    exacts [cert133_0, cert133_1, cert133_2, cert133_3, cert133_4]
  rcases hc with ⟨hmA, hmB, hlpB, hcpA, hcpB, hpA_val, hpB_val⟩
  rcases fastLexChosenReps_133_eq k with ⟨hrA, hrB⟩
  have eqA : fastOrbitSeqList 133 11 121
      (fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).1) false =
      maskSeqList133 (masks133 k).1 := by rw [hrA]; exact beq_iff_eq.mp hmA
  have eqB : fastOrbitSeqList 133 11 121
      (fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).2) false =
      maskSeqList133 (masks133 k).2 := by rw [hrB]; exact beq_iff_eq.mp hmB
  have hfast : fastIsLegendrePairBool
      (fastOrbitSeqList 133 11 121 (fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).1) false)
      (fastOrbitSeqList 133 11 121 (fastLexChosenReps 133 11 121 [] 22 (lexRanks133 k).2) false) =
      true := by rw [eqA, eqB]; exact fastIsLegendrePairBool_of_checkLP133 hlpB
  rcases certify_lex_legendrePair (ℓ := 133) (u₁ := 11) (u₂ := 121) (by rfl) [] 22
      (lexRanks133 k).1 (lexRanks133 k).2 false
      (lt_threeOrbitReps_choose_133 (lexRanks133_lt_choose k).1)
      (lt_threeOrbitReps_choose_133 (lexRanks133_lt_choose k).2) hfast with
    ⟨hlp, hmul, hhad, hlexA, hlexB, _⟩
  rw [← subgroup133H_def, ← seq133A_def k, ← seq133B_def k] at hlp hmul hhad
  have hofFnA : List.ofFn (seq133A k) = maskSeqList133 (masks133 k).1 := by
    rw [seq133A_def, subgroup133H_def, ofFn_seqOfZModSupport_orbitUnion_eq (by rfl), eqA]
  have hofFnB : List.ofFn (seq133B k) = maskSeqList133 (masks133 k).2 := by
    rw [seq133B_def, subgroup133H_def, ofFn_seqOfZModSupport_orbitUnion_eq (by rfl), eqB]
  have hcA := ofFn_compressOfEq_eq_listCompressInt (n := 7) (m := 19) rfl (seq133A k) hofFnA
  have hcB := ofFn_compressOfEq_eq_listCompressInt (n := 7) (m := 19) rfl (seq133B k) hofFnB
  have hconstA : ∀ r, 1 ≤ r → r ≤ (7 - 1) / 2 →
      paf (compressOfEq 7 19 rfl (seq133A k)) r = paf (compressOfEq 7 19 rfl (seq133A k)) 1 :=
    paf_eq_one_of_listIsConstPAFBool hcA hcpA
  have hconstB : ∀ r, 1 ≤ r → r ≤ (7 - 1) / 2 →
      paf (compressOfEq 7 19 rfl (seq133B k)) r = paf (compressOfEq 7 19 rfl (seq133B k)) 1 :=
    paf_eq_one_of_listIsConstPAFBool hcB hcpB
  obtain ⟨h19A, h19B⟩ := psd_mul_eq_int_of_listIsConstPAFBool hlp (n := 7) (m := 19) rfl
    hofFnA hofFnB hcpA hcpB hpA_val hpB_val (s := 1) (by decide) (by decide)
  obtain ⟨h38A, h38B⟩ := psd_mul_eq_int_of_listIsConstPAFBool hlp (n := 7) (m := 19) rfl
    hofFnA hofFnB hcpA hcpB hpA_val hpB_val (s := 2) (by decide) (by decide)
  obtain ⟨h57A, h57B⟩ := psd_mul_eq_int_of_listIsConstPAFBool hlp (n := 7) (m := 19) rfl
    hofFnA hofFnB hcpA hcpB hpA_val hpB_val (s := 3) (by decide) (by decide)
  simp only [Nat.reduceMul, Int.cast_natCast] at h19A h19B h38A h38B h57A h57B
  exact ⟨hlp, hmul, hhad, hlexA, hlexB, hconstA, hconstB, h19A, h38A, h57A, h19B, h38B, h57B⟩

/-- All five explicit LexRank Legendre pairs `(seq133A k, seq133B k)` are pairwise distinct as
sequence pairs on `Fin 133`. -/
theorem seq133_injective : Function.Injective (fun k : Fin 5 ↦ (seq133A k, seq133B k)) := by
  intro i j hij
  have ha : (List.ofFn (seq133A i)).take 10 = (List.ofFn (seq133A j)).take 10 :=
    congrArg (fun p ↦ (List.ofFn p.1).take 10) hij
  have h1 : ∀ k : Fin 5, List.ofFn (seq133A k) = maskSeqList133 (masks133 k).1 := fun k ↦ by
    have hcert : (fastOrbitSeqList 133 11 121 (explicitReps133A k) false ==
        maskSeqList133 (masks133 k).1) = true := by
      fin_cases k
      exacts [cert133_0.1, cert133_1.1, cert133_2.1, cert133_3.1, cert133_4.1]
    rw [seq133A_def, subgroup133H_def, ofFn_seqOfZModSupport_orbitUnion_eq (by rfl),
      (fastLexChosenReps_133_eq k).1, beq_iff_eq.mp hcert]
  rw [h1 i, h1 j] at ha
  have hbeq : ((maskSeqList133 (masks133 i).1).take 10 ==
    (maskSeqList133 (masks133 j).1).take 10) = true := beq_iff_eq.mpr ha
  fin_cases i <;> fin_cases j <;> first | rfl | cases hbeq

private lemma compress_seq133_eq_of_bool {k : Fin 5} {wA wB : Fin 7 → ℤ}
    (hwA : (listCompressInt 7 19 (maskSeqList133 (masks133 k).1) == List.ofFn wA) = true)
    (hwB : (listCompressInt 7 19 (maskSeqList133 (masks133 k).2) == List.ofFn wB) = true) :
    compressOfEq 7 19 rfl (seq133A k) = wA ∧ compressOfEq 7 19 rfl (seq133B k) = wB := by
  have hmA : (fastOrbitSeqList 133 11 121 (explicitReps133A k) false ==
      maskSeqList133 (masks133 k).1) = true := by
    fin_cases k
    exacts [cert133_0.1, cert133_1.1, cert133_2.1, cert133_3.1, cert133_4.1]
  have hmB : (fastOrbitSeqList 133 11 121 (explicitReps133B k) false ==
      maskSeqList133 (masks133 k).2) = true := by
    fin_cases k
    exacts [cert133_0.2.1, cert133_1.2.1, cert133_2.2.1, cert133_3.2.1, cert133_4.2.1]
  have ha : List.ofFn (seq133A k) = maskSeqList133 (masks133 k).1 := by
    rw [seq133A_def, subgroup133H_def, ofFn_seqOfZModSupport_orbitUnion_eq (by rfl),
      (fastLexChosenReps_133_eq k).1, beq_iff_eq.mp hmA]
  have hb : List.ofFn (seq133B k) = maskSeqList133 (masks133 k).2 := by
    rw [seq133B_def, subgroup133H_def, ofFn_seqOfZModSupport_orbitUnion_eq (by rfl),
      (fastLexChosenReps_133_eq k).2, beq_iff_eq.mp hmB]
  have hcA := (ofFn_compressOfEq_eq_listCompressInt (n := 7) (m := 19) rfl (seq133A k) ha).trans
    (beq_iff_eq.mp hwA)
  have hcB := (ofFn_compressOfEq_eq_listCompressInt (n := 7) (m := 19) rfl (seq133B k) hb).trans
    (beq_iff_eq.mp hwB)
  exact ⟨List.ofFn_injective hcA, List.ofFn_injective hcB⟩

/-- Explicit `19`-compression verification via Proposition 1 (`proposition_integer_psd`) for the
3rd Legendre pair `(seq133A 2, seq133B 2)` of length `133`:
`𝒜 = [1, 1, 1, 1, 1, 1, -5]`, `PAF(𝒜, 1..3) = -5`, `p₂(𝒜) = 31`,
`ℬ = [-1, -1, 5, -1, 5, 5, -11]`, `PAF(ℬ, 1..3) = -33`, `p₂(ℬ) = 199`,
`-5 + (-33) = 2 * (-19)`, and `PSD(A, 19s) = 36`, `PSD(B, 19s) = 232` for `s ∈ {1, 2, 3}`. -/
theorem pair133_third_compression_psd :
    let 𝒜 := compressOfEq 7 19 rfl (seq133A 2)
    let ℬ := compressOfEq 7 19 rfl (seq133B 2)
    𝒜 = ![1, 1, 1, 1, 1, 1, -5] ∧
    ℬ = ![-1, -1, 5, -1, 5, 5, -11] ∧
    (∀ s, 1 ≤ s → s ≤ 3 → paf 𝒜 s = -5 ∧ paf ℬ s = -33) ∧
    paf 𝒜 1 + paf ℬ 1 = 2 * (-19) ∧
    powerSumTwo 𝒜 = 31 ∧ powerSumTwo ℬ = 199 ∧
    (∀ s, 1 ≤ s → s ≤ 3 → psd (seq133A 2) (19 * s) = 36 ∧ psd (seq133B 2) (19 * s) = 232) := by
  dsimp only
  rcases compress_seq133_eq_of_bool (k := 2) (wA := ![1, 1, 1, 1, 1, 1, -5])
    (wB := ![-1, -1, 5, -1, 5, 5, -11]) rfl rfl with ⟨hA, hB⟩
  have hpafA : ∀ s, 1 ≤ s → s ≤ 3 → paf (compressOfEq 7 19 rfl (seq133A 2)) s = -5 := by
    intro s hs₁ hs₂; rw [hA]; interval_cases s <;> decide
  have hpafB : ∀ s, 1 ≤ s → s ≤ 3 → paf (compressOfEq 7 19 rfl (seq133B 2)) s = -33 := by
    intro s hs₁ hs₂; rw [hB]; interval_cases s <;> decide
  have hp2A : powerSumTwo (compressOfEq 7 19 rfl (seq133A 2)) = 31 := by rw [hA]; decide
  have hp2B : powerSumTwo (compressOfEq 7 19 rfl (seq133B 2)) = 199 := by rw [hB]; decide
  refine ⟨hA, hB, fun s hs₁ hs₂ ↦ ⟨hpafA s hs₁ hs₂, hpafB s hs₁ hs₂⟩, ?_, hp2A, hp2B,
    fun s hs₁ hs₂ ↦ ?_⟩
  · rw [hpafA 1 (by omega) (by omega), hpafB 1 (by omega) (by omega)]; ring
  · have hconstA : ∀ r, 1 ≤ r → r ≤ (7 - 1) / 2 →
        paf (compressOfEq 7 19 rfl (seq133A 2)) r =
          paf (compressOfEq 7 19 rfl (seq133A 2)) 1 :=
      fun r hr₁ hr₂ ↦ (hpafA r hr₁ hr₂).trans (hpafA 1 (by omega) (by omega)).symm
    have hconstB : ∀ r, 1 ≤ r → r ≤ (7 - 1) / 2 →
        paf (compressOfEq 7 19 rfl (seq133B 2)) r =
          paf (compressOfEq 7 19 rfl (seq133B 2)) 1 :=
      fun r hr₁ hr₂ ↦ (hpafB r hr₁ hr₂).trans (hpafB 1 (by omega) (by omega)).symm
    obtain ⟨hpsdA, hpsdB, -⟩ := proposition_integer_psd (certify_pair133 2).1 (n := 7) (m := 19)
      rfl hconstA hconstB hs₁ hs₂
    rw [hp2A, hpafA 1 (by omega) (by omega)] at hpsdA
    rw [hp2B, hpafB 1 (by omega) (by omega)] at hpsdB
    norm_num at hpsdA hpsdB
    exact ⟨hpsdA, hpsdB⟩

/-- Explicit `19`-compression verification via Proposition 1 (`proposition_integer_psd`) for the
5th Legendre pair `(seq133A 4, seq133B 4)` of length `133`:
`𝒜 = [1, 1, -3, 1, -3, -3, 7]`, `PAF(𝒜, 1..3) = -13`, `p₂(𝒜) = 79`,
`ℬ = [-5, -5, 5, -5, 5, 5, 1]`, `PAF(ℬ, 1..3) = -25`, `p₂(ℬ) = 151`,
`-13 + (-25) = 2 * (-19)`, and `PSD(A, 19s) = 92`, `PSD(B, 19s) = 176` for `s ∈ {1, 2, 3}`. -/
theorem pair133_fifth_compression_psd :
    let 𝒜 := compressOfEq 7 19 rfl (seq133A 4)
    let ℬ := compressOfEq 7 19 rfl (seq133B 4)
    𝒜 = ![1, 1, -3, 1, -3, -3, 7] ∧
    ℬ = ![-5, -5, 5, -5, 5, 5, 1] ∧
    (∀ s, 1 ≤ s → s ≤ 3 → paf 𝒜 s = -13 ∧ paf ℬ s = -25) ∧
    paf 𝒜 1 + paf ℬ 1 = 2 * (-19) ∧
    powerSumTwo 𝒜 = 79 ∧ powerSumTwo ℬ = 151 ∧
    (∀ s, 1 ≤ s → s ≤ 3 → psd (seq133A 4) (19 * s) = 92 ∧ psd (seq133B 4) (19 * s) = 176) := by
  dsimp only
  rcases compress_seq133_eq_of_bool (k := 4) (wA := ![1, 1, -3, 1, -3, -3, 7])
    (wB := ![-5, -5, 5, -5, 5, 5, 1]) rfl rfl with ⟨hA, hB⟩
  have hpafA : ∀ s, 1 ≤ s → s ≤ 3 → paf (compressOfEq 7 19 rfl (seq133A 4)) s = -13 := by
    intro s hs₁ hs₂; rw [hA]; interval_cases s <;> decide
  have hpafB : ∀ s, 1 ≤ s → s ≤ 3 → paf (compressOfEq 7 19 rfl (seq133B 4)) s = -25 := by
    intro s hs₁ hs₂; rw [hB]; interval_cases s <;> decide
  have hp2A : powerSumTwo (compressOfEq 7 19 rfl (seq133A 4)) = 79 := by rw [hA]; decide
  have hp2B : powerSumTwo (compressOfEq 7 19 rfl (seq133B 4)) = 151 := by rw [hB]; decide
  refine ⟨hA, hB, fun s hs₁ hs₂ ↦ ⟨hpafA s hs₁ hs₂, hpafB s hs₁ hs₂⟩, ?_, hp2A, hp2B,
    fun s hs₁ hs₂ ↦ ?_⟩
  · rw [hpafA 1 (by omega) (by omega), hpafB 1 (by omega) (by omega)]; ring
  · have hconstA : ∀ r, 1 ≤ r → r ≤ (7 - 1) / 2 →
        paf (compressOfEq 7 19 rfl (seq133A 4)) r =
          paf (compressOfEq 7 19 rfl (seq133A 4)) 1 :=
      fun r hr₁ hr₂ ↦ (hpafA r hr₁ hr₂).trans (hpafA 1 (by omega) (by omega)).symm
    have hconstB : ∀ r, 1 ≤ r → r ≤ (7 - 1) / 2 →
        paf (compressOfEq 7 19 rfl (seq133B 4)) r =
          paf (compressOfEq 7 19 rfl (seq133B 4)) 1 :=
      fun r hr₁ hr₂ ↦ (hpafB r hr₁ hr₂).trans (hpafB 1 (by omega) (by omega)).symm
    obtain ⟨hpsdA, hpsdB, -⟩ := proposition_integer_psd (certify_pair133 4).1 (n := 7) (m := 19)
      rfl hconstA hconstB hs₁ hs₂
    rw [hp2A, hpafA 1 (by omega) (by omega)] at hpsdA
    rw [hp2B, hpafB 1 (by omega) (by omega)] at hpsdB
    norm_num at hpsdA hpsdB
    exact ⟨hpsdA, hpsdB⟩

/-- Existence of a Legendre pair of length `133`. -/
theorem exists_legendrePair_133 : ∃ a b : Fin 133 → ℤ, IsLegendrePair a b :=
  ⟨seq133A 0, seq133B 0, (certify_pair133 0).1⟩

/-- Existence of an integer Hadamard matrix of order `268 = 2 * 133 + 2`. -/
theorem exists_hadamard_268 : ∃ H : Matrix (Fin 268) (Fin 268) ℤ, H.IsHadamard :=
  ⟨twoCirculantHadamard (seq133A 0) (seq133B 0), (certify_pair133 0).2.2.1⟩

end Papers.arxiv_2101_03116

end
