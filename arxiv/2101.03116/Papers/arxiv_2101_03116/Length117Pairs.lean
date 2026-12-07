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

public import Papers.arxiv_2101_03116.Length117

import Mathlib.Tactic.FinCases

/-!
# Explicit Legendre Pairs of Length 117 and Order-236 Hadamard Matrices

This module certifies the explicit length-$\ell = 117$ Legendre pairs and order-$236$ Hadamard
matrices constructed from the order-$3$ multiplier subgroups $H_1 = \{1, 16, 22\}$ and
$H_4 = \{1, 61, 94\}$ in `Papers.arxiv_2101_03116.Length117`, proved under standard Lean axioms:

1. Ten explicit $H_1$-invariant Legendre pairs of length $117$, set agreement between
   $(I_{A_k}, I_{B_k})$ and their lexicographic ranks, order-$236$ Hadamard matrices, and cubic
   PSD values $[\mathrm{PSD}(A_k, 39), \mathrm{PSD}(B_k, 39)] = [64, 172]$.
2. Nine explicit $H_4$-invariant Legendre pairs in lexicographic-rank form realizing both
   $[28, 208]$ and $[64, 172]$ from `cubicPsdSortedSpectrum 117`, together with existence of
   Legendre pairs of length $117$ and Hadamard matrices of order $236$.

## Main declarations

- `Papers.arxiv_2101_03116.reps117H1A`, `Papers.arxiv_2101_03116.reps117H1B`,
  `Papers.arxiv_2101_03116.lexRank117H1A`, `Papers.arxiv_2101_03116.lexRank117H1B`,
  `Papers.arxiv_2101_03116.pair117H1A`, `Papers.arxiv_2101_03116.pair117H1B`,
  `Papers.arxiv_2101_03116.reps117H1_toFinset_eq_fastLexChosenReps`,
  `Papers.arxiv_2101_03116.certify_pair117H1`
- `Papers.arxiv_2101_03116.lexRank117H4A`, `Papers.arxiv_2101_03116.lexRank117H4B`,
  `Papers.arxiv_2101_03116.pair117H4A`, `Papers.arxiv_2101_03116.pair117H4B`,
  `Papers.arxiv_2101_03116.certify_pair117H4`,
  `Papers.arxiv_2101_03116.realizes_28_208_and_64_172_117`,
  `Papers.arxiv_2101_03116.exists_legendrePair_117`,
  `Papers.arxiv_2101_03116.exists_hadamard_236`

## Source correspondence

- `arXiv:2101.03116v3`, Section 4.1 (``, `main.tex:441-599`):
  - Section 4.1.1 (``, `main.tex:457-556`, ten explicit $H_1$ pairs and
    `LexRank` encodings): `reps117H1A`, `reps117H1B`, `lexRank117H1A`, `lexRank117H1B`,
    `pair117H1A`, `pair117H1B`, `lexRank_10327421105_encodes_reps117H1A_zero`,
    `reps117H1_toFinset_eq_fastLexChosenReps`, `certify_pair117H1`.
  - Section 4.1.4 (`main.tex:578-599`, nine explicit $H_4$ `LexRank` pairs and existence
    corollaries): `lexRank117H4A`, `lexRank117H4B`, `expectedPsd39Pair117H4`, `pair117H4A`,
    `pair117H4B`, `certify_pair117H4`, `realizes_28_208_and_64_172_117`, `exists_legendrePair_117`,
    `exists_hadamard_236`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq PaperLib

/-! ### Chunked Dot-Product and Bitmask Helpers for Length-`117` Kernel Certification -/

private def maskSeqList (ℓ mask : ℕ) : List ℤ :=
  simpleMap (fun i ↦ if Nat.testBit mask i then 1 else -1) (List.range ℓ)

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

private def dot30 (xs ys : List ℤ) : ℤ :=
  fastDotInt (xs.take 30) (ys.take 30) + fastDotInt (xs.drop 30) (ys.drop 30)

private def dot117 (xs ys : List ℤ) : ℤ :=
  dot30 (xs.take 59) (ys.take 59) + dot30 (xs.drop 59) (ys.drop 59)

private lemma dot117_eq_fastDotInt {xs ys : List ℤ} (hlen : xs.length = ys.length) :
    dot117 xs ys = fastDotInt xs ys := by
  dsimp only [dot117, dot30]
  rw [split_fastDotInt 30 (by simp [hlen]), split_fastDotInt 30 (by simp [hlen])]
  exact split_fastDotInt 59 hlen

private def checkLP117 (xs ys : List ℤ) : Bool :=
  let isSign (x : ℤ) : Bool := (x == 1) || (x == -1)
  let pafOk (k : ℕ) : Bool :=
    let s := k + 1
    dot117 xs (xs.drop s ++ xs.take s) + dot117 ys (ys.drop s ++ ys.take s) == -2
  ((xs.take 59).length == 59) && ((xs.drop 59).length == 58) &&
  ((ys.take 59).length == 59) && ((ys.drop 59).length == 58) &&
  (xs.take 59).all isSign && (xs.drop 59).all isSign &&
  (ys.take 59).all isSign && (ys.drop 59).all isSign &&
  (List.range 29).all pafOk && (List.range 29).all (fun j ↦ pafOk (j + 29))

private lemma fastIsLegendrePairBool_of_checkLP117 {xs ys : List ℤ}
    (h : checkLP117 xs ys = true) : fastIsLegendrePairBool xs ys = true := by
  rw [fastIsLegendrePairBool_def]
  simp only [checkLP117, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨htx, hdx⟩, hty⟩, hdy⟩, hsx1⟩, hsx2⟩, hsy1⟩, hsy2⟩, hp1⟩, hp2⟩
  have hlx : xs.length = 117 := by
    have hl := congrArg List.length (List.take_append_drop 59 xs)
    rw [List.length_append, htx, hdx] at hl; omega
  have hly : ys.length = 117 := by
    have hl := congrArg List.length (List.take_append_drop 59 ys)
    rw [List.length_append, hty, hdy] at hl; omega
  have hallx : xs.all (fun x ↦ (x == 1) || (x == -1)) = true := by
    rw [← List.take_append_drop 59 xs, List.all_append, hsx1, hsx2]; rfl
  have hally : ys.all (fun y ↦ (y == 1) || (y == -1)) = true := by
    rw [← List.take_append_drop 59 ys, List.all_append, hsy1, hsy2]; rfl
  simp only [Bool.and_eq_true, beq_iff_eq, hlx, hly, hallx, hally, List.all_eq_true,
    List.mem_range, true_and]
  intro k hk
  simp only [List.all_eq_true, List.mem_range] at hp1 hp2
  have hzx : xs.length = (xs.drop (k + 1) ++ xs.take (k + 1)).length := by simp [hlx]; omega
  have hzy : ys.length = (ys.drop (k + 1) ++ ys.take (k + 1)).length := by simp [hly]; omega
  rw [← dot117_eq_fastDotInt hzx, ← dot117_eq_fastDotInt hzy]
  by_cases hk29 : k < 29
  · exact beq_iff_eq.mp (hp1 k hk29)
  · have hsub : k - 29 + 29 = k := by omega
    simpa [hsub] using beq_iff_eq.mp (hp2 (k - 29) (by omega))

/-! ### Ten Explicit `H₁` Legendre Pairs and LexRank Equivalence -/

/-- Explicit index sets `I_{A_1}, ..., I_{A_{10}}` encoding the `+1`-orbits of the ten benchmark
`H₁`-invariant Legendre pairs of length `117`. -/
@[expose] def reps117H1A : Fin 10 → List ℕ
  | ⟨0, _⟩ => [1, 3, 4, 7, 8, 13, 14, 17, 19, 24, 28, 29, 36, 39, 40, 47, 51, 56, 63, 78, 95]
  | ⟨1, _⟩ => [1, 4, 8, 10, 12, 18, 20, 29, 34, 35, 36, 39, 40, 47, 56, 57, 58, 63, 73, 78, 95]
  | ⟨2, _⟩ => [1, 2, 4, 6, 7, 8, 10, 14, 18, 29, 34, 36, 39, 47, 51, 56, 63, 73, 78, 79, 95]
  | ⟨3, _⟩ => [2, 3, 6, 7, 9, 19, 21, 26, 29, 34, 39, 40, 41, 47, 56, 58, 63, 73, 78, 79, 95]
  | ⟨4, _⟩ => [2, 3, 9, 10, 17, 18, 19, 20, 25, 34, 36, 39, 41, 47, 56, 57, 58, 73, 78, 79, 95]
  | ⟨5, _⟩ => [1, 2, 4, 5, 6, 8, 13, 17, 18, 19, 21, 34, 36, 39, 40, 41, 47, 51, 56, 73, 78]
  | ⟨6, _⟩ => [2, 5, 6, 7, 8, 10, 13, 17, 18, 20, 21, 36, 39, 40, 41, 51, 58, 73, 78, 79, 95]
  | ⟨7, _⟩ => [3, 4, 5, 7, 8, 18, 21, 24, 25, 28, 29, 34, 39, 40, 41, 42, 47, 56, 73, 78, 95]
  | ⟨8, _⟩ => [1, 2, 4, 6, 7, 9, 10, 12, 13, 14, 18, 28, 29, 34, 35, 39, 41, 42, 56, 78, 95]
  | ⟨9, _⟩ => [1, 2, 5, 7, 8, 9, 19, 20, 24, 29, 35, 36, 39, 40, 51, 58, 63, 73, 78, 79, 95]

/-- Explicit index sets `I_{B_1}, ..., I_{B_{10}}` encoding the `+1`-orbits of the second members
of the ten benchmark `H₁`-invariant Legendre pairs of length `117`. -/
@[expose] def reps117H1B : Fin 10 → List ℕ
  | ⟨0, _⟩ => [2, 5, 7, 9, 13, 14, 18, 19, 20, 24, 34, 36, 39, 40, 42, 47, 56, 58, 73, 78, 79]
  | ⟨1, _⟩ => [3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 26, 28, 39, 40, 41, 47, 56, 78]
  | ⟨2, _⟩ => [2, 3, 5, 7, 10, 12, 13, 14, 20, 24, 26, 28, 34, 36, 39, 40, 41, 47, 56, 63, 78]
  | ⟨3, _⟩ => [1, 2, 3, 4, 5, 14, 17, 18, 25, 26, 29, 35, 36, 39, 40, 56, 57, 58, 63, 73, 78]
  | ⟨4, _⟩ => [1, 2, 4, 8, 9, 13, 14, 17, 21, 26, 29, 39, 40, 42, 56, 57, 58, 63, 73, 78, 95]
  | ⟨5, _⟩ => [2, 4, 7, 8, 9, 10, 13, 18, 24, 25, 29, 35, 39, 40, 51, 56, 63, 73, 78, 79, 95]
  | ⟨6, _⟩ => [3, 4, 5, 7, 10, 14, 17, 18, 26, 28, 29, 35, 36, 39, 40, 41, 57, 63, 78, 79, 95]
  | ⟨7, _⟩ => [3, 9, 14, 17, 19, 21, 25, 28, 29, 34, 35, 39, 40, 47, 51, 57, 58, 73, 78, 79, 95]
  | ⟨8, _⟩ => [5, 6, 8, 9, 10, 13, 14, 19, 20, 25, 28, 34, 36, 39, 41, 51, 56, 58, 63, 73, 78]
  | ⟨9, _⟩ => [5, 7, 9, 10, 13, 14, 17, 20, 21, 26, 28, 35, 39, 40, 42, 56, 57, 63, 78, 79, 95]

/-- Lexicographic ranks in `{0, ..., Nat.choose 38 19 - 1}` of `A_1, ..., A_{10}` under `H₁`. -/
@[expose] def lexRank117H1A : Fin 10 → ℕ
  | ⟨0, _⟩ => 10327421105 | ⟨1, _⟩ => 15300082821 | ⟨2, _⟩ => 5172847060
  | ⟨3, _⟩ => 21265971921 | ⟨4, _⟩ => 22124932714 | ⟨5, _⟩ => 4370665803
  | ⟨6, _⟩ => 24634133277 | ⟨7, _⟩ => 27457918899 | ⟨8, _⟩ => 5218049000
  | ⟨9, _⟩ => 6896605532

/-- Lexicographic ranks in `{0, ..., Nat.choose 38 19 - 1}` of `B_1, ..., B_{10}` under `H₁`. -/
@[expose] def lexRank117H1B : Fin 10 → ℕ
  | ⟨0, _⟩ => 25363140085 | ⟨1, _⟩ => 29082145926 | ⟨2, _⟩ => 20669267508
  | ⟨3, _⟩ => 810444739   | ⟨4, _⟩ => 6023154169  | ⟨5, _⟩ => 24003646556
  | ⟨6, _⟩ => 27568254144 | ⟨7, _⟩ => 31248697558 | ⟨8, _⟩ => 33814036464
  | ⟨9, _⟩ => 34222709639

private def masks117H1 : Fin 10 → ℕ × ℕ
  | ⟨0, _⟩ => (59956646855064852110558288366908621, 24643932157771905172710239243219282)
  | ⟨1, _⟩ => (68034043818492764865565321203453577, 3341805873787091587610503352844276)
  | ⟨2, _⟩ => (80731507788091050672572181560616683, 3504343066985679622512538418690646)
  | ⟨3, _⟩ => (71774287879202638193511565500891494, 27229460039185141452983113353502751)
  | ⟨4, _⟩ => (62842071154250905334674136717263622, 69278716125043988107555147334399371)
  | ⟨5, _⟩ => (33265887158302352505091453621884091, 80487923900870746297321254193076170)
  | ⟨6, _⟩ => (77772337354867637290467465612711666, 50236793530049015944350801533805148)
  | ⟨7, _⟩ => (72067462024688235361050833066263772, 79633451736873413676967674070245636)
  | ⟨8, _⟩ => (49434713058657292721567805420534635, 32416799137703690464604717962786736)
  | ⟨9, _⟩ => (81659232628051447816902448973120979, 46203130206339749252012032074003280)

/-- First sequence `A_k : Fin 117 → ℤ` of the `k`-th explicit `H₁`-invariant Legendre pair of
length `117`, constructed from `reps117H1A k`. -/
noncomputable def pair117H1A (k : Fin 10) : Fin 117 → ℤ :=
  seqOfZModSupport
    (orbitUnion order3Subgroup117H1
      ((reps117H1A k).map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true

/-- Definitional expansion of `pair117H1A`. -/
theorem pair117H1A_def (k : Fin 10) :
    pair117H1A k = seqOfZModSupport
      (orbitUnion order3Subgroup117H1
        ((reps117H1A k).map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true := by rfl

/-- Second sequence `B_k : Fin 117 → ℤ` of the `k`-th explicit `H₁`-invariant Legendre pair of
length `117`, constructed from `reps117H1B k`. -/
noncomputable def pair117H1B (k : Fin 10) : Fin 117 → ℤ :=
  seqOfZModSupport
    (orbitUnion order3Subgroup117H1
      ((reps117H1B k).map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true

/-- Definitional expansion of `pair117H1B`. -/
theorem pair117H1B_def (k : Fin 10) :
    pair117H1B k = seqOfZModSupport
      (orbitUnion order3Subgroup117H1
        ((reps117H1B k).map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true := by rfl

private lemma toFinset_eq_of_mutual_elem_bool {xs ys : List ℕ}
    (h : (xs.all (fun x ↦ ys.elem x) && ys.all (fun y ↦ xs.elem y)) = true) :
    xs.toFinset = ys.toFinset := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
  ext z; simp only [List.mem_toFinset]; exact ⟨fun hz ↦ h.1 z hz, fun hz ↦ h.2 z hz⟩

private lemma map_toFinset_eq_of_toFinset_eq {β : Type*} [DecidableEq β]
    {xs ys : List ℕ} (f : ℕ → β) (h : xs.toFinset = ys.toFinset) :
    (xs.map f).toFinset = (ys.map f).toFinset := by
  ext b; simp only [List.mem_toFinset, List.mem_map]
  constructor <;> rintro ⟨a, ha, rfl⟩
  · exact ⟨a, List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr ha), rfl⟩
  · exact ⟨a, List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr ha), rfl⟩

private lemma fastLexChosenReps_117_H1_eq (r : ℕ) :
    fastLexChosenReps 117 16 22 [39, 78] 19 r =
      [39, 78] ++ (Finset.fastLexUnrankList 38 19 r).map fun idx ↦
        ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 24,
          25, 26, 28, 29, 34, 35, 36, 40, 41, 42, 47, 51, 56, 57, 58, 63, 73, 79, 95] :
          List ℕ).getD idx 0 :=
  congrArg (fun threeReps : List ℕ ↦
    [39, 78] ++ (Finset.fastLexUnrankList 38 19 r).map fun idx ↦ threeReps.getD idx 0)
    fastThreeOrbitReps_117_H1_eq

/-- Explicit unranking verification for `10327421105`: unranking in `Nat.choose 38 19` yields the
`1`-based `19`-subset `[1, 3, 4, 7, 8, 12, 13, 14, 16, 19, 22, 23, 26, 27, 30, 31, 32, 35, 38]`,
indexing into `fastThreeOrbitReps 117 16 22` recovers the `19` size-`3` representatives of
`I_{A_1}`, and adjoining `[39, 78]` recovers `reps117H1A 0` as a finite set. -/
theorem lexRank_10327421105_encodes_reps117H1A_zero :
    (Finset.fastLexUnrankList 38 19 10327421105).map (· + 1) =
        [1, 3, 4, 7, 8, 12, 13, 14, 16, 19, 22, 23, 26, 27, 30, 31, 32, 35, 38] ∧
      (Finset.fastLexUnrankList 38 19 10327421105).map
          (fun idx ↦ (fastThreeOrbitReps 117 16 22).getD idx 0) =
        [1, 3, 4, 7, 8, 13, 14, 17, 19, 24, 28, 29, 36, 40, 47, 51, 56, 63, 95] ∧
      (reps117H1A 0).toFinset = (fastLexChosenReps 117 16 22 [39, 78] 19 10327421105).toFinset := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [fastThreeOrbitReps_117_H1_eq]; exact beq_iff_eq.mp rfl
  · rw [fastLexChosenReps_117_H1_eq]; exact toFinset_eq_of_mutual_elem_bool rfl

/-- Exact set agreement between `(reps117H1A k, reps117H1B k)` and the unranked representative
lists `(fastLexChosenReps 117 16 22 [39, 78] 19 (lexRank117H1A k), ...)` for all `k : Fin 10`. -/
theorem reps117H1_toFinset_eq_fastLexChosenReps (k : Fin 10) :
    ((reps117H1A k).map (fun x : ℕ ↦ (x : ZMod 117))).toFinset =
        ((fastLexChosenReps 117 16 22 [39, 78] 19 (lexRank117H1A k)).map
          (fun x : ℕ ↦ (x : ZMod 117))).toFinset ∧
      ((reps117H1B k).map (fun x : ℕ ↦ (x : ZMod 117))).toFinset =
        ((fastLexChosenReps 117 16 22 [39, 78] 19 (lexRank117H1B k)).map
          (fun x : ℕ ↦ (x : ZMod 117))).toFinset := by
  rw [fastLexChosenReps_117_H1_eq, fastLexChosenReps_117_H1_eq]
  fin_cases k <;>
    exact ⟨map_toFinset_eq_of_toFinset_eq _ (toFinset_eq_of_mutual_elem_bool rfl),
      map_toFinset_eq_of_toFinset_eq _ (toFinset_eq_of_mutual_elem_bool rfl)⟩

/-- Every rank `lexRank117H1A k` lies strictly below `Nat.choose 38 19`. -/
theorem lexRank117H1A_lt_choose (k : Fin 10) : lexRank117H1A k < Nat.choose 38 19 := by
  fin_cases k <;> exact lt_choose_of_lt_fastChoose (by decide)

/-- Every rank `lexRank117H1B k` lies strictly below `Nat.choose 38 19`. -/
theorem lexRank117H1B_lt_choose (k : Fin 10) : lexRank117H1B k < Nat.choose 38 19 := by
  fin_cases k <;> exact lt_choose_of_lt_fastChoose (by decide)

private lemma certify_mask_lex_117 {u₁ u₂ rA rB mA mB pa pb : ℕ}
    (h3 : checkOrder3Triple 117 u₁ u₂ = true)
    (hrA : rA < Nat.choose 38 19) (hrB : rB < Nat.choose 38 19)
    {repsA repsB : List ℕ}
    (hsetA : ((fastLexChosenReps 117 u₁ u₂ [39, 78] 19 rA).map
        (fun x : ℕ ↦ (x : ZMod 117))).toFinset =
      (repsA.map (fun x : ℕ ↦ (x : ZMod 117))).toFinset)
    (hsetB : ((fastLexChosenReps 117 u₁ u₂ [39, 78] 19 rB).map
        (fun x : ℕ ↦ (x : ZMod 117))).toFinset =
      (repsB.map (fun x : ℕ ↦ (x : ZMod 117))).toFinset)
    (hmA : (fastOrbitSeqList 117 u₁ u₂ repsA true == maskSeqList 117 mA) = true)
    (hmB : (fastOrbitSeqList 117 u₁ u₂ repsB true == maskSeqList 117 mB) = true)
    (hcert : checkLP117 (maskSeqList 117 mA) (maskSeqList 117 mB) = true)
    (hpsdA : fastCubicPsdSeqList 39 (maskSeqList 117 mA) = pa)
    (hpsdB : fastCubicPsdSeqList 39 (maskSeqList 117 mB) = pb) :
    let H := subgroupOfOrder3Triple 117 u₁ u₂ h3
    let a := seqOfZModSupport
      (orbitUnion H ((fastLexChosenReps 117 u₁ u₂ [39, 78] 19 rA).map
        (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true
    let b := seqOfZModSupport
      (orbitUnion H ((fastLexChosenReps 117 u₁ u₂ [39, 78] 19 rB).map
        (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true
    IsLegendrePair a b ∧ (∀ t ∈ H, IsSeqMultiplier a t ∧ IsSeqMultiplier b t) ∧
      (twoCirculantHadamard a b).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 38 19 rA) = rA ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 38 19 rB) = rB ∧
      cubicPsdNat (compressOfEq 3 39 rfl a) = pa ∧
      cubicPsdNat (compressOfEq 3 39 rfl b) = pb ∧
      psd a 39 = (pa : ℝ) ∧ psd b 39 = (pb : ℝ) := by
  dsimp only
  rw [hsetA, hsetB]
  have eqA := beq_iff_eq.mp hmA; have eqB := beq_iff_eq.mp hmB
  have hfast : fastIsLegendrePairBool
      (fastOrbitSeqList 117 u₁ u₂ repsA true)
      (fastOrbitSeqList 117 u₁ u₂ repsB true) = true := by
    rw [eqA, eqB]; exact fastIsLegendrePairBool_of_checkLP117 hcert
  rcases certify_reps_legendrePair h3 repsA repsB true hfast with ⟨hlp, hmul, hhad, hcub⟩
  rcases hcub 39 rfl with ⟨hcA, hcB⟩
  set H := subgroupOfOrder3Triple 117 u₁ u₂ h3
  set a := seqOfZModSupport (orbitUnion H (repsA.map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true
  set b := seqOfZModSupport (orbitUnion H (repsB.map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true
  have hpa : cubicPsdNat (compressOfEq 3 39 rfl a) = pa := by rw [hcA, eqA, hpsdA]
  have hpb : cubicPsdNat (compressOfEq 3 39 rfl b) = pb := by rw [hcB, eqB, hpsdB]
  refine ⟨hlp, hmul, hhad, Finset.lexRank_fastLexUnrankFinset hrA,
    Finset.lexRank_fastLexUnrankFinset hrB, hpa, hpb, ?_, ?_⟩
  · rw [psd_div_three_eq_cubicPsdNat (by decide : 0 < 39) (rfl : 117 = 3 * 39) a, hpa]
  · rw [psd_div_three_eq_cubicPsdNat (by decide : 0 < 39) (rfl : 117 = 3 * 39) b, hpb]

private def certGoalH1 (k : Fin 10) : Prop :=
  let xs := maskSeqList 117 (masks117H1 k).1
  let ys := maskSeqList 117 (masks117H1 k).2
  (fastOrbitSeqList 117 16 22 (reps117H1A k) true == xs) = true ∧
  (fastOrbitSeqList 117 16 22 (reps117H1B k) true == ys) = true ∧
  checkLP117 xs ys = true ∧
  fastCubicPsdSeqList 39 xs = 64 ∧
  fastCubicPsdSeqList 39 ys = 172

private lemma certH1_0 : certGoalH1 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_1 : certGoalH1 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_2 : certGoalH1 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_3 : certGoalH1 3 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_4 : certGoalH1 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_5 : certGoalH1 5 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_6 : certGoalH1 6 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_7 : certGoalH1 7 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_8 : certGoalH1 8 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH1_9 : certGoalH1 9 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Full certification of all ten explicit `H₁` pairs `(pair117H1A k, pair117H1B k)`: each pair
is a Legendre pair of length `117`, admits every `t ∈ order3Subgroup117H1` as a sequence
multiplier, generates an order-`236` Hadamard matrix, round-trips under `Finset.lexRank` to
`(lexRank117H1A k, lexRank117H1B k)`, and satisfies `[PSD(A_k, 39), PSD(B_k, 39)] = [64, 172]`. -/
theorem certify_pair117H1 (k : Fin 10) :
    IsLegendrePair (pair117H1A k) (pair117H1B k) ∧
      (∀ t ∈ order3Subgroup117H1, IsSeqMultiplier (pair117H1A k) t ∧
        IsSeqMultiplier (pair117H1B k) t) ∧
      (twoCirculantHadamard (pair117H1A k) (pair117H1B k)).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 38 19 (lexRank117H1A k)) = lexRank117H1A k ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 38 19 (lexRank117H1B k)) = lexRank117H1B k ∧
      cubicPsdNat (compressOfEq 3 39 rfl (pair117H1A k)) = 64 ∧
      cubicPsdNat (compressOfEq 3 39 rfl (pair117H1B k)) = 172 ∧
      psd (pair117H1A k) 39 = 64 ∧ psd (pair117H1B k) 39 = 172 := by
  rcases reps117H1_toFinset_eq_fastLexChosenReps k with ⟨hsetA, hsetB⟩
  have ha_eq : pair117H1A k = seqOfZModSupport
      (orbitUnion (subgroupOfOrder3Triple 117 16 22 rfl)
        ((fastLexChosenReps 117 16 22 [39, 78] 19 (lexRank117H1A k)).map
          (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true := by
    rw [pair117H1A_def, order3Subgroup117H1_def, hsetA]
  have hb_eq : pair117H1B k = seqOfZModSupport
      (orbitUnion (subgroupOfOrder3Triple 117 16 22 rfl)
        ((fastLexChosenReps 117 16 22 [39, 78] 19 (lexRank117H1B k)).map
          (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true := by
    rw [pair117H1B_def, order3Subgroup117H1_def, hsetB]
  rw [ha_eq, hb_eq, order3Subgroup117H1_def]
  have hc : certGoalH1 k := by
    fin_cases k
    exacts [certH1_0, certH1_1, certH1_2, certH1_3, certH1_4,
      certH1_5, certH1_6, certH1_7, certH1_8, certH1_9]
  rcases certify_mask_lex_117 rfl (lexRank117H1A_lt_choose k) (lexRank117H1B_lt_choose k)
    hsetA.symm hsetB.symm hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by simpa using h8, by simpa using h9⟩

/-! ### Nine Explicit `H₄` LexRank Legendre Pairs and Existence Corollaries -/

/-- Lexicographic ranks in `{0, ..., Nat.choose 38 19 - 1}` of the first members under `H₄`. -/
@[expose] def lexRank117H4A : Fin 9 → ℕ
  | ⟨0, _⟩ => 8221110983  | ⟨1, _⟩ => 12702071296 | ⟨2, _⟩ => 23944768832
  | ⟨3, _⟩ => 20338660993 | ⟨4, _⟩ => 7146518669  | ⟨5, _⟩ => 3073133857
  | ⟨6, _⟩ => 32540516078 | ⟨7, _⟩ => 33749219312 | ⟨8, _⟩ => 5422010999

/-- Lexicographic ranks in `{0, ..., Nat.choose 38 19 - 1}` of the second members under `H₄`. -/
@[expose] def lexRank117H4B : Fin 9 → ℕ
  | ⟨0, _⟩ => 12044164377 | ⟨1, _⟩ => 15372978390 | ⟨2, _⟩ => 15178414396
  | ⟨3, _⟩ => 90051589    | ⟨4, _⟩ => 23738703053 | ⟨5, _⟩ => 30770050335
  | ⟨6, _⟩ => 3097218289  | ⟨7, _⟩ => 4797783684  | ⟨8, _⟩ => 7269176966

private def masks117H4 : Fin 9 → ℕ × ℕ
  | ⟨0, _⟩ => (25666077734967002637172500835503251, 29026444732106346520786960573766085)
  | ⟨1, _⟩ => (15891916399081477284494590673195397, 16825480115748213370826593298198025)
  | ⟨2, _⟩ => (41940636601024327662256114299767386, 7757169524483581570679172128256649)
  | ⟨3, _⟩ => (16845461961943822727846543942276214, 66859429917590523813304193674443519)
  | ⟨4, _⟩ => (7755797936135521435134952937381171, 40190469661531363472063290293790554)
  | ⟨5, _⟩ => (17654429304854143886933115308770519, 36232407732787334074350891586435140)
  | ⟨6, _⟩ => (58864092507215402985974104351153096, 65289489170026446157399609196681431)
  | ⟨7, _⟩ => (40054399674553619051077708945385696, 43210085590718882774852501952069435)
  | ⟨8, _⟩ => (15847710984804445065043956841154395, 16156997360515434021529133508714803)

/-- Expected `39`-th PSD pair `(PSD(A, 39), PSD(B, 39))` for each of the nine `H₄` Legendre pairs
(`(28, 208)` for `k ∈ {0, 1, 5, 8}` and `(64, 172)` for `k ∈ {2, 3, 4, 6, 7}`). -/
@[expose] def expectedPsd39Pair117H4 (k : Fin 9) : ℕ × ℕ :=
  match k.val with | 0 | 1 | 5 | 8 => (28, 208) | _ => (64, 172)

/-- First sequence `A_k : Fin 117 → ℤ` of the `k`-th `H₄`-invariant Legendre pair of length
`117`. -/
noncomputable def pair117H4A (k : Fin 9) : Fin 117 → ℤ :=
  seqOfZModSupport (orbitUnion subgroup117H4
    ((fastLexChosenReps 117 61 94 [39, 78] 19 (lexRank117H4A k)).map
      (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true

/-- Definitional expansion of `pair117H4A`. -/
theorem pair117H4A_def (k : Fin 9) :
    pair117H4A k = seqOfZModSupport (orbitUnion subgroup117H4
      ((fastLexChosenReps 117 61 94 [39, 78] 19 (lexRank117H4A k)).map
        (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true := by rfl

/-- Second sequence `B_k : Fin 117 → ℤ` of the `k`-th `H₄`-invariant Legendre pair of length
`117`. -/
noncomputable def pair117H4B (k : Fin 9) : Fin 117 → ℤ :=
  seqOfZModSupport (orbitUnion subgroup117H4
    ((fastLexChosenReps 117 61 94 [39, 78] 19 (lexRank117H4B k)).map
      (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true

/-- Definitional expansion of `pair117H4B`. -/
theorem pair117H4B_def (k : Fin 9) :
    pair117H4B k = seqOfZModSupport (orbitUnion subgroup117H4
      ((fastLexChosenReps 117 61 94 [39, 78] 19 (lexRank117H4B k)).map
        (fun x : ℕ ↦ (x : ZMod 117))).toFinset) true := by rfl

/-- Every rank `lexRank117H4A k` lies strictly below `Nat.choose 38 19`. -/
theorem lexRank117H4A_lt_choose (k : Fin 9) : lexRank117H4A k < Nat.choose 38 19 := by
  fin_cases k <;> exact lt_choose_of_lt_fastChoose (by decide)

/-- Every rank `lexRank117H4B k` lies strictly below `Nat.choose 38 19`. -/
theorem lexRank117H4B_lt_choose (k : Fin 9) : lexRank117H4B k < Nat.choose 38 19 := by
  fin_cases k <;> exact lt_choose_of_lt_fastChoose (by decide)

private lemma fastThreeOrbitReps_117_H4_eq :
    fastThreeOrbitReps 117 61 94 =
      [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24,
       26, 28, 32, 34, 36, 38, 41, 42, 43, 46, 47, 51, 53, 57, 63, 67, 82, 92] :=
  beq_iff_eq.mp rfl

private def explicitReps117H4A : Fin 9 → List ℕ
  | ⟨0, _⟩ => [39, 78, 1, 2, 8, 11, 12, 16, 18, 21, 32, 38, 41, 42, 43, 46, 47, 57, 63, 67, 82]
  | ⟨1, _⟩ => [39, 78, 1, 3, 8, 9, 13, 16, 19, 24, 26, 28, 32, 34, 36, 42, 43, 47, 51, 53, 92]
  | ⟨2, _⟩ => [39, 78, 2, 4, 7, 12, 17, 18, 19, 22, 23, 24, 26, 38, 42, 43, 47, 53, 63, 67, 82]
  | ⟨3, _⟩ => [39, 78, 2, 3, 6, 7, 11, 13, 16, 19, 22, 26, 34, 36, 41, 47, 51, 53, 57, 67, 92]
  | ⟨4, _⟩ => [39, 78, 1, 2, 6, 9, 11, 12, 13, 19, 21, 28, 32, 34, 36, 38, 41, 53, 67, 82, 92]
  | ⟨5, _⟩ => [39, 78, 1, 2, 3, 7, 8, 11, 16, 18, 19, 21, 32, 41, 43, 47, 51, 57, 63, 82, 92]
  | ⟨6, _⟩ => [39, 78, 4, 7, 8, 9, 12, 13, 16, 17, 19, 21, 22, 23, 24, 38, 47, 51, 53, 67, 92]
  | ⟨7, _⟩ => [39, 78, 6, 7, 8, 12, 14, 17, 19, 26, 28, 41, 43, 46, 47, 51, 57, 63, 67, 82, 92]
  | ⟨8, _⟩ => [39, 78, 1, 2, 4, 7, 9, 11, 16, 17, 22, 24, 32, 36, 42, 43, 47, 51, 57, 82, 92]

private def explicitReps117H4B : Fin 9 → List ℕ
  | ⟨0, _⟩ => [39, 78, 1, 3, 7, 8, 9, 12, 13, 16, 17, 18, 19, 32, 42, 46, 47, 57, 63, 67, 92]
  | ⟨1, _⟩ => [39, 78, 1, 4, 11, 12, 14, 16, 18, 24, 26, 28, 32, 36, 38, 41, 42, 51, 63, 67, 92]
  | ⟨2, _⟩ => [39, 78, 1, 4, 8, 13, 14, 17, 18, 19, 21, 22, 28, 32, 36, 41, 57, 63, 67, 82, 92]
  | ⟨3, _⟩ => [39, 78, 1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 16, 21, 23, 41, 43, 46, 47, 63, 82]
  | ⟨4, _⟩ => [39, 78, 2, 4, 7, 9, 11, 14, 16, 18, 22, 26, 36, 41, 42, 46, 47, 51, 53, 67, 92]
  | ⟨5, _⟩ => [39, 78, 3, 7, 12, 13, 14, 18, 19, 21, 32, 36, 38, 41, 43, 46, 47, 51, 63, 67, 82]
  | ⟨6, _⟩ => [39, 78, 1, 2, 3, 7, 8, 12, 13, 19, 22, 23, 32, 34, 42, 46, 47, 53, 57, 63, 67]
  | ⟨7, _⟩ => [39, 78, 1, 2, 4, 6, 9, 11, 12, 13, 14, 16, 19, 21, 22, 23, 38, 53, 57, 67, 82]
  | ⟨8, _⟩ => [39, 78, 1, 2, 6, 9, 14, 16, 17, 18, 24, 26, 32, 34, 36, 38, 43, 51, 57, 67, 92]

private lemma fastLexChosenReps_117_H4_eq (k : Fin 9) :
    fastLexChosenReps 117 61 94 [39, 78] 19 (lexRank117H4A k) = explicitReps117H4A k ∧
      fastLexChosenReps 117 61 94 [39, 78] 19 (lexRank117H4B k) = explicitReps117H4B k := by
  have hrw (r : ℕ) : fastLexChosenReps 117 61 94 [39, 78] 19 r =
      [39, 78] ++ (Finset.fastLexUnrankList 38 19 r).map fun idx ↦
        ([1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24,
          26, 28, 32, 34, 36, 38, 41, 42, 43, 46, 47, 51, 53, 57, 63, 67, 82, 92] :
          List ℕ).getD idx 0 :=
    congrArg (fun threeReps : List ℕ ↦
      [39, 78] ++ (Finset.fastLexUnrankList 38 19 r).map fun idx ↦ threeReps.getD idx 0)
      fastThreeOrbitReps_117_H4_eq
  fin_cases k <;> rw [hrw, hrw] <;> exact ⟨rfl, rfl⟩

private def certGoalH4 (k : Fin 9) : Prop :=
  let xs := maskSeqList 117 (masks117H4 k).1
  let ys := maskSeqList 117 (masks117H4 k).2
  (fastOrbitSeqList 117 61 94 (explicitReps117H4A k) true == xs) = true ∧
  (fastOrbitSeqList 117 61 94 (explicitReps117H4B k) true == ys) = true ∧
  checkLP117 xs ys = true ∧
  fastCubicPsdSeqList 39 xs = (expectedPsd39Pair117H4 k).1 ∧
  fastCubicPsdSeqList 39 ys = (expectedPsd39Pair117H4 k).2

private lemma certH4_0 : certGoalH4 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_1 : certGoalH4 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_2 : certGoalH4 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_3 : certGoalH4 3 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_4 : certGoalH4 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_5 : certGoalH4 5 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_6 : certGoalH4 6 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_7 : certGoalH4 7 := ⟨rfl, rfl, rfl, rfl, rfl⟩
private lemma certH4_8 : certGoalH4 8 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Full certification of all nine `H₄` LexRank pairs `(pair117H4A k, pair117H4B k)`: each pair is
a Legendre pair of length `117`, admits every `t ∈ subgroup117H4` as a sequence multiplier,
generates an order-`236` Hadamard matrix, round-trips under `Finset.lexRank` to
`(lexRank117H4A k, lexRank117H4B k)`, and attains `expectedPsd39Pair117H4 k`. -/
theorem certify_pair117H4 (k : Fin 9) :
    IsLegendrePair (pair117H4A k) (pair117H4B k) ∧
      (∀ t ∈ subgroup117H4, IsSeqMultiplier (pair117H4A k) t ∧
        IsSeqMultiplier (pair117H4B k) t) ∧
      (twoCirculantHadamard (pair117H4A k) (pair117H4B k)).IsHadamard ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 38 19 (lexRank117H4A k)) = lexRank117H4A k ∧
      Finset.lexRank (Finset.fastLexUnrankFinset 38 19 (lexRank117H4B k)) = lexRank117H4B k ∧
      cubicPsdNat (compressOfEq 3 39 rfl (pair117H4A k)) = (expectedPsd39Pair117H4 k).1 ∧
      cubicPsdNat (compressOfEq 3 39 rfl (pair117H4B k)) = (expectedPsd39Pair117H4 k).2 ∧
      psd (pair117H4A k) 39 = ((expectedPsd39Pair117H4 k).1 : ℝ) ∧
      psd (pair117H4B k) 39 = ((expectedPsd39Pair117H4 k).2 : ℝ) := by
  rw [pair117H4A_def, pair117H4B_def, subgroup117H4_def]
  have hc : certGoalH4 k := by
    fin_cases k
    exacts [certH4_0, certH4_1, certH4_2, certH4_3, certH4_4,
      certH4_5, certH4_6, certH4_7, certH4_8]
  rcases fastLexChosenReps_117_H4_eq k with ⟨hrA, hrB⟩
  exact certify_mask_lex_117 rfl (lexRank117H4A_lt_choose k) (lexRank117H4B_lt_choose k)
    (congrArg (fun l ↦ (l.map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) hrA)
    (congrArg (fun l ↦ (l.map (fun x : ℕ ↦ (x : ZMod 117))).toFinset) hrB)
    hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2

/-- Explicit realization of both `[28, 208]` and `[64, 172]` from `cubicPsdSortedSpectrum 117` by
`H₄`-invariant Legendre pairs of length `117`. -/
theorem realizes_28_208_and_64_172_117 :
    (IsLegendrePair (pair117H4A 0) (pair117H4B 0) ∧
      psd (pair117H4A 0) 39 = 28 ∧ psd (pair117H4B 0) 39 = 208) ∧
    (IsLegendrePair (pair117H4A 2) (pair117H4B 2) ∧
      psd (pair117H4A 2) 39 = 64 ∧ psd (pair117H4B 2) 39 = 172) := by
  rcases certify_pair117H4 0 with ⟨hlp0, -, -, -, -, -, -, hpa0, hpb0⟩
  rcases certify_pair117H4 2 with ⟨hlp2, -, -, -, -, -, -, hpa2, hpb2⟩
  exact ⟨⟨hlp0, by simpa [expectedPsd39Pair117H4] using hpa0,
      by simpa [expectedPsd39Pair117H4] using hpb0⟩,
    ⟨hlp2, by simpa [expectedPsd39Pair117H4] using hpa2,
      by simpa [expectedPsd39Pair117H4] using hpb2⟩⟩

/-- Existence of a Legendre pair of length `117`. -/
theorem exists_legendrePair_117 : ∃ a b : Fin 117 → ℤ, IsLegendrePair a b :=
  ⟨pair117H1A 0, pair117H1B 0, (certify_pair117H1 0).1⟩

/-- Existence of a Hadamard matrix of order `236 = 2 * 117 + 2`. -/
theorem exists_hadamard_236 : ∃ H : Matrix (Fin 236) (Fin 236) ℤ, H.IsHadamard :=
  ⟨twoCirculantHadamard (pair117H1A 0) (pair117H1B 0), (certify_pair117H1 0).2.2.1⟩

end Papers.arxiv_2101_03116

end
