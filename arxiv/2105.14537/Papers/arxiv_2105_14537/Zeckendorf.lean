module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Fib.Zeckendorf

import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Binary and Zeckendorf Expansions and Four-Periodic Fibonacci Multiplication

This module formalizes the binary and Fibonacci (Zeckendorf) numeration systems, Binet and
geometric-sum formulas for Fibonacci numbers, carry-remainder rules, and the four-periodic
Fibonacci multiplication law from Shai Haran, *Meditations on the Farey Fractal*
(`arXiv:2105.14537v2`).

## Main declarations

* `Papers.arxiv_2105_14537.fib_eq_binet`, `Papers.arxiv_2105_14537.fib_succ_eq_geom_sum`: Binet
  and geometric-sum formulas over `ℝ`.
* `Papers.arxiv_2105_14537.IsBinaryExpRep`, `Papers.arxiv_2105_14537.binaryExpSum`,
  `Papers.arxiv_2105_14537.binaryExp`, `Papers.arxiv_2105_14537.binaryExpEquiv`: canonical
  strictly decreasing binary exponent expansion and carry/product laws.
* `Papers.arxiv_2105_14537.fibUnshifted`, `Papers.arxiv_2105_14537.fibBasis`: unshifted (`a_{1 +
  n}`) vs. canonical (`a_{2 + n}`) Fibonacci bases, unshifted counterexamples, and carry-remainder
  rules.
* `Papers.arxiv_2105_14537.IsZeckendorfExpRep`, `Papers.arxiv_2105_14537.zeckendorfExpSum`,
  `Papers.arxiv_2105_14537.zeckendorfExp`, `Papers.arxiv_2105_14537.zeckendorfExpEquiv`,
  `Papers.arxiv_2105_14537.zeckendorfExpRepEquiv`: canonical Zeckendorf expansion.
* `Papers.arxiv_2105_14537.fibMulZeckendorfList`,
  `Papers.arxiv_2105_14537.isZeckendorfExpRep_fibMulZeckendorfList`,
  `Papers.arxiv_2105_14537.zeckendorfExpSum_fibMulZeckendorfList`,
  `Papers.arxiv_2105_14537.fibBasis_two_mul_mul`,
  `Papers.arxiv_2105_14537.fibBasis_two_mul_add_one_mul_of_lt`,
  `Papers.arxiv_2105_14537.fibBasis_two_mul_add_one_mul_self`: four-periodic Fibonacci
  multiplication law and its parity/diagonal `Finset.range` formulas.

## Source correspondence

* `fib.tex`, (8.9) (lines 3101–3107): `Papers.arxiv_2105_14537.fib_eq_binet`.
* `fib.tex`, (9.11) (lines 3501–3508): `Papers.arxiv_2105_14537.IsBinaryExpRep`,
  `Papers.arxiv_2105_14537.isBinaryExpRep_iff_isChain`, `Papers.arxiv_2105_14537.binaryExpSum`,
  `Papers.arxiv_2105_14537.binaryExp`, `Papers.arxiv_2105_14537.binaryExpEquiv`,
  `Papers.arxiv_2105_14537.existsUnique_binaryExpRep`,
  `Papers.arxiv_2105_14537.two_pow_add_self`, `Papers.arxiv_2105_14537.binaryExpSum_pair_self`,
  `Papers.arxiv_2105_14537.binaryExp_two_pow_add_self`,
  `Papers.arxiv_2105_14537.two_pow_mul_two_pow`,
  `Papers.arxiv_2105_14537.binaryExp_two_pow_mul`, `Papers.arxiv_2105_14537.binaryExpSum_mul`.
* `fib.tex`, (9.12) (lines 3509–3518): `Papers.arxiv_2105_14537.fib_succ_eq_geom_sum`,
  `Papers.arxiv_2105_14537.fibUnshifted`, `Papers.arxiv_2105_14537.fibUnshifted_eq_binet`,
  `Papers.arxiv_2105_14537.fibUnshifted_eq_geom_sum`.
* `fib.tex`, (9.13) and carry-remainder rules (lines 3519–3528):
  `Papers.arxiv_2105_14537.fibBasis`, `Papers.arxiv_2105_14537.IsZeckendorfExpRep`,
  `Papers.arxiv_2105_14537.zeckendorfExpSum`, `Papers.arxiv_2105_14537.zeckendorfExp`,
  `Papers.arxiv_2105_14537.zeckendorfExpEquiv`, `Papers.arxiv_2105_14537.zeckendorfExpRepEquiv`,
  `Papers.arxiv_2105_14537.zeckendorfExpEquiv_trans_zeckendorfExpRepEquiv`,
  `Papers.arxiv_2105_14537.existsUnique_zeckendorfExpRep`,
  `Papers.arxiv_2105_14537.fibBasis_add_succ`, `Papers.arxiv_2105_14537.fibBasis_add_self`,
  `Papers.arxiv_2105_14537.fibBasis_zero_add_self`,
  `Papers.arxiv_2105_14537.fibBasis_one_add_self`.
* `fib.tex`, four-periodic multiplication law `(⋆)_{n, m}` and inductive scheme (lines 3529–3552):
  `Papers.arxiv_2105_14537.fibMulZeckendorfList`,
  `Papers.arxiv_2105_14537.fibMulZeckendorfList_zero_left`,
  `Papers.arxiv_2105_14537.fibMulZeckendorfList_two_mul`,
  `Papers.arxiv_2105_14537.fibMulZeckendorfList_two_mul_add_one_of_lt`,
  `Papers.arxiv_2105_14537.fibMulZeckendorfList_two_mul_add_one_self`,
  `Papers.arxiv_2105_14537.fibMulZeckendorfList_add_two`,
  `Papers.arxiv_2105_14537.isZeckendorfExpRep_fibMulZeckendorfList`,
  `Papers.arxiv_2105_14537.fibBasis_add_two_mul_add_two`,
  `Papers.arxiv_2105_14537.zeckendorfExpSum_fibMulZeckendorfList`,
  `Papers.arxiv_2105_14537.zeckendorfExp_fibBasis_mul`,
  `Papers.arxiv_2105_14537.zeckendorfExpEquiv_fibBasis_mul`,
  `Papers.arxiv_2105_14537.fibBasis_two_mul_mul`,
  `Papers.arxiv_2105_14537.fibBasis_two_mul_add_one_mul_of_lt`,
  `Papers.arxiv_2105_14537.fibBasis_two_mul_add_one_mul_self`,
  `Papers.arxiv_2105_14537.fibBasis_mul_self_add_pred_mul`,
  `Papers.arxiv_2105_14537.fibBasis_pred_mul_add_sub_two_mul`,
  `Papers.arxiv_2105_14537.fibBasis_mul_add_mul_succ`, `Papers.arxiv_2105_14537.fibBasis_pos`,
  `Papers.arxiv_2105_14537.fibBasis_strictMono`.

## Formalization Notes

* **Index-shift discrepancy between (9.12) and (9.13) / `(⋆)_{n, m}`
  (`arXiv:2105.14537v2`, `fib.tex:3512–3542`)**: Equation (8.9) defines the Fibonacci
  sequence with `a_1 = a_2 = 1` (`a_n = Nat.fib n`), and (9.12) sets `φ^n := a_{1 + n}`
  (`Papers.arxiv_2105_14537.fibUnshifted`), which repeats the initial value `φ^0 = a_1 = 1 = a_2 =
  φ^1`. Under `φ^n = a_{1 + n}`, uniqueness of the non-consecutive representation (9.13)
  (`n_j > n_{j + 1} + 1`, `n_j ≥ 0`) fails at `R = 1` (`[0]` and `[1]` both evaluate to `1`;
  `Papers.arxiv_2105_14537.fibUnshifted_nonunique_one`,
  `Papers.arxiv_2105_14537.not_existsUnique_fibUnshifted_one`), and the diagonal odd product
  `(⋆)_{1, 1}` (`φ^1 · φ^1 = φ^2 + φ^0`) fails since `1 · 1 = 1 ≠ 2 + 1 = 3`
  (`Papers.arxiv_2105_14537.fibUnshifted_mul_one_one_ne`). Shifting the basis by one index to the
  canonical Zeckendorf basis `φ̃^n := a_{2 + n} = F_{n + 2}` (`Papers.arxiv_2105_14537.fibBasis`,
  starting at `1, 2, 3, 5, …`) restores both unique non-consecutive expansion
  (`Papers.arxiv_2105_14537.zeckendorfExpEquiv`) and every branch of `(⋆)_{n, m}`
  (`Papers.arxiv_2105_14537.zeckendorfExpSum_fibMulZeckendorfList`).
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Fibonacci sequence, Binet's formula, and geometric expansion -/

/-- **Binet's formula**: every Fibonacci number `Nat.fib n` (`F_0 = 0`, `F_1 = F_2 = 1`,
`F_{n + 2} = F_n + F_{n + 1}`) equals
`(((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5`. -/
theorem fib_eq_binet (n : ℕ) :
    (Nat.fib n : ℝ) =
      (((1 + Real.sqrt 5) / 2) ^ n - ((1 - Real.sqrt 5) / 2) ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

private lemma sub_mul_sum_range_pow (x y : ℝ) (n : ℕ) :
    (x - y) * (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)) = x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.sub_zero, mul_one,
      pow_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n + 1 - k) =
        y * ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]; ring
    calc
      (x - y) * ((∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n + 1 - k)) + x ^ (n + 1))
        = y * ((x - y) * ∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)) +
            (x - y) * x ^ (n + 1) := by rw [hsum]; ring
      _ = x ^ (n + 2) - y ^ (n + 2) := by rw [ih]; ring

/-- Geometric-sum expansion of `(Nat.fib (n + 1) : ℝ)` as
`(1 / 2 ^ n) * ∑ k ∈ Finset.Icc 0 n, (1 + √5) ^ k * (1 - √5) ^ (n - k)`. -/
theorem fib_succ_eq_geom_sum (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) =
      (1 / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.Icc 0 n, (1 + Real.sqrt 5) ^ k * (1 - Real.sqrt 5) ^ (n - k) := by
  have hsqrt : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiff : (1 + Real.sqrt 5) - (1 - Real.sqrt 5) = 2 * Real.sqrt 5 := by ring
  have hrange : Finset.range (n + 1) = Finset.Icc 0 n := by ext k; simp
  have hgeom := sub_mul_sum_range_pow (1 + Real.sqrt 5) (1 - Real.sqrt 5) n
  rw [hdiff, hrange] at hgeom
  rw [fib_eq_binet (n + 1), div_pow, div_pow, ← sub_div, ← hgeom, pow_succ]
  field_simp [hsqrt, htwo]

/-! ### Binary exponent expansion -/

/-- Canonical binary exponent representations: strictly decreasing lists (`l.Pairwise (· > ·)`). -/
def IsBinaryExpRep (l : List ℕ) : Prop := l.Pairwise (· > ·)
theorem isBinaryExpRep_def (l : List ℕ) : IsBinaryExpRep l = l.Pairwise (· > ·) := by rfl
@[grind =] theorem isBinaryExpRep_iff {l : List ℕ} : IsBinaryExpRep l ↔ l.Pairwise (· > ·) := by rfl

/-- `IsBinaryExpRep l` is equivalent to consecutive strict decrease `l.IsChain (· > ·)`. -/
theorem isBinaryExpRep_iff_isChain {l : List ℕ} : IsBinaryExpRep l ↔ l.IsChain (· > ·) := by
  have htrans : IsTrans ℕ (· > ·) := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁⟩
  rw [isBinaryExpRep_def]; exact (List.isChain_iff_pairwise (R := (· > ·))).symm
@[simp] theorem isBinaryExpRep_nil : IsBinaryExpRep [] := by simp [isBinaryExpRep_def]
/-- A singleton exponent list is trivially strictly decreasing. -/
theorem isBinaryExpRep_singleton (n : ℕ) : IsBinaryExpRep [n] := by
  simp [isBinaryExpRep_def]
@[simp, grind =] theorem isBinaryExpRep_cons_iff {a : ℕ} {l : List ℕ} :
    IsBinaryExpRep (a :: l) ↔ (∀ b ∈ l, b < a) ∧ IsBinaryExpRep l := by simp [isBinaryExpRep_def]
/-- Every canonical binary exponent list is duplicate-free. -/
theorem IsBinaryExpRep.nodup {l : List ℕ} (hl : IsBinaryExpRep l) : l.Nodup := by
  rw [isBinaryExpRep_def] at hl; exact hl.imp ne_of_gt

/-- Sum `∑_j 2 ^ n_j` associated with a list `l` of binary exponents. -/
def binaryExpSum (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum
theorem binaryExpSum_def (l : List ℕ) : binaryExpSum l = (l.map (2 ^ ·)).sum := by rfl
@[simp, grind =] theorem binaryExpSum_nil : binaryExpSum [] = 0 := by rfl
@[simp, grind =] theorem binaryExpSum_cons (a : ℕ) (l : List ℕ) :
    binaryExpSum (a :: l) = 2 ^ a + binaryExpSum l := by simp [binaryExpSum_def]
/-- Evaluating `binaryExpSum` on a singleton `[a]` gives `2 ^ a`. -/
@[grind =] theorem binaryExpSum_singleton (a : ℕ) : binaryExpSum [a] = 2 ^ a := by
  simp [binaryExpSum_def]
@[simp, grind =] theorem binaryExpSum_append (l₁ l₂ : List ℕ) :
    binaryExpSum (l₁ ++ l₂) = binaryExpSum l₁ + binaryExpSum l₂ := by simp [binaryExpSum_def]

/-- Canonical strictly decreasing list of binary exponents of a natural number `n`. -/
def binaryExp (n : ℕ) : List ℕ := n.bitIndices.reverse
theorem binaryExp_def (n : ℕ) : binaryExp n = n.bitIndices.reverse := by rfl
@[simp, grind =] theorem binaryExp_zero : binaryExp 0 = [] := by simp [binaryExp_def]
@[simp, grind =] theorem binaryExp_two_pow (n : ℕ) : binaryExp (2 ^ n) = [n] := by
  simp [binaryExp_def]
/-- For every natural number `n`, `binaryExp n` is strictly decreasing. -/
theorem isBinaryExpRep_binaryExp (n : ℕ) : IsBinaryExpRep (binaryExp n) := by
  rw [isBinaryExpRep_def, binaryExp_def, List.pairwise_reverse]; exact n.bitIndices_sorted.pairwise
@[simp, grind =] theorem binaryExpSum_binaryExp (n : ℕ) : binaryExpSum (binaryExp n) = n := by
  rw [binaryExpSum_def, binaryExp_def, List.map_reverse, List.sum_reverse]
  exact Nat.sum_map_two_pow_bitIndices n
/-- Reconstructing `binaryExp` from `binaryExpSum l` recovers any strictly decreasing list `l`. -/
theorem binaryExp_binaryExpSum {l : List ℕ} (hl : IsBinaryExpRep l) :
    binaryExp (binaryExpSum l) = l := by
  have hsort : l.reverse.SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_reverse, ← isBinaryExpRep_def]; exact hl
  have hsum : binaryExpSum l = (l.reverse.map (fun i ↦ 2 ^ i)).sum := by
    rw [binaryExpSum_def, List.map_reverse, List.sum_reverse]
  rw [binaryExp_def, hsum, Nat.bitIndices_sum_map_two_pow hsort, List.reverse_reverse]

/-- Canonical equivalence between natural numbers and strictly decreasing binary exponent lists. -/
def binaryExpEquiv : ℕ ≃ {l : List ℕ // IsBinaryExpRep l} where
  toFun n := ⟨binaryExp n, isBinaryExpRep_binaryExp n⟩
  invFun l := binaryExpSum l.1
  left_inv := binaryExpSum_binaryExp
  right_inv l := Subtype.ext (binaryExp_binaryExpSum l.2)
@[simp, grind =] theorem coe_binaryExpEquiv_apply (n : ℕ) :
    (binaryExpEquiv n : List ℕ) = binaryExp n := by rfl
@[simp, grind =] theorem binaryExpEquiv_symm_apply (l : {l : List ℕ // IsBinaryExpRep l}) :
    binaryExpEquiv.symm l = binaryExpSum l.1 := by rfl
/-- Every natural number `R` admits a unique strictly decreasing binary exponent expansion. -/
theorem existsUnique_binaryExpRep (R : ℕ) :
    ∃! l : List ℕ, IsBinaryExpRep l ∧ binaryExpSum l = R := by
  refine ⟨binaryExp R, ⟨isBinaryExpRep_binaryExp R, binaryExpSum_binaryExp R⟩, ?_⟩
  rintro l ⟨hl, rfl⟩; exact (binaryExp_binaryExpSum hl).symm

/-- Binary carry-remainder identity `2 ^ n + 2 ^ n = 2 ^ (n + 1)`. -/
theorem two_pow_add_self (n : ℕ) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; omega
/-- Binary carry rule expressed on `binaryExpSum`: `[n, n]` coalesces to `[n + 1]`. -/
theorem binaryExpSum_pair_self (n : ℕ) : binaryExpSum [n, n] = binaryExpSum [n + 1] := by
  simp [two_pow_add_self]
/-- Canonical binary exponent list of `2 ^ n + 2 ^ n`. -/
theorem binaryExp_two_pow_add_self (n : ℕ) : binaryExp (2 ^ n + 2 ^ n) = [n + 1] := by
  rw [two_pow_add_self, binaryExp_two_pow]
/-- Binary power-multiplication rule `2 ^ n * 2 ^ m = 2 ^ (n + m)`. -/
theorem two_pow_mul_two_pow (n m : ℕ) : 2 ^ n * 2 ^ m = 2 ^ (n + m) := (pow_add 2 n m).symm
/-- Canonical binary exponent list of `2 ^ n * 2 ^ m`. -/
theorem binaryExp_two_pow_mul (n m : ℕ) : binaryExp (2 ^ n * 2 ^ m) = [n + m] := by
  rw [two_pow_mul_two_pow, binaryExp_two_pow]

private lemma binaryExpSum_map_add_left (a : ℕ) (l : List ℕ) :
    binaryExpSum (l.map (a + ·)) = 2 ^ a * binaryExpSum l := by
  induction l with
  | nil => simp
  | cons b t ih => simp only [List.map_cons, binaryExpSum_cons, ih, pow_add, mul_add]

/-- Distributing multiplication over binary exponent sums via `2 ^ n * 2 ^ m = 2 ^ (n + m)`. -/
theorem binaryExpSum_mul (l₁ l₂ : List ℕ) :
    binaryExpSum l₁ * binaryExpSum l₂ = binaryExpSum (l₁.flatMap fun n ↦ l₂.map (n + ·)) := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, binaryExpSum_append, binaryExpSum_cons, add_mul, ih,
      binaryExpSum_map_add_left]

/-! ### Unshifted vs. canonical Fibonacci bases and shift counterexamples -/

/-- Unshifted Fibonacci sequence `fibUnshifted n := Nat.fib (n + 1)` (`1, 1, 2, 3, …`). -/
def fibUnshifted (n : ℕ) : ℕ := Nat.fib (n + 1)
theorem fibUnshifted_def (n : ℕ) : fibUnshifted n = Nat.fib (n + 1) := by rfl
@[simp, grind =] theorem fibUnshifted_zero : fibUnshifted 0 = 1 := by rfl
@[simp, grind =] theorem fibUnshifted_one : fibUnshifted 1 = 1 := by rfl
@[simp, grind =] theorem fibUnshifted_two : fibUnshifted 2 = 2 := by rfl

/-- Binet formula for `fibUnshifted n = Nat.fib (n + 1)`. -/
theorem fibUnshifted_eq_binet (n : ℕ) :
    (fibUnshifted n : ℝ) = (((1 + Real.sqrt 5) / 2) ^ (n + 1) -
      ((1 - Real.sqrt 5) / 2) ^ (n + 1)) / Real.sqrt 5 := by
  rw [fibUnshifted_def]; exact fib_eq_binet (n + 1)
/-- Geometric-sum formula for `fibUnshifted n = Nat.fib (n + 1)`. -/
theorem fibUnshifted_eq_geom_sum (n : ℕ) :
    (fibUnshifted n : ℝ) = (1 / (2 : ℝ) ^ n) *
      ∑ k ∈ Finset.Icc 0 n, (1 + Real.sqrt 5) ^ k * (1 - Real.sqrt 5) ^ (n - k) := by
  rw [fibUnshifted_def]; exact fib_succ_eq_geom_sum n

/-- Under `fibUnshifted` (`fibUnshifted 0 = fibUnshifted 1 = 1`), `[0]` and `[1]` are distinct
non-consecutive exponent lists whose `fibUnshifted` sums both equal `1`. -/
theorem fibUnshifted_nonunique_one :
    ([0] : List ℕ) ≠ [1] ∧ ([0] : List ℕ).IsChain (fun a b ↦ b + 2 ≤ a) ∧
      ([1] : List ℕ).IsChain (fun a b ↦ b + 2 ≤ a) ∧
      ([0].map fibUnshifted).sum = 1 ∧ ([1].map fibUnshifted).sum = 1 := by
  refine ⟨by decide, List.isChain_singleton 0, List.isChain_singleton 1, ?_, ?_⟩ <;> rfl
/-- Uniqueness of non-consecutive expansions fails for `1` under `fibUnshifted`. -/
theorem not_existsUnique_fibUnshifted_one :
    ¬ ∃! l : List ℕ, l.IsChain (fun a b ↦ b + 2 ≤ a) ∧ (l.map fibUnshifted).sum = 1 := by
  rintro ⟨l, _, hluniq⟩
  rcases fibUnshifted_nonunique_one with ⟨hne, hc0, hc1, hs0, hs1⟩
  exact hne ((hluniq [0] ⟨hc0, hs0⟩).trans (hluniq [1] ⟨hc1, hs1⟩).symm)
/-- Under `fibUnshifted`, `fibUnshifted 1 * fibUnshifted 1 ≠ fibUnshifted 2 + fibUnshifted 0`. -/
theorem fibUnshifted_mul_one_one_ne :
    fibUnshifted 1 * fibUnshifted 1 ≠ fibUnshifted 2 + fibUnshifted 0 := by decide

/-- Canonical Zeckendorf basis `fibBasis n := Nat.fib (n + 2)`, taking values `1, 2, 3, 5, 8, …`. -/
def fibBasis (n : ℕ) : ℕ := Nat.fib (n + 2)
theorem fibBasis_def (n : ℕ) : fibBasis n = Nat.fib (n + 2) := by rfl
@[simp, grind =] theorem fibBasis_zero : fibBasis 0 = 1 := by rfl
@[simp, grind =] theorem fibBasis_one : fibBasis 1 = 2 := by rfl
@[simp, grind =] theorem fibBasis_two : fibBasis 2 = 3 := by rfl
@[simp, grind =] theorem fibBasis_three : fibBasis 3 = 5 := by rfl
/-- `fibBasis n` shifts `fibUnshifted` upward by one index: `fibBasis n = fibUnshifted (n + 1)`. -/
theorem fibBasis_eq_fibUnshifted_succ (n : ℕ) : fibBasis n = fibUnshifted (n + 1) := by rfl
/-- Every element of `fibBasis` is strictly positive. -/
theorem fibBasis_pos (n : ℕ) : 0 < fibBasis n := by
  rw [fibBasis_def]; exact Nat.fib_pos.mpr (Nat.succ_pos (n + 1))
/-- The canonical Zeckendorf basis `fibBasis` is strictly monotone on `ℕ`. -/
theorem fibBasis_strictMono : StrictMono fibBasis := fun _ _ hab ↦ Nat.fib_add_two_strictMono hab

/-! ### Canonical Zeckendorf expansion and carry-remainder rules -/

/-- Canonical Zeckendorf exponent lists: consecutive pairs satisfy `b + 2 ≤ a`. -/
def IsZeckendorfExpRep (l : List ℕ) : Prop := l.IsChain (fun a b ↦ b + 2 ≤ a)
theorem isZeckendorfExpRep_def (l : List ℕ) :
    IsZeckendorfExpRep l = l.IsChain (fun a b ↦ b + 2 ≤ a) := by rfl
@[grind =] theorem isZeckendorfExpRep_iff {l : List ℕ} :
    IsZeckendorfExpRep l ↔ l.IsChain (fun a b ↦ b + 2 ≤ a) := by rfl
@[simp] theorem isZeckendorfExpRep_nil : IsZeckendorfExpRep [] := by simp [isZeckendorfExpRep_def]
@[simp] theorem isZeckendorfExpRep_singleton (n : ℕ) : IsZeckendorfExpRep [n] := by
  simp [isZeckendorfExpRep_def]
@[simp, grind =] theorem isZeckendorfExpRep_cons_cons_iff {a b : ℕ} {l : List ℕ} :
    IsZeckendorfExpRep (a :: b :: l) ↔ b + 2 ≤ a ∧ IsZeckendorfExpRep (b :: l) := by
  simp [isZeckendorfExpRep_def]
/-- Head-and-tail characterization of `IsZeckendorfExpRep (a :: l)`. -/
theorem isZeckendorfExpRep_cons_iff {a : ℕ} {l : List ℕ} :
    IsZeckendorfExpRep (a :: l) ↔ (∀ b ∈ l.head?, b + 2 ≤ a) ∧ IsZeckendorfExpRep l := by
  simp [isZeckendorfExpRep_def, List.isChain_cons]
/-- Shifting every exponent upward by `2` identifies `IsZeckendorfExpRep l` with Mathlib's
`List.IsZeckendorfRep (l.map (· + 2))`. -/
theorem isZeckendorfExpRep_iff_map_add_two {l : List ℕ} :
    IsZeckendorfExpRep l ↔ (l.map (· + 2)).IsZeckendorfRep := by
  induction l with
  | nil => simp [List.IsZeckendorfRep]
  | cons a t ih =>
    cases t with
    | nil => simp [List.IsZeckendorfRep]
    | cons b u =>
      rw [isZeckendorfExpRep_cons_cons_iff, ih]
      simp only [List.IsZeckendorfRep, List.map_cons, List.cons_append, List.isChain_cons_cons,
        and_congr_left_iff]
      intro _; omega
/-- Every Zeckendorf exponent list is strictly decreasing (`IsBinaryExpRep`). -/
theorem IsZeckendorfExpRep.isBinaryExpRep {l : List ℕ} (hl : IsZeckendorfExpRep l) :
    IsBinaryExpRep l := by
  rw [isBinaryExpRep_iff_isChain]; rw [isZeckendorfExpRep_def] at hl
  exact hl.imp fun _ _ h ↦ by omega
/-- Every Zeckendorf exponent list is duplicate-free. -/
theorem IsZeckendorfExpRep.nodup {l : List ℕ} (hl : IsZeckendorfExpRep l) : l.Nodup :=
  hl.isBinaryExpRep.nodup

/-- Sum `∑_j fibBasis n_j` associated with a list `l` of Zeckendorf exponents. -/
def zeckendorfExpSum (l : List ℕ) : ℕ := (l.map fibBasis).sum

theorem zeckendorfExpSum_def (l : List ℕ) : zeckendorfExpSum l = (l.map fibBasis).sum := by rfl
@[simp, grind =] theorem zeckendorfExpSum_nil : zeckendorfExpSum [] = 0 := by rfl
@[simp, grind =] theorem zeckendorfExpSum_cons (a : ℕ) (l : List ℕ) :
    zeckendorfExpSum (a :: l) = fibBasis a + zeckendorfExpSum l := by simp [zeckendorfExpSum_def]
/-- Evaluating `zeckendorfExpSum` on a singleton `[a]` gives `fibBasis a`. -/
@[grind =] theorem zeckendorfExpSum_singleton (a : ℕ) :
    zeckendorfExpSum [a] = fibBasis a := by simp [zeckendorfExpSum_def]
@[simp, grind =] theorem zeckendorfExpSum_append (l₁ l₂ : List ℕ) :
    zeckendorfExpSum (l₁ ++ l₂) = zeckendorfExpSum l₁ + zeckendorfExpSum l₂ := by
  simp [zeckendorfExpSum_def]

private lemma map_sub_two_map_add_two {l : List ℕ} (hl : l.IsZeckendorfRep) :
    (l.map (· - 2)).map (· + 2) = l := by
  have htrans : IsTrans ℕ (fun a b ↦ b + 2 ≤ a) := ⟨fun _ _ _ h₁ h₂ ↦ by omega⟩
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append] at hl
  rw [List.map_map]; conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun k hk ↦ ?_
  have h0 := hl.2.2 k hk 0 (List.mem_singleton.mpr rfl)
  simp only [Function.comp_apply, id_eq]; omega

private lemma map_add_two_map_sub_two (l : List ℕ) : (l.map (· + 2)).map (· - 2) = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Canonical Zeckendorf exponent list of `n`, shifting `Nat.zeckendorf n` downward by `2`. -/
def zeckendorfExp (n : ℕ) : List ℕ := (Nat.zeckendorf n).map (· - 2)
theorem zeckendorfExp_def (n : ℕ) : zeckendorfExp n = (Nat.zeckendorf n).map (· - 2) := by rfl
@[simp, grind =] theorem zeckendorfExp_zero : zeckendorfExp 0 = [] := by simp [zeckendorfExp_def]
@[simp, grind =] theorem map_add_two_zeckendorfExp (n : ℕ) :
    (zeckendorfExp n).map (· + 2) = Nat.zeckendorf n :=
  map_sub_two_map_add_two (Nat.isZeckendorfRep_zeckendorf n)
/-- Every `zeckendorfExp n` is a non-consecutive Zeckendorf exponent list. -/
theorem isZeckendorfExpRep_zeckendorfExp (n : ℕ) : IsZeckendorfExpRep (zeckendorfExp n) := by
  rw [isZeckendorfExpRep_iff_map_add_two, map_add_two_zeckendorfExp]
  exact Nat.isZeckendorfRep_zeckendorf n
@[simp, grind =]
theorem zeckendorfExpSum_zeckendorfExp (n : ℕ) : zeckendorfExpSum (zeckendorfExp n) = n := by
  have hmap : (zeckendorfExp n).map fibBasis = ((zeckendorfExp n).map (· + 2)).map Nat.fib := by
    rw [List.map_map]; rfl
  rw [zeckendorfExpSum_def, hmap, map_add_two_zeckendorfExp, Nat.sum_zeckendorf_fib]
/-- Reconstructing `zeckendorfExp` from `zeckendorfExpSum l` recovers any valid list `l`. -/
theorem zeckendorfExp_zeckendorfExpSum {l : List ℕ} (hl : IsZeckendorfExpRep l) :
    zeckendorfExp (zeckendorfExpSum l) = l := by
  have hrep : (l.map (· + 2)).IsZeckendorfRep := isZeckendorfExpRep_iff_map_add_two.mp hl
  have hsum : zeckendorfExpSum l = ((l.map (· + 2)).map Nat.fib).sum := by
    rw [zeckendorfExpSum_def, List.map_map]; rfl
  rw [zeckendorfExp_def, hsum, Nat.zeckendorf_sum_fib hrep, map_add_two_map_sub_two]
@[simp, grind =] theorem zeckendorfExp_fibBasis (n : ℕ) : zeckendorfExp (fibBasis n) = [n] := by
  rw [← zeckendorfExpSum_singleton, zeckendorfExp_zeckendorfExpSum (isZeckendorfExpRep_singleton n)]

/-- Equivalence between `0`-based Zeckendorf exponent lists `{l // IsZeckendorfExpRep l}` and
Mathlib's `2`-based Zeckendorf lists `{l // l.IsZeckendorfRep}` via shifting indices by `2`. -/
def zeckendorfExpRepEquiv :
    {l : List ℕ // IsZeckendorfExpRep l} ≃ {l : List ℕ // l.IsZeckendorfRep} where
  toFun l := ⟨l.1.map (· + 2), isZeckendorfExpRep_iff_map_add_two.mp l.2⟩
  invFun l := ⟨l.1.map (· - 2), by
    rw [isZeckendorfExpRep_iff_map_add_two, map_sub_two_map_add_two l.2]; exact l.2⟩
  left_inv l := Subtype.ext (map_add_two_map_sub_two l.1)
  right_inv l := Subtype.ext (map_sub_two_map_add_two l.2)
@[simp, grind =]
theorem coe_zeckendorfExpRepEquiv_apply (l : {l : List ℕ // IsZeckendorfExpRep l}) :
    (zeckendorfExpRepEquiv l : List ℕ) = l.1.map (· + 2) := by rfl
@[simp, grind =]
theorem coe_zeckendorfExpRepEquiv_symm_apply (l : {l : List ℕ // l.IsZeckendorfRep}) :
    (zeckendorfExpRepEquiv.symm l : List ℕ) = l.1.map (· - 2) := by rfl

/-- Canonical equivalence between natural numbers and non-consecutive Zeckendorf exponent lists. -/
def zeckendorfExpEquiv : ℕ ≃ {l : List ℕ // IsZeckendorfExpRep l} where
  toFun n := ⟨zeckendorfExp n, isZeckendorfExpRep_zeckendorfExp n⟩
  invFun l := zeckendorfExpSum l.1
  left_inv := zeckendorfExpSum_zeckendorfExp
  right_inv l := Subtype.ext (zeckendorfExp_zeckendorfExpSum l.2)
@[simp, grind =] theorem coe_zeckendorfExpEquiv_apply (n : ℕ) :
    (zeckendorfExpEquiv n : List ℕ) = zeckendorfExp n := by rfl
@[simp, grind =] theorem zeckendorfExpEquiv_symm_apply (l : {l : List ℕ // IsZeckendorfExpRep l}) :
    zeckendorfExpEquiv.symm l = zeckendorfExpSum l.1 := by rfl
/-- Composing `zeckendorfExpEquiv` with `zeckendorfExpRepEquiv` recovers `Nat.zeckendorfEquiv`. -/
theorem zeckendorfExpEquiv_trans_zeckendorfExpRepEquiv :
    zeckendorfExpEquiv.trans zeckendorfExpRepEquiv = Nat.zeckendorfEquiv := by
  ext n : 2; exact map_add_two_zeckendorfExp n
/-- Every natural number `R` admits a unique non-consecutive Zeckendorf expansion. -/
theorem existsUnique_zeckendorfExpRep (R : ℕ) :
    ∃! l : List ℕ, IsZeckendorfExpRep l ∧ zeckendorfExpSum l = R := by
  refine ⟨zeckendorfExp R, ⟨isZeckendorfExpRep_zeckendorfExp R, zeckendorfExpSum_zeckendorfExp R⟩,
    ?_⟩
  rintro l ⟨hl, rfl⟩; exact (zeckendorfExp_zeckendorfExpSum hl).symm

/-- First Zeckendorf carry-remainder rule: `fibBasis n + fibBasis (n + 1) = fibBasis (n + 2)`. -/
theorem fibBasis_add_succ (n : ℕ) : fibBasis n + fibBasis (n + 1) = fibBasis (n + 2) := by
  simpa only [fibBasis_def] using Nat.fib_add_two.symm
/-- Second Zeckendorf carry-remainder rule: for `2 ≤ n`,
`fibBasis n + fibBasis n = fibBasis (n + 1) + fibBasis (n - 2)`. -/
theorem fibBasis_add_self {n : ℕ} (hn : 2 ≤ n) :
    fibBasis n + fibBasis n = fibBasis (n + 1) + fibBasis (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [fibBasis_def, Nat.add_sub_cancel]
  have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h2 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  change Nat.fib (k + 4) + Nat.fib (k + 4) = Nat.fib (k + 5) + Nat.fib (k + 2); omega
/-- Base-case doubling rule at `n = 0`: `fibBasis 0 + fibBasis 0 = fibBasis 1`. -/
theorem fibBasis_zero_add_self : fibBasis 0 + fibBasis 0 = fibBasis 1 := by rfl
/-- Base-case doubling rule at `n = 1`: `fibBasis 1 + fibBasis 1 = fibBasis 2 + fibBasis 0`. -/
theorem fibBasis_one_add_self : fibBasis 1 + fibBasis 1 = fibBasis 2 + fibBasis 0 := by rfl

/-! ### Four-periodic Fibonacci multiplication law -/

/-- Canonical Zeckendorf exponent list for `fibBasis n * fibBasis m` (`n ≤ m`), stepping by `4`
from `n + m` down to the parity/diagonal tail. -/
def fibMulZeckendorfList (n m : ℕ) : List ℕ :=
  if n = 0 then [m]
  else if n % 2 = 0 then (List.range (n / 2)).map (fun j ↦ n + m - 4 * j) ++ [m - n]
  else if n < m then (List.range (n / 2 + 1)).map (fun j ↦ n + m - 4 * j) ++ [m - n - 1]
  else (List.range (n / 2 + 1)).map (fun j ↦ n + m - 4 * j) ++ [0]

theorem fibMulZeckendorfList_def (n m : ℕ) :
    fibMulZeckendorfList n m =
      if n = 0 then [m]
      else if n % 2 = 0 then (List.range (n / 2)).map (fun j ↦ n + m - 4 * j) ++ [m - n]
      else if n < m then (List.range (n / 2 + 1)).map (fun j ↦ n + m - 4 * j) ++ [m - n - 1]
      else (List.range (n / 2 + 1)).map (fun j ↦ n + m - 4 * j) ++ [0] := by rfl
@[simp, grind =]
theorem fibMulZeckendorfList_zero_left (m : ℕ) : fibMulZeckendorfList 0 m = [m] := by rfl
/-- Positive even branch (`n = 2 * r`, `1 ≤ r`) of `fibMulZeckendorfList`. -/
theorem fibMulZeckendorfList_two_mul {r m : ℕ} (hr : 1 ≤ r) :
    fibMulZeckendorfList (2 * r) m =
      (List.range r).map (fun j ↦ 2 * r + m - 4 * j) ++ [m - 2 * r] := by
  rw [fibMulZeckendorfList_def]
  split_ifs <;> first | omega | rw [show (2 * r) / 2 = r by omega]
/-- Strict odd branch (`n = 2 * r + 1 < m`) of `fibMulZeckendorfList`. -/
theorem fibMulZeckendorfList_two_mul_add_one_of_lt {r m : ℕ} (hlt : 2 * r + 1 < m) :
    fibMulZeckendorfList (2 * r + 1) m =
      (List.range (r + 1)).map (fun j ↦ 2 * r + 1 + m - 4 * j) ++ [m - (2 * r + 1) - 1] := by
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [fibMulZeckendorfList_def, hlt, hdiv]
/-- Diagonal odd branch (`m = n = 2 * r + 1`) of `fibMulZeckendorfList`. -/
@[simp, grind =]
theorem fibMulZeckendorfList_two_mul_add_one_self (r : ℕ) :
    fibMulZeckendorfList (2 * r + 1) (2 * r + 1) =
      (List.range (r + 1)).map (fun j ↦ (2 * r + 1) + (2 * r + 1) - 4 * j) ++ [0] := by
  have hdiv : (2 * r + 1) / 2 = r := by omega
  simp [fibMulZeckendorfList_def, hdiv]

private lemma map_range_succ_shift (k n m : ℕ) :
    (List.range (k + 1)).map (fun j ↦ (n + 2) + (m + 2) - 4 * j) =
      (n + m + 4) :: (List.range k).map (fun j ↦ n + m - 4 * j) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · omega
  · refine List.map_congr_left fun j _ ↦ ?_; simp only [Function.comp_apply]; omega

/-- **Two-step shift / four-periodicity of `fibMulZeckendorfList`**: for `n ≤ m`, incrementing both
`n` and `m` by `2` prepends `n + m + 4` to `fibMulZeckendorfList n m`. -/
theorem fibMulZeckendorfList_add_two {n m : ℕ} (hnm : n ≤ m) :
    fibMulZeckendorfList (n + 2) (m + 2) = (n + m + 4) :: fibMulZeckendorfList n m := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [← two_mul] at hnm ⊢
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [Nat.mul_zero, zero_add, fibMulZeckendorfList_zero_left,
        show fibMulZeckendorfList 2 (m + 2) = fibMulZeckendorfList (2 * 1) (m + 2) from rfl,
        fibMulZeckendorfList_two_mul (le_refl 1)]
      simp only [Nat.mul_one, List.range_one, List.map_singleton, Nat.mul_zero, Nat.sub_zero,
        Nat.add_sub_cancel, List.singleton_append, List.cons.injEq, and_true]; omega
    · rw [show 2 * r + 2 = 2 * (r + 1) by omega,
        fibMulZeckendorfList_two_mul (Nat.le_add_left 1 r),
        fibMulZeckendorfList_two_mul (Nat.pos_of_ne_zero hr0),
        show 2 * (r + 1) = 2 * r + 2 by omega, map_range_succ_shift,
        show m + 2 - (2 * r + 2) = m - 2 * r by omega, List.cons_append]
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
        fibMulZeckendorfList_two_mul_add_one_self (r + 1),
        fibMulZeckendorfList_two_mul_add_one_self r,
        show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, map_range_succ_shift, List.cons_append]
    · rw [show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by omega,
        fibMulZeckendorfList_two_mul_add_one_of_lt (by omega : 2 * (r + 1) + 1 < m + 2),
        fibMulZeckendorfList_two_mul_add_one_of_lt hlt,
        show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, map_range_succ_shift,
        show m + 2 - (2 * r + 1 + 2) - 1 = m - (2 * r + 1) - 1 by omega, List.cons_append]

private lemma head?_fibMulZeckendorfList (n m : ℕ) :
    (fibMulZeckendorfList n m).head? = some (n + m) := by
  rw [fibMulZeckendorfList_def]; split_ifs with h0
  · subst h0; simp
  · obtain ⟨k, hk⟩ : ∃ k, n / 2 = k + 1 := ⟨n / 2 - 1, by omega⟩
    rw [hk, List.range_succ_eq_map]; simp
  · rw [List.range_succ_eq_map]; simp
  · rw [List.range_succ_eq_map]; simp

private lemma fibMulZeckendorfList_one_of_lt {m : ℕ} (hlt : 1 < m) :
    fibMulZeckendorfList 1 m = [1 + m, m - 2] := by
  simpa only [Nat.mul_zero, zero_add, List.range_one, List.map_singleton, Nat.sub_zero,
    List.singleton_append, Nat.sub_sub] using
      fibMulZeckendorfList_two_mul_add_one_of_lt (r := 0) hlt

/-- For all `n ≤ m`, `fibMulZeckendorfList n m` is a canonical non-consecutive Zeckendorf exponent
representation (`IsZeckendorfExpRep`). -/
theorem isZeckendorfExpRep_fibMulZeckendorfList {n m : ℕ} (hnm : n ≤ m) :
    IsZeckendorfExpRep (fibMulZeckendorfList n m) := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp
  | one =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rw [show fibMulZeckendorfList 1 1 = [2, 0] from rfl, isZeckendorfExpRep_cons_cons_iff]
      exact ⟨by omega, isZeckendorfExpRep_singleton 0⟩
    · rw [fibMulZeckendorfList_one_of_lt hlt, isZeckendorfExpRep_cons_cons_iff]
      exact ⟨by omega, isZeckendorfExpRep_singleton _⟩
  | more n ih0 _ =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 2 n) hnm)
    have hnm' : n ≤ m' := by omega
    rw [fibMulZeckendorfList_add_two hnm', isZeckendorfExpRep_cons_iff]
    refine ⟨?_, ih0 hnm'⟩
    rw [head?_fibMulZeckendorfList]; simp only [Option.mem_some_iff, forall_eq']; omega

/-- Two-step product recurrence on `fibBasis`:
`fibBasis (n + 2) * fibBasis (m + 2) = fibBasis (n + m + 4) + fibBasis n * fibBasis m`. -/
theorem fibBasis_add_two_mul_add_two (n m : ℕ) :
    fibBasis (n + 2) * fibBasis (m + 2) = fibBasis (n + m + 4) + fibBasis n * fibBasis m := by
  simp only [fibBasis_def]
  have hadd : Nat.fib (n + m + 6) =
      Nat.fib (n + 3) * Nat.fib (m + 2) + Nat.fib (n + 4) * Nat.fib (m + 3) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.fib_add (n + 3) (m + 2)
  have hn4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have hm4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  calc
    Nat.fib (n + 2 + 2) * Nat.fib (m + 2 + 2)
      = (Nat.fib (n + 2) + Nat.fib (n + 3)) * Nat.fib (m + 2) +
          Nat.fib (n + 4) * Nat.fib (m + 3) := by
        change Nat.fib (n + 4) * Nat.fib (m + 4) = _; rw [hm4, mul_add]; nth_rw 1 [hn4]
    _ = Nat.fib (n + m + 4 + 2) + Nat.fib (n + 2) * Nat.fib (m + 2) := by
        change _ = Nat.fib (n + m + 6) + _; rw [hadd]; ring

/-- **Four-periodic Fibonacci multiplication law**: for all `n ≤ m`,
`zeckendorfExpSum (fibMulZeckendorfList n m) = fibBasis n * fibBasis m`. -/
theorem zeckendorfExpSum_fibMulZeckendorfList {n m : ℕ} (hnm : n ≤ m) :
    zeckendorfExpSum (fibMulZeckendorfList n m) = fibBasis n * fibBasis m := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simp
  | one =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [fibMulZeckendorfList_one_of_lt hlt, zeckendorfExpSum_cons, zeckendorfExpSum_singleton]
      simp only [fibBasis_def, Nat.add_sub_cancel]
      have hfib1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have hfib2 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
      rw [show 1 + (k + 2) + 2 = k + 5 by omega]
      change Nat.fib (k + 5) + Nat.fib (k + 2) = 2 * Nat.fib (k + 4); omega
  | more n ih0 _ =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 2 n) hnm)
    have hnm' : n ≤ m' := by omega
    rw [fibMulZeckendorfList_add_two hnm', zeckendorfExpSum_cons, ih0 hnm',
      fibBasis_add_two_mul_add_two]

/-- The canonical Zeckendorf exponent list of `fibBasis n * fibBasis m` (`n ≤ m`) is
`fibMulZeckendorfList n m`. -/
theorem zeckendorfExp_fibBasis_mul {n m : ℕ} (hnm : n ≤ m) :
    zeckendorfExp (fibBasis n * fibBasis m) = fibMulZeckendorfList n m := by
  rw [← zeckendorfExpSum_fibMulZeckendorfList hnm]
  exact zeckendorfExp_zeckendorfExpSum (isZeckendorfExpRep_fibMulZeckendorfList hnm)

/-- Under `zeckendorfExpEquiv`, `fibBasis n * fibBasis m` (`n ≤ m`) maps to
`⟨fibMulZeckendorfList n m, isZeckendorfExpRep_fibMulZeckendorfList hnm⟩`. -/
theorem zeckendorfExpEquiv_fibBasis_mul {n m : ℕ} (hnm : n ≤ m) :
    zeckendorfExpEquiv (fibBasis n * fibBasis m) =
      ⟨fibMulZeckendorfList n m, isZeckendorfExpRep_fibMulZeckendorfList hnm⟩ := by
  ext1; exact zeckendorfExp_fibBasis_mul hnm

private lemma zeckendorfExpSum_map_range_append_singleton (k : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    zeckendorfExpSum ((List.range k).map f ++ [t]) =
      (∑ j ∈ Finset.range k, fibBasis (f j)) + fibBasis t := by
  rw [zeckendorfExpSum_append, zeckendorfExpSum_singleton, zeckendorfExpSum_def, List.map_map,
    Function.comp_def]
  congr 1

/-- **Even branch of four-periodic Fibonacci multiplication** (`2 * r ≤ m`):
`fibBasis (2 * r) * fibBasis m = (∑ j ∈ Finset.range r, fibBasis (2 * r + m - 4 * j)) +
fibBasis (m - 2 * r)`. -/
theorem fibBasis_two_mul_mul {r m : ℕ} (hrm : 2 * r ≤ m) :
    fibBasis (2 * r) * fibBasis m =
      (∑ j ∈ Finset.range r, fibBasis (2 * r + m - 4 * j)) + fibBasis (m - 2 * r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [← zeckendorfExpSum_fibMulZeckendorfList hrm,
      fibMulZeckendorfList_two_mul (Nat.pos_of_ne_zero hr0),
      zeckendorfExpSum_map_range_append_singleton]
/-- **Strict odd branch of four-periodic Fibonacci multiplication** (`2 * r + 1 < m`):
`fibBasis (2 * r + 1) * fibBasis m = (∑ j ∈ Finset.range (r + 1),
fibBasis (2 * r + 1 + m - 4 * j)) + fibBasis (m - (2 * r + 1) - 1)`. -/
theorem fibBasis_two_mul_add_one_mul_of_lt {r m : ℕ} (hlt : 2 * r + 1 < m) :
    fibBasis (2 * r + 1) * fibBasis m =
      (∑ j ∈ Finset.range (r + 1), fibBasis (2 * r + 1 + m - 4 * j)) +
        fibBasis (m - (2 * r + 1) - 1) := by
  rw [← zeckendorfExpSum_fibMulZeckendorfList hlt.le,
    fibMulZeckendorfList_two_mul_add_one_of_lt hlt, zeckendorfExpSum_map_range_append_singleton]
/-- **Diagonal odd branch of four-periodic Fibonacci multiplication**:
`fibBasis (2 * r + 1) * fibBasis (2 * r + 1) = (∑ j ∈ Finset.range (r + 1),
fibBasis ((2 * r + 1) + (2 * r + 1) - 4 * j)) + fibBasis 0`. -/
theorem fibBasis_two_mul_add_one_mul_self (r : ℕ) :
    fibBasis (2 * r + 1) * fibBasis (2 * r + 1) =
      (∑ j ∈ Finset.range (r + 1), fibBasis ((2 * r + 1) + (2 * r + 1) - 4 * j)) + fibBasis 0 := by
  rw [← zeckendorfExpSum_fibMulZeckendorfList (le_refl (2 * r + 1)),
    fibMulZeckendorfList_two_mul_add_one_self, zeckendorfExpSum_map_range_append_singleton]

/-- First inductive product relation: for `1 ≤ n`,
`fibBasis n * fibBasis n + fibBasis (n - 1) * fibBasis n = fibBasis n * fibBasis (n + 1)`. -/
theorem fibBasis_mul_self_add_pred_mul {n : ℕ} (hn : 1 ≤ n) :
    fibBasis n * fibBasis n + fibBasis (n - 1) * fibBasis n = fibBasis n * fibBasis (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, ← add_mul, add_comm (fibBasis (k + 1)), fibBasis_add_succ, mul_comm]
/-- Second inductive product relation: for `2 ≤ n`,
`fibBasis (n - 1) * fibBasis n + fibBasis (n - 2) * fibBasis n = fibBasis n * fibBasis n`. -/
theorem fibBasis_pred_mul_add_sub_two_mul {n : ℕ} (hn : 2 ≤ n) :
    fibBasis (n - 1) * fibBasis n + fibBasis (n - 2) * fibBasis n = fibBasis n * fibBasis n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, ← add_mul,
    add_comm (fibBasis (k + 1)), fibBasis_add_succ]
/-- Third inductive product relation:
`fibBasis n * fibBasis m + fibBasis n * fibBasis (m + 1) = fibBasis n * fibBasis (m + 2)`. -/
theorem fibBasis_mul_add_mul_succ (n m : ℕ) :
    fibBasis n * fibBasis m + fibBasis n * fibBasis (m + 1) = fibBasis n * fibBasis (m + 2) := by
  rw [← mul_add, fibBasis_add_succ]

end Papers.arxiv_2105_14537
