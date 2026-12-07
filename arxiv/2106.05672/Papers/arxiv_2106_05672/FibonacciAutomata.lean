module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05672.ZeckendorfDelta
public import Papers.arxiv_2106_05672.MorphicWords
public import TauCeti.Computability.DFAO
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases

/-!
# Fibonacci Automata, OEIS A270788 Coding, Coefficient Sequences, and Fractional-Part Formula

This module formalizes the combinatorial bridges connecting the Zeckendorf suffix parity class
`zeckSuffixClass`, the morphic sequence `oeisA270788`, the infinite Fibonacci word `fibWord` and
its first differences `fibDiff`, direct finite automata with output over Zeckendorf words, the
Section 5 coefficient sequences `seqR`, `seqT`, `seqS`, and the fractional-part representation of
`delta n` from `arXiv:2106.05672v2` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2106_05672.zeckSuffixClassZeroIdx` and
  `Papers.arxiv_2106_05672.oeisToSuffixCoding`: identification of `k ↦ zeckSuffixClass (k + 1)`
  with the `Fin 3` fixed point `oeisA270788ZeroIdx`
  (`isInfiniteFixedPoint_zeckSuffixClassZeroIdx`, `zeckSuffixClassZeroIdx_eq_oeisA270788ZeroIdx`,
  `zeckSuffixClass_eq_oeisToSuffixCoding_oeisA270788`).
* `Papers.arxiv_2106_05672.suffixToFib`, `Papers.arxiv_2106_05672.fibDiff`,
  `Papers.arxiv_2106_05672.suffixToFibDiff`: coding realizations of `List.fibonacciWord` /
  `fibWord` and its first differences `fibDiff n = f(n) - f(n + 1)` via `zeckSuffixClass`
  (`fibonacciWord_eq_decide_zeckSuffixClass`).
* `Papers.arxiv_2106_05672.mssFibDFAO`, `Papers.arxiv_2106_05672.remarkFibDFAO`,
  `Papers.arxiv_2106_05672.remarkPartialStep`: direct `DFAO` machines computing `fibWord n` from
  `zeckWordMSB (n - 1)` and `zeckWordMSB n`, together with the incomplete three-edge diagram
  `remarkPartialStep` failing on `zeckWordMSB 4 = [1, 0, 1]`.
* `Papers.arxiv_2106_05672.seqR`, `Papers.arxiv_2106_05672.seqT`,
  `Papers.arxiv_2106_05672.seqS`: ternary and four-valued integer coefficient sequences, their
  OEIS A270788 and predecessor characterizations, and the difference identity
  `seqS_eq_seqR_sub_succ`.
* `Papers.arxiv_2106_05672.delta_eq_sub_fract_beta_mul`,
  `Papers.arxiv_2106_05672.delta_denom_pos`,
  `Papers.arxiv_2106_05672.one_div_delta_eq_sqrt_five_div`: fractional-part formula for
  `delta n` and positivity/reciprocal identities for the infinite-series denominator.

## Source correspondence

* Section 3, Proposition 5 (`g0_5_.tex`, lines 206–228):
  `suffixToFib`, `fibWord_eq_suffixToFib_zeckSuffixClass`, `fibDiff`, `suffixToFibDiff`,
  `fibDiff_eq_suffixToFibDiff_zeckSuffixClass`, `mssFibDFAO`, `mssFibDFAO_output_zeckWordMSB_pred`.
* Section 3, Remark 1 (lines 230–248): `remarkFibDFAO`, `remarkFibDFAO_output_zeckWordMSB`,
  `remarkPartialStep`, `zeckSuffixClassZeroIdx`, `isInfiniteFixedPoint_zeckSuffixClassZeroIdx`,
  `zeckSuffixClassZeroIdx_eq_oeisA270788ZeroIdx`, `oeisToSuffixCoding`,
  `zeckSuffixClass_eq_oeisToSuffixCoding_oeisA270788`, `oeisA270788_eq_zeckSuffixClass_add_one`.
* Section 5.1 (lines 410–418, 511–516): `seqR`, `seqR_succ_eq_seqRZeroIdx`, `oeisToSeqR`,
  `seqR_eq_oeisToSeqR_oeisA270788`, `seqR_eq_one_iff`, `seqR_eq_neg_one_iff`, `seqT`,
  `seqT_eq_one_sub_seqR`, `oeisToSeqT`, `seqT_eq_oeisToSeqT_oeisA270788`.
* Section 5.2 (lines 520–530): `seqS`, `seqS_eq_two_iff`, `seqS_eq_seqR_sub_succ`.
* Section 5.2, Proposition 11 (lines 606–612): `delta_eq_sub_fract_beta_mul`, `delta_denom_pos`,
  `one_div_delta_eq_sqrt_five_div`.

## Formalization Notes

* In Remark 1 (`arXiv:2106.05672v2`, lines 232–246), the TikZ transition diagram depicts only
  three edges (`s_0 --1--> s_0`, `s_0 --0--> s_1`, `s_1 --0--> s_0`), omitting the transition from
  state `1` on input `1`. Unlike the `[MSS16]` automaton (which enters state `1` only after `1`, so
  `(1, 1)` cannot occur in valid Zeckendorf words), this swapped automaton enters state `1` after
  `0` and therefore encounters `(1, 1)` on valid Zeckendorf words such as
  `zeckWordMSB 4 = [1, 0, 1]` (`foldlM_remarkPartialStep_zeckWordMSB_four`). Adding the reset
  edge `s_1 --1--> s_0` yields the total automaton `remarkFibDFAO`, which computes `fibWord n` for
  all `n ≥ 1` (`remarkFibDFAO_output_zeckWordMSB`).
-/

public section

namespace Papers.arxiv_2106_05672

/-! ### 1. Remark 1: OEIS A270788 Coding to `zeckSuffixClass` -/

section OeisCoding

/-- Zero-indexed `Fin 3`-valued version of the Zeckendorf suffix parity class `d(k + 1)`. -/
def zeckSuffixClassZeroIdx (k : ℕ) : Fin 3 :=
  ⟨zeckSuffixClass (k + 1), zeckSuffixClass_lt_three (k + 1)⟩

/-- Explicit unfolding of `zeckSuffixClassZeroIdx`. -/
theorem zeckSuffixClassZeroIdx_def (k : ℕ) :
    zeckSuffixClassZeroIdx k = ⟨zeckSuffixClass (k + 1), zeckSuffixClass_lt_three (k + 1)⟩ := by
  rfl

/-- The numerical value `(zeckSuffixClassZeroIdx k).1` equals `zeckSuffixClass (k + 1)`. -/
@[simp] theorem val_zeckSuffixClassZeroIdx (k : ℕ) :
    (zeckSuffixClassZeroIdx k).1 = zeckSuffixClass (k + 1) := by
  rfl

private theorem length_oeisA270788Morphism_eq (a : Fin 3) :
    (oeisA270788Morphism (.of a)).toList.length = if a.1 = 1 then 1 else 2 := by
  fin_cases a <;> dsimp
  · rw [oeisA270788Morphism_zero]; decide
  · rw [oeisA270788Morphism_one]; decide
  · rw [oeisA270788Morphism_two]; decide

private theorem oeisA270788Morphism_getElem?_eq (a : Fin 3) (idx : ℕ)
    (hidx : idx < (oeisA270788Morphism (.of a)).toList.length) :
    (oeisA270788Morphism (.of a)).toList[idx]? =
      some ⟨if a.1 = 1 then 2 else if idx = 0 then 0 else 1, by split_ifs <;> decide⟩ := by
  fin_cases a <;> dsimp at hidx ⊢
  · rw [oeisA270788Morphism_zero] at hidx ⊢
    have hi : idx < 2 := by simpa using hidx
    by_cases h0 : idx = 0
    · subst h0; rfl
    · have h1 : idx = 1 := by omega
      subst h1; rfl
  · rw [oeisA270788Morphism_one] at hidx ⊢
    have hi : idx < 1 := by simpa using hidx
    have h0 : idx = 0 := by omega
    subst h0; rfl
  · rw [oeisA270788Morphism_two] at hidx ⊢
    have hi : idx < 2 := by simpa using hidx
    by_cases h0 : idx = 0
    · subst h0; rfl
    · have h1 : idx = 1 := by omega
      subst h1; rfl

private theorem oeisA270788Morphism_getElem_val (a : Fin 3) (idx : ℕ)
    (hidx : idx < (oeisA270788Morphism (.of a)).toList.length) :
    ((oeisA270788Morphism (.of a)).toList[idx]).1 =
      if a.1 = 1 then 2 else if idx = 0 then 0 else 1 := by
  have hget := (List.getElem?_eq_getElem hidx).symm.trans
    (oeisA270788Morphism_getElem?_eq a idx hidx)
  exact congrArg Fin.val (Option.some.inj hget)

private def oeisBlockOffset (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (oeisA270788Morphism (.of (zeckSuffixClassZeroIdx j))).toList.length

private theorem oeisBlockOffset_eq_tau0 (m : ℕ) : oeisBlockOffset m = tau0 m := by
  induction m with
  | zero => simp [oeisBlockOffset, Nat.fibSuccShift_zero]
  | succ m ih =>
    rw [oeisBlockOffset, Finset.sum_range_succ, ← oeisBlockOffset, ih,
      length_oeisA270788Morphism_eq, val_zeckSuffixClassZeroIdx]
    cases m with
    | zero =>
      simp only [zero_add, zeckSuffixClass_one, Nat.fibSuccShift_zero, tau0_one]
      decide
    | succ k =>
      exact (tau0_succ_eq (n := k + 1) (by omega)).symm

/-- The zero-indexed sequence `k ↦ zeckSuffixClass (k + 1)` is an infinite fixed point of
`oeisA270788Morphism`. -/
theorem isInfiniteFixedPoint_zeckSuffixClassZeroIdx :
    FreeMonoid.IsInfiniteFixedPoint oeisA270788Morphism zeckSuffixClassZeroIdx := by
  refine isInfiniteFixedPoint_of_blocks isNonErasing_oeisA270788Morphism fun m i ↦ ?_
  rcases i with ⟨idx, hidx⟩
  apply Fin.ext
  dsimp only
  rw [show (∑ j ∈ Finset.range m,
      (oeisA270788Morphism (.of (zeckSuffixClassZeroIdx j))).toList.length) =
    oeisBlockOffset m from rfl, oeisBlockOffset_eq_tau0, oeisA270788Morphism_getElem_val _ idx hidx]
  simp only [val_zeckSuffixClassZeroIdx]
  rw [length_oeisA270788Morphism_eq, val_zeckSuffixClassZeroIdx] at hidx
  cases m with
  | zero =>
    simp only [Nat.fibSuccShift_zero, zero_add, zeckSuffixClass_one] at hidx ⊢
    have hlt2 : idx < 2 := by
      split_ifs at hidx <;> omega
    by_cases h0 : idx = 0
    · rw [h0]; simp [zeckSuffixClass_one]
    · have h1 : idx = 1 := by omega
      rw [h1]; simp [zeckSuffixClass_two]
  | succ k =>
    have hm : 1 ≤ k + 1 := by omega
    by_cases hd1 : zeckSuffixClass (k + 1 + 1) = 1
    · have hi : idx = 0 := by
        simp only [hd1, ↓reduceIte] at hidx
        omega
      have hm0 : zeckSuffixClass (k + 1) = 0 := (zeckSuffixClass_succ_eq_one_iff hm).mp hd1
      have hmem : tau1 (k + 1) ∈ tau1 '' {n : ℕ | 1 ≤ n ∧ zeckSuffixClass n = 0} :=
        ⟨k + 1, ⟨hm, hm0⟩, rfl⟩
      rw [tau1_image_zero] at hmem
      rcases hmem with ⟨_, hd2⟩
      rw [tau1_eq_tau0_add_one] at hd2
      simp only [hd1, ↓reduceIte, hi, add_zero]
      exact hd2
    · have hm_ne0 : zeckSuffixClass (k + 1) ≠ 0 :=
        mt (zeckSuffixClass_succ_eq_one_iff hm).mpr hd1
      have hm12 : zeckSuffixClass (k + 1) = 1 ∨ zeckSuffixClass (k + 1) = 2 := by
        have := zeckSuffixClass_lt_three (k + 1); omega
      have hmem : tau1 (k + 1) ∈ tau1 '' {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨
          zeckSuffixClass n = 2)} := ⟨k + 1, ⟨hm, hm12⟩, rfl⟩
      rw [tau1_image_one_or_two] at hmem
      rcases hmem with ⟨htau2, htau0⟩
      rw [tau1_eq_tau0_add_one] at htau2 htau0
      have hi : idx < 2 := by
        split_ifs at hidx
        omega
      simp only [hd1, ↓reduceIte]
      by_cases h0 : idx = 0
      · simp only [h0, ↓reduceIte, add_zero]
        exact htau0
      · have h1 : idx = 1 := by omega
        rw [h1]
        simp only [show (if (1 : ℕ) = 0 then 0 else 1) = 1 from rfl]
        exact zeckSuffixClass_succ_of_eq_zero (n := tau0 (k + 1) + 1) (by omega) htau0

/-- `zeckSuffixClassZeroIdx` agrees pointwise with `oeisA270788ZeroIdx`. -/
theorem zeckSuffixClassZeroIdx_eq_oeisA270788ZeroIdx (k : ℕ) :
    zeckSuffixClassZeroIdx k = oeisA270788ZeroIdx k := by
  have h0 : zeckSuffixClassZeroIdx 0 = 0 := Fin.ext zeckSuffixClass_one
  exact congrFun
    (eq_oeisA270788ZeroIdx_of_isInfiniteFixedPoint isInfiniteFixedPoint_zeckSuffixClassZeroIdx h0) k

/-- For every `k : ℕ`, `zeckSuffixClass (k + 1) = (oeisA270788ZeroIdx k).1`. -/
theorem zeckSuffixClass_succ_eq_oeisA270788ZeroIdx (k : ℕ) :
    zeckSuffixClass (k + 1) = (oeisA270788ZeroIdx k).1 :=
  congrArg Fin.val (zeckSuffixClassZeroIdx_eq_oeisA270788ZeroIdx k)

/-- Letter coding `1 ↦ 0`, `2 ↦ 1`, `3 ↦ 2` from OEIS A270788 values to `zeckSuffixClass`. -/
def oeisToSuffixCoding : ℕ → ℕ
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | _ => 0

/-- `oeisToSuffixCoding 1 = 0`. -/
@[simp] theorem oeisToSuffixCoding_one : oeisToSuffixCoding 1 = 0 := by rfl

/-- `oeisToSuffixCoding 2 = 1`. -/
@[simp] theorem oeisToSuffixCoding_two : oeisToSuffixCoding 2 = 1 := by rfl

/-- `oeisToSuffixCoding 3 = 2`. -/
@[simp] theorem oeisToSuffixCoding_three : oeisToSuffixCoding 3 = 2 := by rfl

/-- For every `1 ≤ n`, `oeisA270788 n = zeckSuffixClass n + 1`. -/
theorem oeisA270788_eq_zeckSuffixClass_add_one {n : ℕ} (hn : 1 ≤ n) :
    oeisA270788 n = zeckSuffixClass n + 1 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [oeisA270788_succ, zeckSuffixClass_succ_eq_oeisA270788ZeroIdx]

/-- For every `1 ≤ n`, `zeckSuffixClass n` is the image of `oeisA270788 n` under
`oeisToSuffixCoding`. -/
theorem zeckSuffixClass_eq_oeisToSuffixCoding_oeisA270788 {n : ℕ} (hn : 1 ≤ n) :
    zeckSuffixClass n = oeisToSuffixCoding (oeisA270788 n) := by
  rw [oeisA270788_eq_zeckSuffixClass_add_one hn]
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> rfl

end OeisCoding

/-! ### 2. Fibonacci Word and First-Difference Coding via `zeckSuffixClass` -/

section FibDiffCoding

/-- Letter coding `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 0` sending `zeckSuffixClass n` to `fibWord n`. -/
def suffixToFib : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- `suffixToFib 0 = 0`. -/
@[simp] theorem suffixToFib_zero : suffixToFib 0 = 0 := by rfl

/-- `suffixToFib 1 = 1`. -/
@[simp] theorem suffixToFib_one : suffixToFib 1 = 1 := by rfl

/-- `suffixToFib 2 = 0`. -/
@[simp] theorem suffixToFib_two : suffixToFib 2 = 0 := by rfl

private def suffixToFibBool : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => false

/-- For every `n : ℕ`, `List.fibonacciWord n = decide (zeckSuffixClass (n + 1) = 1)`. -/
theorem fibonacciWord_eq_decide_zeckSuffixClass (n : ℕ) :
    List.fibonacciWord n = decide (zeckSuffixClass (n + 1) = 1) := by
  have hint : ∀ a : Fin 3,
      (oeisA270788Morphism (.of a)).toList.map suffixToFibBool =
        (fibMorphism (.of (suffixToFibBool a))).toList := by
    intro a
    fin_cases a
    · dsimp [suffixToFibBool]; rw [oeisA270788Morphism_zero, fibMorphism_of_false]; rfl
    · dsimp [suffixToFibBool]; rw [oeisA270788Morphism_one, fibMorphism_of_true]; rfl
    · dsimp [suffixToFibBool]; rw [oeisA270788Morphism_two, fibMorphism_of_false]; rfl
  have hfp : FreeMonoid.IsInfiniteFixedPoint fibMorphism
      (fun k ↦ suffixToFibBool (zeckSuffixClassZeroIdx k)) :=
    isInfiniteFixedPoint_comp_of_map_eq hint isInfiniteFixedPoint_zeckSuffixClassZeroIdx
  have heq : (fun k ↦ suffixToFibBool (zeckSuffixClassZeroIdx k)) = List.fibonacciWord :=
    eq_fibonacciWord_of_isInfiniteFixedPoint hfp
  rw [← congrFun heq n]
  have hlt := zeckSuffixClass_lt_three (n + 1)
  have hcases : zeckSuffixClass (n + 1) = 0 ∨ zeckSuffixClass (n + 1) = 1 ∨
      zeckSuffixClass (n + 1) = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hz : zeckSuffixClassZeroIdx n = 0 := Fin.ext h0
    rw [hz, h0]; rfl
  · have hz : zeckSuffixClassZeroIdx n = 1 := Fin.ext h1
    rw [hz, h1]; rfl
  · have hz : zeckSuffixClassZeroIdx n = 2 := Fin.ext h2
    rw [hz, h2]; rfl

/-- For every `1 ≤ n`, `fibWord n = suffixToFib (zeckSuffixClass n)`. -/
theorem fibWord_eq_suffixToFib_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    fibWord n = suffixToFib (zeckSuffixClass n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [fibWord_succ, fibonacciWord_eq_decide_zeckSuffixClass]
    have hlt := zeckSuffixClass_lt_three (k + 1)
    have hcases : zeckSuffixClass (k + 1) = 0 ∨ zeckSuffixClass (k + 1) = 1 ∨
        zeckSuffixClass (k + 1) = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl

/-- For every `1 ≤ n`, `fibWord n = 1` iff `zeckSuffixClass n = 1`. -/
theorem fibWord_eq_one_iff_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    fibWord n = 1 ↔ zeckSuffixClass n = 1 := by
  rw [fibWord_eq_suffixToFib_zeckSuffixClass hn]
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with h | h | h <;> simp [h]

/-- For every `1 ≤ n`, `fibWord n = 0` iff `zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2`. -/
theorem fibWord_eq_zero_iff_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    fibWord n = 0 ↔ zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2 := by
  rw [fibWord_eq_suffixToFib_zeckSuffixClass hn]
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with h | h | h <;> simp [h]

/-- The first-difference sequence `h(n) = f(n) - f(n + 1)` for `1 ≤ n`, extended by
`fibDiff 0 = 0`. -/
def fibDiff (n : ℕ) : ℤ :=
  if n = 0 then 0 else (fibWord n : ℤ) - (fibWord (n + 1) : ℤ)

/-- Explicit unfolding of `fibDiff`. -/
theorem fibDiff_def (n : ℕ) :
    fibDiff n = if n = 0 then 0 else (fibWord n : ℤ) - (fibWord (n + 1) : ℤ) := by
  rfl

/-- `fibDiff 0 = 0`. -/
@[simp] theorem fibDiff_zero : fibDiff 0 = 0 := by rfl

/-- For every `1 ≤ n`, `fibDiff n = (fibWord n : ℤ) - (fibWord (n + 1) : ℤ)`. -/
theorem fibDiff_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    fibDiff n = (fibWord n : ℤ) - (fibWord (n + 1) : ℤ) := by
  rw [fibDiff_def]
  split_ifs
  · omega
  · rfl

/-- Letter coding `0 ↦ -1`, `1 ↦ 1`, `2 ↦ 0` sending `zeckSuffixClass n` to `fibDiff n`. -/
def suffixToFibDiff : ℕ → ℤ
  | 0 => -1
  | 1 => 1
  | _ => 0

/-- `suffixToFibDiff 0 = -1`. -/
@[simp] theorem suffixToFibDiff_zero : suffixToFibDiff 0 = -1 := by rfl

/-- `suffixToFibDiff 1 = 1`. -/
@[simp] theorem suffixToFibDiff_one : suffixToFibDiff 1 = 1 := by rfl

/-- `suffixToFibDiff 2 = 0`. -/
@[simp] theorem suffixToFibDiff_two : suffixToFibDiff 2 = 0 := by rfl

/-- For every `1 ≤ n`, `fibDiff n = suffixToFibDiff (zeckSuffixClass n)`. -/
theorem fibDiff_eq_suffixToFibDiff_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    fibDiff n = suffixToFibDiff (zeckSuffixClass n) := by
  rw [fibDiff_of_one_le hn]
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · have hf0 : fibWord n = 0 := (fibWord_eq_zero_iff_zeckSuffixClass hn).mpr (Or.inl hd0)
    have hs1 : zeckSuffixClass (n + 1) = 1 := zeckSuffixClass_succ_of_eq_zero hn hd0
    have hf1 : fibWord (n + 1) = 1 := (fibWord_eq_one_iff_zeckSuffixClass (by omega)).mpr hs1
    rw [hd0, hf0, hf1]; rfl
  · have hf1 : fibWord n = 1 := (fibWord_eq_one_iff_zeckSuffixClass hn).mpr hd1
    have hs20 : zeckSuffixClass (n + 1) = 2 ∨ zeckSuffixClass (n + 1) = 0 :=
      zeckSuffixClass_succ_of_eq_one hn hd1
    have hf0 : fibWord (n + 1) = 0 :=
      (fibWord_eq_zero_iff_zeckSuffixClass (by omega)).mpr hs20.symm
    rw [hd1, hf1, hf0]; rfl
  · have hf0 : fibWord n = 0 := (fibWord_eq_zero_iff_zeckSuffixClass hn).mpr (Or.inr hd2)
    have hs0 : zeckSuffixClass (n + 1) = 0 := zeckSuffixClass_succ_of_eq_two hn hd2
    have hf1 : fibWord (n + 1) = 0 :=
      (fibWord_eq_zero_iff_zeckSuffixClass (by omega)).mpr (Or.inl hs0)
    rw [hd2, hf0, hf1]; rfl

end FibDiffCoding

/-! ### 3. Direct Automata for the Infinite Fibonacci Word -/

section DirectAutomata

/-- Direct finite automaton with output computing `fibWord n` on input `zeckWordMSB (n - 1)`,
completing the diagram with `step 1 1 = 1` (never reached on valid Zeckendorf words). -/
def mssFibDFAO : TauCeti.DFAO (Fin 2) (Fin 2) ℕ where
  step s a := match s, a with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 0
    | 1, 1 => 1
  start := 0
  output s := s.1

private theorem mssFibDFAO_step_eq (s a : Fin 2) : mssFibDFAO.step s a = a := by
  fin_cases s <;> fin_cases a <;> rfl

/-- For every `1 ≤ n`, running `mssFibDFAO` on `zeckWordMSB (n - 1)` outputs `fibWord n`. -/
theorem mssFibDFAO_output_zeckWordMSB_pred {n : ℕ} (hn : 1 ≤ n) :
    mssFibDFAO.output (mssFibDFAO.eval (zeckWordMSB (n - 1))) = fibWord n := by
  cases hm : n - 1 with
  | zero =>
    have hn1 : n = 1 := by omega
    rw [hn1, zeckWordMSB_zero, TauCeti.DFAO.eval_nil]
    exact fibWord_one.symm
  | succ k =>
    have hn_eq : n = (k + 1) + 1 := by omega
    set m : ℕ := k + 1
    have hm1 : 1 ≤ m := by omega
    have hne : zeckWordMSB m ≠ [] := by
      intro hnil
      have hh := head?_zeckWordMSB hm1
      rw [hnil, List.head?_nil] at hh
      simp at hh
    have hsplit := List.dropLast_append_getLast hne
    set p : List (Fin 2) := (zeckWordMSB m).dropLast
    set a : Fin 2 := (zeckWordMSB m).getLast hne
    have heval : mssFibDFAO.eval (zeckWordMSB m) = a := by
      rw [← hsplit, TauCeti.DFAO.eval_append_singleton, mssFibDFAO_step_eq]
    have hout : mssFibDFAO.output (mssFibDFAO.eval (zeckWordMSB m)) = a.1 := by
      rw [heval]; rfl
    rw [hn_eq, hout]
    have ha_iff : a = 1 ↔ [1] <:+ zeckWordMSB m := by
      constructor
      · intro ha1
        refine ⟨p, ?_⟩
        simpa [ha1] using hsplit
      · rintro ⟨q, hq⟩
        have hlast := congrArg List.getLast? hsplit
        have hlast' := congrArg List.getLast? hq
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast hlast'
        simp only [List.getLast?_singleton] at hlast hlast'
        exact Option.some.inj (hlast.trans hlast'.symm)
    have hfib_iff : fibWord (m + 1) = 1 ↔ a = 1 := by
      rw [ha_iff, fibWord_eq_one_iff_zeckSuffixClass (by omega),
        zeckSuffixClass_succ_eq_one_iff hm1, zeckSuffixClass_eq_zero_iff hm1]
    have hle : fibWord (m + 1) ≤ 1 := fibWord_le_one (m + 1)
    by_cases ha1 : a = 1
    · have hfib1 : fibWord (m + 1) = 1 := hfib_iff.mpr ha1
      rw [ha1, hfib1]; rfl
    · have ha0 : a.1 = 0 := by
        have := a.2
        have : a.1 ≠ 1 := fun h ↦ ha1 (Fin.ext h)
        omega
      have hfib_ne1 : fibWord (m + 1) ≠ 1 := mt hfib_iff.mp ha1
      omega

/-- Direct finite automaton with output computing `fibWord n` on input `zeckWordMSB n`, obtained
by completing the Remark 1 transition diagram with the reset edge `step 1 1 = 0`. -/
def remarkFibDFAO : TauCeti.DFAO (Fin 2) (Fin 2) ℕ where
  step s a := match s, a with
    | 0, 1 => 0
    | 0, 0 => 1
    | 1, 0 => 0
    | 1, 1 => 0
  start := 0
  output s := s.1

private theorem remarkFibDFAO_step_one (s : Fin 2) : remarkFibDFAO.step s 1 = 0 := by
  fin_cases s <;> rfl

private theorem remarkFibDFAO_step_zero_val (s : Fin 2) :
    (remarkFibDFAO.step s 0).1 = (s.1 + 1) % 2 := by
  fin_cases s <;> rfl

private theorem remarkFibDFAO_evalFrom_replicate_zero (k : ℕ) (s : Fin 2) :
    remarkFibDFAO.evalFrom s (List.replicate k 0) =
      ⟨(s.1 + k) % 2, Nat.mod_lt _ (by decide)⟩ := by
  induction k generalizing s with
  | zero =>
    simp only [List.replicate_zero, TauCeti.DFAO.evalFrom_nil, add_zero]
    ext
    exact (Nat.mod_eq_of_lt s.2).symm
  | succ k ih =>
    rw [List.replicate_succ, TauCeti.DFAO.evalFrom_cons, ih]
    ext
    simp only [remarkFibDFAO_step_zero_val]
    omega

/-- For every `1 ≤ n`, running `remarkFibDFAO` on `zeckWordMSB n` outputs `fibWord n`. -/
theorem remarkFibDFAO_output_zeckWordMSB {n : ℕ} (hn : 1 ≤ n) :
    remarkFibDFAO.output (remarkFibDFAO.eval (zeckWordMSB n)) = fibWord n := by
  set m : ℕ := zeckTrailingZeros n
  have hsuf : ([1] ++ List.replicate m 0) <:+ zeckWordMSB n :=
    (one_append_replicate_zero_isSuffix_zeckWordMSB_iff hn m).mpr rfl
  rcases hsuf with ⟨p, hp⟩
  have heval : remarkFibDFAO.eval (zeckWordMSB n) = ⟨m % 2, Nat.mod_lt m (by decide)⟩ := by
    rw [← hp, TauCeti.DFAO.eval_append, List.singleton_append, TauCeti.DFAO.evalFrom_cons,
      remarkFibDFAO_step_one, remarkFibDFAO_evalFrom_replicate_zero]
    simp
  have hout : remarkFibDFAO.output (remarkFibDFAO.eval (zeckWordMSB n)) = m % 2 := by
    rw [heval]; rfl
  rw [hout, fibWord_eq_suffixToFib_zeckSuffixClass hn, zeckSuffixClass_def]
  split_ifs with hn0 h0 h1
  · omega
  · simp [m, h0]
  · simp [m, h1]
  · change m % 2 = 0
    omega

/-- Literal three-edge partial transition function from the Remark 1 diagram, returning `none`
on `(1, 1)`. -/
def remarkPartialStep : Fin 2 → Fin 2 → Option (Fin 2)
  | 0, 1 => some 0
  | 0, 0 => some 1
  | 1, 0 => some 0
  | 1, 1 => none

/-- The MSB Zeckendorf word of `4` is `[1, 0, 1]`. -/
theorem zeckWordMSB_four : zeckWordMSB 4 = [1, 0, 1] := by
  have hbit : ∀ j, zeckBit 4 j = if j = 0 ∨ j = 2 then 1 else 0 := by
    let ε : ℕ → ℕ := fun j ↦ if j = 0 ∨ j = 2 then 1 else 0
    have hfin : (Function.support ε).Finite := by
      refine (Set.finite_Iio 3).subset fun j hj ↦ ?_
      simp only [Function.mem_support, ne_eq, ε] at hj
      simp only [Set.mem_Iio]
      by_contra hlt
      have hne : ¬ (j = 0 ∨ j = 2) := by omega
      simp [hne] at hj
    have hle : ∀ j, ε j ≤ 1 := fun j ↦ by simp only [ε]; split_ifs <;> omega
    have hadj : ∀ j, ε j * ε (j + 1) = 0 := fun j ↦ by
      simp only [ε]
      split_ifs with h1 h2
      · rcases h1 with rfl | rfl <;> simp at h2
      · simp
      · simp
      · simp
    have hsum : (∑' j : ℕ, ε j * Nat.fib (j + 2)) = 4 := by
      rw [tsum_eq_sum (s := {0, 2})]
      · have h02 : (0 : ℕ) ∉ ({2} : Finset ℕ) := by decide
        rw [Finset.sum_insert h02, Finset.sum_singleton]
        simp only [ε, true_or, or_true, ↓reduceIte, one_mul]
        decide
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [ε, hj]
    exact fun j ↦ (congrFun (eq_zeckBit_of_tsum_fib_eq hfin hle hadj hsum) j).symm
  have hlen : (zeckWordMSB 4).length = 3 := by
    have hg_lt : (4 : ℕ).greatestFib < 5 := Nat.greatestFib_lt.mpr (by decide)
    have h4_ge : 4 ≤ (4 : ℕ).greatestFib := Nat.le_greatestFib.mpr (by decide)
    rw [length_zeckWordMSB]; omega
  have hval (j : ℕ) (hj1 : j < (zeckWordMSB 4).length) :
      ((zeckWordMSB 4)[j]'hj1).1 = if 2 - j = 0 ∨ 2 - j = 2 then 1 else 0 := by
    have hj_lt : j < 3 := by omega
    have hrev_idx : 2 - j < (zeckWordMSB 4).length := by omega
    have hbit_rev := zeckBit_eq_of_zeckWordMSB 4 (2 - j)
    split_ifs at hbit_rev
    have heq_get : (zeckWordMSB 4)[j]'hj1 =
        (zeckWordMSB 4).reverse[2 - j]'(by simpa using hrev_idx) := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [heq_get, ← hbit_rev, hbit (2 - j)]
  refine List.ext_getElem (by simpa using hlen) fun k hk1 hk2 ↦ ?_
  apply Fin.ext
  rw [hval k hk1]
  have hk_lt : k < 3 := by omega
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> simp

/-- Counterexample witnessing the missing transition in Remark 1: running `remarkPartialStep` on
`zeckWordMSB 4 = [1, 0, 1]` halts with `none`. -/
theorem foldlM_remarkPartialStep_zeckWordMSB_four :
    List.foldlM remarkPartialStep 0 (zeckWordMSB 4) = none := by
  rw [zeckWordMSB_four]
  rfl

end DirectAutomata

/-! ### 4. Section 5 Coefficient Sequences `seqR`, `seqT`, and `seqS` -/

section CoefficientSequences

/-- The ternary integer sequence `r(n)` coded from `zeckSuffixClass n` by `0 ↦ 0`, `1 ↦ 1`,
`2 ↦ -1`, extended by `seqR 0 = 0`. -/
def seqR (n : ℕ) : ℤ :=
  if n = 0 then 0 else if zeckSuffixClass n = 0 then 0 else if zeckSuffixClass n = 1 then 1 else -1

/-- Explicit unfolding of `seqR`. -/
theorem seqR_def (n : ℕ) :
    seqR n = if n = 0 then 0 else if zeckSuffixClass n = 0 then 0
      else if zeckSuffixClass n = 1 then 1 else -1 := by
  rfl

/-- `seqR 0 = 0`. -/
@[simp] theorem seqR_zero : seqR 0 = 0 := by rfl

/-- `seqR 1 = 0`. -/
theorem seqR_one : seqR 1 = 0 := by simp [seqR_def, zeckSuffixClass_one]

/-- `seqR 2 = 1`. -/
theorem seqR_two : seqR 2 = 1 := by simp [seqR_def, zeckSuffixClass_two]

/-- `seqR 3 = -1`. -/
theorem seqR_three : seqR 3 = -1 := by simp [seqR_def, zeckSuffixClass_three]

/-- If `1 ≤ n` and `zeckSuffixClass n = 0`, then `seqR n = 0`. -/
theorem seqR_eq_zero_of_zeckSuffixClass_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (hd : zeckSuffixClass n = 0) : seqR n = 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [seqR_def]
  simp only [hn0, hd, ↓reduceIte]

/-- If `1 ≤ n` and `zeckSuffixClass n = 1`, then `seqR n = 1`. -/
theorem seqR_eq_one_of_zeckSuffixClass_eq_one {n : ℕ} (hn : 1 ≤ n)
    (hd : zeckSuffixClass n = 1) : seqR n = 1 := by
  have hn0 : n ≠ 0 := by omega
  rw [seqR_def]
  simp only [hn0, hd, ↓reduceIte]
  decide

/-- If `1 ≤ n` and `zeckSuffixClass n = 2`, then `seqR n = -1`. -/
theorem seqR_eq_neg_one_of_zeckSuffixClass_eq_two {n : ℕ} (hn : 1 ≤ n)
    (hd : zeckSuffixClass n = 2) : seqR n = -1 := by
  have hn0 : n ≠ 0 := by omega
  have hne0 : zeckSuffixClass n ≠ 0 := by omega
  have hne1 : zeckSuffixClass n ≠ 1 := by omega
  rw [seqR_def]
  simp only [hn0, hne0, hne1, ↓reduceIte]

/-- For every `1 ≤ n`, `seqR n = 0` iff `zeckSuffixClass n = 0`. -/
theorem seqR_eq_zero_iff_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    seqR n = 0 ↔ zeckSuffixClass n = 0 := by
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · rw [seqR_eq_zero_of_zeckSuffixClass_eq_zero hn hd0, hd0]; simp
  · rw [seqR_eq_one_of_zeckSuffixClass_eq_one hn hd1]; omega
  · rw [seqR_eq_neg_one_of_zeckSuffixClass_eq_two hn hd2]; omega

/-- For every `1 ≤ n`, `seqR n = 1` iff `zeckSuffixClass n = 1`. -/
theorem seqR_eq_one_iff_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    seqR n = 1 ↔ zeckSuffixClass n = 1 := by
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · rw [seqR_eq_zero_of_zeckSuffixClass_eq_zero hn hd0]; omega
  · rw [seqR_eq_one_of_zeckSuffixClass_eq_one hn hd1, hd1]; simp
  · rw [seqR_eq_neg_one_of_zeckSuffixClass_eq_two hn hd2]; omega

/-- For every `1 ≤ n`, `seqR n = -1` iff `zeckSuffixClass n = 2`. -/
theorem seqR_eq_neg_one_iff_zeckSuffixClass {n : ℕ} (hn : 1 ≤ n) :
    seqR n = -1 ↔ zeckSuffixClass n = 2 := by
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · rw [seqR_eq_zero_of_zeckSuffixClass_eq_zero hn hd0]; omega
  · rw [seqR_eq_one_of_zeckSuffixClass_eq_one hn hd1]; omega
  · rw [seqR_eq_neg_one_of_zeckSuffixClass_eq_two hn hd2, hd2]; simp

/-- Every term of `seqR` satisfies `|seqR n| ≤ 1`. -/
theorem abs_seqR_le_one (n : ℕ) : |seqR n| ≤ 1 := by
  rw [seqR_def]; split_ifs <;> norm_num

private def suffixToSeqRCoding : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

/-- For every `k : ℕ`, `seqR (k + 1)` coincides with `seqRZeroIdx k`. -/
theorem seqR_succ_eq_seqRZeroIdx (k : ℕ) : seqR (k + 1) = seqRZeroIdx k := by
  have hint : ∀ a : Fin 3,
      (oeisA270788Morphism (.of a)).toList.map suffixToSeqRCoding =
        (seqRMorphism (.of (suffixToSeqRCoding a))).toList := by
    intro a
    fin_cases a
    · dsimp [suffixToSeqRCoding]; rw [oeisA270788Morphism_zero, seqRMorphism_zero]; rfl
    · dsimp [suffixToSeqRCoding]; rw [oeisA270788Morphism_one, seqRMorphism_one]; rfl
    · dsimp [suffixToSeqRCoding]; rw [oeisA270788Morphism_two, seqRMorphism_neg_one]; rfl
  have hfp : FreeMonoid.IsInfiniteFixedPoint seqRMorphism
      (fun m ↦ suffixToSeqRCoding (zeckSuffixClassZeroIdx m)) :=
    isInfiniteFixedPoint_comp_of_map_eq hint isInfiniteFixedPoint_zeckSuffixClassZeroIdx
  have h0 : suffixToSeqRCoding (zeckSuffixClassZeroIdx 0) = 0 := by
    have hz0 : zeckSuffixClassZeroIdx 0 = 0 := Fin.ext zeckSuffixClass_one
    rw [hz0]; rfl
  have heq : (fun m ↦ suffixToSeqRCoding (zeckSuffixClassZeroIdx m)) = seqRZeroIdx :=
    eq_seqRZeroIdx_of_isInfiniteFixedPoint hfp h0
  rw [← congrFun heq k]
  have hlt := zeckSuffixClass_lt_three (k + 1)
  have hcases : zeckSuffixClass (k + 1) = 0 ∨ zeckSuffixClass (k + 1) = 1 ∨
      zeckSuffixClass (k + 1) = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · have hz : zeckSuffixClassZeroIdx k = 0 := Fin.ext hd0
    rw [hz, seqR_eq_zero_of_zeckSuffixClass_eq_zero (by omega) hd0]; rfl
  · have hz : zeckSuffixClassZeroIdx k = 1 := Fin.ext hd1
    rw [hz, seqR_eq_one_of_zeckSuffixClass_eq_one (by omega) hd1]; rfl
  · have hz : zeckSuffixClassZeroIdx k = 2 := Fin.ext hd2
    rw [hz, seqR_eq_neg_one_of_zeckSuffixClass_eq_two (by omega) hd2]; rfl

/-- The shifted sequence `k ↦ seqR (k + 1)` is an infinite fixed point of `seqRMorphism`. -/
theorem isInfiniteFixedPoint_seqR_succ :
    FreeMonoid.IsInfiniteFixedPoint seqRMorphism (fun k ↦ seqR (k + 1)) := by
  have hfun : (fun k ↦ seqR (k + 1)) = seqRZeroIdx := funext seqR_succ_eq_seqRZeroIdx
  rw [hfun]
  exact isInfiniteFixedPoint_seqRZeroIdx

/-- Letter coding `1 ↦ 0`, `2 ↦ 1`, `3 ↦ -1` from OEIS A270788 values to `seqR`. -/
def oeisToSeqR : ℕ → ℤ
  | 1 => 0
  | 2 => 1
  | 3 => -1
  | _ => 0

/-- `oeisToSeqR 1 = 0`. -/
@[simp] theorem oeisToSeqR_one : oeisToSeqR 1 = 0 := by rfl

/-- `oeisToSeqR 2 = 1`. -/
@[simp] theorem oeisToSeqR_two : oeisToSeqR 2 = 1 := by rfl

/-- `oeisToSeqR 3 = -1`. -/
@[simp] theorem oeisToSeqR_three : oeisToSeqR 3 = -1 := by rfl

/-- For every `1 ≤ n`, `seqR n` is the image of `oeisA270788 n` under `oeisToSeqR`. -/
theorem seqR_eq_oeisToSeqR_oeisA270788 {n : ℕ} (hn : 1 ≤ n) :
    seqR n = oeisToSeqR (oeisA270788 n) := by
  rw [oeisA270788_eq_zeckSuffixClass_add_one hn]
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · rw [seqR_eq_zero_of_zeckSuffixClass_eq_zero hn hd0, hd0]; rfl
  · rw [seqR_eq_one_of_zeckSuffixClass_eq_one hn hd1, hd1]; rfl
  · rw [seqR_eq_neg_one_of_zeckSuffixClass_eq_two hn hd2, hd2]; rfl

/-- For every `2 ≤ n`, `seqR n = 1` iff `zeckSuffixClass (n - 1) = 0` and
`delta n = delta (n - 1) + beta / √5`. -/
theorem seqR_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    seqR n = 1 ↔ zeckSuffixClass (n - 1) = 0 ∧ delta n = delta (n - 1) + beta / √5 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  constructor
  · intro hr1
    have hd1 : zeckSuffixClass (k + 1) = 1 :=
      (seqR_eq_one_iff_zeckSuffixClass (by omega)).mp hr1
    have hkd0 : zeckSuffixClass k = 0 := (zeckSuffixClass_succ_eq_one_iff hk).mp hd1
    have hbit : lastZeckBit k = 1 := (zeckSuffixClass_eq_zero_iff_lastZeckBit hk).mp hkd0
    have hdiff := delta_succ_sub_delta_of_lastZeckBit_eq_one hbit
    exact ⟨hkd0, by linarith⟩
  · rintro ⟨hkd0, _⟩
    exact seqR_eq_one_of_zeckSuffixClass_eq_one (by omega)
      (zeckSuffixClass_succ_of_eq_zero hk hkd0)

/-- For every `2 ≤ n`, `seqR n = -1` iff `n - 1 = tau0 m` for some `1 ≤ m` with
`zeckSuffixClass m = 0` and `delta n = delta (n - 1) + beta ^ 2 / √5`. -/
theorem seqR_eq_neg_one_iff {n : ℕ} (hn : 2 ≤ n) :
    seqR n = -1 ↔
      (∃ m : ℕ, 1 ≤ m ∧ zeckSuffixClass m = 0 ∧ tau0 m = n - 1) ∧
        delta n = delta (n - 1) + beta ^ 2 / √5 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  constructor
  · intro hrneg
    have hd2 : zeckSuffixClass (k + 1) = 2 :=
      (seqR_eq_neg_one_iff_zeckSuffixClass (by omega)).mp hrneg
    have hmem : k + 1 ∈ {j : ℕ | 1 ≤ j ∧ zeckSuffixClass j = 2} := ⟨by omega, hd2⟩
    rw [tau0_of_zeckSuffixClass_zero_succ] at hmem
    rcases hmem with ⟨m, ⟨hm1, hmd0⟩, htau⟩
    dsimp only at htau
    have hk_ne0 : zeckSuffixClass k ≠ 0 := fun hk0 ↦ by
      have := zeckSuffixClass_succ_of_eq_zero hk hk0
      omega
    have hbit_ne1 : lastZeckBit k ≠ 1 :=
      mt (zeckSuffixClass_eq_zero_iff_lastZeckBit hk).mpr hk_ne0
    have hbit0 : lastZeckBit k = 0 := by
      rcases lastZeckBit_eq_zero_or_one k with hz | h1
      · exact hz
      · exact (hbit_ne1 h1).elim
    have hdiff := delta_succ_sub_delta_of_lastZeckBit_eq_zero hbit0
    exact ⟨⟨m, hm1, hmd0, by omega⟩, by linarith⟩
  · rintro ⟨⟨m, hm1, hmd0, htau⟩, _⟩
    have hmem : k + 1 ∈ (fun j ↦ tau0 j + 1) '' {j : ℕ | 1 ≤ j ∧ zeckSuffixClass j = 0} :=
      ⟨m, ⟨hm1, hmd0⟩, by dsimp only; omega⟩
    rw [← tau0_of_zeckSuffixClass_zero_succ] at hmem
    exact seqR_eq_neg_one_of_zeckSuffixClass_eq_two (by omega) hmem.2

/-- The non-negative integer sequence `t(n) = 1 - r(n)` for `1 ≤ n`, coded from
`zeckSuffixClass n` by `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 2` and extended by `seqT 0 = 0`. -/
def seqT (n : ℕ) : ℤ :=
  if n = 0 then 0 else if zeckSuffixClass n = 0 then 1 else if zeckSuffixClass n = 1 then 0 else 2

/-- Explicit unfolding of `seqT`. -/
theorem seqT_def (n : ℕ) :
    seqT n = if n = 0 then 0 else if zeckSuffixClass n = 0 then 1
      else if zeckSuffixClass n = 1 then 0 else 2 := by
  rfl

/-- `seqT 0 = 0`. -/
@[simp] theorem seqT_zero : seqT 0 = 0 := by rfl

/-- For every `1 ≤ n`, `seqT n = 1 - seqR n`. -/
theorem seqT_eq_one_sub_seqR {n : ℕ} (hn : 1 ≤ n) : seqT n = 1 - seqR n := by
  rw [seqT_def, seqR_def]
  split_ifs <;> omega

/-- Every term of `seqT` is non-negative. -/
theorem seqT_nonneg (n : ℕ) : 0 ≤ seqT n := by
  rw [seqT_def]; split_ifs <;> omega

/-- Every term of `seqT` is at most `2`. -/
theorem seqT_le_two (n : ℕ) : seqT n ≤ 2 := by
  rw [seqT_def]; split_ifs <;> omega

/-- Letter coding `1 ↦ 1`, `2 ↦ 0`, `3 ↦ 2` from OEIS A270788 values to `seqT`. -/
def oeisToSeqT : ℕ → ℤ
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | _ => 0

/-- `oeisToSeqT 1 = 1`. -/
@[simp] theorem oeisToSeqT_one : oeisToSeqT 1 = 1 := by rfl

/-- `oeisToSeqT 2 = 0`. -/
@[simp] theorem oeisToSeqT_two : oeisToSeqT 2 = 0 := by rfl

/-- `oeisToSeqT 3 = 2`. -/
@[simp] theorem oeisToSeqT_three : oeisToSeqT 3 = 2 := by rfl

/-- For every `1 ≤ n`, `seqT n` is the image of `oeisA270788 n` under `oeisToSeqT`. -/
theorem seqT_eq_oeisToSeqT_oeisA270788 {n : ℕ} (hn : 1 ≤ n) :
    seqT n = oeisToSeqT (oeisA270788 n) := by
  rw [seqT_eq_one_sub_seqR hn, seqR_eq_oeisToSeqR_oeisA270788 hn]
  rcases oeisA270788_mem hn with h | h | h <;> rw [h] <;> rfl

/-- The coefficient sequence `s(n)` taking `-1` when `zeckSuffixClass n ∈ {0, 2}`, `2` when
`zeckWordMSB n` has suffix `[1, 0]`, and `1` otherwise, extended by `seqS 0 = 0`. -/
def seqS (n : ℕ) : ℤ :=
  if n = 0 then 0
  else if zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2 then -1
  else if [1, 0] <:+ zeckWordMSB n then 2 else 1

/-- Explicit unfolding of `seqS`. -/
theorem seqS_def (n : ℕ) :
    seqS n = if n = 0 then 0
      else if zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2 then -1
      else if [1, 0] <:+ zeckWordMSB n then 2 else 1 := by
  rfl

/-- `seqS 0 = 0`. -/
@[simp] theorem seqS_zero : seqS 0 = 0 := by rfl

/-- `seqS 1 = -1`. -/
theorem seqS_one : seqS 1 = -1 := by
  simp [seqS_def, zeckSuffixClass_one]

/-- `seqS 2 = 2`. -/
theorem seqS_two : seqS 2 = 2 := by
  have hsuf : [1, 0] <:+ zeckWordMSB 2 :=
    (zeckSuffixClass_succ_eq_two_iff_isSuffix (n := 2) (by decide)).mp zeckSuffixClass_three
  simp [seqS_def, zeckSuffixClass_two, hsuf]

/-- `seqS 3 = -1`. -/
theorem seqS_three : seqS 3 = -1 := by
  simp [seqS_def, zeckSuffixClass_three]

private theorem seqS_of_zeckSuffixClass_zero_or_two {n : ℕ} (hn : 1 ≤ n)
    (h02 : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2) : seqS n = -1 := by
  have hn0 : n ≠ 0 := by omega
  rw [seqS_def]
  simp only [hn0, h02, ↓reduceIte]

private theorem seqS_of_zeckSuffixClass_one_of_isSuffix {n : ℕ} (hn : 1 ≤ n)
    (hd1 : zeckSuffixClass n = 1) (hsuf : [1, 0] <:+ zeckWordMSB n) : seqS n = 2 := by
  have hn0 : n ≠ 0 := by omega
  have hnot02 : ¬ (zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2) := by omega
  rw [seqS_def]
  simp only [hn0, hnot02, hsuf, ↓reduceIte]

private theorem seqS_of_zeckSuffixClass_one_of_not_isSuffix {n : ℕ} (hn : 1 ≤ n)
    (hd1 : zeckSuffixClass n = 1) (hsuf : ¬ ([1, 0] <:+ zeckWordMSB n)) : seqS n = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hnot02 : ¬ (zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2) := by omega
  rw [seqS_def]
  simp only [hn0, hnot02, hsuf, ↓reduceIte]

/-- For every `1 ≤ n`, `1 ≤ |seqS n|`. -/
theorem one_le_abs_seqS {n : ℕ} (hn : 1 ≤ n) : 1 ≤ |seqS n| := by
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · rw [seqS_of_zeckSuffixClass_zero_or_two hn (Or.inl hd0)]; norm_num
  · by_cases hsuf : [1, 0] <:+ zeckWordMSB n
    · rw [seqS_of_zeckSuffixClass_one_of_isSuffix hn hd1 hsuf]; norm_num
    · rw [seqS_of_zeckSuffixClass_one_of_not_isSuffix hn hd1 hsuf]; norm_num
  · rw [seqS_of_zeckSuffixClass_zero_or_two hn (Or.inr hd2)]; norm_num

/-- Every term of `seqS` satisfies `|seqS n| ≤ 2`. -/
theorem abs_seqS_le_two (n : ℕ) : |seqS n| ≤ 2 := by
  rw [seqS_def]; split_ifs <;> norm_num

/-- For every `1 ≤ n`, `seqS n = 2` iff `n = tau0 m` for some `1 ≤ m` with
`zeckSuffixClass m = 0`. -/
theorem seqS_eq_two_iff {n : ℕ} (hn : 1 ≤ n) :
    seqS n = 2 ↔ ∃ m : ℕ, 1 ≤ m ∧ zeckSuffixClass m = 0 ∧ tau0 m = n := by
  constructor
  · intro hs2
    have hd := zeckSuffixClass_lt_three n
    by_cases h02 : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2
    · rw [seqS_of_zeckSuffixClass_zero_or_two hn h02] at hs2
      omega
    · have hd1 : zeckSuffixClass n = 1 := by omega
      by_cases hsuf : [1, 0] <:+ zeckWordMSB n
      · have hsucc2 : zeckSuffixClass (n + 1) = 2 :=
          (zeckSuffixClass_succ_eq_two_iff_isSuffix hn).mpr hsuf
        have hmem : n + 1 ∈ {k : ℕ | 1 ≤ k ∧ zeckSuffixClass k = 2} := ⟨by omega, hsucc2⟩
        rw [tau0_of_zeckSuffixClass_zero_succ] at hmem
        rcases hmem with ⟨m, ⟨hm1, hmd0⟩, htau⟩
        dsimp only at htau
        exact ⟨m, hm1, hmd0, by omega⟩
      · rw [seqS_of_zeckSuffixClass_one_of_not_isSuffix hn hd1 hsuf] at hs2
        omega
  · rintro ⟨m, hm1, hmd0, rfl⟩
    have hmem : tau0 m + 1 ∈ (fun j ↦ tau0 j + 1) '' {j : ℕ | 1 ≤ j ∧ zeckSuffixClass j = 0} :=
      ⟨m, ⟨hm1, hmd0⟩, rfl⟩
    rw [← tau0_of_zeckSuffixClass_zero_succ] at hmem
    have hsucc2 : zeckSuffixClass (tau0 m + 1) = 2 := hmem.2
    have hne0 : zeckSuffixClass (tau0 m) ≠ 0 := fun h0 ↦ by
      have := zeckSuffixClass_succ_of_eq_zero hn h0; omega
    have hne2 : zeckSuffixClass (tau0 m) ≠ 2 := fun h2 ↦ by
      have := zeckSuffixClass_succ_of_eq_two hn h2; omega
    have hlt := zeckSuffixClass_lt_three (tau0 m)
    have hd1 : zeckSuffixClass (tau0 m) = 1 := by omega
    have hsuf : [1, 0] <:+ zeckWordMSB (tau0 m) :=
      (zeckSuffixClass_succ_eq_two_iff_isSuffix hn).mp hsucc2
    exact seqS_of_zeckSuffixClass_one_of_isSuffix hn hd1 hsuf

/-- Summation-by-parts bridge: for every `1 ≤ n`, `seqS n = seqR n - seqR (n + 1)`. -/
theorem seqS_eq_seqR_sub_succ {n : ℕ} (hn : 1 ≤ n) : seqS n = seqR n - seqR (n + 1) := by
  have hd := zeckSuffixClass_lt_three n
  have hcases : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2 := by omega
  rcases hcases with hd0 | hd1 | hd2
  · have hs : seqS n = -1 := seqS_of_zeckSuffixClass_zero_or_two hn (Or.inl hd0)
    have hr0 : seqR n = 0 := seqR_eq_zero_of_zeckSuffixClass_eq_zero hn hd0
    have hr1 : seqR (n + 1) = 1 :=
      seqR_eq_one_of_zeckSuffixClass_eq_one (by omega) (zeckSuffixClass_succ_of_eq_zero hn hd0)
    rw [hs, hr0, hr1]; omega
  · have hr1 : seqR n = 1 := seqR_eq_one_of_zeckSuffixClass_eq_one hn hd1
    by_cases hsuf : [1, 0] <:+ zeckWordMSB n
    · have hs : seqS n = 2 := seqS_of_zeckSuffixClass_one_of_isSuffix hn hd1 hsuf
      have hd_next : zeckSuffixClass (n + 1) = 2 :=
        (zeckSuffixClass_succ_eq_two_iff_isSuffix hn).mpr hsuf
      have hr2 : seqR (n + 1) = -1 :=
        seqR_eq_neg_one_of_zeckSuffixClass_eq_two (by omega) hd_next
      rw [hs, hr1, hr2]; omega
    · have hs : seqS n = 1 := seqS_of_zeckSuffixClass_one_of_not_isSuffix hn hd1 hsuf
      have hd_ne2 : zeckSuffixClass (n + 1) ≠ 2 :=
        mt (zeckSuffixClass_succ_eq_two_iff_isSuffix hn).mp hsuf
      have hd_next : zeckSuffixClass (n + 1) = 0 := by
        rcases zeckSuffixClass_succ_of_eq_one hn hd1 with h2 | h0
        · exact (hd_ne2 h2).elim
        · exact h0
      have hr0 : seqR (n + 1) = 0 := seqR_eq_zero_of_zeckSuffixClass_eq_zero (by omega) hd_next
      rw [hs, hr1, hr0]; omega
  · have hs : seqS n = -1 := seqS_of_zeckSuffixClass_zero_or_two hn (Or.inr hd2)
    have hr2 : seqR n = -1 := seqR_eq_neg_one_of_zeckSuffixClass_eq_two hn hd2
    have hr0 : seqR (n + 1) = 0 :=
      seqR_eq_zero_of_zeckSuffixClass_eq_zero (by omega) (zeckSuffixClass_succ_of_eq_two hn hd2)
    rw [hs, hr2, hr0]; omega

end CoefficientSequences

/-! ### 5. Proposition 11: Fractional-Part Representation of `delta n` -/

section FractFormula

private theorem beta_add_inv_beta : beta + beta⁻¹ = √5 := by
  have hinv : beta⁻¹ = beta - 1 := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    calc
      beta * (beta - 1) = beta ^ 2 - beta := by ring
      _ = 1 := by rw [beta_sq]; ring
  rw [hinv, beta_def]
  ring

private theorem abs_sqrt_five_mul_deltaPrime_lt_one {n : ℕ} (hn : 1 ≤ n) :
    |√5 * deltaPrime n| < 1 := by
  have h5pos : 0 < (√5 : ℝ) := by positivity
  have hlt := abs_deltaPrime_lt hn
  have hmul : |√5 * deltaPrime n| < √5 * (1 / (beta * √5)) := by
    rw [abs_mul, abs_of_pos h5pos]
    exact mul_lt_mul_of_pos_left hlt h5pos
  have hsimp : √5 * (1 / (beta * √5)) = beta⁻¹ := by
    have h5ne : (√5 : ℝ) ≠ 0 := ne_of_gt h5pos
    have hbne : beta ≠ 0 := beta_ne_zero
    field_simp
  have hinv : beta⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_beta
  linarith

/-- Fractional-part formula for `delta n`: for every `1 ≤ n`,
`delta n = n - (Int.fract (beta * n) - 1 + fibWord n) / √5`. -/
theorem delta_eq_sub_fract_beta_mul {n : ℕ} (hn : 1 ≤ n) :
    delta n = (n : ℝ) - (Int.fract (beta * (n : ℝ)) - 1 + (fibWord n : ℝ)) / √5 := by
  have h5pos : 0 < (√5 : ℝ) := by positivity
  have h5ne : (√5 : ℝ) ≠ 0 := ne_of_gt h5pos
  have hbinet_n : delta n - deltaPrime n = (n : ℝ) := delta_sub_deltaPrime n
  have hbinet_tau : delta (tau0 n) - deltaPrime (tau0 n) = (tau0 n : ℝ) :=
    delta_sub_deltaPrime (tau0 n)
  rw [delta_tau0, deltaPrime_tau0] at hbinet_tau
  have hdiff_eq : beta * (n : ℝ) - (tau0 n : ℝ) = -√5 * deltaPrime n := by
    calc
      beta * (n : ℝ) - (tau0 n : ℝ)
          = beta * (delta n - deltaPrime n) - (beta * delta n - -beta⁻¹ * deltaPrime n) := by
            rw [hbinet_n, hbinet_tau]
      _ = -(beta + beta⁻¹) * deltaPrime n := by ring
      _ = -√5 * deltaPrime n := by rw [beta_add_inv_beta]
  have habs : |√5 * deltaPrime n| < 1 := abs_sqrt_five_mul_deltaPrime_lt_one hn
  rcases abs_lt.mp habs with ⟨hlo, hhi⟩
  have hd_lt := zeckSuffixClass_lt_three n
  by_cases hd1 : zeckSuffixClass n = 1
  · have hf : (fibWord n : ℝ) = 1 := by
      rw [(fibWord_eq_one_iff_zeckSuffixClass hn).mpr hd1]; norm_num
    have hdp_neg : deltaPrime n < 0 := deltaPrime_neg_of_zeckSuffixClass hn hd1
    have hmul_neg : √5 * deltaPrime n < 0 := mul_neg_of_pos_of_neg h5pos hdp_neg
    have hfract : Int.fract (beta * (n : ℝ)) = -√5 * deltaPrime n := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (tau0 n : ℤ), ?_⟩
      push_cast
      linarith [hdiff_eq]
    rw [hf, hfract]
    have hsub : (-√5 * deltaPrime n - 1 + 1) / √5 = -deltaPrime n := by
      field_simp
      ring
    rw [hsub]
    linarith [hbinet_n]
  · have hd02 : zeckSuffixClass n = 0 ∨ zeckSuffixClass n = 2 := by omega
    have hf : (fibWord n : ℝ) = 0 := by
      rw [(fibWord_eq_zero_iff_zeckSuffixClass hn).mpr hd02]; norm_num
    have hdp_pos : 0 < deltaPrime n := deltaPrime_pos_of_zeckSuffixClass hn hd02
    have hmul_pos : 0 < √5 * deltaPrime n := mul_pos h5pos hdp_pos
    have hfract : Int.fract (beta * (n : ℝ)) = 1 - √5 * deltaPrime n := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (tau0 n : ℤ) - 1, ?_⟩
      push_cast
      linarith [hdiff_eq]
    rw [hf, hfract]
    have hsub : (1 - √5 * deltaPrime n - 1 + 0) / √5 = -deltaPrime n := by
      field_simp
      ring
    rw [hsub]
    linarith [hbinet_n]

/-- Positivity of the denominator `n * √5 - Int.fract (beta * n) + 1 - fibWord n` for `1 ≤ n`. -/
theorem delta_denom_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ) := by
  have h5pos : 0 < (√5 : ℝ) := by positivity
  have h5ne : (√5 : ℝ) ≠ 0 := ne_of_gt h5pos
  have hdelta_pos : 0 < delta n := delta_pos hn
  have hmul : delta n * √5 = (n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ) := by
    rw [delta_eq_sub_fract_beta_mul hn]
    field_simp
    ring
  rw [← hmul]
  exact mul_pos hdelta_pos h5pos

/-- Reciprocal identity `1 / delta n = √5 / (n * √5 - Int.fract (beta * n) + 1 - fibWord n)`
for every `1 ≤ n`. -/
theorem one_div_delta_eq_sqrt_five_div {n : ℕ} (hn : 1 ≤ n) :
    1 / delta n = √5 / ((n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ)) := by
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have hden_ne : (n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ) ≠ 0 :=
    ne_of_gt (delta_denom_pos hn)
  have hdelta : delta n =
      ((n : ℝ) * √5 - Int.fract (beta * (n : ℝ)) + 1 - (fibWord n : ℝ)) / √5 := by
    rw [delta_eq_sub_fract_beta_mul hn]
    field_simp
    ring
  rw [hdelta]
  field_simp

end FractFormula

end Papers.arxiv_2106_05672
