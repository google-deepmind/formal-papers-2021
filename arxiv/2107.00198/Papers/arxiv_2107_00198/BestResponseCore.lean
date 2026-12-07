module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Bertrand's analysis of
   baccarat", arXiv:2107.00198 (v6), https://arxiv.org/abs/2107.00198. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00198.PayoffDefs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Banker Best-Response Matrices $\bm{D}_0, \bm{D}_1$ and Badoureau's Four Rules

This module formalizes the explicit entrywise analysis in Section 2 of Stewart N. Ethier,
*Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`), together with Badoureau's explicit
formulation of $\bm{D}_0$ from Section 3:

- **Explicit best-response matrices**: `Papers.arxiv_2107_00198.explicitD0` and
  `Papers.arxiv_2107_00198.explicitD1` encode the $8 \times 11$ decision tables $\bm{D}_0$ and
  $\bm{D}_1$ for Banker against Player's *non-tireur* (`u = 0`) and *tireur* (`u = 1`) pure
  strategies.
- **Exact computation and no-tie separation**:
  `Papers.arxiv_2107_00198.bestResponseMatrix_zero_eq`,
  `Papers.arxiv_2107_00198.bestResponseMatrix_one_eq`, and
  `Papers.arxiv_2107_00198.forall_bankerCondExp_ne` prove that `bestResponseMatrix 0` and
  `bestResponseMatrix 1` match $\bm{D}_0$ and $\bm{D}_1$ entrywise, with strict separation
  $b_{u,1}(j, k) \ne b_{u,0}(j, k)$ at all $88$ entries.
- **Four-entry difference**: `Papers.arxiv_2107_00198.bestResponseMatrix_diff_iff` proves that
  $\bm{D}_0$ and $\bm{D}_1$ differ at exactly $(3, 9)$, $(4, 1)$, $(5, 4)$, and $(6, \varnothing)$,
  where $\bm{D}_0$ has `0` (`false`) and $\bm{D}_1$ has `1` (`true`).
- **Badoureau's four rules**: `Papers.arxiv_2107_00198.badoureauStrategy` formalizes Badoureau's
  four prose rules for Banker against a *non-tireur* and proves agreement with
  `bestResponseMatrix 0`.

## Source correspondence

- Section 2 (`main.tex:82-109`): explicit matrices $\bm{D}_0, \bm{D}_1$, comparison
  $b_{u,1}(j, k) > b_{u,0}(j, k)$, and four-entry difference.
- Section 3 (`main.tex:172-182`): Badoureau's four rules for $\bm{D}_0$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Explicit $8 \times 11$ matrices $\bm{D}_0$ and $\bm{D}_1$ -/

/-- Explicit $8 \times 11$ decision matrix $\bm{D}_0$ (`main.tex:82-92`) giving Banker's best
response when Player is known to be a *non-tireur* (`u = 0`). -/
def explicitD0 : BankerStrategy :=
  fun j k ↦
    ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  false, false, true],
       ![false, false, true,  true,  true,  true,  true,  true,  false, false, true],
       ![false, false, false, false, false, true,  true,  true,  false, false, true],
       ![false, false, false, false, false, false, true,  true,  false, false, false],
       ![false, false, false, false, false, false, false, false, false, false, false] ]
      j (Option.elim k 10 Fin.castSucc)

/-- Definitional equality for `explicitD0`. -/
theorem explicitD0_def :
    explicitD0 = fun j k ↦
      ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, false, true,  true,  true,  false, false, true],
         ![false, false, false, false, false, false, true,  true,  false, false, false],
         ![false, false, false, false, false, false, false, false, false, false, false] ]
        j (Option.elim k 10 Fin.castSucc) := by
  rfl

/-- Entrywise evaluation formula for `explicitD0`. -/
@[simp, grind =]
theorem explicitD0_apply (j : Fin 8) (k : Option (Fin 10)) :
    explicitD0 j k =
      ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, false, true,  true,  true,  false, false, true],
         ![false, false, false, false, false, false, true,  true,  false, false, false],
         ![false, false, false, false, false, false, false, false, false, false, false] ]
        j (Option.elim k 10 Fin.castSucc) := by
  rfl

/-- Explicit $8 \times 11$ decision matrix $\bm{D}_1$ (`main.tex:94-105`) giving Banker's best
response when Player is known to be a *tireur* (`u = 1`). -/
def explicitD1 : BankerStrategy :=
  fun j k ↦
    ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  false, true,  true],
       ![false, true,  true,  true,  true,  true,  true,  true,  false, false, true],
       ![false, false, false, false, true,  true,  true,  true,  false, false, true],
       ![false, false, false, false, false, false, true,  true,  false, false, true],
       ![false, false, false, false, false, false, false, false, false, false, false] ]
      j (Option.elim k 10 Fin.castSucc)

/-- Definitional equality for `explicitD1`. -/
theorem explicitD1_def :
    explicitD1 = fun j k ↦
      ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  false, true,  true],
         ![false, true,  true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, false, false, true,  true,  false, false, true],
         ![false, false, false, false, false, false, false, false, false, false, false] ]
        j (Option.elim k 10 Fin.castSucc) := by
  rfl

/-- Entrywise evaluation formula for `explicitD1`. -/
@[simp, grind =]
theorem explicitD1_apply (j : Fin 8) (k : Option (Fin 10)) :
    explicitD1 j k =
      ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  false, true,  true],
         ![false, true,  true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, false, false, true,  true,  false, false, true],
         ![false, false, false, false, false, false, false, false, false, false, false] ]
        j (Option.elim k 10 Fin.castSucc) := by
  rfl

/-- Row-wise closed form for `explicitD0` when Player draws a third card `k : Fin 10`. -/
theorem explicitD0_some (j : Fin 8) (k : Fin 10) :
    explicitD0 j (some k) =
      if j = 0 ∨ j = 1 ∨ j = 2 then true
      else if j = 3 then decide (k.val ≤ 7)
      else if j = 4 then decide (2 ≤ k.val ∧ k.val ≤ 7)
      else if j = 5 then decide (5 ≤ k.val ∧ k.val ≤ 7)
      else if j = 6 then decide (k.val = 6 ∨ k.val = 7)
      else false := by
  fin_cases j <;> fin_cases k <;> decide

/-- Row-wise closed form for `explicitD0` when Player stands (`none`). -/
theorem explicitD0_none (j : Fin 8) :
    explicitD0 j none = decide (j.val ≤ 5) := by
  fin_cases j <;> decide

/-- Row-wise closed form for `explicitD1` when Player draws a third card `k : Fin 10`. -/
theorem explicitD1_some (j : Fin 8) (k : Fin 10) :
    explicitD1 j (some k) =
      if j = 0 ∨ j = 1 ∨ j = 2 then true
      else if j = 3 then decide (k.val ≠ 8)
      else if j = 4 then decide (1 ≤ k.val ∧ k.val ≤ 7)
      else if j = 5 then decide (4 ≤ k.val ∧ k.val ≤ 7)
      else if j = 6 then decide (k.val = 6 ∨ k.val = 7)
      else false := by
  fin_cases j <;> fin_cases k <;> decide

/-- Row-wise closed form for `explicitD1` when Player stands (`none`). -/
theorem explicitD1_none (j : Fin 8) :
    explicitD1 j none = decide (j.val ≤ 6) := by
  fin_cases j <;> decide

/-! ### Integer numerator reduction and exact verification of $\bm{D}_0, \bm{D}_1$ -/

private def cardNum (i : Fin 10) : ℤ :=
  if i = 0 then 4 else 1

private def twoCardNum (i : Fin 10) : ℤ :=
  if i = 0 then 25 else 16

private def sgnInt (x : ℤ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma cardWeight_eq_cardNum (i : Fin 10) :
    cardWeight i = (cardNum i : ℚ) / 13 := by
  rw [cardWeight_apply, cardNum]
  split_ifs <;> norm_num

private lemma twoCardWeight_eq_twoCardNum (i : Fin 10) :
    twoCardWeight i = (twoCardNum i : ℚ) / 169 := by
  rw [twoCardWeight_apply, twoCardNum]
  split_ifs <;> norm_num

private lemma sgnRat_eq_sgnInt (x : ℤ) :
    sgnRat x = (sgnInt x : ℚ) := by
  rw [sgnRat_apply, sgnInt]
  split_ifs <;> norm_num

private def bankerCondDiffInt (u : Fin 2) (j : Fin 8) (k : Option (Fin 10)) : ℤ :=
  match k with
  | some kVal =>
    (∑ i : Fin 10, if i.val ≤ 4 + u.val then
      twoCardNum i * ∑ l : Fin 10,
        sgnInt (modTen (j.val + l.val) - modTen (i.val + kVal.val)) * cardNum l
    else 0) -
    (∑ i : Fin 10, if i.val ≤ 4 + u.val then
      13 * twoCardNum i * sgnInt ((j.val : ℤ) - modTen (i.val + kVal.val))
    else 0)
  | none =>
    (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
      twoCardNum i * ∑ l : Fin 10,
        sgnInt (modTen (j.val + l.val) - i.val) * cardNum l
    else 0) -
    (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
      13 * twoCardNum i * sgnInt ((j.val : ℤ) - i.val)
    else 0)

private lemma bankerCondExp_sub_some_eq (u : Fin 2) (j : Fin 8) (kVal : Fin 10) :
    bankerCondExp u true j (some kVal) - bankerCondExp u false j (some kVal) =
      (bankerCondDiffInt u j (some kVal) : ℚ) /
        ((169 * 13 : ℚ) * ∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0) := by
  rw [bankerCondExp_some, bankerCondExp_some, ← sub_div]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hnumT :
      (∑ i : Fin 10, if i.val ≤ 4 + u.val then
        ∑ l : Fin 10,
          sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) *
            twoCardWeight i * cardWeight l
      else 0) =
      ((∑ i : Fin 10, if i.val ≤ 4 + u.val then
        twoCardNum i * ∑ l : Fin 10,
          sgnInt (modTen (j.val + l.val) - modTen (i.val + kVal.val)) * cardNum l
      else 0 : ℤ) : ℚ) / (169 * 13 : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [twoCardWeight_eq_twoCardNum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sgnRat_eq_sgnInt, cardWeight_eq_cardNum]
      ring
    · simp
  have hnumF :
      (∑ i : Fin 10, if i.val ≤ 4 + u.val then
        sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i
      else 0) =
      ((∑ i : Fin 10, if i.val ≤ 4 + u.val then
        13 * twoCardNum i * sgnInt ((j.val : ℤ) - modTen (i.val + kVal.val))
      else 0 : ℤ) : ℚ) / (169 * 13 : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [sgnRat_eq_sgnInt, twoCardWeight_eq_twoCardNum]
      ring
    · simp
  rw [hnumT, hnumF, ← sub_div, div_div, mul_comm (169 * 13 : ℚ)]
  simp only [bankerCondDiffInt, Int.cast_sub]

private lemma bankerCondExp_sub_none_eq (u : Fin 2) (j : Fin 8) :
    bankerCondExp u true j none - bankerCondExp u false j none =
      (bankerCondDiffInt u j none : ℚ) /
        ((169 * 13 : ℚ) *
          ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) := by
  rw [bankerCondExp_none, bankerCondExp_none, ← sub_div]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hnumT :
      (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
        ∑ l : Fin 10,
          sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l
      else 0) =
      ((∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
        twoCardNum i * ∑ l : Fin 10,
          sgnInt (modTen (j.val + l.val) - i.val) * cardNum l
      else 0 : ℤ) : ℚ) / (169 * 13 : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [twoCardWeight_eq_twoCardNum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sgnRat_eq_sgnInt, cardWeight_eq_cardNum]
      ring
    · simp
  have hnumF :
      (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
        sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i
      else 0) =
      ((∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
        13 * twoCardNum i * sgnInt ((j.val : ℤ) - i.val)
      else 0 : ℤ) : ℚ) / (169 * 13 : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [sgnRat_eq_sgnInt, twoCardWeight_eq_twoCardNum]
      ring
    · simp
  rw [hnumT, hnumF, ← sub_div, div_div, mul_comm (169 * 13 : ℚ)]
  simp only [bankerCondDiffInt, Int.cast_sub]

private lemma bankerCondExp_false_lt_true_iff_diff_pos (u : Fin 2) (j : Fin 8)
    (k : Option (Fin 10)) :
    bankerCondExp u false j k < bankerCondExp u true j k ↔ 0 < bankerCondDiffInt u j k := by
  rw [← sub_pos]
  cases k with
  | some kVal =>
    rw [bankerCondExp_sub_some_eq]
    have hden : 0 < (169 * 13 : ℚ) *
        ∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0 :=
      mul_pos (by norm_num) (sum_twoCardWeight_le_pos u)
    rw [lt_div_iff₀ hden, zero_mul]
    exact Int.cast_pos
  | none =>
    rw [bankerCondExp_sub_none_eq]
    have hden : 0 < (169 * 13 : ℚ) *
        ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0 :=
      mul_pos (by norm_num) (sum_twoCardWeight_ge_pos u)
    rw [lt_div_iff₀ hden, zero_mul]
    exact Int.cast_pos

private lemma bankerCondExp_true_lt_false_iff_diff_neg (u : Fin 2) (j : Fin 8)
    (k : Option (Fin 10)) :
    bankerCondExp u true j k < bankerCondExp u false j k ↔ bankerCondDiffInt u j k < 0 := by
  rw [← sub_neg]
  cases k with
  | some kVal =>
    rw [bankerCondExp_sub_some_eq]
    have hden : 0 < (169 * 13 : ℚ) *
        ∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0 :=
      mul_pos (by norm_num) (sum_twoCardWeight_le_pos u)
    rw [div_lt_iff₀ hden, zero_mul]
    exact Int.cast_lt_zero
  | none =>
    rw [bankerCondExp_sub_none_eq]
    have hden : 0 < (169 * 13 : ℚ) *
        ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0 :=
      mul_pos (by norm_num) (sum_twoCardWeight_ge_pos u)
    rw [div_lt_iff₀ hden, zero_mul]
    exact Int.cast_lt_zero

private lemma diff_sign_zero_row (j : Fin 8) (k : Option (Fin 10)) :
    if explicitD0 j k then 0 < bankerCondDiffInt 0 j k else bankerCondDiffInt 0 j k < 0 := by
  fin_cases j <;> fin_cases k <;> decide

private lemma diff_sign_one_row (j : Fin 8) (k : Option (Fin 10)) :
    if explicitD1 j k then 0 < bankerCondDiffInt 1 j k else bankerCondDiffInt 1 j k < 0 := by
  fin_cases j <;> fin_cases k <;> decide

/-- Exact characterization of $b_{0,0}(j, k) < b_{0,1}(j, k)$ via `explicitD0`. -/
theorem bankerCondExp_false_lt_true_iff_explicitD0 (j : Fin 8) (k : Option (Fin 10)) :
    bankerCondExp 0 false j k < bankerCondExp 0 true j k ↔ explicitD0 j k = true := by
  rw [bankerCondExp_false_lt_true_iff_diff_pos]
  have h := diff_sign_zero_row j k
  cases hbool : explicitD0 j k
  · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun hp ↦ absurd h (not_lt_of_gt hp), fun hf ↦ absurd hf Bool.false_ne_true⟩
  · simp only [hbool, ↓reduceIte] at h
    exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩

/-- Exact characterization of $b_{1,0}(j, k) < b_{1,1}(j, k)$ via `explicitD1`. -/
theorem bankerCondExp_false_lt_true_iff_explicitD1 (j : Fin 8) (k : Option (Fin 10)) :
    bankerCondExp 1 false j k < bankerCondExp 1 true j k ↔ explicitD1 j k = true := by
  rw [bankerCondExp_false_lt_true_iff_diff_pos]
  have h := diff_sign_one_row j k
  cases hbool : explicitD1 j k
  · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun hp ↦ absurd h (not_lt_of_gt hp), fun hf ↦ absurd hf Bool.false_ne_true⟩
  · simp only [hbool, ↓reduceIte] at h
    exact ⟨fun _ ↦ rfl, fun _ ↦ h⟩

/-- Verification that Banker's best-response matrix against a *non-tireur* (`u = 0`) equals
the displayed matrix $\bm{D}_0$ (`main.tex:82-92`). -/
theorem bestResponseMatrix_zero_eq : bestResponseMatrix 0 = explicitD0 := by
  ext j k
  rw [bestResponseMatrix_apply]
  exact Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq]
    exact bankerCondExp_false_lt_true_iff_explicitD0 j k)

/-- Verification that Banker's best-response matrix against a *tireur* (`u = 1`) equals
the displayed matrix $\bm{D}_1$ (`main.tex:94-105`). -/
theorem bestResponseMatrix_one_eq : bestResponseMatrix 1 = explicitD1 := by
  ext j k
  rw [bestResponseMatrix_apply]
  exact Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_eq]
    exact bankerCondExp_false_lt_true_iff_explicitD1 j k)

/-- Strict separation (no ties anywhere): $b_{u,1}(j, k) \ne b_{u,0}(j, k)$ for every
Player pure strategy `u : Fin 2`, Banker total `j : Fin 8`, and observation `k`. -/
theorem forall_bankerCondExp_ne (u : Fin 2) (j : Fin 8) (k : Option (Fin 10)) :
    bankerCondExp u true j k ≠ bankerCondExp u false j k := by
  fin_cases u
  · have h := diff_sign_zero_row j k
    cases hd : explicitD0 j k
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      exact ((bankerCondExp_true_lt_false_iff_diff_neg 0 j k).mpr h).ne
    · simp only [hd, ↓reduceIte] at h
      exact ((bankerCondExp_false_lt_true_iff_diff_pos 0 j k).mpr h).ne'
  · have h := diff_sign_one_row j k
    cases hd : explicitD1 j k
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      exact ((bankerCondExp_true_lt_false_iff_diff_neg 1 j k).mpr h).ne
    · simp only [hd, ↓reduceIte] at h
      exact ((bankerCondExp_false_lt_true_iff_diff_pos 1 j k).mpr h).ne'

/-- Pointwise strict optimality of `bestResponseMatrix u` over the opposite choice `!D*`. -/
theorem bankerCondExp_not_bestResponse_lt (u : Fin 2) (j : Fin 8) (k : Option (Fin 10)) :
    bankerCondExp u (!(bestResponseMatrix u j k)) j k <
      bankerCondExp u (bestResponseMatrix u j k) j k := by
  by_cases hlt : bankerCondExp u false j k < bankerCondExp u true j k
  · have hb : bestResponseMatrix u j k = true := by
      rw [bestResponseMatrix_apply]
      exact decide_eq_true hlt
    rw [hb, Bool.not_true]
    exact hlt
  · have hne : bankerCondExp u true j k ≠ bankerCondExp u false j k :=
      forall_bankerCondExp_ne u j k
    have hgt : bankerCondExp u true j k < bankerCondExp u false j k :=
      lt_of_le_of_ne (not_lt.mp hlt) hne
    have hb : bestResponseMatrix u j k = false := by
      rw [bestResponseMatrix_apply]
      exact decide_eq_false hlt
    rw [hb, Bool.not_false]
    exact hgt

/-- Local optimality of `bestResponseMatrix u` at every entry `(j, k)` against all `b : Bool`. -/
theorem bestResponseMatrix_isBestResponse_local (u : Fin 2) (j : Fin 8) (k : Option (Fin 10))
    (b : Bool) :
    bankerCondExp u b j k ≤ bankerCondExp u (bestResponseMatrix u j k) j k ∧
      (b ≠ bestResponseMatrix u j k →
        bankerCondExp u b j k < bankerCondExp u (bestResponseMatrix u j k) j k) := by
  by_cases hb : b = bestResponseMatrix u j k
  · subst hb
    exact ⟨le_rfl, fun h ↦ False.elim (h rfl)⟩
  · have hnot : b = !(bestResponseMatrix u j k) := by
      cases h1 : b <;> cases h2 : bestResponseMatrix u j k
      · exact False.elim (hb (h1.trans h2.symm))
      · rfl
      · rfl
      · exact False.elim (hb (h1.trans h2.symm))
    have hlt : bankerCondExp u b j k < bankerCondExp u (bestResponseMatrix u j k) j k := by
      rw [hnot]
      exact bankerCondExp_not_bestResponse_lt u j k
    exact ⟨hlt.le, fun _ ↦ hlt⟩

/-! ### Exact four-entry difference between $\bm{D}_0$ and $\bm{D}_1$ -/

/-- Exact characterization of the four entries where $\bm{D}_0$ and $\bm{D}_1$ differ
(`main.tex:109`): $(3, 9)$, $(4, 1)$, $(5, 4)$, and $(6, \varnothing)$. -/
theorem bestResponseMatrix_diff_iff (j : Fin 8) (k : Option (Fin 10)) :
    bestResponseMatrix 0 j k ≠ bestResponseMatrix 1 j k ↔
      (j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none) := by
  rw [bestResponseMatrix_zero_eq, bestResponseMatrix_one_eq]
  fin_cases j <;> fin_cases k <;> decide

/-- At each of the four differing entries $(3, 9)$, $(4, 1)$, $(5, 4)$, and $(6, \varnothing)$,
$\bm{D}_0$ stands (`false`) and $\bm{D}_1$ draws (`true`). -/
theorem bestResponseMatrix_diff_values {j : Fin 8} {k : Option (Fin 10)}
    (h : (j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
      (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) :
    bestResponseMatrix 0 j k = false ∧ bestResponseMatrix 1 j k = true := by
  rw [bestResponseMatrix_zero_eq, bestResponseMatrix_one_eq]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-! ### Badoureau's four explicit rules for $\bm{D}_0$ -/

/-- Badoureau's four explicit rules (`main.tex:173-181`) for Banker's strategy against a
*non-tireur* Player (`u = 0`). -/
def badoureauStrategy (j : Fin 8) (k : Option (Fin 10)) : Bool :=
  if j = 0 ∨ j = 1 ∨ j = 2 then true
  else if j = 7 then false
  else match k with
    | none => decide (j = 3 ∨ j = 4 ∨ j = 5)
    | some kVal =>
      if j = 3 then decide (kVal ≠ 8 ∧ kVal ≠ 9)
      else if j = 4 then decide (kVal ≠ 8 ∧ kVal ≠ 9 ∧ kVal ≠ 0 ∧ kVal ≠ 1)
      else if j = 5 then decide (kVal = 5 ∨ kVal = 6 ∨ kVal = 7)
      else decide (kVal = 6 ∨ kVal = 7)

/-- Definitional equality for `badoureauStrategy`. -/
theorem badoureauStrategy_def (j : Fin 8) (k : Option (Fin 10)) :
    badoureauStrategy j k =
      (if j = 0 ∨ j = 1 ∨ j = 2 then true
      else if j = 7 then false
      else match k with
        | none => decide (j = 3 ∨ j = 4 ∨ j = 5)
        | some kVal =>
          if j = 3 then decide (kVal ≠ 8 ∧ kVal ≠ 9)
          else if j = 4 then decide (kVal ≠ 8 ∧ kVal ≠ 9 ∧ kVal ≠ 0 ∧ kVal ≠ 1)
          else if j = 5 then decide (kVal = 5 ∨ kVal = 6 ∨ kVal = 7)
          else decide (kVal = 6 ∨ kVal = 7)) := by
  rfl

/-- Evaluation formula for `badoureauStrategy`. -/
@[simp, grind =]
theorem badoureauStrategy_apply (j : Fin 8) (k : Option (Fin 10)) :
    badoureauStrategy j k =
      (if j = 0 ∨ j = 1 ∨ j = 2 then true
      else if j = 7 then false
      else match k with
        | none => decide (j = 3 ∨ j = 4 ∨ j = 5)
        | some kVal =>
          if j = 3 then decide (kVal ≠ 8 ∧ kVal ≠ 9)
          else if j = 4 then decide (kVal ≠ 8 ∧ kVal ≠ 9 ∧ kVal ≠ 0 ∧ kVal ≠ 1)
          else if j = 5 then decide (kVal = 5 ∨ kVal = 6 ∨ kVal = 7)
          else decide (kVal = 6 ∨ kVal = 7)) := by
  rfl

/-- Verification that Badoureau's four rules (`main.tex:173-181`) coincide with
`bestResponseMatrix 0` ($\bm{D}_0$). -/
theorem badoureauStrategy_eq_bestResponseMatrix_zero :
    badoureauStrategy = bestResponseMatrix 0 := by
  rw [bestResponseMatrix_zero_eq]
  ext j k
  fin_cases j <;> fin_cases k <;> decide

/-- Itemized verification of Badoureau's four rules (`main.tex:173-181`) directly on
`bestResponseMatrix 0`. -/
theorem bestResponseMatrix_zero_badoureau_rules :
    (∀ k : Option (Fin 10),
      bestResponseMatrix 0 0 k = true ∧
        bestResponseMatrix 0 1 k = true ∧
        bestResponseMatrix 0 2 k = true) ∧
    (∀ k : Option (Fin 10), bestResponseMatrix 0 7 k = false) ∧
    (bestResponseMatrix 0 3 none = true ∧
      bestResponseMatrix 0 4 none = true ∧
      bestResponseMatrix 0 5 none = true ∧
      bestResponseMatrix 0 6 none = false) ∧
    (∀ kVal : Fin 10,
      bestResponseMatrix 0 3 (some kVal) = decide (kVal ≠ 8 ∧ kVal ≠ 9) ∧
      bestResponseMatrix 0 4 (some kVal) =
        decide (kVal ≠ 8 ∧ kVal ≠ 9 ∧ kVal ≠ 0 ∧ kVal ≠ 1) ∧
      bestResponseMatrix 0 5 (some kVal) = decide (kVal = 5 ∨ kVal = 6 ∨ kVal = 7) ∧
      bestResponseMatrix 0 6 (some kVal) = decide (kVal = 6 ∨ kVal = 7)) := by
  rw [bestResponseMatrix_zero_eq]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, fun kVal ↦ ?_⟩
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · decide
  · fin_cases kVal <;> decide

end Papers.arxiv_2107_00198
