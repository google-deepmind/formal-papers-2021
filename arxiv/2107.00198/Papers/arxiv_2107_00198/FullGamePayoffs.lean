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

public import Papers.arxiv_2107_00198.BertrandExact

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-Coup Unconditional Baccarat Payoffs and Strategic Ordering

This module formalizes the full-coup unconditional payoff identities, exact rational evaluations
(`\eqref{Bertrand1rev}` and all four pure-strategy pairs $(u, v) \in \{0, 1\}^2$), and the
full-coup strategic chain from Section 4 (``) of Stewart N. Ethier, *Bertrand's
analysis of baccarat* (`arXiv:2107.00198v6`), using only standard Lean axioms:

- **Linearity, normalization, and conditional reduction**: `fullGamePayoff_linear`,
  `fullGamePayoff_one_const`, `fullGameExp_eq_two_win_add_tie_sub_one`, and
  `fullGamePayoff_one_sub_zero` linking the full-coup difference to the conditional-on-5
  difference via `twoCardWeight 5 * nonNaturalWeight`.
- **Exact full-coup rational probabilities and expectations**: exact values of
  $\overline{W}_{u,v}$, $\overline{T}_{u,v}$, and $\overline{E}_{u,v}$ over $13^6 = 4826809$
  for all $(u, v) \in \{0, 1\}^2$, including `\eqref{Bertrand1rev}` at $(0, 0)$.
- **Full-coup strategic comparison**: strict chain
  $\overline{E}_{0,0} < \overline{E}_{1,1} < \overline{E}_{1,0} < \overline{E}_{0,1} < 0$,
  frank-declaration comparison, and deceptive stand optimality.

## Main declarations

- `Papers.arxiv_2107_00198.fullGamePayoff_linear`,
  `Papers.arxiv_2107_00198.fullGamePayoff_one_const`,
  `Papers.arxiv_2107_00198.fullGameExp_eq_two_win_add_tie_sub_one`,
  `Papers.arxiv_2107_00198.fullGamePayoff_one_sub_zero`,
  `Papers.arxiv_2107_00198.fullGameWin_one_sub_zero`,
  `Papers.arxiv_2107_00198.fullGameTie_one_sub_zero`,
  `Papers.arxiv_2107_00198.fullGameExp_one_sub_zero`: full-coup identities.
- `Papers.arxiv_2107_00198.fullGameWin_zero_dZero`,
  `Papers.arxiv_2107_00198.fullGameTie_zero_dZero`,
  `Papers.arxiv_2107_00198.fullGameExp_zero_dZero`,
  `Papers.arxiv_2107_00198.fullGame_bertrand_one_rev`: exact values for `(0, 0)` and
  `\eqref{Bertrand1rev}`.
- `Papers.arxiv_2107_00198.fullGameWin_zero_dOne`,
  `Papers.arxiv_2107_00198.fullGameTie_zero_dOne`,
  `Papers.arxiv_2107_00198.fullGameExp_zero_dOne`,
  `Papers.arxiv_2107_00198.fullGameWin_one_dZero`,
  `Papers.arxiv_2107_00198.fullGameTie_one_dZero`,
  `Papers.arxiv_2107_00198.fullGameExp_one_dZero`,
  `Papers.arxiv_2107_00198.fullGameWin_one_dOne`,
  `Papers.arxiv_2107_00198.fullGameTie_one_dOne`,
  `Papers.arxiv_2107_00198.fullGameExp_one_dOne`: exact values for `(0, 1)`, `(1, 0)`,
  and `(1, 1)`.
- `Papers.arxiv_2107_00198.fullGame_expectations_strict_chain`,
  `Papers.arxiv_2107_00198.fullGame_frank_declaration_draw_better`,
  `Papers.arxiv_2107_00198.fullGame_deception_stand_optimal`: full-coup strategic ordering.

## Source correspondence

- Section 4 (`main.tex:269-293`): full-coup payoff functionals, `\eqref{Bertrand1rev}`, exact
  evaluations for all $(u, v) \in \{0, 1\}^2$, and the full-coup strategic comparison.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

private def sumTenZ (f : Fin 10 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9

private lemma sum_univ_ten_z (f : Fin 10 → ℤ) : ∑ i : Fin 10, f i = sumTenZ f := by
  rw [sum_univ_ten, sumTenZ]

private def cardNum (i : Fin 10) : ℤ := if i = 0 then 4 else 1
private def twoCardNum (i : Fin 10) : ℤ := if i = 0 then 25 else 16
private def winInt (x : ℤ) : ℤ := if 0 < x then 1 else 0
private def tieInt (x : ℤ) : ℤ := if x = 0 then 1 else 0

private lemma cardWeight_eq_cardNum (i : Fin 10) : cardWeight i = (cardNum i : ℚ) / 13 := by
  rw [cardWeight_apply, cardNum]; split_ifs <;> norm_num

private lemma twoCardWeight_eq_twoCardNum (i : Fin 10) :
    twoCardWeight i = (twoCardNum i : ℚ) / 169 := by
  rw [twoCardWeight_apply, twoCardNum]; split_ifs <;> norm_num

private lemma winInd_eq_winInt (x : ℤ) : winInd x = (winInt x : ℚ) := by
  rw [winInd_apply, winInt]; split_ifs <;> norm_num

private lemma tieInd_eq_tieInt (x : ℤ) : tieInd x = (tieInt x : ℚ) := by
  rw [tieInd_apply, tieInt]; split_ifs <;> norm_num

/-! ### Full-coup unconditional payoffs and `\eqref{Bertrand1rev}` (`main.tex:269-277`) -/

private lemma nonNaturalDealPayoff_linear (u : Fin 2) (D : BankerStrategy) (f g : ℤ → ℚ)
    (a b : ℚ) (i : Fin 10) (j : Fin 8) :
    nonNaturalDealPayoff u D (fun x ↦ a * f x + b * g x) i j =
      a * nonNaturalDealPayoff u D f i j + b * nonNaturalDealPayoff u D g i j := by
  rw [nonNaturalDealPayoff_def, nonNaturalDealPayoff_def, nonNaturalDealPayoff_def]
  by_cases hi : i.val ≤ 4 + u.val <;> simp only [hi, ↓reduceIte]
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hDk : D j (some k) <;>
      simp only [hDk, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun l _ ↦ by ring
    · ring
  · by_cases hD : D j none <;>
      simp only [hD, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma nonNaturalDealPayoff_one_const (u : Fin 2) (D : BankerStrategy) (i : Fin 10)
    (j : Fin 8) : nonNaturalDealPayoff u D (fun _ ↦ 1) i j = 1 := by
  rw [nonNaturalDealPayoff_def]; by_cases hi : i.val ≤ 4 + u.val <;>
    simp only [hi, ↓reduceIte, mul_one, sum_cardWeight, ite_self]

/-- Linearity of `fullGamePayoff` with respect to payoff linear combinations. -/
theorem fullGamePayoff_linear (u : Fin 2) (D : BankerStrategy) (f g : ℤ → ℚ) (a b : ℚ) :
    fullGamePayoff u D (fun x ↦ a * f x + b * g x) =
      a * fullGamePayoff u D f + b * fullGamePayoff u D g := by
  rw [fullGamePayoff_def, fullGamePayoff_def, fullGamePayoff_def]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [rw [nonNaturalDealPayoff_linear]; skip] <;> ring

/-- Constant-`1` normalization `fullGamePayoff u D (fun _ ↦ 1) = 1`. -/
theorem fullGamePayoff_one_const (u : Fin 2) (D : BankerStrategy) :
    fullGamePayoff u D (fun _ ↦ 1) = 1 := by
  rw [fullGamePayoff_def]
  have hterm (i j : Fin 10) : twoCardWeight i * twoCardWeight j *
      (if h : i.val < 8 ∧ j.val < 8 then
        nonNaturalDealPayoff u D (fun _ ↦ 1) i ⟨j.val, h.2⟩ else 1) =
      twoCardWeight i * twoCardWeight j := by split_ifs <;> simp [nonNaturalDealPayoff_one_const]
  simp_rw [hterm, ← Finset.mul_sum, sum_twoCardWeight, mul_one, sum_twoCardWeight]

/-- Full-coup expectation identity $\overline{E}_{u,D} = 2\overline{W}_{u,D} +
\overline{T}_{u,D} - 1$. -/
theorem fullGameExp_eq_two_win_add_tie_sub_one (u : Fin 2) (D : BankerStrategy) :
    fullGameExp u D = 2 * fullGameWin u D + fullGameTie u D - 1 := by
  rw [fullGameExp_def, fullGameWin_def, fullGameTie_def]
  have hsgn : sgnRat = fun x ↦ 1 * (2 * winInd x + 1 * tieInd x) + (-1) * (fun _ ↦ 1) x := by
    ext x; rw [sgnRat_eq_two_winInd_add_tieInd_sub_one]; ring
  rw [hsgn, fullGamePayoff_linear, fullGamePayoff_linear, fullGamePayoff_one_const]; ring

private lemma nonNaturalDealPayoff_five_zero (D : BankerStrategy) (f : ℤ → ℚ) (j : Fin 8) :
    twoCardWeight ⟨j.val, by omega⟩ * nonNaturalDealPayoff 0 D f 5 j =
      if D j none then ∑ l : Fin 10,
        f (5 - modTen (j.val + l.val)) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight l
      else f (5 - (j.val : ℤ)) * twoCardWeight ⟨j.val, by omega⟩ := by
  rw [nonNaturalDealPayoff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    show (((5 : Fin 10).val : ℕ) : ℤ) = 5 from rfl]
  by_cases hD : D j none
  · simp only [hD, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · simp only [hD, Bool.false_eq_true, ↓reduceIte]; ring

private lemma nonNaturalDealPayoff_five_one (D : BankerStrategy) (f : ℤ → ℚ) (j : Fin 8) :
    twoCardWeight ⟨j.val, by omega⟩ * nonNaturalDealPayoff 1 D f 5 j =
      ∑ k : Fin 10, if D j (some k) then ∑ l : Fin 10,
        f (modTen (5 + k.val) - modTen (j.val + l.val)) *
          twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l
      else f (modTen (5 + k.val) - (j.val : ℤ)) *
        twoCardWeight ⟨j.val, by omega⟩ * cardWeight k := by
  rw [nonNaturalDealPayoff_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
    show (5 : Fin 10).val = 5 from rfl, Finset.mul_sum]
  simp only [Nat.cast_ofNat]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hD : D j (some k)
  · simp only [hD, ↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  · simp only [hD, Bool.false_eq_true, ↓reduceIte]; ring

private lemma sum_ten_lt_eight {α : Type*} [AddCommMonoid α] (g : Fin 8 → α) :
    (∑ j : Fin 10, if hj : j.val < 8 then g ⟨j.val, hj⟩ else 0) = ∑ j : Fin 8, g j := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp

/-- Exact difference identity linking full-coup and conditional-on-5 payoffs when Player switches
between standing (`u = 0`) and drawing (`u = 1`) at `5`. -/
theorem fullGamePayoff_one_sub_zero (D : BankerStrategy) (f : ℤ → ℚ) :
    fullGamePayoff 1 D f - fullGamePayoff 0 D f =
      twoCardWeight 5 * nonNaturalWeight *
        (playerFivePayoff 1 D f - playerFivePayoff 0 D f) := by
  rw [fullGamePayoff_def, fullGamePayoff_def, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (5 : Fin 10)]
  · rw [← Finset.sum_sub_distrib]
    trans ∑ j : Fin 8, twoCardWeight 5 *
        (twoCardWeight ⟨j.val, by omega⟩ * nonNaturalDealPayoff 1 D f 5 j -
          twoCardWeight ⟨j.val, by omega⟩ * nonNaturalDealPayoff 0 D f 5 j)
    · rw [← sum_ten_lt_eight]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val < 8
      · simp only [show (5 : Fin 10).val < 8 by decide, hj, and_self, ↓reduceDIte]; ring
      · simp only [hj, and_false, ↓reduceDIte]; ring
    · have hnn : nonNaturalWeight ≠ 0 := by rw [nonNaturalWeight_eq]; norm_num
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp_rw [nonNaturalDealPayoff_five_one, nonNaturalDealPayoff_five_zero]
      rw [← ((eq_div_iff hnn).mp (playerFivePayoff_one D f)),
        ← ((eq_div_iff hnn).mp (playerFivePayoff_zero D f))]; ring
  · intro i _ hi5; rw [sub_eq_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have hle : i.val ≤ 4 + (1 : Fin 2).val ↔ i.val ≤ 4 + (0 : Fin 2).val := by
        have : i.val ≠ 5 := fun hv ↦ hi5 (Fin.ext hv); omega
      simp only [nonNaturalDealPayoff_def, hle]
    · rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Full-coup win difference identity between drawing and standing at `5`. -/
theorem fullGameWin_one_sub_zero (D : BankerStrategy) :
    fullGameWin 1 D - fullGameWin 0 D =
      twoCardWeight 5 * nonNaturalWeight * (condWin 1 D - condWin 0 D) := by
  simpa only [fullGameWin_def, condWin_def] using fullGamePayoff_one_sub_zero D winInd

/-- Full-coup tie difference identity between drawing and standing at `5`. -/
theorem fullGameTie_one_sub_zero (D : BankerStrategy) :
    fullGameTie 1 D - fullGameTie 0 D =
      twoCardWeight 5 * nonNaturalWeight * (condTie 1 D - condTie 0 D) := by
  simpa only [fullGameTie_def, condTie_def] using fullGamePayoff_one_sub_zero D tieInd

/-- Full-coup expected profit difference identity between drawing and standing at `5`. -/
theorem fullGameExp_one_sub_zero (D : BankerStrategy) :
    fullGameExp 1 D - fullGameExp 0 D =
      twoCardWeight 5 * nonNaturalWeight * (condExp 1 D - condExp 0 D) := by
  simpa only [fullGameExp_def, condExp_def] using fullGamePayoff_one_sub_zero D sgnRat

private def nonNaturalDealInt (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℤ)
    (i : Fin 10) (j : Fin 8) : ℤ :=
  if i.val ≤ 4 + u.val then
    sumTenZ fun k ↦ cardNum k *
      if D j (some k) then
        sumTenZ fun l ↦ cardNum l * f (modTen (i.val + k.val) - modTen (j.val + l.val))
      else 13 * f (modTen (i.val + k.val) - (j.val : ℤ))
  else
    if D j none then sumTenZ fun l ↦ 13 * cardNum l * f ((i.val : ℤ) - modTen (j.val + l.val))
    else 169 * f ((i.val : ℤ) - j.val)

private def fullGameRowInt (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℤ) (i : Fin 10) : ℤ :=
  sumTenZ fun j ↦ twoCardNum i * twoCardNum j *
    if h : i.val < 8 ∧ j.val < 8 then nonNaturalDealInt u D f i ⟨j.val, h.2⟩
    else 169 * f ((i.val : ℤ) - j.val)

private def fullGameInt (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℤ) : ℤ :=
  sumTenZ fun i ↦ fullGameRowInt u D f i

private lemma nonNaturalDealPayoff_eq_int (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℤ)
    (i : Fin 10) (j : Fin 8) :
    nonNaturalDealPayoff u D (fun x ↦ (f x : ℚ)) i j =
      (nonNaturalDealInt u D f i j : ℚ) / 169 := by
  rw [nonNaturalDealPayoff_def, nonNaturalDealInt]
  split_ifs with hi hD
  · rw [← sum_univ_ten_z]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [cardWeight_eq_cardNum]
    by_cases hDk : D j (some k)
    · simp only [hDk, ↓reduceIte, ← sum_univ_ten_z]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [cardWeight_eq_cardNum]; ring
    · simp only [hDk, Bool.false_eq_true, ↓reduceIte]; ring
  · rw [← sum_univ_ten_z]; push_cast; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [cardWeight_eq_cardNum]; ring
  · norm_num

private lemma fullGamePayoff_eq_int (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℤ) :
    fullGamePayoff u D (fun x ↦ (f x : ℚ)) = (fullGameInt u D f : ℚ) / 4826809 := by
  rw [fullGamePayoff_def, fullGameInt, ← sum_univ_ten_z]; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fullGameRowInt, ← sum_univ_ten_z]; push_cast; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [twoCardWeight_eq_twoCardNum, twoCardWeight_eq_twoCardNum]
  split_ifs <;> [rw [nonNaturalDealPayoff_eq_int]; push_cast] <;> ring

private lemma fullGameInt_d0_win : fullGameInt 0 explicitD0 winInt = 2152648 := by
  have hr (i : Fin 10) : fullGameRowInt 0 explicitD0 winInt i = ![197400, 128064, 133616,
      139168, 147280, 164736, 196560, 261664, 370448, 413712] i := by
    simp only [fullGameRowInt, nonNaturalDealInt, explicitD0_some, explicitD0_none]
    fin_cases i <;> decide
  rw [fullGameInt, sumTenZ]; simp_rw [hr]; decide

private lemma fullGameInt_d0_tie : fullGameInt 0 explicitD0 tieInt = 447337 := by
  have hr (i : Fin 10) : fullGameRowInt 0 explicitD0 tieInt i = ![47225, 34048, 34048, 36608,
      46848, 31824, 65104, 65104, 43264, 43264] i := by
    simp only [fullGameRowInt, nonNaturalDealInt, explicitD0_some, explicitD0_none]
    fin_cases i <;> decide
  rw [fullGameInt, sumTenZ]; simp_rw [hr]; decide

private lemma fullGameInt_d1_win : fullGameInt 0 explicitD1 winInt = 2182408 := by
  have hr (i : Fin 10) : fullGameRowInt 0 explicitD1 winInt i = ![199000, 129856, 133616,
      139936, 146256, 181376, 216528, 251680, 370448, 413712] i := by
    simp only [fullGameRowInt, nonNaturalDealInt, explicitD1_some, explicitD1_none]
    fin_cases i <;> decide
  rw [fullGameInt, sumTenZ]; simp_rw [hr]; decide

private lemma fullGameInt_d1_tie : fullGameInt 0 explicitD1 tieInt = 420633 := by
  have hr (i : Fin 10) : fullGameRowInt 0 explicitD1 tieInt i = ![48425, 32256, 34816, 34816,
      45056, 35152, 35152, 68432, 43264, 43264] i := by
    simp only [fullGameRowInt, nonNaturalDealInt, explicitD1_some, explicitD1_none]
    fin_cases i <;> decide
  rw [fullGameInt, sumTenZ]; simp_rw [hr]; decide

/-- Exact full-coup win probability $\overline{W}_{0,0} = 2152648 / 4826809$ (`main.tex:275`,
`\eqref{Bertrand1rev}`). -/
theorem fullGameWin_zero_dZero : fullGameWin 0 (bestResponseMatrix 0) = 2152648 / 4826809 := by
  rw [fullGameWin_def, bestResponseMatrix_zero_eq, funext winInd_eq_winInt,
    fullGamePayoff_eq_int, fullGameInt_d0_win]; norm_num

/-- Exact full-coup tie probability $\overline{T}_{0,0} = 447337 / 4826809$ (`main.tex:275`,
`\eqref{Bertrand1rev}`). -/
theorem fullGameTie_zero_dZero : fullGameTie 0 (bestResponseMatrix 0) = 447337 / 4826809 := by
  rw [fullGameTie_def, bestResponseMatrix_zero_eq, funext tieInd_eq_tieInt,
    fullGamePayoff_eq_int, fullGameInt_d0_tie]; norm_num

/-- Exact full-coup expected profit $\overline{E}_{0,0} = -74176 / 4826809$ (`main.tex:275`,
`\eqref{Bertrand1rev}`). -/
theorem fullGameExp_zero_dZero : fullGameExp 0 (bestResponseMatrix 0) = -74176 / 4826809 := by
  rw [fullGameExp_eq_two_win_add_tie_sub_one, fullGameWin_zero_dZero, fullGameTie_zero_dZero]
  norm_num

/-- Exact statement of `\eqref{Bertrand1rev}` (`main.tex:275`). -/
theorem fullGame_bertrand_one_rev :
    fullGameWin 0 (bestResponseMatrix 0) = 2152648 / 4826809 ∧
      fullGameTie 0 (bestResponseMatrix 0) = 447337 / 4826809 ∧
      fullGameExp 0 (bestResponseMatrix 0) = -74176 / 4826809 :=
  ⟨fullGameWin_zero_dZero, fullGameTie_zero_dZero, fullGameExp_zero_dZero⟩

/-- Exact full-coup win probability $\overline{W}_{0,1} = 2182408 / 4826809$. -/
theorem fullGameWin_zero_dOne : fullGameWin 0 (bestResponseMatrix 1) = 2182408 / 4826809 := by
  rw [fullGameWin_def, bestResponseMatrix_one_eq, funext winInd_eq_winInt,
    fullGamePayoff_eq_int, fullGameInt_d1_win]; norm_num

/-- Exact full-coup tie probability $\overline{T}_{0,1} = 420633 / 4826809$. -/
theorem fullGameTie_zero_dOne : fullGameTie 0 (bestResponseMatrix 1) = 420633 / 4826809 := by
  rw [fullGameTie_def, bestResponseMatrix_one_eq, funext tieInd_eq_tieInt,
    fullGamePayoff_eq_int, fullGameInt_d1_tie]; norm_num

/-- Exact full-coup expected profit $\overline{E}_{0,1} = -41360 / 4826809$. -/
theorem fullGameExp_zero_dOne : fullGameExp 0 (bestResponseMatrix 1) = -41360 / 4826809 := by
  rw [fullGameExp_eq_two_win_add_tie_sub_one, fullGameWin_zero_dOne, fullGameTie_zero_dOne]
  norm_num

/-- Exact full-coup win probability $\overline{W}_{1,0} = 2153544 / 4826809$. -/
theorem fullGameWin_one_dZero : fullGameWin 1 (bestResponseMatrix 0) = 2153544 / 4826809 := by
  have h := fullGameWin_one_sub_zero (bestResponseMatrix 0)
  rw [fullGameWin_zero_dZero, condWin_one_bestResponse_zero, condWin_zero_bestResponse_zero,
    twoCardWeight_apply, nonNaturalWeight_eq] at h
  norm_num at h; linarith

/-- Exact full-coup tie probability $\overline{T}_{1,0} = 462361 / 4826809$. -/
theorem fullGameTie_one_dZero : fullGameTie 1 (bestResponseMatrix 0) = 462361 / 4826809 := by
  have h := fullGameTie_one_sub_zero (bestResponseMatrix 0)
  rw [fullGameTie_zero_dZero, condTie_one_bestResponse_zero, condTie_zero_bestResponse_zero,
    twoCardWeight_apply, nonNaturalWeight_eq] at h
  norm_num at h; linarith

/-- Exact full-coup expected profit $\overline{E}_{1,0} = -57360 / 4826809$. -/
theorem fullGameExp_one_dZero : fullGameExp 1 (bestResponseMatrix 0) = -57360 / 4826809 := by
  rw [fullGameExp_eq_two_win_add_tie_sub_one, fullGameWin_one_dZero, fullGameTie_one_dZero]
  norm_num

/-- Exact full-coup win probability $\overline{W}_{1,1} = 2163848 / 4826809$. -/
theorem fullGameWin_one_dOne : fullGameWin 1 (bestResponseMatrix 1) = 2163848 / 4826809 := by
  have h := fullGameWin_one_sub_zero (bestResponseMatrix 1)
  rw [fullGameWin_zero_dOne, condWin_one_bestResponse_one, condWin_zero_bestResponse_one,
    twoCardWeight_apply, nonNaturalWeight_eq] at h
  norm_num at h; linarith

/-- Exact full-coup tie probability $\overline{T}_{1,1} = 433097 / 4826809$. -/
theorem fullGameTie_one_dOne : fullGameTie 1 (bestResponseMatrix 1) = 433097 / 4826809 := by
  have h := fullGameTie_one_sub_zero (bestResponseMatrix 1)
  rw [fullGameTie_zero_dOne, condTie_one_bestResponse_one, condTie_zero_bestResponse_one,
    twoCardWeight_apply, nonNaturalWeight_eq] at h
  norm_num at h; linarith

/-- Exact full-coup expected profit $\overline{E}_{1,1} = -66016 / 4826809$. -/
theorem fullGameExp_one_dOne : fullGameExp 1 (bestResponseMatrix 1) = -66016 / 4826809 := by
  rw [fullGameExp_eq_two_win_add_tie_sub_one, fullGameWin_one_dOne, fullGameTie_one_dOne]
  norm_num

/-- Strict ordering $\overline{E}_{0,0} < \overline{E}_{1,1} < \overline{E}_{1,0} <
\overline{E}_{0,1} < 0$ of Player's four full-coup expected profits (`main.tex:275, 288-293`). -/
theorem fullGame_expectations_strict_chain :
    fullGameExp 0 (bestResponseMatrix 0) < fullGameExp 1 (bestResponseMatrix 1) ∧
      fullGameExp 1 (bestResponseMatrix 1) < fullGameExp 1 (bestResponseMatrix 0) ∧
      fullGameExp 1 (bestResponseMatrix 0) < fullGameExp 0 (bestResponseMatrix 1) ∧
      fullGameExp 0 (bestResponseMatrix 1) < 0 := by
  rw [fullGameExp_zero_dZero, fullGameExp_one_dOne, fullGameExp_one_dZero, fullGameExp_zero_dOne]
  norm_num

/-- Full-coup frank declaration comparison: when Player declares his strategy openly, drawing at 5
($\overline{E}_{1,1} = -66016/4826809$) strictly outperforms standing at 5
($\overline{E}_{0,0} = -74176/4826809$), though both full-coup expectations are negative. -/
theorem fullGame_frank_declaration_draw_better :
    fullGameExp 0 (bestResponseMatrix 0) < 0 ∧
      fullGameExp 1 (bestResponseMatrix 1) < 0 ∧
      fullGameExp 0 (bestResponseMatrix 0) < fullGameExp 1 (bestResponseMatrix 1) := by
  rw [fullGameExp_zero_dZero, fullGameExp_one_dOne]; norm_num

/-- Full-coup deceptive conclusion: standing at 5 while Banker assumes Player draws
($\overline{E}_{0,1} = -41360/4826809$) strictly outperforms $\overline{E}_{0,0}$,
$\overline{E}_{1,1}$, and $\overline{E}_{1,0}$. -/
theorem fullGame_deception_stand_optimal :
    fullGameExp 0 (bestResponseMatrix 0) < fullGameExp 0 (bestResponseMatrix 1) ∧
      fullGameExp 1 (bestResponseMatrix 1) < fullGameExp 0 (bestResponseMatrix 1) ∧
      fullGameExp 1 (bestResponseMatrix 0) < fullGameExp 0 (bestResponseMatrix 1) := by
  rw [fullGameExp_zero_dZero, fullGameExp_zero_dOne, fullGameExp_one_dOne, fullGameExp_one_dZero]
  norm_num

end Papers.arxiv_2107_00198
