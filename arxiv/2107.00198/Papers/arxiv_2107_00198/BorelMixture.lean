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

public import Papers.arxiv_2107_00198.BestResponse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Borel's Analysis of Player's $(1/2, 1/2)$ Mixed Strategy and $\bm{D}_{1/2}$

This module formalizes the first part of Section 4 (``) of Stewart N. Ethier,
*Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`):

- **Conditional probabilities on non-natural Player hands**: `89/137`, `105/137`, `48/137`,
  `32/137`, both with `nonNaturalWeight` and with the explicit denominator
  `∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0` ($\mathbb{P}(E \mid i \notin \{8, 9\})$).
- **Dormoy's average vs. the exact $(1/2, 1/2)$ Bayes mixture**: `dormoyHalfCondExp` and
  `mixedHalfCondExp`, proving that they differ numerically at `(3, 9)`, `(4, 1)`, `(5, 4)`, and
  `(6, none)` for both `v = false` and `v = true`, yet yield the exact same strict sign
  comparison and hence the same decision matrix `puntoBancoMatrix` ($\bm{D}_{1/2}$).
- **Explicit *punto banco* matrix $\bm{D}_{1/2}$ and global optimality**: `explicitHalf`,
  `puntoBancoMatrix_eq_explicitHalf`, `puntoBancoMatrix_punto_banco_rules`, and unique global
  best-response optimality of `puntoBancoMatrix` against Player's $(1/2, 1/2)$ mixed strategy
  (`Convexity.StdSimplex.barycenter`) in `GameTheory.zeroSumPayoff`.

## Source correspondence

- Section 4 (`main.tex:221-253`): conditional weights `89/137, 105/137, 48/137, 32/137`,
  Dormoy's average `dormoyHalfCondExp`, exact Bayes mixture `mixedHalfCondExp`, and $\bm{D}_{1/2}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

private def d0Local (j : Fin 8) (k : Option (Fin 10)) : Bool :=
  match k with
  | none => decide (j.val ≤ 5)
  | some kVal =>
    if j = 0 ∨ j = 1 ∨ j = 2 then true else if j = 3 then decide (kVal.val ≤ 7)
    else if j = 4 then decide (2 ≤ kVal.val ∧ kVal.val ≤ 7)
    else if j = 5 then decide (5 ≤ kVal.val ∧ kVal.val ≤ 7)
    else if j = 6 then decide (kVal.val = 6 ∨ kVal.val = 7) else false

private def pbLocal (j : Fin 8) (k : Option (Fin 10)) : Bool :=
  if (j = 3 ∧ k = some 9) ∨ (j = 5 ∧ k = some 4) then true else d0Local j k

private lemma explicitD0_eq_d0Local : explicitD0 = d0Local := by
  ext j k; cases k <;> [exact explicitD0_none j; exact explicitD0_some j _]

private lemma puntoBancoMatrix_eq_pbLocal : puntoBancoMatrix = pbLocal := by
  ext j k; rw [puntoBancoMatrix_apply, bestResponseMatrix_zero_eq, explicitD0_eq_d0Local, pbLocal]

/-! ### Conditional probabilities given Player's non-natural two-card hand -/

/-- Exact total weight `89 / 169` for Player's forced-draw totals `{0, 1, 2, 3, 4}`. -/
theorem sum_twoCardWeight_le_four :
    (∑ i : Fin 10, if i.val ≤ 4 then twoCardWeight i else 0) = 89 / 169 := by
  simp only [sum_univ_ten, twoCardWeight_apply]; norm_num

/-- Exact total weight `105 / 169` for *tireur* drawing totals `{0, 1, 2, 3, 4, 5}`. -/
theorem sum_twoCardWeight_le_five :
    (∑ i : Fin 10, if i.val ≤ 5 then twoCardWeight i else 0) = 105 / 169 := by
  simp only [sum_univ_ten, twoCardWeight_apply]; norm_num

/-- Exact total weight `48 / 169` for *non-tireur* standing totals `{5, 6, 7}`. -/
theorem sum_twoCardWeight_five_to_seven :
    (∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) = 48 / 169 := by
  simp only [sum_univ_ten, twoCardWeight_apply]; norm_num

/-- Exact total weight `32 / 169` for forced-stand totals `{6, 7}`. -/
theorem sum_twoCardWeight_six_to_seven :
    (∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) = 32 / 169 := by
  simp only [sum_univ_ten, twoCardWeight_apply]; norm_num

/-- Exact total weight `137 / 169` for Player's non-natural totals `{0, ..., 7}` (`i.val ≤ 7`,
i.e. $i \notin \{8, 9\}$). -/
theorem sum_twoCardWeight_le_seven :
    (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 137 / 169 := by
  simp only [sum_univ_ten, twoCardWeight_apply]; norm_num

/-- Conditional probability `89 / 137` that Player's two-card hand lies in `{0, 1, 2, 3, 4}`
given that it is neither `8` nor `9` (`main.tex:235`). -/
theorem condProb_twoCard_le_four :
    (∑ i : Fin 10, if i.val ≤ 4 then twoCardWeight i else 0) / nonNaturalWeight = 89 / 137 := by
  rw [sum_twoCardWeight_le_four, nonNaturalWeight_eq]; norm_num

/-- Conditional probability `105 / 137` that Player's two-card hand lies in `{0, 1, 2, 3, 4, 5}`
given that it is neither `8` nor `9` (`main.tex:235`). -/
theorem condProb_twoCard_le_five :
    (∑ i : Fin 10, if i.val ≤ 5 then twoCardWeight i else 0) / nonNaturalWeight = 105 / 137 := by
  rw [sum_twoCardWeight_le_five, nonNaturalWeight_eq]; norm_num

/-- Conditional probability `48 / 137` that Player's two-card hand lies in `{5, 6, 7}` given
that it is neither `8` nor `9` (`main.tex:235`). -/
theorem condProb_twoCard_five_to_seven : (∑ i : Fin 10,
      if 5 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) / nonNaturalWeight = 48 / 137 := by
  rw [sum_twoCardWeight_five_to_seven, nonNaturalWeight_eq]; norm_num

/-- Conditional probability `32 / 137` that Player's two-card hand lies in `{6, 7}` given that
it is neither `8` nor `9` (`main.tex:235`). -/
theorem condProb_twoCard_six_to_seven : (∑ i : Fin 10,
      if 6 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) / nonNaturalWeight = 32 / 137 := by
  rw [sum_twoCardWeight_six_to_seven, nonNaturalWeight_eq]; norm_num

/-- Literal conditional probability `89 / 137` that Player's two-card hand lies in `{0, 1, 2, 3, 4}`
given `i.val ≤ 7` ($i \notin \{8, 9\}$, `main.tex:235`). -/
theorem condProb_le_four_given_nonNatural :
    (∑ i : Fin 10, if i.val ≤ 4 then twoCardWeight i else 0) /
      (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 89 / 137 := by
  rw [sum_twoCardWeight_le_four, sum_twoCardWeight_le_seven]; norm_num

/-- Literal conditional probability `105 / 137` that Player's two-card hand lies in
`{0, 1, 2, 3, 4, 5}` given `i.val ≤ 7` ($i \notin \{8, 9\}$, `main.tex:235`). -/
theorem condProb_le_five_given_nonNatural :
    (∑ i : Fin 10, if i.val ≤ 5 then twoCardWeight i else 0) /
      (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 105 / 137 := by
  rw [sum_twoCardWeight_le_five, sum_twoCardWeight_le_seven]; norm_num

/-- Literal conditional probability `48 / 137` that Player's two-card hand lies in `{5, 6, 7}`
given `i.val ≤ 7` ($i \notin \{8, 9\}$, `main.tex:235`). -/
theorem condProb_five_to_seven_given_nonNatural :
    (∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) /
      (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 48 / 137 := by
  rw [sum_twoCardWeight_five_to_seven, sum_twoCardWeight_le_seven]; norm_num

/-- Literal conditional probability `32 / 137` that Player's two-card hand lies in `{6, 7}`
given `i.val ≤ 7` ($i \notin \{8, 9\}$, `main.tex:235`). -/
theorem condProb_six_to_seven_given_nonNatural :
    (∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) /
      (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 32 / 137 := by
  rw [sum_twoCardWeight_six_to_seven, sum_twoCardWeight_le_seven]; norm_num

/-- Combined evaluation of the four conditional probabilities $\mathbb{P}(E \mid i \notin \{8, 9\})$
with explicit denominator `∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0`
(`main.tex:235`). -/
theorem condProb_given_nonNatural_eq :
    ((∑ i : Fin 10, if i.val ≤ 4 then twoCardWeight i else 0) /
        (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 89 / 137) ∧
      ((∑ i : Fin 10, if i.val ≤ 5 then twoCardWeight i else 0) /
        (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 105 / 137) ∧
      ((∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) /
        (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 48 / 137) ∧
      ((∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) /
        (∑ i : Fin 10, if i.val ≤ 7 then twoCardWeight i else 0) = 32 / 137) :=
  ⟨condProb_le_four_given_nonNatural, condProb_le_five_given_nonNatural,
    condProb_five_to_seven_given_nonNatural, condProb_six_to_seven_given_nonNatural⟩

/-! ### Explicit $8 \times 11$ matrix $\bm{D}_{1/2}$ and *punto banco* rules -/

/-- Explicit $8 \times 11$ decision matrix $\bm{D}_{1/2}$ (`main.tex:247`) giving Banker's best
response to Player's $(1/2, 1/2)$ mixed strategy, equal to `explicitD0` except for `true` (`1`) at
`(3, 9)` and `(5, 4)`. -/
def explicitHalf : BankerStrategy :=
  fun j k ↦
    ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
       ![true,  true,  true,  true,  true,  true,  true,  true,  false, true,  true],
       ![false, false, true,  true,  true,  true,  true,  true,  false, false, true],
       ![false, false, false, false, true,  true,  true,  true,  false, false, true],
       ![false, false, false, false, false, false, true,  true,  false, false, false],
       ![false, false, false, false, false, false, false, false, false, false, false] ]
      j (Option.elim k 10 Fin.castSucc)

/-- Definitional equality for `explicitHalf`. -/
theorem explicitHalf_def :
    explicitHalf = fun j k ↦
      ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  false, true,  true],
         ![false, false, true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, false, false, true,  true,  false, false, false],
         ![false, false, false, false, false, false, false, false, false, false, false] ]
        j (Option.elim k 10 Fin.castSucc) := by
  rfl

/-- Entrywise evaluation formula for `explicitHalf`. -/
@[simp, grind =]
theorem explicitHalf_apply (j : Fin 8) (k : Option (Fin 10)) :
    explicitHalf j k =
      ![ ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  true,  true,  true],
         ![true,  true,  true,  true,  true,  true,  true,  true,  false, true,  true],
         ![false, false, true,  true,  true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, true,  true,  true,  true,  false, false, true],
         ![false, false, false, false, false, false, true,  true,  false, false, false],
         ![false, false, false, false, false, false, false, false, false, false, false] ]
        j (Option.elim k 10 Fin.castSucc) := by
  rfl

/-- `puntoBancoMatrix` agrees entrywise with the explicit $8 \times 11$ table `explicitHalf`
(`main.tex:247`). -/
theorem puntoBancoMatrix_eq_explicitHalf : puntoBancoMatrix = explicitHalf := by
  ext j k
  simp only [puntoBancoMatrix_eq_pbLocal, explicitHalf_apply, pbLocal, d0Local]
  fin_cases j <;> fin_cases k <;> decide

/-- Explicit row-by-row characterization of `puntoBancoMatrix` ($\bm{D}_{1/2}$), matching the
mandatory Banker drawing rules of *baccarat punto banco* (`main.tex:247`, `main.tex:253`). -/
theorem puntoBancoMatrix_punto_banco_rules (j : Fin 8) (k : Option (Fin 10)) :
    puntoBancoMatrix j k =
      match k with
      | none => decide (j.val ≤ 5)
      | some kVal =>
        if j = 0 ∨ j = 1 ∨ j = 2 then true
        else if j = 3 then decide (kVal.val ≠ 8)
        else if j = 4 then decide (2 ≤ kVal.val ∧ kVal.val ≤ 7)
        else if j = 5 then decide (4 ≤ kVal.val ∧ kVal.val ≤ 7)
        else if j = 6 then decide (kVal.val = 6 ∨ kVal.val = 7)
        else false := by
  simp only [puntoBancoMatrix_eq_pbLocal, pbLocal, d0Local]
  fin_cases j <;> fin_cases k <;> decide

/-! ### Mixed `(1/2, 1/2)` conditional expectations, Dormoy's average, and $\bm{D}_{1/2}$ -/

/-- Dormoy's unweighted average `(b_{0,v}(j, k) + b_{1,v}(j, k)) / 2` (`main.tex:225`). -/
def dormoyHalfCondExp (v : Bool) (j : Fin 8) (k : Option (Fin 10)) : ℚ :=
  (bankerCondExp 0 v j k + bankerCondExp 1 v j k) / 2

/-- Definitional equality for `dormoyHalfCondExp`. -/
theorem dormoyHalfCondExp_def (v : Bool) (j : Fin 8) (k : Option (Fin 10)) :
    dormoyHalfCondExp v j k = (bankerCondExp 0 v j k + bankerCondExp 1 v j k) / 2 := by rfl

/-- Evaluation formula for `dormoyHalfCondExp`. -/
@[simp, grind =]
theorem dormoyHalfCondExp_apply (v : Bool) (j : Fin 8) (k : Option (Fin 10)) :
    dormoyHalfCondExp v j k = (bankerCondExp 0 v j k + bankerCondExp 1 v j k) / 2 := by rfl

/-- Exact Bayes conditional expected profit for Banker when Player mixes `(1/2, 1/2)` between
*non-tireur* (`u = 0`) and *tireur* (`u = 1`), given Banker hand `j : Fin 8`, observation
`k : Option (Fin 10)`, and Banker choice `v : Bool` (`main.tex:228-235`). -/
def mixedHalfCondExp (v : Bool) (j : Fin 8) (k : Option (Fin 10)) : ℚ :=
  match k with
  | some kVal =>
    ((1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if i.val ≤ 4 then ∑ l : Fin 10,
        sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) * twoCardWeight i *
          cardWeight l else 0
      else ∑ i : Fin 10, if i.val ≤ 4 then
        sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i else 0) +
      (1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if i.val ≤ 5 then ∑ l : Fin 10,
        sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) * twoCardWeight i *
          cardWeight l else 0
      else ∑ i : Fin 10, if i.val ≤ 5 then
        sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i else 0)) /
    ((1 / 2 : ℚ) * (∑ i : Fin 10, if i.val ≤ 4 then twoCardWeight i else 0) +
      (1 / 2 : ℚ) * (∑ i : Fin 10, if i.val ≤ 5 then twoCardWeight i else 0))
  | none =>
    ((1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then ∑ l : Fin 10,
        sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l else 0
      else ∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then
        sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i else 0) +
      (1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then ∑ l : Fin 10,
        sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l else 0
      else ∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then
        sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i else 0)) /
    ((1 / 2 : ℚ) * (∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) +
      (1 / 2 : ℚ) * (∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0))

/-- Definitional equality for `mixedHalfCondExp`. -/
theorem mixedHalfCondExp_def (v : Bool) (j : Fin 8) (k : Option (Fin 10)) :
    mixedHalfCondExp v j k =
      match k with
      | some kVal =>
        ((1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if i.val ≤ 4 then ∑ l : Fin 10,
            sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) * twoCardWeight i *
              cardWeight l else 0
          else ∑ i : Fin 10, if i.val ≤ 4 then
            sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i else 0) +
          (1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if i.val ≤ 5 then ∑ l : Fin 10,
            sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) * twoCardWeight i *
              cardWeight l else 0
          else ∑ i : Fin 10, if i.val ≤ 5 then
            sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i else 0)) /
        ((1 / 2 : ℚ) * (∑ i : Fin 10, if i.val ≤ 4 then twoCardWeight i else 0) +
          (1 / 2 : ℚ) * (∑ i : Fin 10, if i.val ≤ 5 then twoCardWeight i else 0))
      | none =>
        ((1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then ∑ l : Fin 10,
            sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l else 0
          else ∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then
            sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i else 0) +
          (1 / 2 : ℚ) * (if v then ∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then ∑ l : Fin 10,
            sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l else 0
          else ∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then
            sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i else 0)) /
        ((1 / 2 : ℚ) * (∑ i : Fin 10, if 5 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) +
          (1 / 2 : ℚ) * (∑ i : Fin 10, if 6 ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0)) :=
  by rfl

/-- Exact weighted-average representation (`89` and `105`) of `mixedHalfCondExp` when Player
draws third card `some kVal` (`main.tex:229`). -/
theorem mixedHalfCondExp_some (v : Bool) (j : Fin 8) (kVal : Fin 10) :
    mixedHalfCondExp v j (some kVal) =
      (89 * bankerCondExp 0 v j (some kVal) + 105 * bankerCondExp 1 v j (some kVal)) /
        (89 + 105) := by
  have hb0 := bankerCondExp_some 0 v j kVal
  have hb1 := bankerCondExp_some 1 v j kVal
  simp only [Fin.val_zero, add_zero, Fin.val_one, sum_twoCardWeight_le_four,
    sum_twoCardWeight_le_five] at hb0 hb1
  rw [eq_div_iff (by norm_num)] at hb0 hb1; rw [mixedHalfCondExp_def]; dsimp only
  rw [sum_twoCardWeight_le_four, sum_twoCardWeight_le_five, ← hb0, ← hb1]; ring

/-- Exact weighted-average representation (`48` and `32`) of `mixedHalfCondExp` when Player
stands (`none`, i.e. $\varnothing$, `main.tex:233`). -/
theorem mixedHalfCondExp_none (v : Bool) (j : Fin 8) :
    mixedHalfCondExp v j none =
      (48 * bankerCondExp 0 v j none + 32 * bankerCondExp 1 v j none) / (48 + 32) := by
  have hb0 := bankerCondExp_none 0 v j
  have hb1 := bankerCondExp_none 1 v j
  simp only [Fin.val_zero, add_zero, Fin.val_one, sum_twoCardWeight_five_to_seven,
    sum_twoCardWeight_six_to_seven] at hb0 hb1
  rw [eq_div_iff (by norm_num)] at hb0 hb1; rw [mixedHalfCondExp_def]; dsimp only
  rw [sum_twoCardWeight_five_to_seven, sum_twoCardWeight_six_to_seven, ← hb0, ← hb1]; ring

/-- On Player's standing column (`none`), `puntoBancoMatrix` matches `bestResponseMatrix 0`. -/
theorem puntoBancoMatrix_none (j : Fin 8) :
    puntoBancoMatrix j none = bestResponseMatrix 0 j none := by simp [puntoBancoMatrix_apply]

/-- `puntoBancoMatrix` ($\bm{D}_{1/2}$) differs from `bestResponseMatrix 0` ($\bm{D}_0$)
precisely at the two entries `(3, 9)` and `(5, 4)` (`main.tex:247`). -/
theorem puntoBancoMatrix_diff_bestResponse_zero_iff (j : Fin 8) (k : Option (Fin 10)) :
    puntoBancoMatrix j k ≠ bestResponseMatrix 0 j k ↔
      (j = 3 ∧ k = some 9) ∨ (j = 5 ∧ k = some 4) := by
  rw [puntoBancoMatrix_eq_pbLocal, bestResponseMatrix_zero_eq, explicitD0_eq_d0Local]
  fin_cases j <;> fin_cases k <;> decide

/-- At `(3, 9)` and `(5, 4)`, `bestResponseMatrix 0` stands (`false`) and `puntoBancoMatrix`
draws (`true`). -/
theorem puntoBancoMatrix_diff_bestResponse_zero_values {j : Fin 8} {k : Option (Fin 10)}
    (h : (j = 3 ∧ k = some 9) ∨ (j = 5 ∧ k = some 4)) :
    bestResponseMatrix 0 j k = false ∧ puntoBancoMatrix j k = true := by
  rw [puntoBancoMatrix_eq_pbLocal, bestResponseMatrix_zero_eq, explicitD0_eq_d0Local]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma bankerCondExp_diff_eval :
    (bankerCondExp 0 false 3 (some 9) = 23 / 89 ∧ bankerCondExp 0 true 3 (some 9) = 228 / 1157 ∧
      bankerCondExp 1 false 3 (some 9) = 1 / 15 ∧ bankerCondExp 1 true 3 (some 9) = 28 / 195) ∧
    (bankerCondExp 0 false 4 (some 1) = 41 / 89 ∧ bankerCondExp 0 true 4 (some 1) = 426 / 1157 ∧
      bankerCondExp 1 false 4 (some 1) = 5 / 21 ∧ bankerCondExp 1 true 4 (some 1) = 22 / 91) ∧
    (bankerCondExp 0 false 5 (some 4) = -23 / 89 ∧
      bankerCondExp 0 true 5 (some 4) = -300 / 1157 ∧
      bankerCondExp 1 false 5 (some 4) = -13 / 35 ∧
      bankerCondExp 1 true 5 (some 4) = -164 / 455) ∧
    (bankerCondExp 0 false 6 none = 0 ∧ bankerCondExp 0 true 6 none = -3 / 13 ∧
      bankerCondExp 1 false 6 none = -1 / 2 ∧ bankerCondExp 1 true 6 none = -11 / 26) := by
  simp only [bankerCondExp_some, bankerCondExp_none, sum_univ_ten, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, sgnRat_apply]; norm_num

/-- Dormoy's unweighted average `dormoyHalfCondExp` and the exact Bayes mixture
`mixedHalfCondExp` are not identically equal (`main.tex:225-235`): for both `v = false` and
`v = true`, they differ at all four entries `(3, 9)`, `(4, 1)`, `(5, 4)`, and `(6, none)` where
$\bm{D}_0$ and $\bm{D}_1$ disagree, even though both induce the same best-response matrix
`puntoBancoMatrix`. -/
theorem dormoyHalfCondExp_ne_mixedHalfCondExp_diff :
    dormoyHalfCondExp ≠ mixedHalfCondExp ∧
      ∀ v : Bool, ∀ j : Fin 8, ∀ k : Option (Fin 10),
        ((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
          (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) →
        dormoyHalfCondExp v j k ≠ mixedHalfCondExp v j k := by
  have hdiff : ∀ v : Bool, ∀ j : Fin 8, ∀ k : Option (Fin 10),
      ((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) →
      dormoyHalfCondExp v j k ≠ mixedHalfCondExp v j k := by
    intro v j k h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases v <;>
        · rw [dormoyHalfCondExp_apply, mixedHalfCondExp_some]
          simp only [bankerCondExp_diff_eval]; norm_num
    · cases v <;>
        · rw [dormoyHalfCondExp_apply, mixedHalfCondExp_some]
          simp only [bankerCondExp_diff_eval]; norm_num
    · cases v <;>
        · rw [dormoyHalfCondExp_apply, mixedHalfCondExp_some]
          simp only [bankerCondExp_diff_eval]; norm_num
    · cases v <;>
        · rw [dormoyHalfCondExp_apply, mixedHalfCondExp_none]
          simp only [bankerCondExp_diff_eval]; norm_num
  refine ⟨fun heq ↦ hdiff false 6 none (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) ?_, hdiff⟩
  exact congrFun (congrFun (congrFun heq false) 6) none

private lemma pos_comb_lt_of_agree {w₀ w₁ : ℚ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    {j : Fin 8} {k : Option (Fin 10)}
    (hagree : bestResponseMatrix 0 j k = bestResponseMatrix 1 j k) :
    if explicitD0 j k then
      (w₀ * bankerCondExp 0 false j k + w₁ * bankerCondExp 1 false j k) / (w₀ + w₁) <
        (w₀ * bankerCondExp 0 true j k + w₁ * bankerCondExp 1 true j k) / (w₀ + w₁)
    else
      (w₀ * bankerCondExp 0 true j k + w₁ * bankerCondExp 1 true j k) / (w₀ + w₁) <
        (w₀ * bankerCondExp 0 false j k + w₁ * bankerCondExp 1 false j k) / (w₀ + w₁) := by
  have hwsum : 0 < w₀ + w₁ := add_pos hw₀ hw₁
  have h01 : explicitD0 j k = explicitD1 j k := by
    rwa [← bestResponseMatrix_zero_eq, ← bestResponseMatrix_one_eq]
  cases hd : explicitD0 j k
  · have hlt0 := lt_of_le_of_ne (not_lt.mp
        ((bankerCondExp_false_lt_true_iff_explicitD0 j k).not.mpr
          (by rw [hd]; exact Bool.false_ne_true))) (forall_bankerCondExp_ne 0 j k)
    have hlt1 := lt_of_le_of_ne (not_lt.mp
        ((bankerCondExp_false_lt_true_iff_explicitD1 j k).not.mpr
          (by rw [← h01, hd]; exact Bool.false_ne_true))) (forall_bankerCondExp_ne 1 j k)
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact div_lt_div_of_pos_right
      (add_lt_add (mul_lt_mul_of_pos_left hlt0 hw₀) (mul_lt_mul_of_pos_left hlt1 hw₁)) hwsum
  · simp only [↓reduceIte]
    exact div_lt_div_of_pos_right (add_lt_add
      (mul_lt_mul_of_pos_left ((bankerCondExp_false_lt_true_iff_explicitD0 j k).mpr hd) hw₀)
      (mul_lt_mul_of_pos_left ((bankerCondExp_false_lt_true_iff_explicitD1 j k).mpr
        (h01.symm.trans hd)) hw₁)) hwsum

private lemma half_combo_oriented {w₀ w₁ : ℚ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    {j : Fin 8} {k : Option (Fin 10)}
    (h39 : j = 3 ∧ k = some 9 →
      w₀ * (23 / 89) + w₁ * (1 / 15) < w₀ * (228 / 1157) + w₁ * (28 / 195))
    (h41 : j = 4 ∧ k = some 1 →
      w₀ * (426 / 1157) + w₁ * (22 / 91) < w₀ * (41 / 89) + w₁ * (5 / 21))
    (h54 : j = 5 ∧ k = some 4 →
      w₀ * (-23 / 89) + w₁ * (-13 / 35) < w₀ * (-300 / 1157) + w₁ * (-164 / 455))
    (h6n : j = 6 ∧ k = none → w₀ * (-3 / 13) + w₁ * (-11 / 26) < w₀ * 0 + w₁ * (-1 / 2)) :
    if puntoBancoMatrix j k then
      (w₀ * bankerCondExp 0 false j k + w₁ * bankerCondExp 1 false j k) / (w₀ + w₁) <
        (w₀ * bankerCondExp 0 true j k + w₁ * bankerCondExp 1 true j k) / (w₀ + w₁)
    else
      (w₀ * bankerCondExp 0 true j k + w₁ * bankerCondExp 1 true j k) / (w₀ + w₁) <
        (w₀ * bankerCondExp 0 false j k + w₁ * bankerCondExp 1 false j k) / (w₀ + w₁) := by
  have hwsum : 0 < w₀ + w₁ := add_pos hw₀ hw₁
  by_cases hdiff :
      (j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨ (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)
  · rcases hdiff with h | h | h | h
    · have ht := h39 h; rcases h with ⟨rfl, rfl⟩
      rw [puntoBancoMatrix_eq_pbLocal, show pbLocal 3 (some 9) = true by decide]
      simp only [↓reduceIte, bankerCondExp_diff_eval]; exact div_lt_div_of_pos_right ht hwsum
    · have ht := h41 h; rcases h with ⟨rfl, rfl⟩
      rw [puntoBancoMatrix_eq_pbLocal, show pbLocal 4 (some 1) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte, bankerCondExp_diff_eval]
      exact div_lt_div_of_pos_right ht hwsum
    · have ht := h54 h; rcases h with ⟨rfl, rfl⟩
      rw [puntoBancoMatrix_eq_pbLocal, show pbLocal 5 (some 4) = true by decide]
      simp only [↓reduceIte, bankerCondExp_diff_eval]; exact div_lt_div_of_pos_right ht hwsum
    · have ht := h6n h; rcases h with ⟨rfl, rfl⟩
      rw [puntoBancoMatrix_eq_pbLocal, show pbLocal 6 none = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte, bankerCondExp_diff_eval]
      exact div_lt_div_of_pos_right ht hwsum
  · have hagree : bestResponseMatrix 0 j k = bestResponseMatrix 1 j k :=
      by_contra fun hne ↦ hdiff ((bestResponseMatrix_diff_iff j k).mp hne)
    rw [puntoBancoMatrix_apply, bestResponseMatrix_zero_eq]
    have h39' : ¬(j = 3 ∧ k = some 9) := fun h ↦ hdiff (Or.inl h)
    have h54' : ¬(j = 5 ∧ k = some 4) := fun h ↦ hdiff (Or.inr (Or.inr (Or.inl h)))
    simp only [h39', h54', or_self, ↓reduceIte]
    exact pos_comb_lt_of_agree hw₀ hw₁ hagree

private lemma mixedHalfCondExp_oriented (j : Fin 8) (k : Option (Fin 10)) :
    if puntoBancoMatrix j k then mixedHalfCondExp false j k < mixedHalfCondExp true j k
    else mixedHalfCondExp true j k < mixedHalfCondExp false j k := by
  cases k with
  | some kVal =>
    simpa only [mixedHalfCondExp_some] using half_combo_oriented (by norm_num : (0 : ℚ) < 89)
      (by norm_num : (0 : ℚ) < 105) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) (fun h ↦ by simp at h)
  | none =>
    simpa only [mixedHalfCondExp_none] using half_combo_oriented (by norm_num : (0 : ℚ) < 48)
      (by norm_num : (0 : ℚ) < 32) (fun h ↦ by simp at h) (fun h ↦ by simp at h)
      (fun h ↦ by simp at h) (fun _ ↦ by norm_num)

private lemma dormoyHalfCondExp_oriented (j : Fin 8) (k : Option (Fin 10)) :
    if puntoBancoMatrix j k then dormoyHalfCondExp false j k < dormoyHalfCondExp true j k
    else dormoyHalfCondExp true j k < dormoyHalfCondExp false j k := by
  have heq (v : Bool) : dormoyHalfCondExp v j k =
      (1 * bankerCondExp 0 v j k + 1 * bankerCondExp 1 v j k) / (1 + 1) := by
    rw [dormoyHalfCondExp_apply]; ring
  simpa only [heq false, heq true] using half_combo_oriented (by norm_num : (0 : ℚ) < 1)
    (by norm_num : (0 : ℚ) < 1) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

private lemma oriented_consequences {f0 f1 : ℚ} {b : Bool}
    (h : if b then f0 < f1 else f1 < f0) :
    (f0 < f1 ↔ b = true) ∧ (f1 ≠ f0) ∧ (decide (f0 < f1) = b) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨⟨fun hlt ↦ absurd (hlt.trans h) (lt_irrefl _), fun hf ↦ absurd hf Bool.false_ne_true⟩,
      h.ne, by simp [not_lt.mpr h.le]⟩
  · exact ⟨⟨fun _ ↦ rfl, fun _ ↦ h⟩, h.ne', by simp [h]⟩

/-- Characterization of `mixedHalfCondExp false < mixedHalfCondExp true` via
`puntoBancoMatrix` ($\bm{D}_{1/2}$). -/
theorem mixedHalfCondExp_false_lt_true_iff (j : Fin 8) (k : Option (Fin 10)) :
    mixedHalfCondExp false j k < mixedHalfCondExp true j k ↔ puntoBancoMatrix j k = true :=
  (oriented_consequences (mixedHalfCondExp_oriented j k)).1

/-- Strict no-ties separation for `mixedHalfCondExp` across all `88` entries. -/
theorem forall_mixedHalfCondExp_ne (j : Fin 8) (k : Option (Fin 10)) :
    mixedHalfCondExp true j k ≠ mixedHalfCondExp false j k :=
  (oriented_consequences (mixedHalfCondExp_oriented j k)).2.1

/-- `decide (mixedHalfCondExp false j k < mixedHalfCondExp true j k)` equals
`puntoBancoMatrix j k` everywhere. -/
theorem decide_mixedHalfCondExp_eq_puntoBancoMatrix (j : Fin 8) (k : Option (Fin 10)) :
    decide (mixedHalfCondExp false j k < mixedHalfCondExp true j k) = puntoBancoMatrix j k :=
  (oriented_consequences (mixedHalfCondExp_oriented j k)).2.2

/-- Characterization of Dormoy's comparison `dormoyHalfCondExp false < dormoyHalfCondExp true`
via `puntoBancoMatrix` (`main.tex:223-227`). -/
theorem dormoyHalfCondExp_false_lt_true_iff (j : Fin 8) (k : Option (Fin 10)) :
    dormoyHalfCondExp false j k < dormoyHalfCondExp true j k ↔ puntoBancoMatrix j k = true :=
  (oriented_consequences (dormoyHalfCondExp_oriented j k)).1

/-- Strict no-ties separation for `dormoyHalfCondExp` across all `88` entries. -/
theorem forall_dormoyHalfCondExp_ne (j : Fin 8) (k : Option (Fin 10)) :
    dormoyHalfCondExp true j k ≠ dormoyHalfCondExp false j k :=
  (oriented_consequences (dormoyHalfCondExp_oriented j k)).2.1

/-- Dormoy's unweighted average also reproduces `puntoBancoMatrix` at every entry
(`main.tex:223-227`). -/
theorem decide_dormoyHalfCondExp_eq_puntoBancoMatrix (j : Fin 8) (k : Option (Fin 10)) :
    decide (dormoyHalfCondExp false j k < dormoyHalfCondExp true j k) = puntoBancoMatrix j k :=
  (oriented_consequences (dormoyHalfCondExp_oriented j k)).2.2

/-- Local optimality of `puntoBancoMatrix` at every entry `(j, k)` under `mixedHalfCondExp`. -/
theorem puntoBancoMatrix_isBestResponse_local (j : Fin 8) (k : Option (Fin 10)) (b : Bool) :
    mixedHalfCondExp b j k ≤ mixedHalfCondExp (puntoBancoMatrix j k) j k ∧
      (b ≠ puntoBancoMatrix j k →
        mixedHalfCondExp b j k < mixedHalfCondExp (puntoBancoMatrix j k) j k) := by
  have h := mixedHalfCondExp_oriented j k
  cases hpb : puntoBancoMatrix j k <;> simp only [hpb, Bool.false_eq_true, ↓reduceIte] at h <;>
    cases b <;> [exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩; exact ⟨h.le, fun _ ↦ h⟩;
      exact ⟨h.le, fun _ ↦ h⟩; exact ⟨le_rfl, fun hne ↦ absurd rfl hne⟩]

/-- Pointwise strict optimality of `puntoBancoMatrix` for `mixedHalfCondExp`. -/
theorem mixedHalfCondExp_not_puntoBanco_lt (j : Fin 8) (k : Option (Fin 10)) :
    mixedHalfCondExp (!(puntoBancoMatrix j k)) j k <
      mixedHalfCondExp (puntoBancoMatrix j k) j k :=
  (puntoBancoMatrix_isBestResponse_local j k _).2 (by cases puntoBancoMatrix j k <;> decide)

/-- Positive observation weight `(bankerEntryWeight 0 j k + bankerEntryWeight 1 j k) / 2` in the
linear decomposition of `(fullGameBankerExp 0 D + fullGameBankerExp 1 D) / 2`. -/
def halfMixEntryWeight (j : Fin 8) (k : Option (Fin 10)) : ℚ :=
  (bankerEntryWeight 0 j k + bankerEntryWeight 1 j k) / 2

/-- Definitional equality for `halfMixEntryWeight`. -/
theorem halfMixEntryWeight_def (j : Fin 8) (k : Option (Fin 10)) :
    halfMixEntryWeight j k = (bankerEntryWeight 0 j k + bankerEntryWeight 1 j k) / 2 := by rfl

/-- Strict positivity of `halfMixEntryWeight` at every entry `(j, k)`. -/
theorem halfMixEntryWeight_pos (j : Fin 8) (k : Option (Fin 10)) : 0 < halfMixEntryWeight j k :=
  div_pos (add_pos (bankerEntryWeight_pos 0 j k) (bankerEntryWeight_pos 1 j k)) (by norm_num)

/-- Exact linear decomposition of Banker's expected profit against Player's `(1/2, 1/2)` mixture
as a strictly positive linear combination of `mixedHalfCondExp (D j k) j k`. -/
theorem half_fullGameBankerExp_eq_sum_mixedHalfCondExp (D : BankerStrategy) :
    (fullGameBankerExp 0 D + fullGameBankerExp 1 D) / 2 =
      ∑ j : Fin 8, ∑ k : Option (Fin 10),
        halfMixEntryWeight j k * mixedHalfCondExp (D j k) j k := by
  rw [fullGameBankerExp_eq_sum_bankerCondExp 0 D, fullGameBankerExp_eq_sum_bankerCondExp 1 D,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | some kVal =>
    rw [halfMixEntryWeight_def, mixedHalfCondExp_some, bankerEntryWeight_def,
      bankerEntryWeight_def]
    simp only [Fin.val_zero, add_zero, Fin.val_one, sum_twoCardWeight_le_four,
      sum_twoCardWeight_le_five]; ring
  | none =>
    rw [halfMixEntryWeight_def, mixedHalfCondExp_none, bankerEntryWeight_def,
      bankerEntryWeight_def]
    simp only [Fin.val_zero, add_zero, Fin.val_one, sum_twoCardWeight_five_to_seven,
      sum_twoCardWeight_six_to_seven]; ring

/-- Global maximization of Banker's expected profit against Player's `(1/2, 1/2)` mixture at
`puntoBancoMatrix`. -/
theorem puntoBancoMatrix_isMax_half_fullGameBankerExp (D : BankerStrategy) :
    (fullGameBankerExp 0 D + fullGameBankerExp 1 D) / 2 ≤
      (fullGameBankerExp 0 puntoBancoMatrix + fullGameBankerExp 1 puntoBancoMatrix) / 2 := by
  rw [half_fullGameBankerExp_eq_sum_mixedHalfCondExp,
    half_fullGameBankerExp_eq_sum_mixedHalfCondExp]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (puntoBancoMatrix_isBestResponse_local j k (D j k)).1 (halfMixEntryWeight_pos j k).le

/-- Global minimization of Player's `(1/2, 1/2)` expected profit at `puntoBancoMatrix`. -/
theorem puntoBancoMatrix_isMin_half_fullGameExp (D : BankerStrategy) :
    (fullGameExp 0 puntoBancoMatrix + fullGameExp 1 puntoBancoMatrix) / 2 ≤
      (fullGameExp 0 D + fullGameExp 1 D) / 2 := by
  have h := puntoBancoMatrix_isMax_half_fullGameBankerExp D
  simp only [fullGameBankerExp_apply] at h; linarith

/-- Strict global suboptimality of every Banker strategy `D ≠ puntoBancoMatrix` against Player's
`(1/2, 1/2)` mixed strategy. -/
theorem half_fullGameBankerExp_lt_of_ne {D : BankerStrategy} (hD : D ≠ puntoBancoMatrix) :
    (fullGameBankerExp 0 D + fullGameBankerExp 1 D) / 2 <
      (fullGameBankerExp 0 puntoBancoMatrix + fullGameBankerExp 1 puntoBancoMatrix) / 2 := by
  obtain ⟨j₀, k₀, hj₀k₀⟩ : ∃ j : Fin 8, ∃ k : Option (Fin 10), D j k ≠ puntoBancoMatrix j k := by
    by_contra hall; push Not at hall; exact hD (funext fun j ↦ funext fun k ↦ hall j k)
  rw [half_fullGameBankerExp_eq_sum_mixedHalfCondExp,
    half_fullGameBankerExp_eq_sum_mixedHalfCondExp]
  refine Finset.sum_lt_sum (fun j _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (puntoBancoMatrix_isBestResponse_local j k (D j k)).1 (halfMixEntryWeight_pos j k).le)
    ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left
      (puntoBancoMatrix_isBestResponse_local j₀ k (D j₀ k)).1 (halfMixEntryWeight_pos j₀ k).le)
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left
        ((puntoBancoMatrix_isBestResponse_local j₀ k₀ (D j₀ k₀)).2 hj₀k₀)
        (halfMixEntryWeight_pos j₀ k₀)⟩⟩

/-- Unique-maximizer characterization for Banker against Player's `(1/2, 1/2)` mixed strategy. -/
theorem half_fullGameBankerExp_eq_puntoBanco_iff (D : BankerStrategy) :
    (fullGameBankerExp 0 D + fullGameBankerExp 1 D) / 2 =
      (fullGameBankerExp 0 puntoBancoMatrix + fullGameBankerExp 1 puntoBancoMatrix) / 2 ↔
      D = puntoBancoMatrix :=
  ⟨fun heq ↦ by_contra fun hne ↦ (half_fullGameBankerExp_lt_of_ne hne).ne heq,
    fun heq ↦ by subst heq; rfl⟩

/-- Unique-minimizer characterization for Player's `(1/2, 1/2)` full-coup expectation. -/
theorem half_fullGameExp_eq_puntoBanco_iff (D : BankerStrategy) :
    (fullGameExp 0 D + fullGameExp 1 D) / 2 =
      (fullGameExp 0 puntoBancoMatrix + fullGameExp 1 puntoBancoMatrix) / 2 ↔
      D = puntoBancoMatrix := by
  have h := half_fullGameBankerExp_eq_puntoBanco_iff D
  simp only [fullGameBankerExp_apply] at h
  exact ⟨fun heq ↦ h.mp (by linarith), fun heq ↦ by subst heq; rfl⟩

private lemma zeroSum_barycenter_eval (D D' : BankerStrategy) :
    GameTheory.zeroSumPayoff (fun D0 (p : Convexity.StdSimplex ℝ (Fin 2)) ↦
        ∑ u : Fin 2, p.weights u * (fullGameExp u D0 : ℝ))
      0 (Function.update (GameTheory.twoPlayerProfile D Convexity.StdSimplex.barycenter) 0 D') =
      -(((fullGameExp 0 D' + fullGameExp 1 D') / 2 : ℚ) : ℝ) := by
  let d : GameTheory.twoPlayerSpace BankerStrategy (Convexity.StdSimplex ℝ (Fin 2)) 0 := D'
  change GameTheory.zeroSumPayoff _ 0
      (Function.update (GameTheory.twoPlayerProfile D Convexity.StdSimplex.barycenter) 0 d) = _
  rw [GameTheory.zeroSumPayoff_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), GameTheory.twoPlayerProfile_one,
    Fin.sum_univ_two, Convexity.StdSimplex.weights_barycenter_apply,
    Convexity.StdSimplex.weights_barycenter_apply]
  push_cast; norm_num; ring

/-- Best-response optimality of `puntoBancoMatrix` expressed via `GameTheory.IsBestResponse`
against Player's `(1/2, 1/2)` mixed strategy (`Convexity.StdSimplex.barycenter`). -/
theorem puntoBancoMatrix_isBestResponse_barycenter (D : BankerStrategy) :
    GameTheory.IsBestResponse
      (GameTheory.zeroSumPayoff (fun D' (p : Convexity.StdSimplex ℝ (Fin 2)) ↦
        ∑ u : Fin 2, p.weights u * (fullGameExp u D' : ℝ)))
      0 (GameTheory.twoPlayerProfile D Convexity.StdSimplex.barycenter) puntoBancoMatrix := by
  refine GameTheory.isBestResponse_iff.mpr fun z ↦ ?_
  change GameTheory.zeroSumPayoff _ 0 (Function.update _ 0 z) ≤
    GameTheory.zeroSumPayoff _ 0 (Function.update _ 0 puntoBancoMatrix)
  rw [zeroSum_barycenter_eval D z, zeroSum_barycenter_eval D puntoBancoMatrix, neg_le_neg_iff]
  exact_mod_cast puntoBancoMatrix_isMin_half_fullGameExp z

/-- Uniqueness characterization of Banker's best response in `GameTheory.zeroSumPayoff` against
Player's `(1/2, 1/2)` mixed strategy: `D'` is optimal iff `D' = puntoBancoMatrix`. -/
theorem isBestResponse_barycenter_iff_puntoBancoMatrix (D D' : BankerStrategy) :
    GameTheory.IsBestResponse
      (GameTheory.zeroSumPayoff (fun D0 (p : Convexity.StdSimplex ℝ (Fin 2)) ↦
        ∑ u : Fin 2, p.weights u * (fullGameExp u D0 : ℝ)))
      0 (GameTheory.twoPlayerProfile D Convexity.StdSimplex.barycenter) D' ↔
      D' = puntoBancoMatrix := by
  refine ⟨fun hbr ↦ ?_, fun h ↦ h ▸ puntoBancoMatrix_isBestResponse_barycenter D⟩
  have hle := (GameTheory.isBestResponse_iff.mp hbr) puntoBancoMatrix
  change GameTheory.zeroSumPayoff _ 0 (Function.update _ 0 puntoBancoMatrix) ≤
    GameTheory.zeroSumPayoff _ 0 (Function.update _ 0 D') at hle
  rw [zeroSum_barycenter_eval D puntoBancoMatrix, zeroSum_barycenter_eval D D',
    neg_le_neg_iff] at hle
  exact (half_fullGameExp_eq_puntoBanco_iff D').mp
    (le_antisymm (by exact_mod_cast hle) (puntoBancoMatrix_isMin_half_fullGameExp D'))

end Papers.arxiv_2107_00198
