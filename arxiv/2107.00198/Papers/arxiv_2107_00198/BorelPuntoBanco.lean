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

public import Papers.arxiv_2107_00198.BorelMixture
public import Papers.arxiv_2107_00198.BertrandExact

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conditional Payoffs under $\bm{D}_{1/2}$ and Badoureau's Averaging Error

This module formalizes the Section 4 (``) conditional payoff calculations under
Banker's best-response strategy $\bm{D}_{1/2}$ (`puntoBancoMatrix`) and the refutation of
Badoureau's naive averaging in Stewart N. Ethier, *Bertrand's analysis of baccarat*
(`arXiv:2107.00198v6`), building on `Papers.arxiv_2107_00198.BorelMixture` and
`Papers.arxiv_2107_00198.BertrandExact`:

- **Conditional payoffs under $\bm{D}_{1/2}$**: exact win probabilities, tie probabilities, and
  expected profits $W_{0, 1/2} = 792/1781$, $T_{0, 1/2} = 153/1781$, $E_{0, 1/2} = -44/1781$ and
  $W_{1, 1/2} = 10240/23153$, $T_{1, 1/2} = 2960/23153$, $E_{1, 1/2} = 287/23153$, together with
  their 6-decimal approximations.
- **Badoureau's averaging error**: exact evaluations of Badoureau's unweighted standing average
  $(E_{0,0} + E_{0,1})/2 = 44/1781$ and drawing averages $(E_{1,0} + E_{1,1})/2 = 327/23153$
  (corrected) and $(E_{1,0} + 223/23153)/2 = 351/23153$ (erroneous), their 6-decimal bounds,
  separation from $E_{0, 1/2}$ and $E_{1, 1/2}$, and the preference reversal showing that both
  naive averages reverse the true inequality $E_{0, 1/2} < 0 < E_{1, 1/2}$.

## Main declarations

- `Papers.arxiv_2107_00198.condWin_zero_puntoBanco`,
  `Papers.arxiv_2107_00198.condTie_zero_puntoBanco`,
  `Papers.arxiv_2107_00198.condExp_zero_puntoBanco`: exact standing-at-5 probabilities and
  expected profit under $\bm{D}_{1/2}$.
- `Papers.arxiv_2107_00198.condWin_one_puntoBanco`,
  `Papers.arxiv_2107_00198.condTie_one_puntoBanco`,
  `Papers.arxiv_2107_00198.condExp_one_puntoBanco`,
  `Papers.arxiv_2107_00198.puntoBanco_condExp_approx`: exact drawing-at-5 probabilities,
  expected profit, and 6-decimal bounds under $\bm{D}_{1/2}$.
- `Papers.arxiv_2107_00198.condExp_zero_dZero`,
  `Papers.arxiv_2107_00198.condExp_zero_dOne`,
  `Papers.arxiv_2107_00198.condExp_one_dZero`,
  `Papers.arxiv_2107_00198.condExp_one_dOne`: conditional expectations $E_{u, v}$ restated for
  $(u, v) \in \{0, 1\}^2$.
- `Papers.arxiv_2107_00198.badoureau_avg_zero_eq`,
  `Papers.arxiv_2107_00198.badoureau_avg_one_corrected_eq`,
  `Papers.arxiv_2107_00198.badoureau_avg_one_erroneous_eq`,
  `Papers.arxiv_2107_00198.badoureau_avg_approx`,
  `Papers.arxiv_2107_00198.badoureau_avg_ne_puntoBanco`,
  `Papers.arxiv_2107_00198.badoureau_avg_reversal`: Badoureau's averaging computations,
  separation from $E_{u, 1/2}$, and strategic preference reversal.

## Source correspondence

- Section 4 (`main.tex:237-253`): Badoureau's naive averages $(E_{0,0}+E_{0,1})/2$ and
  $(E_{1,0}+E_{1,1})/2$, exact conditional payoffs $E_{0, 1/2}$ and $E_{1, 1/2}$ under
  $\bm{D}_{1/2}$, and the conclusion against Badoureau's near-indifference claim.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Conditional payoffs under $\bm{D}_{1/2}$ and Badoureau's averaging error -/

private def entryDrawMinusStandPB (f : ℤ → ℚ) (j : Fin 8) (k : Fin 10) : ℚ :=
  twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
    ((∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l) -
      f (modTen (5 + k.val) - (j.val : ℤ)))

private lemma playerFivePayoff_one_puntoBanco_sub (f : ℤ → ℚ) :
    playerFivePayoff 1 puntoBancoMatrix f - playerFivePayoff 1 (bestResponseMatrix 0) f =
      (entryDrawMinusStandPB f 3 9 + entryDrawMinusStandPB f 5 4) / nonNaturalWeight := by
  rw [playerFivePayoff_one_eval, playerFivePayoff_one_eval, ← sub_div]
  refine congrArg (· / nonNaturalWeight) ?_
  rw [← Finset.sum_sub_distrib]
  have hcol (j : Fin 8) (k : Fin 10) :
      twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
        (if puntoBancoMatrix j (some k) then
          ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
        else f (modTen (5 + k.val) - (j.val : ℤ))) -
      twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
        (if bestResponseMatrix 0 j (some k) then
          ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
        else f (modTen (5 + k.val) - (j.val : ℤ))) =
      if (j = 3 ∧ k = 9) ∨ (j = 5 ∧ k = 4) then entryDrawMinusStandPB f j k else 0 := by
    by_cases h : (j = 3 ∧ k = 9) ∨ (j = 5 ∧ k = 4)
    · have h' : (j = 3 ∧ some k = some 9) ∨ (j = 5 ∧ some k = some 4) := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hv := puntoBancoMatrix_diff_bestResponse_zero_values h'
      simp only [h, hv.1, hv.2, ↓reduceIte, Bool.false_eq_true, entryDrawMinusStandPB]; ring
    · have hne : puntoBancoMatrix j (some k) = bestResponseMatrix 0 j (some k) := by
        by_contra hc
        have h' := (puntoBancoMatrix_diff_bestResponse_zero_iff j (some k)).mp hc
        exact h (by rcases h' with ⟨rfl, hk⟩ | ⟨rfl, hk⟩ <;> simp [Option.some.inj hk])
      simp only [h, hne, ↓reduceIte, sub_self]
  have hrow (j : Fin 8) :
      twoCardWeight ⟨j.val, by omega⟩ * (∑ k : Fin 10, cardWeight k *
        (if puntoBancoMatrix j (some k) then
          ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
        else f (modTen (5 + k.val) - (j.val : ℤ)))) -
      twoCardWeight ⟨j.val, by omega⟩ * (∑ k : Fin 10, cardWeight k *
        (if bestResponseMatrix 0 j (some k) then
          ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
        else f (modTen (5 + k.val) - (j.val : ℤ)))) =
      if j = 3 then entryDrawMinusStandPB f 3 9
      else if j = 5 then entryDrawMinusStandPB f 5 4 else 0 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsum : (∑ k : Fin 10, twoCardWeight ⟨j.val, by omega⟩ * (cardWeight k *
        (if puntoBancoMatrix j (some k) then
          ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
        else f (modTen (5 + k.val) - (j.val : ℤ))) - cardWeight k *
        (if bestResponseMatrix 0 j (some k) then
          ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
        else f (modTen (5 + k.val) - (j.val : ℤ))))) =
        ∑ k : Fin 10,
          if (j = 3 ∧ k = 9) ∨ (j = 5 ∧ k = 4) then entryDrawMinusStandPB f j k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact hcol j k
    rw [hsum]; fin_cases j <;> simp [Finset.sum_ite_eq']
  simp_rw [hrow, Fin.sum_univ_eight]; simp

/-- Exact win probability $W_{0, 1/2} = 792/1781$ under $\bm{D}_{1/2}$. -/
theorem condWin_zero_puntoBanco : condWin 0 puntoBancoMatrix = 792 / 1781 := by
  rw [condWin_zero_congr puntoBancoMatrix_none, condWin_zero_bestResponse_zero]

/-- Exact tie probability $T_{0, 1/2} = 153/1781$ under $\bm{D}_{1/2}$. -/
theorem condTie_zero_puntoBanco : condTie 0 puntoBancoMatrix = 153 / 1781 := by
  rw [condTie_zero_congr puntoBancoMatrix_none, condTie_zero_bestResponse_zero]

/-- Exact expected profit $E_{0, 1/2} = -44/1781$ when Player stands at `5` against
$\bm{D}_{1/2}$ (`main.tex:249`). -/
theorem condExp_zero_puntoBanco : condExp 0 puntoBancoMatrix = -44 / 1781 := by
  rw [condExp_zero_congr puntoBancoMatrix_none, condExp_zero_bestResponse_zero]

/-- Exact win probability $W_{1, 1/2} = 10240/23153$ under $\bm{D}_{1/2}$. -/
theorem condWin_one_puntoBanco : condWin 1 puntoBancoMatrix = 10240 / 23153 := by
  have hsub := playerFivePayoff_one_puntoBanco_sub winInd
  rw [← condWin_def 1 puntoBancoMatrix, ← condWin_def 1 (bestResponseMatrix 0)] at hsub
  rw [condWin_one_bestResponse_zero] at hsub
  simp only [entryDrawMinusStandPB, sum_univ_ten, twoCardWeight_apply, cardWeight_apply,
    modTen_apply, winInd_apply, nonNaturalWeight_eq] at hsub
  norm_num at hsub; linarith

/-- Exact tie probability $T_{1, 1/2} = 2960/23153$ under $\bm{D}_{1/2}$. -/
theorem condTie_one_puntoBanco : condTie 1 puntoBancoMatrix = 2960 / 23153 := by
  have hsub := playerFivePayoff_one_puntoBanco_sub tieInd
  rw [← condTie_def 1 puntoBancoMatrix, ← condTie_def 1 (bestResponseMatrix 0)] at hsub
  rw [condTie_one_bestResponse_zero] at hsub
  simp only [entryDrawMinusStandPB, sum_univ_ten, twoCardWeight_apply, cardWeight_apply,
    modTen_apply, tieInd_apply, nonNaturalWeight_eq] at hsub
  norm_num at hsub; linarith

/-- Exact expected profit $E_{1, 1/2} = 287/23153$ when Player draws at `5` against
$\bm{D}_{1/2}$ (`main.tex:249`). -/
theorem condExp_one_puntoBanco : condExp 1 puntoBancoMatrix = 287 / 23153 := by
  rw [(condExp_eq_win_sub_loss 1 puntoBancoMatrix).2, condWin_one_puntoBanco,
    condTie_one_puntoBanco]; norm_num

/-- Six-decimal bounds for $E_{0,1/2} \approx -0.024705$ and $E_{1,1/2} \approx 0.012396$
(`main.tex:249`). -/
theorem puntoBanco_condExp_approx :
    |condExp 0 puntoBancoMatrix - (-24705 / 1000000)| < 1 / 2000000 ∧
      |condExp 1 puntoBancoMatrix - 12396 / 1000000| < 1 / 2000000 := by
  rw [condExp_zero_puntoBanco, condExp_one_puntoBanco]; norm_num

/-- Exact conditional expectation $E_{0,0} = -44/1781$ for `(0, bestResponseMatrix 0)`. -/
theorem condExp_zero_dZero : condExp 0 (bestResponseMatrix 0) = -44 / 1781 :=
  condExp_zero_bestResponse_zero

/-- Exact conditional expectation $E_{0,1} = 132/1781$ for `(0, bestResponseMatrix 1)`. -/
theorem condExp_zero_dOne : condExp 0 (bestResponseMatrix 1) = 132 / 1781 :=
  condExp_zero_bestResponse_one

/-- Exact conditional expectation $E_{1,0} = 479/23153$ for `(1, bestResponseMatrix 0)`. -/
theorem condExp_one_dZero : condExp 1 (bestResponseMatrix 0) = 479 / 23153 :=
  condExp_one_bestResponse_zero

/-- Exact conditional expectation $E_{1,1} = 175/23153$ for `(1, bestResponseMatrix 1)`. -/
theorem condExp_one_dOne : condExp 1 (bestResponseMatrix 1) = 175 / 23153 :=
  condExp_one_bestResponse_one

/-- Badoureau's naive standing average `(E_{0,0} + E_{0,1}) / 2 = 44 / 1781` (`main.tex:239`). -/
theorem badoureau_avg_zero_eq :
    (condExp 0 (bestResponseMatrix 0) + condExp 0 (bestResponseMatrix 1)) / 2 = 44 / 1781 := by
  rw [condExp_zero_dZero, condExp_zero_dOne]; norm_num

/-- Corrected naive drawing average `(E_{1,0} + E_{1,1}) / 2 = 327 / 23153` (`main.tex:241`). -/
theorem badoureau_avg_one_corrected_eq :
    (condExp 1 (bestResponseMatrix 0) + condExp 1 (bestResponseMatrix 1)) / 2 = 327 / 23153 := by
  rw [condExp_one_dZero, condExp_one_dOne]; norm_num

/-- Badoureau's uncorrected naive drawing average `(E_{1,0} + 223/23153) / 2 = 351 / 23153`
(`main.tex:239`). -/
theorem badoureau_avg_one_erroneous_eq :
    (condExp 1 (bestResponseMatrix 0) + (223 / 23153 : ℚ)) / 2 = 351 / 23153 := by
  rw [condExp_one_dZero]; norm_num

/-- Six-decimal approximations of Badoureau's naive averages (`main.tex:239-241`). -/
theorem badoureau_avg_approx :
    |(44 / 1781 : ℚ) - 24705 / 1000000| < 1 / 2000000 ∧
      |(351 / 23153 : ℚ) - 15160 / 1000000| < 1 / 2000000 ∧
      |(327 / 23153 : ℚ) - 14123 / 1000000| < 1 / 2000000 := by norm_num

/-- Separation between Badoureau's naive averages and the exact expectations $E_{0, 1/2}$ and
$E_{1, 1/2}$ (`main.tex:237-253`). -/
theorem badoureau_avg_ne_puntoBanco :
    condExp 0 puntoBancoMatrix < 0 ∧ 0 < condExp 1 puntoBancoMatrix ∧
      condExp 0 puntoBancoMatrix <
        (condExp 0 (bestResponseMatrix 0) + condExp 0 (bestResponseMatrix 1)) / 2 ∧
      condExp 1 puntoBancoMatrix <
        (condExp 1 (bestResponseMatrix 0) + condExp 1 (bestResponseMatrix 1)) / 2 ∧
      (condExp 1 (bestResponseMatrix 0) + condExp 1 (bestResponseMatrix 1)) / 2 <
        (condExp 1 (bestResponseMatrix 0) + (223 / 23153 : ℚ)) / 2 := by
  rw [condExp_zero_puntoBanco, condExp_one_puntoBanco, badoureau_avg_zero_eq,
    badoureau_avg_one_corrected_eq, badoureau_avg_one_erroneous_eq]; norm_num

/-- Preference reversal from Badoureau's naive averaging (`main.tex:239-253`): whereas under
$\bm{D}_{1/2}$ drawing strictly dominates standing ($E_{0,1/2} < 0 < E_{1,1/2}$), both the
corrected and uncorrected naive drawing averages are strictly smaller than the naive standing
average $(E_{0,0} + E_{0,1})/2$. -/
theorem badoureau_avg_reversal :
    (condExp 1 (bestResponseMatrix 0) + condExp 1 (bestResponseMatrix 1)) / 2 <
        (condExp 0 (bestResponseMatrix 0) + condExp 0 (bestResponseMatrix 1)) / 2 ∧
      (condExp 1 (bestResponseMatrix 0) + (223 / 23153 : ℚ)) / 2 <
        (condExp 0 (bestResponseMatrix 0) + condExp 0 (bestResponseMatrix 1)) / 2 := by
  rw [badoureau_avg_one_corrected_eq, badoureau_avg_one_erroneous_eq, badoureau_avg_zero_eq]
  norm_num

end Papers.arxiv_2107_00198
