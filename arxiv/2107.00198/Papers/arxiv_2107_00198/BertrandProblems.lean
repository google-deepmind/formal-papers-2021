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
# Solutions to Bertrand's Four Problems and Historical Comparison

Building on the exact rational solutions `(5a)`--`(5d)`, 6-decimal approximations `(6a)`--`(6d)`,
and `badoureauFrom`/`badoureauD1` definitions imported from `BertrandExact`, this module formalizes
the Section 3 (``) strategic comparisons and historical calculations of
Stewart N. Ethier, *Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`):

- Strategic conclusions comparing $E_{0,0}, E_{1,1}, E_{1,0}, E_{0,1}$.
- Badoureau's exact fractions `(7a)`--`(7d)` using `badoureauStrategy` and `badoureauD1`.
- Dormoy's `(5, 4)` conditional expectations (`-299/1157` vs `-300/1157`), `(6, 6)` calculation
  (`-16/105` vs `-29/195`, gap `1/273`), and rounded expectations.
- Bertrand's 6-decimal tables `(8a)`--`(8d)`, matching `(5a)`--`(5c)` and `(7d)` while differing
  from `(5d)`.

## Source correspondence

- Section 3 (`main.tex:162-219`): Dormoy (1872), Badoureau (1881) `(7a)`--`(7d)`, Bertrand (1888)
  Equations `(8a)`--`(8d)`, and strategic comparisons, using the Section 2 solutions imported
  from `BertrandExact`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

private def entryDrawMinusStand (f : ℤ → ℚ) (j : Fin 8) (k : Fin 10) : ℚ :=
  twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
    ((∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l) -
      f (modTen (5 + k.val) - (j.val : ℤ)))

private theorem playerFivePayoff_one_badoureauD1_sub (f : ℤ → ℚ) :
    playerFivePayoff 1 badoureauD1 f -
      playerFivePayoff 1 (bestResponseMatrix 1) f =
      (-entryDrawMinusStand f 4 1 + entryDrawMinusStand f 4 9 - entryDrawMinusStand f 6 6) /
        nonNaturalWeight := by
  rw [playerFivePayoff_one_sub_eq]
  refine congrArg (· / nonNaturalWeight) ?_
  have hrow0 :
      ∀ j : Fin 8, j ≠ 4 → j ≠ 6 →
        (∑ k : Fin 10,
          if badoureauD1 j (some k) = bestResponseMatrix 1 j (some k) then 0
          else
            twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
              ((if badoureauD1 j (some k) then
                  ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
                else f (modTen (5 + k.val) - (j.val : ℤ))) -
               (if bestResponseMatrix 1 j (some k) then
                  ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
                else f (modTen (5 + k.val) - (j.val : ℤ))))) = 0 := by
    intro j hj4 hj6
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have heq : badoureauD1 j (some k) = bestResponseMatrix 1 j (some k) := by
      by_contra hne
      have hdiff := (badoureauD1_diff_iff j (some k)).mp hne
      rcases hdiff with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hj4 rfl
      · exact hj4 rfl
      · exact hj6 rfl
    exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
  have hrow6 :
      (∑ k : Fin 10,
        if badoureauD1 6 (some k) = bestResponseMatrix 1 6 (some k) then 0
        else
          twoCardWeight ⟨6, by omega⟩ * cardWeight k *
            ((if badoureauD1 6 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (6 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (6 : ℤ))) -
             (if bestResponseMatrix 1 6 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (6 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (6 : ℤ))))) = -entryDrawMinusStand f 6 6 := by
    rw [Finset.sum_eq_single 6]
    · have h166 : bestResponseMatrix 1 6 (some 6) = true := by
        rw [bestResponseMatrix_one_eq, explicitD1_some]
        decide
      have hb66 : badoureauD1 6 (some 6) = false := by
        rw [badoureauD1_apply, badoureauFrom_apply, h166]
        simp
      rw [hb66, h166]
      simp [entryDrawMinusStand]
      ring
    · intro k _ hk
      have heq : badoureauD1 6 (some k) = bestResponseMatrix 1 6 (some k) := by
        by_contra hne
        have hdiff := (badoureauD1_diff_iff 6 (some k)).mp hne
        rcases hdiff with ⟨h64, _⟩ | ⟨h64, _⟩ | ⟨_, hk6⟩
        · exact absurd h64 (by decide)
        · exact absurd h64 (by decide)
        · exact hk (Option.some.inj hk6)
      exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
    · simp
  have hrow4 :
      (∑ k : Fin 10,
        if badoureauD1 4 (some k) = bestResponseMatrix 1 4 (some k) then 0
        else
          twoCardWeight ⟨4, by omega⟩ * cardWeight k *
            ((if badoureauD1 4 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (4 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (4 : ℤ))) -
             (if bestResponseMatrix 1 4 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (4 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (4 : ℤ))))) =
        -entryDrawMinusStand f 4 1 + entryDrawMinusStand f 4 9 := by
    have hk_other : ∀ k : Fin 10, k ≠ 1 → k ≠ 9 →
        (if badoureauD1 4 (some k) = bestResponseMatrix 1 4 (some k) then (0 : ℚ)
        else
          twoCardWeight ⟨4, by omega⟩ * cardWeight k *
            ((if badoureauD1 4 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (4 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (4 : ℤ))) -
             (if bestResponseMatrix 1 4 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (4 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (4 : ℤ))))) = 0 := by
      intro k hk1 hk9
      have heq : badoureauD1 4 (some k) = bestResponseMatrix 1 4 (some k) := by
        by_contra hne
        have hdiff := (badoureauD1_diff_iff 4 (some k)).mp hne
        rcases hdiff with ⟨_, hk1'⟩ | ⟨_, hk9'⟩ | ⟨h46, _⟩
        · exact hk1 (Option.some.inj hk1')
        · exact hk9 (Option.some.inj hk9')
        · exact absurd h46 (by decide)
      exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
    have h141 : bestResponseMatrix 1 4 (some 1) = true := by
      rw [bestResponseMatrix_one_eq, explicitD1_some]
      decide
    have hb41 : badoureauD1 4 (some 1) = false := by
      rw [badoureauD1_apply, badoureauFrom_apply, h141]
      simp
    have h149 : bestResponseMatrix 1 4 (some 9) = false := by
      rw [bestResponseMatrix_one_eq, explicitD1_some]
      decide
    have hb49 : badoureauD1 4 (some 9) = true := by
      rw [badoureauD1_apply, badoureauFrom_apply, h149]
      simp
    rw [sum_univ_ten]
    rw [hk_other 0 (by decide) (by decide), hk_other 2 (by decide) (by decide),
        hk_other 3 (by decide) (by decide), hk_other 4 (by decide) (by decide),
        hk_other 5 (by decide) (by decide), hk_other 6 (by decide) (by decide),
        hk_other 7 (by decide) (by decide), hk_other 8 (by decide) (by decide)]
    rw [hb41, h141, hb49, h149]
    simp [entryDrawMinusStand]
    ring
  trans ∑ j : Fin 8,
      if j = 4 then -entryDrawMinusStand f 4 1 + entryDrawMinusStand f 4 9
      else if j = 6 then -entryDrawMinusStand f 6 6
      else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j
    · exact hrow0 0 (by decide) (by decide)
    · exact hrow0 1 (by decide) (by decide)
    · exact hrow0 2 (by decide) (by decide)
    · exact hrow0 3 (by decide) (by decide)
    · exact hrow4
    · exact hrow0 5 (by decide) (by decide)
    · exact hrow6
    · exact hrow0 7 (by decide) (by decide)
  · simp [Fin.sum_univ_eight]
    ring

/-! ### Strategic comparison conclusions (`main.tex:207-217`) -/

/-- Strict ordering $E_{0,0} < 0 < E_{1,1} < E_{1,0} < E_{0,1}$ of Player's four conditional
expected profits when holding a two-card total of `5`. -/
theorem bertrand_expectations_strict_chain :
    condExp 0 (bestResponseMatrix 0) < 0 ∧
      0 < condExp 1 (bestResponseMatrix 1) ∧
      condExp 1 (bestResponseMatrix 1) < condExp 1 (bestResponseMatrix 0) ∧
      condExp 1 (bestResponseMatrix 0) < condExp 0 (bestResponseMatrix 1) := by
  rw [condExp_zero_bestResponse_zero, condExp_one_bestResponse_one,
    condExp_one_bestResponse_zero, condExp_zero_bestResponse_one]
  norm_num

/-- Bertrand's and Badoureau's non-deceptive conclusion (`main.tex:208, 214`): when Player
declares his strategy openly, drawing at 5 (`E_{1,1} = 175/23153 > 0`) strictly outperforms
standing at 5 (`E_{0,0} = -44/1781 < 0`). -/
theorem frank_declaration_draw_better :
    condExp 0 (bestResponseMatrix 0) < 0 ∧
      0 < condExp 1 (bestResponseMatrix 1) ∧
      condExp 0 (bestResponseMatrix 0) < condExp 1 (bestResponseMatrix 1) := by
  rw [condExp_zero_bestResponse_zero, condExp_one_bestResponse_one]
  norm_num

/-- Bertrand's and Badoureau's deceptive conclusion (`main.tex:210, 216`): standing at 5 while
Banker assumes Player draws (`E_{0,1} = 132/1781`) strictly outperforms every other scenario
(`E_{0,0}`, `E_{1,1}`, `E_{1,0}`). -/
theorem deception_stand_optimal :
    condExp 0 (bestResponseMatrix 0) < condExp 0 (bestResponseMatrix 1) ∧
      condExp 1 (bestResponseMatrix 1) < condExp 0 (bestResponseMatrix 1) ∧
      condExp 1 (bestResponseMatrix 0) < condExp 0 (bestResponseMatrix 1) := by
  rw [condExp_zero_bestResponse_zero, condExp_zero_bestResponse_one,
    condExp_one_bestResponse_one, condExp_one_bestResponse_zero]
  norm_num

/-! ### Badoureau's (1881) exact results `(7a)`--`(7d)` -/

/-- Badoureau's `(7a)` and `(7c)` fractions using `badoureauStrategy` (which agrees with
`bestResponseMatrix 0`) match `(5a)` and `(5c)` exactly (`main.tex:186, 188`). -/
theorem badoureau_seven_ac_exact :
    (condWin 0 badoureauStrategy = 792 / 1781 ∧
        condTie 0 badoureauStrategy = 153 / 1781 ∧
        condLoss 0 badoureauStrategy = 836 / 1781 ∧
        condExp 0 badoureauStrategy = -44 / 1781 ∧
        badoureauChances 0 badoureauStrategy = 1737 / 3562) ∧
      (condWin 1 badoureauStrategy = 10352 / 23153 ∧
        condTie 1 badoureauStrategy = 2928 / 23153 ∧
        condLoss 1 badoureauStrategy = 9873 / 23153 ∧
        condExp 1 badoureauStrategy = 479 / 23153 ∧
        badoureauChances 1 badoureauStrategy = 11816 / 23153) := by
  rw [badoureauStrategy_eq_bestResponseMatrix_zero]
  exact ⟨⟨condWin_zero_bestResponse_zero, condTie_zero_bestResponse_zero,
      condLoss_zero_bestResponse_zero, condExp_zero_bestResponse_zero,
      badoureauChances_zero_bestResponse_zero⟩,
    ⟨condWin_one_bestResponse_zero, condTie_one_bestResponse_zero,
      condLoss_one_bestResponse_zero, condExp_one_bestResponse_zero,
      badoureauChances_one_bestResponse_zero⟩⟩

/-- Badoureau's `(7b)` win probability $W_{0,1} = 872/1781$ agrees with the true `(5b)`. -/
theorem condWin_zero_badoureauD1 : condWin 0 badoureauD1 = 872 / 1781 := by
  rw [condWin_zero_congr badoureauD1_none]
  exact condWin_zero_bestResponse_one

/-- Badoureau's `(7b)` tie probability $T_{0,1} = 169/1781$ agrees with the true `(5b)`. -/
theorem condTie_zero_badoureauD1 : condTie 0 badoureauD1 = 169 / 1781 := by
  rw [condTie_zero_congr badoureauD1_none]
  exact condTie_zero_bestResponse_one

/-- Badoureau's `(7b)` loss probability $L_{0,1} = 740/1781$ agrees with the true `(5b)`. -/
theorem condLoss_zero_badoureauD1 : condLoss 0 badoureauD1 = 740 / 1781 := by
  rw [condLoss_eq_one_sub_win_sub_tie, condWin_zero_badoureauD1, condTie_zero_badoureauD1]
  norm_num

/-- Badoureau's `(7b)` expected profit $E_{0,1} = 132/1781$ agrees with the true `(5b)`. -/
theorem condExp_zero_badoureauD1 : condExp 0 badoureauD1 = 132 / 1781 := by
  rw [(condExp_eq_win_sub_loss 0 badoureauD1).2, condWin_zero_badoureauD1,
    condTie_zero_badoureauD1]
  norm_num

/-- Badoureau's `(7b)` chances $C_{0,1} = 1913/3562$ agree with the true `(5b)`. -/
theorem badoureauChances_zero_badoureauD1 : badoureauChances 0 badoureauD1 = 1913 / 3562 := by
  rw [badoureauChances_def, condWin_zero_badoureauD1, condTie_zero_badoureauD1]
  norm_num

/-- Badoureau's `(7d)` win probability $W_{1,1}^{\mathrm{Ba}} = 10288/23153$ obtained by flipping
`(4, 1)`, `(4, 9)`, and `(6, 6)` in `bestResponseMatrix 1` (`main.tex:189, 202`). -/
theorem condWin_one_badoureauD1 : condWin 1 badoureauD1 = 10288 / 23153 := by
  have hsub := playerFivePayoff_one_badoureauD1_sub winInd
  rw [← condWin_def 1 badoureauD1, ← condWin_def 1 (bestResponseMatrix 1)] at hsub
  rw [condWin_one_bestResponse_one] at hsub
  simp only [entryDrawMinusStand, sum_univ_ten, twoCardWeight_apply, cardWeight_apply,
    modTen_apply, winInd_apply, nonNaturalWeight_eq] at hsub
  norm_num at hsub
  linarith

/-- Badoureau's `(7d)` tie probability $T_{1,1}^{\mathrm{Ba}} = 2800/23153$ (`main.tex:189, 202`).
-/
theorem condTie_one_badoureauD1 : condTie 1 badoureauD1 = 2800 / 23153 := by
  have hsub := playerFivePayoff_one_badoureauD1_sub tieInd
  rw [← condTie_def 1 badoureauD1, ← condTie_def 1 (bestResponseMatrix 1)] at hsub
  rw [condTie_one_bestResponse_one] at hsub
  simp only [entryDrawMinusStand, sum_univ_ten, twoCardWeight_apply, cardWeight_apply,
    modTen_apply, tieInd_apply, nonNaturalWeight_eq] at hsub
  norm_num at hsub
  linarith

/-- Badoureau's `(7d)` loss probability $L_{1,1}^{\mathrm{Ba}} = 10065/23153$. -/
theorem condLoss_one_badoureauD1 : condLoss 1 badoureauD1 = 10065 / 23153 := by
  rw [condLoss_eq_one_sub_win_sub_tie, condWin_one_badoureauD1, condTie_one_badoureauD1]
  norm_num

/-- Badoureau's `(7d)` expected profit $E_{1,1}^{\mathrm{Ba}} = 223/23153$ (`main.tex:189, 202`).
-/
theorem condExp_one_badoureauD1 : condExp 1 badoureauD1 = 223 / 23153 := by
  rw [(condExp_eq_win_sub_loss 1 badoureauD1).2, condWin_one_badoureauD1, condTie_one_badoureauD1]
  norm_num

/-- Badoureau's `(7d)` chances $C_{1,1}^{\mathrm{Ba}} = 11688/23153$. -/
theorem badoureauChances_one_badoureauD1 : badoureauChances 1 badoureauD1 = 11688 / 23153 := by
  rw [badoureauChances_def, condWin_one_badoureauD1, condTie_one_badoureauD1]
  norm_num

/-! ### Section 3: Dormoy (1872) and Bertrand (1888) numerical comparisons -/

/-- Dormoy's `(5, 4)` calculation when Player is *non-tireur* (`main.tex:166`): standing yields
$-299/1157$. -/
theorem bankerCondExp_zero_stand_five_four :
    bankerCondExp 0 false 5 (some 4) = -299 / 1157 := by
  rw [bankerCondExp_some]
  simp only [sum_univ_ten, twoCardWeight_apply, cardWeight_apply, modTen_apply, sgnRat_apply]
  norm_num

/-- Dormoy's `(5, 4)` calculation when Player is *non-tireur* (`main.tex:166`): drawing yields
$-300/1157$. -/
theorem bankerCondExp_zero_draw_five_four :
    bankerCondExp 0 true 5 (some 4) = -300 / 1157 := by
  rw [bankerCondExp_some]
  simp only [sum_univ_ten, twoCardWeight_apply, cardWeight_apply, modTen_apply, sgnRat_apply]
  norm_num

/-- Standing strictly beats drawing at `(5, 4)` against *non-tireur* by `1/1157`, so
`bestResponseMatrix 0 5 (some 4) = false` (`main.tex:166`). -/
theorem bankerCondExp_zero_five_four_diff :
    bankerCondExp 0 false 5 (some 4) - bankerCondExp 0 true 5 (some 4) = 1 / 1157 := by
  rw [bankerCondExp_zero_stand_five_four, bankerCondExp_zero_draw_five_four]
  norm_num

/-- Both expectations at `(5, 4)` against *non-tireur* round to `-0.26` to two decimal places
(`main.tex:166`). -/
theorem dormoy_five_four_rounding :
    |bankerCondExp 0 false 5 (some 4) - (-26 / 100)| < 1 / 200 ∧
      |bankerCondExp 0 true 5 (some 4) - (-26 / 100)| < 1 / 200 := by
  rw [bankerCondExp_zero_stand_five_four, bankerCondExp_zero_draw_five_four]
  norm_num

/-- Exact best response `bestResponseMatrix 0 5 (some 4) = false` (`main.tex:166`). -/
theorem bestResponseMatrix_zero_five_four : bestResponseMatrix 0 5 (some 4) = false := by
  rw [bestResponseMatrix_apply, bankerCondExp_zero_stand_five_four,
    bankerCondExp_zero_draw_five_four]
  norm_num

/-- Dormoy's `(6, 6)` error against *tireur* (`main.tex:166`): standing yields `-16/105`. -/
theorem bankerCondExp_one_stand_six_six :
    bankerCondExp 1 false 6 (some 6) = -16 / 105 := by
  rw [bankerCondExp_some]
  simp only [sum_univ_ten, twoCardWeight_apply, cardWeight_apply, modTen_apply, sgnRat_apply]
  norm_num

/-- Dormoy's `(6, 6)` error against *tireur* (`main.tex:166`): drawing yields `-29/195`. -/
theorem bankerCondExp_one_draw_six_six :
    bankerCondExp 1 true 6 (some 6) = -29 / 195 := by
  rw [bankerCondExp_some]
  simp only [sum_univ_ten, twoCardWeight_apply, cardWeight_apply, modTen_apply, sgnRat_apply]
  norm_num

/-- Drawing strictly beats standing at `(6, 6)` against *tireur* by `1/273` (`main.tex:166`). -/
theorem bankerCondExp_one_six_six_diff :
    bankerCondExp 1 true 6 (some 6) - bankerCondExp 1 false 6 (some 6) = 1 / 273 := by
  rw [bankerCondExp_one_draw_six_six, bankerCondExp_one_stand_six_six]
  norm_num

/-- Exact best response `bestResponseMatrix 1 6 (some 6) = true`, refuting Dormoy's `(6, 6)` entry
(`main.tex:166`). -/
theorem bestResponseMatrix_one_six_six : bestResponseMatrix 1 6 (some 6) = true := by
  rw [bestResponseMatrix_apply, bankerCondExp_one_stand_six_six, bankerCondExp_one_draw_six_six]
  norm_num

/-- Exact rounding of $E_{0,0}, E_{1,0}, E_{1,1}$ compared with Dormoy's reported rounded values
`-0.024`, `0.012`, `0.02` (`main.tex:168`). -/
theorem dormoy_exp_rounding :
    (|condExp 0 (bestResponseMatrix 0) - (-25 / 1000)| < 5 / 10000 ∧
        5 / 10000 < |condExp 0 (bestResponseMatrix 0) - (-24 / 1000)|) ∧
      (|condExp 1 (bestResponseMatrix 0) - 21 / 1000| < 5 / 10000 ∧
        8 / 1000 < |condExp 1 (bestResponseMatrix 0) - 12 / 1000|) ∧
      (|condExp 1 (bestResponseMatrix 1) - 1 / 100| < 5 / 1000 ∧
        1 / 100 < |condExp 1 (bestResponseMatrix 1) - 2 / 100|) := by
  rw [condExp_zero_bestResponse_zero, condExp_one_bestResponse_zero,
    condExp_one_bestResponse_one]
  norm_num

/-- Bertrand's 6-decimal values `(8a)`--`(8c)` (`main.tex:195-197`) match the exact rational
values `(5a)`--`(5c)` within `10^-6` (accounting for 6th-decimal rounding differences). -/
theorem bertrand_eight_abc_match_exact :
    (|condWin 0 (bestResponseMatrix 0) - 444694 / 1000000| < 1 / 1000000 ∧
        |condTie 0 (bestResponseMatrix 0) - 85907 / 1000000| < 1 / 1000000 ∧
        |condExp 0 (bestResponseMatrix 0) - (-24706 / 1000000)| < 1 / 1000000) ∧
      (|condWin 0 (bestResponseMatrix 1) - 489612 / 1000000| < 1 / 1000000 ∧
        |condTie 0 (bestResponseMatrix 1) - 94890 / 1000000| < 1 / 1000000 ∧
        |condExp 0 (bestResponseMatrix 1) - 74115 / 1000000| < 1 / 1000000) ∧
      (|condWin 1 (bestResponseMatrix 0) - 447113 / 1000000| < 1 / 1000000 ∧
        |condTie 1 (bestResponseMatrix 0) - 126463 / 1000000| < 1 / 1000000 ∧
        |condExp 1 (bestResponseMatrix 0) - 20689 / 1000000| < 1 / 1000000) := by
  rw [condWin_zero_bestResponse_zero, condTie_zero_bestResponse_zero,
    condExp_zero_bestResponse_zero, condWin_zero_bestResponse_one,
    condTie_zero_bestResponse_one, condExp_zero_bestResponse_one,
    condWin_one_bestResponse_zero, condTie_one_bestResponse_zero,
    condExp_one_bestResponse_zero]
  norm_num

/-- Bertrand's 6-decimal values `(8d)` (`main.tex:198`) match Badoureau's erroneous fractions
`(7d)` (`main.tex:189`) within `10^-6` in all three entries (`< 5e-7` for `W` and `T`, `< 1e-6`
for `E`). -/
theorem bertrand_eight_d_matches_badoureau :
    |condWin 1 badoureauD1 - 444348 / 1000000| < 1 / 2000000 ∧
      |condTie 1 badoureauD1 - 120935 / 1000000| < 1 / 2000000 ∧
      |condExp 1 badoureauD1 - 9631 / 1000000| < 1 / 1000000 := by
  rw [condWin_one_badoureauD1, condTie_one_badoureauD1, condExp_one_badoureauD1]
  norm_num

/-- Complete comparison of Bertrand's 6-decimal values `(8a)`--`(8d)` (`main.tex:195-198, 202`):
`(8a)`--`(8c)` match the exact solutions `(5a)`--`(5c)` while `(8d)` matches Badoureau's `(7d)`.
-/
theorem bertrand_eight_match_exact :
    ((|condWin 0 (bestResponseMatrix 0) - 444694 / 1000000| < 1 / 1000000 ∧
          |condTie 0 (bestResponseMatrix 0) - 85907 / 1000000| < 1 / 1000000 ∧
          |condExp 0 (bestResponseMatrix 0) - (-24706 / 1000000)| < 1 / 1000000) ∧
        (|condWin 0 (bestResponseMatrix 1) - 489612 / 1000000| < 1 / 1000000 ∧
          |condTie 0 (bestResponseMatrix 1) - 94890 / 1000000| < 1 / 1000000 ∧
          |condExp 0 (bestResponseMatrix 1) - 74115 / 1000000| < 1 / 1000000) ∧
        (|condWin 1 (bestResponseMatrix 0) - 447113 / 1000000| < 1 / 1000000 ∧
          |condTie 1 (bestResponseMatrix 0) - 126463 / 1000000| < 1 / 1000000 ∧
          |condExp 1 (bestResponseMatrix 0) - 20689 / 1000000| < 1 / 1000000)) ∧
      (|condWin 1 badoureauD1 - 444348 / 1000000| < 1 / 2000000 ∧
        |condTie 1 badoureauD1 - 120935 / 1000000| < 1 / 2000000 ∧
        |condExp 1 badoureauD1 - 9631 / 1000000| < 1 / 1000000) :=
  ⟨bertrand_eight_abc_match_exact, bertrand_eight_d_matches_badoureau⟩

/-- Bertrand's 6-decimal values `(8d)` (`main.tex:198`) differ substantially (`> 2 / 1000` in
every component) from the exact values `(5d)` (`main.tex:149, 202`). -/
theorem bertrand_eight_d_ne_true :
    4 / 1000 < |condWin 1 (bestResponseMatrix 1) - 444348 / 1000000| ∧
      7 / 1000 < |condTie 1 (bestResponseMatrix 1) - 120935 / 1000000| ∧
      2 / 1000 < |condExp 1 (bestResponseMatrix 1) - 9631 / 1000000| := by
  rw [condWin_one_bestResponse_one, condTie_one_bestResponse_one, condExp_one_bestResponse_one]
  norm_num

end Papers.arxiv_2107_00198
