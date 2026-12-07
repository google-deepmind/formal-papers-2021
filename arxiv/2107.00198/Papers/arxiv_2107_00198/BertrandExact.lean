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
# Exact Rational Solutions and 6-Decimal Approximations for Bertrand's Four Problems

This module formalizes Section 2 (`main.tex:130-157`) and Badoureau's strategy definitions from
Section 3 (``, `main.tex:170, 202`) of Stewart N. Ethier,
*Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`):

- Badoureau's modified $\bm{D}_1$ (`badoureauFrom`, `badoureauD1`) differing from
  `bestResponseMatrix 1` at `(4, 1)`, `(4, 9)`, and `(6, 6)`.
- Congruence lemmas for `playerFivePayoff`, `condWin`, `condTie`, and `condExp`.
- Exact rational values `(5a)`--`(5d)` and 6-decimal approximations `(6a)`--`(6d)` of
  $W_{u,v}, T_{u,v}, L_{u,v}, E_{u,v}, C_{u,v}$ for Bertrand's four problems on
  `bestResponseMatrix 0` and `bestResponseMatrix 1`.

## Source correspondence

- Section 2 (`main.tex:130-157`): Equations `(5a)`--`(5d)` and `(6a)`--`(6d)`.
- Section 3 (`main.tex:170, 202`): Badoureau's modified $\bm{D}_1$ strategy (`badoureauFrom`,
  `badoureauD1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Badoureau's modified $\bm{D}_1$ strategy -/

/-- Flipping Banker's decision at the three entries `(4, 1)`, `(4, 9)`, and `(6, 6)` where
Badoureau (1881) differed from $\bm{D}_1$ (Section 3, `main.tex:170, 202`). -/
def badoureauFrom (D : BankerStrategy) : BankerStrategy :=
  fun j k ↦
    if (j = 4 ∧ k = some 1) ∨ (j = 4 ∧ k = some 9) ∨ (j = 6 ∧ k = some 6) then
      !D j k
    else
      D j k

/-- Definitional equality for `badoureauFrom`. -/
theorem badoureauFrom_def (D : BankerStrategy) :
    badoureauFrom D =
      fun j k ↦
        if (j = 4 ∧ k = some 1) ∨ (j = 4 ∧ k = some 9) ∨ (j = 6 ∧ k = some 6) then
          !D j k
        else
          D j k := by
  rfl

/-- Entrywise evaluation formula for `badoureauFrom`. -/
@[simp, grind =]
theorem badoureauFrom_apply (D : BankerStrategy) (j : Fin 8) (k : Option (Fin 10)) :
    badoureauFrom D j k =
      if (j = 4 ∧ k = some 1) ∨ (j = 4 ∧ k = some 9) ∨ (j = 6 ∧ k = some 6) then
        !D j k
      else
        D j k := by
  rfl

/-- Badoureau's (1881) erroneous version of $\bm{D}_1$, obtained by flipping `(4, 1)`, `(4, 9)`,
and `(6, 6)` in `bestResponseMatrix 1` (`main.tex:170, 202`). -/
def badoureauD1 : BankerStrategy :=
  badoureauFrom (bestResponseMatrix 1)

/-- Definitional equality for `badoureauD1`. -/
theorem badoureauD1_def : badoureauD1 = badoureauFrom (bestResponseMatrix 1) := by
  rfl

/-- Entrywise evaluation formula for `badoureauD1`. -/
@[simp, grind =]
theorem badoureauD1_apply (j : Fin 8) (k : Option (Fin 10)) :
    badoureauD1 j k = badoureauFrom (bestResponseMatrix 1) j k := by
  rfl

/-- When Player stands (`none`), `badoureauFrom D` agrees with `D`. -/
theorem badoureauFrom_none (D : BankerStrategy) (j : Fin 8) :
    badoureauFrom D j none = D j none := by
  simp [badoureauFrom_apply]

/-- When Player stands (`none`), `badoureauD1` agrees with `bestResponseMatrix 1`. -/
theorem badoureauD1_none (j : Fin 8) :
    badoureauD1 j none = bestResponseMatrix 1 j none :=
  badoureauFrom_none (bestResponseMatrix 1) j

/-- Exact characterization of the three entries `(4, 1)`, `(4, 9)`, and `(6, 6)` where
`badoureauD1` differs from `bestResponseMatrix 1` (`main.tex:170`). -/
theorem badoureauD1_diff_iff (j : Fin 8) (k : Option (Fin 10)) :
    badoureauD1 j k ≠ bestResponseMatrix 1 j k ↔
      (j = 4 ∧ k = some 1) ∨ (j = 4 ∧ k = some 9) ∨ (j = 6 ∧ k = some 6) := by
  rw [badoureauD1_apply, badoureauFrom_apply]
  split_ifs with h
  · exact iff_of_true (Bool.not_ne_self _) h
  · exact iff_of_false (not_not.mpr rfl) h

/-! ### Congruence lemmas for `playerFivePayoff` -/

/-- `playerFivePayoff 0 D f` depends only on the standing column `D · none`. -/
theorem playerFivePayoff_zero_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ j : Fin 8, D₁ j none = D₂ j none) (f : ℤ → ℚ) :
    playerFivePayoff 0 D₁ f = playerFivePayoff 0 D₂ f := by
  rw [playerFivePayoff_zero, playerFivePayoff_zero]
  refine congrArg (· / nonNaturalWeight) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [h j]

/-- `playerFivePayoff 1 D f` depends only on the drawing columns `D · (some k)`. -/
theorem playerFivePayoff_one_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ (j : Fin 8) (k : Fin 10), D₁ j (some k) = D₂ j (some k)) (f : ℤ → ℚ) :
    playerFivePayoff 1 D₁ f = playerFivePayoff 1 D₂ f := by
  rw [playerFivePayoff_one, playerFivePayoff_one]
  refine congrArg (· / nonNaturalWeight) (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h j k]

/-- `condWin 0 D` depends only on the standing column `D · none`. -/
theorem condWin_zero_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ j : Fin 8, D₁ j none = D₂ j none) : condWin 0 D₁ = condWin 0 D₂ := by
  rw [condWin_def, condWin_def]
  exact playerFivePayoff_zero_congr h winInd

/-- `condTie 0 D` depends only on the standing column `D · none`. -/
theorem condTie_zero_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ j : Fin 8, D₁ j none = D₂ j none) : condTie 0 D₁ = condTie 0 D₂ := by
  rw [condTie_def, condTie_def]
  exact playerFivePayoff_zero_congr h tieInd

/-- `condExp 0 D` depends only on the standing column `D · none`. -/
theorem condExp_zero_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ j : Fin 8, D₁ j none = D₂ j none) : condExp 0 D₁ = condExp 0 D₂ := by
  rw [condExp_def, condExp_def]
  exact playerFivePayoff_zero_congr h sgnRat

/-- `condWin 1 D` depends only on the drawing columns `D · (some k)`. -/
theorem condWin_one_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ (j : Fin 8) (k : Fin 10), D₁ j (some k) = D₂ j (some k)) :
    condWin 1 D₁ = condWin 1 D₂ := by
  rw [condWin_def, condWin_def]
  exact playerFivePayoff_one_congr h winInd

/-- `condTie 1 D` depends only on the drawing columns `D · (some k)`. -/
theorem condTie_one_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ (j : Fin 8) (k : Fin 10), D₁ j (some k) = D₂ j (some k)) :
    condTie 1 D₁ = condTie 1 D₂ := by
  rw [condTie_def, condTie_def]
  exact playerFivePayoff_one_congr h tieInd

/-- `condExp 1 D` depends only on the drawing columns `D · (some k)`. -/
theorem condExp_one_congr {D₁ D₂ : BankerStrategy}
    (h : ∀ (j : Fin 8) (k : Fin 10), D₁ j (some k) = D₂ j (some k)) :
    condExp 1 D₁ = condExp 1 D₂ := by
  rw [condExp_def, condExp_def]
  exact playerFivePayoff_one_congr h sgnRat

/-! ### Exact rational computations for `playerFivePayoff 1` -/

/-- Explicit sum expansion of `playerFivePayoff 1 D f`. -/
theorem playerFivePayoff_one_eval (D : BankerStrategy) (f : ℤ → ℚ) :
    playerFivePayoff 1 D f =
      (∑ j : Fin 8,
        twoCardWeight ⟨j.val, by omega⟩ *
          (∑ k : Fin 10,
            cardWeight k *
              (if D j (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
              else
                f (modTen (5 + k.val) - (j.val : ℤ))))) / nonNaturalWeight := by
  rw [playerFivePayoff_one]
  refine congrArg (· / nonNaturalWeight) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hD : D j (some k)
  · simp only [hD, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · simp only [hD, Bool.false_eq_true, ↓reduceIte]
    ring

/-- Difference formula comparing `playerFivePayoff 1` on two banker strategies `D₁` and `D₂`. -/
theorem playerFivePayoff_one_sub_eq (D₁ D₂ : BankerStrategy) (f : ℤ → ℚ) :
    playerFivePayoff 1 D₁ f - playerFivePayoff 1 D₂ f =
      (∑ j : Fin 8, ∑ k : Fin 10,
        if D₁ j (some k) = D₂ j (some k) then 0
        else
          twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
            ((if D₁ j (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (j.val : ℤ))) -
             (if D₂ j (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (j.val : ℤ))))) / nonNaturalWeight := by
  rw [playerFivePayoff_one_eval, playerFivePayoff_one_eval, ← sub_div]
  refine congrArg (· / nonNaturalWeight) ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hEq : D₁ j (some k) = D₂ j (some k)
  · simp [hEq]
  · simp only [hEq, ↓reduceIte]
    ring

private def entryDrawMinusStand (f : ℤ → ℚ) (j : Fin 8) (k : Fin 10) : ℚ :=
  twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
    ((∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l) -
      f (modTen (5 + k.val) - (j.val : ℤ)))

private theorem playerFivePayoff_one_bestResponse_sub (f : ℤ → ℚ) :
    playerFivePayoff 1 (bestResponseMatrix 1) f -
      playerFivePayoff 1 (bestResponseMatrix 0) f =
      (entryDrawMinusStand f 3 9 + entryDrawMinusStand f 4 1 + entryDrawMinusStand f 5 4) /
        nonNaturalWeight := by
  rw [playerFivePayoff_one_sub_eq]
  refine congrArg (· / nonNaturalWeight) ?_
  have hrow0 :
      ∀ j : Fin 8, j ≠ 3 → j ≠ 4 → j ≠ 5 →
        (∑ k : Fin 10,
          if bestResponseMatrix 1 j (some k) = bestResponseMatrix 0 j (some k) then 0
          else
            twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
              ((if bestResponseMatrix 1 j (some k) then
                  ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
                else f (modTen (5 + k.val) - (j.val : ℤ))) -
               (if bestResponseMatrix 0 j (some k) then
                  ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (j.val + l.val)) * cardWeight l
                else f (modTen (5 + k.val) - (j.val : ℤ))))) = 0 := by
    intro j hj3 hj4 hj5
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have heq : bestResponseMatrix 1 j (some k) = bestResponseMatrix 0 j (some k) := by
      by_contra hne
      have hdiff := (bestResponseMatrix_diff_iff j (some k)).mp (fun h ↦ hne h.symm)
      rcases hdiff with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hnone⟩
      · exact hj3 rfl
      · exact hj4 rfl
      · exact hj5 rfl
      · cases hnone
    exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
  have hrow3 :
      (∑ k : Fin 10,
        if bestResponseMatrix 1 3 (some k) = bestResponseMatrix 0 3 (some k) then 0
        else
          twoCardWeight ⟨3, by omega⟩ * cardWeight k *
            ((if bestResponseMatrix 1 3 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (3 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (3 : ℤ))) -
             (if bestResponseMatrix 0 3 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (3 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (3 : ℤ))))) = entryDrawMinusStand f 3 9 := by
    rw [Finset.sum_eq_single 9]
    · have hv := bestResponseMatrix_diff_values (j := 3) (k := some 9) (Or.inl ⟨rfl, rfl⟩)
      rw [hv.1, hv.2]
      simp [entryDrawMinusStand]
    · intro k _ hk
      have heq : bestResponseMatrix 1 3 (some k) = bestResponseMatrix 0 3 (some k) := by
        by_contra hne
        have hdiff := (bestResponseMatrix_diff_iff 3 (some k)).mp (fun h ↦ hne h.symm)
        rcases hdiff with ⟨_, hk9⟩ | ⟨h34, _⟩ | ⟨h35, _⟩ | ⟨_, hnone⟩
        · exact hk (Option.some.inj hk9)
        · exact absurd h34 (by decide)
        · exact absurd h35 (by decide)
        · cases hnone
      exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
    · simp
  have hrow4 :
      (∑ k : Fin 10,
        if bestResponseMatrix 1 4 (some k) = bestResponseMatrix 0 4 (some k) then 0
        else
          twoCardWeight ⟨4, by omega⟩ * cardWeight k *
            ((if bestResponseMatrix 1 4 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (4 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (4 : ℤ))) -
             (if bestResponseMatrix 0 4 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (4 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (4 : ℤ))))) = entryDrawMinusStand f 4 1 := by
    rw [Finset.sum_eq_single 1]
    · have hv := bestResponseMatrix_diff_values (j := 4) (k := some 1)
        (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [hv.1, hv.2]
      simp [entryDrawMinusStand]
    · intro k _ hk
      have heq : bestResponseMatrix 1 4 (some k) = bestResponseMatrix 0 4 (some k) := by
        by_contra hne
        have hdiff := (bestResponseMatrix_diff_iff 4 (some k)).mp (fun h ↦ hne h.symm)
        rcases hdiff with ⟨h43, _⟩ | ⟨_, hk1⟩ | ⟨h45, _⟩ | ⟨_, hnone⟩
        · exact absurd h43 (by decide)
        · exact hk (Option.some.inj hk1)
        · exact absurd h45 (by decide)
        · cases hnone
      exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
    · simp
  have hrow5 :
      (∑ k : Fin 10,
        if bestResponseMatrix 1 5 (some k) = bestResponseMatrix 0 5 (some k) then 0
        else
          twoCardWeight ⟨5, by omega⟩ * cardWeight k *
            ((if bestResponseMatrix 1 5 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (5 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (5 : ℤ))) -
             (if bestResponseMatrix 0 5 (some k) then
                ∑ l : Fin 10, f (modTen (5 + k.val) - modTen (5 + l.val)) * cardWeight l
              else f (modTen (5 + k.val) - (5 : ℤ))))) = entryDrawMinusStand f 5 4 := by
    rw [Finset.sum_eq_single 4]
    · have hv := bestResponseMatrix_diff_values (j := 5) (k := some 4)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      rw [hv.1, hv.2]
      simp [entryDrawMinusStand]
    · intro k _ hk
      have heq : bestResponseMatrix 1 5 (some k) = bestResponseMatrix 0 5 (some k) := by
        by_contra hne
        have hdiff := (bestResponseMatrix_diff_iff 5 (some k)).mp (fun h ↦ hne h.symm)
        rcases hdiff with ⟨h53, _⟩ | ⟨h54, _⟩ | ⟨_, hk4⟩ | ⟨_, hnone⟩
        · exact absurd h53 (by decide)
        · exact absurd h54 (by decide)
        · exact hk (Option.some.inj hk4)
        · cases hnone
      exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
    · simp
  trans ∑ j : Fin 8,
      if j = 3 then entryDrawMinusStand f 3 9
      else if j = 4 then entryDrawMinusStand f 4 1
      else if j = 5 then entryDrawMinusStand f 5 4
      else 0
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    fin_cases j
    · exact hrow0 0 (by decide) (by decide) (by decide)
    · exact hrow0 1 (by decide) (by decide) (by decide)
    · exact hrow0 2 (by decide) (by decide) (by decide)
    · exact hrow3
    · exact hrow4
    · exact hrow5
    · exact hrow0 6 (by decide) (by decide) (by decide)
    · exact hrow0 7 (by decide) (by decide) (by decide)
  · simp [Fin.sum_univ_eight]

/-! ### Bertrand's four problems: exact rational solutions `(5a)`--`(5d)` -/

/-- Exact win probability $W_{0,0} = 792/1781$ for `(5a)` (Player stands at 5, Banker assumes
*non-tireur*). -/
theorem condWin_zero_bestResponse_zero : condWin 0 (bestResponseMatrix 0) = 792 / 1781 := by
  rw [bestResponseMatrix_zero_eq, condWin_def, playerFivePayoff_zero, nonNaturalWeight_eq]
  simp only [Fin.sum_univ_eight, sum_univ_ten, explicitD0_none, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, winInd_apply]
  norm_num

/-- Exact tie probability $T_{0,0} = 153/1781$ for `(5a)`. -/
theorem condTie_zero_bestResponse_zero : condTie 0 (bestResponseMatrix 0) = 153 / 1781 := by
  rw [bestResponseMatrix_zero_eq, condTie_def, playerFivePayoff_zero, nonNaturalWeight_eq]
  simp only [Fin.sum_univ_eight, sum_univ_ten, explicitD0_none, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, tieInd_apply]
  norm_num

/-- Exact loss probability $L_{0,0} = 836/1781$ for `(5a)`. -/
theorem condLoss_zero_bestResponse_zero : condLoss 0 (bestResponseMatrix 0) = 836 / 1781 := by
  rw [condLoss_eq_one_sub_win_sub_tie, condWin_zero_bestResponse_zero,
    condTie_zero_bestResponse_zero]
  norm_num

/-- Exact expected profit $E_{0,0} = -44/1781$ for `(5a)`. -/
theorem condExp_zero_bestResponse_zero : condExp 0 (bestResponseMatrix 0) = -44 / 1781 := by
  rw [(condExp_eq_win_sub_loss 0 (bestResponseMatrix 0)).2, condWin_zero_bestResponse_zero,
    condTie_zero_bestResponse_zero]
  norm_num

/-- Exact Badoureau chances $C_{0,0} = 1737/3562$ for `(5a)` / `(7a)`. -/
theorem badoureauChances_zero_bestResponse_zero :
    badoureauChances 0 (bestResponseMatrix 0) = 1737 / 3562 := by
  rw [badoureauChances_def, condWin_zero_bestResponse_zero, condTie_zero_bestResponse_zero]
  norm_num

/-- Exact win probability $W_{0,1} = 872/1781$ for `(5b)` (Player stands at 5, Banker assumes
*tireur*). -/
theorem condWin_zero_bestResponse_one : condWin 0 (bestResponseMatrix 1) = 872 / 1781 := by
  rw [bestResponseMatrix_one_eq, condWin_def, playerFivePayoff_zero, nonNaturalWeight_eq]
  simp only [Fin.sum_univ_eight, sum_univ_ten, explicitD1_none, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, winInd_apply]
  norm_num

/-- Exact tie probability $T_{0,1} = 169/1781$ for `(5b)`. -/
theorem condTie_zero_bestResponse_one : condTie 0 (bestResponseMatrix 1) = 169 / 1781 := by
  rw [bestResponseMatrix_one_eq, condTie_def, playerFivePayoff_zero, nonNaturalWeight_eq]
  simp only [Fin.sum_univ_eight, sum_univ_ten, explicitD1_none, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, tieInd_apply]
  norm_num

/-- Simplified form $T_{0,1} = 13/137$ of the tie probability in `(5b)`. -/
theorem condTie_zero_bestResponse_one_eq : condTie 0 (bestResponseMatrix 1) = 13 / 137 := by
  rw [condTie_zero_bestResponse_one]
  norm_num

/-- Exact loss probability $L_{0,1} = 740/1781$ for `(5b)`. -/
theorem condLoss_zero_bestResponse_one : condLoss 0 (bestResponseMatrix 1) = 740 / 1781 := by
  rw [condLoss_eq_one_sub_win_sub_tie, condWin_zero_bestResponse_one,
    condTie_zero_bestResponse_one]
  norm_num

/-- Exact expected profit $E_{0,1} = 132/1781$ for `(5b)`. -/
theorem condExp_zero_bestResponse_one : condExp 0 (bestResponseMatrix 1) = 132 / 1781 := by
  rw [(condExp_eq_win_sub_loss 0 (bestResponseMatrix 1)).2, condWin_zero_bestResponse_one,
    condTie_zero_bestResponse_one]
  norm_num

/-- Exact Badoureau chances $C_{0,1} = 1913/3562$ for `(5b)` / `(7b)`. -/
theorem badoureauChances_zero_bestResponse_one :
    badoureauChances 0 (bestResponseMatrix 1) = 1913 / 3562 := by
  rw [badoureauChances_def, condWin_zero_bestResponse_one, condTie_zero_bestResponse_one]
  norm_num

/-- Exact win probability $W_{1,0} = 10352/23153$ for `(5c)` / `(7c)` (Player draws at 5, Banker
assumes *non-tireur*). -/
theorem condWin_one_bestResponse_zero : condWin 1 (bestResponseMatrix 0) = 10352 / 23153 := by
  rw [bestResponseMatrix_zero_eq, condWin_def, playerFivePayoff_one_eval, nonNaturalWeight_eq]
  simp only [Fin.sum_univ_eight, sum_univ_ten, explicitD0_some, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, winInd_apply]
  norm_num

/-- Exact tie probability $T_{1,0} = 2928/23153$ for `(5c)` / `(7c)`. -/
theorem condTie_one_bestResponse_zero : condTie 1 (bestResponseMatrix 0) = 2928 / 23153 := by
  rw [bestResponseMatrix_zero_eq, condTie_def, playerFivePayoff_one_eval, nonNaturalWeight_eq]
  simp only [Fin.sum_univ_eight, sum_univ_ten, explicitD0_some, twoCardWeight_apply,
    cardWeight_apply, modTen_apply, tieInd_apply]
  norm_num

/-- Exact loss probability $L_{1,0} = 9873/23153$ for `(5c)` / `(7c)`. -/
theorem condLoss_one_bestResponse_zero : condLoss 1 (bestResponseMatrix 0) = 9873 / 23153 := by
  rw [condLoss_eq_one_sub_win_sub_tie, condWin_one_bestResponse_zero,
    condTie_one_bestResponse_zero]
  norm_num

/-- Exact expected profit $E_{1,0} = 479/23153$ for `(5c)` / `(7c)`. -/
theorem condExp_one_bestResponse_zero : condExp 1 (bestResponseMatrix 0) = 479 / 23153 := by
  rw [(condExp_eq_win_sub_loss 1 (bestResponseMatrix 0)).2, condWin_one_bestResponse_zero,
    condTie_one_bestResponse_zero]
  norm_num

/-- Exact Badoureau chances $C_{1,0} = 11816/23153$ for `(5c)` / `(7c)`. -/
theorem badoureauChances_one_bestResponse_zero :
    badoureauChances 1 (bestResponseMatrix 0) = 11816 / 23153 := by
  rw [badoureauChances_def, condWin_one_bestResponse_zero, condTie_one_bestResponse_zero]
  norm_num

/-- Exact win probability $W_{1,1} = 10176/23153$ for `(5d)` (Player draws at 5, Banker assumes
*tireur*). -/
theorem condWin_one_bestResponse_one : condWin 1 (bestResponseMatrix 1) = 10176 / 23153 := by
  have hsub := playerFivePayoff_one_bestResponse_sub winInd
  rw [← condWin_def 1 (bestResponseMatrix 1), ← condWin_def 1 (bestResponseMatrix 0)] at hsub
  rw [condWin_one_bestResponse_zero] at hsub
  simp only [entryDrawMinusStand, sum_univ_ten, twoCardWeight_apply, cardWeight_apply,
    modTen_apply, winInd_apply, nonNaturalWeight_eq] at hsub
  norm_num at hsub
  linarith

/-- Exact tie probability $T_{1,1} = 2976/23153$ for `(5d)`. -/
theorem condTie_one_bestResponse_one : condTie 1 (bestResponseMatrix 1) = 2976 / 23153 := by
  have hsub := playerFivePayoff_one_bestResponse_sub tieInd
  rw [← condTie_def 1 (bestResponseMatrix 1), ← condTie_def 1 (bestResponseMatrix 0)] at hsub
  rw [condTie_one_bestResponse_zero] at hsub
  simp only [entryDrawMinusStand, sum_univ_ten, twoCardWeight_apply, cardWeight_apply,
    modTen_apply, tieInd_apply, nonNaturalWeight_eq] at hsub
  norm_num at hsub
  linarith

/-- Exact loss probability $L_{1,1} = 10001/23153$ for `(5d)`. -/
theorem condLoss_one_bestResponse_one : condLoss 1 (bestResponseMatrix 1) = 10001 / 23153 := by
  rw [condLoss_eq_one_sub_win_sub_tie, condWin_one_bestResponse_one,
    condTie_one_bestResponse_one]
  norm_num

/-- Exact expected profit $E_{1,1} = 175/23153$ for `(5d)`. -/
theorem condExp_one_bestResponse_one : condExp 1 (bestResponseMatrix 1) = 175 / 23153 := by
  rw [(condExp_eq_win_sub_loss 1 (bestResponseMatrix 1)).2, condWin_one_bestResponse_one,
    condTie_one_bestResponse_one]
  norm_num

/-- Exact Badoureau chances $C_{1,1} = 11664/23153$ for `(5d)`. -/
theorem badoureauChances_one_bestResponse_one :
    badoureauChances 1 (bestResponseMatrix 1) = 11664 / 23153 := by
  rw [badoureauChances_def, condWin_one_bestResponse_one, condTie_one_bestResponse_one]
  norm_num

/-! ### Exact 6-decimal approximations `(6a)`--`(6d)` -/

/-- Exact 6-decimal rounding bounds `(6a)` for $(W_{0,0}, T_{0,0}, E_{0,0})$ (`main.tex:153`). -/
theorem bertrand_approx_zero_zero :
    |condWin 0 (bestResponseMatrix 0) - 444694 / 1000000| < 1 / 2000000 ∧
      |condTie 0 (bestResponseMatrix 0) - 85907 / 1000000| < 1 / 2000000 ∧
      |condExp 0 (bestResponseMatrix 0) - (-24705 / 1000000)| < 1 / 2000000 := by
  rw [condWin_zero_bestResponse_zero, condTie_zero_bestResponse_zero,
    condExp_zero_bestResponse_zero]
  norm_num

/-- Exact 6-decimal rounding bounds `(6b)` for $(W_{0,1}, T_{0,1}, E_{0,1})$ (`main.tex:154`). -/
theorem bertrand_approx_zero_one :
    |condWin 0 (bestResponseMatrix 1) - 489613 / 1000000| < 1 / 2000000 ∧
      |condTie 0 (bestResponseMatrix 1) - 94891 / 1000000| < 1 / 2000000 ∧
      |condExp 0 (bestResponseMatrix 1) - 74116 / 1000000| < 1 / 2000000 := by
  rw [condWin_zero_bestResponse_one, condTie_zero_bestResponse_one,
    condExp_zero_bestResponse_one]
  norm_num

/-- Exact 6-decimal rounding bounds `(6c)` for $(W_{1,0}, T_{1,0}, E_{1,0})$ (`main.tex:155`). -/
theorem bertrand_approx_one_zero :
    |condWin 1 (bestResponseMatrix 0) - 447113 / 1000000| < 1 / 2000000 ∧
      |condTie 1 (bestResponseMatrix 0) - 126463 / 1000000| < 1 / 2000000 ∧
      |condExp 1 (bestResponseMatrix 0) - 20688 / 1000000| < 1 / 2000000 := by
  rw [condWin_one_bestResponse_zero, condTie_one_bestResponse_zero,
    condExp_one_bestResponse_zero]
  norm_num

/-- Exact 6-decimal rounding bounds `(6d)` for $(W_{1,1}, T_{1,1}, E_{1,1})$ (`main.tex:156`). -/
theorem bertrand_approx_one_one :
    |condWin 1 (bestResponseMatrix 1) - 439511 / 1000000| < 1 / 2000000 ∧
      |condTie 1 (bestResponseMatrix 1) - 128536 / 1000000| < 1 / 2000000 ∧
      |condExp 1 (bestResponseMatrix 1) - 7558 / 1000000| < 1 / 2000000 := by
  rw [condWin_one_bestResponse_one, condTie_one_bestResponse_one,
    condExp_one_bestResponse_one]
  norm_num

end Papers.arxiv_2107_00198
