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

public import Papers.arxiv_2107_00198.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Payoff Indicators, PMF Bridges, and Game Payoff Functionals

This module extends `Papers.arxiv_2107_00198.Defs` with payoff indicators, `PMF` convolution
and expectation bridges, denominator positivity lemmas, and conditional/full-coup payoff
functionals for baccarat chemin de fer from Stewart N. Ethier, *Bertrand's analysis of baccarat*
(`arXiv:2107.00198v6`), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_00198.sum_univ_ten`: expansion of a `Fin 10` sum.
- `Papers.arxiv_2107_00198.winInd`, `tieInd`, `lossInd`: win, tie, and loss indicators on `ℤ`.
- `Papers.arxiv_2107_00198.cardPMF_toReal`, `twoCardWeight_eq_conv`, `twoCardPMF_eq_bind_map`:
  `PMF` evaluation and modulo-10 convolution bridges.
- `Papers.arxiv_2107_00198.playerFivePayoff`, `condWin`, `condTie`, `condLoss`, `condExp`,
  `badoureauChances`: conditional functional $A_{u, D}(f)$ from Equations (3)--(4), with
  $W_{u, D}, T_{u, D}, L_{u, D}, E_{u, D}, C_{u, D}$.
- `Papers.arxiv_2107_00198.nonNaturalDealPayoff`, `fullGamePayoff`, `fullGameWin`,
  `fullGameTie`, `fullGameExp`: full-coup unconditional quantities $\overline{A}_{u,D}(f)$,
  $\overline{W}_{u,D}$, $\overline{T}_{u,D}$, and $\overline{E}_{u,D}$.

## Source correspondence

- Section 2 (`main.tex:80-142`): card distribution convolution $q = p * p$, non-natural total
  `nonNaturalWeight`, and functionals $A_{u,v}$ (`W_{u,v}, T_{u,v}, E_{u,v}`) in `\eqref{A0v}` and
  `\eqref{A1v}`.
- Section 3 (`main.tex:191-200`): Badoureau's chances $C_{u,v} = W_{u,v} + \frac{1}{2} T_{u,v}$
  and Bertrand's loss probability $L_{u,v} = 1 - W_{u,v} - T_{u,v}$.
- Section 4 (`main.tex:247-293`): full-coup payoffs $\overline{W}_{u,v}, \overline{T}_{u,v},
  \overline{E}_{u,v}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Finite sum helper and win/tie/loss payoff indicators -/

/-- Expansion of a sum over `Fin 10`. -/
theorem sum_univ_ten {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Win indicator $\mathbf{1}_{\{x > 0\}}$ as a rational-valued payoff function. -/
@[expose] def winInd (x : ℤ) : ℚ :=
  if 0 < x then 1 else 0

/-- Definitional equality for `winInd`. -/
theorem winInd_def (x : ℤ) : winInd x = if 0 < x then 1 else 0 := by
  rfl

/-- Evaluation formula for `winInd`. -/
@[simp, grind =]
theorem winInd_apply (x : ℤ) : winInd x = if 0 < x then 1 else 0 := by
  rfl

/-- Tie indicator $\mathbf{1}_{\{x = 0\}}$ as a rational-valued payoff function. -/
@[expose] def tieInd (x : ℤ) : ℚ :=
  if x = 0 then 1 else 0

/-- Definitional equality for `tieInd`. -/
theorem tieInd_def (x : ℤ) : tieInd x = if x = 0 then 1 else 0 := by
  rfl

/-- Evaluation formula for `tieInd`. -/
@[simp, grind =]
theorem tieInd_apply (x : ℤ) : tieInd x = if x = 0 then 1 else 0 := by
  rfl

/-- Loss indicator $\mathbf{1}_{\{x < 0\}}$ as a rational-valued payoff function. -/
@[expose] def lossInd (x : ℤ) : ℚ :=
  if x < 0 then 1 else 0

/-- Definitional equality for `lossInd`. -/
theorem lossInd_def (x : ℤ) : lossInd x = if x < 0 then 1 else 0 := by
  rfl

/-- Evaluation formula for `lossInd`. -/
@[simp, grind =]
theorem lossInd_apply (x : ℤ) : lossInd x = if x < 0 then 1 else 0 := by
  rfl

/-- Partition of unity `winInd x + tieInd x + lossInd x = 1`. -/
theorem winInd_add_tieInd_add_lossInd (x : ℤ) :
    winInd x + tieInd x + lossInd x = 1 := by
  simp only [winInd_apply, tieInd_apply, lossInd_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.ne, not_lt.mpr hx.le]
  · simp
  · simp [hx, hx.ne', not_lt.mpr hx.le]

/-- Sign decomposition `sgnRat x = winInd x - lossInd x`. -/
theorem sgnRat_eq_winInd_sub_lossInd (x : ℤ) :
    sgnRat x = winInd x - lossInd x := by
  simp only [sgnRat_apply, winInd_apply, lossInd_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, not_lt.mpr hx.le]
  · simp
  · simp [hx, not_lt.mpr hx.le]

/-- Identity `sgnRat x = 2 * winInd x + tieInd x - 1`. -/
theorem sgnRat_eq_two_winInd_add_tieInd_sub_one (x : ℤ) :
    sgnRat x = 2 * winInd x + tieInd x - 1 := by
  have hpart := winInd_add_tieInd_add_lossInd x
  have hsgn := sgnRat_eq_winInd_sub_lossInd x
  linarith

/-! ### PMF convolution and denominator/weight identities -/

/-- Real value of `cardPMF` at `i : Fin 10`. -/
theorem cardPMF_toReal (i : Fin 10) : (cardPMF i).toReal = cardWeight i := by
  rw [cardPMF_apply, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (cardWeight_nonneg i))]

/-- The two-card distribution `twoCardWeight` is the exact modulo-10 convolution of two
independent draws from `cardWeight`. -/
theorem twoCardWeight_eq_conv (j : Fin 10) :
    twoCardWeight j =
      ∑ a : Fin 10, ∑ b : Fin 10,
        if modTenFin a b = j then cardWeight a * cardWeight b else 0 := by
  fin_cases j <;>
    (simp only [sum_univ_ten, twoCardWeight_apply, cardWeight_apply, modTenFin_def, Fin.mk.injEq]
     norm_num)

/-- `twoCardPMF` equals the `PMF` convolution `cardPMF.bind (fun a ↦ cardPMF.map (modTenFin a))`. -/
theorem twoCardPMF_eq_bind_map :
    twoCardPMF = cardPMF.bind (fun a ↦ cardPMF.map (modTenFin a)) := by
  ext j
  rw [twoCardPMF_apply, twoCardWeight_eq_conv j]
  simp only [PMF.bind_apply, PMF.map_apply, cardPMF_apply]
  have hnonneg : ∀ a b : Fin 10,
      0 ≤ ((if modTenFin a b = j then cardWeight a * cardWeight b else 0 : ℚ) : ℝ) := by
    intro a b
    refine Rat.cast_nonneg.mpr ?_
    split_ifs
    · exact mul_nonneg (cardWeight_nonneg a) (cardWeight_nonneg b)
    · exact le_rfl
  rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by
    rw [Rat.cast_sum]
    exact Finset.sum_nonneg fun b _ ↦ hnonneg a b)]
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hnonneg a b),
    tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : modTenFin a b = j
  · have hEq : j = modTenFin a b := hab.symm
    simp only [eq_true hab, eq_true hEq, ↓reduceIte, Rat.cast_mul,
      ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (cardWeight_nonneg a))]
  · have hNe : j ≠ modTenFin a b := fun h ↦ hab h.symm
    simp only [eq_false hab, eq_false hNe, ↓reduceIte, Rat.cast_zero, ENNReal.ofReal_zero,
      mul_zero]

/-- Denominator positivity for `bankerCondExp` when Player draws (`4 + u` upper bound). -/
theorem sum_twoCardWeight_le_pos (u : Fin 2) :
    0 < ∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0 := by
  fin_cases u <;> (simp only [sum_univ_ten, twoCardWeight_apply]; norm_num)

/-- Denominator positivity for `bankerCondExp` when Player stands (`5 + u .. 7` range). -/
theorem sum_twoCardWeight_ge_pos (u : Fin 2) :
    0 < ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0 := by
  fin_cases u <;> (simp only [sum_univ_ten, twoCardWeight_apply]; norm_num)

/-- Exact value `nonNaturalWeight = 137 / 169`. -/
theorem nonNaturalWeight_eq : nonNaturalWeight = 137 / 169 := by
  simp only [nonNaturalWeight_def, Fin.sum_univ_eight, twoCardWeight_apply]
  norm_num

/-! ### Conditional payoff functionals when Player holds 5 -/

/-- General functional $A_{u, D}(f)$ from Equations (3) and (4) (`\eqref{A0v}`, `\eqref{A1v}`),
giving Player's conditional expectation of `f (playerTotal - bankerTotal)` given Player starts with
a two-card total of $5$, takes action `u : Fin 2` (`0` = stand, `1` = draw), and Banker uses
strategy `D : BankerStrategy`. -/
def playerFivePayoff (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ) : ℚ :=
  if u = 0 then
    (∑ j : Fin 8,
      if D j none then
        ∑ l : Fin 10,
          f (5 - modTen (j.val + l.val)) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight l
      else
        f (5 - (j.val : ℤ)) * twoCardWeight ⟨j.val, by omega⟩) / nonNaturalWeight
  else
    (∑ j : Fin 8, ∑ k : Fin 10,
      if D j (some k) then
        ∑ l : Fin 10,
          f (modTen (5 + k.val) - modTen (j.val + l.val)) *
            twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l
      else
        f (modTen (5 + k.val) - (j.val : ℤ)) *
          twoCardWeight ⟨j.val, by omega⟩ * cardWeight k) / nonNaturalWeight

/-- Definitional equality for `playerFivePayoff`. -/
theorem playerFivePayoff_def (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ) :
    playerFivePayoff u D f =
      if u = 0 then
        (∑ j : Fin 8,
          if D j none then
            ∑ l : Fin 10,
              f (5 - modTen (j.val + l.val)) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight l
          else
            f (5 - (j.val : ℤ)) * twoCardWeight ⟨j.val, by omega⟩) / nonNaturalWeight
      else
        (∑ j : Fin 8, ∑ k : Fin 10,
          if D j (some k) then
            ∑ l : Fin 10,
              f (modTen (5 + k.val) - modTen (j.val + l.val)) *
                twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l
          else
            f (modTen (5 + k.val) - (j.val : ℤ)) *
              twoCardWeight ⟨j.val, by omega⟩ * cardWeight k) / nonNaturalWeight := by
  rfl

/-- Formula (3) (`\eqref{A0v}`) for `playerFivePayoff 0 D f` (Player stands at `5`). -/
theorem playerFivePayoff_zero (D : BankerStrategy) (f : ℤ → ℚ) :
    playerFivePayoff 0 D f =
      (∑ j : Fin 8,
        if D j none then
          ∑ l : Fin 10,
            f (5 - modTen (j.val + l.val)) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight l
        else
          f (5 - (j.val : ℤ)) * twoCardWeight ⟨j.val, by omega⟩) / nonNaturalWeight := by
  rfl

/-- Formula (4) (`\eqref{A1v}`) for `playerFivePayoff 1 D f` (Player draws at `5`). -/
theorem playerFivePayoff_one (D : BankerStrategy) (f : ℤ → ℚ) :
    playerFivePayoff 1 D f =
      (∑ j : Fin 8, ∑ k : Fin 10,
        if D j (some k) then
          ∑ l : Fin 10,
            f (modTen (5 + k.val) - modTen (j.val + l.val)) *
              twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l
        else
          f (modTen (5 + k.val) - (j.val : ℤ)) *
            twoCardWeight ⟨j.val, by omega⟩ * cardWeight k) / nonNaturalWeight := by
  rfl

/-- Conditional probability $W_{u, D}$ of a Player win given Player starts with `5`, chooses action
`u`, and Banker uses `D`. -/
def condWin (u : Fin 2) (D : BankerStrategy) : ℚ :=
  playerFivePayoff u D winInd

/-- Definitional equality for `condWin`. -/
theorem condWin_def (u : Fin 2) (D : BankerStrategy) :
    condWin u D = playerFivePayoff u D winInd := by
  rfl

/-- Conditional probability $T_{u, D}$ of a tie given Player starts with `5`, chooses action `u`,
and Banker uses `D`. -/
def condTie (u : Fin 2) (D : BankerStrategy) : ℚ :=
  playerFivePayoff u D tieInd

/-- Definitional equality for `condTie`. -/
theorem condTie_def (u : Fin 2) (D : BankerStrategy) :
    condTie u D = playerFivePayoff u D tieInd := by
  rfl

/-- Conditional probability $L_{u, D}$ of a Player loss given Player starts with `5`, chooses
action `u`, and Banker uses `D` (Section 3, Bertrand). -/
def condLoss (u : Fin 2) (D : BankerStrategy) : ℚ :=
  playerFivePayoff u D lossInd

/-- Definitional equality for `condLoss`. -/
theorem condLoss_def (u : Fin 2) (D : BankerStrategy) :
    condLoss u D = playerFivePayoff u D lossInd := by
  rfl

/-- Player's conditional expected profit $E_{u, D}$ given Player starts with `5`, chooses action
`u`, and Banker uses `D`. -/
def condExp (u : Fin 2) (D : BankerStrategy) : ℚ :=
  playerFivePayoff u D sgnRat

/-- Definitional equality for `condExp`. -/
theorem condExp_def (u : Fin 2) (D : BankerStrategy) :
    condExp u D = playerFivePayoff u D sgnRat := by
  rfl

/-- Badoureau's *chances* $C_{u, D} := W_{u, D} + \frac{1}{2} T_{u, D}$ (Section 3). -/
def badoureauChances (u : Fin 2) (D : BankerStrategy) : ℚ :=
  condWin u D + (1 / 2 : ℚ) * condTie u D

/-- Definitional equality for `badoureauChances`. -/
theorem badoureauChances_def (u : Fin 2) (D : BankerStrategy) :
    badoureauChances u D = condWin u D + (1 / 2 : ℚ) * condTie u D := by
  rfl

/-- Linearity of `playerFivePayoff` with respect to constant scaling and addition/subtraction. -/
theorem playerFivePayoff_linear (u : Fin 2) (D : BankerStrategy) (f g : ℤ → ℚ) (a b : ℚ) :
    playerFivePayoff u D (fun x ↦ a * f x + b * g x) =
      a * playerFivePayoff u D f + b * playerFivePayoff u D g := by
  fin_cases u
  · change playerFivePayoff 0 D _ = a * playerFivePayoff 0 D f + b * playerFivePayoff 0 D g
    rw [playerFivePayoff_zero, playerFivePayoff_zero, playerFivePayoff_zero,
      mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg (· / nonNaturalWeight) (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases hD : D j none
    · simp only [hD, ↓reduceIte, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, add_mul, mul_assoc]
  · change playerFivePayoff 1 D _ = a * playerFivePayoff 1 D f + b * playerFivePayoff 1 D g
    rw [playerFivePayoff_one, playerFivePayoff_one, playerFivePayoff_one,
      mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg (· / nonNaturalWeight) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hD : D j (some k)
    · simp only [hD, ↓reduceIte, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, add_mul, mul_assoc]

/-- Sum of `playerFivePayoff` on constant-`1` function is `1`. -/
theorem playerFivePayoff_one_const (u : Fin 2) (D : BankerStrategy) :
    playerFivePayoff u D (fun _ ↦ 1) = 1 := by
  have h1 : ∀ j : Fin 8,
      (∑ l : Fin 10, (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight l) =
        twoCardWeight ⟨j.val, by omega⟩ := by
    intro j
    simp only [one_mul, ← Finset.mul_sum, sum_cardWeight, mul_one]
  have h2 : ∀ (j : Fin 8) (k : Fin 10),
      (∑ l : Fin 10, (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l) =
        twoCardWeight ⟨j.val, by omega⟩ * cardWeight k := by
    intro j k
    simp only [one_mul, ← Finset.mul_sum, sum_cardWeight, mul_one]
  fin_cases u
  · change playerFivePayoff 0 D (fun _ ↦ 1) = 1
    rw [playerFivePayoff_zero]
    have hsum : (∑ j : Fin 8,
        if D j none then
          ∑ l : Fin 10, (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight l
        else (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩) = nonNaturalWeight := by
      rw [nonNaturalWeight_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact h1 j
      · exact one_mul _
    rw [hsum, div_self (by rw [nonNaturalWeight_eq]; norm_num)]
  · change playerFivePayoff 1 D (fun _ ↦ 1) = 1
    rw [playerFivePayoff_one]
    have hsum : (∑ j : Fin 8, ∑ k : Fin 10,
        if D j (some k) then
          ∑ l : Fin 10, (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l
        else (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight k) = nonNaturalWeight := by
      rw [nonNaturalWeight_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        (∑ k : Fin 10, if D j (some k) then
            ∑ l : Fin 10, (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight k * cardWeight l
          else (1 : ℚ) * twoCardWeight ⟨j.val, by omega⟩ * cardWeight k)
            = ∑ k : Fin 10, twoCardWeight ⟨j.val, by omega⟩ * cardWeight k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs
              · exact h2 j k
              · simp
        _ = twoCardWeight ⟨j.val, by omega⟩ * ∑ k : Fin 10, cardWeight k := by
              rw [← Finset.mul_sum]
        _ = twoCardWeight ⟨j.val, by omega⟩ := by
              rw [sum_cardWeight, mul_one]
    rw [hsum, div_self (by rw [nonNaturalWeight_eq]; norm_num)]

/-- Partition identity $W_{u,D} + T_{u,D} + L_{u,D} = 1$, i.e., Bertrand's $L_{u,v} = 1 - W_{u,v} -
T_{u,v}$. -/
theorem condLoss_eq_one_sub_win_sub_tie (u : Fin 2) (D : BankerStrategy) :
    condLoss u D = 1 - condWin u D - condTie u D := by
  have hwt : playerFivePayoff u D (fun x ↦ 1 * winInd x + 1 * tieInd x) =
      condWin u D + condTie u D := by
    rw [playerFivePayoff_linear, one_mul, one_mul]
    rfl
  have hloss : playerFivePayoff u D (fun x ↦ 1 * (fun y ↦ winInd y + tieInd y) x + 1 * lossInd x) =
      playerFivePayoff u D (fun y ↦ winInd y + tieInd y) + condLoss u D := by
    rw [playerFivePayoff_linear, one_mul, one_mul]
    rfl
  have hone : (fun x ↦ 1 * (fun y ↦ winInd y + tieInd y) x + 1 * lossInd x) = fun _ ↦ 1 := by
    ext x
    simp only [one_mul]
    exact winInd_add_tieInd_add_lossInd x
  have hwt' : playerFivePayoff u D (fun y ↦ winInd y + tieInd y) = condWin u D + condTie u D := by
    simpa only [one_mul] using hwt
  rw [hone, playerFivePayoff_one_const, hwt'] at hloss
  linarith

/-- Equivalence between Player's expected profit and Badoureau's chances:
$E_{u,D} = 2 C_{u,D} - 1$ (Section 3, line 191). -/
theorem condExp_eq_two_badoureauChances_sub_one (u : Fin 2) (D : BankerStrategy) :
    condExp u D = 2 * badoureauChances u D - 1 := by
  rw [condExp_def, badoureauChances_def, condWin_def, condTie_def]
  have hsgn : sgnRat = fun x ↦ 1 * (2 * winInd x + 1 * tieInd x) + (-1) * (fun _ ↦ 1) x := by
    ext x
    rw [sgnRat_eq_two_winInd_add_tieInd_sub_one]
    ring
  rw [hsgn, playerFivePayoff_linear, playerFivePayoff_linear, playerFivePayoff_one_const]
  ring

/-- Equivalence between Player's expected profit and Bertrand's win/tie/loss formulas:
$E_{u,D} = W_{u,D} - L_{u,D} = 2 W_{u,D} + T_{u,D} - 1$ (Section 3, line 200). -/
theorem condExp_eq_win_sub_loss (u : Fin 2) (D : BankerStrategy) :
    condExp u D = condWin u D - condLoss u D ∧
      condExp u D = 2 * condWin u D + condTie u D - 1 := by
  have h1 := condExp_eq_two_badoureauChances_sub_one u D
  rw [badoureauChances_def] at h1
  have h2 := condLoss_eq_one_sub_win_sub_tie u D
  constructor <;> linarith

/-! ### Full-coup payoffs (arbitrary Player two-card totals 0..9, Section 4) -/

/-- Auxiliary single-deal resolution function for `fullGamePayoff` when neither hand is natural. -/
def nonNaturalDealPayoff (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ)
    (i : Fin 10) (j : Fin 8) : ℚ :=
  if i.val ≤ 4 + u.val then
    ∑ k : Fin 10, cardWeight k *
      (if D j (some k) then
        ∑ l : Fin 10, cardWeight l * f (modTen (i.val + k.val) - modTen (j.val + l.val))
      else
        f (modTen (i.val + k.val) - (j.val : ℤ)))
  else
    if D j none then
      ∑ l : Fin 10, cardWeight l * f ((i.val : ℤ) - modTen (j.val + l.val))
    else
      f ((i.val : ℤ) - j.val)

/-- Definitional equality for `nonNaturalDealPayoff`. -/
theorem nonNaturalDealPayoff_def (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ)
    (i : Fin 10) (j : Fin 8) :
    nonNaturalDealPayoff u D f i j =
      (if i.val ≤ 4 + u.val then
        ∑ k : Fin 10, cardWeight k *
          (if D j (some k) then
            ∑ l : Fin 10, cardWeight l * f (modTen (i.val + k.val) - modTen (j.val + l.val))
          else
            f (modTen (i.val + k.val) - (j.val : ℤ)))
      else
        if D j none then
          ∑ l : Fin 10, cardWeight l * f ((i.val : ℤ) - modTen (j.val + l.val))
        else
          f ((i.val : ℤ) - j.val)) := by
  rfl

/-- Full-coup expected functional $\overline{A}_{u, D}(f)$ over an arbitrary deal `(i, j) ∈ Fin 10 ×
Fin 10`: naturals ($i \ge 8$ or $j \ge 8$) end play immediately, while non-naturals ($i, j \le 7$)
resolve via Player drawing on $i \le 4$ or $(i = 5 \land u = 1)$ and Banker following `D`. -/
def fullGamePayoff (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ) : ℚ :=
  ∑ i : Fin 10, ∑ j : Fin 10,
    twoCardWeight i * twoCardWeight j *
      if h : i.val < 8 ∧ j.val < 8 then
        nonNaturalDealPayoff u D f i ⟨j.val, h.2⟩
      else
        f ((i.val : ℤ) - j.val)

/-- Definitional equality for `fullGamePayoff`. -/
theorem fullGamePayoff_def (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ) :
    fullGamePayoff u D f =
      ∑ i : Fin 10, ∑ j : Fin 10,
        twoCardWeight i * twoCardWeight j *
          if h : i.val < 8 ∧ j.val < 8 then
            nonNaturalDealPayoff u D f i ⟨j.val, h.2⟩
          else
            f ((i.val : ℤ) - j.val) := by
  rfl

/-- Full-coup Player win probability $\overline{W}_{u, D}$. -/
def fullGameWin (u : Fin 2) (D : BankerStrategy) : ℚ :=
  fullGamePayoff u D winInd

/-- Definitional equality for `fullGameWin`. -/
theorem fullGameWin_def (u : Fin 2) (D : BankerStrategy) :
    fullGameWin u D = fullGamePayoff u D winInd := by
  rfl

/-- Full-coup tie probability $\overline{T}_{u, D}$. -/
def fullGameTie (u : Fin 2) (D : BankerStrategy) : ℚ :=
  fullGamePayoff u D tieInd

/-- Definitional equality for `fullGameTie`. -/
theorem fullGameTie_def (u : Fin 2) (D : BankerStrategy) :
    fullGameTie u D = fullGamePayoff u D tieInd := by
  rfl

/-- Full-coup Player expected profit $\overline{E}_{u, D}$. -/
def fullGameExp (u : Fin 2) (D : BankerStrategy) : ℚ :=
  fullGamePayoff u D sgnRat

/-- Definitional equality for `fullGameExp`. -/
theorem fullGameExp_def (u : Fin 2) (D : BankerStrategy) :
    fullGameExp u D = fullGamePayoff u D sgnRat := by
  rfl

end Papers.arxiv_2107_00198
