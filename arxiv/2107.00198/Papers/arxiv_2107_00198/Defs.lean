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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Baccarat Chemin de Fer and Bertrand's Four Problems

This module formalizes the core definitions of two-person zero-sum baccarat chemin de fer
(with-replacement / infinite-shoe card distribution) from Stewart N. Ethier, *Bertrand's analysis
of baccarat* (`arXiv:2107.00198v6`), using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_00198.modTen`, `Papers.arxiv_2107_00198.modTenFin`: modulo-10 reduction
  $M(i) = i \bmod 10$ on integers and modulo-10 sum on `Fin 10`.
- `Papers.arxiv_2107_00198.sgnRat`: rational sign payoff function on `ℤ`.
- `Papers.arxiv_2107_00198.cardWeight`, `Papers.arxiv_2107_00198.cardPMF`,
  `Papers.arxiv_2107_00198.twoCardWeight`, `Papers.arxiv_2107_00198.twoCardPMF`: single-card
  distribution $p(i) = (1 + 3\delta_{i,0})/13$ and two-card distribution
  $q(j) = (16 + 9\delta_{j,0})/169$ on `Fin 10`, with their canonical `PMF` representations.
- `Papers.arxiv_2107_00198.bankerCondExp`: Banker's conditional expected profits
  $b_{u,v}(j, k)$ and $b_{u,v}(j, \varnothing)$ from Equations (1) and (2).
- `Papers.arxiv_2107_00198.BankerStrategy`, `Papers.arxiv_2107_00198.bestResponseMatrix`,
  `Papers.arxiv_2107_00198.puntoBancoMatrix`: Banker's $8 \times 11$ decision matrices
  (`Fin 8 → Option (Fin 10) → Bool`), $\bm{D}_0, \bm{D}_1$, and $\bm{D}_{1/2}$.
- `Papers.arxiv_2107_00198.nonNaturalWeight`: total probability $\sum_{j=0}^7 q(j)$ that a
  two-card hand is not a natural ($8$ or $9$).

## Source correspondence

- Section 1 (`main.tex:44`): rules of baccarat chemin de fer (card values, modulo-10 totals,
  naturals 8/9, Player's forced draw $\le 4$, choice at $5$, forced stand $\ge 6$).
- Section 2 (`main.tex:80-131`): card distributions $p(i), q(j)$, modulo-10 function $M$,
  conditional expectations $b_{u,v}(j, k)$ and $b_{u,v}(j, \varnothing)$ in `\eqref{b(j,k)}` and
  `\eqref{b(j,e)}`, and best-response matrices $\bm{D}_0, \bm{D}_1$.
- Section 4 (`main.tex:247-257`): mixed-strategy response $\bm{D}_{1/2}$ (*punto banco* matrix).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Modulo-10 hand totals and integer sign -/

/-- Modulo-10 reduction $M(i) = i \bmod 10$ on integers. -/
@[expose] def modTen (i : ℤ) : ℤ := i % 10

theorem modTen_def (i : ℤ) : modTen i = i % 10 := by rfl

@[simp, grind =] theorem modTen_apply (i : ℤ) : modTen i = i % 10 := by rfl

/-- Natural-number modulo-10 sum viewed in `Fin 10`. -/
@[expose] def modTenFin (a b : Fin 10) : Fin 10 :=
  ⟨(a.val + b.val) % 10, Nat.mod_lt _ (by decide)⟩

theorem modTenFin_def (a b : Fin 10) :
    modTenFin a b = ⟨(a.val + b.val) % 10, Nat.mod_lt _ (by decide)⟩ := by rfl

@[simp, grind =] theorem modTenFin_val (a b : Fin 10) :
    (modTenFin a b).val = (a.val + b.val) % 10 := by rfl

/-- Integer sign function taking values in `{-1, 0, 1}` as a rational number. -/
@[expose] def sgnRat (x : ℤ) : ℚ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgnRat_def (x : ℤ) :
    sgnRat x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp, grind =] theorem sgnRat_apply (x : ℤ) :
    sgnRat x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

/-! ### Card and two-card hand distributions -/

private theorem sum_univ_ten {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ i : Fin 10, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

/-- Exact rational single-card probability $p(i) = (1 + 3\delta_{i,0})/13$ on `Fin 10`. -/
@[expose] def cardWeight (i : Fin 10) : ℚ :=
  if i = 0 then 4 / 13 else 1 / 13

theorem cardWeight_def (i : Fin 10) :
    cardWeight i = if i = 0 then 4 / 13 else 1 / 13 := by rfl

@[simp, grind =] theorem cardWeight_apply (i : Fin 10) :
    cardWeight i = if i = 0 then 4 / 13 else 1 / 13 := by rfl

/-- Nonnegativity of `cardWeight`. -/
theorem cardWeight_nonneg (i : Fin 10) : 0 ≤ cardWeight i := by
  rw [cardWeight_apply]
  split_ifs <;> norm_num

/-- Total mass of `cardWeight` on `Fin 10` is `1`. -/
theorem sum_cardWeight : ∑ i : Fin 10, cardWeight i = 1 := by
  rw [sum_univ_ten]
  simp only [cardWeight_apply]
  norm_num

/-- Single-card distribution $p$ on `Fin 10` as a canonical Mathlib `PMF`. -/
noncomputable def cardPMF : PMF (Fin 10) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (cardWeight i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Rat.cast_nonneg.mpr (cardWeight_nonneg i))]
    have hsum : (∑ i : Fin 10, (cardWeight i : ℝ)) = 1 := by
      exact_mod_cast sum_cardWeight
    rw [hsum, ENNReal.ofReal_one])

/-- Evaluation of `cardPMF` at `i : Fin 10`. -/
@[simp, grind =] theorem cardPMF_apply (i : Fin 10) :
    cardPMF i = ENNReal.ofReal (cardWeight i) := by
  simp [cardPMF]

/-- Exact rational two-card hand distribution $q(j) = (16 + 9\delta_{j,0})/169$ on `Fin 10`. -/
@[expose] def twoCardWeight (j : Fin 10) : ℚ :=
  if j = 0 then 25 / 169 else 16 / 169

theorem twoCardWeight_def (j : Fin 10) :
    twoCardWeight j = if j = 0 then 25 / 169 else 16 / 169 := by rfl

@[simp, grind =] theorem twoCardWeight_apply (j : Fin 10) :
    twoCardWeight j = if j = 0 then 25 / 169 else 16 / 169 := by rfl

/-- Nonnegativity of `twoCardWeight`. -/
theorem twoCardWeight_nonneg (j : Fin 10) : 0 ≤ twoCardWeight j := by
  rw [twoCardWeight_apply]
  split_ifs <;> norm_num

/-- Total mass of `twoCardWeight` on `Fin 10` is `1`. -/
theorem sum_twoCardWeight : ∑ j : Fin 10, twoCardWeight j = 1 := by
  rw [sum_univ_ten]
  simp only [twoCardWeight_apply]
  norm_num

/-- Two-card total distribution $q$ on `Fin 10` as a canonical Mathlib `PMF`. -/
noncomputable def twoCardPMF : PMF (Fin 10) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (twoCardWeight j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Rat.cast_nonneg.mpr (twoCardWeight_nonneg j))]
    have hsum : (∑ j : Fin 10, (twoCardWeight j : ℝ)) = 1 := by
      exact_mod_cast sum_twoCardWeight
    rw [hsum, ENNReal.ofReal_one])

/-- Evaluation of `twoCardPMF` at `j : Fin 10`. -/
@[simp, grind =] theorem twoCardPMF_apply (j : Fin 10) :
    twoCardPMF j = ENNReal.ofReal (twoCardWeight j) := by
  simp [twoCardPMF]

/-! ### Banker conditional expectations, decision matrices, and non-natural weight -/

/-- Banker's conditional expected profit $b_{u,v}(j, k)$ when Banker holds two-card total
$j \in \{0,\dots,7\}$, observes Player's third card $k \in \{0,\dots,9\} \cup \{\varnothing\}$,
assumes Player's strategy $u \in \{0, 1\}$ (`0` = *non-tireur*, `1` = *tireur*), and chooses
`v = false` (stand) or `v = true` (draw), as defined in Equations (1) and (2). -/
def bankerCondExp (u : Fin 2) (v : Bool) (j : Fin 8) (k : Option (Fin 10)) : ℚ :=
  match k with
  | some kVal =>
    (if v then
      ∑ i : Fin 10, if i.val ≤ 4 + u.val then
        ∑ l : Fin 10, sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) *
          twoCardWeight i * cardWeight l
      else 0
    else
      ∑ i : Fin 10, if i.val ≤ 4 + u.val then
        sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i
      else 0) /
    (∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0)
  | none =>
    (if v then
      ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
        ∑ l : Fin 10, sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l
      else 0
    else
      ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
        sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i
      else 0) /
    (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0)

theorem bankerCondExp_def (u : Fin 2) (v : Bool) (j : Fin 8) (k : Option (Fin 10)) :
    bankerCondExp u v j k =
      match k with
      | some kVal =>
        (if v then
          ∑ i : Fin 10, if i.val ≤ 4 + u.val then
            ∑ l : Fin 10, sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) *
              twoCardWeight i * cardWeight l
          else 0
        else
          ∑ i : Fin 10, if i.val ≤ 4 + u.val then
            sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i
          else 0) /
        (∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0)
      | none =>
        (if v then
          ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
            ∑ l : Fin 10, sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l
          else 0
        else
          ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
            sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i
          else 0) /
        (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) := by rfl

/-- Evaluation of `bankerCondExp` when Player draws third card `some kVal`. -/
@[simp, grind =] theorem bankerCondExp_some (u : Fin 2) (v : Bool) (j : Fin 8) (kVal : Fin 10) :
    bankerCondExp u v j (some kVal) =
      (if v then
        ∑ i : Fin 10, if i.val ≤ 4 + u.val then
          ∑ l : Fin 10, sgnRat (modTen (j.val + l.val) - modTen (i.val + kVal.val)) *
            twoCardWeight i * cardWeight l
        else 0
      else
        ∑ i : Fin 10, if i.val ≤ 4 + u.val then
          sgnRat ((j.val : ℤ) - modTen (i.val + kVal.val)) * twoCardWeight i
        else 0) /
      (∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0) := by rfl

/-- Evaluation of `bankerCondExp` when Player stands (`none`, i.e. $\varnothing$). -/
@[simp, grind =] theorem bankerCondExp_none (u : Fin 2) (v : Bool) (j : Fin 8) :
    bankerCondExp u v j none =
      (if v then
        ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
          ∑ l : Fin 10, sgnRat (modTen (j.val + l.val) - i.val) * twoCardWeight i * cardWeight l
        else 0
      else
        ∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
          sgnRat ((j.val : ℤ) - i.val) * twoCardWeight i
        else 0) /
      (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) := by rfl

/-- A pure strategy for Banker in classical baccarat chemin de fer: an $8 \times 11$ decision
matrix indexed by Banker's non-natural two-card total `j : Fin 8` and Player's third-card
observation `k : Option (Fin 10)` (`none` represents Player standing $\varnothing$; `false` =
stand `0`, `true` = draw `1`). -/
abbrev BankerStrategy : Type :=
  Fin 8 → Option (Fin 10) → Bool

/-- Banker's best-response matrix $\bm{D}_u$ (`bestResponseMatrix u`) computed from the strict
comparison $b_{u,1}(j, k) > b_{u,0}(j, k)$ against Player's pure strategy `u : Fin 2`
(`0` = *non-tireur*, `1` = *tireur*). -/
def bestResponseMatrix (u : Fin 2) : BankerStrategy :=
  fun j k ↦ decide (bankerCondExp u false j k < bankerCondExp u true j k)

theorem bestResponseMatrix_def (u : Fin 2) :
    bestResponseMatrix u =
      fun j k ↦ decide (bankerCondExp u false j k < bankerCondExp u true j k) := by rfl

@[simp, grind =] theorem bestResponseMatrix_apply (u : Fin 2) (j : Fin 8)
    (k : Option (Fin 10)) :
    bestResponseMatrix u j k =
      decide (bankerCondExp u false j k < bankerCondExp u true j k) := by rfl

/-- Banker's best-response matrix $\bm{D}_{1/2}$ to Player's $(1/2, 1/2)$ mixed strategy
(Section 4), which coincides with today's *baccarat punto banco* drawing rules. -/
def puntoBancoMatrix : BankerStrategy :=
  fun j k ↦
    if (j = 3 ∧ k = some 9) ∨ (j = 5 ∧ k = some 4) then true
    else bestResponseMatrix 0 j k

theorem puntoBancoMatrix_def :
    puntoBancoMatrix =
      fun j k ↦
        if (j = 3 ∧ k = some 9) ∨ (j = 5 ∧ k = some 4) then true
        else bestResponseMatrix 0 j k := by rfl

@[simp, grind =] theorem puntoBancoMatrix_apply (j : Fin 8) (k : Option (Fin 10)) :
    puntoBancoMatrix j k =
      if (j = 3 ∧ k = some 9) ∨ (j = 5 ∧ k = some 4) then true
      else bestResponseMatrix 0 j k := by rfl

/-- Total probability $\sum_{j=0}^7 q(j) = 137/169$ that Banker's initial two-card hand is not a
natural (`8` or `9`). -/
def nonNaturalWeight : ℚ :=
  ∑ j : Fin 8, twoCardWeight ⟨j.val, by omega⟩

theorem nonNaturalWeight_def :
    nonNaturalWeight = ∑ j : Fin 8, twoCardWeight ⟨j.val, by omega⟩ := by rfl

end Papers.arxiv_2107_00198
