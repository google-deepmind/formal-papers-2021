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

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Papers.arxiv_2107_00198.BestResponseCore

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-Game Banker Optimality in $2 \times 2^{88}$ Baccarat Chemin de Fer

This module builds on `Papers.arxiv_2107_00198.BestResponseCore` to formalize full-game
best-response optimality in the $2 \times 2^{88}$ game of baccarat chemin de fer from Section 2
of Stewart N. Ethier, *Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`, `main.tex:44`,
`main.tex:128`):

- **Player pure strategies**: `Papers.arxiv_2107_00198.playerStrategy` formalizes Player's two
  pure strategies (*non-tireur* `u = 0` and *tireur* `u = 1`) and links them to
  `nonNaturalDealPayoff`.
- **Full-game best-response optimality**:
  `Papers.arxiv_2107_00198.fullGameBankerExp_eq_sum_bankerCondExp` and
  `Papers.arxiv_2107_00198.fullGameExp_eq_neg_sum_bankerCondExp` decompose Banker's full-coup
  expected profit `-fullGameExp u D` (and Player's payoff `fullGameExp u D`) as a strictly
  positive linear combination of the conditional expectations `bankerCondExp u (D j k) j k`,
  yielding unique global maximization and the `GameTheory.IsBestResponse` characterization
  `Papers.arxiv_2107_00198.isBestResponse_zeroSumPayoff_iff`.

Strict-dominance elimination of the $2 \times 2^{88}$ game to $2 \times 2^4$ is formalized in
`Papers.arxiv_2107_00198.StrictDominance`.

## Source correspondence

- Section 1 (`main.tex:44`): Player pure strategy rules `playerStrategy`.
- Section 2 (`main.tex:128`): decomposition of the $2 \times 2^{88}$ game payoff in terms of
  conditional expectations `bankerCondExp` and full-game optimality of $\bm{D}_0, \bm{D}_1$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Player pure strategies and full-game best-response optimality -/

/-- Player's pure strategy parameterized by `u : Fin 2` (`0` = *non-tireur*, `1` = *tireur*):
Player must draw on non-natural totals $\le 4$, stand on $6$ or $7$, and chooses `u` at $5$. -/
def playerStrategy (u : Fin 2) (i : Fin 8) : Bool :=
  decide (i.val ≤ 4 + u.val)

/-- Definitional equality for `playerStrategy`. -/
theorem playerStrategy_def (u : Fin 2) (i : Fin 8) :
    playerStrategy u i = decide (i.val ≤ 4 + u.val) := by
  rfl

/-- Evaluation formula for `playerStrategy`. -/
@[simp, grind =]
theorem playerStrategy_apply (u : Fin 2) (i : Fin 8) :
    playerStrategy u i = decide (i.val ≤ 4 + u.val) := by
  rfl

/-- Explicit rule characterization of `playerStrategy u`: draw on $i \le 4$ or
$(i = 5 \land u = 1)$, stand on $6$ or $7$. -/
theorem playerStrategy_eq_true_iff (u : Fin 2) (i : Fin 8) :
    playerStrategy u i = true ↔ i.val ≤ 4 ∨ (i.val = 5 ∧ u = 1) := by
  rw [playerStrategy_apply, decide_eq_true_eq]
  fin_cases u <;> simp
  omega

/-- At total `5`, a *non-tireur* (`u = 0`) stands (`false`). -/
theorem playerStrategy_zero_five : playerStrategy 0 5 = false := by
  rw [playerStrategy_apply]
  decide

/-- At total `5`, a *tireur* (`u = 1`) draws (`true`). -/
theorem playerStrategy_one_five : playerStrategy 1 5 = true := by
  rw [playerStrategy_apply]
  decide

/-- Connection between `playerStrategy` and `nonNaturalDealPayoff`: Player draws on non-natural
hand `i : Fin 8` if and only if `playerStrategy u i = true`. -/
theorem nonNaturalDealPayoff_eq_playerStrategy (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ)
    (i : Fin 8) (j : Fin 8) :
    nonNaturalDealPayoff u D f ⟨i.val, by omega⟩ j =
      if playerStrategy u i then
        ∑ k : Fin 10, cardWeight k *
          (if D j (some k) then
            ∑ l : Fin 10, cardWeight l * f (modTen (i.val + k.val) - modTen (j.val + l.val))
          else
            f (modTen (i.val + k.val) - (j.val : ℤ)))
      else
        if D j none then
          ∑ l : Fin 10, cardWeight l * f ((i.val : ℤ) - modTen (j.val + l.val))
        else
          f ((i.val : ℤ) - j.val) := by
  rw [nonNaturalDealPayoff_def, playerStrategy_apply]
  simp

/-- Injectivity of `playerStrategy` on `Fin 2`. -/
theorem playerStrategy_injective : Function.Injective playerStrategy := by
  intro u v huv
  have h5 := congrFun huv 5
  fin_cases u <;> fin_cases v
  · rfl
  · simp [playerStrategy_apply] at h5
  · simp [playerStrategy_apply] at h5
  · rfl

/-- Full-coup expected profit for Banker: `-fullGameExp u D`. -/
def fullGameBankerExp (u : Fin 2) (D : BankerStrategy) : ℚ :=
  -fullGameExp u D

/-- Definitional equality for `fullGameBankerExp`. -/
theorem fullGameBankerExp_def (u : Fin 2) (D : BankerStrategy) :
    fullGameBankerExp u D = -fullGameExp u D := by
  rfl

/-- Evaluation formula for `fullGameBankerExp`. -/
@[simp, grind =]
theorem fullGameBankerExp_apply (u : Fin 2) (D : BankerStrategy) :
    fullGameBankerExp u D = -fullGameExp u D := by
  rfl

/-- Positive weight of observation `(j, k)` in the full-game linear decomposition of
`fullGameBankerExp u D` in terms of `bankerCondExp u (D j k) j k`. -/
def bankerEntryWeight (u : Fin 2) (j : Fin 8) (k : Option (Fin 10)) : ℚ :=
  match k with
  | some kVal =>
    (∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0) *
      twoCardWeight ⟨j.val, by omega⟩ * cardWeight kVal
  | none =>
    (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) *
      twoCardWeight ⟨j.val, by omega⟩

/-- Definitional equality for `bankerEntryWeight`. -/
theorem bankerEntryWeight_def (u : Fin 2) (j : Fin 8) (k : Option (Fin 10)) :
    bankerEntryWeight u j k =
      match k with
      | some kVal =>
        (∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0) *
          twoCardWeight ⟨j.val, by omega⟩ * cardWeight kVal
      | none =>
        (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) *
          twoCardWeight ⟨j.val, by omega⟩ := by
  rfl

/-- Strict positivity of `bankerEntryWeight` at every entry `(j, k)`. -/
theorem bankerEntryWeight_pos (u : Fin 2) (j : Fin 8) (k : Option (Fin 10)) :
    0 < bankerEntryWeight u j k := by
  have hj : 0 < twoCardWeight ⟨j.val, by omega⟩ := by
    rw [twoCardWeight_apply]
    split_ifs <;> norm_num
  cases k with
  | some kVal =>
    have hk : 0 < cardWeight kVal := by
      rw [cardWeight_apply]
      split_ifs <;> norm_num
    rw [bankerEntryWeight_def]
    exact mul_pos (mul_pos (sum_twoCardWeight_le_pos u) hj) hk
  | none =>
    rw [bankerEntryWeight_def]
    exact mul_pos (sum_twoCardWeight_ge_pos u) hj

private lemma sgnRat_neg (x : ℤ) : sgnRat (-x) = -sgnRat x := by
  simp only [sgnRat_apply]
  split_ifs <;> first | omega | norm_num

private lemma sum_natural_sgnRat_eq_zero :
    ∑ i : Fin 10, ∑ j : Fin 10,
      (if i.val < 8 ∧ j.val < 8 then (0 : ℚ)
       else twoCardWeight i * twoCardWeight j * sgnRat ((i.val : ℤ) - j.val)) = 0 := by
  let F : Fin 10 → Fin 10 → ℚ := fun i j ↦
    if i.val < 8 ∧ j.val < 8 then 0
    else twoCardWeight i * twoCardWeight j * sgnRat ((i.val : ℤ) - j.val)
  have hskew : ∀ i j : Fin 10, F j i = -F i j := by
    intro i j
    simp only [F]
    by_cases hij : i.val < 8 ∧ j.val < 8
    · simp [hij]
    · have hji : ¬(j.val < 8 ∧ i.val < 8) := fun h ↦ hij ⟨h.2, h.1⟩
      have hs : sgnRat ((j.val : ℤ) - i.val) = -sgnRat ((i.val : ℤ) - j.val) := by
        have hneg : (j.val : ℤ) - i.val = -((i.val : ℤ) - j.val) := by ring
        rw [hneg, sgnRat_neg]
      simp only [hij, hji, ↓reduceIte, hs]
      ring
  have hsum : (∑ i : Fin 10, ∑ j : Fin 10, F i j) +
      (∑ i : Fin 10, ∑ j : Fin 10, F j i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hskew i j, add_neg_cancel]
  have hswap : (∑ i : Fin 10, ∑ j : Fin 10, F j i) =
      ∑ i : Fin 10, ∑ j : Fin 10, F i j := Finset.sum_comm
  change (∑ i : Fin 10, ∑ j : Fin 10, F i j) = 0
  linarith

private lemma sum_ten_lt_eight_eq (g : Fin 8 → ℚ) :
    (∑ j : Fin 10, if hj : j.val < 8 then g ⟨j.val, hj⟩ else 0) = ∑ j : Fin 8, g j := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h9 : ¬((Fin.last 9 : Fin 10).val < 8) := by decide
  have h8 : ¬((Fin.last 8 : Fin 9).castSucc.val < 8) := by decide
  simp only [h9, ↓reduceDIte, h8, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma mul_mul_div_cancel (a b c : ℚ) (ha : a ≠ 0) : a * b * (c / a) = b * c := by
  field_simp

private lemma mul_mul_mul_div_cancel (a b c d : ℚ) (ha : a ≠ 0) :
    a * b * c * (d / a) = b * c * d := by
  field_simp

private lemma nonNatural_block_eq (u : Fin 2) (D : BankerStrategy) (j : Fin 8) :
    -(∑ i : Fin 10, if i.val < 8 then
        twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
          nonNaturalDealPayoff u D sgnRat i j
      else 0) =
      ∑ k : Option (Fin 10), bankerEntryWeight u j k * bankerCondExp u (D j k) j k := by
  have hsplit :
      ∀ i : Fin 10,
        (if i.val < 8 then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            nonNaturalDealPayoff u D sgnRat i j
        else 0) =
        (if i.val ≤ 4 + u.val then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            (∑ k : Fin 10, cardWeight k *
              if D j (some k) then
                ∑ l : Fin 10,
                  cardWeight l * sgnRat (modTen (i.val + k.val) - modTen (j.val + l.val))
              else
                sgnRat (modTen (i.val + k.val) - (j.val : ℤ)))
        else 0) +
        (if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            (if D j none then
              ∑ l : Fin 10, cardWeight l * sgnRat ((i.val : ℤ) - modTen (j.val + l.val))
            else
              sgnRat ((i.val : ℤ) - j.val))
        else 0) := by
    intro i
    have hu : u.val < 2 := u.isLt
    by_cases hi8 : i.val < 8
    · by_cases hle : i.val ≤ 4 + u.val
      · have hnot : ¬(5 + u.val ≤ i.val ∧ i.val ≤ 7) := by omega
        simp [hi8, hle, hnot, nonNaturalDealPayoff_def]
      · have hge : 5 + u.val ≤ i.val ∧ i.val ≤ 7 := by omega
        simp [hi8, hle, hge, nonNaturalDealPayoff_def]
    · have hle : ¬(i.val ≤ 4 + u.val) := by omega
      have hge : ¬(5 + u.val ≤ i.val ∧ i.val ≤ 7) := by omega
      simp [hi8, hle, hge]
  simp_rw [hsplit, Finset.sum_add_distrib, neg_add]
  have hsome :
      -(∑ i : Fin 10, if i.val ≤ 4 + u.val then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            (∑ k : Fin 10, cardWeight k *
              if D j (some k) then
                ∑ l : Fin 10,
                  cardWeight l * sgnRat (modTen (i.val + k.val) - modTen (j.val + l.val))
              else
                sgnRat (modTen (i.val + k.val) - (j.val : ℤ)))
        else 0) =
      ∑ k : Fin 10,
        bankerEntryWeight u j (some k) * bankerCondExp u (D j (some k)) j (some k) := by
    have hpull :
        (∑ i : Fin 10, if i.val ≤ 4 + u.val then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            (∑ k : Fin 10, cardWeight k *
              if D j (some k) then
                ∑ l : Fin 10,
                  cardWeight l * sgnRat (modTen (i.val + k.val) - modTen (j.val + l.val))
              else
                sgnRat (modTen (i.val + k.val) - (j.val : ℤ)))
        else 0) =
        ∑ k : Fin 10, ∑ i : Fin 10,
          if i.val ≤ 4 + u.val then
            twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ * cardWeight k *
              (if D j (some k) then
                ∑ l : Fin 10,
                  cardWeight l * sgnRat (modTen (i.val + k.val) - modTen (j.val + l.val))
              else
                sgnRat (modTen (i.val + k.val) - (j.val : ℤ)))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      · simp
    rw [hpull, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hden_ne :
        (∑ i : Fin 10, if i.val ≤ 4 + u.val then twoCardWeight i else 0) ≠ 0 :=
      (sum_twoCardWeight_le_pos u).ne'
    rw [bankerEntryWeight_def, bankerCondExp_some, mul_mul_mul_div_cancel _ _ _ _ hden_ne]
    by_cases hD : D j (some k)
    · simp only [hD, ↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hs : sgnRat (modTen (i.val + k.val) - modTen (j.val + l.val)) =
            -sgnRat (modTen (j.val + l.val) - modTen (i.val + k.val)) := by
          have hneg : modTen (i.val + k.val) - modTen (j.val + l.val) =
              -(modTen (j.val + l.val) - modTen (i.val + k.val)) := by ring
          rw [hneg, sgnRat_neg]
        rw [hs]
        ring
      · simp
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · have hs : sgnRat (modTen (i.val + k.val) - (j.val : ℤ)) =
            -sgnRat ((j.val : ℤ) - modTen (i.val + k.val)) := by
          have hneg : modTen (i.val + k.val) - (j.val : ℤ) =
              -((j.val : ℤ) - modTen (i.val + k.val)) := by ring
          rw [hneg, sgnRat_neg]
        rw [hs]
        ring
      · simp
  have hnone :
      -(∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            (if D j none then
              ∑ l : Fin 10, cardWeight l * sgnRat ((i.val : ℤ) - modTen (j.val + l.val))
            else
              sgnRat ((i.val : ℤ) - j.val))
        else 0) =
      bankerEntryWeight u j none * bankerCondExp u (D j none) j none := by
    have hden_ne :
        (∑ i : Fin 10, if 5 + u.val ≤ i.val ∧ i.val ≤ 7 then twoCardWeight i else 0) ≠ 0 :=
      (sum_twoCardWeight_ge_pos u).ne'
    rw [bankerEntryWeight_def, bankerCondExp_none, mul_mul_div_cancel _ _ _ hden_ne]
    by_cases hD : D j none
    · simp only [hD, ↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hs : sgnRat ((i.val : ℤ) - modTen (j.val + l.val)) =
            -sgnRat (modTen (j.val + l.val) - i.val) := by
          have hneg : (i.val : ℤ) - modTen (j.val + l.val) =
              -(modTen (j.val + l.val) - i.val) := by ring
          rw [hneg, sgnRat_neg]
        rw [hs]
        ring
      · simp
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · have hs : sgnRat ((i.val : ℤ) - j.val) = -sgnRat ((j.val : ℤ) - i.val) := by
          have hneg : (i.val : ℤ) - j.val = -((j.val : ℤ) - i.val) := by ring
          rw [hneg, sgnRat_neg]
        rw [hs]
        ring
      · simp
  rw [hsome, hnone, Fintype.sum_option, add_comm]

/-- Exact linear decomposition of Banker's full-coup expected profit `-fullGameExp u D` as a
positively weighted sum of conditional expectations `bankerCondExp u (D j k) j k` (`main.tex:128`).
-/
theorem fullGameBankerExp_eq_sum_bankerCondExp (u : Fin 2) (D : BankerStrategy) :
    fullGameBankerExp u D =
      ∑ j : Fin 8, ∑ k : Option (Fin 10),
        bankerEntryWeight u j k * bankerCondExp u (D j k) j k := by
  rw [fullGameBankerExp_apply, fullGameExp_def, fullGamePayoff_def]
  have hsplit :
      (∑ i : Fin 10, ∑ j : Fin 10,
        twoCardWeight i * twoCardWeight j *
          if h : i.val < 8 ∧ j.val < 8 then
            nonNaturalDealPayoff u D sgnRat i ⟨j.val, h.2⟩
          else
            sgnRat ((i.val : ℤ) - j.val)) =
      (∑ i : Fin 10, ∑ j : Fin 10,
        if h : i.val < 8 ∧ j.val < 8 then
          twoCardWeight i * twoCardWeight j *
            nonNaturalDealPayoff u D sgnRat i ⟨j.val, h.2⟩
        else 0) +
      (∑ i : Fin 10, ∑ j : Fin 10,
        if i.val < 8 ∧ j.val < 8 then (0 : ℚ)
        else twoCardWeight i * twoCardWeight j * sgnRat ((i.val : ℤ) - j.val)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i.val < 8 ∧ j.val < 8 <;> simp [h]
  rw [hsplit, sum_natural_sgnRat_eq_zero, add_zero]
  have hreindex :
      (∑ i : Fin 10, ∑ j : Fin 10,
        if h : i.val < 8 ∧ j.val < 8 then
          twoCardWeight i * twoCardWeight j *
            nonNaturalDealPayoff u D sgnRat i ⟨j.val, h.2⟩
        else 0) =
      ∑ j : Fin 8, ∑ i : Fin 10,
        if i.val < 8 then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            nonNaturalDealPayoff u D sgnRat i j
        else 0 := by
    rw [Finset.sum_comm]
    have hinner :
        ∀ j : Fin 10,
          (∑ i : Fin 10,
            if h : i.val < 8 ∧ j.val < 8 then
              twoCardWeight i * twoCardWeight j *
                nonNaturalDealPayoff u D sgnRat i ⟨j.val, h.2⟩
            else 0) =
          if hj : j.val < 8 then
            ∑ i : Fin 10,
              if i.val < 8 then
                twoCardWeight i * twoCardWeight j *
                  nonNaturalDealPayoff u D sgnRat i ⟨j.val, hj⟩
              else 0
          else 0 := by
      intro j
      by_cases hj : j.val < 8
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.val < 8 <;> simp [hi]
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp
    simp_rw [hinner]
    exact sum_ten_lt_eight_eq fun j ↦
      ∑ i : Fin 10,
        if i.val < 8 then
          twoCardWeight i * twoCardWeight ⟨j.val, by omega⟩ *
            nonNaturalDealPayoff u D sgnRat i j
        else 0
  rw [hreindex, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ nonNatural_block_eq u D j

/-- Player's entry `fullGameExp u D` in the $2 \times 2^{88}$ payoff matrix expressed directly as
the negated positively weighted sum of conditional expectations `bankerCondExp u (D j k) j k`. -/
theorem fullGameExp_eq_neg_sum_bankerCondExp (u : Fin 2) (D : BankerStrategy) :
    fullGameExp u D =
      -∑ j : Fin 8, ∑ k : Option (Fin 10),
        bankerEntryWeight u j k * bankerCondExp u (D j k) j k := by
  have h := fullGameBankerExp_eq_sum_bankerCondExp u D
  rw [fullGameBankerExp_apply] at h
  linarith

/-- Global maximization of Banker's full-coup expected profit at `bestResponseMatrix u`. -/
theorem bestResponseMatrix_isMax_fullGameBankerExp (u : Fin 2) (D : BankerStrategy) :
    fullGameBankerExp u D ≤ fullGameBankerExp u (bestResponseMatrix u) := by
  rw [fullGameBankerExp_eq_sum_bankerCondExp, fullGameBankerExp_eq_sum_bankerCondExp]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (bestResponseMatrix_isBestResponse_local u j k (D j k)).1
    (bankerEntryWeight_pos u j k).le

/-- Global minimization of Player's full-coup expected profit `fullGameExp u D` at
`bestResponseMatrix u`. -/
theorem bestResponseMatrix_isMin_fullGameExp (u : Fin 2) (D : BankerStrategy) :
    fullGameExp u (bestResponseMatrix u) ≤ fullGameExp u D := by
  have h := bestResponseMatrix_isMax_fullGameBankerExp u D
  rw [fullGameBankerExp_apply, fullGameBankerExp_apply] at h
  linarith

/-- Strict global suboptimality of every Banker strategy `D ≠ bestResponseMatrix u`. -/
theorem fullGameBankerExp_lt_of_ne (u : Fin 2) {D : BankerStrategy}
    (hD : D ≠ bestResponseMatrix u) :
    fullGameBankerExp u D < fullGameBankerExp u (bestResponseMatrix u) := by
  have hex : ∃ j : Fin 8, ∃ k : Option (Fin 10), D j k ≠ bestResponseMatrix u j k := by
    by_contra hall
    push Not at hall
    apply hD
    ext j k
    exact hall j k
  obtain ⟨j₀, k₀, hj₀k₀⟩ := hex
  rw [fullGameBankerExp_eq_sum_bankerCondExp, fullGameBankerExp_eq_sum_bankerCondExp]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (bestResponseMatrix_isBestResponse_local u j k (D j k)).1
      (bankerEntryWeight_pos u j k).le
  · refine ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum ?_ ?_⟩
    · intro k _
      exact mul_le_mul_of_nonneg_left
        (bestResponseMatrix_isBestResponse_local u j₀ k (D j₀ k)).1
        (bankerEntryWeight_pos u j₀ k).le
    · exact ⟨k₀, Finset.mem_univ k₀,
        mul_lt_mul_of_pos_left
          ((bestResponseMatrix_isBestResponse_local u j₀ k₀ (D j₀ k₀)).2 hj₀k₀)
          (bankerEntryWeight_pos u j₀ k₀)⟩

/-- Unique-maximizer characterization for `fullGameBankerExp u`. -/
theorem fullGameBankerExp_eq_bestResponse_iff (u : Fin 2) (D : BankerStrategy) :
    fullGameBankerExp u D = fullGameBankerExp u (bestResponseMatrix u) ↔
      D = bestResponseMatrix u := by
  constructor
  · intro heq
    by_contra hne
    exact (fullGameBankerExp_lt_of_ne u hne).ne heq
  · intro heq
    subst heq
    rfl

/-- Unique-minimizer characterization for `fullGameExp u`. -/
theorem fullGameExp_eq_bestResponse_iff (u : Fin 2) (D : BankerStrategy) :
    fullGameExp u D = fullGameExp u (bestResponseMatrix u) ↔ D = bestResponseMatrix u := by
  have h := fullGameBankerExp_eq_bestResponse_iff u D
  rw [fullGameBankerExp_apply, fullGameBankerExp_apply, neg_inj] at h
  exact h

/-- Best-response optimality of `bestResponseMatrix u` expressed via canonical
`GameTheory.IsBestResponse` and `GameTheory.zeroSumPayoff` on the real-valued two-player
zero-sum game with Banker as minimizing player `0` and Player (`u : Fin 2`) as maximizing
player `1`. -/
theorem bestResponseMatrix_isBestResponse (u : Fin 2) (D : BankerStrategy) :
    GameTheory.IsBestResponse
      (GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)))
      0 (GameTheory.twoPlayerProfile D u) (bestResponseMatrix u) := by
  refine GameTheory.isBestResponse_iff.mpr fun z ↦ ?_
  let z' : BankerStrategy := z
  let b' : GameTheory.twoPlayerSpace BankerStrategy (Fin 2) 0 := bestResponseMatrix u
  have h0_z : Function.update (GameTheory.twoPlayerProfile D u) 0 z 0 = z' :=
    Function.update_self 0 z (GameTheory.twoPlayerProfile D u)
  have h1_z : Function.update (GameTheory.twoPlayerProfile D u) 0 z 1 = u := by
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), GameTheory.twoPlayerProfile_one]
  have h0_b : Function.update (GameTheory.twoPlayerProfile D u) 0 b' 0 = bestResponseMatrix u :=
    Function.update_self 0 b' (GameTheory.twoPlayerProfile D u)
  have h1_b : Function.update (GameTheory.twoPlayerProfile D u) 0 b' 1 = u := by
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), GameTheory.twoPlayerProfile_one]
  change GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)) 0
      (Function.update (GameTheory.twoPlayerProfile D u) 0 z) ≤
    GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)) 0
      (Function.update (GameTheory.twoPlayerProfile D u) 0 b')
  rw [GameTheory.zeroSumPayoff_zero, GameTheory.zeroSumPayoff_zero,
    h0_z, h1_z, h0_b, h1_b, neg_le_neg_iff]
  exact_mod_cast bestResponseMatrix_isMin_fullGameExp u z'

/-- Uniqueness characterization of Banker's best response in `GameTheory.zeroSumPayoff`:
`D'` is a best response against Player's strategy `u` if and only if
`D' = bestResponseMatrix u`. -/
theorem isBestResponse_zeroSumPayoff_iff (u : Fin 2) (D D' : BankerStrategy) :
    GameTheory.IsBestResponse
      (GameTheory.zeroSumPayoff (fun D0 (v : Fin 2) ↦ (fullGameExp v D0 : ℝ)))
      0 (GameTheory.twoPlayerProfile D u) D' ↔ D' = bestResponseMatrix u := by
  constructor
  · intro hbr
    let b' : GameTheory.twoPlayerSpace BankerStrategy (Fin 2) 0 := bestResponseMatrix u
    let d' : GameTheory.twoPlayerSpace BankerStrategy (Fin 2) 0 := D'
    have hle :
        GameTheory.zeroSumPayoff (fun D0 (v : Fin 2) ↦ (fullGameExp v D0 : ℝ)) 0
          (Function.update (GameTheory.twoPlayerProfile D u) 0 b') ≤
        GameTheory.zeroSumPayoff (fun D0 (v : Fin 2) ↦ (fullGameExp v D0 : ℝ)) 0
          (Function.update (GameTheory.twoPlayerProfile D u) 0 d') :=
      (GameTheory.isBestResponse_iff.mp hbr) b'
    have h0_b : Function.update (GameTheory.twoPlayerProfile D u) 0 b' 0 = bestResponseMatrix u :=
      Function.update_self 0 b' (GameTheory.twoPlayerProfile D u)
    have h1_b : Function.update (GameTheory.twoPlayerProfile D u) 0 b' 1 = u := by
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), GameTheory.twoPlayerProfile_one]
    have h0_D : Function.update (GameTheory.twoPlayerProfile D u) 0 d' 0 = D' :=
      Function.update_self 0 d' (GameTheory.twoPlayerProfile D u)
    have h1_D : Function.update (GameTheory.twoPlayerProfile D u) 0 d' 1 = u := by
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), GameTheory.twoPlayerProfile_one]
    rw [GameTheory.zeroSumPayoff_zero, GameTheory.zeroSumPayoff_zero,
      h0_b, h1_b, h0_D, h1_D, neg_le_neg_iff] at hle
    have hle_q : fullGameExp u D' ≤ fullGameExp u (bestResponseMatrix u) := by
      exact_mod_cast hle
    have heq : fullGameExp u D' = fullGameExp u (bestResponseMatrix u) :=
      le_antisymm hle_q (bestResponseMatrix_isMin_fullGameExp u D')
    exact (fullGameExp_eq_bestResponse_iff u D').mp heq
  · intro heq
    subst heq
    exact bestResponseMatrix_isBestResponse u D

end Papers.arxiv_2107_00198
