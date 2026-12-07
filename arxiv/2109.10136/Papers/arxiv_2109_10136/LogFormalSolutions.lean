module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2109_10136.LaurentRemainder
public import Papers.arxiv_2109_10136.NonExplicitRational
public import Papers.arxiv_2109_10136.ShidlovskyMultiplicity

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Logarithmic-Laurent Local Solutions and Multiplicity Application Helpers

Constructs formal power-series and logarithmic-Laurent (`LogLaurent`) local solutions for the
unipotent Fuchsian differential system `Y' = A Y` with simple poles at `{0, 1}` under standard
Lean axioms, proves the multipoint Shidlovsky multiplicity estimate
(`multipoint_multiplicity_le_N`), residue descent for linear independence, and logarithmic
remainder lower bounds at `z = 1`.

## Main declarations

* `Papers.arxiv_2109_10136.maxActiveRow`, `Papers.arxiv_2109_10136.multShiftedCoeff`,
  `Papers.arxiv_2109_10136.evalShiftedQ`: maximal active row `b` and `Q^{[p]}_{k, i}(z₀)`.
* `Papers.arxiv_2109_10136.evalShiftedQ_maxActiveRow_add_eq_zero`,
  `Papers.arxiv_2109_10136.det_shiftedQ_submatrix_eq_zero`: top-row `b + h` vanishing
  (illustrating why full `(b + h + 1) × (b + h + 1)` invertibility fails in general, as discussed
  in `siegel_arxiv_v3.tex`, Section 4.5 and Remark 1).
* `Papers.arxiv_2109_10136.multipoint_multiplicity_le_N`,
  `Papers.arxiv_2109_10136.ratFunc_residue_descent`: multipoint multiplicity bound and residue
  descent lemma.
* `Papers.arxiv_2109_10136.multSysMatrix`, `Papers.arxiv_2109_10136.gSolPS`,
  `Papers.arxiv_2109_10136.yZ0PS`, `Papers.arxiv_2109_10136.rem_at_one_order_ge`: formal
  power-series and divided-power logarithmic-Laurent solutions at `z₀`, `1`, `0`, and `∞`.

## Source correspondence

* `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`, Section 4.5, Proposition 3 and Remark 1,
  lines 1470–1735).

## Formalization notes

None.
-/

public section

open scoped Polynomial LaurentSeries PowerSeries Matrix

namespace Papers.arxiv_2109_10136

/-! ## Part 1: `maxActiveRow`, `evalShiftedQ`, and Row `b + h` Vanishing -/

/-- Maximal active row index `b ∈ {1, …, a}` where some `j ∈ {0, …, n}` has `c b j ≠ 0`. -/
def maxActiveRow (a n : ℕ) (c : ℕ → ℕ → ℤ) : ℕ :=
  ((Finset.Icc 1 a).filter fun i ↦ ((Finset.range (n + 1)).filter fun j ↦ c i j ≠ 0).Nonempty).sup
    (id : ℕ → ℕ)

/-- Definitional formula for `maxActiveRow`. -/
theorem maxActiveRow_def (a n : ℕ) (c : ℕ → ℕ → ℤ) :
    maxActiveRow a n c = ((Finset.Icc 1 a).filter fun i ↦
      ((Finset.range (n + 1)).filter fun j ↦ c i j ≠ 0).Nonempty).sup (id : ℕ → ℕ) := by rfl

/-- Characterization of `maxActiveRow` via `sSup` on `ℕ`. -/
theorem maxActiveRow_eq_sSup (a n : ℕ) (c : ℕ → ℕ → ℤ) : maxActiveRow a n c =
    sSup {i : ℕ | i ∈ Finset.Icc 1 a ∧ ∃ j ∈ Finset.range (n + 1), c i j ≠ 0} := by
  let S := (Finset.Icc 1 a).filter fun i ↦
    ((Finset.range (n + 1)).filter fun j ↦ c i j ≠ 0).Nonempty
  have hset : (S : Set ℕ) = {i | i ∈ Finset.Icc 1 a ∧ ∃ j ∈ Finset.range (n + 1), c i j ≠ 0} :=
    by ext i; simp [S, Finset.filter_nonempty_iff]
  rw [← hset, maxActiveRow_def]; change S.sup (id : ℕ → ℕ) = sSup (S : Set ℕ)
  rcases S.eq_empty_or_nonempty with hS | hS; · simp [hS]
  rw [← Finset.sup'_eq_sup hS, Finset.sup'_eq_csSup_image, Set.image_id]

/-- Upper bound `maxActiveRow a n c ≤ a`. -/
theorem maxActiveRow_le (a n : ℕ) (c : ℕ → ℕ → ℤ) : maxActiveRow a n c ≤ a :=
  Finset.sup_le fun _ hi ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2

/-- If `c i j ≠ 0` for `1 ≤ i ≤ a` and `j ≤ n`, then `i ≤ maxActiveRow a n c`. -/
theorem le_maxActiveRow {a n : ℕ} {c : ℕ → ℕ → ℤ} {i j : ℕ}
    (hi1 : 1 ≤ i) (hia : i ≤ a) (hjn : j ≤ n) (hcij : c i j ≠ 0) : i ≤ maxActiveRow a n c :=
  Finset.le_sup (f := (id : ℕ → ℕ)) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hia⟩,
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjn), hcij⟩⟩⟩)

/-- Nontriviality of `c` yields `1 ≤ maxActiveRow a n c` and a nonzero entry in that row. -/
theorem exists_coeff_maxActiveRow_ne_zero {a n : ℕ} {c : ℕ → ℕ → ℤ}
    (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0) :
    1 ≤ maxActiveRow a n c ∧ ∃ j ∈ Finset.range (n + 1), c (maxActiveRow a n c) j ≠ 0 := by
  let S := (Finset.Icc 1 a).filter fun i ↦
    ((Finset.range (n + 1)).filter fun j ↦ c i j ≠ 0).Nonempty
  obtain ⟨i₀, hi₀I, j₀, hj₀, hcj₀⟩ := hc
  obtain ⟨b, hbS, hsup⟩ := Finset.exists_mem_eq_sup S
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀I, ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, hcj₀⟩⟩⟩⟩ (id : ℕ → ℕ)
  rw [maxActiveRow_def]; change 1 ≤ S.sup id ∧ ∃ j ∈ Finset.range (n + 1), c (S.sup id) j ≠ 0
  rw [hsup]; obtain ⟨hbI, j, hj⟩ := Finset.mem_filter.mp hbS
  exact ⟨(Finset.mem_Icc.mp hbI).1, j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩

/-- Positivity `1 ≤ maxActiveRow a n c` for nontrivial `c`. -/
theorem one_le_maxActiveRow {a n : ℕ} {c : ℕ → ℕ → ℤ}
    (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0) :
    1 ≤ maxActiveRow a n c := (exists_coeff_maxActiveRow_ne_zero hc).1

/-- Nonvanishing `polyP n c (maxActiveRow a n c) ≠ 0` for nontrivial `c`. -/
theorem polyP_maxActiveRow_ne_zero {a n : ℕ} {c : ℕ → ℕ → ℤ}
    (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0) :
    polyP n c (maxActiveRow a n c) ≠ 0 := by
  obtain ⟨_, j, hj, hcj⟩ := exists_coeff_maxActiveRow_ne_zero hc
  intro h0; have hcoeff : (polyP n c (maxActiveRow a n c)).coeff j = 0 := by simp [h0]
  rw [polyP_def, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq', hj, ↓reduceIte] at hcoeff; exact hcj hcoeff

/-- Vanishing of `c i j` for `maxActiveRow a n c < i ≤ a` and `j ≤ n`. -/
theorem coeff_eq_zero_of_maxActiveRow_lt {a n : ℕ} {c : ℕ → ℕ → ℤ} {i j : ℕ}
    (hbi : maxActiveRow a n c < i) (hia : i ≤ a) (hjn : j ≤ n) : c i j = 0 := by
  by_contra hne; exact (not_le_of_gt hbi) (le_maxActiveRow (by omega) hia hjn hne)

/-- Vanishing of `polyP n c i` for `maxActiveRow a n c < i ≤ a`. -/
theorem polyP_eq_zero_of_maxActiveRow_lt {a n : ℕ} {c : ℕ → ℕ → ℤ} {i : ℕ}
    (hbi : maxActiveRow a n c < i) (hia : i ≤ a) : polyP n c i = 0 := by
  rw [polyP_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [coeff_eq_zero_of_maxActiveRow_lt hbi hia (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    Polynomial.monomial_zero_right]

/-- Shifted rational initial coefficient table for `Q^{[p]}_{i + p}(z)`. -/
def multShiftedCoeff (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) : ℚ :=
  if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
    (c (i' - p) (j' - rn) : ℚ) * (-1 : ℚ) ^ p * ((i' - p).ascFactorial p : ℚ) else 0

/-- Definitional formula for `multShiftedCoeff`. -/
theorem multShiftedCoeff_def (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' j' : ℕ) :
    multShiftedCoeff a n rn p c i' j' =
      if p + 1 ≤ i' ∧ i' ≤ a + p ∧ rn ≤ j' ∧ j' ≤ rn + n then
        (c (i' - p) (j' - rn) : ℚ) * (-1 : ℚ) ^ p * ((i' - p).ascFactorial p : ℚ) else 0 := by rfl

/-- Evaluation at `z₀ ∈ ℂ` of the shifted rational recurrence function `Q^{[p]}_{k, i}(z₀)`. -/
noncomputable def evalShiftedQ (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ)
    (k i : ℕ) (z₀ : ℂ) : ℂ :=
  if i = 0 then evalDiffZero (a + h) (rn + n) α₀ α₁ (multShiftedCoeff a n rn p c) k z₀
  else evalDiffPos (a + h) (rn + n) (multShiftedCoeff a n rn p c) k i z₀

/-- Definitional formula for `evalShiftedQ`. -/
theorem evalShiftedQ_def (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k i : ℕ) (z₀ : ℂ) :
    evalShiftedQ a h n rn p α₀ α₁ c k i z₀ =
      if i = 0 then evalDiffZero (a + h) (rn + n) α₀ α₁ (multShiftedCoeff a n rn p c) k z₀
      else evalDiffPos (a + h) (rn + n) (multShiftedCoeff a n rn p c) k i z₀ := by rfl

/-- At `i = 0`, `evalShiftedQ` reduces to `evalDiffZero`. -/
@[simp] theorem evalShiftedQ_zero (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k : ℕ) (z₀ : ℂ) :
    evalShiftedQ a h n rn p α₀ α₁ c k 0 z₀ =
      evalDiffZero (a + h) (rn + n) α₀ α₁ (multShiftedCoeff a n rn p c) k z₀ := by
  simp [evalShiftedQ]

/-- At `1 ≤ i`, `evalShiftedQ` reduces to `evalDiffPos`. -/
theorem evalShiftedQ_pos (a h n rn p : ℕ) (α₀ α₁ : ℤ) (c : ℕ → ℕ → ℤ) (k : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (z₀ : ℂ) : evalShiftedQ a h n rn p α₀ α₁ c k i z₀ =
      evalDiffPos (a + h) (rn + n) (multShiftedCoeff a n rn p c) k i z₀ := by
  rw [evalShiftedQ_def, ite_eq_right_iff.mpr fun h0 ↦ by omega]

private lemma multShiftedCoeff_eq_of_maxActiveRow (a n rn p : ℕ) (c : ℕ → ℕ → ℤ) :
    multShiftedCoeff a n rn p c = multShiftedCoeff (maxActiveRow a n c) n rn p c := by
  have hba := maxActiveRow_le a n c; funext i' j'; rw [multShiftedCoeff_def, multShiftedCoeff_def]
  split_ifs with h1 h2; · rfl
  · obtain ⟨_, _, _, _⟩ := h1
    rw [coeff_eq_zero_of_maxActiveRow_lt (a := a) (n := n) (c := c) (by omega) (by omega)
      (by omega)]; simp
  · exfalso; omega
  · rfl

private lemma initPoly_eq_zero_of_row_zero {N : ℕ} {c' : ℕ → ℕ → ℚ} {i : ℕ}
    (hz : ∀ j ≤ N, c' i j = 0) : initPoly N c' i = 0 := by
  rw [initPoly_def]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hz j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Polynomial.monomial_zero_right]

private lemma clearedPolyPos_eq_zero_of_support_le (A N B : ℕ) (c' : ℕ → ℕ → ℚ)
    (hsupp : ∀ i', B < i' → i' ≤ A → ∀ j' ≤ N, c' i' j' = 0) :
    ∀ k : ℕ, ∀ {i : ℕ}, B < i → clearedPolyPos A N c' k i = 0
  | 0, _, _ => clearedPolyPos_zero_left A N c' _
  | 1, i, hBi => if hiA : i ≤ A then by
      rw [clearedPolyPos_one A N c' (by omega) hiA]
      exact initPoly_eq_zero_of_row_zero (hsupp i hBi hiA)
    else clearedPolyPos_eq_zero_of_gt A N c' 1 (not_le.mp hiA)
  | k + 2, i, hBi => if hiA : i ≤ A then by
      rw [clearedPolyPos_succ A N c' (by omega) (by omega) hiA,
        clearedPolyPos_eq_zero_of_support_le A N B c' hsupp (k + 1) hBi,
        clearedPolyPos_eq_zero_of_support_le A N B c' hsupp (k + 1) (by omega : B < i + 1)]; simp
    else clearedPolyPos_eq_zero_of_gt A N c' (k + 2) (not_le.mp hiA)

private lemma clearedPolyPos_truncate_bound {A B N : ℕ} (hBA : B ≤ A) (c' : ℕ → ℕ → ℚ)
    (hsupp : ∀ i', B < i' → i' ≤ A → ∀ j' ≤ N, c' i' j' = 0) :
    ∀ k i : ℕ, clearedPolyPos A N c' k i = clearedPolyPos B N c' k i
  | 0, _ => by simp
  | 1, i => by
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    by_cases hiB : i ≤ B
    · rw [clearedPolyPos_one A N c' (by omega) (hiB.trans hBA),
        clearedPolyPos_one B N c' (by omega) hiB]
    · rw [clearedPolyPos_eq_zero_of_support_le A N B c' hsupp 1 (not_le.mp hiB),
        clearedPolyPos_eq_zero_of_gt B N c' 1 (not_le.mp hiB)]
  | k + 2, i => by
    rcases eq_or_ne i 0 with rfl | hi0; · simp
    by_cases hiB : i ≤ B
    · rw [clearedPolyPos_succ A N c' (by omega) (by omega) (hiB.trans hBA),
        clearedPolyPos_succ B N c' (by omega) (by omega) hiB,
        clearedPolyPos_truncate_bound hBA c' hsupp (k + 1) i,
        clearedPolyPos_truncate_bound hBA c' hsupp (k + 1) (i + 1)]
    · rw [clearedPolyPos_eq_zero_of_support_le A N B c' hsupp (k + 2) (not_le.mp hiB),
        clearedPolyPos_eq_zero_of_gt B N c' (k + 2) (not_le.mp hiB)]

private lemma clearedPolyZero_truncate_bound {A B N : ℕ} (h1B : 1 ≤ B) (hBA : B ≤ A)
    (α₀ α₁ : ℤ) (c' : ℕ → ℕ → ℚ) (hsupp : ∀ i', B < i' → i' ≤ A → ∀ j' ≤ N, c' i' j' = 0) :
    ∀ k : ℕ, clearedPolyZero A N α₀ α₁ c' k = clearedPolyZero B N α₀ α₁ c' k
  | 0 => by simp | 1 => by simp
  | k + 2 => by
    rw [clearedPolyZero_succ A N α₀ α₁ c' (by omega),
      clearedPolyZero_succ B N α₀ α₁ c' (by omega),
      clearedPolyZero_truncate_bound h1B hBA α₀ α₁ c' hsupp (k + 1),
      clearedPolyPos_truncate_bound hBA c' hsupp (k + 1) 1]

/-- Vanishing of `evalShiftedQ` above `maxActiveRow a n c + p`. -/
theorem evalShiftedQ_eq_zero_of_maxActiveRow_add_lt (a h n rn p : ℕ) (α₀ α₁ : ℤ)
    (c : ℕ → ℕ → ℤ) (k : ℕ) {i : ℕ} (hi : maxActiveRow a n c + p < i) (z₀ : ℂ) :
    evalShiftedQ a h n rn p α₀ α₁ c k i z₀ = 0 := by
  rw [evalShiftedQ_pos a h n rn p α₀ α₁ c k (by omega) z₀, evalDiffPos_def,
    multShiftedCoeff_eq_of_maxActiveRow a n rn p c]
  have hsupp : ∀ i', maxActiveRow a n c + p < i' → i' ≤ a + h → ∀ j' ≤ rn + n,
      multShiftedCoeff (maxActiveRow a n c) n rn p c i' j' = 0 := fun i' hi' _ _ _ ↦ by
    simp [multShiftedCoeff_def, show ¬ i' ≤ maxActiveRow a n c + p by omega]
  rw [clearedPolyPos_eq_zero_of_support_le (a + h) (rn + n) (maxActiveRow a n c + p) _ hsupp k hi]
  simp

/-- Invariance of `evalShiftedQ` under replacing `a` by `b = maxActiveRow a n c` when `p ≤ h`. -/
theorem evalShiftedQ_eq_of_maxActiveRow {a h n rn p : ℕ} (hp : p ≤ h) (α₀ α₁ : ℤ)
    {c : ℕ → ℕ → ℤ} (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0)
    (k i : ℕ) (z₀ : ℂ) : evalShiftedQ a h n rn p α₀ α₁ c k i z₀ =
      evalShiftedQ (maxActiveRow a n c) h n rn p α₀ α₁ c k i z₀ := by
  set b := maxActiveRow a n c
  have hb1 : 1 ≤ b := one_le_maxActiveRow hc; have hba : b ≤ a := maxActiveRow_le a n c
  have hsupp : ∀ i', b + h < i' → i' ≤ a + h → ∀ j' ≤ rn + n,
      multShiftedCoeff b n rn p c i' j' = 0 :=
    fun i' hi' _ _ _ ↦ by simp [multShiftedCoeff_def, show ¬ i' ≤ b + p by omega]
  simp only [evalShiftedQ_def, multShiftedCoeff_eq_of_maxActiveRow a n rn p c]
  split_ifs with hi0
  · simp only [evalDiffZero_def]
    rw [clearedPolyZero_truncate_bound (by omega) (by omega) α₀ α₁ _ hsupp k]
  · simp only [evalDiffPos_def]; rw [clearedPolyPos_truncate_bound (by omega) _ hsupp k i]

private lemma coeff_clearedPolyPos_top_eq (B N : ℕ) (hB : 1 ≤ B) (c' : ℕ → ℕ → ℚ) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ j : ℕ, (clearedPolyPos B N c' k B).coeff j =
      (initPoly N c' B).coeff j * ∏ m ∈ Finset.range (k - 1), ((j : ℚ) - (m : ℚ)) := by
  intro k hk; obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩; clear hk
  induction d with
  | zero => intro j; rw [clearedPolyPos_one B N c' hB le_rfl]; simp
  | succ d ih =>
    intro j; rw [coeff_clearedPolyPos_succ B N c' (by omega) hB le_rfl j,
      clearedPolyPos_eq_zero_of_gt B N c' (d + 1) (Nat.lt_succ_self B),
      Polynomial.coeff_zero, sub_zero, ih j]
    simp only [Nat.add_sub_cancel, Finset.prod_range_succ]; ring

/-- For every `p ≤ h` and `k ≥ rn + n + 2`, row `i = maxActiveRow a n c + h` of `evalShiftedQ`
vanishes identically. -/
theorem evalShiftedQ_maxActiveRow_add_eq_zero {a h n rn p : ℕ} (hp : p ≤ h) (α₀ α₁ : ℤ)
    {c : ℕ → ℕ → ℤ} (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0)
    {k : ℕ} (hk : rn + n + 2 ≤ k) (z₀ : ℂ) :
    evalShiftedQ a h n rn p α₀ α₁ c k (maxActiveRow a n c + h) z₀ = 0 := by
  rcases lt_or_eq_of_le hp with hlt | rfl
  · exact evalShiftedQ_eq_zero_of_maxActiveRow_add_lt a h n rn p α₀ α₁ c k (by omega) z₀
  · rw [evalShiftedQ_eq_of_maxActiveRow le_rfl α₀ α₁ hc]
    set b := maxActiveRow a n c; have hb1 : 1 ≤ b := one_le_maxActiveRow hc
    rw [evalShiftedQ_pos b p n rn p α₀ α₁ c k (by omega) z₀, evalDiffPos_def]
    have hzero : clearedPolyPos (b + p) (rn + n) (multShiftedCoeff b n rn p c) k (b + p) = 0 := by
      ext j; rw [Polynomial.coeff_zero,
        coeff_clearedPolyPos_top_eq (b + p) (rn + n) (by omega) _ (by omega : 1 ≤ k) j]
      by_cases hj : j ≤ rn + n
      · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self (j : ℚ)), mul_zero]
      · rw [coeff_initPoly, ite_eq_right_iff.mpr fun hle ↦ (hj hle).elim, zero_mul]
    rw [hzero, Polynomial.map_zero, Polynomial.eval_zero, zero_div]

/-- Every `(b + h + 1) × (b + h + 1)` scaled submatrix of `evalShiftedQ` with `p_j ≤ h` and
`k_j ≥ rn + n + 2` has determinant `0`. -/
theorem det_shiftedQ_submatrix_eq_zero {a h n rn : ℕ} (α₀ α₁ : ℤ) {c : ℕ → ℕ → ℤ}
    (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0)
    (scale : ℕ → ℕ → ℂ) (z₀ : ℂ) (p_col k_col : Fin (maxActiveRow a n c + h + 1) → ℕ)
    (hp : ∀ j, p_col j ≤ h) (hk : ∀ j, rn + n + 2 ≤ k_col j) :
    (Matrix.of fun i j : Fin (maxActiveRow a n c + h + 1) ↦
      scale (p_col j) (k_col j) *
        evalShiftedQ a h n rn (p_col j) α₀ α₁ c (k_col j) i.val z₀).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨maxActiveRow a n c + h, Nat.lt_succ_self _⟩ fun j ↦ ?_
  simp [evalShiftedQ_maxActiveRow_add_eq_zero (hp j) α₀ α₁ hc (hk j) z₀]

/-! ## Part 2: Non-Vacuous Multipoint Multiplicity Estimate and Residue Descent -/

/-- Bridge between `Module ℂ LogLaurent` `HSMul` and `Polynomial.smul` in finite sums. -/
lemma sum_module_smul_eq_sum_smul_ll {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → LogLaurent) :
    ∑ i ∈ s, @HSMul.hSMul ℂ LogLaurent LogLaurent
      (@instHSMul ℂ LogLaurent (inferInstance : Module ℂ LogLaurent).toSMul) (c i) (f i) =
    ∑ i ∈ s, c i • f i := Finset.sum_congr rfl fun i _ ↦ by
  ext k n; rw [coeff_smul_logLaurent, AddMonoidAlgebra.coeff_smul_apply]

/-- Equivalence for `LinearIndependent ℂ` in `LogLaurent` avoiding the `Module` diamond. -/
lemma linearIndependent_logLaurent_iff {ι : Type*} [Fintype ι] (R : ι → LogLaurent) :
    LinearIndependent ℂ R ↔ ∀ g : ι → ℂ, (∑ i : ι, g i • R i) = 0 → ∀ i, g i = 0 := by
  have h := @Fintype.linearIndependent_iff ι ℂ LogLaurent _ _ _ R _
  refine ⟨fun hli g hg i ↦ h.mp hli g (by rw [sum_module_smul_eq_sum_smul_ll]; exact hg) i,
    fun h0 ↦ h.mpr fun g hg ↦ h0 g (by rw [← sum_module_smul_eq_sum_smul_ll]; exact hg)⟩

private lemma sum_neg_ll {ι : Type*} (s : Finset ι) (f : ι → LogLaurent) :
    ∑ i ∈ s, -(f i) = -(∑ i ∈ s, f i) := by
  ext k n; simp

private lemma mem_span_range_of_fundamental {N : ℕ} (v : Fin N → LaurentSeries ℂ)
    (ZM : Matrix (Fin N) (Fin N) LogLaurent) (y : Fin N → LogLaurent) (c₀ : Fin N → ℂ)
    (hc₀ : ∀ i, y i = ∑ r, c₀ r • ZM i r) :
    (∑ i, Polynomial.C (v i) * y i) ∈
      Submodule.span ℂ (Set.range fun r ↦ ∑ i, Polynomial.C (v i) * ZM i r) := by
  have hR_eq : (∑ i, Polynomial.C (v i) * y i) =
      ∑ r, c₀ r • (∑ i, Polynomial.C (v i) * ZM i r) := by
    trans ∑ i, ∑ r, Polynomial.C (v i) * (algebraMap ℂ LogLaurent (c₀ r) * ZM i r)
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hc₀ i, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
          rw [← algebraMap_mul_eq_smul_logLaurent]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← algebraMap_mul_eq_smul_logLaurent]
      change _ = algebraMap ℂ LogLaurent (c₀ r) * ∑ i, _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hR_eq, ← sum_module_smul_eq_sum_smul_ll]
  exact Submodule.sum_mem _ fun r _ ↦
    Submodule.smul_mem _ (c₀ r) (Submodule.subset_span (Set.mem_range_self r))

private lemma sum_fin_dite_const {d μ : ℕ} (hd : d ≤ μ) (m : Fin d → ℤ) (c₀ : ℤ) :
    (∑ j : Fin μ, if hj : j.val < d then m ⟨j.val, hj⟩ else c₀) =
      (∑ k : Fin d, m k) + ((μ - d : ℕ) : ℤ) * c₀ := by
  let e : Fin d ⊕ Fin (μ - d) ≃ Fin μ := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have h1 : (∑ k : Fin d, if hj : (e (Sum.inl k)).val < d then m ⟨_, hj⟩ else c₀) = ∑ k, m k :=
    Finset.sum_congr rfl fun k _ ↦ by simp [show (e (Sum.inl k)).val = k.val by simp [e], k.isLt]
  have h2 : (∑ k : Fin (μ - d), if hj : (e (Sum.inr k)).val < d then m ⟨_, hj⟩ else c₀) =
      ((μ - d : ℕ) : ℤ) * c₀ := by
    trans ∑ _k : Fin (μ - d), c₀
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp [show (e (Sum.inr k)).val = d + k.val by simp [e], show ¬ d + k.val < d by omega]
    · simp
  rw [h1, h2]

private lemma apply_wronskian_of_ode {D : @Derivation ℂ LogLaurent LogLaurent _ _ _ _ _
    Algebra.toModule} {μ' : ℕ} (c_coeff f : Fin (μ' + 1) → LogLaurent)
    (hode : ∀ j, (D : LogLaurent → LogLaurent)^[μ' + 1] (f j) =
      ∑ r : Fin (μ' + 1), c_coeff r * (D : LogLaurent → LogLaurent)^[r.val] (f j)) :
    D (D.wronskian f) = c_coeff (Fin.last μ') * D.wronskian f := by
  have hw := D.apply_wronskian_of_linear_ode (fun r ↦ -c_coeff r) f fun j ↦ by
    rw [show (∑ r : Fin (μ' + 1), -c_coeff r * (D : LogLaurent → LogLaurent)^[r.val] (f j)) =
      -(∑ r : Fin (μ' + 1), c_coeff r * (D : LogLaurent → LogLaurent)^[r.val] (f j)) from by
        rw [← sum_neg_ll]; exact Finset.sum_congr rfl fun r _ ↦ by ring, hode j]; ring
  rw [hw]; ring

private lemma le_logOrder_comb {N : ℕ} (v : Fin N → LaurentSeries ℂ)
    (ZM : Matrix (Fin N) (Fin N) LogLaurent) {m₀ : ℤ}
    (hv : ∀ i, (m₀ : WithTop ℤ) ≤ (v i).orderTop)
    (hZ : ∀ i r, ((0 : ℤ) : WithTop ℤ) ≤ logOrder (ZM i r)) (c : Fin N → ℂ) :
    (m₀ : WithTop ℤ) ≤ logOrder (∑ r, c r • (∑ i, Polynomial.C (v i) * ZM i r)) :=
  le_logOrder_sum Finset.univ _ fun r _ ↦ by
    rw [← algebraMap_mul_eq_smul_logLaurent]
    exact (zero_add (m₀ : WithTop ℤ)).symm.trans_le ((add_le_add (zero_le_logOrder_algebraMap _)
      (le_logOrder_sum Finset.univ _ fun i _ ↦ by
        have hP : (m₀ : WithTop ℤ) ≤ logOrder (Polynomial.C (v i)) := by
          rw [logOrder_C]; exact hv i
        simpa using (add_le_add hP (hZ i r)).trans (logOrder_mul_ge _ _))).trans
      (logOrder_mul_ge _ _))

/-- Multiplicity estimate using `1 ≤ orderTop (laurentAtInfty (A i j))` at `∞`. -/
theorem multipoint_multiplicity_le_N {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (RatFunc ℂ)) (htri : ∀ i j : Fin N, i ≤ j → A i j = 0)
    (S_sing : Finset ℂ) (hpoles_fin : ∀ i j : Fin N, ∀ σ ∉ S_sing, (A i j).denom.eval σ ≠ 0)
    (hsimple : ∀ i j : Fin N, ∀ σ ∈ S_sing, ((RatFunc.X - RatFunc.C σ) * A i j).denom.eval σ ≠ 0)
    (hpoles_inf : ∀ i j : Fin N, (1 : WithTop ℤ) ≤ (laurentAtInfty (A i j)).orderTop)
    (P : Fin N → ℂ[X]) (hP_ne : ∃ i : Fin N, P i ≠ 0) (δ : ℕ)
    (hdegP : ∀ i : Fin N, (P i).natDegree ≤ δ) (S_fin : Finset ℂ) (d_fin : ℂ → ℕ)
    (y_fin : ∀ σ : ℂ, Fin (d_fin σ) → Fin N → LogLaurent) (m_fin : ∀ σ : ℂ, Fin (d_fin σ) → ℤ)
    (hy_fin_sol : ∀ σ ∈ S_fin, ∀ (j : Fin (d_fin σ)) (i : Fin N),
      logDeriv (y_fin σ j i) =
        ∑ k : Fin N, Polynomial.C (laurentAtFinite σ (A i k)) * y_fin σ j k)
    (hR_fin_li : ∀ σ ∈ S_fin, LinearIndependent ℂ (fun j : Fin (d_fin σ) ↦ ∑ i : Fin N,
      Polynomial.C (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_fin σ j i))
    (hm_fin_ord : ∀ σ ∈ S_fin, ∀ j : Fin (d_fin σ), (m_fin σ j : WithTop ℤ) ≤
      logOrder (∑ i : Fin N,
        Polynomial.C (laurentAtFinite σ (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_fin σ j i))
    (d_inf : ℕ) (y_inf : Fin d_inf → Fin N → LogLaurent) (m_inf : Fin d_inf → ℤ)
    (hy_inf_sol : ∀ (j : Fin d_inf) (i : Fin N),
      inftyDeriv (y_inf j i) = ∑ k : Fin N, Polynomial.C (laurentAtInfty (A i k)) * y_inf j k)
    (hR_inf_li : LinearIndependent ℂ (fun j : Fin d_inf ↦
      ∑ i : Fin N, Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_inf j i))
    (hm_inf_ord : ∀ j : Fin d_inf, (m_inf j : WithTop ℤ) ≤ logOrder (∑ i : Fin N,
      Polynomial.C (laurentAtInfty (algebraMap ℂ[X] (RatFunc ℂ) (P i))) * y_inf j i)) :
    (∑ σ ∈ S_fin, ∑ j : Fin (d_fin σ), m_fin σ j) + (∑ j : Fin d_inf, m_inf j) ≤
      (((N - d_inf) * δ : ℕ) : ℤ) + (((N * (N - 1) / 2) * (S_sing ∪ S_fin).card : ℕ) : ℤ) := by
  classical
  let v₀ : Fin N → RatFunc ℂ := fun i ↦ algebraMap ℂ[X] (RatFunc ℂ) (P i)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ let ⟨i₀, hi₀⟩ := hP_ne
    hi₀ ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mp (congrFun h0 i₀))
  obtain ⟨μ, hμ_pos, hμN, hli_row, a, hrel⟩ := exists_minimal_rowVec_relation A v₀ hv₀_ne
  obtain ⟨μ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hμ_pos.ne'
  set μ := μ' + 1; let r_top : RatFunc ℂ := a (Fin.last μ')
  obtain ⟨S_res, _, hS_res_sum⟩ := sum_ratFuncRes_eq_zero r_top
  let S_all : Finset ℂ := (S_sing ∪ S_fin) ∪ S_res
  have hS_union_sub : S_sing ∪ S_fin ⊆ S_all := Finset.subset_union_left
  have hsum_res : (∑ σ ∈ S_all, ratFuncResFinite r_top σ) + ratFuncResInfty r_top = 0 :=
    hS_res_sum S_all Finset.subset_union_right
  have hfin : ∀ σ : ℂ, ∃ n : ℤ, ratFuncResFinite r_top σ = (n : ℂ) ∧
      (σ ∈ S_fin → d_fin σ ≤ μ ∧
        (∑ j : Fin (d_fin σ), m_fin σ j) - ((μ * (μ - 1) / 2 : ℕ) : ℤ) ≤ n) ∧
      (σ ∉ S_fin → σ ∈ S_sing → -((μ * (μ - 1) / 2 : ℕ) : ℤ) ≤ n) ∧
      (σ ∉ S_sing ∪ S_fin → (0 : ℤ) ≤ n) := by
    intro σ
    let B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
      Matrix.of fun i j ↦ laurentAtFinite σ (A i j)
    have hordB : ∀ i j, ((-1 : ℤ) : WithTop ℤ) ≤ (B i j).orderTop := fun i j ↦
      if hσ : σ ∈ S_sing then
        neg_one_le_orderTop_laurentAtFinite_of_simple_pole (hsimple i j σ hσ)
      else le_trans (by decide : ((-1 : ℤ) : WithTop ℤ) ≤ 0)
        (zero_le_orderTop_laurentAtFinite_of_eval_ne_zero (hpoles_fin i j σ hσ))
    obtain ⟨Z, hZ_sol, hZ_ord, hZ_reg⟩ :=
      exists_lowerUnitriangular_sol_log B (fun i j hij ↦ by simp [B, htri i j hij]) hordB
    have hZ_sol' : ∀ i j, logDeriv ((Z : Matrix (Fin N) (Fin N) LogLaurent) i j) =
        ∑ k, Polynomial.C (laurentAtFinite σ (A i k)) *
          (Z : Matrix (Fin N) (Fin N) LogLaurent) k j := fun i j ↦ by simpa [B] using hZ_sol i j
    have hD_φ : ∀ r, logDeriv (Polynomial.C (laurentAtFinite σ r)) =
        Polynomial.C (laurentAtFinite σ (ratFuncDeriv r)) := fun r ↦ by
      rw [logDeriv_C, laurentAtFinite_ratFuncDeriv]
    obtain ⟨hode, hex_ext⟩ := exists_basis_from_rowVec hD_φ logDeriv_mul logDeriv_algebraMap
      (fun hf ↦ wronskian_logDeriv_ne_zero hf) hli_row hrel hZ_sol'
    let F : Fin N → LogLaurent := fun r ↦
      ∑ i, Polynomial.C (laurentAtFinite σ (v₀ i)) * (Z : Matrix (Fin N) (Fin N) LogLaurent) i r
    have h_ord_comb (c : Fin N → ℂ) : ((0 : ℤ) : WithTop ℤ) ≤ logOrder (∑ r, c r • F r) :=
      le_logOrder_comb _ _ (fun i ↦ zero_le_orderTop_laurentAtFinite_algebraMap σ (P i)) hZ_ord c
    have h_wronsk_op (c : Fin μ → Fin N → ℂ) := apply_wronskian_of_ode (D := logDeriv)
      (fun k ↦ Polynomial.C (laurentAtFinite σ (a k)))
      (fun j ↦ ∑ r, c j r • F r) fun j ↦ hode (c j)
    by_cases hσ_in : σ ∈ S_fin
    · let Rσ : Fin (d_fin σ) → LogLaurent :=
        fun j ↦ ∑ i, Polynomial.C (laurentAtFinite σ (v₀ i)) * y_fin σ j i
      have hRσ_mem : ∀ j, Rσ j ∈ Submodule.span ℂ (Set.range F) := fun j ↦
        let ⟨c₀, hc₀⟩ := solution_eq_fundamental_mul_const logDeriv_mul
          (fun Q hQ ↦ (logDeriv_eq_zero_iff Q).mp hQ) hZ_sol' (hy_fin_sol σ hσ_in j)
        mem_span_range_of_fundamental _ _ _ c₀ hc₀
      obtain ⟨hd_le, c, hc_first, hc_ind⟩ := hex_ext Rσ hRσ_mem (hR_fin_li σ hσ_in)
      let f : Fin μ → LogLaurent := fun j ↦ ∑ r, c j r • F r
      obtain ⟨w, hw0, hw_eq, hw_res⟩ :=
        logDeriv_div_mem_laurent (wronskian_logDeriv_ne_zero hc_ind) (h_wronsk_op c)
      refine ⟨w.order, (ratFuncResFinite_def r_top σ).trans hw_res, fun _ ↦ ⟨hd_le, ?_⟩,
        fun hnot ↦ (hnot hσ_in).elim, fun hnot ↦ (hnot (Finset.mem_union_right _ hσ_in)).elim⟩
      let o : Fin μ → ℤ := fun j ↦ if hj : j.val < d_fin σ then m_fin σ ⟨j.val, hj⟩ else 0
      have hge := logOrder_wronskian_ge f o fun j ↦ by
        dsimp only [o]; split_ifs with hj
        · rw [show f j = Rσ ⟨j.val, hj⟩ from hc_first ⟨j.val, hj⟩]
          exact hm_fin_ord σ hσ_in ⟨j.val, hj⟩
        · exact h_ord_comb (c j)
      have hsum_o : ∑ j : Fin μ, o j = ∑ k : Fin (d_fin σ), m_fin σ k := by
        simpa [o] using sum_fin_dite_const hd_le (m_fin σ) 0
      rwa [hsum_o, hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0,
        WithTop.coe_le_coe] at hge
    · obtain ⟨_, c, _, hc_ind⟩ := hex_ext Fin.elim0 (fun k ↦ k.elim0) linearIndependent_empty_type
      let f : Fin μ → LogLaurent := fun j ↦ ∑ r, c j r • F r
      obtain ⟨w, hw0, hw_eq, hw_res⟩ :=
        logDeriv_div_mem_laurent (wronskian_logDeriv_ne_zero hc_ind) (h_wronsk_op c)
      refine ⟨w.order, (ratFuncResFinite_def r_top σ).trans hw_res, fun h ↦ (hσ_in h).elim,
        fun _ _ ↦ ?_, fun hnotU ↦ ?_⟩
      · have hge := logOrder_wronskian_ge f (fun _ ↦ 0) (fun j ↦ h_ord_comb (c j))
        rwa [hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0,
          Finset.sum_const_zero, zero_sub, WithTop.coe_le_coe] at hge
      · have hnotS : σ ∉ S_sing := fun hS ↦ hnotU (Finset.mem_union_left _ hS)
        choose gZ hgZ_eq hgZ_ord using hZ_reg fun i j ↦
          zero_le_orderTop_laurentAtFinite_of_eval_ne_zero (hpoles_fin i j σ hnotS)
        let gf : Fin μ → LaurentSeries ℂ :=
          fun j ↦ ∑ r, HahnSeries.C (c j r) * ∑ i, laurentAtFinite σ (v₀ i) * gZ i r
        have hf_eq : ∀ j, f j = Polynomial.C (gf j) := fun j ↦ by
          dsimp only [f, gf, F]; rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← algebraMap_mul_eq_smul_logLaurent, algebraMap_logLaurent_eq, map_mul, map_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hgZ_eq i r, map_mul]
        have hgf_ord : ∀ j, (0 : WithTop ℤ) ≤ (gf j).orderTop := fun j ↦
          le_orderTop_sum Finset.univ _ fun r _ ↦ by
            rw [HahnSeries.orderTop_mul]
            exact (zero_add (0 : WithTop ℤ)).symm.trans_le (add_le_add
              (by rw [HahnSeries.C_apply]; exact HahnSeries.orderTop_single_le (a := (0 : ℤ)))
              (le_orderTop_sum Finset.univ _ fun i _ ↦ by
                rw [HahnSeries.orderTop_mul]
                exact (zero_add (0 : WithTop ℤ)).symm.trans_le (add_le_add
                  (zero_le_orderTop_laurentAtFinite_algebraMap σ (P i)) (hgZ_ord i r))))
        have hge := zero_le_logOrder_wronskian_of_nonneg gf hgf_ord
        rwa [show (fun j ↦ Polynomial.C (gf j)) = f from funext fun j ↦ (hf_eq j).symm,
          hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0,
          WithTop.coe_le_coe] at hge
  have hinf : ∃ (_ : d_inf ≤ μ) (n_inf : ℤ), ratFuncResInfty r_top = (n_inf : ℂ) ∧
      (∑ j : Fin d_inf, m_inf j) - (((μ - d_inf) * δ : ℕ) : ℤ) +
        ((μ * (μ - 1) / 2 : ℕ) : ℤ) ≤ n_inf := by
    let B : Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
      Matrix.of fun i j ↦ HahnSeries.single (-2 : ℤ) (-1 : ℂ) * laurentAtInfty (A i j)
    have hordB : ∀ i j, ((-1 : ℤ) : WithTop ℤ) ≤ (B i j).orderTop := fun i j ↦ by
      simp only [B, Matrix.of_apply, HahnSeries.orderTop_mul,
        HahnSeries.orderTop_single (neg_ne_zero.mpr one_ne_zero)]
      exact add_le_add_right (hpoles_inf i j) ((-2 : ℤ) : WithTop ℤ)
    obtain ⟨Z, hZ_sol, hZ_ord, _⟩ :=
      exists_lowerUnitriangular_sol_log B (fun i j hij ↦ by simp [B, htri i j hij]) hordB
    let ZM : Matrix (Fin N) (Fin N) LogLaurent := Z
    have hZ_inf : ∀ i j, inftyDeriv (ZM i j) =
        ∑ k, Polynomial.C (laurentAtInfty (A i k)) * ZM k j := fun i j ↦ by
      have hs :
          -(HahnSeries.single (2 : ℤ) (1 : ℂ)) * HahnSeries.single (-2 : ℤ) (-1 : ℂ) = 1 := by
        rw [← HahnSeries.single_neg, HahnSeries.single_mul_single]; simp
      dsimp only [ZM]; rw [inftyDeriv_apply, hZ_sol i j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc]; congr 1; rw [← Polynomial.C_neg, ← Polynomial.C_mul]; congr 1
      dsimp only [B]; rw [Matrix.of_apply, ← mul_assoc, hs, one_mul]
    have hD_φ : ∀ r, inftyDeriv (Polynomial.C (laurentAtInfty r)) =
        Polynomial.C (laurentAtInfty (ratFuncDeriv r)) := fun r ↦ by
      rw [inftyDeriv_apply, logDeriv_C, laurentAtInfty_ratFuncDeriv, ← Polynomial.C_neg,
        ← Polynomial.C_mul]
    obtain ⟨hode, hex_ext⟩ := exists_basis_from_rowVec hD_φ inftyDeriv_mul inftyDeriv_algebraMap
      (fun hf ↦ wronskian_inftyDeriv_ne_zero hf) hli_row hrel hZ_inf
    let F : Fin N → LogLaurent := fun r ↦ ∑ i, Polynomial.C (laurentAtInfty (v₀ i)) * ZM i r
    let R_inf : Fin d_inf → LogLaurent :=
      fun j ↦ ∑ i, Polynomial.C (laurentAtInfty (v₀ i)) * y_inf j i
    obtain ⟨hd_inf_le, c, hc_first, hc_ind⟩ := hex_ext R_inf (fun j ↦
      let ⟨c₀, hc₀⟩ := solution_eq_fundamental_mul_const inftyDeriv_mul
        (fun Q hQ ↦ (inftyDeriv_eq_zero_iff Q).mp hQ) hZ_inf (hy_inf_sol j)
      mem_span_range_of_fundamental _ _ _ c₀ hc₀) hR_inf_li
    let f : Fin μ → LogLaurent := fun j ↦ ∑ r, c j r • F r
    obtain ⟨w, hw0, hw_eq, hw_res⟩ := inftyDeriv_div_mem_laurent (wronskian_inftyDeriv_ne_zero
      hc_ind) (apply_wronskian_of_ode (D := inftyDeriv) (fun k ↦ Polynomial.C (laurentAtInfty
      (a k))) f fun j ↦ hode (c j))
    let o : Fin μ → ℤ := fun j ↦ if hj : j.val < d_inf then m_inf ⟨j.val, hj⟩ else -(δ : ℤ)
    have hge_log := logOrder_wronskian_ge f o fun j ↦ by
      dsimp only [o]; split_ifs with hj
      · rw [show f j = R_inf ⟨j.val, hj⟩ from hc_first ⟨j.val, hj⟩]; exact hm_inf_ord ⟨j.val, hj⟩
      · exact le_logOrder_comb _ _ (fun i ↦ le_trans (WithTop.coe_le_coe.mpr
          (Int.neg_le_neg (Nat.cast_le.mpr (hdegP i))))
          (neg_natDegree_le_orderTop_laurentAtInfty_algebraMap (P i))) hZ_ord (c j)
    have hsum_o : ∑ j : Fin μ, o j = (∑ k, m_inf k) - (((μ - d_inf) * δ : ℕ) : ℤ) := by
      simpa [o, mul_neg, sub_eq_add_neg] using sum_fin_dite_const hd_inf_le m_inf (-(δ : ℤ))
    have hord_tr : ((((μ * (μ - 1) : ℕ) : ℤ) : WithTop ℤ) + logOrder (logDeriv.wronskian f)) ≤
        logOrder (inftyDeriv.wronskian f) := by
      rw [wronskian_inftyDeriv_eq f]
      have hsing : (((μ * (μ - 1) : ℕ) : ℤ) : WithTop ℤ) = logOrder (Polynomial.C
          (HahnSeries.single (μ * (μ - 1) : ℤ) ((-1 : ℂ) ^ (μ * (μ - 1) / 2)))) := by
        rw [logOrder_C, HahnSeries.orderTop_single (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
        congr 1; dsimp only [μ]; push_cast; ring
      rw [hsing]; exact logOrder_mul_ge _ _
    have hcomb := le_trans (add_le_add_right hge_log _) hord_tr
    rw [hw_eq, logOrder_C, ← HahnSeries.order_eq_orderTop_of_ne_zero hw0, hsum_o,
      ← WithTop.coe_add, WithTop.coe_le_coe] at hcomb
    have hk2 : 2 * ((μ * (μ - 1) / 2 : ℕ) : ℤ) = ((μ * (μ - 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self μ).two_dvd
    exact ⟨hd_inf_le, w.order, hw_res, by omega⟩
  choose n_fin hn_res hn_Sfin hn_S hn_reg using hfin
  obtain ⟨_, n_inf, hn_inf_res, hn_inf_ge⟩ := hinf
  have hsum_int : (∑ σ ∈ S_all, n_fin σ) + n_inf = 0 := (Int.cast_eq_zero (α := ℂ)).mp <| by
    rw [Int.cast_add, Int.cast_sum, ← hn_inf_res, ← Finset.sum_congr rfl fun σ _ ↦ hn_res σ]
    exact hsum_res
  let K_μ : ℤ := ((μ * (μ - 1) / 2 : ℕ) : ℤ)
  have hsum_fin_ge : (∑ σ ∈ S_fin, ∑ j, m_fin σ j) - ((S_sing ∪ S_fin).card : ℤ) * K_μ ≤
      ∑ σ ∈ S_all, n_fin σ := by
    have hSfin_sub : S_fin ⊆ S_sing ∪ S_fin := Finset.subset_union_right
    have hreg_ge : (0 : ℤ) ≤ ∑ σ ∈ S_all \ (S_sing ∪ S_fin), n_fin σ :=
      Finset.sum_nonneg fun σ hσ ↦ hn_reg σ (Finset.mem_sdiff.mp hσ).2
    have hS_ge : -((((S_sing ∪ S_fin) \ S_fin).card : ℤ) * K_μ) ≤
        ∑ σ ∈ (S_sing ∪ S_fin) \ S_fin, n_fin σ := by
      simpa [Finset.sum_const, nsmul_eq_mul, mul_neg, K_μ] using Finset.sum_le_sum fun σ
        (hσ : σ ∈ (S_sing ∪ S_fin) \ S_fin) ↦ let ⟨hU, hnot⟩ := Finset.mem_sdiff.mp hσ
        hn_S σ hnot ((Finset.mem_union.mp hU).resolve_right hnot)
    have hSfin_ge : (∑ σ ∈ S_fin, ∑ j, m_fin σ j) - (S_fin.card : ℤ) * K_μ ≤
        ∑ σ ∈ S_fin, n_fin σ := by
      simpa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, K_μ] using
        Finset.sum_le_sum fun σ (hσ : σ ∈ S_fin) ↦ (hn_Sfin σ hσ).2
    have hcard : ((S_sing ∪ S_fin).card : ℤ) =
        (((S_sing ∪ S_fin) \ S_fin).card : ℤ) + (S_fin.card : ℤ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_eq_card hSfin_sub).symm
    rw [(Finset.sum_sdiff hS_union_sub).symm, (Finset.sum_sdiff hSfin_sub).symm, hcard, add_mul]
    linarith
  have hK_mono : μ * (μ - 1) / 2 ≤ N * (N - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hμN (Nat.sub_le_sub_right hμN 1))
  have hcard_mono : ((S_sing ∪ S_fin).card : ℤ) * K_μ ≤
      (((N * (N - 1) / 2) * (S_sing ∪ S_fin).card : ℕ) : ℤ) := by
    simpa [K_μ, mul_comm] using
      (Nat.cast_le (α := ℤ)).mpr (Nat.mul_le_mul_left (S_sing ∪ S_fin).card hK_mono)
  have hsub : (((μ - d_inf) * δ : ℕ) : ℤ) ≤ (((N - d_inf) * δ : ℕ) : ℤ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_right δ (Nat.sub_le_sub_right hμN d_inf))
  linarith

/-- Residue descent proving nonvanishing of rational combinations of unipotent solutions. -/
theorem ratFunc_residue_descent {M : ℕ} (σ : ℂ) (r_step : ℕ → RatFunc ℂ)
    (hres : ∀ m, 1 ≤ m → m ≤ M → ratFuncResFinite (r_step m) 0 ≠ 0) (Y : ℕ → LogLaurent)
    (hY_deriv : ∀ m, 1 ≤ m → m ≤ M →
      logDeriv (Y m) = Polynomial.C (laurentAtFinite σ (r_step m)) * Y (m - 1))
    {i₀ : ℕ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hY_i₀ : Y i₀ = Polynomial.C (HahnSeries.C c₀)) :
    ∀ {α : ℕ}, i₀ ≤ α → α ≤ M → ∀ U : ℕ → RatFunc ℂ, U α ≠ 0 →
      (∑ i ∈ Finset.Icc i₀ α, Polynomial.C (laurentAtFinite σ (U i)) * Y i) ≠ 0 := by
  intro α hα0; obtain ⟨d, rfl⟩ : ∃ d, α = i₀ + d := ⟨α - i₀, by omega⟩; clear hα0
  induction d with
  | zero =>
    intro _ U hU0 hsum
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, hY_i₀, ← Polynomial.C_mul] at hsum
    have hC0 : (HahnSeries.C c₀ : LaurentSeries ℂ) ≠ 0 := by
      rw [HahnSeries.C_apply]; exact HahnSeries.single_ne_zero hc₀
    exact hU0 ((RingHom.injective (laurentAtFinite σ)) (((mul_eq_zero.mp (Polynomial.C_injective
      (hsum.trans Polynomial.C_0.symm))).resolve_right hC0).trans (map_zero _).symm))
  | succ d ih =>
    intro hαM U hUα hsum; rw [← Nat.add_assoc] at hαM hUα hsum; set m := i₀ + d
    rw [Finset.sum_Icc_succ_top (by omega : i₀ ≤ m + 1)] at hsum
    have hdiv : (∑ i ∈ Finset.Icc i₀ m,
        Polynomial.C (laurentAtFinite σ ((U (m + 1))⁻¹ * U i)) * Y i) + Y (m + 1) = 0 := by
      simpa only [mul_zero, mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hUα, map_one, one_mul] using
        congrArg (fun Q ↦ Polynomial.C (laurentAtFinite σ (U (m + 1))⁻¹) * Q) hsum
    have hd_zero := congrArg logDeriv hdiv
    rw [map_zero, map_add, map_sum, hY_deriv (m + 1) (by omega) hαM,
      Nat.add_sub_cancel] at hd_zero
    have hterm : ∀ i ∈ Finset.Icc i₀ m,
        logDeriv (Polynomial.C (laurentAtFinite σ ((U (m + 1))⁻¹ * U i)) * Y i) =
          Polynomial.C (laurentAtFinite σ (ratFuncDeriv ((U (m + 1))⁻¹ * U i))) * Y i +
            if i = i₀ then 0 else
              Polynomial.C (laurentAtFinite σ ((U (m + 1))⁻¹ * U i * r_step i)) * Y (i - 1) := by
      intro i hi; rw [Finset.mem_Icc] at hi
      rw [logDeriv_mul, logDeriv_C, laurentAtFinite_ratFuncDeriv, mul_comm (Y i), add_comm]
      congr 1; by_cases hi0 : i = i₀
      · subst hi0; simp [show logDeriv (Y i) = 0 by
          rw [hY_i₀, ← algebraMap_logLaurent_eq, logDeriv_algebraMap]]
      · simp only [hi0, ↓reduceIte]
        rw [hY_deriv i (by omega) (by omega), ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
    let U' : ℕ → RatFunc ℂ := fun i ↦ ratFuncDeriv ((U (m + 1))⁻¹ * U i) +
      (if i = m then r_step (m + 1) else (U (m + 1))⁻¹ * U (i + 1) * r_step (i + 1))
    have hshift : (∑ i ∈ Finset.Icc i₀ m, (if i = i₀ then (0 : LogLaurent)
          else Polynomial.C (laurentAtFinite σ ((U (m + 1))⁻¹ * U i * r_step i)) * Y (i - 1))) +
          Polynomial.C (laurentAtFinite σ (r_step (m + 1))) * Y m =
        ∑ i ∈ Finset.Icc i₀ m,
          (if i = m then Polynomial.C (laurentAtFinite σ (r_step (m + 1))) * Y m
           else Polynomial.C (laurentAtFinite σ
             ((U (m + 1))⁻¹ * U (i + 1) * r_step (i + 1))) * Y i) := by
      rcases eq_or_lt_of_le (Nat.zero_le d) with _ | _
      · rw [show m = i₀ by omega]; simp
      · conv_lhs => arg 1; rw [show Finset.Icc i₀ m = insert i₀ (Finset.Icc (i₀ + 1) m) by
          ext x; simp; omega, Finset.sum_insert (by simp)]
        conv_rhs => rw [show Finset.Icc i₀ m = insert m (Finset.Icc i₀ (m - 1)) by
          ext x; simp; omega, Finset.sum_insert (by simp; omega)]
        simp only [↓reduceIte, zero_add]
        rw [add_comm _ (Polynomial.C (laurentAtFinite σ (r_step (m + 1))) * Y m)]; congr 1
        refine Finset.sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
          (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
          (fun j hj ↦ ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩) fun i hi ↦ by
            have := Finset.mem_Icc.mp hi
            simp [show i ≠ i₀ by omega, show i - 1 ≠ m by omega, show i - 1 + 1 = i by omega]
    have hrecomb : (∑ i ∈ Finset.Icc i₀ m,
          Polynomial.C (laurentAtFinite σ (ratFuncDeriv ((U (m + 1))⁻¹ * U i))) * Y i) +
        (∑ i ∈ Finset.Icc i₀ m, if i = i₀ then (0 : LogLaurent)
          else Polynomial.C (laurentAtFinite σ ((U (m + 1))⁻¹ * U i * r_step i)) * Y (i - 1)) +
        Polynomial.C (laurentAtFinite σ (r_step (m + 1))) * Y m =
        ∑ i ∈ Finset.Icc i₀ m, Polynomial.C (laurentAtFinite σ (U' i)) * Y i := by
      rw [add_assoc, hshift, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [U']; rw [map_add, Polynomial.C_add, add_mul]; split_ifs with him <;> simp_all
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hrecomb] at hd_zero
    have hU'm : U' m ≠ 0 := fun h0 ↦ by
      have hr := congrArg (fun q ↦ ratFuncResFinite q 0) h0
      simp only [U', ↓reduceIte, ratFuncResFinite_def, map_zero, HahnSeries.coeff_zero, map_add,
        HahnSeries.coeff_add, laurentAtFinite_ratFuncDeriv, laurentDeriv_coeff_neg_one,
        zero_add] at hr
      exact hres (m + 1) (by omega) hαM (by rw [ratFuncResFinite_def]; exact hr)
    exact ih (by omega) U' hU'm hd_zero

/-! ## Part 3: Formal Power-Series Cauchy Problem and `LogLaurent` Solutions -/

/-- Formal indefinite integral of a power series over `ℂ` with constant term `c₀`. -/
noncomputable def psIntegral (c₀ : ℂ) (s : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun m ↦ if m = 0 then c₀ else (m : ℂ)⁻¹ * PowerSeries.coeff (m - 1) s

/-- Constant coefficient of `psIntegral`. -/
lemma constantCoeff_psIntegral (c₀ : ℂ) (s : PowerSeries ℂ) :
    PowerSeries.constantCoeff (psIntegral c₀ s) = c₀ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [psIntegral]

/-- Formal derivative of `psIntegral`. -/
lemma derivative_psIntegral (c₀ : ℂ) (s : PowerSeries ℂ) :
    PowerSeries.derivative (psIntegral c₀ s) = s := by
  ext n; rw [PowerSeries.coeff_derivative]; simp only [psIntegral, PowerSeries.coeff_mk,
    show n + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast; field_simp [hne]

/-- Constant coefficient of the `m`-th formal derivative of a power series. -/
lemma constantCoeff_iterate_derivative (s : PowerSeries ℂ) : ∀ m : ℕ, PowerSeries.constantCoeff
      ((PowerSeries.derivative : PowerSeries ℂ → PowerSeries ℂ)^[m] s) =
      (m.factorial : ℂ) * PowerSeries.coeff m s
  | 0 => by simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | m + 1 => by
    rw [Function.iterate_succ_apply, constantCoeff_iterate_derivative _ m,
      PowerSeries.coeff_derivative, Nat.factorial_succ]; push_cast; ring

/-- Iterated `logDeriv` commutes with `ofPowerSeriesLog`. -/
lemma logDeriv_iterate_ofPowerSeriesLog (s : PowerSeries ℂ) : ∀ m : ℕ,
    (logDeriv : LogLaurent → LogLaurent)^[m] (ofPowerSeriesLog s) =
      ofPowerSeriesLog ((PowerSeries.derivative : PowerSeries ℂ → PowerSeries ℂ)^[m] s)
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      logDeriv_iterate_ofPowerSeriesLog s m, logDeriv_ofPowerSeriesLog]

/-- Injectivity of `ofPowerSeriesLog`. -/
lemma ofPowerSeriesLog_injective : Function.Injective ofPowerSeriesLog := fun _ _ h ↦
  HahnSeries.ofPowerSeries_injective
    (Polynomial.C_injective (by simpa [ofPowerSeriesLog_apply] using h))

/-- Vanishing of the first `M` coefficients of `s` gives `M ≤ logOrder (ofPowerSeriesLog s)`. -/
lemma le_order_powerSeries_of_coeff_zero {s : PowerSeries ℂ} {M : ℕ}
    (h : ∀ m < M, PowerSeries.coeff m s = 0) :
    (M : WithTop ℤ) ≤ logOrder (ofPowerSeriesLog s) := by
  rw [ofPowerSeriesLog_apply, logOrder_C, HahnSeries.le_orderTop_iff_forall]
  intro j hj; have hjM : j < (M : ℤ) := WithTop.coe_lt_coe.mp hj
  by_cases hj0 : j < 0
  · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr hj0).trans_le (by simp [PowerSeries.orderTop_coe]))
  · lift j to ℕ using not_lt.mp hj0; simpa using h j (Int.ofNat_lt.mp hjM)

private lemma exists_powerSeries_div_of_constantCoeff_ne_zero {p u : PowerSeries ℂ}
    (hu : PowerSeries.constantCoeff u ≠ 0) : ∃ q : PowerSeries ℂ,
      HahnSeries.ofPowerSeries ℤ ℂ q =
        HahnSeries.ofPowerSeries ℤ ℂ p / HahnSeries.ofPowerSeries ℤ ℂ u ∧
      PowerSeries.constantCoeff q =
        PowerSeries.constantCoeff p / PowerSeries.constantCoeff u := by
  obtain ⟨un, rfl⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)
  let q : PowerSeries ℂ := p * ↑un⁻¹; have hqu : q * ↑un = p := by simp [q, mul_assoc]
  have hu_laur : HahnSeries.ofPowerSeries ℤ ℂ ↑un ≠ 0 := fun h0 ↦
    hu (by rw [HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm), map_zero])
  exact ⟨q, eq_div_of_mul_eq hu_laur (by rw [← map_mul, hqu]),
    eq_div_of_mul_eq hu (by rw [← map_mul, hqu])⟩

private lemma constantCoeff_taylor (σ : ℂ) (Q : ℂ[X]) :
    PowerSeries.constantCoeff (Q.taylor σ : PowerSeries ℂ) = Q.eval σ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    Polynomial.taylor_coeff_zero]

private lemma ratFuncDeriv_div (f : RatFunc ℂ) {g : RatFunc ℂ} (hg : g ≠ 0) :
    ratFuncDeriv (f / g) = (ratFuncDeriv f * g - f * ratFuncDeriv g) / g ^ 2 := by
  have hleib := congrArg ratFuncDeriv (div_mul_cancel₀ f hg)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hleib
  calc ratFuncDeriv (f / g) = (g * ratFuncDeriv (f / g)) / g := (mul_div_cancel_left₀ _ hg).symm
    _ = (ratFuncDeriv f - f / g * ratFuncDeriv g) / g := by rw [eq_sub_iff_add_eq'.mpr hleib]
    _ = (ratFuncDeriv f * g - f * ratFuncDeriv g) / g ^ 2 := by field_simp [hg]

private lemma ratFuncDeriv_pow (u : RatFunc ℂ) :
    ∀ m : ℕ, ratFuncDeriv (u ^ m) = RatFunc.C (m : ℂ) * u ^ (m - 1) * ratFuncDeriv u
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Derivation.leibniz, ratFuncDeriv_pow u m, smul_eq_mul, smul_eq_mul]
    rcases m with _ | m; · simp
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

/-- Rational differential recurrence function `Q_{k, i}` (`1 ≤ i`) over `ℂ(z)`. -/
noncomputable def ratDiffPos (A N : ℕ) (c' : ℕ → ℕ → ℚ) (k i : ℕ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) ((clearedPolyPos A N c' k i).map (Rat.castHom ℂ)) /
    RatFunc.X ^ (k - 1)

/-- Rational differential recurrence function `Q_{k, 0}` over `ℂ(z)`. -/
noncomputable def ratDiffZero (A N : ℕ) (α₀ α₁ : ℤ) (c' : ℕ → ℕ → ℚ) (k : ℕ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) ((clearedPolyZero A N α₀ α₁ c' k).map (Rat.castHom ℂ)) /
    (RatFunc.X * (1 - RatFunc.X)) ^ (k - 1)

private lemma ratFunc_X_ne_zero_C : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
private lemma ratFunc_one_sub_X_ne_zero_C : (1 - RatFunc.X : RatFunc ℂ) ≠ 0 := fun h ↦ by
  simpa [laurentAtFinite_X] using congrArg (fun q ↦ (laurentAtFinite 0 q).coeff 0) h

private lemma ratFuncDeriv_ratDiffPos (A N : ℕ) (c' : ℕ → ℕ → ℚ) {k i : ℕ}
    (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hiA : i ≤ A) : ratFuncDeriv (ratDiffPos A N c' k i) =
      ratDiffPos A N c' (k + 1) i + (1 / RatFunc.X) * ratDiffPos A N c' k (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; have hX := ratFunc_X_ne_zero_C
  dsimp only [ratDiffPos]; simp only [Nat.add_sub_cancel]
  rw [clearedPolyPos_succ A N c' (k := m + 1) (by omega) hi1 hiA, Nat.add_sub_cancel,
    ratFuncDeriv_div _ (pow_ne_zero m hX), ratFuncDeriv_algebraMap, ratFuncDeriv_pow,
    ratFuncDeriv_X, mul_one]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
    Polynomial.derivative_map, map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    eq_ratCast, Rat.cast_natCast]
  rcases m with _ | m
  · simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul, sub_zero, one_pow, div_one]
    field_simp [hX]; ring
  · simp only [Nat.add_sub_cancel]; field_simp [hX]; ring

private lemma ratFuncDeriv_ratDiffZero (A N : ℕ) (α₀ α₁ : ℤ) (c' : ℕ → ℕ → ℚ) {k : ℕ}
    (hk : 1 ≤ k) : ratFuncDeriv (ratDiffZero A N α₀ α₁ c' k) =
      ratDiffZero A N α₀ α₁ c' (k + 1) -
        ((RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) /
          (RatFunc.X * (1 - RatFunc.X))) * ratDiffPos A N c' k 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hX := ratFunc_X_ne_zero_C; have h1X := ratFunc_one_sub_X_ne_zero_C
  set u : RatFunc ℂ := RatFunc.X * (1 - RatFunc.X); have hu : u ≠ 0 := mul_ne_zero hX h1X
  have hdu : ratFuncDeriv u = 1 - 2 * RatFunc.X := by
    dsimp only [u]; rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, ratFuncDeriv_X,
      smul_eq_mul, smul_eq_mul]; ring
  dsimp only [ratDiffZero, ratDiffPos]; simp only [Nat.add_sub_cancel]
  change ratFuncDeriv (_ / u ^ m) = _ / u ^ (m + 1) -
    ((RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) / u) * (_ / RatFunc.X ^ m)
  rw [clearedPolyZero_succ A N α₀ α₁ c' (k := m + 1) (by omega), Nat.add_sub_cancel,
    ratFuncDeriv_div _ (pow_ne_zero m hu), ratFuncDeriv_algebraMap, ratFuncDeriv_pow, hdu]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Polynomial.map_ofNat,
    Polynomial.derivative_map, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, eq_ratCast, Rat.cast_natCast, Rat.cast_intCast]
  have hu_def : RatFunc.X * (1 - RatFunc.X) = u := rfl
  rcases m with _ | r
  · simp only [pow_zero, Nat.cast_zero, map_zero, zero_mul, sub_zero, one_pow, div_one, hu_def]
    field_simp [hu, hX]; ring
  · simp only [Nat.add_sub_cancel]; dsimp only [u]
    have hXr : RatFunc.X ^ r ≠ 0 := pow_ne_zero r hX
    have h1Xr : (1 - RatFunc.X) ^ r ≠ 0 := pow_ne_zero r h1X
    rw [mul_pow RatFunc.X (1 - RatFunc.X) (r + 1 + 1),
      mul_pow RatFunc.X (1 - RatFunc.X) (r + 1), mul_pow RatFunc.X (1 - RatFunc.X) r,
      pow_succ RatFunc.X (r + 1), pow_succ (1 - RatFunc.X) (r + 1),
      pow_succ RatFunc.X r, pow_succ (1 - RatFunc.X) r]
    field_simp [hX, h1X, hXr, h1Xr]; ring

/-- Power-series expansion at `σ ≠ 0` of `ratDiffPos` with constant term `evalDiffPos`. -/
lemma exists_ps_ratDiffPos (A N : ℕ) (c' : ℕ → ℕ → ℚ) (k i : ℕ) {σ : ℂ} (hσ0 : σ ≠ 0) :
    ∃ q : PowerSeries ℂ,
      laurentAtFinite σ (ratDiffPos A N c' k i) = HahnSeries.ofPowerSeries ℤ ℂ q ∧
      PowerSeries.constantCoeff q = evalDiffPos A N c' k i σ := by
  let numP : PowerSeries ℂ := (((clearedPolyPos A N c' k i).map (Rat.castHom ℂ)).taylor σ)
  let denP : PowerSeries ℂ := (PowerSeries.C σ + PowerSeries.X) ^ (k - 1)
  have hden0 : PowerSeries.constantCoeff denP = σ ^ (k - 1) := by simp [denP]
  obtain ⟨q, hq_eq, hq_c⟩ := exists_powerSeries_div_of_constantCoeff_ne_zero
    (p := numP) (u := denP) (by rw [hden0]; exact pow_ne_zero _ hσ0)
  refine ⟨q, ?_, by rw [hq_c, hden0, constantCoeff_taylor, evalDiffPos_def]⟩
  dsimp only [ratDiffPos, numP]; rw [map_div₀, laurentAtFinite_algebraMap, map_pow,
    laurentAtFinite_X, hq_eq]; congr 2; simp [denP, HahnSeries.ofPowerSeries_X]

/-- Power-series expansion at `σ ∉ {0, 1}` of `ratDiffZero` with constant term `evalDiffZero`. -/
lemma exists_ps_ratDiffZero (A N : ℕ) (α₀ α₁ : ℤ) (c' : ℕ → ℕ → ℚ) (k : ℕ)
    {σ : ℂ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) : ∃ q : PowerSeries ℂ,
      laurentAtFinite σ (ratDiffZero A N α₀ α₁ c' k) = HahnSeries.ofPowerSeries ℤ ℂ q ∧
      PowerSeries.constantCoeff q = evalDiffZero A N α₀ α₁ c' k σ := by
  let numP : PowerSeries ℂ := (((clearedPolyZero A N α₀ α₁ c' k).map (Rat.castHom ℂ)).taylor σ)
  let denP : PowerSeries ℂ :=
    ((PowerSeries.C σ + PowerSeries.X) * (1 - (PowerSeries.C σ + PowerSeries.X))) ^ (k - 1)
  have hden0 : PowerSeries.constantCoeff denP = (σ * (1 - σ)) ^ (k - 1) := by simp [denP]
  obtain ⟨q, hq_eq, hq_c⟩ :=
    exists_powerSeries_div_of_constantCoeff_ne_zero (p := numP) (u := denP)
      (by rw [hden0]; exact pow_ne_zero _ (mul_ne_zero hσ0 (sub_ne_zero.mpr hσ1.symm)))
  refine ⟨q, ?_, by rw [hq_c, hden0, constantCoeff_taylor, evalDiffZero_def]⟩
  dsimp only [ratDiffZero, numP]; rw [map_div₀, laurentAtFinite_algebraMap, map_pow, map_mul,
    map_sub, map_one, laurentAtFinite_X, hq_eq]; congr 2; simp [denP, HahnSeries.ofPowerSeries_X]

private lemma sum_Icc_telescoping_eq (A : ℕ) (F G : ℕ → LogLaurent) (hFA : F (A + 1) = 0) :
    ∑ i ∈ Finset.Icc 1 A, F (i + 1) * G i = ∑ i ∈ Finset.Icc 2 A, F i * G (i - 1) := by
  rcases A with _ | A'; · simp
  rw [show Finset.Icc 1 (A' + 1) = insert (A' + 1) (Finset.Icc 1 A') by ext x; simp; omega,
    Finset.sum_insert (by simp), show F (A' + 1 + 1) = 0 from hFA, zero_mul, zero_add]
  refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦
      ⟨j - 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by rw [Finset.mem_Icc] at hj; omega⟩)
    fun _ _ ↦ by simp

/-- Iterated `logDeriv` formula for any formal solution tuple `G` of the system at `σ`. -/
lemma logDeriv_iterate_sum_full {A : ℕ} (hA : 1 ≤ A) (N : ℕ) (α₀ α₁ : ℤ)
    (c' : ℕ → ℕ → ℚ) (σ : ℂ) (G : ℕ → LogLaurent) (hG0 : logDeriv (G 0) = 0)
    (hG1 : logDeriv (G 1) = Polynomial.C (laurentAtFinite σ
      ((RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) /
        (RatFunc.X * (1 - RatFunc.X)))) * G 0)
    (hGi : ∀ i, 2 ≤ i → i ≤ A →
      logDeriv (G i) = Polynomial.C (laurentAtFinite σ (-1 / RatFunc.X)) * G (i - 1))
    {k : ℕ} (hk : 1 ≤ k) :
    (logDeriv : LogLaurent → LogLaurent)^[k - 1]
      (∑ i ∈ Finset.Icc 1 A, Polynomial.C (laurentAtFinite σ
        (algebraMap ℂ[X] (RatFunc ℂ) ((initPoly N c' i).map (Rat.castHom ℂ)))) * G i) =
      Polynomial.C (laurentAtFinite σ (ratDiffZero A N α₀ α₁ c' k)) * G 0 +
        ∑ i ∈ Finset.Icc 1 A, Polynomial.C (laurentAtFinite σ (ratDiffPos A N c' k i)) * G i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; clear hk; simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply,
      show ratDiffZero A N α₀ α₁ c' 1 = 0 by simp [ratDiffZero], map_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi; dsimp only [ratDiffPos]
    rw [clearedPolyPos_one A N c' hi.1 hi.2, Nat.sub_self, pow_zero, div_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_sum]
    set R₀₁ : RatFunc ℂ := (RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) /
      (RatFunc.X * (1 - RatFunc.X))
    have hd0 : logDeriv (Polynomial.C (laurentAtFinite σ (ratDiffZero A N α₀ α₁ c' (m + 1))) *
          G 0) = Polynomial.C (laurentAtFinite σ (ratDiffZero A N α₀ α₁ c' (m + 2))) * G 0 +
            (-(Polynomial.C (laurentAtFinite σ (R₀₁ * ratDiffPos A N c' (m + 1) 1)) * G 0)) := by
      rw [logDeriv_mul, hG0, mul_zero, zero_add, logDeriv_C, ← laurentAtFinite_ratFuncDeriv,
        ratFuncDeriv_ratDiffZero A N α₀ α₁ c' (by omega), map_sub, Polynomial.C_sub]; ring
    rw [hd0]
    let F : ℕ → LogLaurent := fun i ↦
      Polynomial.C (laurentAtFinite σ (RatFunc.X⁻¹ * ratDiffPos A N c' (m + 1) i))
    let topTerm : LogLaurent :=
      Polynomial.C (laurentAtFinite σ (R₀₁ * ratDiffPos A N c' (m + 1) 1)) * G 0
    have hterm : ∀ i ∈ Finset.Icc 1 A,
        logDeriv (Polynomial.C (laurentAtFinite σ (ratDiffPos A N c' (m + 1) i)) * G i) =
          Polynomial.C (laurentAtFinite σ (ratDiffPos A N c' (m + 2) i)) * G i +
          (F (i + 1) * G i + if i = 1 then topTerm else -(F i * G (i - 1))) := by
      intro i hi; rw [Finset.mem_Icc] at hi
      rw [logDeriv_mul, logDeriv_C, ← laurentAtFinite_ratFuncDeriv,
        ratFuncDeriv_ratDiffPos A N c' (by omega) hi.1 hi.2, one_div, map_add, Polynomial.C_add]
      by_cases hi1 : i = 1
      · subst hi1; dsimp only [F, topTerm]; simp only [↓reduceIte]
        rw [hG1, map_mul, Polynomial.C_mul, map_mul, Polynomial.C_mul]; ring
      · simp only [hi1, ↓reduceIte]; rw [hGi i (by omega) hi.2]
        have hneg : laurentAtFinite σ (-1 / RatFunc.X) = -laurentAtFinite σ RatFunc.X⁻¹ := by
          rw [show (-1 : RatFunc ℂ) / RatFunc.X = -RatFunc.X⁻¹ by ring, map_neg]
        dsimp only [F]; rw [hneg, Polynomial.C_neg, map_mul, Polynomial.C_mul, map_mul,
          Polynomial.C_mul]; ring
    have hFA : F (A + 1) = 0 := by
      dsimp only [F, ratDiffPos]
      rw [clearedPolyPos_eq_zero_of_gt A N c' (m + 1) (Nat.lt_succ_self A)]; simp
    have hsplit1 : (∑ i ∈ Finset.Icc 1 A, if i = 1 then topTerm else -(F i * G (i - 1))) =
        topTerm + (-(∑ i ∈ Finset.Icc 2 A, F i * G (i - 1))) := by
      rw [show Finset.Icc 1 A = insert 1 (Finset.Icc 2 A) by ext x; simp; omega,
        Finset.sum_insert (by simp)]; simp only [↓reduceIte]; congr 1; rw [← sum_neg_ll]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [show i ≠ 1 by have := (Finset.mem_Icc.mp hi).1; omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, hsplit1,
      sum_Icc_telescoping_eq A F G hFA]; dsimp only [topTerm]
    change _ = Polynomial.C (laurentAtFinite σ (ratDiffZero A N α₀ α₁ c' (m + 2))) * G 0 + _; ring

/-- Formal power series for `-log(z / σ)` centered at `σ ≠ 0`. -/
noncomputable def negLogAt (σ : ℂ) (hσ : σ ≠ 0) : PowerSeries ℂ :=
  psIntegral 0 (exists_powerSeries_div_of_constantCoeff_ne_zero (p := -1)
    (u := PowerSeries.C σ + PowerSeries.X) (by simp [hσ])).choose

/-- Derivative of `ofPowerSeriesLog (negLogAt σ hσ)` under `logDeriv`. -/
lemma logDeriv_negLogAt (σ : ℂ) (hσ : σ ≠ 0) :
    logDeriv (ofPowerSeriesLog (negLogAt σ hσ)) =
      Polynomial.C (laurentAtFinite σ (-1 / RatFunc.X)) := by
  have hspec := (exists_powerSeries_div_of_constantCoeff_ne_zero (p := -1)
    (u := PowerSeries.C σ + PowerSeries.X) (by simp [hσ])).choose_spec.1
  rw [logDeriv_ofPowerSeriesLog, negLogAt, derivative_psIntegral, ofPowerSeriesLog_apply, hspec]
  simp only [map_div₀, map_neg, map_one, map_add, laurentAtFinite_X, HahnSeries.ofPowerSeries_C,
    HahnSeries.ofPowerSeries_X]

/-- Divided power `(-log(z / σ))^m / m!` as a formal power series at `σ ≠ 0`. -/
noncomputable def negLogPowPS (σ : ℂ) (hσ : σ ≠ 0) (m : ℕ) : PowerSeries ℂ :=
  PowerSeries.C ((m.factorial : ℂ)⁻¹) * (negLogAt σ hσ) ^ m

/-- At `m = 0`, `negLogPowPS σ hσ 0 = 1`. -/
lemma negLogPowPS_zero (σ : ℂ) (hσ : σ ≠ 0) : negLogPowPS σ hσ 0 = 1 := by simp [negLogPowPS]

private lemma constantCoeff_negLogPowPS (σ : ℂ) (hσ : σ ≠ 0) (m : ℕ) :
    PowerSeries.constantCoeff (negLogPowPS σ hσ m) = if m = 0 then 1 else 0 := by
  dsimp only [negLogPowPS]; rcases m with _ | m; · simp
  simp [pow_succ, negLogAt, constantCoeff_psIntegral]

private lemma derivative_pow_ps (u : PowerSeries ℂ) :
    ∀ m : ℕ, PowerSeries.derivative (u ^ (m + 1)) =
      PowerSeries.C ((m + 1 : ℕ) : ℂ) * u ^ m * PowerSeries.derivative u
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ u (m + 1), Derivation.leibniz, derivative_pow_ps u m, smul_eq_mul, smul_eq_mul]
    push_cast; simp only [map_add, map_one]; ring

private lemma derivative_negLogPowPS (σ : ℂ) (hσ : σ ≠ 0) (m : ℕ) :
    PowerSeries.derivative (negLogPowPS σ hσ (m + 1)) =
      PowerSeries.derivative (negLogAt σ hσ) * negLogPowPS σ hσ m := by
  dsimp only [negLogPowPS]
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
    derivative_pow_ps, ← mul_assoc _ _ (PowerSeries.derivative _),
    ← mul_assoc (PowerSeries.C _), ← map_mul, Nat.factorial_succ]
  have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast; rw [show (((m : ℂ) + 1) * (m.factorial : ℂ))⁻¹ * ((m : ℂ) + 1) =
    (m.factorial : ℂ)⁻¹ by field_simp [hm1]]; ring

/-- `logDeriv` step identity for `negLogPowPS`. -/
lemma logDeriv_negLogPowPS (σ : ℂ) (hσ : σ ≠ 0) (m : ℕ) :
    logDeriv (ofPowerSeriesLog (negLogPowPS σ hσ (m + 1))) =
      Polynomial.C (laurentAtFinite σ (-1 / RatFunc.X)) *
        ofPowerSeriesLog (negLogPowPS σ hσ m) := by
  rw [logDeriv_ofPowerSeriesLog, derivative_negLogPowPS, map_mul, ← logDeriv_ofPowerSeriesLog,
    logDeriv_negLogAt]

private lemma initPoly_ratCast_eq_polyP_intCast (n : ℕ) (c : ℕ → ℕ → ℤ) (i : ℕ) :
    (initPoly n (fun i' j' ↦ (c i' j' : ℚ)) i).map (Rat.castHom ℂ) =
      (polyP n c i).map (Int.castRingHom ℂ) := by
  rw [initPoly_def, polyP_def, Polynomial.map_sum, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Order lower bound at `z = 1` for the formal logarithmic remainder built from `polyP`. -/
theorem rem_at_one_order_ge {a n rn M : ℕ} {c : ℕ → ℕ → ℤ}
    (hc : ∃ i ∈ Finset.Icc 1 a, ∃ j ∈ Finset.range (n + 1), c i j ≠ 0)
    (hlaur : ∀ d, 1 ≤ d → d < M → laurentCoeff a n c d = 0) :
    (((M : ℤ) - 1 : ℤ) : WithTop ℤ) ≤ logOrder (∑ i ∈ Finset.Icc 1 (maxActiveRow a n c),
      Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ)
        (Polynomial.X ^ rn * (polyP n c i).map (Int.castRingHom ℂ)))) *
        ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - 1))) := by
  set b := maxActiveRow a n c
  have hb1 : 1 ≤ b := one_le_maxActiveRow hc; have hba : b ≤ a := maxActiveRow_le a n c
  let cQ : ℕ → ℕ → ℚ := fun i' j' ↦ (c i' j' : ℚ)
  let s_base : PowerSeries ℂ := ∑ i ∈ Finset.Icc 1 b,
    (((polyP n c i).map (Int.castRingHom ℂ)).taylor 1 : PowerSeries ℂ) *
      negLogPowPS 1 one_ne_zero (i - 1)
  have hsum_eq : (∑ i ∈ Finset.Icc 1 b,
        Polynomial.C (laurentAtFinite 1 (algebraMap ℂ[X] (RatFunc ℂ)
          (Polynomial.X ^ rn * (polyP n c i).map (Int.castRingHom ℂ)))) *
          ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - 1))) =
      ofPowerSeriesLog (((Polynomial.X ^ rn : ℂ[X]).taylor 1 : PowerSeries ℂ)) *
        ofPowerSeriesLog s_base := by
    dsimp only [s_base]; rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul (algebraMap ℂ[X] (RatFunc ℂ)), map_mul (laurentAtFinite 1), Polynomial.C_mul,
      mul_assoc, laurentAtFinite_algebraMap, ← ofPowerSeriesLog_apply, laurentAtFinite_algebraMap,
      ← ofPowerSeriesLog_apply, map_mul ofPowerSeriesLog]
  rw [hsum_eq]; rcases le_or_gt M 1 with hM1 | hM1
  · rw [← map_mul]; exact le_trans (WithTop.coe_le_coe.mpr (by omega : (M : ℤ) - 1 ≤ 0))
      (zero_le_logOrder_ofPowerSeriesLog _)
  · rw [show (((M : ℤ) - 1 : ℤ) : WithTop ℤ) = ((M - 1 : ℕ) : WithTop ℤ) by congr 1; omega]
    have h0_left := zero_le_logOrder_ofPowerSeriesLog
      (((Polynomial.X ^ rn : ℂ[X]).taylor 1 : PowerSeries ℂ))
    have hbase : ((M - 1 : ℕ) : WithTop ℤ) ≤ logOrder (ofPowerSeriesLog s_base) := by
      refine le_order_powerSeries_of_coeff_zero fun m hm ↦ ?_
      have hfac_ne : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      suffices hconst : PowerSeries.constantCoeff
          ((PowerSeries.derivative : PowerSeries ℂ → PowerSeries ℂ)^[m] s_base) = 0 by
        rw [constantCoeff_iterate_derivative] at hconst
        exact (mul_eq_zero.mp hconst).resolve_left hfac_ne
      let G' : ℕ → LogLaurent := fun i ↦
        if i = 0 then 0 else ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - 1))
      have hiter : ofPowerSeriesLog
          ((PowerSeries.derivative : PowerSeries ℂ → PowerSeries ℂ)^[m] s_base) =
          ∑ i ∈ Finset.Icc 1 b, Polynomial.C (laurentAtFinite 1 (ratDiffPos b n cQ (m + 1) i)) *
            ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - 1)) := by
        rw [← logDeriv_iterate_ofPowerSeriesLog]
        have hs : ofPowerSeriesLog s_base = ∑ i ∈ Finset.Icc 1 b, Polynomial.C (laurentAtFinite 1
            (algebraMap ℂ[X] (RatFunc ℂ) ((initPoly n cQ i).map (Rat.castHom ℂ)))) * G' i := by
          dsimp only [s_base, G']; rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega, ↓reduceIte]
          rw [map_mul, initPoly_ratCast_eq_polyP_intCast, laurentAtFinite_algebraMap,
            ofPowerSeriesLog_apply]
        rw [hs]; change (logDeriv : LogLaurent → LogLaurent)^[(m + 1) - 1] _ = _
        rw [logDeriv_iterate_sum_full hb1 n 0 0 cQ 1 G' (by simp [G'])
          (by simp [G', negLogPowPS_zero]) (fun i hi2 _ ↦ by
            simp only [G', show i ≠ 0 by omega, show i - 1 ≠ 0 by omega, ↓reduceIte]
            rw [show i - 1 - 1 = i - 2 by omega, show i - 1 = (i - 2) + 1 by omega]
            exact logDeriv_negLogPowPS 1 one_ne_zero (i - 2)) (k := m + 1) (by omega)]
        rw [show G' 0 = 0 by simp [G'], mul_zero, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp [G', show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega]
      choose q hq_eq hq_c using fun i ↦ exists_ps_ratDiffPos b n cQ (m + 1) i one_ne_zero
      have hrhs : (∑ i ∈ Finset.Icc 1 b, Polynomial.C (laurentAtFinite 1 (ratDiffPos b n cQ
          (m + 1) i)) * ofPowerSeriesLog (negLogPowPS 1 one_ne_zero (i - 1))) =
          ofPowerSeriesLog (∑ i ∈ Finset.Icc 1 b, q i * negLogPowPS 1 one_ne_zero (i - 1)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, hq_eq i, ← ofPowerSeriesLog_apply]
      rw [ofPowerSeriesLog_injective (hiter.trans hrhs), map_sum]
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 b := Finset.mem_Icc.mpr ⟨le_rfl, hb1⟩
      rw [Finset.sum_eq_single 1 (fun i hi _ ↦ by rw [map_mul, constantCoeff_negLogPowPS]; simp
          [show i - 1 ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega])
        (fun hnot ↦ (hnot h1_mem).elim), map_mul, hq_c 1, constantCoeff_negLogPowPS]
      simp only [↓reduceIte, mul_one]
      have htrunc : evalDiffPos b n cQ (m + 1) 1 1 = evalDiffPos a n cQ (m + 1) 1 1 := by
        simp only [evalDiffPos_def]; rw [clearedPolyPos_truncate_bound hba cQ
          (fun i' hi' hi'a j' hj' ↦ by simp [cQ, coeff_eq_zero_of_maxActiveRow_lt hi' hi'a hj'])
          (m + 1) 1]
      rw [htrunc, ← iteratedDeriv_logRemFn_one a n c (by omega)]
      exact (laurentCoeff_eq_zero_iff_iteratedDeriv_logRemFn_eq_zero a n M c (by omega)).mp
        hlaur (m + 1) (by omega) (by omega)
    simpa using (add_le_add h0_left hbase).trans (logOrder_mul_ge _ _)

/-- Rational multiplier `(α₁ z + α₀) / (z (1 - z))` at the `(h + 1, h)` transition. -/
noncomputable def ratR01 (α₀ α₁ : ℤ) : RatFunc ℂ :=
  (RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) / (RatFunc.X * (1 - RatFunc.X))

/-- Definitional formula for `ratR01`. -/
lemma ratR01_def (α₀ α₁ : ℤ) : ratR01 α₀ α₁ =
    (RatFunc.C (α₁ : ℂ) * RatFunc.X + RatFunc.C (α₀ : ℂ)) /
      (RatFunc.X * (1 - RatFunc.X)) := by rfl

/-- Regular power-series expansion of `ratR01 α₀ α₁` at `σ ∉ {0, 1}`. -/
lemma exists_ps_ratR01 (α₀ α₁ : ℤ) {σ : ℂ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) :
    ∃ q : PowerSeries ℂ, laurentAtFinite σ (ratR01 α₀ α₁) = HahnSeries.ofPowerSeries ℤ ℂ q := by
  let numP : PowerSeries ℂ :=
    PowerSeries.C (α₁ : ℂ) * (PowerSeries.C σ + PowerSeries.X) + PowerSeries.C (α₀ : ℂ)
  let denP : PowerSeries ℂ :=
    (PowerSeries.C σ + PowerSeries.X) * (1 - (PowerSeries.C σ + PowerSeries.X))
  obtain ⟨q, hq, _⟩ := exists_powerSeries_div_of_constantCoeff_ne_zero (p := numP) (u := denP)
    (by simp [denP, hσ0, sub_ne_zero.mpr hσ1.symm])
  refine ⟨q, ?_⟩; rw [ratR01_def, map_div₀, hq]; congr 1 <;>
    simp [numP, denP, laurentAtFinite_X, HahnSeries.ofPowerSeries_X]

/-- Strictly lower-triangular `N × N` Fuchsian system matrix with poles in `{0, 1}`. -/
noncomputable def multSysMatrix (h N : ℕ) (α₀ α₁ : ℤ) : Matrix (Fin N) (Fin N) (RatFunc ℂ) :=
  Matrix.of fun i j ↦
    if j.val + 1 = i.val then (if i.val = h + 1 then ratR01 α₀ α₁ else -1 / RatFunc.X) else 0

/-- Entry formula for `multSysMatrix`. -/
lemma multSysMatrix_apply (h N : ℕ) (α₀ α₁ : ℤ) (i j : Fin N) :
    multSysMatrix h N α₀ α₁ i j = if j.val + 1 = i.val then
      (if i.val = h + 1 then ratR01 α₀ α₁ else -1 / RatFunc.X) else 0 := by rfl

private lemma denom_eval_ne_zero_of_eq_div {x : RatFunc ℂ} {p q : ℂ[X]} {σ : ℂ}
    (hx : x = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) (hq : q.eval σ ≠ 0) :
    x.denom.eval σ ≠ 0 := by
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  obtain ⟨r, hr⟩ := (RatFunc.denom_dvd hq0).mpr ⟨p, hx⟩
  exact fun h0 ↦ hq (by rw [hr, Polynomial.eval_mul, h0, zero_mul])

/-- Every finite pole of `multSysMatrix h N α₀ α₁` lies in `{0, 1}`. -/
lemma multSysMatrix_poles_fin (h N : ℕ) (α₀ α₁ : ℤ) (i j : Fin N) {σ : ℂ}
    (hσ : σ ∉ ({0, 1} : Finset ℂ)) : (multSysMatrix h N α₀ α₁ i j).denom.eval σ ≠ 0 := by
  have hσ0 : σ ≠ 0 := fun h0 ↦ hσ (by simp [h0])
  have hσ1 : σ ≠ 1 := fun h1 ↦ hσ (by simp [h1])
  dsimp only [multSysMatrix, Matrix.of_apply]; split_ifs
  · refine denom_eval_ne_zero_of_eq_div (p := Polynomial.C (α₁ : ℂ) * Polynomial.X +
      Polynomial.C (α₀ : ℂ)) (q := Polynomial.X * (1 - Polynomial.X)) ?_
      (by simp [hσ0, sub_ne_zero.mpr hσ1.symm])
    simp [ratR01, RatFunc.algebraMap_X]
  · exact denom_eval_ne_zero_of_eq_div (p := -1) (q := Polynomial.X)
      (by simp [RatFunc.algebraMap_X]) (by simp [hσ0])
  · simp

/-- `multSysMatrix h N α₀ α₁` has at most simple poles at `0` and `1`. -/
lemma multSysMatrix_simple (h N : ℕ) (α₀ α₁ : ℤ) (i j : Fin N) {σ : ℂ}
    (hσ : σ ∈ ({0, 1} : Finset ℂ)) :
    ((RatFunc.X - RatFunc.C σ) * multSysMatrix h N α₀ α₁ i j).denom.eval σ ≠ 0 := by
  have hX := ratFunc_X_ne_zero_C; have h1X := ratFunc_one_sub_X_ne_zero_C
  dsimp only [multSysMatrix, Matrix.of_apply]; rcases Finset.mem_insert.mp hσ with rfl | hσ1
  · split_ifs
    · refine denom_eval_ne_zero_of_eq_div (p := Polynomial.C (α₁ : ℂ) * Polynomial.X +
        Polynomial.C (α₀ : ℂ)) (q := 1 - Polynomial.X) ?_ (by simp)
      simp only [ratR01, map_zero, sub_zero, map_add, map_mul, map_sub, map_one,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_C]; field_simp [hX, h1X]
    · refine denom_eval_ne_zero_of_eq_div (p := -1) (q := 1) ?_ (by simp)
      simp only [map_zero, sub_zero, map_neg, map_one]; field_simp [hX]
    · simp
  · rw [Finset.mem_singleton.mp hσ1]; split_ifs
    · refine denom_eval_ne_zero_of_eq_div
        (p := -(Polynomial.C (α₁ : ℂ) * Polynomial.X + Polynomial.C (α₀ : ℂ)))
        (q := Polynomial.X) ?_ (by simp)
      simp only [ratR01, map_one, map_neg, map_add, map_mul, RatFunc.algebraMap_X,
        ← RatFunc.algebraMap_C]; field_simp [hX, h1X]; ring
    · refine denom_eval_ne_zero_of_eq_div (p := 1 - Polynomial.X) (q := Polynomial.X) ?_ (by simp)
      simp only [map_one, map_sub, RatFunc.algebraMap_X]; field_simp [hX]; ring
    · simp

/-- `multSysMatrix h N α₀ α₁` vanishes to order at least `1` at `∞`. -/
lemma multSysMatrix_poles_inf (h N : ℕ) (α₀ α₁ : ℤ) (i j : Fin N) :
    (1 : WithTop ℤ) ≤ (laurentAtInfty (multSysMatrix h N α₀ α₁ i j)).orderTop := by
  have hX := ratFunc_X_ne_zero_C; have h1X := ratFunc_one_sub_X_ne_zero_C
  dsimp only [multSysMatrix, Matrix.of_apply]; split_ifs
  · have hrew : ratR01 α₀ α₁ =
        -(RatFunc.C (α₁ : ℂ) * RatFunc.X⁻¹ + RatFunc.C (α₀ : ℂ) * RatFunc.X⁻¹ ^ 2) /
          (1 - RatFunc.X⁻¹) := by
      have h1X' : RatFunc.X - 1 ≠ 0 := fun h0 ↦ h1X (by linear_combination -h0)
      dsimp only [ratR01]; field_simp [hX, h1X, h1X']
      rw [show RatFunc.X - 1 = -(1 - RatFunc.X) by ring]; ring
    have hXinv : laurentAtInfty (RatFunc.X⁻¹ : RatFunc ℂ) =
        HahnSeries.ofPowerSeries ℤ ℂ PowerSeries.X := by
      rw [map_inv₀, laurentAtInfty_X, HahnSeries.inv_single, inv_one, neg_neg,
        HahnSeries.ofPowerSeries_X]
    let numP : PowerSeries ℂ :=
      -(PowerSeries.C (α₁ : ℂ) * PowerSeries.X + PowerSeries.C (α₀ : ℂ) * PowerSeries.X ^ 2)
    obtain ⟨q, hq_eq, hq_c⟩ := exists_powerSeries_div_of_constantCoeff_ne_zero (p := numP)
      (u := 1 - PowerSeries.X) (by simp)
    have hmap : laurentAtInfty (ratR01 α₀ α₁) = HahnSeries.ofPowerSeries ℤ ℂ q := by
      rw [hrew, map_div₀, hq_eq]; congr 1 <;> simp [numP, hXinv]
    have hord := le_order_powerSeries_of_coeff_zero (s := q) (M := 1) fun m hm ↦ by
      rw [show m = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff, hq_c]; simp [numP]
    rwa [ofPowerSeriesLog_apply, logOrder_C, ← hmap] at hord
  · rw [map_div₀, map_neg, map_one, laurentAtInfty_X, div_eq_mul_inv,
      show ((-1 : LaurentSeries ℂ) * (HahnSeries.single (-1 : ℤ) (1 : ℂ))⁻¹) =
        -(HahnSeries.single (1 : ℤ) (1 : ℂ)) by
          rw [HahnSeries.inv_single, inv_one, neg_neg]; ring,
      HahnSeries.orderTop_neg, HahnSeries.orderTop_single one_ne_zero]; decide
  · simp

/-- Residue of `-1 / X` at `0` equals `-1`. -/
lemma res0_neg_inv_X : ratFuncResFinite (-1 / RatFunc.X) 0 = -1 := by
  rw [ratFuncResFinite_def, map_div₀, map_neg, map_one, laurentAtFinite_X, HahnSeries.C_zero,
    zero_add, div_eq_mul_inv,
    show ((-1 : LaurentSeries ℂ) * (HahnSeries.single (1 : ℤ) (1 : ℂ))⁻¹) =
      -(HahnSeries.single (-1 : ℤ) (1 : ℂ)) by rw [HahnSeries.inv_single, inv_one]; ring,
    HahnSeries.coeff_neg, HahnSeries.coeff_single_same]

/-- Residue of `ratR01 α₀ α₁` at `0` equals `α₀`. -/
lemma res0_ratR01 (α₀ α₁ : ℤ) : ratFuncResFinite (ratR01 α₀ α₁) 0 = (α₀ : ℂ) := by
  have hX := ratFunc_X_ne_zero_C; have h1X := ratFunc_one_sub_X_ne_zero_C
  have hrew : ratR01 α₀ α₁ = RatFunc.C (α₀ : ℂ) * RatFunc.X⁻¹ +
      RatFunc.C ((α₁ + α₀ : ℤ) : ℂ) / (1 - RatFunc.X) := by
    dsimp only [ratR01]; push_cast; field_simp [hX, h1X]; rw [map_add RatFunc.C]; ring
  obtain ⟨q, hq_eq, _⟩ := exists_powerSeries_div_of_constantCoeff_ne_zero
    (p := PowerSeries.C ((α₁ + α₀ : ℤ) : ℂ)) (u := 1 - PowerSeries.X) (by simp)
  have hreg : laurentAtFinite 0 (RatFunc.C ((α₁ + α₀ : ℤ) : ℂ) / (1 - RatFunc.X)) =
      HahnSeries.ofPowerSeries ℤ ℂ q := by
    rw [map_div₀, ← RatFunc.algebraMap_C, laurentAtFinite_algebraMap, Polynomial.taylor_C,
      map_sub, map_one, laurentAtFinite_X, hq_eq, Polynomial.coe_C, HahnSeries.C_zero, zero_add]
    simp [HahnSeries.ofPowerSeries_X]
  have hq_neg1 : (HahnSeries.ofPowerSeries ℤ ℂ q).coeff (-1) = 0 :=
    HahnSeries.coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (by decide : ((-1 : ℤ) : WithTop ℤ) < 0)
        (by simp [PowerSeries.orderTop_coe]))
  rw [ratFuncResFinite_def, hrew, map_add, HahnSeries.coeff_add, hreg, hq_neg1, add_zero,
    map_mul, ← RatFunc.algebraMap_C, laurentAtFinite_algebraMap, Polynomial.taylor_C, map_inv₀,
    laurentAtFinite_X, HahnSeries.C_zero, zero_add, HahnSeries.inv_single, inv_one,
    Polynomial.coe_C, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one, HahnSeries.coeff_single_same]

/-- Formal power-series Cauchy solution `g_m` at `σ ≠ 0` (`xNat 0 = 1`). -/
noncomputable def gSolPS (σ : ℂ) (hσ0 : σ ≠ 0) (r01PS : PowerSeries ℂ) (xNat : ℕ → ℂ) :
    ℕ → PowerSeries ℂ
  | 0 => 1
  | 1 => psIntegral (xNat 1) r01PS
  | m + 2 => psIntegral (xNat (m + 2))
      (PowerSeries.derivative (negLogAt σ hσ0) * gSolPS σ hσ0 r01PS xNat (m + 1))

/-- Base equation `gSolPS ... 0 = 1`. -/
lemma gSolPS_zero (σ : ℂ) (hσ0 : σ ≠ 0) (r01PS : PowerSeries ℂ) (xNat : ℕ → ℂ) :
    gSolPS σ hσ0 r01PS xNat 0 = 1 := by rfl
/-- Step equation `gSolPS ... 1 = psIntegral (xNat 1) r01PS`. -/
lemma gSolPS_one (σ : ℂ) (hσ0 : σ ≠ 0) (r01PS : PowerSeries ℂ) (xNat : ℕ → ℂ) :
    gSolPS σ hσ0 r01PS xNat 1 = psIntegral (xNat 1) r01PS := by rfl
/-- Step equation `gSolPS ... (m + 2)`. -/
lemma gSolPS_succ_succ (σ : ℂ) (hσ0 : σ ≠ 0) (r01PS : PowerSeries ℂ) (xNat : ℕ → ℂ) (m : ℕ) :
    gSolPS σ hσ0 r01PS xNat (m + 2) = psIntegral (xNat (m + 2))
      (PowerSeries.derivative (negLogAt σ hσ0) * gSolPS σ hσ0 r01PS xNat (m + 1)) := by rfl

/-- Formal power-series vector `y_{i, q}` at `z₀ ≠ 0`. -/
noncomputable def yZ0PS (h : ℕ) (σ : ℂ) (hσ0 : σ ≠ 0) (g : ℕ → PowerSeries ℂ)
    (q i : ℕ) : PowerSeries ℂ :=
  if i ≤ h then (if h ≤ i + q then negLogPowPS σ hσ0 (i + q - h) else 0)
  else ∑ p ∈ Finset.range (q + 1),
    PowerSeries.C ((-1 : ℂ) ^ p * ((i - h - 1 + p).choose p : ℂ)) *
      negLogPowPS σ hσ0 (q - p) * g (i - h + p)

/-- Definitional formula for `yZ0PS`. -/
lemma yZ0PS_def (h : ℕ) (σ : ℂ) (hσ0 : σ ≠ 0) (g : ℕ → PowerSeries ℂ) (q i : ℕ) :
    yZ0PS h σ hσ0 g q i = if i ≤ h then (if h ≤ i + q then negLogPowPS σ hσ0 (i + q - h) else 0)
      else ∑ p ∈ Finset.range (q + 1),
        PowerSeries.C ((-1 : ℂ) ^ p * ((i - h - 1 + p).choose p : ℂ)) *
          negLogPowPS σ hσ0 (q - p) * g (i - h + p) := by rfl

/-- Reduction of `yZ0PS` for `i ≤ h`. -/
lemma yZ0PS_le_h (h : ℕ) (σ : ℂ) (hσ0 : σ ≠ 0) (g : ℕ → PowerSeries ℂ) (q : ℕ) {i : ℕ}
    (hi : i ≤ h) : yZ0PS h σ hσ0 g q i =
      if h ≤ i + q then negLogPowPS σ hσ0 (i + q - h) else 0 := by
  rw [yZ0PS_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim]

/-- Reduction of `yZ0PS` for `h < i`. -/
lemma yZ0PS_gt_h (h : ℕ) (σ : ℂ) (hσ0 : σ ≠ 0) (g : ℕ → PowerSeries ℂ) (q : ℕ) {i : ℕ}
    (hi : h < i) : yZ0PS h σ hσ0 g q i = ∑ p ∈ Finset.range (q + 1),
      PowerSeries.C ((-1 : ℂ) ^ p * ((i - h - 1 + p).choose p : ℂ)) *
        negLogPowPS σ hσ0 (q - p) * g (i - h + p) := by
  rw [yZ0PS_def, ite_eq_right_iff.mpr fun hle ↦ by omega]

/-- Differential system identity for `yZ0PS` at `z₀ ≠ 0`. -/
lemma derivative_yZ0PS (h : ℕ) (σ : ℂ) (hσ0 : σ ≠ 0) (r01PS : PowerSeries ℂ)
    (xNat : ℕ → ℂ) {q : ℕ} (hq : q ≤ h) (i : ℕ) :
    let g := gSolPS σ hσ0 r01PS xNat; let dL := PowerSeries.derivative (negLogAt σ hσ0)
    PowerSeries.derivative (yZ0PS h σ hσ0 g q i) = if i = 0 then 0
      else if i = h + 1 then r01PS * yZ0PS h σ hσ0 g q h else dL * yZ0PS h σ hσ0 g q (i - 1) := by
  intro g dL; have hneg0 := negLogPowPS_zero σ hσ0
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [yZ0PS_le_h _ _ _ _ _ (Nat.zero_le _)]; simp only [↓reduceIte, zero_add]
    split_ifs
    · rw [show q = h by omega, Nat.sub_self, hneg0, PowerSeries.derivative_one]
    · exact map_zero _
  · simp only [hi0, ↓reduceIte]; by_cases hih : i ≤ h
    · simp only [show i ≠ h + 1 by omega, ↓reduceIte, yZ0PS_le_h h σ hσ0 g q hih,
        yZ0PS_le_h h σ hσ0 g q (by omega : i - 1 ≤ h)]
      by_cases hiq : h < i + q
      · simp only [show h ≤ i + q by omega, show h ≤ i - 1 + q by omega, ↓reduceIte]
        rw [show i + q - h = (i - 1 + q - h) + 1 by omega, derivative_negLogPowPS]
      · split_ifs <;> try (exfalso; omega)
        · rw [show i + q - h = 0 by omega, hneg0, PowerSeries.derivative_one, mul_zero]
        · rw [map_zero, mul_zero]
    · let r := i - h - 1
      have hyi : yZ0PS h σ hσ0 g q i = ∑ p ∈ Finset.range (q + 1),
          PowerSeries.C ((-1 : ℂ) ^ p * ((r + p).choose p : ℂ)) *
            negLogPowPS σ hσ0 (q - p) * g (r + 1 + p) := by
        rw [yZ0PS_gt_h _ _ _ _ _ (by omega), show i - h = r + 1 by omega]; rfl
      have hterm : ∀ p ∈ Finset.range (q + 1), PowerSeries.derivative
          (PowerSeries.C ((-1 : ℂ) ^ p * ((r + p).choose p : ℂ)) *
            negLogPowPS σ hσ0 (q - p) * g (r + 1 + p)) =
          PowerSeries.C ((-1 : ℂ) ^ p * ((r + p).choose p : ℂ)) *
            PowerSeries.derivative (negLogPowPS σ hσ0 (q - p)) * g (r + 1 + p) +
          PowerSeries.C ((-1 : ℂ) ^ p * ((r + p).choose p : ℂ)) *
            negLogPowPS σ hσ0 (q - p) * PowerSeries.derivative (g (r + 1 + p)) := fun p _ ↦ by
        rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      rw [hyi, map_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ
        (f := fun p ↦ PowerSeries.C _ * PowerSeries.derivative (negLogPowPS σ hσ0 (q - p)) *
          g (r + 1 + p)), Nat.sub_self, hneg0, PowerSeries.derivative_one, mul_zero, zero_mul,
        add_zero, show (∑ m ∈ Finset.range q, PowerSeries.C ((-1 : ℂ) ^ m *
          ((r + m).choose m : ℂ)) * PowerSeries.derivative (negLogPowPS σ hσ0 (q - m)) *
          g (r + 1 + m)) = ∑ m ∈ Finset.range q, PowerSeries.C ((-1 : ℂ) ^ m *
          ((r + m).choose m : ℂ)) * dL * negLogPowPS σ hσ0 (q - (m + 1)) * g (r + 1 + m) from
          Finset.sum_congr rfl fun m hm ↦ by
            rw [show q - m = (q - (m + 1)) + 1 by have := Finset.mem_range.mp hm; omega,
              derivative_negLogPowPS]; ring,
        Finset.sum_range_succ' (f := fun p ↦ PowerSeries.C _ * negLogPowPS σ hσ0 (q - p) *
          PowerSeries.derivative (g (r + 1 + p)))]
      by_cases hi_h1 : i = h + 1
      · simp only [hi_h1, ↓reduceIte, show r = 0 by omega, zero_add, Nat.choose_self,
          Nat.cast_one, mul_one, pow_zero, map_one, one_mul, Nat.sub_zero]
        have hB : (∑ m ∈ Finset.range q, PowerSeries.C ((-1 : ℂ) ^ (m + 1)) *
            negLogPowPS σ hσ0 (q - (m + 1)) * PowerSeries.derivative (g (1 + (m + 1)))) =
            -(∑ m ∈ Finset.range q, PowerSeries.C ((-1 : ℂ) ^ m) * dL *
              negLogPowPS σ hσ0 (q - (m + 1)) * g (1 + m)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [g]
          rw [show 1 + (m + 1) = m + 2 by omega, gSolPS_succ_succ, derivative_psIntegral,
            pow_succ (-1 : ℂ), mul_neg_one, map_neg, show m + 1 = 1 + m by omega]; ring
        rw [hB, add_neg_cancel_left, yZ0PS_le_h _ _ _ _ _ le_rfl]
        dsimp only [g]; rw [gSolPS_one, derivative_psIntegral]
        simp [show h ≤ h + q by omega]; ring
      · simp only [hi_h1, ↓reduceIte]; obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [hr']
        have hdg : ∀ p : ℕ, PowerSeries.derivative (g (r' + 1 + 1 + p)) = dL * g (r' + 1 + p) :=
          fun p ↦ by rw [show r' + 1 + 1 + p = (r' + p) + 2 by omega]; dsimp [g]; rw [
            gSolPS_succ_succ, derivative_psIntegral, show r' + p + 1 = r' + 1 + p by omega]
        simp only [hdg, pow_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, map_one,
          one_mul, Nat.sub_zero]
        have hy_prev : yZ0PS h σ hσ0 g q (i - 1) = (∑ m ∈ Finset.range q,
            PowerSeries.C ((-1 : ℂ) ^ (m + 1) * ((r' + (m + 1)).choose (m + 1) : ℂ)) *
              negLogPowPS σ hσ0 (q - (m + 1)) * g (r' + 1 + (m + 1))) +
            negLogPowPS σ hσ0 q * g (r' + 1) := by
          rw [yZ0PS_gt_h _ _ _ _ _ (by omega), show i - 1 - h - 1 = r' by omega,
            show i - 1 - h = r' + 1 by omega, Finset.sum_range_succ']; simp [add_assoc]
        rw [hy_prev, mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]; congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hch : ((r' + 1 + m + 1).choose (m + 1) : ℂ) =
              ((r' + 1 + m).choose m : ℂ) + ((r' + 1 + m).choose (m + 1) : ℂ) := by
            exact_mod_cast Nat.choose_succ_succ (r' + 1 + m) m
          have hC_sum : PowerSeries.C (-((-1 : ℂ) ^ m * (((r' + 1 + m).choose m : ℂ) +
              ((r' + 1 + m).choose (m + 1) : ℂ)))) =
              -(PowerSeries.C ((-1 : ℂ) ^ m * ((r' + 1 + m).choose m : ℂ))) +
              PowerSeries.C (-(-1 : ℂ) ^ m * ((r' + 1 + m).choose (m + 1) : ℂ)) := by
            rw [← map_neg, ← map_add]; congr 1; ring
          rw [show r' + 1 + (m + 1) = r' + 1 + m + 1 by omega, show r' + (m + 1) = r' + 1 + m by
            omega, pow_succ (-1 : ℂ), mul_neg_one, neg_mul, hch, hC_sum,
            show g (r' + 1 + 1 + m) = g (r' + 1 + m + 1) by congr 1; omega]; ring
        · rw [hdg 0, add_zero]; ring

/-- Expansion of `(initPoly (rn + n) (multShiftedCoeff b n rn p c) i').map (Rat.castHom ℂ)`. -/
lemma initPoly_multShiftedCoeff_map (b n rn p : ℕ) (c : ℕ → ℕ → ℤ) (i' : ℕ) :
    (initPoly (rn + n) (multShiftedCoeff b n rn p c) i').map (Rat.castHom ℂ) =
      if p + 1 ≤ i' ∧ i' ≤ b + p then
        Polynomial.C ((-1 : ℂ) ^ p * ((i' - p).ascFactorial p : ℂ)) *
          (Polynomial.X ^ rn * (polyP n c (i' - p)).map (Int.castRingHom ℂ))
      else 0 := by
  split_ifs with hi'
  · rw [initPoly_def, Polynomial.map_sum, polyP_def, Polynomial.map_sum, Finset.mul_sum,
      Finset.mul_sum, show Finset.range (rn + n + 1) = Finset.range rn ∪ Finset.Icc rn (rn + n) by
        ext x; simp; omega, Finset.sum_union (Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
        simp at hx1 hx2; omega),
      Finset.sum_eq_zero (fun j hj ↦ by
        simp [multShiftedCoeff_def, show ¬ rn ≤ j by have := Finset.mem_range.mp hj; omega]),
      zero_add]
    refine Finset.sum_bij (fun j' _ ↦ j' - rn)
      (fun _ hj' ↦ by rw [Finset.mem_Icc] at hj'; rw [Finset.mem_range]; omega)
      (fun _ hj₁ _ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨rn + j, by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega, by omega⟩)
      fun j' hj' ↦ ?_
    rw [Finset.mem_Icc] at hj'
    rw [multShiftedCoeff_def, ite_eq_left_iff.mpr fun hnot ↦
        (hnot ⟨hi'.1, hi'.2, hj'.1, hj'.2⟩).elim, Polynomial.map_monomial,
      Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, show j' = rn + (j' - rn) by omega, pow_add]
    simp only [Nat.add_sub_cancel_left, Int.coe_castRingHom, eq_ratCast, Rat.cast_intCast,
      Rat.cast_natCast, map_mul, map_pow, map_neg, map_one]; ring
  · rw [initPoly_eq_zero_of_row_zero fun j' _ ↦ by
      rw [multShiftedCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hi' ⟨h.1, h.2.1⟩).elim],
      Polynomial.map_zero]

/-- `logDeriv (1 : LogLaurent) = 0`. -/
lemma logDeriv_one_ll : logDeriv (1 : LogLaurent) = 0 := by
  rw [← map_one (algebraMap ℂ LogLaurent), logDeriv_algebraMap]

/-- `inftyDeriv (1 : LogLaurent) = 0`. -/
lemma inftyDeriv_one_ll : inftyDeriv (1 : LogLaurent) = 0 := by
  rw [← map_one (algebraMap ℂ LogLaurent), inftyDeriv_algebraMap]

/-- Sum over `Fin (b + h + 1)` vanishes below `h` and collapses to `Icc 1 b`. -/
lemma sum_fin_above_h {b h : ℕ} (f : ℕ → LogLaurent) (hf : ∀ i ≤ h, f i = 0) :
    (∑ i : Fin (b + h + 1), f i.val) = ∑ r ∈ Finset.Icc 1 b, f (h + r) := by
  rw [Fin.sum_univ_eq_sum_range f (b + h + 1),
    show Finset.range (b + h + 1) = Finset.range (h + 1) ∪ Finset.Icc (h + 1) (b + h) by
      ext u; simp; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ hu1 hu2 ↦ by simp at hu1 hu2; omega),
    Finset.sum_eq_zero (fun u hu ↦ hf u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))), zero_add]
  exact Finset.sum_bij (fun i _ ↦ i - h) (fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ hi₁ _ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun r hr ↦ ⟨h + r, by rw [Finset.mem_Icc] at hr ⊢; omega, by omega⟩)
    fun i hi ↦ by rw [show h + (i - h) = i by have := (Finset.mem_Icc.mp hi).1; omega]

private lemma coeff_logPow_mul_X_pow (v : LaurentSeries ℂ) (c s : ℂ) (k j : ℕ) :
    (Polynomial.C v *
      (c • (Polynomial.C (HahnSeries.C s) * (Polynomial.X : LogLaurent)) ^ k)).coeff j =
      if k = j then (c * s ^ k) • v else 0 := by
  have hL : Polynomial.C v *
      (c • (Polynomial.C (HahnSeries.C s) * (Polynomial.X : LogLaurent)) ^ k) =
      Polynomial.C (HahnSeries.C (c * s ^ k) * v) * (Polynomial.X : LogLaurent) ^ k := by
    simp only [mul_pow, ← algebraMap_mul_eq_smul_logLaurent, algebraMap_logLaurent_eq, map_mul,
      map_pow]; ring
  rw [hL, Polynomial.coeff_C_mul_X_pow]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Ne.symm hkj]

private lemma coeff_logPow_sum {b : ℕ} {s : ℂ} (v : ℕ → LaurentSeries ℂ) (k : ℕ) :
    (∑ r ∈ Finset.Icc (k + 1) b, Polynomial.C (v r) * (((r - k - 1).factorial : ℂ)⁻¹ •
      (Polynomial.C (HahnSeries.C s) * Polynomial.X) ^ (r - k - 1))).coeff (b - k - 1) =
      if k < b then (((b - k - 1).factorial : ℂ)⁻¹ * s ^ (b - k - 1)) • v b else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_logPow_mul_X_pow]
  split_ifs with hkb
  · rw [Finset.sum_eq_single b (fun _ hr hne ↦ ite_eq_right_iff.mpr fun _ ↦
        (hne (by rw [Finset.mem_Icc] at hr; omega)).elim)
      (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim),
      ite_eq_left_iff.mpr fun hnot ↦ (hnot rfl).elim]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Linear independence of divided-power `LogLaurent` combinations when `v b ≠ 0` and `s ≠ 0`. -/
lemma li_log_powers_of_top_ne_zero {b : ℕ} {s : ℂ} (hs : s ≠ 0)
    (v : ℕ → LaurentSeries ℂ) (hv : v b ≠ 0) :
    LinearIndependent ℂ (fun β : Fin b ↦ ∑ r ∈ Finset.Icc (β.val + 1) b,
      Polynomial.C (v r) * (((r - β.val - 1).factorial : ℂ)⁻¹ •
        (Polynomial.C (HahnSeries.C s) * Polynomial.X) ^ (r - β.val - 1))) := by
  refine (linearIndependent_logLaurent_iff _).mpr fun c hc β ↦ ?_
  have hstrong : ∀ m : ℕ, (hm : m < b) → c ⟨m, hm⟩ = 0 := fun m hm ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hzero := congrArg (fun p : LogLaurent ↦ p.coeff (b - m - 1)) hc
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hzero
      simp only [Polynomial.lcoeff_apply, coeff_smul_logLaurent] at hzero
      rw [Finset.sum_eq_single ⟨m, hm⟩ (fun j _ hne ↦ by
        rcases lt_trichotomy j.val m with hlt | heq | hgt
        · rw [ih j.val hlt j.isLt, ← HahnSeries.C_mul_eq_smul, map_zero, zero_mul]
        · exact (hne (Fin.ext heq)).elim
        · have hdeg : (∑ r ∈ Finset.Icc (j.val + 1) b, Polynomial.C (v r) *
              (((r - j.val - 1).factorial : ℂ)⁻¹ • (Polynomial.C (HahnSeries.C s) *
                Polynomial.X) ^ (r - j.val - 1))).coeff (b - m - 1) = 0 := by
            rw [← Polynomial.lcoeff_apply, map_sum]; refine Finset.sum_eq_zero fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr; rw [Polynomial.lcoeff_apply, coeff_logPow_mul_X_pow,
              ite_eq_right_iff.mpr fun _ ↦ by omega]
          rw [hdeg, smul_zero]) (fun hnot ↦ (hnot (Finset.mem_univ _)).elim), coeff_logPow_sum,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hm).elim, smul_smul, smul_eq_zero] at hzero
      exact (mul_eq_zero.mp (hzero.resolve_right hv)).resolve_right
        (mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)) (pow_ne_zero _ hs))
  exact hstrong β.val β.isLt

end Papers.arxiv_2109_10136
