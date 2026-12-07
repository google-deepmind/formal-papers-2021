module
/-
Source paper attribution (adapted work):
  Title: "A unified explicit form for difference formulas for fractional and
    classical derivatives"
  Authors: W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera
  Source: arXiv:2105.12997 (v1), https://arxiv.org/abs/2105.12997
  Copyright © 2021 W. A. Gunarathna, H. M. Nasir, W. B. Daundasekera.
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
    https://creativecommons.org/licenses/by/4.0/
    (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; provided
    without warranties — see Section 5 disclaimer of warranties).
  Adaptation notice: This Lean 4 module is an AI-generated formalization adapted
    and modified from the source preprint above; this adaptation does not imply
    endorsement by the original authors.
-/

public import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Lacunary Vandermonde Determinants, Elementary Symmetric Polynomials, and Unified Stencil Weights

Algebraic core of the unified explicit difference formulation (`arXiv:2105.12997v1`): elementary
symmetric polynomials and synthetic recurrences, column and lacunary Vandermonde determinants over
commutative rings, explicit stencil weights and `(1 - X) ^ d` polynomial factorization, and
recursive evaluation algorithms with quadratic operation bounds.

## Main declarations

* `espSubsetSum`, `espSum`, `espAddFactor`, `espForwardCoeffs`, `prod_X_add_C_eq_sum_espSum`,
  `coeff_prod_X_add_C_eq_espSum`, `coeff_pred_eq_of_mul_X_add_C`,
  `coeff_zero_sub_mul_eq_zero_of_mul_X_add_C`
* `colVandermonde`, `det_colVandermonde`, `lacunaryVandermonde`, `det_lacunaryVandermonde`
* `shiftedNodes`, `vandermondeRhs`, `unifiedNumerator`, `det_updateCol_colVandermonde_rhs`,
  `unifiedDenominator`, `unifiedDenominator_eq_factorial`, `unifiedDenominator_ne_zero`,
  `unifiedBeta`, `unifiedPoly`, `unifiedErrorCoeff`,
  `colVandermonde_mulVec_eq_vandermondeRhs_iff`, `forall_sum_shiftedNodes_pow_mul_eq_iff`,
  `map_unifiedBeta`, `unifiedBeta_rev`, `unifiedAuxPoly`, `one_sub_X_pow_dvd_unifiedPoly`
* `algDenominator`, `algDenominator_eq_unifiedDenominator`, `algNumerator`,
  `algNumerator_eq_unifiedNumerator`, `algErrorCoeff`, `algErrorCoeff_eq_unifiedErrorCoeff`,
  `directAddCount`, `directMulCount`, `algNumeratorOpCount`,
  `algNumeratorOpCount_le_three_mul_sq`

## Source correspondence

Formalizes Sections 3–4 and Appendices A–B of `arXiv:2105.12997v1`:
* Appendix B (Eqs. (36)–(37)): `espSubsetSum`, `espSum`, `prod_X_add_C_eq_sum_espSum`,
  `espAddFactor`, `espForwardCoeffs_eq_coeff_prod`, `coeff_pred_eq_of_mul_X_add_C`,
  `coeff_zero_sub_mul_eq_zero_of_mul_X_add_C`.
* Appendix A (Lemmas 1–3, Eqs. (22), (26), (35)): `colVandermonde`, `det_colVandermonde`,
  `lacunaryVandermonde`, `det_lacunaryVandermonde`, `det_updateCol_colVandermonde_rhs`.
* Section 3 (Eqs. (17), (21), (23)–(25)) & Section 4 (Algorithms 1–3): `shiftedNodes`,
  `vandermondeRhs`, `unifiedNumerator`, `unifiedDenominator`, `unifiedBeta`, `unifiedPoly`,
  `unifiedAuxPoly`, `unifiedErrorCoeff`, `algDenominator`, `algNumerator`, `algErrorCoeff`,
  `directAddCount`, `directMulCount`, `algNumeratorOpCount`.
-/

public section
open Finset Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2105_12997

/-! ### 1. Elementary symmetric polynomials and synthetic recurrences -/

section EspSemiring
variable {R S : Type*} [CommSemiring R] [CommSemiring S] {α β : Type*}

/-- Subset-indexed elementary symmetric polynomial of degree `k` on a finite set `s`. -/
def espSubsetSum (s : Finset α) (x : α → R) (k : ℕ) : R := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i
theorem espSubsetSum_def (s : Finset α) (x : α → R) (k : ℕ) :
    espSubsetSum s x k = ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i := by rfl
@[simp, grind =] theorem espSubsetSum_zero (s : Finset α) (x : α → R) : espSubsetSum s x 0 = 1 := by
  simp [espSubsetSum]
/-- An elementary symmetric sum of degree exceeding `s.card` vanishes. -/
theorem espSubsetSum_eq_zero_of_card_lt {s : Finset α} (x : α → R) {k : ℕ} (h : s.card < k) :
    espSubsetSum s x k = 0 := by rw [espSubsetSum_def, powersetCard_eq_empty.mpr h, sum_empty]
/-- Ring-homomorphism transport for `espSubsetSum`. -/
theorem map_espSubsetSum (φ : R →+* S) (s : Finset α) (x : α → R) (k : ℕ) :
    φ (espSubsetSum s x k) = espSubsetSum s (fun i ↦ φ (x i)) k := by simp [espSubsetSum]
private lemma espSubsetSum_map (e : α ↪ β) (s : Finset α) (x : β → R) (k : ℕ) :
    espSubsetSum (s.map e) x k = espSubsetSum s (x ∘ e) k := by
  simp [espSubsetSum, powersetCard_map]
private lemma espSubsetSum_mul_left (c : R) (s : Finset α) (x : α → R) (k : ℕ) :
    espSubsetSum s (fun i ↦ c * x i) k = c ^ k * espSubsetSum s x k := by
  rw [espSubsetSum_def, espSubsetSum_def, mul_sum]
  exact sum_congr rfl fun t ht ↦ by rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2]
/-- Equivalence between `espSubsetSum` and `Multiset.esymm` on the mapped underlying multiset. -/
theorem espSubsetSum_eq_multiset_esymm (s : Finset α) (x : α → R) (k : ℕ) :
    espSubsetSum s x k = (s.val.map x).esymm k := (Finset.esymm_map_val x s k).symm
private lemma prod_X_add_C_eq_sum_espSubsetSum (s : Finset α) (x : α → R) :
    (∏ i ∈ s, (X + C (x i))) =
      ∑ k ∈ range (s.card + 1), C (espSubsetSum s x k) * X ^ (s.card - k) := by
  have hprod : (∏ i ∈ s, (X + C (x i))) = ((s.val.map x).map fun r ↦ X + C r).prod := by
    rw [prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Multiset.prod_X_add_C_eq_sum_esymm, Multiset.card_map, card_val]
  exact sum_congr rfl fun k _ ↦ by rw [espSubsetSum_eq_multiset_esymm]
private lemma coeff_prod_X_add_C_eq_espSubsetSum (s : Finset α) (x : α → R) {m : ℕ}
    (hm : m ≤ s.card) : (∏ i ∈ s, (X + C (x i))).coeff m = espSubsetSum s x (s.card - m) :=
  Finset.prod_X_add_C_coeff s x hm

/-- Degree-`k` elementary symmetric polynomial in `N` parameters `x : Fin N → R`. -/
def espSum {N : ℕ} (x : Fin N → R) (k : ℕ) : R := espSubsetSum univ x k
theorem espSum_def {N : ℕ} (x : Fin N → R) (k : ℕ) : espSum x k = espSubsetSum univ x k := by rfl
@[simp, grind =] theorem espSum_zero {N : ℕ} (x : Fin N → R) : espSum x 0 = 1 := by simp [espSum]
/-- Ring-homomorphism transport for `espSum`. -/
theorem map_espSum (φ : R →+* S) {N : ℕ} (x : Fin N → R) (k : ℕ) :
    φ (espSum x k) = espSum (fun i ↦ φ (x i)) k := map_espSubsetSum φ univ x k
/-- Equivalence between `espSum` and `Multiset.esymm`. -/
theorem espSum_eq_multiset_esymm {N : ℕ} (x : Fin N → R) (k : ℕ) :
    espSum x k = ((univ : Finset (Fin N)).val.map x).esymm k :=
  espSubsetSum_eq_multiset_esymm univ x k
/-- Monic Vieta expansion of `∏ k : Fin N, (X + C (x k))` in terms of `espSum`. -/
theorem prod_X_add_C_eq_sum_espSum {N : ℕ} (x : Fin N → R) :
    (∏ k : Fin N, (X + C (x k))) = ∑ k ∈ range (N + 1), C (espSum x k) * X ^ (N - k) := by
  simpa [espSum] using prod_X_add_C_eq_sum_espSubsetSum (univ : Finset (Fin N)) x
/-- Coefficient form of the monic Vieta expansion for `∏ k : Fin N, (X + C (x k))`. -/
theorem coeff_prod_X_add_C_eq_espSum {N m : ℕ} (x : Fin N → R) (hm : m ≤ N) :
    (∏ k : Fin N, (X + C (x k))).coeff m = espSum x (N - m) := by
  simpa [espSum] using coeff_prod_X_add_C_eq_espSubsetSum (univ : Finset (Fin N)) x (by simpa)

/-- Forward factor-addition step updating polynomial coefficients on multiplying by `X + C xk`. -/
def espAddFactor (xk : R) (p : ℕ → R) (m : ℕ) : R := (if m = 0 then 0 else p (m - 1)) + xk * p m
theorem espAddFactor_def (xk : R) (p : ℕ → R) (m : ℕ) :
    espAddFactor xk p m = (if m = 0 then 0 else p (m - 1)) + xk * p m := by rfl
@[simp, grind =] theorem espAddFactor_zero (xk : R) (p : ℕ → R) :
    espAddFactor xk p 0 = xk * p 0 := by simp [espAddFactor]
@[simp, grind =] theorem espAddFactor_succ (xk : R) (p : ℕ → R) (m : ℕ) :
    espAddFactor xk p (m + 1) = p m + xk * p (m + 1) := by simp [espAddFactor]
/-- Applying `espAddFactor xk` to coefficients of `L` yields coefficients of `L * (X + C xk)`. -/
theorem espAddFactor_eq_coeff_mul {L : R[X]} {p : ℕ → R} (xk : R) (hp : ∀ m, p m = L.coeff m)
    (m : ℕ) : espAddFactor xk p m = (L * (X + C xk)).coeff m := by
  cases m with
  | zero => simp [hp 0, mul_add, mul_comm]
  | succ m => simp [hp m, hp (m + 1), mul_add, coeff_mul_X, coeff_mul_C, mul_comm]

/-- Iterated forward factor-addition coefficient table starting from the constant polynomial `1`. -/
def espForwardCoeffs (x : ℕ → R) : ℕ → ℕ → R
  | 0 => fun k ↦ if k = 0 then 1 else 0
  | m + 1 => espAddFactor (x m) (espForwardCoeffs x m)
@[simp, grind =] theorem espForwardCoeffs_zero (x : ℕ → R) (k : ℕ) :
    espForwardCoeffs x 0 k = if k = 0 then 1 else 0 := by rfl
@[simp, grind =] theorem espForwardCoeffs_succ (x : ℕ → R) (m : ℕ) :
    espForwardCoeffs x (m + 1) = espAddFactor (x m) (espForwardCoeffs x m) := by rfl
/-- Iterating `espAddFactor` computes the exact coefficients of `∏ i ∈ range m, (X + C (x i))`. -/
theorem espForwardCoeffs_eq_coeff_prod (x : ℕ → R) (m k : ℕ) :
    espForwardCoeffs x m k = (∏ i ∈ range m, (X + C (x i))).coeff k := by
  induction m generalizing k with
  | zero => simp [coeff_one]
  | succ m ih => rw [espForwardCoeffs_succ, prod_range_succ, espAddFactor_eq_coeff_mul (x m) ih k]
end EspSemiring

section EspRing
variable {R : Type*} [CommRing R] {α : Type*}
private lemma espSubsetSum_neg (s : Finset α) (x : α → R) (k : ℕ) :
    espSubsetSum s (fun i ↦ -x i) k = (-1 : R) ^ k * espSubsetSum s x k := by
  simpa using espSubsetSum_mul_left (-1 : R) s x k
private lemma espSum_neg {N : ℕ} (x : Fin N → R) (k : ℕ) :
    espSum (fun i ↦ -x i) k = (-1 : R) ^ k * espSum x k := espSubsetSum_neg univ x k
/-- Backward synthetic-division recurrence for `L.coeff (m - 1)` from `Q = L * (X + C xk)`. -/
theorem coeff_pred_eq_of_mul_X_add_C {L Q : R[X]} {xk : R} (hQ : Q = L * (X + C xk)) {m : ℕ}
    (hm : 1 ≤ m) : L.coeff (m - 1) = Q.coeff m - xk * L.coeff m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  have h := espAddFactor_eq_coeff_mul xk (L := L) (fun _ ↦ rfl) (k + 1)
  rw [espAddFactor_succ, ← hQ] at h; rw [← h]; ring
/-- Zero synthetic-division remainder at index `0` when `Q = L * (X + C xk)`. -/
theorem coeff_zero_sub_mul_eq_zero_of_mul_X_add_C {L Q : R[X]} {xk : R} (hQ : Q = L * (X + C xk)) :
    Q.coeff 0 - xk * L.coeff 0 = 0 := by
  have h := espAddFactor_eq_coeff_mul xk (L := L) (fun _ ↦ rfl) 0
  rw [espAddFactor_zero, ← hQ] at h; rw [← h]; ring
end EspRing
/-! ### 2. Column Vandermonde and lacunary Vandermonde determinants -/
section VandermondeDeterminants
variable {R : Type*} [CommRing R]
/-- Column-oriented `n × n` Vandermonde matrix with `(i, j)`-entry `x j ^ i`. -/
def colVandermonde {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin n) R := (Matrix.vandermonde x)ᵀ
theorem colVandermonde_def {n : ℕ} (x : Fin n → R) :
    colVandermonde x = (Matrix.vandermonde x)ᵀ := by rfl
@[simp, grind =] theorem colVandermonde_apply {n : ℕ} (x : Fin n → R) (i j : Fin n) :
    colVandermonde x i j = x j ^ (i : ℕ) := by rfl
/-- Product formula for the determinant of a column-oriented Vandermonde matrix. -/
theorem det_colVandermonde {n : ℕ} (x : Fin n → R) :
    (colVandermonde x).det = ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i) := by
  rw [colVandermonde_def, Matrix.det_transpose, Matrix.det_vandermonde]
/-- Lacunary `(q + 1) × (q + 1)` Vandermonde matrix skipping exponent `k : Fin (q + 2)`. -/
def lacunaryVandermonde {q : ℕ} (k : Fin (q + 2)) (x : Fin (q + 1) → R) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) R :=
  (Matrix.genVandermonde x (fun r ↦ (k.succAbove r : ℕ)))ᵀ
theorem lacunaryVandermonde_def {q : ℕ} (k : Fin (q + 2)) (x : Fin (q + 1) → R) :
    lacunaryVandermonde k x = (Matrix.genVandermonde x (fun r ↦ (k.succAbove r : ℕ)))ᵀ := by rfl
@[simp, grind =] theorem lacunaryVandermonde_apply {q : ℕ} (k : Fin (q + 2))
    (x : Fin (q + 1) → R) (r c : Fin (q + 1)) :
    lacunaryVandermonde k x r c = x c ^ (k.succAbove r : ℕ) := by rfl
@[simp] theorem lacunaryVandermonde_last {q : ℕ} (x : Fin (q + 1) → R) :
    lacunaryVandermonde (Fin.last (q + 1)) x = colVandermonde x := by ext r c; simp
private lemma ioi_castSucc_eq_insert_last {m : ℕ} (i : Fin m) :
    Ioi i.castSucc = insert (Fin.last m) ((Ioi i).map Fin.castSuccEmb) := by
  ext j; exact Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun r ↦ by simp [Fin.le_last]) j
/-- Lacunary Vandermonde determinant `(lacunaryVandermonde k x).det = det V * espSum x (q+1-k)`. -/
theorem det_lacunaryVandermonde {q : ℕ} (k : Fin (q + 2)) (x : Fin (q + 1) → R) :
    (lacunaryVandermonde k x).det = (colVandermonde x).det * espSum x (q + 1 - (k : ℕ)) := by
  let y : Fin (q + 2) → R[X] := Fin.snoc (fun i ↦ C (x i)) X
  have hcast : ∀ i : Fin (q + 1), y i.castSucc = C (x i) := fun i ↦ by simp [y]
  have hlast : y (Fin.last (q + 1)) = X := by simp [y]
  have hway1 : (colVandermonde y).det =
      C (colVandermonde x).det * ∏ i : Fin (q + 1), (X + C (-x i)) := by
    rw [det_colVandermonde, Fin.prod_univ_castSucc,
      show Ioi (Fin.last (q + 1)) = ∅ by ext j; simp [Fin.le_last], prod_empty, mul_one]
    have hinner : ∀ i : Fin (q + 1), (∏ j ∈ Ioi i.castSucc, (y j - y i.castSucc)) =
        (∏ j ∈ Ioi i, C (x j - x i)) * (X + C (-x i)) := fun i ↦ by
      rw [ioi_castSucc_eq_insert_last, prod_insert (by simp), prod_map, mul_comm]
      exact congr_arg₂ _ (prod_congr rfl fun _ _ ↦ by simp [hcast])
        (by simp [hlast, hcast, sub_eq_add_neg])
    simp_rw [hinner, prod_mul_distrib, det_colVandermonde, map_prod]
  have hway2 : (colVandermonde y).det = ∑ i : Fin (q + 2),
      C ((-1 : R) ^ ((i : ℕ) + (q + 1)) * (lacunaryVandermonde i x).det) * X ^ (i : ℕ) := by
    rw [Matrix.det_succ_column (colVandermonde y) (Fin.last (q + 1))]
    refine sum_congr rfl fun i _ ↦ ?_
    have hsub : (colVandermonde y).submatrix i.succAbove (Fin.last (q + 1)).succAbove =
        C.mapMatrix (lacunaryVandermonde i x) := by ext r c; simp [hcast]
    rw [hsub, ← RingHom.map_det]
    simp only [Fin.val_last, colVandermonde_apply, hlast, map_mul, map_pow, map_neg, map_one]; ring
  have hcoeff1 : ((colVandermonde y).det).coeff (k : ℕ) =
      (colVandermonde x).det * ((-1 : R) ^ (q + 1 - (k : ℕ)) * espSum x (q + 1 - (k : ℕ))) := by
    rw [hway1, coeff_C_mul, coeff_prod_X_add_C_eq_espSum _ (Fin.is_le k), espSum_neg]
  have hcoeff2 : ((colVandermonde y).det).coeff (k : ℕ) =
      (-1 : R) ^ ((k : ℕ) + (q + 1)) * (lacunaryVandermonde k x).det := by
    rw [hway2, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
    rw [sum_eq_single k (fun i _ hik ↦ by simp [Fin.val_ne_of_ne hik.symm]) (by simp)]; simp
  have heq := hcoeff2.symm.trans hcoeff1
  have hs1 : (-1 : R) ^ ((k : ℕ) + (q + 1)) * (-1 : R) ^ ((k : ℕ) + (q + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hs2 : (-1 : R) ^ ((k : ℕ) + (q + 1)) * (-1 : R) ^ (q + 1 - (k : ℕ)) = 1 := by
    rw [← pow_add, show ((k : ℕ) + (q + 1)) + (q + 1 - (k : ℕ)) = 2 * (q + 1) by
      have := Fin.is_le k; omega, pow_mul]; simp
  calc (lacunaryVandermonde k x).det
      = (-1 : R) ^ ((k : ℕ) + (q + 1)) *
          ((-1 : R) ^ ((k : ℕ) + (q + 1)) * (lacunaryVandermonde k x).det) := by
        rw [← mul_assoc, hs1, one_mul]
    _ = ((colVandermonde x).det * espSum x (q + 1 - (k : ℕ))) *
          ((-1 : R) ^ ((k : ℕ) + (q + 1)) * (-1 : R) ^ (q + 1 - (k : ℕ))) := by rw [heq]; ring
    _ = (colVandermonde x).det * espSum x (q + 1 - (k : ℕ)) := by rw [hs2, mul_one]
private lemma det_colVandermonde_erase {n : ℕ} (x : Fin n → R) (j : Fin n) :
    (colVandermonde x).det = (∏ a : Fin n, ∏ b ∈ Ioi a, if a ≠ j ∧ b ≠ j then x b - x a else 1) *
      ((-1 : R) ^ (j : ℕ) * ∏ m ∈ (univ : Finset (Fin n)).erase j, (x m - x j)) := by
  rw [det_colVandermonde]
  have hrow : ∀ a : Fin n, (∏ b ∈ Ioi a, (x b - x a)) =
      (∏ b ∈ Ioi a, if a ≠ j ∧ b ≠ j then x b - x a else 1) *
        (if a = j then ∏ b ∈ Ioi j, (x b - x j) else if a < j then x j - x a else 1) := by
    intro a; by_cases haj : a = j
    · subst haj; simp
    · by_cases hlt : a < j
      · have hjmem : j ∈ Ioi a := mem_Ioi.mpr hlt; rw [← prod_erase_mul _ _ hjmem]
        have herase : (∏ b ∈ (Ioi a).erase j, (x b - x a)) =
            ∏ b ∈ Ioi a, if a ≠ j ∧ b ≠ j then x b - x a else 1 := by
          rw [← prod_erase_mul (s := Ioi a) (a := j) _ hjmem]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_one]
          exact prod_congr rfl fun b hb ↦ by simp [haj, ne_of_mem_erase hb]
        rw [herase]; simp [haj, hlt]
      · simp only [haj, ↓reduceIte, hlt, mul_one]
        exact prod_congr rfl fun b hb ↦ by
          simp [haj, show b ≠ j from fun h ↦ hlt (h ▸ mem_Ioi.mp hb)]
  rw [prod_congr rfl fun a _ ↦ hrow a, prod_mul_distrib]; congr 1
  rw [← prod_erase_mul _ _ (mem_univ j)]; simp only [↓reduceIte]
  have hlt_eq : (∏ a ∈ (univ : Finset (Fin n)).erase j,
      if a = j then ∏ b ∈ Ioi j, (x b - x j) else if a < j then x j - x a else 1) =
      ∏ a ∈ Iio j, (x j - x a) := by
    have hcongr : (∏ a ∈ (univ : Finset (Fin n)).erase j,
        if a = j then ∏ b ∈ Ioi j, (x b - x j) else if a < j then x j - x a else 1) =
        ∏ a ∈ (univ : Finset (Fin n)).erase j, if a < j then x j - x a else 1 :=
      prod_congr rfl fun a ha ↦ by simp [ne_of_mem_erase ha]
    rw [hcongr, ← prod_filter]; congr 1; ext a
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hneg : (∏ a ∈ Iio j, (x j - x a)) = (-1 : R) ^ (j : ℕ) * ∏ a ∈ Iio j, (x a - x j) := by
    simp_rw [show ∀ a : Fin n, x j - x a = (-1 : R) * (x a - x j) from fun _ ↦ by ring,
      prod_mul_distrib, prod_const, Fin.card_Iio]
  rw [hlt_eq, hneg, mul_assoc, ← prod_union (disjoint_left.mpr fun a ha1 ha2 ↦
    lt_asymm (mem_Iio.mp ha1) (mem_Ioi.mp ha2))]; congr 2; ext m
  simp only [mem_union, mem_Iio, mem_Ioi, mem_erase, mem_univ, and_true, ne_iff_lt_or_gt]
end VandermondeDeterminants

/-! ### 3. Unified explicit stencil weights and generating polynomials -/

section UnifiedRing
/-- Shifted stencil nodes `λ - j` for `j : Fin N`. -/
def shiftedNodes {R : Type*} [Ring R] (lam : R) (N : ℕ) (j : Fin N) : R := lam - (j : R)
theorem shiftedNodes_def {R : Type*} [Ring R] (lam : R) (N : ℕ) (j : Fin N) :
    shiftedNodes lam N j = lam - (j : R) := by rfl
@[simp, grind =] theorem shiftedNodes_apply {R : Type*} [Ring R] (lam : R) (N : ℕ) (j : Fin N) :
    shiftedNodes lam N j = lam - (j : R) := by rfl
theorem shiftedNodes_sub_shiftedNodes {R : Type*} [Ring R] (lam : R) (N : ℕ)
    (m n : Fin N) : shiftedNodes lam N m - shiftedNodes lam N n = (n : R) - (m : R) := by
  simp [shiftedNodes]
private lemma shiftedNodes_injective {R : Type*} [Ring R] [CharZero R] (lam : R) (N : ℕ) :
    Function.Injective (shiftedNodes lam N) :=
  fun _ _ hij ↦ Fin.ext <| by simpa [shiftedNodes] using hij
/-- Right-hand side vector `d! · δ_{d, k}` of the Vandermonde moment system. -/
def vandermondeRhs {R : Type*} [Semiring R] (d N : ℕ) (k : Fin N) : R :=
  if (k : ℕ) = d then (d.factorial : R) else 0
theorem vandermondeRhs_def {R : Type*} [Semiring R] (d N : ℕ) (k : Fin N) :
    vandermondeRhs d N k = if (k : ℕ) = d then (d.factorial : R) else 0 := by rfl
@[simp, grind =] theorem vandermondeRhs_apply {R : Type*} [Semiring R] (d N : ℕ) (k : Fin N) :
    vandermondeRhs d N k = if (k : ℕ) = d then (d.factorial : R) else 0 := by rfl
/-- Numerator `N_j` of `β_j`, defined as the degree-`(p - 1)` ESP on `shiftedNodes` omitting `j`. -/
def unifiedNumerator {R : Type*} [CommRing R] (d p : ℕ) (lam : R) (j : Fin (p + d)) : R :=
  espSubsetSum ((univ : Finset (Fin (p + d))).erase j) (shiftedNodes lam (p + d)) (p - 1)
theorem unifiedNumerator_def {R : Type*} [CommRing R] (d p : ℕ) (lam : R) (j : Fin (p + d)) :
    unifiedNumerator d p lam j = espSubsetSum ((univ : Finset (Fin (p + d))).erase j)
      (shiftedNodes lam (p + d)) (p - 1) := by rfl
private lemma map_unifiedNumerator {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d p : ℕ)
    (lam : R) (j : Fin (p + d)) :
    φ (unifiedNumerator d p lam j) = unifiedNumerator d p (φ lam) j := by
  rw [unifiedNumerator_def, map_espSubsetSum]; congr 1; ext i; simp [shiftedNodes]
private lemma det_colVandermonde_succAbove {R : Type*} [CommRing R] {q : ℕ}
    (x : Fin (q + 2) → R) (j : Fin (q + 2)) :
    (colVandermonde (x ∘ j.succAbove)).det =
      ∏ n : Fin (q + 2), ∏ m ∈ Ioi n, if n ≠ j ∧ m ≠ j then x m - x n else 1 := by
  rw [det_colVandermonde]
  have hinner : ∀ a : Fin (q + 1), (∏ b ∈ Ioi a, (x (j.succAbove b) - x (j.succAbove a))) =
      ∏ m ∈ Ioi (j.succAbove a),
        if j.succAbove a ≠ j ∧ m ≠ j then x m - x (j.succAbove a) else 1 := by
    intro a; have hja : j.succAbove a ≠ j := Fin.succAbove_ne j a
    have hbij : (∏ b ∈ Ioi a, (x (j.succAbove b) - x (j.succAbove a))) =
        ∏ m ∈ (Ioi (j.succAbove a)).erase j, (x m - x (j.succAbove a)) := by
      refine prod_nbij j.succAbove (fun b hb ↦ mem_erase.mpr ⟨Fin.succAbove_ne j b,
          mem_Ioi.mpr (j.succAbove_lt_succAbove_iff.mpr (mem_Ioi.mp hb))⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨hmj, hlt⟩ := mem_erase.mp hm; obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hmj
      exact ⟨b, mem_Ioi.mpr (j.succAbove_lt_succAbove_iff.mp (mem_Ioi.mp hlt)), rfl⟩
    rw [hbij]; by_cases hmem : j ∈ Ioi (j.succAbove a)
    · rw [← prod_erase_mul (s := Ioi (j.succAbove a)) (a := j)
        (f := fun m ↦ if j.succAbove a ≠ j ∧ m ≠ j then x m - x (j.succAbove a) else 1) hmem]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_one]
      exact prod_congr rfl fun m hm ↦ by simp [hja, ne_of_mem_erase hm]
    · rw [erase_eq_of_notMem hmem]
      exact prod_congr rfl fun m hm ↦ by simp [hja, show m ≠ j from fun h ↦ hmem (h ▸ hm)]
  simp only [Function.comp_apply]; simp_rw [hinner]
  rw [← prod_erase_mul (s := univ) (a := j)
    (f := fun n ↦ ∏ m ∈ Ioi n, if n ≠ j ∧ m ≠ j then x m - x n else 1) (mem_univ j),
    prod_eq_one (s := Ioi j)
      (fun _ _ ↦ ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ h.1 rfl)), mul_one]
  refine prod_nbij j.succAbove (fun a _ ↦ mem_erase.mpr ⟨Fin.succAbove_ne j a, mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_erase hn); exact ⟨a, mem_univ a, rfl⟩
private lemma det_updateCol_colVandermonde_general {R : Type*} [CommRing R] :
    ∀ {N : ℕ} (x : Fin N → R) {d : ℕ} (_ : d < N) (j : Fin N),
      ((colVandermonde x).updateCol j (vandermondeRhs d N)).det =
        (-1 : R) ^ ((j : ℕ) + d) * (d.factorial : R) *
          (∏ n : Fin N, ∏ m ∈ Ioi n, if n ≠ j ∧ m ≠ j then x m - x n else 1) *
          espSubsetSum ((univ : Finset (Fin N)).erase j) x (N - 1 - d)
  | 0, _, _, hd, _ => absurd hd (Nat.not_lt_zero _)
  | 1, _, d, hd, j => by
    obtain rfl : d = 0 := Nat.lt_one_iff.mp hd; fin_cases j; rw [Matrix.det_fin_one]; simp
  | q + 2, x, d, hd, j => by
    let k₀ : Fin (q + 2) := ⟨d, hd⟩
    rw [Matrix.det_succ_column _ j, sum_eq_single k₀]
    · have hentry : (colVandermonde x).updateCol j (vandermondeRhs d (q + 2)) k₀ j =
          (d.factorial : R) := by simp [k₀]
      have hsub : ((colVandermonde x).updateCol j (vandermondeRhs d (q + 2))).submatrix
          k₀.succAbove j.succAbove = lacunaryVandermonde k₀ (x ∘ j.succAbove) := by
        ext r s; simp [Fin.succAbove_ne]
      have hesp : espSum (x ∘ j.succAbove) (q + 1 - d) =
          espSubsetSum ((univ : Finset (Fin (q + 2))).erase j) x (q + 1 - d) := by
        change espSubsetSum univ (x ∘ j.succAboveEmb) (q + 1 - d) = _
        rw [← espSubsetSum_map j.succAboveEmb]; congr 1; ext m; simp [Fin.exists_succAbove_eq_iff]
      rw [hentry, hsub, det_lacunaryVandermonde, det_colVandermonde_succAbove]
      change (-1 : R) ^ (d + (j : ℕ)) * (d.factorial : R) * (_ * espSum _ (q + 1 - d)) = _
      rw [hesp, show q + 2 - 1 - d = q + 1 - d from rfl, add_comm d (j : ℕ)]; ring
    · intro r _ hrk; simp [show (r : ℕ) ≠ d from fun h ↦ hrk (Fin.ext h)]
    · simp
/-- Cramer numerator determinant identity on replacing column `j` by `vandermondeRhs d (p + d)`. -/
theorem det_updateCol_colVandermonde_rhs {R : Type*} [CommRing R] {d p : ℕ} (hp : 1 ≤ p)
    (lam : R) (j : Fin (p + d)) :
    ((colVandermonde (shiftedNodes lam (p + d))).updateCol j (vandermondeRhs d (p + d))).det =
      (-1 : R) ^ ((j : ℕ) + d) * (d.factorial : R) *
        (∏ n : Fin (p + d), ∏ m ∈ Ioi n,
          if n ≠ j ∧ m ≠ j then shiftedNodes lam (p + d) m - shiftedNodes lam (p + d) n else 1) *
        unifiedNumerator d p lam j := by
  rw [det_updateCol_colVandermonde_general (shiftedNodes lam (p + d)) (by omega) j,
    show p + d - 1 - d = p - 1 by omega, ← unifiedNumerator_def]
end UnifiedRing

section UnifiedField
variable {K L : Type*} [Field K] [Field L]
/-- Denominator `D_j` of the unified stencil weight `β_j`. -/
def unifiedDenominator (d p : ℕ) (j : Fin (p + d)) : K :=
  (-1 : K) ^ d / (d.factorial : K) *
    ∏ m ∈ (univ : Finset (Fin (p + d))).erase j, ((j : K) - (m : K))
theorem unifiedDenominator_def (d p : ℕ) (j : Fin (p + d)) :
    (unifiedDenominator d p j : K) = (-1 : K) ^ d / (d.factorial : K) *
      ∏ m ∈ (univ : Finset (Fin (p + d))).erase j, ((j : K) - (m : K)) := by rfl
private lemma prod_range_sub_eq_factorial (a : ℕ) :
    (∏ m ∈ range a, ((a : K) - (m : K))) = (a.factorial : K) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ', Nat.factorial_succ]; push_cast
    rw [show (∏ k ∈ range a, ((a : K) + 1 - ((k : K) + 1))) = ∏ k ∈ range a, ((a : K) - (k : K))
      from prod_congr rfl fun _ _ ↦ by ring, ih]; ring
private lemma prod_Ico_sub_eq_signed_factorial {N a : ℕ} (ha : a < N) :
    (∏ m ∈ Ico (a + 1) N, ((a : K) - (m : K))) =
      (-1 : K) ^ (N - 1 - a) * ((N - 1 - a).factorial : K) := by
  rw [prod_Ico_eq_prod_range, show N - (a + 1) = N - 1 - a by omega]
  simp_rw [show ∀ k : ℕ, ((a : K) - ((a + 1 + k : ℕ) : K)) = (-1 : K) * ((k + 1 : ℕ) : K) from
    fun _ ↦ by push_cast; ring, prod_mul_distrib, prod_const, card_range]
  congr 1; induction N - 1 - a with
  | zero => simp
  | succ r ihr => rw [prod_range_succ, ihr, Nat.factorial_succ]; push_cast; ring
/-- Signed factorial formula `D_j = (-1)^(p - 1 - j) / d! * j! * (p + d - 1 - j)!`. -/
theorem unifiedDenominator_eq_factorial (d p : ℕ) (j : Fin (p + d)) :
    (unifiedDenominator d p j : K) = (-1 : K) ^ ((p : ℤ) - 1 - (j : ℤ)) / (d.factorial : K) *
      ((j : ℕ).factorial : K) * ((p + d - 1 - (j : ℕ)).factorial : K) := by
  rw [unifiedDenominator_def, show (univ : Finset (Fin (p + d))).erase j = Iio j ∪ Ioi j by
    ext m; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi, ne_iff_lt_or_gt],
    prod_union (disjoint_left.mpr fun m hm1 hm2 ↦ lt_asymm (mem_Iio.mp hm1) (mem_Ioi.mp hm2))]
  have hlt_prod : (∏ m ∈ Iio j, ((j : K) - (m : K))) = ((j : ℕ).factorial : K) :=
    (prod_nbij Fin.val (fun a ha ↦ mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp ha)))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Nat.lt_trans (mem_range.mp hm) j.isLt⟩,
        mem_Iio.mpr (Fin.lt_def.mpr (mem_range.mp hm)), rfl⟩) (fun _ _ ↦ rfl)).trans
      (prod_range_sub_eq_factorial (j : ℕ))
  have hgt_prod : (∏ m ∈ Ioi j, ((j : K) - (m : K))) =
      (-1 : K) ^ (p + d - 1 - (j : ℕ)) * ((p + d - 1 - (j : ℕ)).factorial : K) :=
    (prod_nbij Fin.val (fun a ha ↦ mem_Ico.mpr ⟨Fin.lt_def.mp (mem_Ioi.mp ha), a.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, (mem_Ico.mp hm).2⟩,
        mem_Ioi.mpr (Fin.lt_def.mpr (mem_Ico.mp hm).1), rfl⟩) (fun _ _ ↦ rfl)).trans
      (prod_Ico_sub_eq_signed_factorial j.isLt)
  have hneg1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hsign : (-1 : K) ^ d * (-1 : K) ^ (p + d - 1 - (j : ℕ)) =
      (-1 : K) ^ ((p : ℤ) - 1 - (j : ℤ)) := by
    rw [← zpow_natCast (-1 : K) d, ← zpow_natCast (-1 : K) (p + d - 1 - (j : ℕ)), ← zpow_add₀ hneg1,
      show (d : ℤ) + ((p + d - 1 - (j : ℕ) : ℕ) : ℤ) = ((p : ℤ) - 1 - (j : ℤ)) + 2 * (d : ℤ) by
        have := j.isLt; omega, zpow_add₀ hneg1, zpow_mul]; simp
  rw [hlt_prod, hgt_prod, ← hsign]; ring
/-- Over a characteristic-zero field, every denominator `unifiedDenominator d p j` is nonzero. -/
theorem unifiedDenominator_ne_zero [CharZero K] {d p : ℕ} (j : Fin (p + d)) :
    (unifiedDenominator d p j : K) ≠ 0 := by
  rw [unifiedDenominator_eq_factorial]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr d.factorial_ne_zero)) (Nat.cast_ne_zero.mpr (j : ℕ).factorial_ne_zero))
    (Nat.cast_ne_zero.mpr (p + d - 1 - (j : ℕ)).factorial_ne_zero)
/-- Unified explicit stencil coefficient `β_j = N_j / D_j`. -/
def unifiedBeta (d p : ℕ) (lam : K) (j : Fin (p + d)) : K :=
  unifiedNumerator d p lam j / unifiedDenominator d p j
theorem unifiedBeta_def (d p : ℕ) (lam : K) (j : Fin (p + d)) :
    unifiedBeta d p lam j = unifiedNumerator d p lam j / unifiedDenominator d p j := by rfl
/-- Base generator polynomial `P(X) = ∑ j : Fin (p + d), β_j X^j` of the unified stencil. -/
noncomputable def unifiedPoly (d p : ℕ) (lam : K) : K[X] :=
  ∑ j : Fin (p + d), C (unifiedBeta d p lam j) * X ^ (j : ℕ)
theorem unifiedPoly_def (d p : ℕ) (lam : K) :
    unifiedPoly d p lam = ∑ j : Fin (p + d), C (unifiedBeta d p lam j) * X ^ (j : ℕ) := by rfl
@[simp, grind =] theorem coeff_unifiedPoly (d p : ℕ) (lam : K) (j : Fin (p + d)) :
    (unifiedPoly d p lam).coeff (j : ℕ) = unifiedBeta d p lam j := by
  rw [unifiedPoly_def, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [sum_eq_single j (fun i _ hij ↦ by simp [Fin.val_ne_of_ne hij.symm]) (by simp)]; simp
/-- Error coefficient `R_m = α / (m! * d) * ∑ j, (λ - j)^m * β_j` of the unified stencil. -/
def unifiedErrorCoeff (α : K) (d p : ℕ) (lam : K) (m : ℕ) : K :=
  α / ((m.factorial : K) * (d : K)) * ∑ j : Fin (p + d), (lam - (j : K)) ^ m * unifiedBeta d p lam j
theorem unifiedErrorCoeff_def (α : K) (d p : ℕ) (lam : K) (m : ℕ) :
    unifiedErrorCoeff α d p lam m = α / ((m.factorial : K) * (d : K)) *
      ∑ j : Fin (p + d), (lam - (j : K)) ^ m * unifiedBeta d p lam j := by rfl
/-- Scalar-extension compatibility for `unifiedBeta`. -/
theorem map_unifiedBeta (φ : K →+* L) (d p : ℕ) (lam : K) (j : Fin (p + d)) :
    φ (unifiedBeta d p lam j) = unifiedBeta d p (φ lam) j := by
  rw [unifiedBeta_def, unifiedBeta_def, map_div₀, map_unifiedNumerator]; simp [unifiedDenominator]
/-- Scalar-extension compatibility for `unifiedPoly`. -/
theorem map_unifiedPoly (φ : K →+* L) (d p : ℕ) (lam : K) :
    (unifiedPoly d p lam).map φ = unifiedPoly d p (φ lam) := by
  rw [unifiedPoly_def, unifiedPoly_def, Polynomial.map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp [map_unifiedBeta]
/-- Scalar-extension compatibility for `unifiedErrorCoeff`. -/
theorem map_unifiedErrorCoeff (φ : K →+* L) (α : K) (d p : ℕ) (lam : K) (m : ℕ) :
    φ (unifiedErrorCoeff α d p lam m) = unifiedErrorCoeff (φ α) d p (φ lam) m := by
  simp [unifiedErrorCoeff, map_unifiedBeta]
/-- Index-reversal symmetry `β_{N-1-j}(N - 1 - λ) = (-1)^d β_j(λ)` for `1 ≤ p`. -/
theorem unifiedBeta_rev {d p : ℕ} (hp : 1 ≤ p) (lam : K) (j : Fin (p + d)) :
    unifiedBeta d p (((p + d - 1 : ℕ) : K) - lam) j.rev = (-1 : K) ^ d * unifiedBeta d p lam j := by
  have herase : ((univ : Finset (Fin (p + d))).erase j).map Fin.revPerm.toEmbedding =
      (univ : Finset (Fin (p + d))).erase j.rev := by
    ext m; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply, mem_erase,
      mem_univ, and_true]; exact ⟨fun ⟨a, haj, ham⟩ ↦ ham ▸ Fin.rev_injective.ne haj,
      fun hm ↦ ⟨m.rev, fun h ↦ hm (by rw [← h, Fin.rev_rev]), Fin.rev_rev m⟩⟩
  have hrc : ∀ m : Fin (p + d), ((m.rev : ℕ) : K) = ((p + d - 1 : ℕ) : K) - (m : K) := fun m ↦ by
    rw [Fin.val_rev, show p + d - ((m : ℕ) + 1) = p + d - 1 - (m : ℕ) by omega,
      Nat.cast_sub (by omega)]
  have hnum : unifiedNumerator d p (((p + d - 1 : ℕ) : K) - lam) j.rev =
      (-1 : K) ^ (p - 1) * unifiedNumerator d p lam j := by
    rw [unifiedNumerator_def, unifiedNumerator_def, ← herase, espSubsetSum_map, ← espSubsetSum_neg]
    congr 1; ext m
    simp only [Function.comp_apply, Equiv.toEmbedding_apply, Fin.revPerm_apply, shiftedNodes_apply,
      hrc]; ring
  have hden : (unifiedDenominator d p j.rev : K) =
      (-1 : K) ^ (p + d - 1) * (unifiedDenominator d p j : K) := by
    rw [unifiedDenominator_def, unifiedDenominator_def, ← herase, prod_map]
    have hdiff : ∀ m : Fin (p + d),
        ((Fin.revPerm.toEmbedding j : K) - (Fin.revPerm.toEmbedding m : K)) =
          (-1 : K) * ((j : K) - (m : K)) :=
      fun m ↦ by simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, hrc]; ring
    have hj_rev : ((j.rev : ℕ) : K) = (Fin.revPerm.toEmbedding j : K) := rfl
    simp_rw [hj_rev, hdiff, prod_mul_distrib, prod_const]
    rw [show ((univ : Finset (Fin (p + d))).erase j).card = p + d - 1 by simp]; ring
  rw [unifiedBeta_def, hnum, hden, show p + d - 1 = (p - 1) + d by omega, pow_add]
  have hneg_ne : (-1 : K) ^ (p - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hd_ne : (-1 : K) ^ d ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hd_sq : (-1 : K) ^ d * (-1 : K) ^ d = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [mul_assoc ((-1 : K) ^ (p - 1)), mul_div_mul_left _ _ hneg_ne, unifiedBeta_def]
  calc unifiedNumerator d p lam j / ((-1 : K) ^ d * unifiedDenominator d p j)
      = ((-1 : K) ^ d * (-1 : K) ^ d) *
          (unifiedNumerator d p lam j / ((-1 : K) ^ d * unifiedDenominator d p j)) := by
        rw [hd_sq, one_mul]
    _ = (-1 : K) ^ d * (unifiedNumerator d p lam j / unifiedDenominator d p j) := by
        rw [mul_assoc, mul_div_assoc', mul_div_mul_left _ _ hd_ne]
section CharZeroSystem
variable [CharZero K]
private lemma det_colVandermonde_shiftedNodes_eq_mul_unifiedDenominator (d p : ℕ) (lam : K)
    (j : Fin (p + d)) : (colVandermonde (shiftedNodes lam (p + d))).det =
      (-1 : K) ^ ((j : ℕ) + d) * (d.factorial : K) * (∏ n : Fin (p + d), ∏ m ∈ Ioi n,
        if n ≠ j ∧ m ≠ j then shiftedNodes lam (p + d) m - shiftedNodes lam (p + d) n else 1) *
      unifiedDenominator d p j := by
  rw [det_colVandermonde_erase (shiftedNodes lam (p + d)) j]
  simp only [shiftedNodes_sub_shiftedNodes]
  have hdfac : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hd2 : (-1 : K) ^ d * (-1 : K) ^ d = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have hprod : (∏ m ∈ (univ : Finset (Fin (p + d))).erase j, ((j : K) - (m : K))) =
      (-1 : K) ^ d * (d.factorial : K) * unifiedDenominator d p j := by
    rw [unifiedDenominator_def]
    conv_lhs => rw [← one_mul (∏ _ ∈ _, _), ← div_self hdfac, ← one_mul (_ / _), ← hd2]
    ring
  rw [hprod, pow_add (-1 : K) (j : ℕ) d]; ring
/-- Matrix-vector equivalence `V(λ) *ᵥ b = d ↔ b = unifiedBeta d p lam` for `1 ≤ p` in char zero. -/
theorem colVandermonde_mulVec_eq_vandermondeRhs_iff {d p : ℕ} (hp : 1 ≤ p) (lam : K)
    (b : Fin (p + d) → K) : colVandermonde (shiftedNodes lam (p + d)) *ᵥ b =
      vandermondeRhs d (p + d) ↔ b = unifiedBeta d p lam := by
  let V := colVandermonde (shiftedNodes lam (p + d)); let rhs : _ → K := vandermondeRhs d (p + d)
  have hVdet : V.det ≠ 0 := by
    dsimp [V]; rw [colVandermonde_def, Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (shiftedNodes_injective lam (p + d))
  have hbeta : unifiedBeta d p lam = V.det⁻¹ • V.cramer rhs := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, V, rhs]
    have hV_j := det_colVandermonde_shiftedNodes_eq_mul_unifiedDenominator d p lam j
    rw [unifiedBeta_def, hV_j, det_updateCol_colVandermonde_rhs hp lam j, inv_mul_eq_div,
      mul_div_mul_left _ _ (left_ne_zero_of_mul (hV_j ▸ hVdet))]
  have hsol : V *ᵥ unifiedBeta d p lam = rhs := by
    rw [hbeta, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hVdet, one_smul]
  refine ⟨fun hb ↦ sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hVdet ?_), fun h ↦ h ▸ hsol⟩
  rw [Matrix.mulVec_sub, hb, hsol, sub_self]
/-- Entrywise shifted-moment system characterization of `unifiedBeta` for `1 ≤ p` in char zero. -/
theorem forall_sum_shiftedNodes_pow_mul_eq_iff {d p : ℕ} (hp : 1 ≤ p) (lam : K)
    (b : Fin (p + d) → K) : (∀ k : Fin (p + d), ∑ j : Fin (p + d),
      (lam - (j : K)) ^ (k : ℕ) * b j = if (k : ℕ) = d then (d.factorial : K) else 0) ↔
      ∀ j : Fin (p + d), b j = unifiedBeta d p lam j := by
  rw [← funext_iff (f := b), ← colVandermonde_mulVec_eq_vandermondeRhs_iff hp lam b, ← funext_iff]
  rfl
/-- Direct shifted-moment identity satisfied by `unifiedBeta`. -/
theorem sum_shiftedNodes_pow_mul_unifiedBeta (d p : ℕ) (hp : 1 ≤ p) (lam : K) (k : Fin (p + d)) :
    ∑ j : Fin (p + d), (lam - (j : K)) ^ (k : ℕ) * unifiedBeta d p lam j =
      if (k : ℕ) = d then (d.factorial : K) else 0 :=
  (forall_sum_shiftedNodes_pow_mul_eq_iff hp lam (unifiedBeta d p lam)).mpr (fun _ ↦ rfl) k
end CharZeroSystem
/-- Auxiliary polynomial of degree `< p` obtained by factoring `(1 - X) ^ d` from `unifiedPoly`. -/
noncomputable def unifiedAuxPoly (d p : ℕ) (lam : K) : K[X] :=
  (∑ n ∈ range p, C (((unifiedPoly d p lam).comp (1 - X)).coeff (n + d)) * X ^ n).comp (1 - X)
theorem unifiedAuxPoly_def (d p : ℕ) (lam : K) :
    unifiedAuxPoly d p lam = (∑ n ∈ range p,
      C (((unifiedPoly d p lam).comp (1 - X)).coeff (n + d)) * X ^ n).comp (1 - X) := by rfl
/-- Scalar-extension compatibility for `unifiedAuxPoly`. -/
theorem map_unifiedAuxPoly (φ : K →+* L) (d p : ℕ) (lam : K) :
    (unifiedAuxPoly d p lam).map φ = unifiedAuxPoly d p (φ lam) := by
  have hc : ∀ f : K[X], (f.comp (1 - X)).map φ = (f.map φ).comp (1 - X) :=
    fun f ↦ by rw [Polynomial.map_comp]; simp
  rw [unifiedAuxPoly_def, unifiedAuxPoly_def, hc]; congr 1
  simp_rw [Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ← coeff_map,
    hc, map_unifiedPoly]
/-- The auxiliary polynomial `unifiedAuxPoly d p lam` has degree strictly less than `p`. -/
theorem unifiedAuxPoly_degree_lt (d p : ℕ) (lam : K) : (unifiedAuxPoly d p lam).degree < p := by
  rw [unifiedAuxPoly_def, Polynomial.sum_comp]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe p)).mpr fun n hn ↦ ?_)
  simp only [mul_comp, C_comp, pow_comp, X_comp]
  have hdeg1 : (1 - X : K[X]).degree ≤ 1 := by
    rw [sub_eq_add_neg]; exact (degree_add_le _ _).trans
      (max_le (degree_one_le.trans (by decide)) (by simp [degree_X]))
  calc (C _ * (1 - X : K[X]) ^ n).degree
      ≤ 0 + n • (1 - X : K[X]).degree :=
        (degree_mul_le _ _).trans (add_le_add degree_C_le (degree_pow_le _ _))
    _ ≤ (n : WithBot ℕ) := by simpa using nsmul_le_nsmul_right hdeg1 n
    _ < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr (mem_range.mp hn)
section CharZeroFactorization
variable [CharZero K]
private lemma coeff_one_sub_X_pow :
    ∀ r m : ℕ, ((1 - X : K[X]) ^ r).coeff m = (-1 : K) ^ m * (r.choose m : K)
  | 0, 0 => by simp
  | 0, m + 1 => by simp [coeff_one]
  | r + 1, 0 => by simp [pow_succ, mul_sub, coeff_one_sub_X_pow r 0]
  | r + 1, m + 1 => by
    rw [pow_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X, coeff_one_sub_X_pow r (m + 1),
      coeff_one_sub_X_pow r m, Nat.choose_succ_succ]; push_cast; rw [pow_succ (-1 : K) m]; ring
private lemma coeff_unifiedPoly_comp_one_sub_X (d p : ℕ) (lam : K) (m : ℕ) :
    ((unifiedPoly d p lam).comp (1 - X)).coeff m =
      (-1 : K) ^ m * ∑ j : Fin (p + d), ((j : ℕ).choose m : K) * unifiedBeta d p lam j := by
  rw [unifiedPoly_def, Polynomial.sum_comp, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  simp only [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_one_sub_X_pow]; ring
private lemma descPochhammer_comp_sub_natDegree_and_coeff (lam : K) (m : ℕ) :
    ((descPochhammer K m).comp (C lam - X)).natDegree = m ∧
      ((descPochhammer K m).comp (C lam - X)).coeff m = (-1 : K) ^ m := by
  set q : K[X] := C lam - X; have hq1 : q.coeff 1 = -1 := by simp [q]
  have hq_deg : q.natDegree = 1 := le_antisymm ((natDegree_sub_le _ _).trans
    (max_le (by rw [natDegree_C]; exact Nat.zero_le 1) natDegree_X_le))
    (le_natDegree_of_ne_zero (hq1 ▸ neg_ne_zero.mpr one_ne_zero))
  have hdeg : ((descPochhammer K m).comp q).natDegree = m := by
    rw [natDegree_comp, descPochhammer_natDegree, hq_deg, mul_one]
  refine ⟨hdeg, ?_⟩; conv_lhs => arg 2; rw [← hdeg]
  rw [coeff_natDegree, leadingCoeff_comp (by omega), (monic_descPochhammer K m).leadingCoeff,
    one_mul, descPochhammer_natDegree, ← coeff_natDegree, hq_deg, hq1]
private lemma coeff_unifiedPoly_comp_one_sub_X_le {d p : ℕ} (hp : 1 ≤ p) (lam : K) {m : ℕ}
    (hm : m ≤ d) : ((unifiedPoly d p lam).comp (1 - X)).coeff m = if m = d then 1 else 0 := by
  rw [coeff_unifiedPoly_comp_one_sub_X]
  obtain ⟨hF_deg, hF_top⟩ := descPochhammer_comp_sub_natDegree_and_coeff lam m
  set F := (descPochhammer K m).comp (C lam - X)
  have heval : ∀ j : Fin (p + d),
      ((j : ℕ).choose m : K) = F.eval (lam - (j : K)) * (m.factorial : K)⁻¹ := fun j ↦ by
    rw [Nat.cast_choose_eq_descPochhammer_div (K := K), div_eq_mul_inv]
    congr 1; simp [F, eval_comp]
  have hF_sum : F = ∑ k ∈ range (m + 1), C (F.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow' F (by omega)
  have hswap : (∑ j : Fin (p + d), F.eval (lam - (j : K)) * unifiedBeta d p lam j) =
      ∑ k ∈ range (m + 1),
        F.coeff k * ∑ j : Fin (p + d), (lam - (j : K)) ^ k * unifiedBeta d p lam j := by
    conv_lhs => arg 2; ext j; rw [hF_sum, ← coe_evalRingHom, map_sum]
    simp_rw [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun k _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by simp [mul_assoc]
  have hmfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  simp_rw [heval, mul_right_comm _ (m.factorial : K)⁻¹, ← sum_mul, hswap]
  have hterm : ∀ k ∈ range (m + 1),
      F.coeff k * (∑ j : Fin (p + d), (lam - (j : K)) ^ k * unifiedBeta d p lam j) =
        if k = d then (-1 : K) ^ d * (d.factorial : K) else 0 := fun k hk ↦ by
    have hkm := mem_range.mp hk
    rw [sum_shiftedNodes_pow_mul_unifiedBeta d p hp lam ⟨k, by omega⟩]; split_ifs with hkd
    · have hkd' : k = d := hkd; have hmk : m = k := by omega
      rw [← hmk, hF_top, hmk, hkd']
    · simp
  rw [sum_congr rfl hterm]; by_cases hmd : m = d
  · subst hmd; simp only [↓reduceIte]
    rw [sum_eq_single m (fun _ _ hne ↦ by simp [hne]) (by simp)]
    simp [mul_inv_cancel_right₀ hmfac, ← pow_add, ← two_mul, pow_mul]
  · simp only [hmd, ↓reduceIte]
    rw [sum_eq_zero fun k hk ↦ by have := mem_range.mp hk; simp [show k ≠ d by omega]]; simp
/-- Exact polynomial factorization `unifiedPoly d p lam = (1 - X) ^ d * unifiedAuxPoly d p lam`. -/
theorem unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly {d p : ℕ} (hp : 1 ≤ p) (lam : K) :
    unifiedPoly d p lam = (1 - X) ^ d * unifiedAuxPoly d p lam := by
  set Q := (unifiedPoly d p lam).comp (1 - X)
  have hQ_gt : ∀ m, p + d ≤ m → Q.coeff m = 0 := fun m hm ↦ by
    rw [coeff_unifiedPoly_comp_one_sub_X]
    simp [fun j : Fin (p + d) ↦ Nat.choose_eq_zero_of_lt (Nat.lt_of_lt_of_le j.isLt hm)]
  have hQ_eq : Q = X ^ d * ∑ n ∈ range p, C (Q.coeff (n + d)) * X ^ n := by
    ext m; rw [coeff_X_pow_mul']; split_ifs with hdm
    · rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]; by_cases hmp : m - d < p
      · rw [sum_eq_single (m - d) (fun n _ hne ↦ by simp [hne.symm])
          (fun h ↦ absurd (mem_range.mpr hmp) h)]; simp [Nat.sub_add_cancel hdm]
      · rw [hQ_gt m (by omega)]; exact (sum_eq_zero fun n hn ↦ by
          have := mem_range.mp hn; simp [show m - d ≠ n by omega]).symm
    · simpa [(Nat.lt_of_not_ge hdm).ne] using
        coeff_unifiedPoly_comp_one_sub_X_le hp lam (Nat.lt_of_not_ge hdm).le
  have hQ_comp : Q.comp (1 - X) = unifiedPoly d p lam := by
    dsimp [Q]; rw [comp_assoc, show (1 - X : K[X]).comp (1 - X) = X by simp [sub_comp], comp_X]
  rw [← hQ_comp, hQ_eq, mul_comp, pow_comp, X_comp, unifiedAuxPoly_def]
/-- The base generator polynomial `unifiedPoly d p lam` is divisible by `(1 - X) ^ d`. -/
theorem one_sub_X_pow_dvd_unifiedPoly {d p : ℕ} (hp : 1 ≤ p) (lam : K) :
    (1 - X) ^ d ∣ unifiedPoly d p lam :=
  ⟨unifiedAuxPoly d p lam, unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly hp lam⟩
/-- Evaluating `unifiedAuxPoly d p lam` at `1` yields `1`. -/
theorem unifiedAuxPoly_eval_one {d p : ℕ} (hp : 1 ≤ p) (lam : K) :
    (unifiedAuxPoly d p lam).eval 1 = 1 := by
  rw [unifiedAuxPoly_def, eval_comp, show (1 - X : K[X]).eval 1 = 0 by simp, ← coe_evalRingHom,
    map_sum, sum_eq_single 0 (fun n _ hn0 ↦ by simp [zero_pow hn0])
      (fun h ↦ absurd (mem_range.mpr hp) h)]
  simpa using coeff_unifiedPoly_comp_one_sub_X_le (d := d) hp lam le_rfl
/-- Evaluating `unifiedAuxPoly d p lam` at `0` recovers the leading stencil weight `β_0`. -/
theorem unifiedAuxPoly_eval_zero {d p : ℕ} (hp : 1 ≤ p) (lam : K) :
    (unifiedAuxPoly d p lam).eval 0 = unifiedBeta d p lam ⟨0, by omega⟩ := by
  have hfac := congr_arg (Polynomial.eval 0)
    (unifiedPoly_eq_one_sub_X_pow_mul_unifiedAuxPoly (d := d) hp lam)
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_zero, one_pow, one_mul] at hfac
  rw [← hfac, ← coeff_zero_eq_eval_zero, coeff_unifiedPoly d p lam ⟨0, by omega⟩]
end CharZeroFactorization
end UnifiedField
/-! ### 4. Efficient evaluation algorithms and operation counts -/
section Algorithms
/-- Auxiliary step function for the recursive denominator computation. -/
def algDenominatorAux {K : Type*} [Field K] (d N : ℕ) : ℕ → K
  | 0 => ∏ m ∈ Ico (d + 1) N, (-(m : K))
  | j + 1 => (-((j + 1 : ℕ) : K)) / ((N - (j + 1) : ℕ) : K) * algDenominatorAux d N j
/-- Recursive denominator evaluation starting from `D_0 = ∏_{m = d + 1}^{p + d - 1} (-m)`. -/
def algDenominator {K : Type*} [Field K] (d p : ℕ) (j : Fin (p + d)) : K :=
  algDenominatorAux d (p + d) (j : ℕ)
theorem algDenominator_def {K : Type*} [Field K] (d p : ℕ) (j : Fin (p + d)) :
    (algDenominator d p j : K) = algDenominatorAux d (p + d) (j : ℕ) := by rfl
@[simp, grind =] theorem algDenominator_zero {K : Type*} [Field K] (d p : ℕ) (h0 : 0 < p + d) :
    (algDenominator d p ⟨0, h0⟩ : K) = ∏ m ∈ Ico (d + 1) (p + d), (-(m : K)) := by rfl
@[simp, grind =] theorem algDenominator_succ {K : Type*} [Field K] (d p : ℕ) {j : ℕ}
    (hj : j + 1 < p + d) : (algDenominator d p ⟨j + 1, hj⟩ : K) =
      (-((j + 1 : ℕ) : K)) / ((p + d - (j + 1) : ℕ) : K) *
        algDenominator d p ⟨j, Nat.lt_of_succ_lt hj⟩ := by rfl
private lemma factorial_mul_prod_Ico_eq {K : Type*} [CommRing K] (d : ℕ) :
    ∀ r : ℕ, (d.factorial : K) * (∏ m ∈ Ico (d + 1) (d + 1 + r), (m : K)) = ((d + r).factorial : K)
  | 0 => by simp
  | r + 1 => by
    rw [show d + 1 + (r + 1) = (d + 1 + r) + 1 by omega, prod_Ico_succ_top (by omega), ← mul_assoc,
      factorial_mul_prod_Ico_eq d r, show d + (r + 1) = (d + r) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
/-- The recursive denominator algorithm computes `unifiedDenominator` for `1 ≤ p` in char zero. -/
theorem algDenominator_eq_unifiedDenominator {K : Type*} [Field K] [CharZero K] {d p : ℕ}
    (hp : 1 ≤ p) (j : Fin (p + d)) : (algDenominator d p j : K) = unifiedDenominator d p j := by
  rcases j with ⟨k, hk⟩; induction k with
  | zero =>
    rw [algDenominator_zero, unifiedDenominator_eq_factorial]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero, Int.ofNat_zero, sub_zero]
    rw [show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have hneg : (∏ m ∈ Ico (d + 1) (p + d), (-(m : K))) =
        (-1 : K) ^ (p - 1) * ∏ m ∈ Ico (d + 1) (p + d), (m : K) := by
      simp_rw [show ∀ m : ℕ, (-(m : K)) = (-1 : K) * (m : K) from fun _ ↦ by ring,
        prod_mul_distrib, prod_const, Nat.card_Ico, show p + d - (d + 1) = p - 1 by omega]
    have hdfac : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
    have hprod := factorial_mul_prod_Ico_eq (K := K) d (p - 1)
    rw [show d + (p - 1) = d + 1 + (p - 1) - 1 by omega] at hprod
    rw [hneg, show p + d = d + 1 + (p - 1) by omega, div_mul_eq_mul_div, eq_div_iff hdfac, ← hprod]
    ring
  | succ k ih =>
    rw [algDenominator_succ d p hk, ih (Nat.lt_of_succ_lt hk),
      unifiedDenominator_eq_factorial d p ⟨k + 1, hk⟩,
      unifiedDenominator_eq_factorial d p ⟨k, Nat.lt_of_succ_lt hk⟩]
    have hsub_ne : ((p + d - (k + 1) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_rem : ((p + d - 1 - k).factorial : K) =
        ((p + d - (k + 1) : ℕ) : K) * ((p + d - 1 - (k + 1)).factorial : K) := by
      rw [show p + d - 1 - k = (p + d - 1 - (k + 1)) + 1 by omega, Nat.factorial_succ,
        show p + d - 1 - (k + 1) + 1 = p + d - (k + 1) by omega]; push_cast; rfl
    have hsign : (-1 : K) ^ ((p : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) =
        -((-1 : K) ^ ((p : ℤ) - 1 - (k : ℤ))) := by
      rw [show (p : ℤ) - 1 - (k : ℤ) = ((p : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
        zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero)]; ring
    rw [Nat.factorial_succ, Nat.cast_mul, hfac_rem, hsign]; field_simp [hsub_ne]
/-- Auxiliary downward sweep for the synthetic swap step of the numerator algorithm. -/
def algBackwardAux {R : Type*} [CommRing R] (N : ℕ) (x₁ x₂ : R) (p : ℕ → R) : ℕ → R
  | 0 => 0
  | t + 1 => p (N - (t + 1)) + x₁ * p (N - (t + 1) + 1) - x₂ * algBackwardAux N x₁ x₂ p t
/-- Sequence of polynomial coefficient vectors `M_0, ..., M_{N - 1}` for the numerator algorithm. -/
def algNumeratorCoeffs {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) : ℕ → ℕ → R
  | 0 => Fin.foldl (N - 1) (fun p m ↦ espAddFactor (x ⟨(m : ℕ) + 1, by omega⟩) p)
      (fun k ↦ if k = 0 then 1 else 0)
  | j + 1 => if hj : j + 1 < N then fun k ↦ if k < N then algBackwardAux N
      (x ⟨j, Nat.lt_of_succ_lt hj⟩) (x ⟨j + 1, hj⟩) (algNumeratorCoeffs x j) (N - k) else 0
    else algNumeratorCoeffs x j
/-- Two-stage numerator evaluation reading coefficient `d` of `M_j(X)` for `j : Fin (p + d)`. -/
def algNumerator {R : Type*} [CommRing R] (d p : ℕ) (lam : R) (j : Fin (p + d)) : R :=
  algNumeratorCoeffs (shiftedNodes lam (p + d)) (j : ℕ) d
theorem algNumerator_def {R : Type*} [CommRing R] (d p : ℕ) (lam : R) (j : Fin (p + d)) :
    algNumerator d p lam j = algNumeratorCoeffs (shiftedNodes lam (p + d)) (j : ℕ) d := by rfl
private lemma foldl_espAddFactor_eq_coeff {R : Type*} [CommSemiring R] {N : ℕ} (x : Fin N → R) :
    ∀ (r : ℕ) (_ : r ≤ N - 1) (k : ℕ),
      Fin.foldl r (fun p m ↦ espAddFactor (x ⟨(m : ℕ) + 1, by omega⟩) p)
        (fun k ↦ if k = 0 then 1 else 0) k =
      (∏ m ∈ (univ : Finset (Fin N)).filter (fun i : Fin N ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ r),
        (X + C (x m))).coeff k
  | 0, _, _ => by
    rw [show (univ : Finset (Fin N)).filter (fun i : Fin N ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 0) = ∅ by
      ext i; simp; omega, prod_empty]; simp [coeff_one]
  | r + 1, hr, k => by
    rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [espAddFactor_eq_coeff_mul _ (foldl_espAddFactor_eq_coeff x r (Nat.le_of_succ_le hr)) k,
      show (univ : Finset (Fin N)).filter (fun i : Fin N ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + 1) =
        insert ⟨r + 1, by omega⟩
          ((univ : Finset (Fin N)).filter (fun i : Fin N ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ r)) by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
      prod_insert (by simp), mul_comm]
private lemma coeff_prod_erase_eq_zero {R : Type*} [CommSemiring R] {N : ℕ}
    (x : Fin N → R) (j : Fin N) {k : ℕ} (hk : N ≤ k) :
    (∏ m ∈ (univ : Finset (Fin N)).erase j, (X + C (x m))).coeff k = 0 := by
  rw [prod_X_add_C_eq_sum_espSubsetSum, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [show ((univ : Finset (Fin N)).erase j).card = N - 1 by simp]
  exact sum_eq_zero fun r _ ↦ by simp [show k ≠ N - 1 - r by have := j.isLt; omega]
private lemma algNumeratorCoeffs_eq_coeff {R : Type*} [CommRing R] {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → R) : ∀ (j : ℕ) (hj : j < N) (k : ℕ), algNumeratorCoeffs x j k =
      (∏ m ∈ (univ : Finset (Fin N)).erase ⟨j, hj⟩, (X + C (x m))).coeff k
  | 0, _, k => by
    rw [algNumeratorCoeffs, foldl_espAddFactor_eq_coeff x (N - 1) le_rfl k,
      show (univ : Finset (Fin N)).filter (fun i : Fin N ↦ 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ N - 1) =
        (univ : Finset (Fin N)).erase ⟨0, hN⟩ by
        ext i; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, ne_eq, Fin.ext_iff]
        have := i.isLt; omega]
  | j + 1, hj, k => by
    simp only [algNumeratorCoeffs, hj, ↓reduceDIte]
    have ih := algNumeratorCoeffs_eq_coeff hN x j (Nat.lt_of_succ_lt hj)
    let j₁ : Fin N := ⟨j, Nat.lt_of_succ_lt hj⟩; let j₂ : Fin N := ⟨j + 1, hj⟩
    let P₁ := ∏ m ∈ (univ : Finset (Fin N)).erase j₁, (X + C (x m))
    let P₂ := ∏ m ∈ (univ : Finset (Fin N)).erase j₂, (X + C (x m))
    have hmul : P₁ * (X + C (x j₁)) = P₂ * (X + C (x j₂)) := by
      rw [prod_erase_mul _ _ (mem_univ j₁), prod_erase_mul _ _ (mem_univ j₂)]
    have haux : ∀ t ≤ N,
        algBackwardAux N (x j₁) (x j₂) (algNumeratorCoeffs x j) t = P₂.coeff (N - t) := by
      intro t; induction t with
      | zero => intro _; rw [algBackwardAux, Nat.sub_zero, coeff_prod_erase_eq_zero x j₂ le_rfl]
      | succ t iht =>
        intro ht; simp only [algBackwardAux]
        rw [ih (N - (t + 1)), ih (N - (t + 1) + 1), iht (Nat.le_of_succ_le ht),
          ← show N - (t + 1) + 1 = N - t by omega]
        have hadd := espAddFactor_eq_coeff_mul (x j₁) (L := P₁) (fun _ ↦ rfl) (N - (t + 1) + 1)
        rw [espAddFactor_succ] at hadd; rw [hadd]
        exact (coeff_pred_eq_of_mul_X_add_C hmul (Nat.le_add_left 1 _)).symm
    split_ifs with hk
    · rw [haux (N - k) (Nat.sub_le N k), show N - (N - k) = k by omega]
    · exact (coeff_prod_erase_eq_zero x j₂ (Nat.le_of_not_lt hk)).symm
/-- Equality `algNumerator d p lam j = unifiedNumerator d p lam j` over any `CommRing` (`1 ≤ p`). -/
theorem algNumerator_eq_unifiedNumerator {R : Type*} [CommRing R] {d p : ℕ} (hp : 1 ≤ p)
    (lam : R) (j : Fin (p + d)) : algNumerator d p lam j = unifiedNumerator d p lam j := by
  have hcard : ((univ : Finset (Fin (p + d))).erase j).card = p + d - 1 := by simp
  rw [algNumerator_def, algNumeratorCoeffs_eq_coeff (by omega) (shiftedNodes lam (p + d))
    j.1 j.isLt d, Fin.eta, coeff_prod_X_add_C_eq_espSubsetSum _ _ (by omega), hcard,
    show p + d - 1 - d = p - 1 by omega, ← unifiedNumerator_def]
/-- Iterative error-coefficient evaluator accumulating `∑ j, (λ - j)^(m + d) * β_j`. -/
def algErrorCoeff {K : Type*} [Field K] (α : K) (d p : ℕ) (lam : K) (m : ℕ) : K :=
  α / (((m + d).factorial : K) * (d : K)) * Fin.foldl (p + d)
    (fun acc j ↦ acc + shiftedNodes lam (p + d) j ^ (m + d) * unifiedBeta d p lam j) 0
theorem algErrorCoeff_def {K : Type*} [Field K] (α : K) (d p : ℕ) (lam : K) (m : ℕ) :
    algErrorCoeff α d p lam m = α / (((m + d).factorial : K) * (d : K)) * Fin.foldl (p + d)
      (fun acc j ↦ acc + shiftedNodes lam (p + d) j ^ (m + d) * unifiedBeta d p lam j) 0 := by rfl
private lemma fin_foldl_add_eq_sum {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (f : Fin n → M), Fin.foldl n (fun acc j ↦ acc + f j) 0 = ∑ j : Fin n, f j
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ← fin_foldl_add_eq_sum n (fun j ↦ f j.castSucc)]
/-- Equivalence between `algErrorCoeff` at order `m` and `unifiedErrorCoeff` at moment `m + d`. -/
theorem algErrorCoeff_eq_unifiedErrorCoeff {K : Type*} [Field K] (α : K) (d p : ℕ) (lam : K)
    (m : ℕ) : algErrorCoeff α d p lam m = unifiedErrorCoeff α d p lam (m + d) := by
  rw [algErrorCoeff_def, fin_foldl_add_eq_sum, unifiedErrorCoeff_def]; rfl
/-- Number of additions in direct subset-product evaluation of all `p + d` numerators. -/
def directAddCount (d p : ℕ) : ℕ := (p + d - 1).choose (p - 1) * (p + d)
theorem directAddCount_def (d p : ℕ) :
    directAddCount d p = (p + d - 1).choose (p - 1) * (p + d) := by rfl
/-- Number of multiplications in direct subset-product evaluation of all `p + d` numerators. -/
def directMulCount (d p : ℕ) : ℕ := (p + d - 1).choose (p - 1) * (p + d) * (p - 1)
theorem directMulCount_def (d p : ℕ) :
    directMulCount d p = (p + d - 1).choose (p - 1) * (p + d) * (p - 1) := by rfl
/-- Total `(p - 1)`-subset summands across all `j : Fin (p + d)` equals `directAddCount d p`. -/
theorem directAddCount_eq_sum_card_powersetCard (d p : ℕ) : directAddCount d p =
    ∑ j : Fin (p + d), (((univ : Finset (Fin (p + d))).erase j).powersetCard (p - 1)).card := by
  simp [directAddCount, mul_comm]
/-- Direct addition count benchmark at `d = 10`, `p = 10`: `1,847,560` additions. -/
theorem directAddCount_ten_ten : directAddCount 10 10 = 1847560 := by
  rw [directAddCount_def, show 10 + 10 - 1 = 19 from rfl, show 10 - 1 = 9 from rfl,
    Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 19)]; norm_num [Nat.factorial]
/-- Direct multiplication count benchmark at `d = 10`, `p = 10`: `16,628,040` multiplications. -/
theorem directMulCount_ten_ten : directMulCount 10 10 = 16628040 := by
  rw [directMulCount_def, ← directAddCount_def, directAddCount_ten_ten]
/-- Total scalar recurrence-step count across both stages of `algNumerator`. -/
def algNumeratorOpCount (d p : ℕ) : ℕ := (∑ m ∈ Ico 1 (p + d), (m + 1)) + 2 * (p + d - 1) * (p + d)
theorem algNumeratorOpCount_def (d p : ℕ) :
    algNumeratorOpCount d p = (∑ m ∈ Ico 1 (p + d), (m + 1)) + 2 * (p + d - 1) * (p + d) := by rfl
private lemma two_mul_sum_Ico_succ : ∀ N : ℕ, 2 * (∑ m ∈ Ico 1 N, (m + 1)) = (N - 1) * (N + 2)
  | 0 | 1 => by simp
  | n + 2 => by rw [sum_Ico_succ_top (by omega), mul_add, two_mul_sum_Ico_succ (n + 1),
      show n + 1 - 1 = n from rfl, show n + 2 - 1 = n + 1 from rfl]; ring
/-- Closed-form identity `2 * algNumeratorOpCount d p = (p + d - 1) * (5 * (p + d) + 2)`. -/
theorem two_mul_algNumeratorOpCount (d p : ℕ) :
    2 * algNumeratorOpCount d p = (p + d - 1) * (5 * (p + d) + 2) := by
  rw [algNumeratorOpCount_def, mul_add, two_mul_sum_Ico_succ (p + d)]; ring
/-- Quadratic operation-count bound `algNumeratorOpCount d p ≤ 3 * (p + d) ^ 2`. -/
theorem algNumeratorOpCount_le_three_mul_sq (d p : ℕ) :
    algNumeratorOpCount d p ≤ 3 * (p + d) ^ 2 := by
  have h2 := two_mul_algNumeratorOpCount d p; rcases hN : p + d with _ | k
  · rw [hN] at h2; omega
  · rw [hN, Nat.add_sub_cancel] at h2; nlinarith
/-- Benchmark comparison at `d = 10`, `p = 10`: `969` recurrence steps vs direct counts. -/
theorem algNumeratorOpCount_ten_ten_lt_direct :
    algNumeratorOpCount 10 10 = 969 ∧ algNumeratorOpCount 10 10 < directAddCount 10 10 ∧
      algNumeratorOpCount 10 10 < directMulCount 10 10 := by
  have h := two_mul_algNumeratorOpCount 10 10; rw [directAddCount_ten_ten, directMulCount_ten_ten]
  omega
end Algorithms
end Papers.arxiv_2105_12997
