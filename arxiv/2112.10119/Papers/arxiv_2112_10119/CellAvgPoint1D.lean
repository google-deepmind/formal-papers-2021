module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Amat, David Levin, Juan
   Ruiz-Alvarez, Dionisio F. Yáñez, "Explicit multivariate approximations from cell-average
   data", arXiv:2112.10119v1, https://arxiv.org/abs/2112.10119v1. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10119.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# 1D Cell-Average to Point-Value Reconstruction: Algebraic System & Exactness

Formalizes the algebraic and polynomial core of Section 2.1 of Amat–Levin–Ruiz-Alvarez–Yáñez
(`arXiv:2112.10119`): combinatorial identities (`lema1`, `cor2`), lower unitriangularity and
unique solvability of the Taylor reconstruction linear system `M_m a_m = b_m`, the explicit
`m = 5` system and coefficients, exact reproduction of polynomials of degree `≤ 2m + 1`, and
equivalence with local polynomial interpolation of cell averages, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_10119.lema1`, `Papers.arxiv_2112_10119.cor2`:
  combinatorial identities for alternating central binomial sums.
* `Papers.arxiv_2112_10119.cellAvgMatrix_isLowerTriangular`,
  `Papers.arxiv_2112_10119.cellAvgMatrix_det_eq_one`,
  `Papers.arxiv_2112_10119.existsUnique_cellAvgMatrix_mulVec`:
  unitriangularity and unique solvability of `M_m a_m = b_m`.
* `Papers.arxiv_2112_10119.cellAvgMatrix_five_eq`,
  `Papers.arxiv_2112_10119.cellAvgRhsVec_five_eq`,
  `Papers.arxiv_2112_10119.cellAvgCoeff_one_to_five`: explicit `m = 5` example.
* `Papers.arxiv_2112_10119.cellAvgApprox_poly_eq`,
  `Papers.arxiv_2112_10119.cellAvgApprox_eq_of_cellAverage_eq`:
  polynomial reproduction of degree `≤ 2m + 1` and system equivalence.

## Source correspondence

`main.tex` (`arXiv:2112.10119v1`, Section 2.1, lines 134–371):
Lemma 2.1, Corollary 2.2, Proposition 2.3, Example 2.1, Corollary 2.5, and Proposition 2.6.
-/

public section

namespace Papers.arxiv_2112_10119

open Finset MeasureTheory Polynomial
open scoped Topology

/-! ### 1. Combinatorial Identities and Centered Differences of Polynomials -/

private lemma neg_one_pow_sub_eq {R : Type*} [Ring R] {r s : ℕ} (hs : s ≤ 2 * r) :
    (-1 : R) ^ (2 * r - s) = (-1 : R) ^ s := by
  have h1 : (-1 : R) ^ (2 * r - s) * (-1 : R) ^ s = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hs, pow_mul]; simp
  have h2 : (-1 : R) ^ s * (-1 : R) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  calc
    (-1 : R) ^ (2 * r - s) = (-1 : R) ^ (2 * r - s) * ((-1 : R) ^ s * (-1 : R) ^ s) := by
      rw [h2, mul_one]
    _ = ((-1 : R) ^ (2 * r - s) * (-1 : R) ^ s) * (-1 : R) ^ s := by rw [mul_assoc]
    _ = (-1 : R) ^ s := by rw [h1, one_mul]

private lemma sum_central_even_symm {R : Type*} [CommRing R] (r : ℕ) (f : ℤ → R)
    (hf : ∀ j : ℤ, f (-j) = f j) :
    ∑ s ∈ Finset.range (2 * r + 1),
        (-1 : R) ^ s * ((2 * r).choose s : R) * f ((s : ℤ) - (r : ℤ)) =
      (-1 : R) ^ r * ((2 * r).choose r : R) * f 0 +
        2 * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : R) ^ j * ((2 * r).choose j : R) * f ((j : ℤ) - (r : ℤ)) := by
  have hdisj : Disjoint (Finset.range (r + 1)) (Finset.Icc (r + 1) (2 * r)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  have hunion :
      Finset.range (2 * r + 1) = Finset.range (r + 1) ∪ Finset.Icc (r + 1) (2 * r) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ, sub_self]
  have hsymm :
      ∑ s ∈ Finset.range r,
          (-1 : R) ^ s * ((2 * r).choose s : R) * f ((s : ℤ) - (r : ℤ)) =
        ∑ j ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : R) ^ j * ((2 * r).choose j : R) * f ((j : ℤ) - (r : ℤ)) := by
    refine Finset.sum_bij (fun s _ ↦ 2 * r - s)
      (fun s hs ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hs; omega, by omega⟩)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂; omega)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        exact ⟨2 * r - j, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun s hs ↦ by
        have hs' := Finset.mem_range.mp hs
        rw [Nat.choose_symm (by omega), neg_one_pow_sub_eq (by omega)]
        have hsub : (((2 * r - s : ℕ) : ℤ) - (r : ℤ)) = -((s : ℤ) - (r : ℤ)) := by omega
        rw [hsub, hf])
  rw [hsymm]
  ring

/-- Auxiliary alternating binomial identity (Lemma 2.1). -/
theorem lema1 {r : ℕ} (hr : 1 ≤ r) :
    (-1 : ℚ) ^ r * ((2 * r).choose r : ℚ) +
      2 * ∑ j ∈ Finset.Icc (r + 1) (2 * r), (-1 : ℚ) ^ j * ((2 * r).choose j : ℚ) = 0 := by
  have hbin : ((-1 : ℚ) + 1) ^ (2 * r) = 0 := by rw [neg_add_cancel]; exact zero_pow (by omega)
  rw [add_pow] at hbin
  have hsum0 : ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℚ) ^ j * ((2 * r).choose j : ℚ) = 0 := by
    simpa [one_pow, mul_one] using hbin
  have hsym := sum_central_even_symm (R := ℚ) r (fun _ ↦ 1) (fun _ ↦ rfl)
  simp only [mul_one] at hsym
  linarith

/-- Real-valued version of `lema1`. -/
theorem lema1_real {r : ℕ} (hr : 1 ≤ r) :
    (-1 : ℝ) ^ r * ((2 * r).choose r : ℝ) +
      2 * ∑ j ∈ Finset.Icc (r + 1) (2 * r), (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) = 0 := by
  exact_mod_cast lema1 hr

private lemma centralEvenDiff_eq_fwdDiff (g : ℝ → ℝ) (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff g h r a =
      (fwdDiff (1 : ℝ))^[2 * r] (fun y : ℝ ↦ g (a + (y - (r : ℝ)) * h)) 0 := by
  rw [centralEvenDiff_apply, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_sub]
  rw [neg_one_pow_sub_eq hs']

/-- For a polynomial `P` of degree strictly below `2 * r`, `Δ^{2r} P(a) = 0`. -/
theorem centralEvenDiff_poly_of_degree_lt {P : ℝ[X]} {r : ℕ} (hP : P.natDegree < 2 * r)
    (h a : ℝ) : centralEvenDiff (fun x ↦ P.eval x) h r a = 0 := by
  rw [centralEvenDiff_eq_fwdDiff]
  let Q : ℝ[X] := P.comp (C a + (X - C (r : ℝ)) * C h)
  have h1 : (C a + (X - C (r : ℝ)) * C h).natDegree ≤ 1 := by compute_degree!
  have hQdeg : Q.natDegree < 2 * r :=
    (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left P.natDegree h1)).trans_lt hP
  have heq : (fun y : ℝ ↦ P.eval (a + (y - (r : ℝ)) * h)) = Q.eval := by
    ext y; simp [Q, eval_comp]
  rw [heq, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQdeg, Pi.zero_apply]

/-- For `1 ≤ r` and a polynomial `P` of degree `≤ 2 * r - 1`, `Δ^{2r} P(a) = 0`. -/
theorem centralEvenDiff_poly_of_degree_le {P : ℝ[X]} {r : ℕ} (hr : 1 ≤ r)
    (hP : P.natDegree ≤ 2 * r - 1) (h a : ℝ) :
    centralEvenDiff (fun x ↦ P.eval x) h r a = 0 :=
  centralEvenDiff_poly_of_degree_lt (by omega) h a

/-- For `d < 2 * r`, the centered `2r`-th difference of `x ↦ x ^ d` vanishes identically. -/
theorem centralEvenDiff_pow_eval_zero {r d : ℕ} (hd : d < 2 * r) (h a : ℝ) :
    centralEvenDiff (fun x ↦ x ^ d) h r a = 0 := by
  simpa using centralEvenDiff_poly_of_degree_lt (P := (X ^ d : ℝ[X])) (by simpa using hd) h a

/-- Centered `2r`-th difference of `x ↦ x ^ (2 * r)` equals `(2 * r)! * h ^ (2 * r)`. -/
theorem centralEvenDiff_pow_eq_factorial (r : ℕ) (h a : ℝ) :
    centralEvenDiff (fun x ↦ x ^ (2 * r)) h r a = ((2 * r).factorial : ℝ) * h ^ (2 * r) := by
  by_cases hh : h = 0
  · subst hh
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have hzero : centralEvenDiff (fun x ↦ x ^ (2 * r)) 0 r a =
          a ^ (2 * r) * centralEvenDiff (fun _ ↦ (1 : ℝ)) 0 r a := by
        simp only [centralEvenDiff_apply, mul_zero, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : centralEvenDiff (fun _ ↦ (1 : ℝ)) 0 r a = 0 := by
        simpa using centralEvenDiff_poly_of_degree_lt (P := (1 : ℝ[X])) (by simp; omega) 0 a
      rw [hzero, h1, mul_zero, zero_pow (by omega), mul_zero]
  · rw [centralEvenDiff_eq_fwdDiff]
    let L : ℝ[X] := C h * X + C (a - (r : ℝ) * h)
    let Q : ℝ[X] := L ^ (2 * r)
    have heq : (fun y : ℝ ↦ (a + (y - (r : ℝ)) * h) ^ (2 * r)) = Q.eval := by
      ext y; simp only [Q, L, eval_pow, eval_add, eval_mul, eval_C, eval_X]; ring
    have hLdeg : L.natDegree = 1 :=
      (natDegree_add_eq_left_of_natDegree_lt
        ((natDegree_C _).trans_lt ((natDegree_C_mul_X _ hh).symm ▸ zero_lt_one))).trans
        (natDegree_C_mul_X _ hh)
    have hLlc : L.leadingCoeff = h := by rw [leadingCoeff, hLdeg]; simp [L]
    have hfd := congr_fun (Polynomial.fwdDiff_iter_degree_eq_factorial Q) 0
    rw [natDegree_pow, hLdeg, mul_one, leadingCoeff_pow, hLlc] at hfd
    rw [heq]
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hfd

/-- Even-power alternating binomial sum identity (Corollary 2.2). -/
theorem cor2 {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ∑ j ∈ Finset.Icc (r + 1) (2 * r),
        (-1 : ℚ) ^ j * ((2 * r).choose j : ℚ) * ((j : ℚ) - (r : ℚ)) ^ (2 * k) =
      if k < r then 0 else (((2 * r).factorial : ℚ) / 2) := by
  have hshift :
      (fwdDiff (1 : ℚ))^[2 * r] (fun y : ℚ ↦ y ^ (2 * k)) (-(r : ℚ)) =
        ∑ s ∈ Finset.range (2 * r + 1),
          (-1 : ℚ) ^ s * ((2 * r).choose s : ℚ) * ((s : ℚ) - (r : ℚ)) ^ (2 * k) := by
    rw [fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [neg_one_pow_sub_eq hs', sub_eq_neg_add]
  have hsym := sum_central_even_symm (R := ℚ) r (fun j : ℤ ↦ (j : ℚ) ^ (2 * k)) (fun j ↦ by
    simp only [Int.cast_neg, pow_mul, neg_sq])
  simp only [Int.cast_zero, zero_pow (by omega : 2 * k ≠ 0), mul_zero, zero_add,
    Int.cast_sub, Int.cast_natCast] at hsym
  have hcomb :
      2 * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
          (-1 : ℚ) ^ j * ((2 * r).choose j : ℚ) * ((j : ℚ) - (r : ℚ)) ^ (2 * k) =
        (fwdDiff (1 : ℚ))^[2 * r] (fun y : ℚ ↦ y ^ (2 * k)) (-(r : ℚ)) :=
    hsym.symm.trans hshift.symm
  split_ifs with hlt
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega), Pi.zero_apply] at hcomb; linarith
  · have hkr' : k = r := by omega
    subst hkr'
    have hfd := congr_fun (fwdDiff_iter_eq_factorial (R := ℚ) (n := 2 * k)) (-(k : ℚ))
    rw [hfd] at hcomb
    change 2 * _ = ((2 * k).factorial : ℚ) at hcomb
    linarith

/-- Real-valued version of `cor2`. -/
theorem cor2_real {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    ∑ j ∈ Finset.Icc (r + 1) (2 * r),
        (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k) =
      if k < r then 0 else (((2 * r).factorial : ℝ) / 2) := by
  have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) (cor2 hk hkr)
  push_cast at hq
  split_ifs at hq ⊢ <;> simpa using hq

/-! ### 2. Linear System `M_m a_m = b_m` and Explicit `m = 5` Verification -/

/-- Upper entries of `cellAvgMatEntry` vanish (Eq. (17)). -/
theorem cellAvgMatEntry_of_lt {i j : ℕ} (hij : i < j) : cellAvgMatEntry i j = 0 := by
  rw [cellAvgMatEntry_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hij))]

/-- Diagonal entries of `cellAvgMatEntry` for `r ≥ 1` equal `1`. -/
theorem cellAvgMatEntry_self {r : ℕ} (hr : 1 ≤ r) : cellAvgMatEntry r r = 1 := by
  rw [cellAvgMatEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    Nat.sub_self, zero_add, Finset.sum_range_one]
  simp only [mul_zero, zero_add, Nat.sub_zero, pow_zero, Nat.factorial_one, one_mul]
  rw [cor2 hr le_rfl, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl r))]
  have hfact : ((2 * r).factorial : ℚ) ≠ 0 := by positivity
  field_simp; norm_num

/-- `cellAvgMatrix m` is lower triangular. -/
theorem cellAvgMatrix_isLowerTriangular (m : ℕ) : (cellAvgMatrix m).IsLowerTriangular := by
  intro i j hij
  rw [cellAvgMatrix_apply]
  exact cellAvgMatEntry_of_lt (Nat.add_lt_add_right hij 1)

/-- Diagonal entries of `cellAvgMatrix m` equal `1`. -/
theorem cellAvgMatrix_diag (m : ℕ) (i : Fin m) : cellAvgMatrix m i i = 1 := by
  rw [cellAvgMatrix_apply]; exact cellAvgMatEntry_self (by omega)

/-- `det (cellAvgMatrix m) = 1`. -/
theorem cellAvgMatrix_det_eq_one (m : ℕ) : (cellAvgMatrix m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (cellAvgMatrix_isLowerTriangular m)]
  exact Finset.prod_eq_one fun i _ ↦ cellAvgMatrix_diag m i

/-- `fun i ↦ cellAvgCoeff (i.1 + 1)` solves `cellAvgMatrix m *ᵥ a = cellAvgRhsVec m`. -/
theorem cellAvgMatrix_mulVec_cellAvgCoeff (m : ℕ) :
    Matrix.mulVec (cellAvgMatrix m) (fun i : Fin m ↦ cellAvgCoeff (i.1 + 1)) =
      cellAvgRhsVec m := by
  ext i
  rw [Matrix.mulVec_apply, dotProduct, cellAvgRhsVec_apply]
  simp only [Matrix.row_apply]
  have hsplit :
      ∑ j : Fin m, cellAvgMatrix m i j * cellAvgCoeff (j.1 + 1) =
        (∑ j ∈ (Finset.univ : Finset (Fin m)).filter (· < i),
            cellAvgMatrix m i j * cellAvgCoeff (j.1 + 1)) +
          cellAvgCoeff (i.1 + 1) := by
    have hsub :
        ∑ j : Fin m, cellAvgMatrix m i j * cellAvgCoeff (j.1 + 1) =
          ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (· ≤ i),
            cellAvgMatrix m i j * cellAvgCoeff (j.1 + 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      rw [cellAvgMatrix_isLowerTriangular m hj, zero_mul]
    have hpart :
        (Finset.univ : Finset (Fin m)).filter (· ≤ i) =
          insert i ((Finset.univ : Finset (Fin m)).filter (· < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; omega
    rw [hsub, hpart, Finset.sum_insert (by simp), cellAvgMatrix_diag, one_mul, add_comm]
  have hbij :
      (∑ j ∈ (Finset.univ : Finset (Fin m)).filter (· < i),
          cellAvgMatrix m i j * cellAvgCoeff (j.1 + 1)) =
        ∑ r ∈ Finset.Icc 1 i.1, cellAvgMatEntry (i.1 + 1) r * cellAvgCoeff r := by
    refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j hj ↦ by
        have := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j₁ _ j₂ _ heq ↦ Fin.ext (by omega))
      (fun r hr ↦ by
        have hr' := Finset.mem_Icc.mp hr
        refine ⟨⟨r - 1, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega)
      (fun j _ ↦ by rw [cellAvgMatrix_apply])
  rw [hsplit, hbij, cellAvgCoeff_succ]
  ring

/-- The Taylor linear system `cellAvgMatrix m *ᵥ a = cellAvgRhsVec m` has a unique solution
(Proposition 2.3, Eq. (15)). -/
theorem existsUnique_cellAvgMatrix_mulVec (m : ℕ) :
    ∃! a : Fin m → ℚ, Matrix.mulVec (cellAvgMatrix m) a = cellAvgRhsVec m := by
  refine ⟨fun i ↦ cellAvgCoeff (i.1 + 1), cellAvgMatrix_mulVec_cellAvgCoeff m, ?_⟩
  intro a ha
  have hdet : (cellAvgMatrix m).det ≠ 0 := by rw [cellAvgMatrix_det_eq_one]; exact one_ne_zero
  have hsub : Matrix.mulVec (cellAvgMatrix m) (a - fun i ↦ cellAvgCoeff (i.1 + 1)) = 0 := by
    rw [Matrix.mulVec_sub, ha, cellAvgMatrix_mulVec_cellAvgCoeff, sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet hsub)

/-- Explicit verification of `cellAvgMatrix 5` (Example 2.1, Eq. (18)). -/
theorem cellAvgMatrix_five_eq :
    cellAvgMatrix 5 = Matrix.of
      ![![1, 0, 0, 0, 0],
        ![1 / 8, 1, 0, 0, 0],
        ![13 / 1920, 5 / 24, 1, 0, 0],
        ![41 / 193536, 23 / 1152, 7 / 24, 1, 0],
        ![671 / 154828800, 227 / 193536, 77 / 1920, 3 / 8, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [cellAvgMatrix_apply, cellAvgMatEntry_def,
    Matrix.of_apply] <;>
    norm_num [Finset.sum_Icc_succ_top, Finset.sum_range_succ, Nat.factorial, Nat.choose]

/-- Explicit verification of `cellAvgRhsVec 5` (Example 2.1, Eq. (19)). -/
theorem cellAvgRhsVec_five_eq :
    cellAvgRhsVec 5 =
      ![-(1 / 24), -(1 / 1920), -(1 / 322560), -(1 / 92897280), -(1 / 40874803200)] := by
  ext i
  fin_cases i <;> simp only [cellAvgRhsVec_apply, cellAvgRhs_apply] <;> norm_num [Nat.factorial]

/-- Explicit verification of the first five reconstruction coefficients `a_1, ..., a_5`. -/
theorem cellAvgCoeff_one_to_five :
    cellAvgCoeff 1 = -1 / 24 ∧
    cellAvgCoeff 2 = 3 / 640 ∧
    cellAvgCoeff 3 = -5 / 7168 ∧
    cellAvgCoeff 4 = 35 / 294912 ∧
    cellAvgCoeff 5 = -63 / 2883584 := by
  have hm := cellAvgMatrix_five_eq
  have hb := cellAvgRhsVec_five_eq
  have me (i j : ℕ) (hi : i < 5) (hj : j < 5) :
      cellAvgMatEntry (i + 1) (j + 1) = (cellAvgMatrix 5) ⟨i, hi⟩ ⟨j, hj⟩ :=
    (cellAvgMatrix_apply 5 ⟨i, hi⟩ ⟨j, hj⟩).symm
  have bv (i : ℕ) (hi : i < 5) : cellAvgRhs (i + 1) = (cellAvgRhsVec 5) ⟨i, hi⟩ :=
    (cellAvgRhsVec_apply 5 ⟨i, hi⟩).symm
  have ha1 : cellAvgCoeff 1 = -1 / 24 := by
    rw [cellAvgCoeff_succ 0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero,
      bv 0 (by omega), hb]; norm_num
  have ha2 : cellAvgCoeff 2 = 3 / 640 := by
    rw [cellAvgCoeff_succ 1, Finset.Icc_self, Finset.sum_singleton, bv 1 (by omega),
      me 1 0 (by omega) (by omega), hm, hb, ha1]; norm_num
  have ha3 : cellAvgCoeff 3 = -5 / 7168 := by
    rw [cellAvgCoeff_succ 2, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), bv 2 (by omega), me 2 0 (by omega) (by omega),
      me 2 1 (by omega) (by omega), hm, hb, ha1, ha2]; norm_num
  have ha4 : cellAvgCoeff 4 = 35 / 294912 := by
    rw [cellAvgCoeff_succ 3, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), bv 3 (by omega),
      me 3 0 (by omega) (by omega), me 3 1 (by omega) (by omega),
      me 3 2 (by omega) (by omega), hm, hb, ha1, ha2, ha3]; norm_num
  have ha5 : cellAvgCoeff 5 = -63 / 2883584 := by
    rw [cellAvgCoeff_succ 4, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      bv 4 (by omega), me 4 0 (by omega) (by omega), me 4 1 (by omega) (by omega),
      me 4 2 (by omega) (by omega), me 4 3 (by omega) (by omega),
      hm, hb, ha1, ha2, ha3, ha4]; norm_num
  exact ⟨ha1, ha2, ha3, ha4, ha5⟩

/-! ### 3. Polynomial Reproduction, System Equivalence, and Cell-Average Taylor Expansions -/

private lemma centralEvenDiff_finsetSum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (h : ℝ) (r : ℕ) (a : ℝ) :
    centralEvenDiff (fun x ↦ ∑ i ∈ s, g i x) h r a = ∑ i ∈ s, centralEvenDiff (g i) h r a := by
  simp only [centralEvenDiff_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma cellAverage_odd_eq_neg {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x)
    {h : ℝ} (hh : h ≠ 0) (y : ℝ) : BSpline.cellAverage g h (-y) = -BSpline.cellAverage g h y := by
  rw [BSpline.cellAverage_eq_integral_unit _ hh, BSpline.cellAverage_eq_integral_unit _ hh]
  have hneg := intervalIntegral.integral_comp_neg (fun s ↦ g (y - h * s))
    (a := (-1 / 2 : ℝ)) (b := 1 / 2)
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, show -(-1 / 2 : ℝ) = 1 / 2 by ring] at hneg
  have heq : (fun s : ℝ ↦ g (-y - h * s)) = fun s ↦ -g (y - h * (-s)) := by
    ext s; rw [show -y - h * s = -(y - h * (-s)) by ring, hg]
  rw [heq, intervalIntegral.integral_neg, hneg]

private lemma centralEvenDiff_eq_zero_of_odd {g : ℝ → ℝ} (hg : ∀ x, g (-x) = -g x)
    (h : ℝ) (r : ℕ) : centralEvenDiff g h r 0 = 0 := by
  rw [centralEvenDiff_eq_Icc]
  have hneg :
      ∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
            g (0 + (j : ℝ) * h) =
        -(∑ j ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
          (-1 : ℝ) ^ ((r : ℤ) + j) * ((2 * r).choose (j + (r : ℤ)).toNat : ℝ) *
            g (0 + (j : ℝ) * h)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ -j)
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ heq ↦ by omega)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj; exact ⟨-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        have hle : (j + (r : ℤ)).toNat ≤ 2 * r := by omega
        have hsub : (-j + (r : ℤ)).toNat = 2 * r - (j + (r : ℤ)).toNat := by omega
        have hp1 : (-1 : ℝ) ^ ((r : ℤ) + (-j)) = (-1 : ℝ) ^ (2 * r - (j + (r : ℤ)).toNat) := by
          rw [show (r : ℤ) + -j = ((2 * r - (j + (r : ℤ)).toNat : ℕ) : ℤ) by omega, zpow_natCast]
        have hp2 : (-1 : ℝ) ^ ((r : ℤ) + j) = (-1 : ℝ) ^ (j + (r : ℤ)).toNat := by
          rw [show (r : ℤ) + j = (((j + (r : ℤ)).toNat : ℕ) : ℤ) by omega, zpow_natCast]
        rw [hsub, Nat.choose_symm hle, hp1, hp2, neg_one_pow_sub_eq hle]
        simp only [zero_add, Int.cast_neg]
        rw [show -(j : ℝ) * h = -((j : ℝ) * h) by ring, hg]; ring)
  linarith

private lemma centralEvenDiff_pow_even_zero (r k : ℕ) (hk : 1 ≤ k) (h : ℝ) :
    centralEvenDiff (fun y ↦ y ^ (2 * k)) h r 0 =
      2 * h ^ (2 * k) * ∑ j ∈ Finset.Icc (r + 1) (2 * r),
        (-1 : ℝ) ^ j * ((2 * r).choose j : ℝ) * ((j : ℝ) - (r : ℝ)) ^ (2 * k) := by
  rw [centralEvenDiff_apply]
  have hsym := sum_central_even_symm (R := ℝ) r (fun j : ℤ ↦ ((j : ℝ) * h) ^ (2 * k))
    (fun j ↦ by simp only [Int.cast_neg, neg_mul, pow_mul, neg_sq])
  simp only [zero_add, Int.cast_sub, Int.cast_natCast, Int.cast_zero, zero_mul,
    zero_pow (by omega : 2 * k ≠ 0), mul_zero] at hsym ⊢
  rw [hsym, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]; ring

private lemma cellAverage_pow_two_mul_unit (i : ℕ) (y : ℝ) :
    BSpline.cellAverage (fun x ↦ x ^ (2 * i)) 1 y =
      ∑ t ∈ Finset.range (i + 1),
        ((2 * i).factorial : ℝ) /
          (((2 * t + 1).factorial : ℝ) * ((2 * (i - t)).factorial : ℝ) * (2 : ℝ) ^ (2 * t)) *
          y ^ (2 * (i - t)) := by
  have hev := BSpline.eval_cellAveragePoly (X ^ (2 * i)) one_ne_zero y
  simp only [eval_pow, eval_X] at hev
  rw [← hev, BSpline.cellAveragePoly_def]
  have hsupp : (X ^ (2 * i) : ℝ[X]).support = {2 * i} := by ext k; simp
  rw [hsupp, Finset.sum_singleton, eval_mul, eval_C, coeff_X_pow_self, one_mul, eval_finsetSum]
  have hsum : ∀ k ∈ Finset.range (2 * i + 1),
      (if Even (2 * i - k) then
        (C (((((2 * i + 1).choose k : ℕ) : ℝ) / (((2 * i : ℕ) : ℝ) + 1)) *
            (1 / 2 : ℝ) ^ (2 * i - k)) * X ^ k)
      else 0).eval y =
        if Even k then
          ((2 * i).factorial : ℝ) /
            (((2 * i + 1 - k).factorial : ℝ) * (k.factorial : ℝ) *
              (2 : ℝ) ^ (2 * i - k)) * y ^ k
        else 0 := by
    intro k hk
    have hki : k ≤ 2 * i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h1 : Even (2 * i - k) <;> by_cases h2 : Even k
    · simp only [h1, h2, ↓reduceIte, eval_mul, eval_C, eval_pow, eval_X]
      have hchR : ((2 * i + 1).choose k : ℝ) *
          ((k.factorial : ℝ) * ((2 * i + 1 - k).factorial : ℝ)) =
          (((2 * i : ℕ) : ℝ) + 1) * ((2 * i).factorial : ℝ) := by
        exact_mod_cast (by
          rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega), Nat.factorial_succ])
      have : (((2 * i : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      have : ((2 * i + 1 - k).factorial : ℝ) ≠ 0 := by positivity
      have : (2 : ℝ) ^ (2 * i - k) ≠ 0 := by positivity
      rw [div_pow, one_pow]
      field_simp
      linear_combination y ^ k * hchR
    · exfalso; simp only [Nat.even_iff] at h1 h2; omega
    · exfalso; simp only [Nat.even_iff] at h1 h2; omega
    · simp only [h1, h2, ↓reduceIte, eval_zero]
  rw [Finset.sum_congr rfl hsum]
  have hbij :
      (∑ t ∈ Finset.range (i + 1),
          ((2 * i).factorial : ℝ) /
            (((2 * t + 1).factorial : ℝ) * ((2 * (i - t)).factorial : ℝ) * (2 : ℝ) ^ (2 * t)) *
            y ^ (2 * (i - t))) =
        ∑ k ∈ (Finset.range (2 * i + 1)).filter Even,
          ((2 * i).factorial : ℝ) /
            (((2 * i + 1 - k).factorial : ℝ) * (k.factorial : ℝ) *
              (2 : ℝ) ^ (2 * i - k)) * y ^ k := by
    refine Finset.sum_bij (fun t _ ↦ 2 * (i - t))
      (fun t ht ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega), ⟨i - t, by omega⟩⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have := Finset.mem_range.mp ht₁; have := Finset.mem_range.mp ht₂; omega)
      (fun k hk ↦ by
        obtain ⟨hk1, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_range] at hk1
        exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun t ht ↦ by
        have := Finset.mem_range.mp ht
        rw [show 2 * i + 1 - 2 * (i - t) = 2 * t + 1 by omega,
          show 2 * i - 2 * (i - t) = 2 * t by omega])
  rw [hbij, Finset.sum_filter]

private lemma cellAvgApprox_pow_two_mul_unit_zero (m i : ℕ) :
    cellAvgApprox (fun x ↦ x ^ (2 * i)) 1 m 0 =
      ((2 * i).factorial : ℝ) *
        (-(cellAvgRhs i : ℝ) +
          ∑ r ∈ Finset.Icc 1 m, (cellAvgCoeff r : ℝ) * (cellAvgMatEntry i r : ℝ)) := by
  rw [cellAvgApprox_apply, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ m + 1),
    show BSpline.cellAverage (fun x ↦ x ^ (2 * i)) 1 = _ from
      funext (cellAverage_pow_two_mul_unit i),
    cellAvgCoeff_zero, Rat.cast_one, one_mul, centralEvenDiff_zero_order]
  have hr0 :
      (∑ t ∈ Finset.range (i + 1),
          ((2 * i).factorial : ℝ) /
            (((2 * t + 1).factorial : ℝ) * ((2 * (i - t)).factorial : ℝ) * (2 : ℝ) ^ (2 * t)) *
            (0 : ℝ) ^ (2 * (i - t))) = ((2 * i).factorial : ℝ) * (-(cellAvgRhs i : ℝ)) := by
    rw [Finset.sum_eq_single i]
    · simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        cellAvgRhs_apply]; push_cast; ring
    · intro t ht hti
      rw [zero_pow (by have := Finset.mem_range.mp ht; omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) h
  have hrpos :
      ∀ r ∈ Finset.Ico 1 (m + 1),
        centralEvenDiff (fun y ↦ ∑ t ∈ Finset.range (i + 1),
            ((2 * i).factorial : ℝ) /
              (((2 * t + 1).factorial : ℝ) * ((2 * (i - t)).factorial : ℝ) *
                (2 : ℝ) ^ (2 * t)) * y ^ (2 * (i - t))) 1 r 0 =
          ((2 * i).factorial : ℝ) * (cellAvgMatEntry i r : ℝ) := by
    intro r hr
    rw [centralEvenDiff_finsetSum]
    simp_rw [centralEvenDiff_smul]
    by_cases hri : r ≤ i
    · rw [cellAvgMatEntry_def, ite_eq_left_iff.mpr (fun h ↦ absurd hri h)]
      push_cast; rw [Finset.mul_sum]
      have hsplit : Finset.range (i + 1) =
          Finset.range (i - r + 1) ∪ Finset.Ico (i - r + 1) (i + 1) := by
        ext t; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (i - r + 1)) (Finset.Ico (i - r + 1) (i + 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have htail : ∑ t ∈ Finset.Ico (i - r + 1) (i + 1),
          ((2 * i).factorial : ℝ) /
            (((2 * t + 1).factorial : ℝ) * ((2 * (i - t)).factorial : ℝ) *
              (2 : ℝ) ^ (2 * t)) * centralEvenDiff (fun y ↦ y ^ (2 * (i - t))) 1 r 0 = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [centralEvenDiff_pow_eval_zero (by have := Finset.mem_Ico.mp ht; omega), mul_zero]
      rw [hsplit, Finset.sum_union hdisj, htail, add_zero]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [centralEvenDiff_pow_even_zero r (i - t) (by omega) 1, one_pow, mul_one]; ring
    · rw [cellAvgMatEntry_of_lt (not_le.mp hri), Rat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun t ht ↦ by
        rw [centralEvenDiff_pow_eval_zero (by have := Finset.mem_range.mp ht; omega), mul_zero]
  have hico : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hr0, hico]
  have hsumr :
      (∑ r ∈ Finset.Icc 1 m, (cellAvgCoeff r : ℝ) *
          centralEvenDiff (fun y ↦ ∑ t ∈ Finset.range (i + 1),
            ((2 * i).factorial : ℝ) /
              (((2 * t + 1).factorial : ℝ) * ((2 * (i - t)).factorial : ℝ) *
                (2 : ℝ) ^ (2 * t)) * y ^ (2 * (i - t))) 1 r 0) =
        ((2 * i).factorial : ℝ) *
          ∑ r ∈ Finset.Icc 1 m, (cellAvgCoeff r : ℝ) * (cellAvgMatEntry i r : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hrpos r (hico ▸ hr)]; ring
  rw [hsumr]; ring

private lemma cellAvgApprox_pow_le_zero (m d : ℕ) (hd : d ≤ 2 * m + 1) :
    cellAvgApprox (fun x ↦ x ^ d) 1 m 0 = if d = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [pow_zero, ite_true]
    rw [cellAvgApprox_apply, Finset.sum_range_succ', cellAvgCoeff_zero, Rat.cast_one, one_mul,
      centralEvenDiff_zero_order]
    have hconst : BSpline.cellAverage (fun _ : ℝ ↦ 1) 1 = fun _ ↦ (1 : ℝ) := by
      ext y; rw [BSpline.cellAverage_apply]; norm_num
    rw [hconst, Finset.sum_eq_zero (fun r _ ↦ by
      have h0 : centralEvenDiff (fun _ : ℝ ↦ (1 : ℝ)) 1 (r + 1) 0 = 0 := by
        simpa using centralEvenDiff_poly_of_degree_lt (P := (1 : ℝ[X])) (by simp) 1 0
      rw [h0, mul_zero]), zero_add]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdpos.ne')]
    rcases Nat.even_or_odd d with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [show i + i = 2 * i by ring,
        cellAvgApprox_pow_two_mul_unit_zero]
      have hq : -(cellAvgRhs i) +
          ∑ r ∈ Finset.Icc 1 m, cellAvgCoeff r * cellAvgMatEntry i r = 0 := by
        have hsum_eq : ∑ r ∈ Finset.Icc 1 m, cellAvgCoeff r * cellAvgMatEntry i r =
            ∑ r ∈ Finset.Icc 1 i, cellAvgCoeff r * cellAvgMatEntry i r := by
          symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr1 hr2 ↦ ?_
          simp only [Finset.mem_Icc, not_and, not_le] at hr1 hr2
          rw [cellAvgMatEntry_of_lt (hr2 hr1.1), mul_zero]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsum_eq, hIcc, Finset.sum_insert (by simp), cellAvgMatEntry_self (by omega), mul_one,
          cellAvgCoeff_succ k]
        rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]; ring
      have hcast := congrArg (fun q : ℚ ↦ (q : ℝ)) hq
      push_cast at hcast; rw [hcast, mul_zero]
    · refine (cellAvgApprox_apply _ _ _ _).trans (Finset.sum_eq_zero fun r _ ↦ ?_)
      have hcell_odd : ∀ x : ℝ, BSpline.cellAverage (fun t : ℝ ↦ t ^ (2 * i + 1)) 1 (-x) =
          -BSpline.cellAverage (fun t : ℝ ↦ t ^ (2 * i + 1)) 1 x :=
        fun x ↦ cellAverage_odd_eq_neg (fun t ↦ Odd.neg_pow ⟨i, rfl⟩ t) one_ne_zero x
      rw [centralEvenDiff_eq_zero_of_odd hcell_odd 1 r, mul_zero]

/-- Evaluation of `cellAvgApprox` at `0` on `x ^ (2 * m + 2)` with step `h = 1`. -/
theorem cellAvgApprox_pow_two_succ_unit_zero (m : ℕ) :
    cellAvgApprox (fun x ↦ x ^ (2 * m + 2)) 1 m 0 =
      -(((2 * m + 2).factorial : ℝ) * (cellAvgCoeff (m + 1) : ℝ)) := by
  have h := cellAvgApprox_pow_two_mul_unit_zero m (m + 1)
  rw [show 2 * (m + 1) = 2 * m + 2 by ring] at h
  rw [h, cellAvgCoeff_succ m]; push_cast
  rw [Finset.sum_congr rfl fun r _ ↦ mul_comm _ _]; ring

private lemma cellAvgApprox_rescale_poly (m : ℕ) {h : ℝ} (hh : h ≠ 0) (P : ℝ[X]) (a : ℝ) :
    cellAvgApprox (fun x ↦ P.eval x) h m a =
      cellAvgApprox (fun t ↦ (P.comp (C a + C h * X)).eval t) 1 m 0 := by
  simp only [cellAvgApprox_apply, centralEvenDiff_eq_Icc]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  rw [BSpline.cellAverage_eq_integral_unit _ hh, BSpline.cellAverage_eq_integral_unit _ one_ne_zero]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, zero_add, mul_one]; congr 1; ring

/-- `cellAvgApprox` reproduces all polynomials of degree `≤ 2 * m + 1` (Corollary 2.5).
Valid for all `m : ℕ` (including `m = 0`). -/
theorem cellAvgApprox_poly_eq (m : ℕ) {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * m + 1) (a : ℝ) :
    cellAvgApprox (fun x ↦ P.eval x) h m a = P.eval a := by
  rw [cellAvgApprox_rescale_poly m hh P a]
  let Q : ℝ[X] := P.comp (C a + C h * X)
  have h1 : (C a + C h * X).natDegree ≤ 1 := by compute_degree!
  have hQdeg : Q.natDegree ≤ 2 * m + 1 :=
    (natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left P.natDegree h1)).trans hP
  have hQeval : Q.eval = fun t : ℝ ↦ ∑ d ∈ Finset.range (2 * m + 2), Q.coeff d * t ^ d := by
    ext t; exact Q.eval_eq_sum_range' (Nat.lt_succ_of_le hQdeg) t
  have hcell_sum :
      BSpline.cellAverage Q.eval 1 =
        fun y ↦ ∑ d ∈ Finset.range (2 * m + 2),
          Q.coeff d * BSpline.cellAverage (fun t : ℝ ↦ t ^ d) 1 y := by
    ext y
    conv_lhs => rw [BSpline.cellAverage_apply, hQeval, inv_one, one_mul]
    rw [intervalIntegral.integral_finsetSum (fun d _ ↦
        ((continuous_pow d).const_mul _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, BSpline.cellAverage_apply, inv_one, one_mul]
  rw [cellAvgApprox_apply, hcell_sum]
  have hlin :
      (∑ r ∈ Finset.range (m + 1), (cellAvgCoeff r : ℝ) *
          centralEvenDiff (fun y ↦ ∑ d ∈ Finset.range (2 * m + 2),
            Q.coeff d * BSpline.cellAverage (fun t : ℝ ↦ t ^ d) 1 y) 1 r 0) =
        ∑ d ∈ Finset.range (2 * m + 2), Q.coeff d * cellAvgApprox (fun t : ℝ ↦ t ^ d) 1 m 0 := by
    calc
      (∑ r ∈ Finset.range (m + 1), (cellAvgCoeff r : ℝ) *
          centralEvenDiff (fun y ↦ ∑ d ∈ Finset.range (2 * m + 2),
            Q.coeff d * BSpline.cellAverage (fun t : ℝ ↦ t ^ d) 1 y) 1 r 0)
        = ∑ r ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (2 * m + 2),
            Q.coeff d * ((cellAvgCoeff r : ℝ) *
              centralEvenDiff (BSpline.cellAverage (fun t : ℝ ↦ t ^ d) 1) 1 r 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [centralEvenDiff_finsetSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ by rw [centralEvenDiff_smul]; ring
      _ = ∑ d ∈ Finset.range (2 * m + 2), Q.coeff d * cellAvgApprox (fun t : ℝ ↦ t ^ d) 1 m 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [cellAvgApprox_apply, Finset.mul_sum]
  rw [hlin, Finset.sum_eq_single 0]
  · rw [cellAvgApprox_pow_le_zero m 0 (by omega)]; simp [Q, coeff_zero_eq_eval_zero]
  · intro d hd hd0
    rw [cellAvgApprox_pow_le_zero m d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h

/-- Equivalence between `cellAvgApprox` and the unique polynomial interpolant matching
local cell averages (Proposition 2.6). -/
theorem cellAvgApprox_eq_of_cellAverage_eq (m : ℕ) {h : ℝ} (hh : h ≠ 0) {g : ℝ[X]}
    (hg : g.natDegree ≤ 2 * m + 1) (f : ℝ → ℝ) (a : ℝ)
    (heq : ∀ j ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      BSpline.cellAverage (fun x ↦ g.eval x) h (a + (j : ℝ) * h) =
        BSpline.cellAverage f h (a + (j : ℝ) * h)) :
    cellAvgApprox f h m a = g.eval a := by
  have hdiff : ∀ r ∈ Finset.range (m + 1),
      centralEvenDiff (BSpline.cellAverage f h) h r a =
        centralEvenDiff (BSpline.cellAverage (fun x ↦ g.eval x) h) h r a := by
    intro r hr
    have hrm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [centralEvenDiff_eq_Icc]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hj
      rw [heq j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  calc
    cellAvgApprox f h m a = ∑ r ∈ Finset.range (m + 1),
        (cellAvgCoeff r : ℝ) * centralEvenDiff (BSpline.cellAverage f h) h r a :=
      cellAvgApprox_apply f h m a
    _ = cellAvgApprox (fun x ↦ g.eval x) h m a := by
      rw [cellAvgApprox_apply]; exact Finset.sum_congr rfl fun r hr ↦ by rw [hdiff r hr]
    _ = g.eval a := cellAvgApprox_poly_eq m hh hg a

end Papers.arxiv_2112_10119
