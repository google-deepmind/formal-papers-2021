module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muriel, M. C. Nucci, "Generalized
   symmetries, first integrals, and exact solutions of chains of differential equations",
   arXiv:2104.04800 (v2), https://arxiv.org/abs/2104.04800, DOI:
   https://doi.org/10.46298/ocnmp.7360. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_04800.AuxiliaryPolynomials
public import Papers.arxiv_2104_04800.FirstIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.ContDiffZPow

/-!
# Complete Integrability via Jacobi Last Multipliers and General Solution

Formalizes Section 4 (Eqs. (31)–(41) and Theorem 3) of
C. Muriel and M. C. Nucci, *Generalized symmetries, first integrals, and exact solutions of chains
of differential equations* (`arXiv:2104.04800v2`):

- Linear system `\mathcal{N}_{n-1} v = (0, ..., (-1)^n P_0)^T` (Eq. (31)) and
  Cramer extractions (`polyS_mul_chainPoly_pred`, `unsignedPolyS_mul_chainPoly_pred`,
  `polyS_mul_chainPoly_one`).
- Auxiliary Bernoulli ODE (Eq. (35)), Jacobi last multiplier reduction (Eq. (36)),
  integrating factor `μ`, and quadrature `H` (Eq. (37)).
- Remaining integral `I_{(n;1)}` (`completeFirstIntegral1`, Eq. (38)), constancy, and full Jacobian
  rank `n` (`det_completeSubJacobianM`, `linearIndependent_completeFullJacobianM`, `_int` forms).
- **Theorem 3** (Eqs. (39)–(41)): direct real, natural, and Riccati solutions;
  representations via `S_{n-1}` and `T_{n-1}`; and witnesses (`theorem3_witness`).
-/

public section

namespace Papers.arxiv_2104_04800

open Finset Matrix Real

private lemma rpow_int_eq (x : ℝ) (m : ℤ) : x ^ (m : ℝ) = x ^ m := Real.rpow_intCast x m
private lemma rpow_neg_int_eq (x : ℝ) (m : ℤ) : x ^ (-(m : ℝ)) = x ^ (-m) := by
  rw [← Int.cast_neg, Real.rpow_intCast]
private lemma rpow_neg_int_sub_one (x : ℝ) (m : ℤ) : x ^ (-(m : ℝ) - 1) = x ^ (-m - 1) := by
  rw [show -(m : ℝ) - 1 = ((-m - 1 : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast]

/-! ### Linear System `\mathcal{N}_{n-1}` and Cramer Extractions (Equation (31)) -/

private lemma polyS_one (c : ℕ → ℝ) (t : ℝ) : polyS 1 c t = 1 := by
  simp only [polyS_def, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    show Icc 2 1 = ∅ by decide, sum_empty, add_zero, mul_one]
  have h1 := sigmaSign_succ 1; rw [sigmaSign_two] at h1; norm_num at h1; exact h1.symm

private lemma symPolyH_of_firstIntegral (k m : ℝ) {n : ℕ} (c : ℕ → ℝ) {p : JetPoint}
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k m n r p = c r) :
    ∀ r ∈ Icc 2 n, symPolyH k m n r p = c r * chainPoly k m (n - 1) p := fun r hr ↦ by
  have h := hlevel r hr
  rw [firstIntegral_def, ratioFirstIntegral_def,
    symPolyH_one k m n p] at h; exact (div_eq_iff hPn1).mp h

private lemma coeffMatrixN_apply (n : ℕ) (t : ℝ) (c : ℕ → ℝ) (r s : Fin (n - 1)) :
    coeffMatrixN n t c r s =
      if s.1 = 0 then t ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ) - c (r.1 + 2)
      else if r.1 + 1 < s.1 then 0
      else (-1 : ℝ) ^ s.1 * (t ^ (r.1 + 1 - s.1) / (((r.1 + 1 - s.1).factorial : ℕ) : ℝ)) := rfl

private lemma coeffMatrixN_mulVec_chainPoly_of_symPolyH (k m : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (c : ℕ → ℝ) {p : JetPoint}
    (hH : ∀ r ∈ Icc 2 n, symPolyH k m n r p = c r * chainPoly k m (n - 1) p) :
    (coeffMatrixN n (jetT p) c).mulVec (fun s : Fin (n - 1) ↦ chainPoly k m (n - 1 - s.1) p) =
      fun r : Fin (n - 1) ↦
        if r.1 + 1 = n - 1 then (-1 : ℝ) ^ n * chainPoly k m 0 p else 0 := by
  ext r; simp only [mulVec, dotProduct]
  let z : Fin (n - 1) := ⟨0, by omega⟩
  rw [← add_sum_erase _ _ (mem_univ z), show coeffMatrixN n (jetT p) c r z *
      chainPoly k m (n - 1 - z.1) p = (jetT p) ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ) *
      chainPoly k m (n - 1) p - c (r.1 + 2) * chainPoly k m (n - 1) p by
    simp [coeffMatrixN_apply, z, sub_mul], ← hH (r.1 + 2) (mem_Icc.mpr ⟨by omega, by omega⟩),
    symPolyH_def]
  have hsum_H : ∑ j ∈ Icc 1 (r.1 + 2), ((-1 : ℝ) ^ (j + 1) / (((r.1 + 2 - j).factorial : ℕ) : ℝ)) *
        (jetT p) ^ (r.1 + 2 - j) * chainPoly k m (n - j) p =
      (jetT p) ^ (r.1 + 1) / (((r.1 + 1).factorial : ℕ) : ℝ) * chainPoly k m (n - 1) p +
        ∑ j ∈ Icc 2 (r.1 + 2), ((-1 : ℝ) ^ (j + 1) / (((r.1 + 2 - j).factorial : ℕ) : ℝ)) *
          (jetT p) ^ (r.1 + 2 - j) * chainPoly k m (n - j) p := by
    rw [show Icc 1 (r.1 + 2) = insert 1 (Icc 2 (r.1 + 2)) by
      ext j; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp),
      show r.1 + 2 - 1 = r.1 + 1 by omega]
    simp only [Nat.reduceAdd, pow_two, neg_mul, one_mul, neg_neg]; ring
  have htail : ∑ s ∈ univ.erase z, coeffMatrixN n (jetT p) c r s * chainPoly k m (n - 1 - s.1) p =
      ∑ j ∈ Icc 2 (min (r.1 + 2) (n - 1)), ((-1 : ℝ) ^ (j + 1) /
        (((r.1 + 2 - j).factorial : ℕ) : ℝ)) * (jetT p) ^ (r.1 + 2 - j) *
        chainPoly k m (n - j) p := by
    rw [show ∑ s ∈ univ.erase z, coeffMatrixN n (jetT p) c r s * chainPoly k m (n - 1 - s.1) p =
        ∑ s ∈ (univ.erase z).filter (fun s : Fin (n - 1) ↦ s.1 ≤ r.1 + 1),
          coeffMatrixN n (jetT p) c r s * chainPoly k m (n - 1 - s.1) p from
      (Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ by
        have hs0 : s.1 ≠ 0 := fun h0 ↦ (mem_erase.mp hs).1 (Fin.ext h0)
        simp [coeffMatrixN_apply, hs0, show r.1 + 1 < s.1 by simpa [hs] using hnot]).symm]
    refine sum_nbij (fun s : Fin (n - 1) ↦ s.1 + 1)
      (fun s hs ↦ by
        have : s.1 ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_filter.mp hs).1).1 (Fin.ext h0)
        have := (mem_filter.mp hs).2; simp only [mem_Icc, le_min_iff]; omega)
      (fun _ _ _ _ h ↦ by ext; dsimp only at h; omega)
      (fun j hj ↦ ⟨⟨j - 1, by have := le_min_iff.mp (mem_Icc.mp hj).2; omega⟩,
        mem_filter.mpr ⟨mem_erase.mpr ⟨fun h0 ↦ by
          have h := congrArg Fin.val h0; have := (mem_Icc.mp hj).1; simp only [z] at h; omega,
          mem_univ _⟩, by have := le_min_iff.mp (mem_Icc.mp hj).2; dsimp only; omega⟩,
        by have := (mem_Icc.mp hj).1; dsimp only; omega⟩)
      fun s hs ↦ by
        have hs0 : s.1 ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_filter.mp hs).1).1 (Fin.ext h0)
        have hle : s.1 ≤ r.1 + 1 := (mem_filter.mp hs).2
        simp only [coeffMatrixN_apply, hs0, show ¬(r.1 + 1 < s.1) by omega, ↓reduceIte]
        rw [show (-1 : ℝ) ^ (s.1 + 1 + 1) = (-1 : ℝ) ^ s.1 by rw [pow_succ, pow_succ]; ring,
          show r.1 + 2 - (s.1 + 1) = r.1 + 1 - s.1 by omega,
          show n - (s.1 + 1) = n - 1 - s.1 by omega]; ring
  rw [hsum_H, htail]
  by_cases hr : r.1 + 1 = n - 1
  · simp only [hr, ↓reduceIte, show min (r.1 + 2) (n - 1) = n - 1 by omega]
    rw [show Icc 2 (r.1 + 2) = insert n (Icc 2 (n - 1)) by
      ext j; simp only [mem_Icc, mem_insert]; omega, sum_insert (by simp; omega),
      show r.1 + 2 - n = 0 by omega, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_zero, mul_one, pow_succ]; ring
  · simp only [hr, ↓reduceIte, show min (r.1 + 2) (n - 1) = r.1 + 2 by omega]; ring

/-- Equation (31): on the level set `I_{(n;i)}(p) = c i` (`2 ≤ i ≤ n`) where
`P_{n-1}(p) ≠ 0`, the vector `(P_{n-1}(p), P_{n-2}(p), ..., P_1(p))^T` satisfies
`\mathcal{N}_{n-1}(t, c) · v = (0, ..., 0, (-1)^n P_0(p))^T`. -/
theorem coeffMatrixN_mulVec_chainPoly (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ) {p : JetPoint}
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k m n r p = c r) :
    (coeffMatrixN n (jetT p) c).mulVec (fun s : Fin (n - 1) ↦ chainPoly k m (n - 1 - s.1) p) =
      fun r : Fin (n - 1) ↦ if r.1 + 1 = n - 1 then (-1 : ℝ) ^ n * chainPoly k m 0 p else 0 :=
  coeffMatrixN_mulVec_chainPoly_of_symPolyH k m hn c (symPolyH_of_firstIntegral k m c hPn1 hlevel)

private lemma cramer_updateCol_det {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x b : Fin d → ℝ)
    (hAx : A.mulVec x = b) (col : Fin d) : (Matrix.updateCol A col b).det = A.det * x col := by
  have hAx_fn : A.mulVec x = fun r ↦ ∑ j : Fin d, x j * A r j := by
    ext r; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [← Matrix.cramer_apply, ← hAx, hAx_fn, ← Matrix.sum_cramer_apply]
  have hterm : ∀ j : Fin d,
      A.cramer (fun r ↦ x j * A r j) col = if j = col then x j * A.det else 0 := fun j ↦ by
    have h1 := Matrix.cramer_row_self A (fun r ↦ A r j) j (fun _ ↦ rfl)
    rw [show (fun r ↦ x j * A r j) = x j • fun r ↦ A r j from rfl, map_smul, Pi.smul_apply,
      smul_eq_mul, h1, Pi.single_apply]
    by_cases h : j = col
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]; simp [mul_comm]

private lemma prod_neg_one_pow_succ (d : ℕ) :
    (∏ i : Fin d, (-1 : ℝ) ^ (i.1 + 1)) = (-1 : ℝ) ^ (d * (d + 1) / 2) := by
  induction d with
  | zero => simp
  | succ k ih =>
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih, ← pow_add, show k + 1 + 1 = k + 2 by rfl,
      show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma coeffMatrixN_updateCol_det_last (k m : ℝ) (d : ℕ) (c : ℕ → ℝ) {p : JetPoint}
    (hH : ∀ r ∈ Icc 2 (d + 2), symPolyH k m (d + 2) r p = c r * chainPoly k m (d + 2 - 1) p)
    (col : Fin (d + 1)) :
    let e : Fin (d + 2 - 1) ≃ Fin (d + 1) := finCongr (by omega)
    let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      (coeffMatrixN (d + 2) (jetT p) c).reindex e e
    let b : Fin (d + 1) → ℝ :=
      fun r ↦ if r.1 = d then (-1 : ℝ) ^ (d + 2) * chainPoly k m 0 p else 0
    polyS (d + 2) c (jetT p) * chainPoly k m (d + 1 - col.1) p =
      (-1 : ℝ) ^ (d + col.1) * ((-1 : ℝ) ^ (d + 2) * chainPoly k m 0 p) *
        ((Matrix.updateCol A col b).submatrix (Fin.last d).succAbove col.succAbove).det := by
  intro e A b
  have h0 := coeffMatrixN_mulVec_chainPoly_of_symPolyH k m (by omega : 2 ≤ d + 2) c hH
  have hAx : A.mulVec (fun s : Fin (d + 1) ↦ chainPoly k m (d + 1 - s.1) p) = b := by
    ext r; have hr := congrFun h0 ⟨r.1, by omega⟩
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, mulVec, dotProduct] at hr ⊢
    have hsum : (∑ j : Fin (d + 1), coeffMatrixN (d + 2) (jetT p) c (e.symm r) (e.symm j) *
          chainPoly k m (d + 1 - j.1) p) =
        ∑ x : Fin (d + 2 - 1), coeffMatrixN (d + 2) (jetT p) c ⟨r.1, by omega⟩ x *
          chainPoly k m (d + 2 - 1 - x.1) p :=
      Fintype.sum_equiv e.symm _ _ fun j ↦ by
        rw [show e.symm r = ⟨r.1, by omega⟩ from Fin.ext rfl,
          show d + 1 - j.1 = d + 2 - 1 - (e.symm j).1 from by change _ = d + 2 - 1 - j.1; omega]
    rw [hsum, hr]; by_cases hrd : r.1 = d <;> simp [b, hrd]
  rw [← det_coeffMatrixN (by omega : 2 ≤ d + 2) (jetT p) c, ← Matrix.det_reindex_self e,
    ← cramer_updateCol_det A _ b hAx col, Matrix.det_succ_column (Matrix.updateCol A col b) col,
    ← add_sum_erase _ _ (mem_univ (Fin.last d)), sum_eq_zero fun r hr ↦ by
      have hr_val : r.1 ≠ d := fun heq ↦ (mem_erase.mp hr).1 (Fin.ext heq)
      simp [Matrix.updateCol_self, b, hr_val], add_zero, Matrix.updateCol_self]
  simp [b]

/-- Polynomial-form Cramer extraction of `P_{n-1}` from `\mathcal{N}_{n-1}` without requiring
`P_{n-1}(p) ≠ 0`: `S_{n-1}(t) * P_{n-1}(p) = σ_n * P_0(p)` whenever `H_{n,r} = c_r P_{n-1}` for
`2 ≤ r ≤ n`. -/
theorem polyS_mul_chainPoly_pred_of_symPolyH (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {p : JetPoint} (hH : ∀ r ∈ Icc 2 n, symPolyH k m n r p = c r * chainPoly k m (n - 1) p) :
    polyS n c (jetT p) * chainPoly k m (n - 1) p = sigmaSign n * chainPoly k m 0 p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have h := coeffMatrixN_updateCol_det_last k m d c hH 0
  simp only [Fin.val_zero, Nat.sub_zero, add_zero] at h
  rw [show d + 2 - 1 = d + 1 by omega, h]
  let e : Fin (d + 2 - 1) ≃ Fin (d + 1) := finCongr (by omega)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (coeffMatrixN (d + 2) (jetT p) c).reindex e e
  let b : Fin (d + 1) → ℝ := fun r ↦ if r.1 = d then (-1 : ℝ) ^ (d + 2) * chainPoly k m 0 p else 0
  let M : Matrix (Fin d) (Fin d) ℝ :=
    (Matrix.updateCol A 0 b).submatrix (Fin.last d).succAbove (0 : Fin (d + 1)).succAbove
  have hM_tri : M.IsLowerTriangular := fun i j hij ↦ by
    have hij_lt : i.1 < j.1 := hij
    simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.updateCol_ne (Fin.succ_ne_zero j), A, Matrix.reindex_apply, coeffMatrixN_apply]
    rw [show (e.symm ((Fin.last d).succAbove i)).1 = i.1 by simp [Fin.succAbove_last]; rfl,
      show (e.symm (Fin.succ j)).1 = j.1 + 1 from rfl,
      ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have hdiag : ∀ i : Fin d, M i i = (-1 : ℝ) ^ (i.1 + 1) := fun i ↦ by
    simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero,
      Matrix.updateCol_ne (Fin.succ_ne_zero i), A, Matrix.reindex_apply, coeffMatrixN_apply]
    rw [show (e.symm ((Fin.last d).succAbove i)).1 = i.1 by simp [Fin.succAbove_last]; rfl,
      show (e.symm (Fin.succ i)).1 = i.1 + 1 from rfl, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one]
  have hM_det : M.det = sigmaSign (d + 2) := by
    rw [Matrix.det_of_isLowerTriangular M hM_tri]; simp_rw [hdiag, prod_neg_one_pow_succ]
    exact (sigmaSign_eq_neg_one_pow_choose (by omega)).symm
  change (-1 : ℝ) ^ d * ((-1 : ℝ) ^ (d + 2) * chainPoly k m 0 p) * M.det = _
  rw [hM_det, show (-1 : ℝ) ^ d * ((-1 : ℝ) ^ (d + 2) * chainPoly k m 0 p) * sigmaSign (d + 2) =
      (-1 : ℝ) ^ (d + (d + 2)) * (sigmaSign (d + 2) * chainPoly k m 0 p) by rw [pow_add]; ring,
    Even.neg_one_pow ⟨d + 1, by ring⟩, one_mul]

/-- Cramer extraction of `P_{n-1}` from Equation (31) (cf. `main.tex` line
505): on `I_{(n;r)}(p) = c r` (`2 ≤ r ≤ n`) with `P_{n-1}(p) ≠ 0`,
`S_{n-1}(t) * P_{n-1}(p) = σ_n * P_0(p)`. -/
theorem polyS_mul_chainPoly_pred (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ) {p : JetPoint}
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k m n r p = c r) :
    polyS n c (jetT p) * chainPoly k m (n - 1) p = sigmaSign n * chainPoly k m 0 p :=
  polyS_mul_chainPoly_pred_of_symPolyH k m hn c (symPolyH_of_firstIntegral k m c hPn1 hlevel)

/-- Unsigned Cramer extraction of `P_{n-1}` on `I_{(n;r)}(p) = c r`:
`(σ_n S_{n-1}(t)) * P_{n-1}(p) = P_0(p)`. -/
theorem unsignedPolyS_mul_chainPoly_pred (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ) {p : JetPoint}
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k m n r p = c r) :
    unsignedPolyS n c (jetT p) * chainPoly k m (n - 1) p = chainPoly k m 0 p := by
  rw [unsignedPolyS_def, mul_assoc, polyS_mul_chainPoly_pred k m hn c hPn1 hlevel, ← mul_assoc,
    sigmaSign_mul_self, one_mul]

/-! ### Recursive Evaluation of `P_{j+1}` Along Curves -/

private lemma chainPoly_succ_jetOf_of_isOpen (k m : ℝ) (j : ℕ) {s V : Set ℝ}
    (hs_open : IsOpen s) (hV : IsOpen V)
    (hcd : ∀ t : ℝ, ContDiffOn ℝ ⊤
      (fun x : Fin (j + 1) → ℝ ↦
        chainPoly k m j (t, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x : Fin (j + 1) → ℝ | x 0 ∈ V})
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (j + 1) u s) (huV : ∀ t ∈ s, u t ∈ V) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ chainPoly k m j (jetOf u τ))
      (chainPoly k m (j + 1) (jetOf u t) - k * (u t) ^ m * chainPoly k m j (jetOf u t)) t := by
  let g : (Fin (j + 1) → ℝ) → ℝ :=
    fun x ↦ chainPoly k m j (t, fun a ↦ if h : a ≤ j then x ⟨a, Nat.lt_succ_of_le h⟩ else 0)
  have hFf : ∀ p : JetPoint, chainPoly k m j p =
      (g ∘ Prod.snd) (p.1, fun i : Fin (j + 1) ↦ p.2 i.1) := fun p ↦
    (chainPoly_indep_t k m j p.1 t p.2).trans
      (hasJetOrder_chainPoly k m j t p.2 _ fun r hr ↦ by simp only [hr, ↓reduceDIte])
  have hf_diff : DifferentiableAt ℝ (g ∘ Prod.snd)
      (t, fun i : Fin (j + 1) ↦ iteratedDeriv i.1 u t) :=
    (((hcd t).contDiffAt ((hV.preimage (continuous_apply 0)).mem_nhds
      (by simpa using huV t ht))).differentiableAt (by simp)).comp _ (differentiableAt_snd (𝕜 := ℝ))
  have hu_deriv : ∀ r ≤ j, DifferentiableAt ℝ (iteratedDeriv r u) t := fun r hr ↦
    ((hu.differentiableOn_iteratedDerivWithin (by exact_mod_cast (by omega : r < j + 1))
      hs_open.uniqueDiffOn t ht).differentiableAt (hs_open.mem_nhds ht)).congr_of_eventuallyEq <| by
      filter_upwards [hs_open.mem_nhds ht] with τ hτ
      exact (iteratedDerivWithin_eq_iteratedDeriv hs_open.uniqueDiffOn
        ((hu.of_le (Nat.cast_le.mpr (by omega : r ≤ j + 1))).contDiffAt (hs_open.mem_nhds hτ))
        hτ).symm
  convert hasDerivAt_comp_jetOf (r := j) (f := g ∘ Prod.snd) hFf hf_diff hu_deriv using 1
  rw [chainPoly_succ]; simp [jetU_def, jetOf_def]

/-- Recursive evaluation of `P_{j+1}(jetOf u t)` along any `C^{j+1}` curve `u : ℝ → ℝ` on an open
set `s` with `u(t) > 0`: `P_{j+1}(u)(t) = d/dt(P_j(u)(t)) + k * u(t)^m * P_j(u)(t)`. -/
theorem chainPoly_succ_jetOf (k m : ℝ) (j : ℕ) {s : Set ℝ} (hs_open : IsOpen s)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (j + 1) u s) (hu0 : ∀ t ∈ s, 0 < u t) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ chainPoly k m j (jetOf u τ))
      (chainPoly k m (j + 1) (jetOf u t) - k * (u t) ^ m * chainPoly k m j (jetOf u t)) t :=
  chainPoly_succ_jetOf_of_isOpen k m j hs_open isOpen_Ioi (chainPoly_contDiffOn k m j) hu hu0 ht

/-- Recursive evaluation of `P_{j+1}(jetOf u t)` for integer `m : ℤ` on `{u(t) ≠ 0}`. -/
theorem chainPoly_int_succ_jetOf (k : ℝ) (m : ℤ) (j : ℕ) {s : Set ℝ} (hs_open : IsOpen s)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (j + 1) u s) (hu0 : ∀ t ∈ s, u t ≠ 0) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ chainPoly k (m : ℝ) j (jetOf u τ))
      (chainPoly k (m : ℝ) (j + 1) (jetOf u t) -
        k * (u t) ^ (m : ℝ) * chainPoly k (m : ℝ) j (jetOf u t)) t :=
  chainPoly_succ_jetOf_of_isOpen k (m : ℝ) j hs_open isOpen_ne (chainPoly_int_contDiffOn k m j)
    hu hu0 ht

/-- Global recursive evaluation of `P_{j+1}(jetOf u t)` for natural `m : ℕ` (no positivity or
nonvanishing hypothesis on `u` required). -/
theorem chainPoly_nat_succ_jetOf (k : ℝ) (m : ℕ) (j : ℕ) {s : Set ℝ} (hs_open : IsOpen s)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ (j + 1) u s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ chainPoly k (m : ℝ) j (jetOf u τ))
      (chainPoly k (m : ℝ) (j + 1) (jetOf u t) -
        k * (u t) ^ (m : ℝ) * chainPoly k (m : ℝ) j (jetOf u t)) t :=
  chainPoly_succ_jetOf_of_isOpen k (m : ℝ) j hs_open isOpen_univ
    (fun t ↦ by
      have hset : {x : Fin (j + 1) → ℝ | x 0 ∈ (Set.univ : Set ℝ)} = Set.univ := by ext x; simp
      rw [hset]; exact (chainPoly_nat_contDiff k m j t).contDiffOn)
    hu (fun _ _ ↦ Set.mem_univ _) ht

/-! ### Auxiliary Bernoulli ODE (Eq. (35)), Integrating Factor `μ` (Eq. (36)),
and Quadrature `H` (Eq. (37)) -/

/-- Cramer-type extraction of `P_1` from
`\mathcal{N}_{n-1} · (P_{n-1}, ..., P_1)^T = (0, ..., (-1)^n P_0)^T`:
`S_{n-1}(t) * P_1(p) = S'_{n-1}(t) * P_0(p)` on `I_{(n;r)}(p) = c r` (`2 ≤ r ≤ n`). -/
theorem polyS_mul_chainPoly_one (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ) {p : JetPoint}
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k m n r p = c r) :
    polyS n c (jetT p) * chainPoly k m 1 p =
      (-1 : ℝ) ^ n * polyS (n - 1) c (jetT p) * chainPoly k m 0 p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have h := coeffMatrixN_updateCol_det_last k m d c (symPolyH_of_firstIntegral k m c hPn1 hlevel)
    (Fin.last d)
  simp only [Fin.val_last, Nat.add_sub_cancel_left] at h
  rw [h, Even.neg_one_pow ⟨d, by ring⟩, one_mul]
  let e : Fin (d + 2 - 1) ≃ Fin (d + 1) := finCongr (by omega)
  let A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (coeffMatrixN (d + 2) (jetT p) c).reindex e e
  let b : Fin (d + 1) → ℝ := fun r ↦ if r.1 = d then (-1 : ℝ) ^ (d + 2) * chainPoly k m 0 p else 0
  rcases d with _ | d'
  · have hsub0 : ((Matrix.updateCol A (Fin.last 0) b).submatrix (Fin.last 0).succAbove
        (Fin.last 0).succAbove).det = 1 := by simp [Matrix.det_isEmpty]
    rw [hsub0, polyS_one]; ring
  · have hsub_eq : (Matrix.updateCol A (Fin.last (d' + 1)) b).submatrix
        (Fin.last (d' + 1)).succAbove (Fin.last (d' + 1)).succAbove =
        coeffMatrixN (d' + 2) (jetT p) c := by
      ext r s
      simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne _ s), A,
        Matrix.reindex_apply, coeffMatrixN_apply,
        show (e.symm ((Fin.last (d' + 1)).succAbove r)).1 = r.1 by simp [Fin.succAbove_last]; rfl,
        show (e.symm ((Fin.last (d' + 1)).succAbove s)).1 = s.1 by simp [Fin.succAbove_last]; rfl]
    rw [hsub_eq, det_coeffMatrixN (by omega : 2 ≤ d' + 2) (jetT p) c, show d' + 1 + 2 - 1 = d' + 2
      by omega]; ring

private lemma auxiliary_ode_on_levelSet_aux (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hPn1 : ∀ t ∈ s, chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hS_ne : ∀ t ∈ s, polyS n c t ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c r)
    {t : ℝ} (ht : t ∈ s) (hrpow : (φ t) ^ m * φ t = (φ t) ^ (m + 1)) :
    deriv φ t = -k * (φ t) ^ (m + 1) + φ t * (deriv (polyS n c) t / polyS n c t) := by
  have hrel := polyS_mul_chainPoly_one k m hn c (hPn1 t ht) (fun r hr ↦ hlevel r hr t ht)
  have hcd0 : ∀ τ : ℝ, ContDiffOn ℝ ⊤ (fun x : Fin 1 → ℝ ↦ chainPoly k m 0
      (τ, fun a ↦ if h : a ≤ 0 then x ⟨a, Nat.lt_succ_of_le h⟩ else 0))
      {x : Fin 1 → ℝ | x 0 ∈ Set.univ} := fun _ ↦ by
    rw [show {x : Fin 1 → ℝ | x 0 ∈ (Set.univ : Set ℝ)} = Set.univ by ext x; simp,
      show (fun x : Fin 1 → ℝ ↦ chainPoly k m 0 (_, fun a ↦ if h : a ≤ 0 then x ⟨a, _⟩ else 0)) =
        fun x : Fin 1 → ℝ ↦ x 0 by ext x; simp [chainPoly_def, jetU_mk]]
    exact (contDiff_pi.mp (contDiff_id (𝕜 := ℝ)) (0 : Fin 1)).contDiffOn
  have hsucc0 := chainPoly_succ_jetOf_of_isOpen k m 0 hs_open isOpen_univ hcd0
    (hφ.of_le (Nat.cast_le.mpr (by omega : 0 + 1 ≤ n))) (fun _ _ ↦ Set.mem_univ _) ht
  rw [show (fun τ ↦ chainPoly k m 0 (jetOf φ τ)) = φ by
    ext τ; simp [chainPoly_def, jetU_def, jetOf_def]] at hsucc0
  have hP0 : chainPoly k m 0 (jetOf φ t) = φ t := by simp [chainPoly_def, jetU_def, jetOf_def]
  have hP1 : chainPoly k m 1 (jetOf φ t) = deriv φ t + k * (φ t) ^ m * φ t := by
    have hd := hsucc0.deriv; rw [hP0] at hd; linarith
  change polyS n c t * chainPoly k m 1 (jetOf φ t) =
      (-1 : ℝ) ^ n * polyS (n - 1) c t * chainPoly k m 0 (jetOf φ t) at hrel
  rw [hP0, hP1, ← (hasDerivAt_polyS hn c t).deriv] at hrel
  rw [← hrpow]; field_simp [hS_ne t ht] at hrel ⊢; linarith

/-- **Auxiliary Bernoulli ODE (Equation (35))**:
On an open set `s` where `φ` (`C^n`) satisfies `φ(t) > 0`, `P_{n-1}(jetOf φ t) ≠ 0`,
`S_{n-1}(t) ≠ 0`, and `I_{(n;r)}(jetOf φ t) = c r` (`2 ≤ r ≤ n`),
`φ'(t) = -k * (φ(t))^{m+1} + φ(t) * (S'_{n-1}(t) / S_{n-1}(t))`. -/
theorem auxiliary_ode_on_levelSet (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hφ0 : ∀ t ∈ s, 0 < φ t) (hPn1 : ∀ t ∈ s, chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hS_ne : ∀ t ∈ s, polyS n c t ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c r)
    {t : ℝ} (ht : t ∈ s) :
    deriv φ t = -k * (φ t) ^ (m + 1) + φ t * (deriv (polyS n c) t / polyS n c t) :=
  auxiliary_ode_on_levelSet_aux k m hn c hs_open hφ hPn1 hS_ne hlevel ht
    (Real.rpow_add_one (hφ0 t ht).ne' m).symm

/-- **Auxiliary Bernoulli ODE (Equation (35))** for integer exponents
`m : ℤ` on `{φ(t) ≠ 0, P_{n-1}(jetOf φ t) ≠ 0, S_{n-1}(t) ≠ 0}`. -/
theorem auxiliary_ode_on_levelSet_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s)
    (hφ0 : ∀ t ∈ s, φ t ≠ 0) (hPn1 : ∀ t ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hS_ne : ∀ t ∈ s, polyS n c t ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k (m : ℝ) n r (jetOf φ t) = c r)
    {t : ℝ} (ht : t ∈ s) :
    deriv φ t = -k * (φ t) ^ ((m : ℝ) + 1) + φ t * (deriv (polyS n c) t / polyS n c t) := by
  refine auxiliary_ode_on_levelSet_aux k (m : ℝ) hn c hs_open hφ hPn1 hS_ne hlevel ht ?_
  rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, rpow_int_eq, rpow_int_eq,
    zpow_add_one₀ (hφ0 t ht)]

/-- Integrating factor `μ(t, u) = u^{-(m+1)} (S_{n-1}(t))^m` from Equation (36). -/
@[nolint defsWithUnderscore]
noncomputable def integratingFactorMu (m : ℝ) (n : ℕ) (c : ℕ → ℝ) (t u : ℝ) : ℝ :=
  u ^ (-(m + 1)) * (polyS n c t) ^ m

/-- Exactness of the integrating factor `μ(t, u)` (Equation (36)) for the auxiliary Bernoulli ODE:
`∂_u (-μ(t, u) G(t, u)) = ∂_t (μ(t, u))` for `u > 0` and `S_{n-1}(t) > 0`. -/
theorem integratingFactorMu_exact (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {t u : ℝ} (hu : 0 < u) (hS : 0 < polyS n c t) :
    deriv (fun v ↦ -(integratingFactorMu m n c t v *
        (-k * v ^ (m + 1) + v * (deriv (polyS n c) t / polyS n c t)))) u =
      deriv (fun s ↦ integratingFactorMu m n c s u) t := by
  have hev : (fun v : ℝ ↦ -(integratingFactorMu m n c t v *
        (-k * v ^ (m + 1) + v * (deriv (polyS n c) t / polyS n c t)))) =ᶠ[nhds u]
      fun v : ℝ ↦ k * (polyS n c t) ^ m -
        ((polyS n c t) ^ m * (deriv (polyS n c) t / polyS n c t)) * v ^ (-m) := by
    filter_upwards [eventually_gt_nhds hu] with v hv
    have h1 : v ^ (-(m + 1)) * v ^ (m + 1) = 1 := by rw [← Real.rpow_add hv]; simp
    have h2 : v ^ (-(m + 1)) * v = v ^ (-m) := by
      rw [← Real.rpow_add_one hv.ne', show -(m + 1) + 1 = -m by ring]
    rw [show -(integratingFactorMu m n c t v *
          (-k * v ^ (m + 1) + v * (deriv (polyS n c) t / polyS n c t))) =
        k * (polyS n c t) ^ m * (v ^ (-(m + 1)) * v ^ (m + 1)) -
          (polyS n c t) ^ m * (deriv (polyS n c) t / polyS n c t) * (v ^ (-(m + 1)) * v)
        by unfold integratingFactorMu; ring, h1, h2, mul_one]
  have hd_u : HasDerivAt (fun v : ℝ ↦ k * (polyS n c t) ^ m -
      ((polyS n c t) ^ m * (deriv (polyS n c) t / polyS n c t)) * v ^ (-m))
      (0 - ((polyS n c t) ^ m * (deriv (polyS n c) t / polyS n c t)) * (-m * u ^ (-m - 1))) u :=
    (hasDerivAt_const u (k * (polyS n c t) ^ m)).sub
      ((Real.hasDerivAt_rpow_const (p := -m) (Or.inl hu.ne')).const_mul _)
  have hS_d := hasDerivAt_polyS hn c t
  have hd_t := (hS_d.rpow_const (p := m) (Or.inl hS.ne')).const_mul (u ^ (-(m + 1)))
  rw [hev.deriv_eq, hd_u.deriv, show (fun s ↦ integratingFactorMu m n c s u) =
      fun s ↦ u ^ (-(m + 1)) * (polyS n c s) ^ m from rfl,
    hd_t.deriv, hS_d.deriv, show u ^ (-m - 1) = u ^ (-(m + 1)) by congr 1; ring,
    show (polyS n c t) ^ (m - 1) = (polyS n c t) ^ m / polyS n c t by
      rw [Real.rpow_sub hS, Real.rpow_one]]
  field_simp [hS.ne']; ring

/-- Eq. (36): `M_n / δ_n = P_{n-1}^{-m} / P_0` on `{u_0 > 0, P_{n-1} > 0}`. -/
theorem jacobiLastMultiplier_div_det_subJacobianM (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (hPn1 : 0 < chainPoly k m (n - 1) p) :
    jacobiLastMultiplier k m n p / det (subJacobianM k m n p) =
      (chainPoly k m (n - 1) p) ^ (-m) / chainPoly k m 0 p := by
  rw [jacobiLastMultiplier_def, det_subJacobianM k m hn hu0 hPn1.ne',
    show chainPoly k m 0 p = jetU 0 p from rfl, div_div_eq_mul_div,
    ← Real.rpow_natCast (chainPoly k m (n - 1) p) n, ← Real.rpow_add hPn1]; ring_nf

/-- Eq. (36) on `Δ`: `M_n / δ_n = u_0^{-(m+1)} (σ_n S_{n-1}(t))^m`. -/
theorem jacobiLastMultiplier_div_det_subJacobianM_on_levelSet (k m : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (c : ℕ → ℝ) {p : JetPoint} (hu0 : 0 < jetU 0 p) (hPn1 : 0 < chainPoly k m (n - 1) p)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k m n r p = c r) :
    jacobiLastMultiplier k m n p / det (subJacobianM k m n p) =
      (jetU 0 p) ^ (-(m + 1)) * (unsignedPolyS n c (jetT p)) ^ m := by
  rw [jacobiLastMultiplier_div_det_subJacobianM k m hn hu0 hPn1,
    eq_div_of_mul_eq hPn1.ne' (unsignedPolyS_mul_chainPoly_pred k m hn c hPn1.ne' hlevel),
    show chainPoly k m 0 p = jetU 0 p from rfl,
    Real.div_rpow hu0.le hPn1.le, Real.rpow_neg hPn1.le,
    div_eq_mul_inv, mul_comm ((chainPoly k m (n - 1) p) ^ m)⁻¹, div_eq_mul_inv, ← mul_assoc,
    show (jetU 0 p) ^ (-(m + 1)) * (jetU 0 p) ^ m = (jetU 0 p)⁻¹ by
      rw [← Real.rpow_add hu0, show -(m + 1) + m = -1 by ring, Real.rpow_neg_one],
    mul_comm (jetU 0 p)⁻¹]

/-- Eq. (36) for `m : ℤ`: `M_n / δ_n = P_{n-1}^{-m} / P_0`. -/
theorem jacobiLastMultiplier_div_det_subJacobianM_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n)
    {p : JetPoint} (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0) :
    jacobiLastMultiplier k (m : ℝ) n p / det (subJacobianM k (m : ℝ) n p) =
      (chainPoly k (m : ℝ) (n - 1) p) ^ (-(m : ℝ)) / chainPoly k (m : ℝ) 0 p := by
  rw [jacobiLastMultiplier_def, det_subJacobianM_int k m hn hu0 hPn1,
    show chainPoly k (m : ℝ) 0 p = jetU 0 p from rfl, div_div_eq_mul_div,
    show -((n : ℝ) + (m : ℝ)) = ((-((n : ℤ) + m) : ℤ) : ℝ) by push_cast; ring, rpow_int_eq,
    ← zpow_natCast (chainPoly k (m : ℝ) (n - 1) p) n, ← zpow_add₀ hPn1, rpow_neg_int_eq]; ring_nf

/-- Eq. (36) on `Δ` for `m : ℤ`: `M_n / δ_n = σ_n^m * μ(t, u_0)`. -/
theorem jacobiLastMultiplier_div_det_subJacobianM_int_on_levelSet (k : ℝ) (m : ℤ) {n : ℕ}
    (hn : 2 ≤ n) (c : ℕ → ℝ) {p : JetPoint} (hu0 : jetU 0 p ≠ 0)
    (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hlevel : ∀ r ∈ Icc 2 n, firstIntegral k (m : ℝ) n r p = c r) :
    jacobiLastMultiplier k (m : ℝ) n p / det (subJacobianM k (m : ℝ) n p) =
      (sigmaSign n) ^ m * integratingFactorMu (m : ℝ) n c (jetT p) (jetU 0 p) := by
  have hP0 : chainPoly k (m : ℝ) 0 p = jetU 0 p := rfl
  rw [jacobiLastMultiplier_div_det_subJacobianM_int k m hn hu0 hPn1, integratingFactorMu, hP0]
  have hS : polyS n c (jetT p) = sigmaSign n * (jetU 0 p / chainPoly k (m : ℝ) (n - 1) p) := by
    have h1 := polyS_mul_chainPoly_pred k (m : ℝ) hn c hPn1 hlevel
    rw [hP0] at h1; rw [eq_div_of_mul_eq hPn1 h1, mul_div_assoc]
  rw [hS, rpow_int_eq, mul_zpow, div_zpow,
    show -((m : ℝ) + 1) = ((-m - 1 : ℤ) : ℝ) by push_cast; ring, rpow_int_eq,
    rpow_neg_int_eq, zpow_sub_one₀ hu0, _root_.zpow_neg, _root_.zpow_neg]
  field_simp [hu0, zpow_ne_zero m hPn1, zpow_ne_zero m hu0]
  rw [sq, ← mul_zpow, sigmaSign_mul_self, _root_.one_zpow]

private lemma auxiliaryFirstIntegralH_const_aux (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s) {φ Q : ℝ → ℝ}
    (hQ : ∀ t ∈ s, HasDerivAt Q ((polyS n c t) ^ m) t)
    (hode : ∀ t ∈ s, deriv φ t = -k * (φ t) ^ (m + 1) + φ t * (deriv (polyS n c) t / polyS n c t))
    (hd_phi : ∀ t ∈ s, HasDerivAt (fun τ ↦ (φ τ) ^ (-m)) ((-m) * (φ t) ^ (-m - 1) * deriv φ t) t)
    (hd_S : ∀ t ∈ s, HasDerivAt (fun τ ↦ (polyS n c τ) ^ m)
      (((-1 : ℝ) ^ n * polyS (n - 1) c t) * m * (polyS n c t) ^ (m - 1)) t)
    (hu_pow1 : ∀ t ∈ s, (φ t) ^ (-m - 1) * (φ t) ^ (m + 1) = 1)
    (hu_pow2 : ∀ t ∈ s, (φ t) ^ (-m - 1) * φ t = (φ t) ^ (-m))
    (hS_pow : ∀ t ∈ s, (polyS n c t) ^ m / polyS n c t = (polyS n c t) ^ (m - 1))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (φ t₁) ^ (-m) * (polyS n c t₁) ^ m - k * m * Q t₁ =
      (φ t₂) ^ (-m) * (polyS n c t₂) ^ m - k * m * Q t₂ := by
  let H : ℝ → ℝ := fun t ↦ (φ t) ^ (-m) * (polyS n c t) ^ m - k * m * Q t
  have hH_deriv : ∀ t ∈ s, HasDerivAt H 0 t := fun t ht ↦ by
    convert ((hd_phi t ht).mul (hd_S t ht)).sub ((hQ t ht).const_mul (k * m)) using 1
    rw [hode t ht, (hasDerivAt_polyS hn c t).deriv]
    calc (0 : ℝ) = k * m * ((φ t) ^ (-m - 1) * (φ t) ^ (m + 1)) * (polyS n c t) ^ m -
          m * ((φ t) ^ (-m - 1) * φ t) *
            ((-1 : ℝ) ^ n * polyS (n - 1) c t * ((polyS n c t) ^ m / polyS n c t)) +
          (φ t) ^ (-m) * (((-1 : ℝ) ^ n * polyS (n - 1) c t) * m * (polyS n c t) ^ (m - 1)) -
          k * m * (polyS n c t) ^ m := by rw [hu_pow1 t ht, hu_pow2 t ht, hS_pow t ht]; ring
      _ = _ := by ring
  exact hs_open.is_const_of_deriv_eq_zero (f := H) hs_conn
    (fun t ht ↦ (hH_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hH_deriv t ht).deriv) ht₁ ht₂

/-- **Quadrature first integral `H` (Eqs. (37)–(38))**:
if `Q'(t) = (S_{n-1}(t))^m` on `s`, then `H(t) = (φ(t))^{-m} (S_{n-1}(t))^m - k m Q(t)` is constant
along every positive solution `φ` of the auxiliary ODE (32) with `S_{n-1}(t) > 0`. -/
theorem auxiliaryFirstIntegralH_const (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ Q : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ s)
    (hu0 : ∀ t ∈ s, 0 < φ t) (hS0 : ∀ t ∈ s, 0 < polyS n c t)
    (hQ : ∀ t ∈ s, HasDerivAt Q ((polyS n c t) ^ m) t)
    (hode : ∀ t ∈ s, deriv φ t = -k * (φ t) ^ (m + 1) + φ t * (deriv (polyS n c) t / polyS n c t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (φ t₁) ^ (-m) * (polyS n c t₁) ^ m - k * m * Q t₁ =
      (φ t₂) ^ (-m) * (polyS n c t₂) ^ m - k * m * Q t₂ :=
  auxiliaryFirstIntegralH_const_aux k m hn c hs_open hs_conn hQ hode
    (fun t ht ↦ (((hφ.contDiffAt (hs_open.mem_nhds ht)).differentiableAt
      (by simp)).hasDerivAt.rpow_const (p := -m) (Or.inl (hu0 t ht).ne')).congr_deriv (by ring))
    (fun t ht ↦ (hasDerivAt_polyS hn c t).rpow_const (p := m) (Or.inl (hS0 t ht).ne'))
    (fun t ht ↦ by rw [← Real.rpow_add (hu0 t ht)]; simp)
    (fun t ht ↦ by rw [← Real.rpow_add_one (hu0 t ht).ne', show (-m - 1 + 1 : ℝ) = -m by ring])
    (fun t ht ↦ by rw [Real.rpow_sub (hS0 t ht), Real.rpow_one]) ht₁ ht₂

/-- **Quadrature first integral `H`** for `m : ℤ` on `{φ(t) ≠ 0, S_{n-1}(t) ≠ 0}`. -/
theorem auxiliaryFirstIntegralH_int_const (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) (c : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ Q : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ s)
    (hu0 : ∀ t ∈ s, φ t ≠ 0) (hS0 : ∀ t ∈ s, polyS n c t ≠ 0)
    (hQ : ∀ t ∈ s, HasDerivAt Q ((polyS n c t) ^ (m : ℝ)) t)
    (hode : ∀ t ∈ s, deriv φ t =
      -k * (φ t) ^ ((m : ℝ) + 1) + φ t * (deriv (polyS n c) t / polyS n c t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (φ t₁) ^ (-(m : ℝ)) * (polyS n c t₁) ^ (m : ℝ) - k * (m : ℝ) * Q t₁ =
      (φ t₂) ^ (-(m : ℝ)) * (polyS n c t₂) ^ (m : ℝ) - k * (m : ℝ) * Q t₂ :=
  auxiliaryFirstIntegralH_const_aux k (m : ℝ) hn c hs_open hs_conn hQ hode
    (fun t ht ↦ by
      have hd : HasDerivAt (fun τ ↦ (φ τ) ^ (-m))
          (-(m : ℝ) * (φ t) ^ (-(m : ℝ) - 1) * deriv φ t) t :=
        ((hasDerivAt_zpow (-m) (φ t) (Or.inl (hu0 t ht))).comp t ((hφ.contDiffAt
          (hs_open.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt).congr_deriv
          (by rw [Int.cast_neg, rpow_neg_int_sub_one])
      simpa only [← rpow_neg_int_eq] using hd)
    (fun t ht ↦ by
      have hd : HasDerivAt (fun τ ↦ (polyS n c τ) ^ m)
          (((-1 : ℝ) ^ n * polyS (n - 1) c t) * (m : ℝ) * (polyS n c t) ^ ((m : ℝ) - 1)) t :=
        ((hasDerivAt_zpow m (polyS n c t) (Or.inl (hS0 t ht))).comp t
          (hasDerivAt_polyS hn c t)).congr_deriv (by
            rw [show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring, rpow_int_eq]; ring)
      simpa only [← rpow_int_eq] using hd)
    (fun t ht ↦ by rw [rpow_neg_int_sub_one, show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by
      push_cast; ring, rpow_int_eq, ← zpow_add₀ (hu0 t ht)]; simp)
    (fun t ht ↦ by rw [rpow_neg_int_sub_one, rpow_neg_int_eq, ← zpow_add_one₀ (hu0 t ht)]; ring_nf)
    (fun t ht ↦ by rw [show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring, rpow_int_eq,
      rpow_int_eq, zpow_sub_one₀ (hS0 t ht), div_eq_mul_inv]) ht₁ ht₂

/-! ### Complete First Integral `I_{(n;1)}` (Equation (38)) and Full Jacobian Rank `n` -/

/-- The `n`-th first integral `I_{(n;1)}(t, u^{(n-1)}) = H(t, u_0, I_{(n;2)}, ..., I_{(n;n)})`
from Equation (38), anchored at base point `t₀ : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def completeFirstIntegral1 (k m : ℝ) (n : ℕ) (t₀ : ℝ) (p : JetPoint) : ℝ :=
  (jetU 0 p) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r p) (jetT p)) ^ m -
    k * m * ∫ τ in t₀..(jetT p), (polyS n (fun r ↦ firstIntegral k m n r p) τ) ^ m

theorem completeFirstIntegral1_def (k m : ℝ) (n : ℕ) (t₀ : ℝ) (p : JetPoint) :
    completeFirstIntegral1 k m n t₀ p =
      (jetU 0 p) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r p) (jetT p)) ^ m -
        k * m * ∫ τ in t₀..(jetT p), (polyS n (fun r ↦ firstIntegral k m n r p) τ) ^ m := rfl

private lemma polyS_eq_of_Icc {n : ℕ} (c₁ c₂ : ℕ → ℝ) (h : ∀ r ∈ Icc 2 n, c₁ r = c₂ r) :
    polyS n c₁ = polyS n c₂ := by
  ext t; simp only [polyS_def]; congr 2; exact sum_congr rfl fun r hr ↦ by rw [h r hr]

private lemma intervalIntegral_rpow_hasDerivAt {n : ℕ} (m : ℝ) (c : ℕ → ℝ) {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s) (t₀ : ℝ) {t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hS_ne : ∀ τ ∈ s, polyS n c τ ≠ 0) :
    HasDerivAt (fun x ↦ ∫ τ in t₀..x, (polyS n c τ) ^ m) ((polyS n c t) ^ m) t := by
  have hcont : ContinuousOn (fun τ ↦ (polyS n c τ) ^ m) s := fun τ hτ ↦
    ((polyS_contDiff n c 0).continuous.continuousAt.rpow_const
      (Or.inl (hS_ne τ hτ))).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono (hs_conn.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter hs_open t ht) (hcont.continuousAt (hs_open.mem_nhds ht))

/-- **Constancy of `I_{(n;1)}` along solutions of `P_n = 0`**:
along any `C^n` solution `φ` of `P_n = 0` on an open interval `s` containing `t₀` with
`φ > 0`, `P_{n-1} ≠ 0`, and `S_{n-1}(t, c₀) > 0`, `completeFirstIntegral1 k m n t₀ (jetOf φ t)` is
constant on `s`. -/
theorem completeFirstIntegral1_const_on_solution (k m : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s) (hu0 : ∀ t ∈ s, 0 < φ t)
    (hPn1 : ∀ t ∈ s, chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k m n (jetOf φ t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hS_pos : ∀ t ∈ s, 0 < polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    completeFirstIntegral1 k m n t₀ (jetOf φ t₁) =
      completeFirstIntegral1 k m n t₀ (jetOf φ t₂) := by
  let c₀ : ℕ → ℝ := fun r ↦ firstIntegral k m n r (jetOf φ t₀)
  have hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c₀ r := fun r hr t ht ↦
    firstIntegral_const_on_solution k m (by have := (mem_Icc.mp hr).1; omega)
      (mem_Icc.mp hr).2 hs_open hs_conn hφ hu0 hPn1 hPn ht ht₀
  have heval : ∀ t ∈ s, completeFirstIntegral1 k m n t₀ (jetOf φ t) =
      (φ t) ^ (-m) * (polyS n c₀ t) ^ m - k * m * ∫ τ in t₀..t, (polyS n c₀ τ) ^ m := fun t ht ↦ by
    simp only [completeFirstIntegral1_def, jetU_jetOf, iteratedDeriv_zero, jetT_jetOf,
      polyS_eq_of_Icc _ _ fun r hr ↦ hlevel r hr t ht]
  rw [heval t₁ ht₁, heval t₂ ht₂]
  exact auxiliaryFirstIntegralH_const k m hn c₀ hs_open hs_conn
    (hφ.of_le (Nat.cast_le.mpr (by omega : 1 ≤ n))) hu0 hS_pos
    (fun t ht ↦ intervalIntegral_rpow_hasDerivAt m c₀ hs_open hs_conn t₀ ht₀ ht
      (fun τ hτ ↦ (hS_pos τ hτ).ne'))
    (fun t ht ↦ auxiliary_ode_on_levelSet k m hn c₀ hs_open hφ hu0 hPn1
      (fun τ hτ ↦ (hS_pos τ hτ).ne') hlevel ht) ht₁ ht₂

/-- **Constancy of `I_{(n;1)}` along solutions of `P_n = 0`** for integer exponents `m : ℤ` on
`{φ(t) ≠ 0, P_{n-1} ≠ 0, S_{n-1}(t, c₀) ≠ 0}` (no positivity required). -/
theorem completeFirstIntegral1_int_const_on_solution (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s) (hu0 : ∀ t ∈ s, φ t ≠ 0)
    (hPn1 : ∀ t ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k (m : ℝ) n (jetOf φ t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hS_ne : ∀ t ∈ s, polyS n (fun r ↦ firstIntegral k (m : ℝ) n r (jetOf φ t₀)) t ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    completeFirstIntegral1 k (m : ℝ) n t₀ (jetOf φ t₁) =
      completeFirstIntegral1 k (m : ℝ) n t₀ (jetOf φ t₂) := by
  let c₀ : ℕ → ℝ := fun r ↦ firstIntegral k (m : ℝ) n r (jetOf φ t₀)
  have hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k (m : ℝ) n r (jetOf φ t) = c₀ r :=
    fun r hr t ht ↦ firstIntegral_const_on_solution_int k m
      (by have := (mem_Icc.mp hr).1; omega) (mem_Icc.mp hr).2 hs_open hs_conn hφ hu0 hPn1 hPn
      ht ht₀
  have heval : ∀ t ∈ s, completeFirstIntegral1 k (m : ℝ) n t₀ (jetOf φ t) =
      (φ t) ^ (-(m : ℝ)) * (polyS n c₀ t) ^ (m : ℝ) -
        k * (m : ℝ) * ∫ τ in t₀..t, (polyS n c₀ τ) ^ (m : ℝ) := fun t ht ↦ by
    simp only [completeFirstIntegral1_def, jetU_jetOf, iteratedDeriv_zero, jetT_jetOf,
      polyS_eq_of_Icc _ _ fun r hr ↦ hlevel r hr t ht]
  rw [heval t₁ ht₁, heval t₂ ht₂]
  exact auxiliaryFirstIntegralH_int_const k m hn c₀ hs_open hs_conn
    (hφ.of_le (Nat.cast_le.mpr (by omega : 1 ≤ n))) hu0 hS_ne
    (fun t ht ↦ intervalIntegral_rpow_hasDerivAt (m : ℝ) c₀ hs_open hs_conn t₀ ht₀ ht hS_ne)
    (fun t ht ↦ auxiliary_ode_on_levelSet_int k m hn c₀ hs_open hφ hu0 hPn1 hS_ne hlevel ht)
    ht₁ ht₂

/-- `n × n` Jacobian submatrix
`∂(I_{(n;1)}, I_{(n;2)}, ..., I_{(n;n)}) / ∂(u_0, u_1, ..., u_{n-1})`
of the complete system of `n` first integrals from Equation (38). -/
@[nolint defsWithUnderscore] noncomputable def completeSubJacobianM
    (k m : ℝ) (n : ℕ) (t₀ : ℝ) (p : JetPoint) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦
    if a.1 = 0 then partialU b.1 (completeFirstIntegral1 k m n t₀) p
    else partialU b.1 (firstIntegral k m n (a.1 + 1)) p

/-- `n × (n + 1)` full Jacobian matrix
`∂(I_{(n;1)}, I_{(n;2)}, ..., I_{(n;n)}) / ∂(t, u_0, u_1, ..., u_{n-1})`
of `{I_{(n;1)}, ..., I_{(n;n)}}` from Equation (38). -/
@[nolint defsWithUnderscore] noncomputable def completeFullJacobianM
    (k m : ℝ) (n : ℕ) (t₀ : ℝ) (p : JetPoint) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun a j ↦
    let F := if a.1 = 0 then completeFirstIntegral1 k m n t₀ else firstIntegral k m n (a.1 + 1)
    if j.1 = 0 then partialT F p else partialU (j.1 - 1) F p

private noncomputable def polySCoeff (n : ℕ) (τ : ℝ) (r : ℕ) : ℝ :=
  sigmaSign n * ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) * τ ^ (n - r)

private lemma polyS_deriv_term_continuousOn (m : ℝ) {n : ℕ} (c₀ : ℕ → ℝ) (a b : ℝ)
    (hS_ne : ∀ τ ∈ Set.uIcc a b, polyS n c₀ τ ≠ 0) (r : ℕ) (C : ℝ) :
    ContinuousOn (fun τ ↦ (m * (polyS n c₀ τ) ^ (m - 1) * polySCoeff n τ r) * C)
      (Set.uIcc a b) :=
  ((continuousOn_const.mul (fun τ hτ ↦ ((polyS_contDiff n c₀ 0).continuous.continuousAt.rpow_const
    (Or.inl (hS_ne τ hτ))).continuousWithinAt)).mul
    (continuous_const.mul (continuous_pow (n - r))).continuousOn).mul continuousOn_const

private lemma partialU_completeFirstIntegral1_aux (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (t₀ : ℝ)
    {p : JetPoint} {V W : Set ℝ} (hV : IsOpen V) (hW : IsOpen W) (hpV : jetU 0 p ∈ V)
    (hcd_H : ∀ i, ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦
        symPolyH k m n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
      {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V})
    (hpow_cd : ContDiffOn ℝ ⊤ (fun y : ℝ ↦ y ^ m) W)
    (hpow_deriv : ∀ y ∈ W, HasDerivAt (fun z : ℝ ↦ z ^ m) (m * y ^ (m - 1)) y)
    (hpow_u0_deriv : ∀ y ∈ V, HasDerivAt (fun z : ℝ ↦ z ^ (-m)) (-m * y ^ (-m - 1)) y)
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hpW : ∀ τ ∈ Set.uIcc t₀ (jetT p), polyS n (fun r ↦ firstIntegral k m n r p) τ ∈ W)
    (hW_ne : ∀ y ∈ W, y ≠ 0) (b : ℕ) (hb : b < n) :
    let c₀ := fun r ↦ firstIntegral k m n r p
    let α := fun r ↦ (jetU 0 p) ^ (-m) * (m * (polyS n c₀ (jetT p)) ^ (m - 1) *
      polySCoeff n (jetT p) r) - k * m * ∫ τ in t₀..(jetT p), m * (polyS n c₀ τ) ^ (m - 1) *
        polySCoeff n τ r
    partialU b (completeFirstIntegral1 k m n t₀) p =
      (if b = 0 then -m * (jetU 0 p) ^ (-m - 1) * (polyS n c₀ (jetT p)) ^ m else 0) +
        ∑ r ∈ Icc 2 n, α r * partialU b (firstIntegral k m n r) p := by
  intro c₀ α; let q : ℝ → JetPoint := fun x ↦ (p.1, Function.update p.2 b x); let x₀ : ℝ := p.2 b
  have hqx₀ : q x₀ = p := by simp [q, x₀]
  let uV : Set ℝ := if b = 0 then V else Set.univ
  have huV_open : IsOpen uV := by by_cases hb0 : b = 0 <;> simp [uV, hb0, hV]
  have hx₀_uV : x₀ ∈ uV := by
    by_cases hb0 : b = 0
    · simpa [uV, hb0, x₀, jetU_def] using hpV
    · simp [uV, hb0]
  have hemb_cd : ContDiff ℝ ⊤
      (fun x : ℝ ↦ (p.1, Function.update (fun i : Fin n ↦ p.2 i.1) ⟨b, hb⟩ x)) :=
    contDiff_const.prodMk <| contDiff_pi.2 fun i ↦ if hib : i = ⟨b, hb⟩ then
      by simp only [hib, Function.update_self]; exact contDiff_id
    else by simp only [Function.update_of_ne hib]; exact contDiff_const
  have hH_cd : ∀ i, ContDiffOn ℝ ⊤ (fun x ↦ symPolyH k m n i (q x)) uV := fun i ↦
    ((hcd_H i).comp hemb_cd.contDiffOn fun x hx ↦ by
      by_cases hb0 : b = 0
      · subst hb0; simp only [uV, ↓reduceIte] at hx; simpa using hx
      · have hne : (⟨0, Nat.pos_of_ne_zero (by omega)⟩ : Fin n) ≠ ⟨b, hb⟩ :=
          fun h ↦ hb0 (congrArg Fin.val h).symm
        simpa [hne, jetU_def] using hpV).congr fun x _ ↦
      hasJetOrder_symPolyH k m n i p.1 _ _ fun r hr ↦ by
        have hrn : r < n := by omega
        simp only [hrn, ↓reduceDIte]
        by_cases hrb : r = b
        · subst hrb; simp
        · simp [Function.update_of_ne hrb, Function.update_of_ne
            (show (⟨r, hrn⟩ : Fin n) ≠ ⟨b, hb⟩ from fun h ↦ hrb (congrArg Fin.val h))]
  have hPn1_cd : ContDiffOn ℝ ⊤ (fun x ↦ chainPoly k m (n - 1) (q x)) uV := by
    simpa only [symPolyH_one] using hH_cd 1
  let u₁ : Set ℝ := uV ∩ (fun x ↦ chainPoly k m (n - 1) (q x)) ⁻¹' {y | y ≠ 0}
  have hu₁_open : IsOpen u₁ := hPn1_cd.continuousOn.isOpen_inter_preimage huV_open isOpen_ne
  have hx₀_u₁ : x₀ ∈ u₁ := ⟨hx₀_uV, show chainPoly k m (n - 1) (q x₀) ≠ 0 by rwa [hqx₀]⟩
  have hI_cd : ∀ r, ContDiffOn ℝ ⊤ (fun x ↦ firstIntegral k m n r (q x)) u₁ := fun r ↦ by
    rw [show (fun x ↦ firstIntegral k m n r (q x)) = fun x ↦ symPolyH k m n r (q x) /
      chainPoly k m (n - 1) (q x) from funext fun x ↦ firstIntegral_eq_div_chainPoly k m n r (q x)]
    exact ((hH_cd r).mono Set.inter_subset_left).div
      (hPn1_cd.mono Set.inter_subset_left) fun _ hx ↦ hx.2
  let g : ℝ × ℝ → ℝ := fun z ↦ polyS n (fun r ↦ firstIntegral k m n r (q z.1)) z.2
  have hg_cd : ContDiffOn ℝ ⊤ g (u₁ ×ˢ Set.univ) := by
    rw [show g = fun z ↦ sigmaSign n * (z.2 ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ) +
        ∑ r ∈ Icc 2 n, ((-1 : ℝ) ^ (r + 1) / (((n - r).factorial : ℕ) : ℝ)) *
          z.2 ^ (n - r) * firstIntegral k m n r (q z.1)) by ext z; rfl]
    refine contDiffOn_const.mul (((contDiff_snd.pow (n - 1)).div_const _).contDiffOn.add
      (ContDiffOn.sum fun r _ ↦ (contDiffOn_const.mul ((contDiff_snd.pow (n - r)).contDiffOn)).mul
        ((hI_cd r).comp contDiffOn_fst fun _ hz ↦ hz.1)))
  obtain ⟨u, v, hu_open, _, hxu, hvu, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x₀)) (isCompact_uIcc (a := t₀) (b := p.1))
    (hg_cd.continuousOn.isOpen_inter_preimage (hu₁_open.prod isOpen_univ) hW)
    (fun (z : ℝ × ℝ) hz ↦ by
      have hz1 : z.1 = x₀ := Set.mem_singleton_iff.mp hz.1
      refine ⟨⟨hz1 ▸ hx₀_u₁, trivial⟩, ?_⟩; simpa [g, hz1, hqx₀, c₀, jetT_def] using hpW z.2 hz.2)
  have hf_cd_top : ContDiffOn ℝ ⊤ (fun z : ℝ × ℝ ↦ (g z) ^ m) (u ×ˢ Set.uIcc t₀ p.1) :=
    hpow_cd.comp (hg_cd.mono (Set.prod_mono
      (fun x hx ↦ (huv (Set.mk_mem_prod hx (hvu Set.left_mem_uIcc))).1.1) fun _ _ ↦ trivial))
      fun z (hz : z ∈ u ×ˢ Set.uIcc t₀ p.1) ↦ (huv ⟨hz.1, hvu hz.2⟩).2
  have hI_deriv : ∀ r, HasDerivAt (fun x ↦ firstIntegral k m n r (q x))
      (partialU b (firstIntegral k m n r) p) x₀ := fun r ↦
    ((hI_cd r).contDiffAt (hu₁_open.mem_nhds hx₀_u₁)).differentiableAt (by simp) |>.hasDerivAt
  have hg_deriv : ∀ τ, HasDerivAt (fun x ↦ g (x, τ))
      (∑ r ∈ Icc 2 n, polySCoeff n τ r * partialU b (firstIntegral k m n r) p) x₀ := fun τ ↦ by
    have hd := (hasDerivAt_const x₀ (sigmaSign n * (τ ^ (n - 1) /
      (((n - 1).factorial : ℕ) : ℝ)))).add (HasDerivAt.sum fun r (_ : r ∈ Icc 2 n) ↦
        (hI_deriv r).const_mul (polySCoeff n τ r))
    rwa [show ((fun _ ↦ sigmaSign n * (τ ^ (n - 1) / (((n - 1).factorial : ℕ) : ℝ))) +
        ∑ r ∈ Icc 2 n, fun x ↦ polySCoeff n τ r * firstIntegral k m n r (q x)) =
        fun x ↦ g (x, τ) by
      ext x; simp only [Pi.add_apply, Finset.sum_apply, g, polyS_def, polySCoeff, mul_add, mul_sum]
      congr 1; exact sum_congr rfl fun r _ ↦ by ring, zero_add] at hd
  have hf_deriv : ∀ τ ∈ Set.uIcc t₀ p.1, HasDerivAt (fun x ↦ (g (x, τ)) ^ m)
      (∑ r ∈ Icc 2 n, (m * (polyS n c₀ τ) ^ (m - 1) * polySCoeff n τ r) *
        partialU b (firstIntegral k m n r) p) x₀ := fun τ hτ ↦ by
    have hgx₀ : g (x₀, τ) = polyS n c₀ τ := by simp [g, hqx₀, c₀]
    refine ((hpow_deriv (g (x₀, τ)) (hgx₀ ▸ hpW τ hτ)).comp x₀ (hg_deriv τ)).congr_deriv ?_
    simp only [hgx₀, mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
  have hS_ne_uIcc : ∀ τ ∈ Set.uIcc t₀ p.1, polyS n c₀ τ ≠ 0 := fun τ hτ ↦ hW_ne _ (hpW τ hτ)
  have hsum_cont : ContinuousOn (fun τ ↦ ∑ r ∈ Icc 2 n,
      (m * (polyS n c₀ τ) ^ (m - 1) * polySCoeff n τ r) *
        partialU b (firstIntegral k m n r) p) (Set.uIcc t₀ p.1) := by
    induction Icc 2 n using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      simp only [sum_insert ha]
      exact (polyS_deriv_term_continuousOn m c₀ t₀ p.1 hS_ne_uIcc a _).add ih
  have hint_deriv : HasDerivAt (fun x ↦ ∫ τ in t₀..p.1, (g (x, τ)) ^ m)
      (∑ r ∈ Icc 2 n, (∫ τ in t₀..p.1, m * (polyS n c₀ τ) ^ (m - 1) * polySCoeff n τ r) *
        partialU b (firstIntegral k m n r) p) x₀ := by
    have hfi := ContinuousOn.intervalIntegrable (μ := MeasureTheory.volume) <|
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
        hsum_cont).congr fun τ hτ ↦ (hf_deriv τ hτ).hasFDerivAt.fderiv
    have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      (f := fun x τ ↦ (g (x, τ)) ^ m) (hu_open.mem_nhds (hxu rfl))
      (hf_cd_top.of_le le_top)).hasDerivAt
    rw [ContinuousLinearMap.intervalIntegral_apply hfi (1 : ℝ),
      intervalIntegral.integral_congr (g := fun τ ↦ ∑ r ∈ Icc 2 n,
        (m * (polyS n c₀ τ) ^ (m - 1) * polySCoeff n τ r) * partialU b (firstIntegral k m n r) p)
        (fun τ hτ ↦ by dsimp only; rw [(hf_deriv τ hτ).hasFDerivAt.fderiv]; simp),
      intervalIntegral.integral_finsetSum fun r _ ↦
        (polyS_deriv_term_continuousOn m c₀ t₀ p.1 hS_ne_uIcc r _).intervalIntegrable] at hd
    convert hd using 1; exact sum_congr rfl fun r _ ↦ (intervalIntegral.integral_mul_const _ _).symm
  have hu0_deriv : HasDerivAt (fun x ↦ (jetU 0 (q x)) ^ (-m))
      (if b = 0 then -m * (jetU 0 p) ^ (-m - 1) else 0) x₀ := by
    by_cases hb0 : b = 0
    · subst hb0; simpa [q, x₀, jetU_def] using hpow_u0_deriv (jetU 0 p) hpV
    · rw [show (fun x ↦ (jetU 0 (q x)) ^ (-m)) = fun _ ↦ (jetU 0 p) ^ (-m) from
          funext fun x ↦ by simp [q, jetU_def, Function.update_of_ne (Ne.symm hb0)],
        ite_eq_right_iff.mpr fun h ↦ absurd h hb0]; exact hasDerivAt_const x₀ _
  have htot := (hu0_deriv.mul (hf_deriv p.1 Set.right_mem_uIcc)).sub (hint_deriv.const_mul (k * m))
  change deriv (fun x ↦ completeFirstIntegral1 k m n t₀ (q x)) x₀ = _
  rw [show (fun x ↦ completeFirstIntegral1 k m n t₀ (q x)) =
      (((fun x ↦ (jetU 0 (q x)) ^ (-m)) * fun x ↦ (g (x, p.1)) ^ m) -
        fun y ↦ k * m * ∫ τ in t₀..p.1, (g (y, τ)) ^ m) from rfl, htot.deriv, hqx₀]
  simp only [g, hqx₀, c₀, jetT_def, α, mul_sum, sub_mul, sum_sub_distrib]
  split_ifs with hb0 <;> simp only [hb0, zero_mul, zero_add, mul_assoc]; ring

private lemma det_completeSubJacobianM_aux (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (t₀ : ℝ) {p : JetPoint}
    {V W : Set ℝ} (hV : IsOpen V) (hW : IsOpen W) (hpV : jetU 0 p ∈ V)
    (hcd_H : ∀ i, ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) ↦
        symPolyH k m n i (q.1, fun r ↦ if h : r < n then q.2 ⟨r, h⟩ else 0))
      {q | q.2 ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ∈ V})
    (hpow_cd : ContDiffOn ℝ ⊤ (fun y : ℝ ↦ y ^ m) W)
    (hpow_deriv : ∀ y ∈ W, HasDerivAt (fun z : ℝ ↦ z ^ m) (m * y ^ (m - 1)) y)
    (hpow_u0_deriv : ∀ y ∈ V, HasDerivAt (fun z : ℝ ↦ z ^ (-m)) (-m * y ^ (-m - 1)) y)
    (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hpW : ∀ τ ∈ Set.uIcc t₀ (jetT p), polyS n (fun r ↦ firstIntegral k m n r p) τ ∈ W)
    (hW_ne : ∀ y ∈ W, y ≠ 0)
    (hsub_det : det (subJacobianM k m n p) = jetU 0 p / (chainPoly k m (n - 1) p) ^ n)
    (hu_pow : (jetU 0 p) ^ (-m - 1) * jetU 0 p = (jetU 0 p) ^ (-m)) :
    det (completeSubJacobianM k m n t₀ p) =
      -m * (jetU 0 p) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r p) (jetT p)) ^ m /
        (chainPoly k m (n - 1) p) ^ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  let c₀ : ℕ → ℝ := fun r ↦ firstIntegral k m (d + 2) r p
  let α : ℕ → ℝ := fun r ↦ (jetU 0 p) ^ (-m) * (m * (polyS (d + 2) c₀ (jetT p)) ^ (m - 1) *
    polySCoeff (d + 2) (jetT p) r) - k * m * ∫ τ in t₀..(jetT p),
      m * (polyS (d + 2) c₀ τ) ^ (m - 1) * polySCoeff (d + 2) τ r
  let d₀ : ℝ := -m * (jetU 0 p) ^ (-m - 1) * (polyS (d + 2) c₀ (jetT p)) ^ m
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := completeSubJacobianM k m (d + 2) t₀ p
  let M' : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ := M.updateRow 0 (Pi.single 0 d₀)
  have hrow0 : M 0 = (1 : ℝ) • M' 0 + ∑ r ∈ univ.erase (0 : Fin (d + 2)), (α (r.1 + 1)) • M' r := by
    ext b
    have hpu := partialU_completeFirstIntegral1_aux k m (by omega : 2 ≤ d + 2) t₀ hV hW hpV hcd_H
      hpow_cd hpow_deriv hpow_u0_deriv hPn1 hpW hW_ne b.1 b.2
    have hpi : (Pi.single (0 : Fin (d + 2)) d₀ : Fin (d + 2) → ℝ) b =
        if b.1 = 0 then d₀ else 0 := by by_cases hb0 : b = 0 <;> simp [hb0]
    simp only [M, M', completeSubJacobianM, Matrix.of_apply, Fin.val_zero, ↓reduceIte, one_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.updateRow_self, Finset.sum_apply, hpi]
    rw [hpu]; congr 1; symm
    refine sum_nbij (fun r : Fin (d + 2) ↦ r.1 + 1)
      (fun r hr ↦ by have : r.1 ≠ 0 := fun h ↦ (mem_erase.mp hr).1 (Fin.ext h); simp; omega)
      (fun _ _ _ _ h ↦ by ext; dsimp only at h; omega)
      (fun j hj ↦ ⟨⟨j - 1, by have := (mem_Icc.mp hj).2; omega⟩,
        mem_erase.mpr ⟨fun h ↦ by
          have h0 := congrArg Fin.val h; have := (mem_Icc.mp hj).1
          simp only [Fin.val_zero] at h0; omega, mem_univ _⟩,
        by have := (mem_Icc.mp hj).1; dsimp only; omega⟩)
      fun r hr ↦ by
        have hr0 : r ≠ 0 := (mem_erase.mp hr).1
        rw [Matrix.updateRow_ne hr0]
        change α (r.1 + 1) * (if r.1 = 0 then _ else
          partialU b.1 (firstIntegral k m (d + 2) (r.1 + 1)) p) = _
        simp [Fin.val_eq_zero_iff.not.mpr hr0, α, c₀]
  have hdet_eq : det M = det M' := by
    rw [show M = M'.updateRow 0 ((1 : ℝ) • M' 0 + ∑ r ∈ univ.erase (0 : Fin (d + 2)),
        (α (r.1 + 1)) • M' r) from funext fun i ↦ if hi : i = 0 then by simp [hi, hrow0]
          else by simp [Matrix.updateRow_ne hi, M'],
      Matrix.det_updateRow_sum_aux M' (univ.erase 0) (notMem_erase 0 univ)
        (fun r ↦ α (r.1 + 1)) (1 : ℝ), one_smul]
  have hdet_M' : det M' = d₀ * det (subJacobianM k m (d + 2) p) := by
    rw [Matrix.det_succ_row_zero, ← add_sum_erase _ _ (mem_univ (0 : Fin (d + 2))),
      sum_eq_zero fun j hj ↦ by simp [M', Matrix.updateRow_self, (mem_erase.mp hj).1], add_zero,
      show M'.submatrix Fin.succ (0 : Fin (d + 2)).succAbove = subJacobianM k m (d + 2) p by
        ext r s; change M'.submatrix Fin.succ (0 : Fin (d + 2)).succAbove r s =
          partialU (s.1 + 1) (firstIntegral k m (d + 2) (r.1 + 2)) p
        simp [M', M, Matrix.submatrix_apply, completeSubJacobianM, Fin.succAbove_zero]]
    simp [M', Matrix.updateRow_self]
  rw [show det (completeSubJacobianM k m (d + 2) t₀ p) = det M from rfl, hdet_eq, hdet_M', hsub_det,
    show d₀ * (jetU 0 p / (chainPoly k m (d + 2 - 1) p) ^ (d + 2)) =
      -m * ((jetU 0 p) ^ (-m - 1) * jetU 0 p) * (polyS (d + 2) c₀ (jetT p)) ^ m /
        (chainPoly k m (d + 2 - 1) p) ^ (d + 2) by dsimp only [d₀]; ring, hu_pow]

/-- Exact `n × n` Jacobian determinant of `{I_{(n;1)}, ..., I_{(n;n)}}` wrt `(u_0, ..., u_{n-1})`:
`det(∂(I_{(n;1)}, ..., I_{(n;n)}) / ∂(u_0, ..., u_{n-1})) =
  -m * u_0^{-m} * S_{n-1}(t)^m / P_{n-1}^n`. -/
theorem det_completeSubJacobianM (k m : ℝ) {n : ℕ} (hn : 2 ≤ n) (t₀ : ℝ) {p : JetPoint}
    (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hS_pos : ∀ τ ∈ Set.uIcc t₀ (jetT p), 0 < polyS n (fun r ↦ firstIntegral k m n r p) τ) :
    det (completeSubJacobianM k m n t₀ p) =
      -m * (jetU 0 p) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r p) (jetT p)) ^ m /
        (chainPoly k m (n - 1) p) ^ n :=
  det_completeSubJacobianM_aux k m hn t₀ isOpen_Ioi isOpen_Ioi hu0
    (fun i ↦ symPolyH_contDiffOn k m (by omega) i)
    (contDiffOn_id.rpow_const_of_ne fun _ hy ↦ ne_of_gt hy)
    (fun _ hy ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy)))
    (fun _ hy ↦ Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hy)))
    hPn1 hS_pos (fun _ hy ↦ ne_of_gt hy) (det_subJacobianM k m hn hu0 hPn1)
    (by rw [← Real.rpow_add_one hu0.ne', show -m - 1 + 1 = -m by ring])

/-- Exact `n × n` Jacobian determinant of `{I_{(n;1)}, ..., I_{(n;n)}}` wrt `(u_0, ..., u_{n-1})`
for `m : ℤ` on `{u_0 ≠ 0, P_{n-1} ≠ 0, S_{n-1} ≠ 0}` (no positivity required). -/
theorem det_completeSubJacobianM_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) (t₀ : ℝ) {p : JetPoint}
    (hu0 : jetU 0 p ≠ 0) (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hS_ne : ∀ τ ∈ Set.uIcc t₀ (jetT p),
      polyS n (fun r ↦ firstIntegral k (m : ℝ) n r p) τ ≠ 0) :
    det (completeSubJacobianM k (m : ℝ) n t₀ p) =
      -(m : ℝ) * (jetU 0 p) ^ (-(m : ℝ)) *
          (polyS n (fun r ↦ firstIntegral k (m : ℝ) n r p) (jetT p)) ^ (m : ℝ) /
        (chainPoly k (m : ℝ) (n - 1) p) ^ n := by
  refine det_completeSubJacobianM_aux k (m : ℝ) hn t₀ isOpen_ne isOpen_ne hu0
    (fun i ↦ symPolyH_int_contDiffOn k m (by omega) i)
    (((contDiffOn_id (𝕜 := ℝ) (s := {y : ℝ | y ≠ 0})).zpow (m := m) (Or.inl fun _ hy ↦ hy)).congr
      fun z _ ↦ Real.rpow_intCast z m)
    (fun y hy ↦ by
      rw [funext (rpow_int_eq · m), show (m : ℝ) - 1 = ((m - 1 : ℤ) : ℝ) by push_cast; ring,
        rpow_int_eq]; exact hasDerivAt_zpow m y (Or.inl hy))
    (fun y hy ↦ by
      rw [funext (rpow_neg_int_eq · m), rpow_neg_int_sub_one]
      refine (hasDerivAt_zpow (-m) y (Or.inl hy)).congr_deriv ?_; push_cast; ring)
    hPn1 hS_ne (fun _ hy ↦ hy) (det_subJacobianM_int k m hn hu0 hPn1)
    (by rw [rpow_neg_int_sub_one, rpow_neg_int_eq, ← zpow_add_one₀ hu0]; ring_nf)

private lemma linearIndependent_completeFullJacobianM_of_det_ne_zero (k m : ℝ) (n : ℕ) (t₀ : ℝ)
    (p : JetPoint) (hdet_ne : det (completeSubJacobianM k m n t₀ p) ≠ 0) :
    LinearIndependent ℝ (fun a : Fin n ↦ completeFullJacobianM k m n t₀ p a) := by
  have hsub_li := Matrix.linearIndependent_rows_of_det_ne_zero hdet_ne
  rw [Fintype.linearIndependent_iff] at hsub_li ⊢; intro c hc; refine hsub_li c (funext fun b ↦ ?_)
  have hj := congrFun hc b.succ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
  rw [← hj]; refine sum_congr rfl fun a _ ↦ ?_
  simp only [completeFullJacobianM, completeSubJacobianM, Matrix.of_apply, Fin.val_succ,
    Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  by_cases ha0 : a.1 = 0 <;> simp [ha0]

/-- **Full Jacobian rank `n` (Equation (38))**: for `n ≥ 2`, `m ≠ 0`, `0 < u_0`,
`P_{n-1}(p) ≠ 0`, and `S_{n-1}(τ) > 0` on `uIcc t₀ (jetT p)`, the `n` rows of
`∂(I_{(n;1)}, ..., I_{(n;n)}) / ∂(t, u_0, ..., u_{n-1})` are linearly independent over `ℝ`. -/
theorem linearIndependent_completeFullJacobianM (k m : ℝ) (hm : m ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (t₀ : ℝ) {p : JetPoint} (hu0 : 0 < jetU 0 p) (hPn1 : chainPoly k m (n - 1) p ≠ 0)
    (hS_pos : ∀ τ ∈ Set.uIcc t₀ (jetT p), 0 < polyS n (fun r ↦ firstIntegral k m n r p) τ) :
    LinearIndependent ℝ (fun a : Fin n ↦ completeFullJacobianM k m n t₀ p a) := by
  refine linearIndependent_completeFullJacobianM_of_det_ne_zero k m n t₀ p ?_
  rw [det_completeSubJacobianM k m hn t₀ hu0 hPn1 hS_pos]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hm) (Real.rpow_pos_of_pos hu0 _).ne')
    (Real.rpow_pos_of_pos (hS_pos (jetT p) Set.right_mem_uIcc) _).ne') (pow_ne_zero _ hPn1)

/-- **Full Jacobian rank `n`** for `m : ℤ` (`m ≠ 0`) on `{u_0 ≠ 0, P_{n-1} ≠ 0, S_{n-1} ≠ 0}`. -/
theorem linearIndependent_completeFullJacobianM_int (k : ℝ) (m : ℤ) (hm : m ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (t₀ : ℝ) {p : JetPoint} (hu0 : jetU 0 p ≠ 0)
    (hPn1 : chainPoly k (m : ℝ) (n - 1) p ≠ 0)
    (hS_ne : ∀ τ ∈ Set.uIcc t₀ (jetT p),
      polyS n (fun r ↦ firstIntegral k (m : ℝ) n r p) τ ≠ 0) :
    LinearIndependent ℝ (fun a : Fin n ↦ completeFullJacobianM k (m : ℝ) n t₀ p a) := by
  refine linearIndependent_completeFullJacobianM_of_det_ne_zero k (m : ℝ) n t₀ p ?_
  rw [det_completeSubJacobianM_int k m hn t₀ hu0 hPn1 hS_ne, rpow_neg_int_eq, rpow_int_eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm))
    (zpow_ne_zero _ hu0)) (zpow_ne_zero _ (hS_ne (jetT p) Set.right_mem_uIcc)))
    (pow_ne_zero _ hPn1)

/-! ### Theorem 3 (Equations (39)–(41)): General Solution of `P_n = 0` -/

/-- The arbitrary monic polynomial `T_{n-1}(t) = t^{n-1} + ∑_{r=2}^n C_r t^{n-r}` of degree `n - 1`
from Equation (41). -/
@[expose, nolint defsWithUnderscore] def genPolyT (n : ℕ) (C : ℕ → ℝ) (t : ℝ) : ℝ :=
  t ^ (n - 1) + ∑ r ∈ Icc 2 n, C r * t ^ (n - r)

theorem genPolyT_def (n : ℕ) (C : ℕ → ℝ) (t : ℝ) :
    genPolyT n C t = t ^ (n - 1) + ∑ r ∈ Icc 2 n, C r * t ^ (n - r) := rfl

theorem genPolyT_contDiff (n : ℕ) (C : ℕ → ℝ) (k : WithTop ℕ∞) : ContDiff ℝ k (genPolyT n C) :=
  ((contDiff_id (𝕜 := ℝ)).pow (n - 1)).add
    (ContDiff.sum fun r _ ↦ contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow (n - r)))

private lemma iteratedDeriv_pow_eq_zero {m k : ℕ} (h : m < k) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ m) t = 0 := by
  rw [iteratedDeriv_pow m k, Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, zero_mul]

/-- The `n`-th derivative of `T_{n-1}(t)` vanishes identically for `n ≥ 1`, because `T_{n-1}` is a
polynomial of degree `≤ n - 1`. -/
theorem iteratedDeriv_genPolyT_top {n : ℕ} (_hn : 1 ≤ n) (C : ℕ → ℝ) (t : ℝ) :
    iteratedDeriv n (genPolyT n C) t = 0 := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fun s : ℝ ↦ s ^ (n - 1)) :=
    (contDiff_id (𝕜 := ℝ)).pow (n - 1)
  have h2 : ∀ r, ContDiff ℝ (n : WithTop ℕ∞) (fun s : ℝ ↦ C r * s ^ (n - r)) := fun r ↦
    contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow (n - r))
  rw [show genPolyT n C = (fun s : ℝ ↦ s ^ (n - 1)) + fun s ↦ ∑ r ∈ Icc 2 n, C r * s ^ (n - r)
      from rfl,
    iteratedDeriv_add h1.contDiffAt (ContDiff.sum fun r _ ↦ h2 r).contDiffAt,
    iteratedDeriv_pow_eq_zero (by omega : n - 1 < n) t,
    show (fun s : ℝ ↦ ∑ r ∈ Icc 2 n, C r * s ^ (n - r)) =
      ∑ r ∈ Icc 2 n, fun s ↦ C r * s ^ (n - r) by ext s; simp,
    iteratedDeriv_sum fun r _ ↦ (h2 r).contDiffAt, sum_eq_zero fun r hr ↦ by
      have := (mem_Icc.mp hr).1
      rw [iteratedDeriv_const_mul_field,
        iteratedDeriv_pow_eq_zero (by omega : n - r < n), mul_zero],
    add_zero]

private lemma chainPoly_genSolution_step_aux (k m : ℝ) (hm : m ≠ 0) {n : ℕ} (_hn : 1 ≤ n)
    (C : ℕ → ℝ) {s : Set ℝ} (hs_open : IsOpen s) {D : ℝ → ℝ} (hD_ne : ∀ t ∈ s, D t ≠ 0)
    (hD_pow_deriv : ∀ t ∈ s, HasDerivAt (fun τ ↦ (D τ) ^ (-1 / m))
      ((-1 / m) * (D t) ^ (-1 / m - 1) * (k * m * (genPolyT n C t) ^ m)) t)
    (hD_pow_rel : ∀ t ∈ s, (D t) ^ (-1 / m - 1) * D t = (D t) ^ (-1 / m))
    (hu_rpow : ∀ τ ∈ s, (genPolyT n C τ * (D τ) ^ (-1 / m)) ^ m = (genPolyT n C τ) ^ m / D τ)
    (hstep_succ : ∀ j < n, ∀ {t : ℝ}, t ∈ s →
      HasDerivAt (fun τ ↦ chainPoly k m j (jetOf (fun y ↦ genPolyT n C y * (D y) ^ (-1 / m)) τ))
        (chainPoly k m (j + 1) (jetOf (fun y ↦ genPolyT n C y * (D y) ^ (-1 / m)) t) -
          k * (genPolyT n C t * (D t) ^ (-1 / m)) ^ m *
            chainPoly k m j (jetOf (fun y ↦ genPolyT n C y * (D y) ^ (-1 / m)) t)) t)
    {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t ∈ s) :
    chainPoly k m j (jetOf (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / m)) t) =
      iteratedDeriv j (genPolyT n C) t * (D t) ^ (-1 / m) := by
  let u : ℝ → ℝ := fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / m)
  induction j generalizing t with
  | zero => simp [chainPoly_def, jetU_def, jetOf_def]
  | succ j ih =>
    have hT_d : HasDerivAt (iteratedDeriv j (genPolyT n C))
        (iteratedDeriv (j + 1) (genPolyT n C) t) t := by
      rw [iteratedDeriv_succ]
      exact (((genPolyT_contDiff n C (⊤ : ℕ∞)).differentiable_iteratedDeriv j
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))) t).hasDerivAt
    have hderiv_eq := ((hstep_succ j (by omega) ht).congr_of_eventuallyEq
      ((hs_open.eventually_mem ht).mono fun τ hτ ↦ (ih (by omega) hτ).symm)).unique
      (hT_d.mul (hD_pow_deriv t ht))
    rw [ih (by omega) ht] at hderiv_eq
    have hcancel : iteratedDeriv j (genPolyT n C) t * ((-1 / m) * (D t) ^ (-1 / m - 1) *
        (k * m * (genPolyT n C t) ^ m)) +
      k * (u t) ^ m * (iteratedDeriv j (genPolyT n C) t * (D t) ^ (-1 / m)) = 0 := by
      rw [hu_rpow t ht, ← hD_pow_rel t ht]; field_simp [hm, hD_ne t ht]; ring
    linarith

/-- Key inductive identity for Theorem 3:
If `D'(t) = k * m * (T_{n-1}(t))^m`, `D(t) > 0`, and `T_{n-1}(t) > 0` on an open set `s`
(with `m ≠ 0`), then `u(t) = T_{n-1}(t) * (D(t))^{-1/m}` satisfies
`P_j(u)(t) = T_{n-1}^{(j)}(t) * (D(t))^{-1/m}` for all `0 ≤ j ≤ n`. -/
theorem chainPoly_genSolution_step (k m : ℝ) (hm : m ≠ 0) {n : ℕ} (hn : 1 ≤ n) (C : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) {D : ℝ → ℝ}
    (hD_smooth : ContDiffOn ℝ (n + 1) D s) (hD_pos : ∀ t ∈ s, 0 < D t)
    (hT_pos : ∀ t ∈ s, 0 < genPolyT n C t)
    (hD_deriv : ∀ t ∈ s, HasDerivAt D (k * m * (genPolyT n C t) ^ m) t)
    {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : t ∈ s) :
    chainPoly k m j (jetOf (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / m)) t) =
      iteratedDeriv j (genPolyT n C) t * (D t) ^ (-1 / m) := by
  have hu_smooth : ContDiffOn ℝ (n + 1) (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / m)) s :=
    (genPolyT_contDiff n C (n + 1)).contDiffOn.mul
      (hD_smooth.rpow contDiffOn_const fun τ hτ ↦ (hD_pos τ hτ).ne')
  refine chainPoly_genSolution_step_aux k m hm hn C hs_open (fun τ hτ ↦ (hD_pos τ hτ).ne')
    (fun τ hτ ↦ ((hD_deriv τ hτ).rpow_const (p := -1 / m)
      (Or.inl (hD_pos τ hτ).ne')).congr_deriv (by ring))
    (fun τ hτ ↦ by
      rw [← Real.rpow_add_one (hD_pos τ hτ).ne', show (-1 / m - 1 + 1 : ℝ) = -1 / m by ring])
    (fun τ hτ ↦ by
      rw [Real.mul_rpow (hT_pos τ hτ).le (Real.rpow_pos_of_pos (hD_pos τ hτ) _).le,
        ← Real.rpow_mul (hD_pos τ hτ).le, show (-1 / m) * m = -1 by field_simp [hm],
        Real.rpow_neg_one, div_eq_mul_inv])
    (fun j' hj' t' ht' ↦ chainPoly_succ_jetOf k m j' hs_open
      (hu_smooth.of_le (Nat.cast_le.mpr (by omega : j' + 1 ≤ n + 1)))
      (fun τ hτ ↦ mul_pos (hT_pos τ hτ) (Real.rpow_pos_of_pos (hD_pos τ hτ) _)) ht') hj ht

/-- **Theorem 3 (Equations (39)–(41)) — Direct General Solution**:
Let `T_{n-1}(t) = t^{n-1} + C_2 t^{n-2} + ... + C_{n-1} t + C_n` (`n ≥ 1`), and let `D(t)` satisfy
`D'(t) = k * m * (T_{n-1}(t))^m` with `D(t) > 0` and `T_{n-1}(t) > 0` on an open set `s` (`m ≠ 0`).
Then `u(t) = T_{n-1}(t) * (D(t))^{-1/m}` satisfies `(u(t))^m = (T_{n-1}(t))^m / D(t)` and
`P_n(u)(t) = 0` on `s`. -/
theorem theorem3_generalSolution (k m : ℝ) (hm : m ≠ 0) {n : ℕ} (hn : 1 ≤ n) (C : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) {D : ℝ → ℝ}
    (hD_smooth : ContDiffOn ℝ (n + 1) D s)
    (hD_pos : ∀ t ∈ s, 0 < D t) (hT_pos : ∀ t ∈ s, 0 < genPolyT n C t)
    (hD_deriv : ∀ t ∈ s, HasDerivAt D (k * m * (genPolyT n C t) ^ m) t) {t : ℝ} (ht : t ∈ s) :
    (genPolyT n C t * (D t) ^ (-1 / m)) ^ m = (genPolyT n C t) ^ m / D t ∧
      chainPoly k m n (jetOf (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / m)) t) = 0 :=
  ⟨by rw [Real.mul_rpow (hT_pos t ht).le (Real.rpow_pos_of_pos (hD_pos t ht) _).le,
      ← Real.rpow_mul (hD_pos t ht).le, show (-1 / m) * m = -1 by field_simp [hm],
      Real.rpow_neg_one, div_eq_mul_inv],
    by rw [chainPoly_genSolution_step k m hm hn C hs_open hD_smooth hD_pos hT_pos hD_deriv le_rfl
        ht, iteratedDeriv_genPolyT_top hn C t, zero_mul]⟩

/-- **Theorem 3** for nonzero natural exponents `m : ℕ` (`m ≠ 0`):
no positivity assumption on `T_{n-1}(t)` is needed (`T_{n-1}(t)` may vanish or change sign on `s`),
requiring only `0 < D(t)` on `s`. -/
theorem theorem3_generalSolution_nat (k : ℝ) (m : ℕ) (hm : m ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (C : ℕ → ℝ) {s : Set ℝ} (hs_open : IsOpen s) {D : ℝ → ℝ}
    (hD_smooth : ContDiffOn ℝ (n + 1) D s) (hD_pos : ∀ t ∈ s, 0 < D t)
    (hD_deriv : ∀ t ∈ s, HasDerivAt D (k * (m : ℝ) * (genPolyT n C t) ^ (m : ℝ)) t)
    {t : ℝ} (ht : t ∈ s) :
    (genPolyT n C t * (D t) ^ (-1 / (m : ℝ))) ^ (m : ℝ) =
        (genPolyT n C t) ^ (m : ℝ) / D t ∧
      chainPoly k (m : ℝ) n (jetOf (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / (m : ℝ))) t) = 0 := by
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hu_smooth : ContDiffOn ℝ (n + 1) (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / (m : ℝ))) s :=
    (genPolyT_contDiff n C (n + 1)).contDiffOn.mul
      (hD_smooth.rpow contDiffOn_const fun τ hτ ↦ (hD_pos τ hτ).ne')
  have hu_rpow : ∀ τ ∈ s, (genPolyT n C τ * (D τ) ^ (-1 / (m : ℝ))) ^ (m : ℝ) =
      (genPolyT n C τ) ^ (m : ℝ) / D τ := fun τ hτ ↦ by
    rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow, ← Real.rpow_natCast ((D τ) ^ _),
      ← Real.rpow_mul (hD_pos τ hτ).le, show (-1 / (m : ℝ)) * (m : ℝ) = -1 by field_simp [hm_r],
      Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨hu_rpow t ht, ?_⟩
  rw [chainPoly_genSolution_step_aux k (m : ℝ) hm_r hn C hs_open (fun τ hτ ↦ (hD_pos τ hτ).ne')
    (fun τ hτ ↦ ((hD_deriv τ hτ).rpow_const (p := -1 / (m : ℝ))
      (Or.inl (hD_pos τ hτ).ne')).congr_deriv (by ring))
    (fun τ hτ ↦ by rw [← Real.rpow_add_one (hD_pos τ hτ).ne',
      show (-1 / (m : ℝ) - 1 + 1 : ℝ) = -1 / (m : ℝ) by ring]) hu_rpow
    (fun j' hj' t' ht' ↦ chainPoly_nat_succ_jetOf k m j' hs_open
      (hu_smooth.of_le (Nat.cast_le.mpr (by omega : j' + 1 ≤ n + 1))) ht')
    le_rfl ht, iteratedDeriv_genPolyT_top hn C t, zero_mul]

/-- **Theorem 3** for the Riccati chain (`m = 1`):
`u(t) = T_{n-1}(t) / D(t)` solves `P_n(u)(t) = 0` whenever `D'(t) = k * T_{n-1}(t)` and `D(t) ≠ 0`
on `s` (neither `0 < D(t)` nor `0 < T_{n-1}(t)` is needed). -/
theorem theorem3_generalSolution_riccati (k : ℝ) {n : ℕ} (hn : 1 ≤ n) (C : ℕ → ℝ)
    {s : Set ℝ} (hs_open : IsOpen s) {D : ℝ → ℝ}
    (hD_smooth : ContDiffOn ℝ (n + 1) D s) (hD_ne : ∀ t ∈ s, D t ≠ 0)
    (hD_deriv : ∀ t ∈ s, HasDerivAt D (k * genPolyT n C t) t) {t : ℝ} (ht : t ∈ s) :
    chainPoly k 1 n (jetOf (fun τ ↦ genPolyT n C τ / D τ) t) = 0 := by
  have hfn_inv : (fun τ ↦ (D τ) ^ (-1 / (1 : ℝ))) = fun τ ↦ (D τ)⁻¹ :=
    funext fun _ ↦ by rw [neg_div, div_one, Real.rpow_neg_one]
  have hfn_u : (fun τ ↦ genPolyT n C τ / D τ) =
      fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / (1 : ℝ)) :=
    funext fun τ ↦ by rw [neg_div, div_one, Real.rpow_neg_one, div_eq_mul_inv]
  have hu_smooth : ContDiffOn ℝ (n + 1) (fun τ ↦ genPolyT n C τ * (D τ) ^ (-1 / (1 : ℝ))) s :=
    (genPolyT_contDiff n C (n + 1)).contDiffOn.mul (hfn_inv ▸ hD_smooth.inv hD_ne)
  rw [hfn_u, chainPoly_genSolution_step_aux k 1 one_ne_zero hn C hs_open hD_ne
    (fun τ hτ ↦ by
      rw [hfn_inv]; refine ((hD_deriv τ hτ).inv (hD_ne τ hτ)).congr_deriv ?_
      rw [show (-1 / (1 : ℝ) - 1) = ((-2 : ℤ) : ℝ) by norm_num, rpow_int_eq, Real.rpow_one,
        _root_.zpow_neg, zpow_two]; field_simp [hD_ne τ hτ])
    (fun τ hτ ↦ by
      rw [show (-1 / (1 : ℝ) - 1) = ((-2 : ℤ) : ℝ) by norm_num, rpow_int_eq,
        show (-1 / (1 : ℝ)) = ((-1 : ℤ) : ℝ) by norm_num, rpow_int_eq]
      exact (zpow_add_one₀ (hD_ne τ hτ) (-2)).symm)
    (fun τ _ ↦ by
      rw [neg_div, div_one, Real.rpow_neg_one, Real.rpow_one, Real.rpow_one, div_eq_mul_inv])
    (fun j' hj' t' ht' ↦ by
      simpa only [Nat.cast_one] using chainPoly_nat_succ_jetOf k 1 j' hs_open
        (hu_smooth.of_le (Nat.cast_le.mpr (by omega : j' + 1 ≤ n + 1))) ht')
    le_rfl ht, iteratedDeriv_genPolyT_top hn C t, zero_mul]

private lemma theorem3_representation_polyS_aux (k m : ℝ) {n : ℕ} {s : Set ℝ} {φ : ℝ → ℝ}
    {t₀ : ℝ} (hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s,
      firstIntegral k m n r (jetOf φ t) = firstIntegral k m n r (jetOf φ t₀))
    (hconst_H : ∀ Q : ℝ → ℝ, (∀ t ∈ s, polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t ≠ 0) →
      (∀ t ∈ s, HasDerivAt Q ((polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t) ^ m) t) →
      ∀ t ∈ s,
        (φ t) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t) ^ m - k * m * Q t =
          (φ t₀) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t₀) ^ m -
            k * m * Q t₀)
    (hpow_ne : ∀ t ∈ s, polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t ≠ 0 →
      (φ t) ^ (-m) * (polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t) ^ m ≠ 0 ∧
        (polyS n (fun r ↦ firstIntegral k m n r (jetOf φ t₀)) t) ^ m ≠ 0 ∧
        (φ t) ^ (-m) * (φ t) ^ m = 1) :
    let c₀ := fun r ↦ firstIntegral k m n r (jetOf φ t₀)
    let c := fun r ↦ if r = 1 then (φ t₀) ^ (-m) * (polyS n c₀ t₀) ^ m else c₀ r
    (∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c r) ∧
      ∀ Q : ℝ → ℝ, (∀ t ∈ s, polyS n c t ≠ 0) →
        (∀ t ∈ s, HasDerivAt Q ((polyS n c t) ^ m) t) →
        ∀ t ∈ s, k * m * (Q t - Q t₀) + c 1 ≠ 0 ∧
          (φ t) ^ m = (polyS n c t) ^ m / (k * m * (Q t - Q t₀) + c 1) := by
  intro c₀ c
  have hc_eq : polyS n c = polyS n c₀ := polyS_eq_of_Icc c c₀ fun r hr ↦ by
    simp only [c, show r ≠ 1 by simp only [mem_Icc] at hr; omega, ↓reduceIte]
  refine ⟨fun r hr t ht ↦ ?_, fun Q hS0 hQ ↦ ?_⟩
  · simp only [c, show r ≠ 1 by simp only [mem_Icc] at hr; omega, ↓reduceIte]
    exact hlevel r hr t ht
  · rw [hc_eq] at hS0 hQ ⊢; intro t ht
    have hHt := hconst_H Q hS0 hQ t ht
    have hdenom : k * m * (Q t - Q t₀) + c 1 = (φ t) ^ (-m) * (polyS n c₀ t) ^ m := by
      simp only [c, ↓reduceIte]; linarith
    obtain ⟨_, hS_ne, hphi_inv⟩ := hpow_ne t ht (hS0 t ht)
    refine ⟨by rwa [hdenom], ?_⟩
    rw [hdenom, mul_comm ((φ t) ^ (-m)), ← div_div, div_self hS_ne, div_eq_mul_inv, one_mul,
      eq_inv_of_mul_eq_one_right hphi_inv]

private lemma theorem3_one_H_const_aux (k m : ℝ) {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsPreconnected s) {φ Q : ℝ → ℝ} (c : ℕ → ℝ)
    (hP1 : ∀ τ ∈ s, chainPoly k m 1 (jetOf φ τ) = 0)
    (hd_phi : ∀ τ ∈ s, HasDerivAt (fun x ↦ (φ x) ^ (-m)) ((-m) * (φ τ) ^ (-m - 1) * deriv φ τ) τ)
    (hpow : ∀ τ ∈ s, (φ τ) ^ (-m - 1) * ((φ τ) ^ m * φ τ) = 1)
    (hQ : ∀ τ ∈ s, HasDerivAt Q ((polyS 1 c τ) ^ m) τ) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (φ t₁) ^ (-m) * (polyS 1 c t₁) ^ m - k * m * Q t₁ =
      (φ t₂) ^ (-m) * (polyS 1 c t₂) ^ m - k * m * Q t₂ := by
  let H : ℝ → ℝ := fun τ ↦ (φ τ) ^ (-m) * (polyS 1 c τ) ^ m - k * m * Q τ
  have hH_deriv : ∀ τ ∈ s, HasDerivAt H 0 τ := fun τ hτ ↦ by
    have h1 := hP1 τ hτ
    rw [chainPoly_succ, chainPoly_zero, totalDeriv_jetU (le_refl 0), jetU_jetOf, jetU_jetOf,
      show (0 + 1 : ℕ) = 1 from rfl, iteratedDeriv_one, iteratedDeriv_zero] at h1
    have hd_S : HasDerivAt (fun x ↦ (polyS 1 c x) ^ m) 0 τ := by
      simpa only [polyS_one, Real.one_rpow] using hasDerivAt_const τ (1 : ℝ)
    convert ((hd_phi τ hτ).mul hd_S).sub ((hQ τ hτ).const_mul (k * m)) using 1
    rw [show deriv φ τ = -k * (φ τ) ^ m * φ τ by linarith, polyS_one, Real.one_rpow,
      mul_zero, add_zero, mul_one]; have hp := hpow τ hτ; linear_combination -(k * m) * hp
  exact hs_open.is_const_of_deriv_eq_zero (f := H) hs_conn
    (fun τ hτ ↦ (hH_deriv τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ ↦ (hH_deriv τ hτ).deriv) ht₁ ht₂

/-- **Theorem 3 (Eq. (39))**: for `n ≥ 1` and `φ > 0` solving `P_n = 0` with
`P_{n-1} ≠ 0`, `S_{n-1} > 0`, `(φ(t))^m = (S_{n-1}(t))^m / (k * m * (Q(t) - Q(t₀)) + c_{(n;1)})`. -/
theorem theorem3_solution_representation (k m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s) (hu0 : ∀ t ∈ s, 0 < φ t)
    (hPn1 : ∀ t ∈ s, chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k m n (jetOf φ t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∃ c : ℕ → ℝ,
      (∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c r) ∧
      ∀ Q : ℝ → ℝ, (∀ t ∈ s, 0 < polyS n c t) →
        (∀ t ∈ s, HasDerivAt Q ((polyS n c t) ^ m) t) →
        ∀ t ∈ s, k * m * (Q t - Q t₀) + c 1 ≠ 0 ∧
          (φ t) ^ m = (polyS n c t) ^ m / (k * m * (Q t - Q t₀) + c 1) := by
  let c₀ : ℕ → ℝ := fun r ↦ firstIntegral k m n r (jetOf φ t₀)
  have hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c₀ r := fun r hr t ht ↦
    firstIntegral_const_on_solution k m (by have := (mem_Icc.mp hr).1; omega)
      (mem_Icc.mp hr).2 hs_open hs_conn hφ hu0 hPn1 hPn ht ht₀
  let c : ℕ → ℝ := fun r ↦ if r = 1 then (φ t₀) ^ (-m) * (polyS n c₀ t₀) ^ m else c₀ r
  have hc_eq : polyS n c = polyS n c₀ := polyS_eq_of_Icc c c₀ fun r hr ↦ by
    simp only [c, show r ≠ 1 by simp only [mem_Icc] at hr; omega, ↓reduceIte]
  refine ⟨c, fun r hr t ht ↦ ?_, fun Q hS0 hQ ↦ ?_⟩
  · simp only [c, show r ≠ 1 by simp only [mem_Icc] at hr; omega, ↓reduceIte]
    exact hlevel r hr t ht
  · rw [hc_eq] at hS0
    refine (theorem3_representation_polyS_aux k m hlevel (fun Q' hS_ne hQ' t ht ↦ ?_)
      (fun t ht _ ↦ ⟨(mul_pos (Real.rpow_pos_of_pos (hu0 t ht) _)
          (Real.rpow_pos_of_pos (hS0 t ht) _)).ne', (Real.rpow_pos_of_pos (hS0 t ht) _).ne',
        by rw [← Real.rpow_add (hu0 t ht), neg_add_cancel, Real.rpow_zero]⟩)).2
      Q (fun t ht ↦ by rw [hc_eq]; exact (hS0 t ht).ne') hQ
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · exact theorem3_one_H_const_aux k m hs_open hs_conn c₀ hPn
        (fun τ hτ ↦ (((hφ.contDiffAt (hs_open.mem_nhds hτ)).differentiableAt (by simp)
          ).hasDerivAt.rpow_const (p := -m) (Or.inl (hu0 τ hτ).ne')).congr_deriv (by ring))
        (fun τ hτ ↦ by rw [mul_left_comm, ← Real.rpow_add_one (hu0 τ hτ).ne',
          show (-m - 1 + 1 : ℝ) = -m by ring, ← Real.rpow_add (hu0 τ hτ), add_neg_cancel,
          Real.rpow_zero]) hQ' ht ht₀
    · exact auxiliaryFirstIntegralH_const k m hn2 c₀ hs_open hs_conn
        (hφ.of_le (Nat.cast_le.mpr (by omega : 1 ≤ n))) hu0 hS0 hQ'
        (fun τ hτ ↦ auxiliary_ode_on_levelSet k m hn2 c₀ hs_open hφ hu0 hPn1 hS_ne hlevel hτ)
        ht ht₀

private lemma genPolyT_eq_factorial_mul_unsignedPolyS {n : ℕ} (_hn : 1 ≤ n) (c : ℕ → ℝ) (C₁ : ℝ) :
    let C : ℕ → ℝ := fun r ↦ if r = 1 then C₁
      else (-1 : ℝ) ^ (r + 1) * (((n - 1).factorial : ℕ) : ℝ) /
        (((n - r).factorial : ℕ) : ℝ) * c r
    ∀ t : ℝ, genPolyT n C t = (((n - 1).factorial : ℕ) : ℝ) * unsignedPolyS n c t := by
  intro C t; rw [genPolyT_def, unsignedPolyS_eq_sum, mul_add, mul_sum]; congr 1
  · field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))]
  · refine sum_congr rfl fun r hr ↦ ?_
    simp only [C, show r ≠ 1 by simp only [mem_Icc] at hr; omega, ↓reduceIte]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))]

/-- **Theorem 3 (Eqs. (39)–(41))**: representation via `T_{n-1}(t)` for
`m : ℝ` and `n ≥ 1` using `σ_n T_{n-1}(t) = (n - 1)! S_{n-1}(t)`
(handling `σ_n = -1` for `n = 3, 4`). -/
theorem theorem3_solution_representation_genPolyT (k m : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s) (hu0 : ∀ t ∈ s, 0 < φ t)
    (hPn1 : ∀ t ∈ s, chainPoly k m (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k m n (jetOf φ t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∃ C c : ℕ → ℝ,
      (∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k m n r (jetOf φ t) = c r) ∧
      (∀ t : ℝ, genPolyT n C t = (((n - 1).factorial : ℕ) : ℝ) * unsignedPolyS n c t) ∧
      (∀ t : ℝ, sigmaSign n * genPolyT n C t = (((n - 1).factorial : ℕ) : ℝ) * polyS n c t) ∧
      ∀ Q : ℝ → ℝ, (∀ t ∈ s, 0 < sigmaSign n * genPolyT n C t) →
        (∀ t ∈ s, HasDerivAt Q ((sigmaSign n * genPolyT n C t) ^ m) t) →
        ∀ t ∈ s, k * m * (Q t - Q t₀) + C 1 ≠ 0 ∧
          (φ t) ^ m = (sigmaSign n * genPolyT n C t) ^ m / (k * m * (Q t - Q t₀) + C 1) := by
  obtain ⟨c, hlevel, hrep⟩ :=
    theorem3_solution_representation k m hn hs_open hs_conn hφ hu0 hPn1 hPn ht₀
  let fac : ℝ := (((n - 1).factorial : ℕ) : ℝ)
  have hfac_pos : 0 < fac := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let C : ℕ → ℝ := fun r ↦ if r = 1 then fac ^ m * c 1
    else (-1 : ℝ) ^ (r + 1) * fac / (((n - r).factorial : ℕ) : ℝ) * c r
  have hT_u := genPolyT_eq_factorial_mul_unsignedPolyS hn c (fac ^ m * c 1)
  have hT_S : ∀ t : ℝ, sigmaSign n * genPolyT n C t = fac * polyS n c t := fun t ↦ by
    rw [hT_u, polyS_eq_sigmaSign_mul_unsignedPolyS]; dsimp only [fac]; ring
  refine ⟨C, c, hlevel, hT_u, hT_S, fun Q hT_pos hQ t ht ↦ ?_⟩
  have hS_pos : ∀ τ ∈ s, 0 < polyS n c τ := fun τ hτ ↦
    pos_of_mul_pos_right (by rw [← hT_S τ]; exact hT_pos τ hτ) hfac_pos.le
  have hfac_pow_pos : 0 < fac ^ m := Real.rpow_pos_of_pos hfac_pos m
  obtain ⟨hd_ne, hphi⟩ := hrep (fun τ ↦ Q τ / fac ^ m) hS_pos (fun τ hτ ↦ by
    convert (hQ τ hτ).div_const (fac ^ m) using 1
    rw [hT_S τ, Real.mul_rpow hfac_pos.le (hS_pos τ hτ).le]; field_simp [hfac_pow_pos.ne']) t ht
  have hdenom : k * m * (Q t - Q t₀) + C 1 =
      fac ^ m * (k * m * (Q t / fac ^ m - Q t₀ / fac ^ m) + c 1) := by
    simp only [C, ↓reduceIte]; field_simp [hfac_pow_pos.ne']
  refine ⟨by rw [hdenom]; exact mul_ne_zero hfac_pow_pos.ne' hd_ne, ?_⟩
  rw [hdenom, hT_S t, Real.mul_rpow hfac_pos.le (hS_pos t ht).le, hphi]
  field_simp [hfac_pow_pos.ne']

/-- **Theorem 3 (Eqs. (39)–(41))** for `m : ℤ` and `n ≥ 1` on
`{φ ≠ 0, P_{n-1} ≠ 0, S_{n-1} ≠ 0}` (no positivity required, `C_1 = (σ_n (n - 1)!)^m c_{(n;1)}`). -/
theorem theorem3_solution_representation_int (k : ℝ) (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ n φ s) (hu0 : ∀ t ∈ s, φ t ≠ 0)
    (hPn1 : ∀ t ∈ s, chainPoly k (m : ℝ) (n - 1) (jetOf φ t) ≠ 0)
    (hPn : ∀ t ∈ s, chainPoly k (m : ℝ) n (jetOf φ t) = 0) {t₀ : ℝ} (ht₀ : t₀ ∈ s) :
    ∃ C c : ℕ → ℝ,
      (∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k (m : ℝ) n r (jetOf φ t) = c r) ∧
      (∀ t : ℝ, genPolyT n C t = (((n - 1).factorial : ℕ) : ℝ) * unsignedPolyS n c t) ∧
      (∀ Q : ℝ → ℝ, (∀ t ∈ s, polyS n c t ≠ 0) →
        (∀ t ∈ s, HasDerivAt Q ((polyS n c t) ^ (m : ℝ)) t) →
        ∀ t ∈ s, k * (m : ℝ) * (Q t - Q t₀) + c 1 ≠ 0 ∧
          (φ t) ^ (m : ℝ) = (polyS n c t) ^ (m : ℝ) / (k * (m : ℝ) * (Q t - Q t₀) + c 1)) ∧
      (∀ Q : ℝ → ℝ, (∀ t ∈ s, genPolyT n C t ≠ 0) →
        (∀ t ∈ s, HasDerivAt Q ((genPolyT n C t) ^ (m : ℝ)) t) →
        ∀ t ∈ s, k * (m : ℝ) * (Q t - Q t₀) + C 1 ≠ 0 ∧
          (φ t) ^ (m : ℝ) = (genPolyT n C t) ^ (m : ℝ) / (k * (m : ℝ) * (Q t - Q t₀) + C 1)) := by
  let c₀ : ℕ → ℝ := fun r ↦ firstIntegral k (m : ℝ) n r (jetOf φ t₀)
  have hlevel : ∀ r ∈ Icc 2 n, ∀ t ∈ s, firstIntegral k (m : ℝ) n r (jetOf φ t) = c₀ r :=
    fun r hr t ht ↦ firstIntegral_const_on_solution_int k m
      (by have := (mem_Icc.mp hr).1; omega) (mem_Icc.mp hr).2 hs_open hs_conn hφ hu0 hPn1 hPn ht ht₀
  have haux := theorem3_representation_polyS_aux k (m : ℝ) hlevel
    (fun Q hS_ne hQ t ht ↦ by
      rcases Nat.eq_or_lt_of_le hn with rfl | hn2
      · exact theorem3_one_H_const_aux k (m : ℝ) hs_open hs_conn c₀ hPn
          (fun τ hτ ↦ by
            have hd : HasDerivAt (fun x ↦ (φ x) ^ (-m))
                (-(m : ℝ) * (φ τ) ^ (-(m : ℝ) - 1) * deriv φ τ) τ :=
              ((hasDerivAt_zpow (-m) (φ τ) (Or.inl (hu0 τ hτ))).comp τ
                ((hφ.contDiffAt (hs_open.mem_nhds hτ)).differentiableAt
                  (by simp)).hasDerivAt).congr_deriv (by rw [Int.cast_neg, rpow_neg_int_sub_one])
            simpa only [← rpow_neg_int_eq] using hd)
          (fun τ hτ ↦ by
            rw [mul_left_comm, rpow_neg_int_sub_one, rpow_int_eq, ← zpow_add_one₀ (hu0 τ hτ),
              show -m - 1 + 1 = -m by ring, ← zpow_add₀ (hu0 τ hτ), add_neg_cancel, zpow_zero])
          hQ ht ht₀
      · exact auxiliaryFirstIntegralH_int_const k m hn2 c₀ hs_open hs_conn
          (hφ.of_le (Nat.cast_le.mpr (by omega : 1 ≤ n))) hu0 hS_ne hQ
          (fun τ hτ ↦ auxiliary_ode_on_levelSet_int k m hn2 c₀ hs_open hφ hu0 hPn1 hS_ne hlevel hτ)
          ht ht₀)
    (fun t ht hSt ↦ ⟨mul_ne_zero (by rw [rpow_neg_int_eq]; exact zpow_ne_zero _ (hu0 t ht))
      (by rw [rpow_int_eq]; exact zpow_ne_zero _ hSt),
      by rw [rpow_int_eq]; exact zpow_ne_zero _ hSt,
      by rw [rpow_neg_int_eq, rpow_int_eq, ← zpow_add₀ (hu0 t ht), neg_add_cancel, zpow_zero]⟩)
  let c : ℕ → ℝ := fun r ↦ if r = 1 then (φ t₀) ^ (-(m : ℝ)) * (polyS n c₀ t₀) ^ (m : ℝ) else c₀ r
  let fac : ℝ := (((n - 1).factorial : ℕ) : ℝ)
  let α : ℝ := (sigmaSign n * fac) ^ m
  have hα_ne : α ≠ 0 := zpow_ne_zero m
    (mul_ne_zero (sigmaSign_ne_zero n) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  let C : ℕ → ℝ := fun r ↦ if r = 1 then α * c 1
    else (-1 : ℝ) ^ (r + 1) * fac / (((n - r).factorial : ℕ) : ℝ) * c r
  have hT_u := genPolyT_eq_factorial_mul_unsignedPolyS hn c (α * c 1)
  have hT_S : ∀ t : ℝ, genPolyT n C t = sigmaSign n * fac * polyS n c t := fun t ↦ by
    rw [hT_u, polyS_eq_sigmaSign_mul_unsignedPolyS]; dsimp only [fac]
    rw [show sigmaSign n * ↑(n - 1).factorial * (sigmaSign n * unsignedPolyS n c t) =
        sigmaSign n * sigmaSign n * (↑(n - 1).factorial * unsignedPolyS n c t) by ring,
      sigmaSign_mul_self, one_mul]
  refine ⟨C, c, haux.1, hT_u, haux.2, fun Q hT_ne hQ t ht ↦ ?_⟩
  have hT_pow : ∀ τ : ℝ, (genPolyT n C τ) ^ (m : ℝ) = α * (polyS n c τ) ^ (m : ℝ) := fun τ ↦ by
    rw [hT_S τ, rpow_int_eq, rpow_int_eq, mul_zpow]
  obtain ⟨hd_ne, hphi⟩ := haux.2 (fun τ ↦ Q τ / α)
    (fun τ hτ ↦ right_ne_zero_of_mul (by rw [← hT_S τ]; exact hT_ne τ hτ))
    (fun τ hτ ↦ by
      convert (hQ τ hτ).div_const α using 1
      rw [hT_pow τ]; dsimp only [c, c₀]; field_simp [hα_ne]) t ht
  dsimp only [c₀] at hd_ne hphi
  have hdenom : k * (m : ℝ) * (Q t - Q t₀) + C 1 = α * (k * (m : ℝ) * (Q t / α - Q t₀ / α) + c 1) :=
    by simp only [C, ↓reduceIte]; field_simp [hα_ne]
  refine ⟨by rw [hdenom]; exact mul_ne_zero hα_ne hd_ne, ?_⟩
  rw [hdenom, hT_pow t, show (φ t) ^ (m : ℝ) =
      (polyS n c t) ^ (m : ℝ) / (k * (m : ℝ) * (Q t / α - Q t₀ / α) + c 1) from hphi]
  field_simp [hα_ne]

/-! ### Non-Vacuity Witness for Section 4 and Theorem 3 -/

private lemma witness_power_solution (n : ℕ) (hn : 2 ≤ n) (nR : ℝ) (hnR : (n : ℝ) = nR) :
    ContDiffOn ℝ n (fun t : ℝ ↦ nR / t) (Set.Ioi 0) ∧ (∀ t ∈ Set.Ioi 0, 0 < nR / t) ∧
    (∀ t ∈ Set.Ioi 0, chainPoly 1 1 (n - 1) (jetOf (fun τ : ℝ ↦ nR / τ) t) ≠ 0) ∧
    (∀ t ∈ Set.Ioi 0, chainPoly 1 1 n (jetOf (fun τ : ℝ ↦ nR / τ) t) = 0) ∧
    (∀ j ≤ n - 1, chainPoly 1 1 j (jetOf (fun τ : ℝ ↦ nR / τ) 1) =
      (((n - 1).descFactorial j : ℕ) : ℝ) * nR) := by
  subst hnR; let D : ℝ → ℝ := fun t ↦ t ^ n / (n : ℝ); let u : ℝ → ℝ := fun t ↦ (n : ℝ) / t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hD_cd : ContDiffOn ℝ (n + 1) D (Set.Ioi 0) :=
    (((contDiff_id (𝕜 := ℝ)).pow n).div_const (n : ℝ)).contDiffOn
  have hT_eq : genPolyT n (fun _ ↦ 0) = fun t ↦ t ^ (n - 1) := by ext t; simp [genPolyT_def]
  have hu_eq : (fun τ ↦ genPolyT n (fun _ ↦ 0) τ * (D τ) ^ (-1 / (1 : ℝ))) = u := by
    ext τ; by_cases hτ : τ = 0
    · subst hτ; simp [D, u, show n ≠ 0 by omega]
    · simp only [hT_eq, D, u, div_one, Real.rpow_neg_one, inv_div]
      rw [show τ ^ n = τ ^ (n - 1) * τ by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]
      field_simp [hτ, pow_ne_zero (n - 1) hτ]
  have hstep : ∀ j ≤ n, ∀ t ∈ Set.Ioi (0 : ℝ),
      chainPoly 1 1 j (jetOf u t) = iteratedDeriv j (genPolyT n (fun _ ↦ 0)) t * (D t)⁻¹ := by
    intro j hj t ht
    have h := chainPoly_genSolution_step 1 1 one_ne_zero (by omega : 1 ≤ n) (fun _ ↦ 0) isOpen_Ioi
      hD_cd (fun τ hτ ↦ div_pos (pow_pos hτ n) hn_pos)
      (fun τ hτ ↦ by rw [hT_eq]; exact pow_pos hτ (n - 1))
      (fun τ _ ↦ by
        dsimp only [D]; refine ((hasDerivAt_pow n τ).div_const (n : ℝ)).congr_deriv ?_
        rw [hT_eq, Real.rpow_one]; field_simp [hn_pos.ne']) hj ht
    rw [hu_eq] at h; simpa only [neg_div, div_one, Real.rpow_neg_one] using h
  refine ⟨((contDiffOn_const.div contDiffOn_id fun _ ht ↦ ne_of_gt ht)).of_le le_top,
    fun t ht ↦ div_pos hn_pos ht, fun t ht ↦ ?_, fun t ht ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hstep (n - 1) (by omega) t ht, hT_eq, iteratedDeriv_pow, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (inv_ne_zero (div_pos (pow_pos ht n) hn_pos).ne')
  · rw [hstep n le_rfl t ht, iteratedDeriv_genPolyT_top (by omega) (fun _ ↦ 0) t, zero_mul]
  · rw [hstep j (by omega) 1 (Set.mem_Ioi.mpr one_pos), hT_eq, iteratedDeriv_pow]; simp [D]

/-- Non-vacuity witness for Section 4 and Theorem 3:
exhibits `u_2(t) = 2 / t` (`n = 2`, `σ_2 = 1`, `S_1 > 0`) and `u_3(t) = 3 / t` (`n = 3`, `σ_3 = -1`,
`S_2 < 0 < σ_3 S_2`) on `Ioi 0` satisfying constancy of `I_{(n;1)}`, nonvanishing of
`det completeSubJacobianM`, and full Jacobian row linear independence. -/
theorem theorem3_witness :
    (∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Set.Ioi 0) ∧ (∀ t ∈ Set.Ioi 0, 0 < u t) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 1 (jetOf u t) ≠ 0) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 2 (jetOf u t) = 0) ∧
      (∀ t ∈ Set.Ioi 0, 0 < polyS 2 (fun r ↦ firstIntegral 1 1 2 r (jetOf u 1)) t) ∧
      (∀ t ∈ Set.Ioi 0,
        completeFirstIntegral1 1 1 2 1 (jetOf u t) = completeFirstIntegral1 1 1 2 1 (jetOf u 1)) ∧
      det (completeSubJacobianM 1 1 2 1 (jetOf u 1)) ≠ 0 ∧
      LinearIndependent ℝ (fun a : Fin 2 ↦ completeFullJacobianM 1 1 2 1 (jetOf u 1) a)) ∧
    (∃ u₃ : ℝ → ℝ, ContDiffOn ℝ 3 u₃ (Set.Ioi 0) ∧ (∀ t ∈ Set.Ioi 0, u₃ t ≠ 0) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 2 (jetOf u₃ t) ≠ 0) ∧
      (∀ t ∈ Set.Ioi 0, chainPoly 1 1 3 (jetOf u₃ t) = 0) ∧
      (∀ t ∈ Set.Ioi 0, polyS 3 (fun r ↦ firstIntegral 1 1 3 r (jetOf u₃ 1)) t < 0 ∧
        0 < unsignedPolyS 3 (fun r ↦ firstIntegral 1 1 3 r (jetOf u₃ 1)) t) ∧
      (∀ t ∈ Set.Ioi 0, completeFirstIntegral1 1 1 3 1 (jetOf u₃ t) =
        completeFirstIntegral1 1 1 3 1 (jetOf u₃ 1)) ∧
      det (completeSubJacobianM 1 1 3 1 (jetOf u₃ 1)) ≠ 0 ∧
      LinearIndependent ℝ (fun a : Fin 3 ↦ completeFullJacobianM 1 1 3 1 (jetOf u₃ 1) a)) := by
  have ht1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  let u₂ : ℝ → ℝ := fun τ ↦ 2 / τ; let u₃ : ℝ → ℝ := fun τ ↦ 3 / τ
  obtain ⟨hu2_cd, hu2_pos, hP2_1, hP2_2, hP2_at1⟩ :=
    witness_power_solution 2 (by omega) 2 (by norm_num)
  obtain ⟨hu3_cd, hu3_pos, hP3_2, hP3_3, hP3_at1⟩ :=
    witness_power_solution 3 (by omega) 3 (by norm_num)
  have hc2_2 : firstIntegral 1 1 2 2 (jetOf u₂ 1) = 0 := by
    rw [firstIntegral_eq_div_chainPoly, show (2 - 1 : ℕ) = 1 by rfl, symPolyH_def,
      show Icc 1 2 = {1, 2} by decide, sum_pair (by decide), hP2_at1 1 (by omega),
      hP2_at1 0 (by omega)]; simp [jetT_jetOf]; norm_num
  have hS2_pos : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 < polyS 2 (fun r ↦ firstIntegral 1 1 2 r (jetOf u₂ 1)) t := fun t ht ↦ by
    rw [polyS_def, sigmaSign_two, show Icc 2 2 = {2} by decide, sum_singleton, hc2_2]
    simpa using ht
  have hS2_uIcc : ∀ τ ∈ Set.uIcc (1 : ℝ) (jetT (jetOf u₂ 1)),
      0 < polyS 2 (fun r ↦ firstIntegral 1 1 2 r (jetOf u₂ 1)) τ := fun τ hτ ↦ by
    simp only [jetT_jetOf, Set.uIcc_self, Set.mem_singleton_iff] at hτ; exact hτ ▸ hS2_pos 1 ht1
  have hu2_1 : 0 < jetU 0 (jetOf u₂ 1) := by rw [jetU_jetOf]; exact hu2_pos 1 ht1
  have hu3_ne : ∀ t ∈ Set.Ioi (0 : ℝ), u₃ t ≠ 0 := fun t ht ↦ (hu3_pos t ht).ne'
  have hc3_23 : firstIntegral 1 1 3 2 (jetOf u₃ 1) = 0 ∧
      firstIntegral 1 1 3 3 (jetOf u₃ 1) = 0 := by
    refine ⟨?_, ?_⟩ <;>
      rw [firstIntegral_eq_div_chainPoly, show (3 - 1 : ℕ) = 2 by rfl, symPolyH_def]
    · rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide), hP3_at1 2 (by omega),
        hP3_at1 1 (by omega)]; simp [jetT_jetOf]; norm_num
    · rw [show Icc 1 3 = {1, 2, 3} by decide, sum_insert (by decide), sum_pair (by decide),
        hP3_at1 2 (by omega), hP3_at1 1 (by omega), hP3_at1 0 (by omega)]
      simp [jetT_jetOf]; norm_num
  have hS3_sign : ∀ t ∈ Set.Ioi (0 : ℝ),
      polyS 3 (fun r ↦ firstIntegral 1 1 3 r (jetOf u₃ 1)) t < 0 ∧
        0 < unsignedPolyS 3 (fun r ↦ firstIntegral 1 1 3 r (jetOf u₃ 1)) t := fun t ht ↦ by
    have hS3_eq : polyS 3 (fun r ↦ firstIntegral 1 1 3 r (jetOf u₃ 1)) t = -(t ^ 2 / 2) := by
      rw [polyS_def, sigmaSign_three, show Icc 2 3 = {2, 3} by decide, sum_pair (by decide),
        hc3_23.1, hc3_23.2]; norm_num
    rw [unsignedPolyS_def, sigmaSign_three, hS3_eq]; have := pow_pos ht 2; constructor <;> linarith
  have hu3_1 : jetU 0 (jetOf u₃ 1) ≠ 0 := by rw [jetU_jetOf, iteratedDeriv_zero]; exact hu3_ne 1 ht1
  have hS3_uIcc_int : ∀ τ ∈ Set.uIcc (1 : ℝ) (jetT (jetOf u₃ 1)),
      polyS 3 (fun r ↦ firstIntegral 1 ((1 : ℤ) : ℝ) 3 r (jetOf u₃ 1)) τ ≠ 0 := fun τ hτ ↦ by
    simp only [jetT_jetOf, Set.uIcc_self, Set.mem_singleton_iff, Int.cast_one] at hτ ⊢
    exact hτ ▸ (hS3_sign 1 ht1).1.ne
  refine ⟨⟨u₂, hu2_cd, hu2_pos, hP2_1, hP2_2, hS2_pos,
      fun t ht ↦ completeFirstIntegral1_const_on_solution 1 1 (n := 2) (by omega) isOpen_Ioi
        isPreconnected_Ioi hu2_cd hu2_pos hP2_1 hP2_2 ht1 hS2_pos ht ht1, ?_,
      linearIndependent_completeFullJacobianM 1 1 one_ne_zero (n := 2) (by omega) 1 hu2_1
        (hP2_1 1 ht1) hS2_uIcc⟩,
    ⟨u₃, hu3_cd, hu3_ne, hP3_2, hP3_3, hS3_sign, fun t ht ↦ ?_, ?_, ?_⟩⟩
  · rw [det_completeSubJacobianM 1 1 (n := 2) (by omega) 1 hu2_1 (hP2_1 1 ht1) hS2_uIcc]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hu2_1 _).ne')
      (Real.rpow_pos_of_pos (hS2_pos 1 ht1) _).ne') (pow_ne_zero _ (hP2_1 1 ht1))
  · simpa only [Int.cast_one] using completeFirstIntegral1_int_const_on_solution 1 (1 : ℤ)
      (n := 3) (by omega) isOpen_Ioi isPreconnected_Ioi hu3_cd hu3_ne (by simpa using hP3_2)
      (by simpa using hP3_3) ht1 (by simpa using fun τ hτ ↦ (hS3_sign τ hτ).1.ne) ht ht1
  · have h := det_completeSubJacobianM_int 1 (1 : ℤ) (n := 3) (by omega) 1 hu3_1
      (by simpa using hP3_2 1 ht1) hS3_uIcc_int
    simp only [Int.cast_one, Real.rpow_one, Real.rpow_neg_one] at h; rw [h]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hu3_1))
      (hS3_sign 1 ht1).1.ne) (pow_ne_zero _ (hP3_2 1 ht1))
  · simpa only [Int.cast_one] using linearIndependent_completeFullJacobianM_int 1 (1 : ℤ)
      (n := 3) one_ne_zero (by omega) 1 hu3_1 (by simpa using hP3_2 1 ht1) hS3_uIcc_int
end Papers.arxiv_2104_04800
