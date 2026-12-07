module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, "Fourier majorants
   that match norms", arXiv:2105.11642, https://arxiv.org/abs/2105.11642. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2105_11642.DiscreteConvolution

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Noncommutative Discrete Groups and Trace Ideals (Remarks 4.4–4.6)

This module formalizes Remarks 4.4–4.6 of John J. F. Fournier, *Fourier majorants that match
norms* (`arXiv:2105.11642`):

1. **Remark 4.6**: the Schatten $C_{2j}$ trace Hölder inequality
   $\left|\mathrm{Tr}\!\left(K^H (A A^H)^{j-1} A\right)\right| \le
   \left(\mathrm{Tr}\!\left((K^H K)^j\right)\right)^{1/(2j)}
   \left(\mathrm{Tr}\!\left((A^H A)^j\right)\right)^{(2j-1)/(2j)}$ for complex matrices.
   (See `Papers.arxiv_2105_11642.TraceIdeals` for the arbitrary-Hilbert-space trace
   Hölder and derivative results and `Papers.arxiv_2105_11642.MatrixMajorant` for the
   finite-matrix Schatten-$C_{2j}$ majorant theorem.)
2. **Remarks 4.4–4.5**: the
   convolution Hölder inequality
   $\left|\left[\tilde k * (a * \tilde a)^{*(j-1)} * a\right](1)\right| \le
   \left[(\tilde k * k)^{*j}(1)\right]^{1/(2j)}
   \left[(\tilde a * a)^{*j}(1)\right]^{(2j-1)/(2j)}$ on any discrete group $\Gamma$ (abelian or
   not) and its specialization to `AddMonoidAlgebra ℂ ℤ`.
3. **Remark 4.5**: full extension of Theorem 4.2
   to `MonoidAlgebra ℂ Γ` for every discrete group $\Gamma$, abelian or not, proved directly via
   the derivative formula of Remark 4.3 (`hasDerivAt_groupGramPow_one`) and the discrete-group
   convolution Hölder inequality (`convolution_hoelder_group`).

## Main declarations

* `Papers.arxiv_2105_11642.schatten_trace_hoelder`: Remark 4.6.
* `Papers.arxiv_2105_11642.convolution_hoelder_group`,
  `Papers.arxiv_2105_11642.convolution_hoelder_int`: Remarks 4.4–4.5.
* `Papers.arxiv_2105_11642.theorem_light_group`: Remark 4.5.

## Source correspondence

* `main.tex`: Section 4, Remarks 4.4 (`main.tex:1270-1344`), 4.5 (`main.tex:1346-1368`),
  and 4.6 (`main.tex:1370-1374`).

## Formalization Notes

None.
-/

public section

open Complex Filter Matrix Set Topology
open scoped ComplexConjugate ComplexOrder CStarAlgebra ENNReal Finset Matrix NNReal

namespace Papers.arxiv_2105_11642

/-! ### Part 1: Spectral Helpers and Schatten $C_{2j}$ Trace Hölder Inequality (Remark 4.6) -/

section TraceIdeals

private lemma matrix_mul_conjTranspose_pow_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (k : ℕ) :
    (A * Aᴴ) ^ k * A = A * (Aᴴ * A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc (A * Aᴴ) ^ (k + 1) * A
          = ((A * Aᴴ) ^ k * (A * Aᴴ)) * A := by rw [pow_succ]
        _ = ((A * Aᴴ) ^ k * A) * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
        _ = (A * (Aᴴ * A) ^ k) * (Aᴴ * A) := by rw [ih]
        _ = A * ((Aᴴ * A) ^ k * (Aᴴ * A)) := by simp only [Matrix.mul_assoc]
        _ = A * (Aᴴ * A) ^ (k + 1) := by rw [← pow_succ]

private lemma hermitian_spectral_pow {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ k : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = H ^ k := by
  have hspec : (hH.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ = H := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs.symm
  have hUU : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  induction k with
  | zero =>
      simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
      exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  | succ k ih =>
      have hdiag : Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) =
          Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ k : ℝ) : ℂ)) *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; push_cast; rw [pow_succ]
      calc (hH.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) *
            (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ
          = (hH.eigenvectorUnitary : Matrix n n ℂ) *
              (Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ k : ℝ) : ℂ)) *
                ((hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
                  (hH.eigenvectorUnitary : Matrix n n ℂ) *
                  Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)))) *
              (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
              rw [hUU, Matrix.one_mul, hdiag]
        _ = ((hH.eigenvectorUnitary : Matrix n n ℂ) *
              Matrix.diagonal (fun i ↦ ((hH.eigenvalues i ^ k : ℝ) : ℂ)) *
              (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) *
              ((hH.eigenvectorUnitary : Matrix n n ℂ) *
                Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) *
                (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = H ^ (k + 1) := by rw [ih, hspec, ← pow_succ]

private lemma hermitian_trace_pow_re {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (k : ℕ) :
    (Matrix.trace (H ^ k)).re = ∑ i : n, hH.eigenvalues i ^ k := by
  have hUU : (hH.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [← hermitian_spectral_pow hH k, Matrix.trace_mul_cycle, hUU, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- **Remark 4.6**: Schatten $C_{2j}$ trace Hölder inequality for complex
matrices $A, K \in M_n(\mathbb{C})$ and any integer $j \ge 1$:
$$\left|\mathrm{Tr}\!\left(K^H (A A^H)^{j-1} A\right)\right| \le
\left(\mathrm{Tr}\!\left((K^H K)^j\right)\right)^{1/(2j)}
\left(\mathrm{Tr}\!\left((A^H A)^j\right)\right)^{(2j-1)/(2j)}.$$ -/
theorem schatten_trace_hoelder {n : Type*} [Fintype n] [DecidableEq n] {j : ℕ} (hj : 1 ≤ j)
    (A K : Matrix n n ℂ) :
    ‖Matrix.trace (Kᴴ * (A * Aᴴ) ^ (j - 1) * A)‖ ≤
      ((Matrix.trace ((Kᴴ * K) ^ j)).re) ^ (1 / (2 * (j : ℝ))) *
        ((Matrix.trace ((Aᴴ * A) ^ j)).re) ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
  let P : Matrix n n ℂ := Aᴴ * A
  let Q : Matrix n n ℂ := Kᴴ * K
  have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hQ : Q.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self K
  have hP_pos : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hQ_pos : Q.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self K
  let U : Matrix n n ℂ := hP.eigenvectorUnitary
  let V : Matrix n n ℂ := hQ.eigenvectorUnitary
  let lam : n → ℝ := fun i ↦ hP.eigenvalues i
  let nu : n → ℝ := fun r ↦ hQ.eigenvalues r
  have hlam0 : ∀ i, 0 ≤ lam i := hP_pos.eigenvalues_nonneg
  have hnu0 : ∀ r, 0 ≤ nu r := hQ_pos.eigenvalues_nonneg
  have hUU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
  have hUU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
  have hVV1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have hVV2 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hrewrite : Matrix.trace (Kᴴ * (A * Aᴴ) ^ (j - 1) * A) =
      ∑ i : n, (Uᴴ * Kᴴ * A * U) i i * ((lam i ^ (j - 1) : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc Kᴴ, matrix_mul_conjTranspose_pow_mul A (j - 1),
      ← Matrix.mul_assoc Kᴴ A, ← hermitian_spectral_pow hP (j - 1)]
    have htr : Matrix.trace ((Kᴴ * A) *
        (U * Matrix.diagonal (fun i ↦ ((lam i ^ (j - 1) : ℝ) : ℂ)) * Uᴴ)) =
        Matrix.trace ((Uᴴ * Kᴴ * A * U) *
          Matrix.diagonal (fun i ↦ ((lam i ^ (j - 1) : ℝ) : ℂ))) := by
      rw [← Matrix.mul_assoc (Kᴴ * A), Matrix.trace_mul_comm _ Uᴴ]
      simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_ite_eq']
    simp
  let mu : n → ℝ := fun i ↦ ∑ r : n, ‖(K * U) r i‖ ^ 2
  have hmu_nonneg : ∀ i, 0 ≤ mu i := fun i ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hmu_eq : ∀ i, mu i = ((Uᴴ * Q * U) i i).re := by
    intro i
    dsimp [mu, Q]
    rw [← Matrix.mul_assoc Uᴴ Kᴴ, Matrix.mul_assoc (Uᴴ * Kᴴ) K U, Matrix.mul_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : (Uᴴ * Kᴴ) i r = star ((K * U) r i) := by
      simp [Matrix.mul_apply, mul_comm]
    rw [hmul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hlam_col : ∀ i, ∑ r : n, ‖(A * U) r i‖ ^ 2 = lam i := by
    intro i
    have h1 : ∑ r : n, ‖(A * U) r i‖ ^ 2 = ((Uᴴ * P * U) i i).re := by
      dsimp [P]
      rw [← Matrix.mul_assoc Uᴴ Aᴴ, Matrix.mul_assoc (Uᴴ * Aᴴ) A U, Matrix.mul_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmul : (Uᴴ * Aᴴ) i r = star ((A * U) r i) := by
        simp [Matrix.mul_apply, mul_comm]
      rw [hmul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hUPU : Uᴴ * P * U = Matrix.diagonal (fun k ↦ (lam k : ℂ)) := by
      have hp1 : U * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * Uᴴ = P := by
        simpa [U, lam] using hermitian_spectral_pow hP 1
      rw [← hp1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU1, Matrix.one_mul, Matrix.mul_assoc,
        hUU1, Matrix.mul_one]
    rw [h1, hUPU, Matrix.diagonal_apply_eq, Complex.ofReal_re]
  have hcs_entry : ∀ i : n, ‖(Uᴴ * Kᴴ * A * U) i i‖ ≤ Real.sqrt (mu i) * Real.sqrt (lam i) := by
    intro i
    have hent : (Uᴴ * Kᴴ * A * U) i i = ∑ r : n, star ((K * U) r i) * (A * U) r i := by
      rw [Matrix.mul_assoc (Uᴴ * Kᴴ), Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      simp [Matrix.mul_apply, mul_comm]
    rw [hent, ← hlam_col i]
    calc ‖∑ r : n, star ((K * U) r i) * (A * U) r i‖
        ≤ ∑ r : n, ‖star ((K * U) r i) * (A * U) r i‖ := norm_sum_le _ _
      _ = ∑ r : n, ‖(K * U) r i‖ * ‖(A * U) r i‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ by rw [norm_mul, norm_star]
      _ ≤ Real.sqrt (∑ r : n, ‖(K * U) r i‖ ^ 2) * Real.sqrt (∑ r : n, ‖(A * U) r i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  -- Majorization `∑ i, mu i ^ j ≤ Tr(Q^j).re` via doubly stochastic `|Vᴴ U|^2`
  have hmu_pow_le : ∑ i : n, mu i ^ j ≤ (Matrix.trace (Q ^ j)).re := by
    let W : Matrix n n ℂ := Vᴴ * U
    have hW_unitary : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
      refine ⟨?_, ?_⟩
      · calc Wᴴ * W = Uᴴ * (V * Vᴴ) * U := by simp [W, Matrix.mul_assoc]
          _ = 1 := by rw [hVV2, Matrix.mul_one, hUU1]
      · calc W * Wᴴ = Vᴴ * (U * Uᴴ) * V := by simp [W, Matrix.mul_assoc]
          _ = 1 := by rw [hUU2, Matrix.mul_one, hVV1]
    have hmu_convex : ∀ i : n, mu i ^ j ≤ ∑ r : n, ‖W r i‖ ^ 2 * nu r ^ j := by
      intro i
      have hdecomp : mu i = ∑ r : n, ‖W r i‖ ^ 2 * nu r := by
        rw [hmu_eq i]
        have hq1 : V * Matrix.diagonal (fun r ↦ (nu r : ℂ)) * Vᴴ = Q := by
          simpa [V, nu] using hermitian_spectral_pow hQ 1
        have hUQU : Uᴴ * Q * U = Wᴴ * Matrix.diagonal (fun r ↦ (nu r : ℂ)) * W := by
          rw [← hq1]; simp [W, Matrix.mul_assoc]
        have hent : ∀ r : n, (Wᴴ * Matrix.diagonal (fun k ↦ (nu k : ℂ))) i r =
            star (W r i) * (nu r : ℂ) := by
          intro r; simp [Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hUQU, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hent r, mul_comm (star (W r i)), mul_assoc, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
      have hsum_w : ∑ r : n, ‖W r i‖ ^ 2 = 1 := by
        have h1 := congrArg (fun M : Matrix n n ℂ ↦ (M i i).re) hW_unitary.1
        simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum,
          Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul'] at h1
        norm_cast at h1
      rw [hdecomp]
      exact (convexOn_pow j).map_sum_le (fun _ _ ↦ sq_nonneg _) hsum_w (fun r _ ↦ hnu0 r)
    calc ∑ i : n, mu i ^ j
        ≤ ∑ i : n, ∑ r : n, ‖W r i‖ ^ 2 * nu r ^ j := Finset.sum_le_sum fun i _ ↦ hmu_convex i
      _ = ∑ r : n, (∑ i : n, ‖W r i‖ ^ 2) * nu r ^ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
      _ = ∑ r : n, nu r ^ j := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h2 := congrArg (fun M : Matrix n n ℂ ↦ (M r r).re) hW_unitary.2
          simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum,
            Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj'] at h2
          norm_cast at h2
          rw [h2, one_mul]
      _ = (Matrix.trace (Q ^ j)).re := (hermitian_trace_pow_re hQ j).symm
  -- Apply Hölder's inequality for finite sums with exponents `p = 2j` and `q = 2j / (2j - 1)`
  let p : ℝ := 2 * (j : ℝ)
  let q : ℝ := 2 * (j : ℝ) / (2 * (j : ℝ) - 1)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hp_gt1 : 1 < p := by dsimp [p]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp [p, q]
    field_simp
    ring
  have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset n)
    (fun i ↦ Real.sqrt (mu i)) (fun i ↦ lam i ^ ((2 * (j : ℝ) - 1) / 2)) hpq
  have hterm_eq : ∀ i : n,
      ‖(Uᴴ * Kᴴ * A * U) i i * ((lam i ^ (j - 1) : ℝ) : ℂ)‖ ≤
        Real.sqrt (mu i) * lam i ^ ((2 * (j : ℝ) - 1) / 2) := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hlam0 i) _)]
    calc ‖(Uᴴ * Kᴴ * A * U) i i‖ * lam i ^ (j - 1)
        ≤ (Real.sqrt (mu i) * Real.sqrt (lam i)) * lam i ^ (j - 1) :=
            mul_le_mul_of_nonneg_right (hcs_entry i) (pow_nonneg (hlam0 i) _)
      _ = Real.sqrt (mu i) * (Real.sqrt (lam i) * lam i ^ (j - 1)) := by ring
      _ = Real.sqrt (mu i) * lam i ^ ((2 * (j : ℝ) - 1) / 2) := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add' (hlam0 i) (by positivity)]
          congr 1
          rw [Nat.cast_sub hj, Nat.cast_one]
          ring
  have hsum_mu : (∑ i : n, |Real.sqrt (mu i)| ^ p) ^ (1 / p) ≤
      ((Matrix.trace (Q ^ j)).re) ^ (1 / p) := by
    have hpow_eq : ∑ i : n, |Real.sqrt (mu i)| ^ p = ∑ i : n, mu i ^ j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (hmu_nonneg i)]
      have hexp : (1 / 2 : ℝ) * p = (j : ℝ) := by dsimp [p]; ring
      rw [hexp, Real.rpow_natCast]
    rw [hpow_eq]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ pow_nonneg (hmu_nonneg i) _)
      hmu_pow_le (by positivity)
  have hsum_lam : (∑ i : n, |lam i ^ ((2 * (j : ℝ) - 1) / 2)| ^ q) ^ (1 / q) =
      ((Matrix.trace (P ^ j)).re) ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
    have hpow_eq : ∑ i : n, |lam i ^ ((2 * (j : ℝ) - 1) / 2)| ^ q = ∑ i : n, lam i ^ j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hlam0 i) _), ← Real.rpow_mul (hlam0 i)]
      have hne : 2 * (j : ℝ) - 1 ≠ 0 := by linarith
      have hexp : ((2 * (j : ℝ) - 1) / 2) * q = (j : ℝ) := by
        dsimp [q]; field_simp
      rw [hexp, Real.rpow_natCast]
    have h1q : 1 / q = (2 * (j : ℝ) - 1) / (2 * (j : ℝ)) := by
      dsimp [q]; rw [one_div_div]
    rw [hpow_eq, h1q, hermitian_trace_pow_re hP j]
  calc ‖Matrix.trace (Kᴴ * (A * Aᴴ) ^ (j - 1) * A)‖
      = ‖∑ i : n, (Uᴴ * Kᴴ * A * U) i i * ((lam i ^ (j - 1) : ℝ) : ℂ)‖ := by rw [hrewrite]
    _ ≤ ∑ i : n, ‖(Uᴴ * Kᴴ * A * U) i i * ((lam i ^ (j - 1) : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, Real.sqrt (mu i) * lam i ^ ((2 * (j : ℝ) - 1) / 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_eq i
    _ ≤ (∑ i : n, |Real.sqrt (mu i)| ^ p) ^ (1 / p) *
          (∑ i : n, |lam i ^ ((2 * (j : ℝ) - 1) / 2)| ^ q) ^ (1 / q) := hholder
    _ ≤ ((Matrix.trace (Q ^ j)).re) ^ (1 / (2 * (j : ℝ))) *
          ((Matrix.trace (P ^ j)).re) ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
          rw [← hsum_lam]
          exact mul_le_mul_of_nonneg_right hsum_mu (Real.rpow_nonneg
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

end TraceIdeals

/-! ### Part 2: Convolution Hölder Inequality on Discrete Groups (Remarks 4.4–4.5) -/

section GroupConvolutionHoelder

private lemma commuting_geom_sum {A : Type*} [Ring A] {X Y : A}
    (hXY : Commute X Y) (k : ℕ) :
    (X - Y) * ∑ m ∈ Finset.range k, X ^ m * Y ^ (k - 1 - m) = X ^ k - Y ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hsub : ∑ m ∈ Finset.range k, X ^ m * Y ^ (k - m) =
          Y * ∑ m ∈ Finset.range k, X ^ m * Y ^ (k - 1 - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < k := Finset.mem_range.mp hm
        have he : k - m = (k - 1 - m) + 1 := by omega
        rw [he, pow_succ', ← mul_assoc, ← (hXY.symm.pow_right m).eq, mul_assoc]
      have hc : Commute (X - Y) Y :=
        (hXY.sub_left (Commute.refl Y))
      rw [hsub, ← mul_assoc, hc.eq, mul_assoc, ih]
      calc Y * (X ^ k - Y ^ k) + (X - Y) * X ^ k
          = (Y * X ^ k - Y * Y ^ k) + (X * X ^ k - Y * X ^ k) := by
              rw [mul_sub, sub_mul]
        _ = X ^ (k + 1) - Y ^ (k + 1) := by
              rw [← pow_succ', ← pow_succ']; abel

private lemma commuting_ring_young_identity {A : Type*} [Ring A] {X Y : A}
    (hXY : Commute X Y) {j : ℕ} (hj : 2 ≤ j) :
    X ^ j + ((j - 1 : ℕ) : A) * Y ^ j - (j : A) * (X * Y ^ (j - 1)) =
      (X - Y) ^ 2 *
        ∑ m ∈ Finset.range (j - 1), ((j - 1 - m : ℕ) : A) * (X ^ m * Y ^ (j - 2 - m)) := by
  have hsq : (X - Y) ^ 2 = X ^ 2 - (2 : A) * (X * Y) + Y ^ 2 := by
    calc (X - Y) ^ 2 = (X - Y) * (X - Y) := sq _
      _ = X * X - X * Y - Y * X + Y * Y := by noncomm_ring
      _ = X ^ 2 - (2 : A) * (X * Y) + Y ^ 2 := by
          rw [← sq, hXY.eq, two_mul]; noncomm_ring
  induction j, hj using Nat.le_induction with
  | base =>
      simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
        Nat.cast_one, pow_zero, pow_one, one_mul, mul_one]
      rw [hsq, Nat.cast_ofNat]
      abel
  | succ k hk ih =>
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hYXk : Y * X ^ k = X ^ k * Y := (hXY.symm.pow_right k).eq
      have hYpow : Y ^ k = Y * Y ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      have hYpow1 : Y ^ (k + 1) = Y * Y ^ k := pow_succ' Y k
      have hcomm4 : Y * (X * Y ^ (k - 1)) = X * Y ^ k := by
        rw [← mul_assoc, hXY.symm.eq, mul_assoc, ← hYpow]
      have hk_nat : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
      have hcast : ((k - 1 : ℕ) : A) + 1 = (k : A) :=
        (Nat.cast_add_one (k - 1)).symm.trans (congrArg Nat.cast hk_nat)
      have hstep :
          (X ^ (k + 1) + (k : A) * Y ^ (k + 1) - ((k + 1 : ℕ) : A) * (X * Y ^ k)) -
            Y * (X ^ k + ((k - 1 : ℕ) : A) * Y ^ k - (k : A) * (X * Y ^ (k - 1))) =
          (X - Y) * (X ^ k - Y ^ k) := by
        conv_lhs => arg 2; rw [mul_sub, mul_add]
        have hYmul : Y * (((k - 1 : ℕ) : A) * Y ^ k) = ((k - 1 : ℕ) : A) * (Y * Y ^ k) := by
          rw [← mul_assoc, (Nat.cast_commute (k - 1) Y).symm.eq, mul_assoc]
        have hYmul2 : Y * ((k : A) * (X * Y ^ (k - 1))) = (k : A) * (X * Y ^ k) := by
          rw [← mul_assoc, (Nat.cast_commute k Y).symm.eq, mul_assoc, hcomm4]
        rw [hYmul, hYmul2, pow_succ', hYpow1, hYXk]
        push_cast
        rw [← hcast]
        noncomm_ring
        rw [hYXk]
      have hsum_step :
          Y * (∑ m ∈ Finset.range (k - 1), ((k - 1 - m : ℕ) : A) * (X ^ m * Y ^ (k - 2 - m))) +
            (∑ m ∈ Finset.range k, X ^ m * Y ^ (k - 1 - m)) =
          ∑ m ∈ Finset.range k, ((k + 1 - 1 - m : ℕ) : A) * (X ^ m * Y ^ (k + 1 - 2 - m)) := by
        rw [Finset.mul_sum]
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Finset.sum_range_succ]
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), Finset.sum_range_succ]
        rw [← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_lt : m < k - 1 := Finset.mem_range.mp hm
          have he1 : k - 1 - m = (k - 2 - m) + 1 := by omega
          have he2 : k - 1 + 1 + 1 - 2 - m = (k - 2 - m) + 1 := by omega
          have he3 : k - 1 + 1 - 1 - m = k - 1 - m := by omega
          have hc_nat : k - 1 + 1 + 1 - 1 - m = (k - 1 - m) + 1 := by omega
          rw [← mul_assoc, (Nat.cast_commute (k - 1 - m) Y).symm.eq, mul_assoc,
            he2, he3, ← mul_assoc Y (X ^ m), (hXY.symm.pow_right m).eq, mul_assoc,
            ← pow_succ', hc_nat, Nat.cast_add_one, add_mul, one_mul]
          conv_lhs => arg 2; rw [he1]
        · have he1 : k - 1 + 1 - 1 - (k - 1) = 0 := by omega
          have he2 : k - 1 + 1 + 1 - 2 - (k - 1) = 0 := by omega
          have hc_nat : k - 1 + 1 + 1 - 1 - (k - 1) = 1 := by omega
          rw [he1, he2, hc_nat, pow_zero, mul_one, Nat.cast_one, one_mul]
      rw [hk1]
      calc X ^ (k + 1) + (k : A) * Y ^ (k + 1) - ((k + 1 : ℕ) : A) * (X * Y ^ k)
          = Y * (X ^ k + ((k - 1 : ℕ) : A) * Y ^ k - (k : A) * (X * Y ^ (k - 1))) +
              (X - Y) * (X ^ k - Y ^ k) := by
              rw [← hstep]; noncomm_ring
        _ = Y * ((X - Y) ^ 2 *
              ∑ m ∈ Finset.range (k - 1), ((k - 1 - m : ℕ) : A) * (X ^ m * Y ^ (k - 2 - m))) +
              (X - Y) ^ 2 * ∑ m ∈ Finset.range k, X ^ m * Y ^ (k - 1 - m) := by
              rw [ih, ← commuting_geom_sum hXY k, ← mul_assoc, sq]
              simp only [mul_assoc]
        _ = (X - Y) ^ 2 * (Y *
              (∑ m ∈ Finset.range (k - 1), ((k - 1 - m : ℕ) : A) * (X ^ m * Y ^ (k - 2 - m))) +
              ∑ m ∈ Finset.range k, X ^ m * Y ^ (k - 1 - m)) := by
              have hc : Commute Y ((X - Y) ^ 2) :=
                ((hXY.symm.sub_right (Commute.refl Y)).pow_right 2)
              rw [← mul_assoc Y, hc.eq, mul_assoc, mul_add]
        _ = (X - Y) ^ 2 *
              ∑ m ∈ Finset.range k, ((k + 1 - 1 - m : ℕ) : A) * (X ^ m * Y ^ (k + 1 - 2 - m)) := by
              rw [hsum_step]

private lemma cstar_pow_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {X : A} (hX : 0 ≤ X) (m : ℕ) : 0 ≤ X ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      rcases m with _ | _ | k
      · have h1 : (1 : A) = star (1 : A) * (1 : A) := by simp
        rw [pow_zero, h1]
        exact star_mul_self_nonneg (1 : A)
      · rw [pow_one]
        exact hX
      · obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ih k (by omega))
        have hX_sa : star X = X := hX.isSelfAdjoint.star_eq
        have hpow_eq : X ^ (k + 2) = star (S * X) * (S * X) := by
          calc X ^ (k + 2)
              = X ^ (k + 1) * X := pow_succ X (k + 1)
            _ = (X * X ^ k) * X := by rw [pow_succ']
            _ = star X * (star S * S) * X := by rw [hX_sa, hS]
            _ = (star X * star S) * (S * X) := by simp only [mul_assoc]
            _ = star (S * X) * (S * X) := by rw [star_mul]
        rw [hpow_eq]
        exact star_mul_self_nonneg (S * X)

private lemma commuting_cstar_young_linear {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonnegSpectrumClass ℝ A] {X Y : A}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : Commute X Y) {j : ℕ} (hj : 2 ≤ j) :
    0 ≤ X ^ j + ((j - 1 : ℕ) : A) * Y ^ j - (j : A) * (X * Y ^ (j - 1)) := by
  rw [commuting_ring_young_identity hXY hj, Finset.mul_sum]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have hXm : 0 ≤ X ^ m := cstar_pow_nonneg hX m
  have hYk : 0 ≤ Y ^ (j - 2 - m) := cstar_pow_nonneg hY (j - 2 - m)
  let SX := CFC.sqrt (X ^ m)
  let SY := CFC.sqrt (Y ^ (j - 2 - m))
  let T := (X - Y) * SX * SY
  have hSX_sa : star SX = SX := by
    dsimp [SX, CFC.sqrt]; rw [← cfcₙ_star]; congr 1
  have hSY_sa : star SY = SY := by
    dsimp [SY, CFC.sqrt]; rw [← cfcₙ_star]; congr 1
  have hSX_sq : SX * SX = X ^ m := by
    dsimp [SX, CFC.sqrt]
    rw [← cfcₙ_mul (hf := NNReal.continuous_sqrt.continuousOn)
      (hg := NNReal.continuous_sqrt.continuousOn)]
    have hsqf : (fun x : ℝ≥0 ↦ NNReal.sqrt x * NNReal.sqrt x) = fun x : ℝ≥0 ↦ x := by
      ext x; exact_mod_cast NNReal.mul_self_sqrt x
    rw [hsqf, cfcₙ_id' ℝ≥0 (X ^ m)]
  have hSY_sq : SY * SY = Y ^ (j - 2 - m) := by
    dsimp [SY, CFC.sqrt]
    rw [← cfcₙ_mul (hf := NNReal.continuous_sqrt.continuousOn)
      (hg := NNReal.continuous_sqrt.continuousOn)]
    have hsqf : (fun x : ℝ≥0 ↦ NNReal.sqrt x * NNReal.sqrt x) = fun x : ℝ≥0 ↦ x := by
      ext x; exact_mod_cast NNReal.mul_self_sqrt x
    rw [hsqf, cfcₙ_id' ℝ≥0 (Y ^ (j - 2 - m))]
  have hXY_sa : star (X - Y) = X - Y :=
    (hX.isSelfAdjoint.sub hY.isSelfAdjoint).star_eq
  have hT_prod : T * star T = (X - Y) ^ 2 * (X ^ m * Y ^ (j - 2 - m)) := by
    dsimp [T]
    rw [star_mul, star_mul, hSX_sa, hSY_sa, hXY_sa]
    have hc_sy : Commute SX (Y ^ (j - 2 - m)) :=
      Commute.cfcₙ_nnreal (hXY.pow_left m |>.pow_right (j - 2 - m)) NNReal.sqrt
    have hc_xy : Commute (X - Y) (X ^ m * Y ^ (j - 2 - m)) :=
      ((Commute.refl X).pow_right m |>.sub_left (hXY.symm.pow_right m)).mul_right
        ((hXY.pow_right (j - 2 - m)).sub_left ((Commute.refl Y).pow_right (j - 2 - m)))
    calc (X - Y) * SX * SY * (SY * (SX * (X - Y)))
        = (X - Y) * (SX * (SY * SY) * SX) * (X - Y) := by simp only [mul_assoc]
      _ = (X - Y) * (SX * Y ^ (j - 2 - m) * SX) * (X - Y) := by rw [hSY_sq]
      _ = (X - Y) * (SX * (Y ^ (j - 2 - m) * SX)) * (X - Y) := by simp only [mul_assoc]
      _ = (X - Y) * (SX * (SX * Y ^ (j - 2 - m))) * (X - Y) := by rw [hc_sy.symm.eq]
      _ = (X - Y) * ((SX * SX) * Y ^ (j - 2 - m)) * (X - Y) := by simp only [mul_assoc]
      _ = (X - Y) * (X ^ m * Y ^ (j - 2 - m)) * (X - Y) := by rw [hSX_sq]
      _ = (X - Y) * ((X ^ m * Y ^ (j - 2 - m)) * (X - Y)) := by simp only [mul_assoc]
      _ = (X - Y) * ((X - Y) * (X ^ m * Y ^ (j - 2 - m))) := by rw [hc_xy.symm.eq]
      _ = (X - Y) ^ 2 * (X ^ m * Y ^ (j - 2 - m)) := by rw [← mul_assoc, sq]
  have hterm_eq : (X - Y) ^ 2 * (((j - 1 - m : ℕ) : A) * (X ^ m * Y ^ (j - 2 - m))) =
      ((j - 1 - m : ℕ) : ℝ) • (T * star T) := by
    rw [hT_prod, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, ← mul_assoc ((X - Y) ^ 2),
      ← mul_assoc (((j - 1 - m : ℕ) : A))]
    congr 1
    exact (Nat.cast_commute (j - 1 - m) ((X - Y) ^ 2)).symm.eq
  rw [hterm_eq]
  exact smul_nonneg (Nat.cast_nonneg _) (mul_star_self_nonneg T)

private lemma commuting_cstar_young_pow {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonnegSpectrumClass ℝ A] {Q P : A}
    (hQ : 0 ≤ Q) (hP : 0 ≤ P) (hQP : Commute Q P) {j : ℕ} (hj : 1 ≤ j) (ω : A →L[ℂ] ℂ)
    (hω : ∀ x : A, 0 ≤ x → 0 ≤ (ω x).re) :
    (ω (Q * P ^ (j - 1))).re ≤
      ((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
        ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ)) := by
  have ha0 : 0 ≤ (ω (Q ^ j)).re := hω _ (cstar_pow_nonneg hQ j)
  have hb0 : 0 ≤ (ω (P ^ j)).re := hω _ (cstar_pow_nonneg hP j)
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp
  · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hlin : ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β →
        (j : ℝ) * α * β ^ (j - 1) * (ω (Q * P ^ (j - 1))).re ≤
          α ^ j * (ω (Q ^ j)).re + ((j : ℝ) - 1) * β ^ j * (ω (P ^ j)).re := by
      intro α β hα hβ
      have hX : 0 ≤ α • Q := smul_nonneg hα hQ
      have hY : 0 ≤ β • P := smul_nonneg hβ hP
      have hXY : Commute (α • Q) (β • P) := (hQP.smul_left α).smul_right β
      have hnonneg := hω _ (commuting_cstar_young_linear hX hY hXY hj2)
      have hsmul_re : ∀ (r : ℝ) (z : A), (ω (r • z)).re = r * (ω z).re := by
        intro r z
        have hr : r • z = (r : ℂ) • z := by simp
        rw [hr, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hnsmul_re : ∀ (n : ℕ) (z : A), (ω ((n : A) * z)).re = (n : ℝ) * (ω z).re := by
        intro n z
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Complex.mul_re, Complex.natCast_re,
          Complex.natCast_im, zero_mul, sub_zero]
      rw [smul_pow, smul_pow, smul_pow, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm (β ^ (j - 1)) Q,
        Algebra.mul_smul_comm α (j : A),
        Algebra.mul_smul_comm (β ^ (j - 1)) (j : A),
        map_sub, map_add, Complex.sub_re, Complex.add_re,
        hsmul_re, hsmul_re, hnsmul_re, hsmul_re, hsmul_re, hnsmul_re] at hnonneg
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [hcast] at hnonneg
      linarith
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · rw [← ha_eq, Real.zero_rpow (by positivity), zero_mul]
      by_contra! hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (((j : ℝ) - 1) * (ω (P ^ j)).re /
        ((j : ℝ) * (ω (Q * P ^ (j - 1))).re))
      have h1 := hlin (α := (n : ℝ) + 1) (β := 1) (by positivity) zero_le_one
      rw [← ha_eq, mul_zero, zero_add, one_pow, mul_one, one_pow, mul_one] at h1
      have h1' : ((n : ℝ) + 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) ≤
          ((j : ℝ) - 1) * (ω (P ^ j)).re := by
        calc ((n : ℝ) + 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re)
            = (j : ℝ) * ((n : ℝ) + 1) * (ω (Q * P ^ (j - 1))).re := by ring
          _ ≤ ((j : ℝ) - 1) * (ω (P ^ j)).re := h1
      have h2 : ((j : ℝ) - 1) * (ω (P ^ j)).re <
          ((n : ℝ) + 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) := by
        rw [div_lt_iff₀ (by positivity)] at hn
        have hpos : 0 < (j : ℝ) * (ω (Q * P ^ (j - 1))).re := mul_pos hj_pos hgt
        have hexp : ((n : ℝ) + 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) =
            (n : ℝ) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) +
              (j : ℝ) * (ω (Q * P ^ (j - 1))).re := by ring
        linarith
      linarith
    · rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
      · rw [← hb_eq, Real.zero_rpow (by
          have : (0 : ℝ) < (j : ℝ) - 1 := by
            have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
            linarith
          positivity), mul_zero]
        by_contra! hgt
        obtain ⟨n, hn⟩ := exists_nat_gt ((ω (Q ^ j)).re /
          ((j : ℝ) * (ω (Q * P ^ (j - 1))).re))
        have h1 := hlin (α := 1) (β := (n : ℝ) + 1) zero_le_one (by positivity)
        rw [← hb_eq, mul_zero, add_zero, one_pow, one_mul, mul_one] at h1
        have hpow_ge : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (j - 1) :=
          le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
        have h2 : (ω (Q ^ j)).re <
            ((n : ℝ) + 1) ^ (j - 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) := by
          rw [div_lt_iff₀ (by positivity)] at hn
          calc (ω (Q ^ j)).re < (n : ℝ) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) := hn
            _ ≤ ((n : ℝ) + 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) := by
                gcongr; linarith
            _ ≤ ((n : ℝ) + 1) ^ (j - 1) * ((j : ℝ) * (ω (Q * P ^ (j - 1))).re) := by
                gcongr
        linarith
      · set α : ℝ := ((ω (Q ^ j)).re) ^ (-(1 : ℝ) / (j : ℝ))
        set β : ℝ := ((ω (P ^ j)).re) ^ (-(1 : ℝ) / (j : ℝ))
        have hα : 0 < α := Real.rpow_pos_of_pos ha_pos _
        have hβ : 0 < β := Real.rpow_pos_of_pos hb_pos _
        have hαj : α ^ j * (ω (Q ^ j)).re = 1 := by
          dsimp [α]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha0,
            show -(1 : ℝ) / (j : ℝ) * (j : ℝ) = -1 by field_simp,
            Real.rpow_neg_one, inv_mul_cancel₀ ha_pos.ne']
        have hβj : β ^ j * (ω (P ^ j)).re = 1 := by
          dsimp [β]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0,
            show -(1 : ℝ) / (j : ℝ) * (j : ℝ) = -1 by field_simp,
            Real.rpow_neg_one, inv_mul_cancel₀ hb_pos.ne']
        have h1 := hlin hα.le hβ.le
        rw [hαj] at h1
        have h1' : (j : ℝ) * α * β ^ (j - 1) * (ω (Q * P ^ (j - 1))).re ≤ (j : ℝ) := by
          rw [mul_assoc ((j : ℝ) - 1), hβj, mul_one] at h1; linarith
        have hle1 : α * β ^ (j - 1) * (ω (Q * P ^ (j - 1))).re ≤ 1 := by nlinarith
        have hβ_pow : β ^ (j - 1) = ((ω (P ^ j)).re) ^ (-(((j : ℝ) - 1) / (j : ℝ))) := by
          dsimp [β]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, Nat.cast_sub (by omega : 1 ≤ j),
            Nat.cast_one]
          congr 1; ring
        rw [hβ_pow] at hle1
        have hcancel :
            (((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ))) *
              (α * ((ω (P ^ j)).re) ^ (-(((j : ℝ) - 1) / (j : ℝ)))) = 1 := by
          dsimp [α]
          calc (((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                  ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ))) *
                (((ω (Q ^ j)).re) ^ (-(1 : ℝ) / (j : ℝ)) *
                  ((ω (P ^ j)).re) ^ (-(((j : ℝ) - 1) / (j : ℝ))))
              = (((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                  ((ω (Q ^ j)).re) ^ (-(1 : ℝ) / (j : ℝ))) *
                (((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ)) *
                  ((ω (P ^ j)).re) ^ (-(((j : ℝ) - 1) / (j : ℝ)))) := by ring
            _ = 1 * 1 := by
                rw [← Real.rpow_add ha_pos,
                  show (1 : ℝ) / (j : ℝ) + -(1 : ℝ) / (j : ℝ) = 0 by ring,
                  Real.rpow_zero, ← Real.rpow_add hb_pos, add_neg_cancel, Real.rpow_zero]
            _ = 1 := mul_one 1
        calc (ω (Q * P ^ (j - 1))).re
            = (((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ))) *
                (α * ((ω (P ^ j)).re) ^ (-(((j : ℝ) - 1) / (j : ℝ))) *
                  (ω (Q * P ^ (j - 1))).re) := by
                rw [← mul_assoc (((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                  ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ))), hcancel, one_mul]
          _ ≤ (((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ))) * 1 :=
                mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = ((ω (Q ^ j)).re) ^ (1 / (j : ℝ)) *
                ((ω (P ^ j)).re) ^ (((j : ℝ) - 1) / (j : ℝ)) := mul_one _

/-- Permutation operator on `ℓ²(Γ)` induced by a bijection `σ : Γ ≃ Γ`. -/
private noncomputable def l2PermOp {Γ : Type*} (σ : Γ ≃ Γ) :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 :=
  ({ toFun := fun f ↦ ⟨fun x ↦ f (σ x),
      (memℓp_gen_iff (by norm_num)).mpr
        ((σ.summable_iff).mpr ((memℓp_gen_iff (by norm_num)).mp (lp.memℓp f)))⟩
     map_add' := fun f g ↦ by ext x; rfl
     map_smul' := fun c f ↦ by ext x; rfl
     norm_map' := fun f ↦ by
       have h2r : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
       suffices ‖(⟨fun x ↦ f (σ x), _⟩ : lp (fun _ : Γ ↦ ℂ) 2)‖ ^ (2 : ℝ≥0∞).toReal =
           ‖f‖ ^ (2 : ℝ≥0∞).toReal from
         Real.rpow_left_injOn h2r.ne' (norm_nonneg _) (norm_nonneg _) this
       rw [lp.norm_rpow_eq_tsum h2r, lp.norm_rpow_eq_tsum h2r]
       exact σ.tsum_eq (fun x ↦ ‖f x‖ ^ (2 : ℝ≥0∞).toReal) } :
    lp (fun _ : Γ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : Γ ↦ ℂ) 2).toContinuousLinearMap

private lemma l2PermOp_apply {Γ : Type*} (σ : Γ ≃ Γ) (f : lp (fun _ : Γ ↦ ℂ) 2) (x : Γ) :
    l2PermOp σ f x = f (σ x) := rfl

private lemma l2PermOp_refl {Γ : Type*} :
    l2PermOp (Equiv.refl Γ) = (1 : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) := by
  ext f x; rfl

private lemma l2PermOp_trans {Γ : Type*} (σ₁ σ₂ : Γ ≃ Γ) :
    l2PermOp (σ₁.trans σ₂) = l2PermOp σ₁ * l2PermOp σ₂ := by
  ext f x; rfl

private lemma star_l2PermOp {Γ : Type*} (σ : Γ ≃ Γ) :
    star (l2PermOp σ) = l2PermOp σ.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans (σ.tsum_eq (fun x ↦ inner ℂ (f (σ.symm x)) (g x)))
  simp [l2PermOp_apply]

/-- Left regular representation of `MonoidAlgebra ℂ Γ` on `ℓ²(Γ)`. -/
private noncomputable def l2LeftConv {Γ : Type*} [Group Γ] (u : MonoidAlgebra ℂ Γ) :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 :=
  ∑ g ∈ u.coeff.support, u.coeff g • l2PermOp (Equiv.mulLeft g⁻¹)

/-- Right regular anti-representation of `MonoidAlgebra ℂ Γ` on `ℓ²(Γ)`. -/
private noncomputable def l2RightConv {Γ : Type*} [Group Γ] (v : MonoidAlgebra ℂ Γ) :
    lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 :=
  ∑ h ∈ v.coeff.support, v.coeff h • l2PermOp (Equiv.mulRight h⁻¹)

private lemma l2LeftConv_apply {Γ : Type*} [Group Γ] (u : MonoidAlgebra ℂ Γ)
    (f : lp (fun _ : Γ ↦ ℂ) 2) (x : Γ) :
    l2LeftConv u f x = ∑ g ∈ u.coeff.support, u.coeff g * f (g⁻¹ * x) := by
  classical
  dsimp [l2LeftConv]
  induction u.coeff.support using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
        lp.coeFn_add, Pi.add_apply, smul_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, l2PermOp_apply, Equiv.coe_mulLeft, ih]

private lemma l2RightConv_apply {Γ : Type*} [Group Γ] (v : MonoidAlgebra ℂ Γ)
    (f : lp (fun _ : Γ ↦ ℂ) 2) (x : Γ) :
    l2RightConv v f x = ∑ h ∈ v.coeff.support, v.coeff h * f (x * h⁻¹) := by
  classical
  dsimp [l2RightConv]
  induction v.coeff.support using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
        lp.coeFn_add, Pi.add_apply, smul_apply, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, l2PermOp_apply, Equiv.coe_mulRight, ih]

private lemma l2LeftConv_one {Γ : Type*} [Group Γ] :
    l2LeftConv (1 : MonoidAlgebra ℂ Γ) = 1 := by
  ext f x
  rw [l2LeftConv_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single (1 : Γ)]
  · simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  · intro g _ hg
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hg.symm]
  · intro h1
    have h0 : (1 : MonoidAlgebra ℂ Γ).coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at h0

private lemma l2LeftConv_mul {Γ : Type*} [Group Γ] (u v : MonoidAlgebra ℂ Γ) :
    l2LeftConv (u * v) = l2LeftConv u * l2LeftConv v := by
  classical
  ext f x
  change l2LeftConv (u * v) f x = l2LeftConv u (l2LeftConv v f) x
  rw [l2LeftConv_apply, l2LeftConv_apply]
  simp_rw [l2LeftConv_apply, Finset.mul_sum]
  let S : Finset Γ := (u.coeff.support ×ˢ v.coeff.support).image (fun p ↦ p.1 * p.2)
  have hsub : (u * v).coeff.support ⊆ S := by
    intro k hk
    rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hk
    change (∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
      if g * h = k then u.coeff g * v.coeff h else 0) ≠ 0 at hk
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun h hh ↦ ?_
    split_ifs with heq
    · exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, heq⟩
    · rfl
  have h1 : ∑ k ∈ (u * v).coeff.support, (u * v).coeff k * f (k⁻¹ * x) =
      ∑ k ∈ S, (u * v).coeff k * f (k⁻¹ * x) := by
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hk]
  have h2 : ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
      u.coeff g * (v.coeff h * f (h⁻¹ * (g⁻¹ * x))) =
      ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
        ∑ k ∈ S, if g * h = k then u.coeff g * v.coeff h * f (k⁻¹ * x) else 0 := by
    refine Finset.sum_congr rfl fun g hg ↦ Finset.sum_congr rfl fun h hh ↦ ?_
    have hmem : g * h ∈ S :=
      Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩
    have hlhs : u.coeff g * (v.coeff h * f (h⁻¹ * (g⁻¹ * x))) =
        u.coeff g * v.coeff h * f ((g * h)⁻¹ * x) := by
      rw [_root_.mul_inv_rev, mul_assoc, mul_assoc]
    rw [hlhs]
    symm
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [h1, h2]
  have hswap : ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
      ∑ k ∈ S, (if g * h = k then u.coeff g * v.coeff h * f (k⁻¹ * x) else 0) =
      ∑ k ∈ S, ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
        (if g * h = k then u.coeff g * v.coeff h * f (k⁻¹ * x) else 0) := by
    calc ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
          ∑ k ∈ S, (if g * h = k then u.coeff g * v.coeff h * f (k⁻¹ * x) else 0)
        = ∑ g ∈ u.coeff.support, ∑ k ∈ S, ∑ h ∈ v.coeff.support,
            (if g * h = k then u.coeff g * v.coeff h * f (k⁻¹ * x) else 0) := by
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm
      _ = ∑ k ∈ S, ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
            (if g * h = k then u.coeff g * v.coeff h * f (k⁻¹ * x) else 0) := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]

private lemma l2LeftConv_pow {Γ : Type*} [Group Γ] (u : MonoidAlgebra ℂ Γ) (k : ℕ) :
    l2LeftConv (u ^ k) = l2LeftConv u ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, l2LeftConv_one]
  | succ k ih => rw [pow_succ, pow_succ, l2LeftConv_mul, ih]

private lemma star_l2LeftConv {Γ : Type*} [Group Γ] (u : MonoidAlgebra ℂ Γ) :
    star (l2LeftConv u) = l2LeftConv (groupInvolution u) := by
  classical
  dsimp [l2LeftConv]
  rw [star_sum]
  refine Finset.sum_bij (fun g _ ↦ g⁻¹)
    (fun g hg ↦ ?_) (fun g₁ _ g₂ _ h ↦ inv_inj.mp h) (fun g hg ↦ ?_) (fun g _ ↦ ?_)
  · simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq,
      map_eq_zero] at hg ⊢
    exact hg
  · refine ⟨g⁻¹, ?_, inv_inv g⟩
    simp only [Finsupp.mem_support_iff, coeff_groupInvolution, ne_eq, map_eq_zero] at hg ⊢
    exact hg
  · rw [star_smul, star_l2PermOp, coeff_groupInvolution, inv_inv]
    congr 1
    ext x
    simp [Equiv.mulLeft]

private lemma l2RightConv_one {Γ : Type*} [Group Γ] :
    l2RightConv (1 : MonoidAlgebra ℂ Γ) = 1 := by
  ext f x
  rw [l2RightConv_apply, one_apply_eq_self]
  rw [Finset.sum_eq_single (1 : Γ)]
  · simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  · intro g _ hg
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, hg.symm]
  · intro h1
    have h0 : (1 : MonoidAlgebra ℂ Γ).coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
    simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at h0

private lemma l2RightConv_mul {Γ : Type*} [Group Γ] (u v : MonoidAlgebra ℂ Γ) :
    l2RightConv (u * v) = l2RightConv v * l2RightConv u := by
  classical
  ext f x
  change l2RightConv (u * v) f x = l2RightConv v (l2RightConv u f) x
  rw [l2RightConv_apply, l2RightConv_apply]
  simp_rw [l2RightConv_apply, Finset.mul_sum]
  let S : Finset Γ := (u.coeff.support ×ˢ v.coeff.support).image (fun p ↦ p.1 * p.2)
  have hsub : (u * v).coeff.support ⊆ S := by
    intro k hk
    rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hk
    change (∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
      if g * h = k then u.coeff g * v.coeff h else 0) ≠ 0 at hk
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun g hg ↦ Finset.sum_eq_zero fun h hh ↦ ?_
    split_ifs with heq
    · exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, heq⟩
    · rfl
  have h1 : ∑ k ∈ (u * v).coeff.support, (u * v).coeff k * f (x * k⁻¹) =
      ∑ k ∈ S, (u * v).coeff k * f (x * k⁻¹) := by
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hk]
  have h2 : ∑ h ∈ v.coeff.support, ∑ g ∈ u.coeff.support,
      v.coeff h * (u.coeff g * f (x * h⁻¹ * g⁻¹)) =
      ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
        ∑ k ∈ S, if g * h = k then u.coeff g * v.coeff h * f (x * k⁻¹) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg ↦ Finset.sum_congr rfl fun h hh ↦ ?_
    have hmem : g * h ∈ S :=
      Finset.mem_image.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, rfl⟩
    have hlhs : v.coeff h * (u.coeff g * f (x * h⁻¹ * g⁻¹)) =
        u.coeff g * v.coeff h * f (x * (g * h)⁻¹) := by
      rw [_root_.mul_inv_rev, ← mul_assoc x (h⁻¹) (g⁻¹)]
      ring
    rw [hlhs]
    symm
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [h1, h2]
  have hswap : ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
      ∑ k ∈ S, (if g * h = k then u.coeff g * v.coeff h * f (x * k⁻¹) else 0) =
      ∑ k ∈ S, ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
        (if g * h = k then u.coeff g * v.coeff h * f (x * k⁻¹) else 0) := by
    calc ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
          ∑ k ∈ S, (if g * h = k then u.coeff g * v.coeff h * f (x * k⁻¹) else 0)
        = ∑ g ∈ u.coeff.support, ∑ k ∈ S, ∑ h ∈ v.coeff.support,
            (if g * h = k then u.coeff g * v.coeff h * f (x * k⁻¹) else 0) := by
            refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_comm
      _ = ∑ k ∈ S, ∑ g ∈ u.coeff.support, ∑ h ∈ v.coeff.support,
            (if g * h = k then u.coeff g * v.coeff h * f (x * k⁻¹) else 0) := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [MonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]

private lemma l2RightConv_pow {Γ : Type*} [Group Γ] (v : MonoidAlgebra ℂ Γ) (k : ℕ) :
    l2RightConv (v ^ k) = l2RightConv v ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, l2RightConv_one]
  | succ k ih => rw [pow_succ', pow_succ, l2RightConv_mul, ih]

private lemma star_l2RightConv {Γ : Type*} [Group Γ] (v : MonoidAlgebra ℂ Γ) :
    star (l2RightConv v) = l2RightConv (groupInvolution v) := by
  classical
  dsimp [l2RightConv]
  rw [star_sum]
  refine Finset.sum_bij (fun h _ ↦ h⁻¹)
    (fun h hh ↦ ?_) (fun h₁ _ h₂ _ h ↦ inv_inj.mp h) (fun h hh ↦ ?_) (fun h _ ↦ ?_)
  · simp only [Finsupp.mem_support_iff, coeff_groupInvolution, inv_inv, ne_eq,
      map_eq_zero] at hh ⊢
    exact hh
  · refine ⟨h⁻¹, ?_, inv_inv h⟩
    simp only [Finsupp.mem_support_iff, coeff_groupInvolution, ne_eq, map_eq_zero] at hh ⊢
    exact hh
  · rw [star_smul, star_l2PermOp, coeff_groupInvolution, inv_inv]
    congr 1
    ext x
    simp [Equiv.mulRight]

private lemma commute_l2LeftConv_l2RightConv {Γ : Type*} [Group Γ]
    (u v : MonoidAlgebra ℂ Γ) :
    Commute (l2LeftConv u) (l2RightConv v) := by
  ext f x
  change l2LeftConv u (l2RightConv v f) x = l2RightConv v (l2LeftConv u f) x
  simp only [l2LeftConv_apply, l2RightConv_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  ring

private lemma inner_single_one_l2LeftConv {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (u : MonoidAlgebra ℂ Γ) :
    inner ℂ (lp.single 2 (1 : Γ) (1 : ℂ)) (l2LeftConv u (lp.single 2 (1 : Γ) (1 : ℂ))) =
      u.coeff 1 := by
  rw [lp.inner_single_left, l2LeftConv_apply, RCLike.inner_apply, map_one, mul_one]
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases h1 : (1 : Γ) ∈ u.coeff.support
  · rw [Finset.sum_eq_single (1 : Γ)]
    · simp
    · intro g _ hg
      have hne : g⁻¹ ≠ (1 : Γ) := fun heq ↦ hg (inv_eq_one.mp heq)
      simp [hne]
    · intro hnot; exact absurd h1 hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp h1]
    intro g hg
    have hne : g⁻¹ ≠ (1 : Γ) := fun heq ↦ h1 (inv_eq_one.mp heq ▸ hg)
    simp [hne]

private lemma inner_single_one_l2RightConv {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (v : MonoidAlgebra ℂ Γ) :
    inner ℂ (lp.single 2 (1 : Γ) (1 : ℂ)) (l2RightConv v (lp.single 2 (1 : Γ) (1 : ℂ))) =
      v.coeff 1 := by
  rw [lp.inner_single_left, l2RightConv_apply, RCLike.inner_apply, map_one, mul_one]
  simp only [lp.coeFn_single, Pi.single_apply]
  by_cases h1 : (1 : Γ) ∈ v.coeff.support
  · rw [Finset.sum_eq_single (1 : Γ)]
    · simp
    · intro h _ hh
      have hne : h⁻¹ ≠ (1 : Γ) := fun heq ↦ hh (inv_eq_one.mp heq)
      simp [hne]
    · intro hnot; exact absurd h1 hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp h1]
    intro h hh
    have hne : h⁻¹ ≠ (1 : Γ) := fun heq ↦ h1 (inv_eq_one.mp heq ▸ hh)
    simp [hne]

private lemma inner_single_one_l2LeftConv_mul_l2RightConv {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (u v : MonoidAlgebra ℂ Γ) :
    inner ℂ (lp.single 2 (1 : Γ) (1 : ℂ))
        ((l2LeftConv u * l2RightConv v) (lp.single 2 (1 : Γ) (1 : ℂ))) =
      (u * v).coeff 1 := by
  change inner ℂ (lp.single 2 (1 : Γ) (1 : ℂ))
      (l2LeftConv u (l2RightConv v (lp.single 2 (1 : Γ) (1 : ℂ)))) = (u * v).coeff 1
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
    l2LeftConv_apply, MonoidAlgebra.coeff_mul]
  have hright : ∀ x : Γ,
      l2RightConv v (lp.single 2 (1 : Γ) (1 : ℂ)) x = v.coeff x := by
    intro x
    rw [l2RightConv_apply]
    simp only [lp.coeFn_single, Pi.single_apply]
    by_cases hx : x ∈ v.coeff.support
    · rw [Finset.sum_eq_single x]
      · simp
      · intro h _ hh
        have hne : x * h⁻¹ ≠ 1 := fun heq ↦ hh (eq_of_mul_inv_eq_one heq).symm
        simp [hne]
      · intro hnot; exact absurd hx hnot
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hx]
      intro h hh
      have hne : x * h⁻¹ ≠ 1 := fun heq ↦ hx ((eq_of_mul_inv_eq_one heq) ▸ hh)
      simp [hne]
  simp_rw [mul_one, hright]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_eq_single g⁻¹]
  · simp
  · intro h _ hh
    have hne : g * h ≠ 1 := fun heq ↦ hh (eq_inv_of_mul_eq_one_right heq)
    simp [hne]
  · intro _
    simp

private noncomputable def cstarOpSqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (P : E →L[ℂ] E) :
    { S : E →L[ℂ] E // star S = S ∧
      (∀ T : E →L[ℂ] E, P = T * star T → S ^ 2 = P) ∧
      (∀ Q : E →L[ℂ] E, Commute Q P → Commute Q S) } := by
  let _ := CStarAlgebra.spectralOrder (E →L[ℂ] E)
  let _ := CStarAlgebra.spectralOrderedRing (E →L[ℂ] E)
  let _ := IsStarNormal.instContinuousFunctionalCalculus (A := E →L[ℂ] E)
  let _ := (IsStarNormal.instNonUnitalContinuousFunctionalCalculus
    (A := E →L[ℂ] E)).toNonUnitalContinuousFunctionalCalculus
  let _ := CStarAlgebra.instNonnegSpectrumClass (A := E →L[ℂ] E)
  refine ⟨CFC.sqrt P, (CFC.sqrt_nonneg P).isSelfAdjoint.star_eq, ?_, ?_⟩
  · intro T hT
    rw [sq]
    exact CFC.sqrt_mul_sqrt_self P (ha := hT ▸ mul_star_self_nonneg T)
  · intro Q hQP
    exact (Commute.cfcₙ_nnreal hQP.symm _).symm

private noncomputable def cstarOpFactorCheck {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : @LE.le _ (CStarAlgebra.spectralOrder (E →L[ℂ] E)).toLE 0 T) :
    { S : E →L[ℂ] E // T = star S * S } := by
  let _ := CStarAlgebra.spectralOrder (E →L[ℂ] E)
  let _ := CStarAlgebra.spectralOrderedRing (E →L[ℂ] E)
  let _ := IsStarNormal.instContinuousFunctionalCalculus (A := E →L[ℂ] E)
  let _ := (IsStarNormal.instNonUnitalContinuousFunctionalCalculus
    (A := E →L[ℂ] E)).toNonUnitalContinuousFunctionalCalculus
  let _ := CStarAlgebra.instNonnegSpectrumClass (A := E →L[ℂ] E)
  exact ⟨CFC.sqrt T, by
    rw [(CFC.sqrt_nonneg T).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self T]⟩

/-- **Remarks 4.4–4.5**:
noncommutative convolution Hölder inequality on any discrete group $\Gamma$ (abelian or not):
$$\left|\left[\tilde k * (a * \tilde a)^{*(j-1)} * a\right](1)\right| \le
\left[(\tilde k * k)^{*j}(1)\right]^{1/(2j)}
\left[(\tilde a * a)^{*j}(1)\right]^{(2j-1)/(2j)}.$$ -/
theorem convolution_hoelder_group {Γ : Type*} [Group Γ] {j : ℕ} (hj : 1 ≤ j)
    (a k : MonoidAlgebra ℂ Γ) :
    ‖(groupInvolution k * groupAltPow j a).coeff 1‖ ≤
      (((groupGramPow j k).coeff 1).re) ^ (1 / (2 * (j : ℝ))) *
        (((groupGramPow j a).coeff 1).re) ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
  classical
  let _ : PartialOrder (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
    CStarAlgebra.spectralOrder (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)
  have : StarOrderedRing (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
    CStarAlgebra.spectralOrderedRing (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2)
  have : NonnegSpectrumClass ℝ (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) :=
    CStarAlgebra.instNonnegSpectrumClass
  let e₁ : lp (fun _ : Γ ↦ ℂ) 2 := lp.single 2 (1 : Γ) (1 : ℂ)
  let Ta : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 := l2LeftConv a
  let Tk : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 := l2RightConv (groupInvolution k)
  let P' : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 := Ta * star Ta
  let Q' : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 := Tk * star Tk
  have hP'_nonneg : 0 ≤ P' := mul_star_self_nonneg Ta
  have hQ'_nonneg : 0 ≤ Q' := mul_star_self_nonneg Tk
  have hcomm_Tk_Ta : Commute Tk Ta := (commute_l2LeftConv_l2RightConv a (groupInvolution k)).symm
  have hcomm_Tk_starTa : Commute Tk (star Ta) := by
    change Commute (l2RightConv (groupInvolution k)) (star (l2LeftConv a))
    rw [star_l2LeftConv]
    exact (commute_l2LeftConv_l2RightConv (groupInvolution a) (groupInvolution k)).symm
  have hcomm_Tk_P' : Commute Tk P' := hcomm_Tk_Ta.mul_right hcomm_Tk_starTa
  have hcomm_starTk_P' : Commute (star Tk) P' := by
    change Commute (star (l2RightConv (groupInvolution k))) (Ta * star Ta)
    rw [star_l2RightConv]
    have h1 : Commute (l2RightConv (groupInvolution (groupInvolution k))) Ta :=
      (commute_l2LeftConv_l2RightConv a _).symm
    have h2 : Commute (l2RightConv (groupInvolution (groupInvolution k))) (star Ta) := by
      change Commute _ (star (l2LeftConv a))
      rw [star_l2LeftConv]
      exact (commute_l2LeftConv_l2RightConv (groupInvolution a) _).symm
    exact h1.mul_right h2
  have hcomm_Q'_P' : Commute Q' P' := hcomm_Tk_P'.mul_left hcomm_starTk_P'
  let SP_pack := cstarOpSqrt P'
  let SP : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2 := SP_pack.1
  have hSP_sa : star SP = SP := SP_pack.2.1
  have hSP_sq : SP ^ 2 = P' := SP_pack.2.2.1 Ta rfl
  have hSP_pow : SP ^ (2 * (j - 1)) = P' ^ (j - 1) := by
    rw [pow_mul, hSP_sq]
  have hcomm_Tk_SP : Commute Tk SP := SP_pack.2.2.2 Tk hcomm_Tk_P'
  have hcomm_Q'_SP : Commute Q' SP := SP_pack.2.2.2 Q' hcomm_Q'_P'
  have hlhs_eq :
      (groupInvolution k * groupAltPow j a).coeff 1 =
        inner ℂ e₁ ((Tk * P' ^ (j - 1) * Ta) e₁) := by
    have hP'_eq : P' = l2LeftConv (a * groupInvolution a) := by
      dsimp [P', Ta]; rw [star_l2LeftConv, l2LeftConv_mul]
    have halt_eq : P' ^ (j - 1) * Ta = l2LeftConv (groupAltPow j a) := by
      rw [hP'_eq, ← l2LeftConv_pow, ← l2LeftConv_mul, groupAltPow_def]
    have hcomm_Tk_alt : Commute Tk (P' ^ (j - 1) * Ta) :=
      (hcomm_Tk_P'.pow_right (j - 1)).mul_right hcomm_Tk_Ta
    rw [mul_assoc Tk, hcomm_Tk_alt.eq, halt_eq,
      inner_single_one_l2LeftConv_mul_l2RightConv, coeff_mul_one_comm]
  have hinner_split :
      inner ℂ e₁ ((Tk * P' ^ (j - 1) * Ta) e₁) =
        inner ℂ ((star Tk * SP ^ (j - 1)) e₁) ((SP ^ (j - 1) * Ta) e₁) := by
    have hmul_eq : Tk * P' ^ (j - 1) * Ta =
        (SP ^ (j - 1) * Tk) * (SP ^ (j - 1) * Ta) := by
      calc Tk * P' ^ (j - 1) * Ta
          = Tk * (SP ^ (j - 1) * SP ^ (j - 1)) * Ta := by
              rw [← hSP_pow, two_mul (j - 1), pow_add]
        _ = (Tk * SP ^ (j - 1)) * (SP ^ (j - 1) * Ta) := by simp only [mul_assoc]
        _ = (SP ^ (j - 1) * Tk) * (SP ^ (j - 1) * Ta) := by
              rw [(hcomm_Tk_SP.pow_right (j - 1)).eq]
    rw [hmul_eq]
    change inner ℂ e₁ ((SP ^ (j - 1) * Tk) ((SP ^ (j - 1) * Ta) e₁)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_pow, hSP_sa]
  have hnorm_left :
      ‖(star Tk * SP ^ (j - 1)) e₁‖ ^ 2 = (inner ℂ e₁ ((Q' * P' ^ (j - 1)) e₁)).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star, star_pow, hSP_sa]
    change (inner ℂ e₁ (((SP ^ (j - 1) * Tk) * (star Tk * SP ^ (j - 1))) e₁)).re = _
    congr 3
    have hc : Commute Q' (SP ^ (j - 1)) := hcomm_Q'_SP.pow_right (j - 1)
    calc SP ^ (j - 1) * Tk * (star Tk * SP ^ (j - 1))
        = SP ^ (j - 1) * (Q' * SP ^ (j - 1)) := by dsimp [Q']; simp only [mul_assoc]
      _ = SP ^ (j - 1) * (SP ^ (j - 1) * Q') := by rw [hc.eq]
      _ = (SP ^ (j - 1) * SP ^ (j - 1)) * Q' := by simp only [mul_assoc]
      _ = P' ^ (j - 1) * Q' := by
            rw [← pow_add, ← two_mul, hSP_pow]
      _ = Q' * P' ^ (j - 1) := (hcomm_Q'_P'.pow_right (j - 1)).symm.eq
  have hnorm_right :
      ‖(SP ^ (j - 1) * Ta) e₁‖ ^ 2 = ((groupGramPow j a).coeff 1).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_pow, hSP_sa]
    change (inner ℂ e₁ (((star Ta * SP ^ (j - 1)) * (SP ^ (j - 1) * Ta)) e₁)).re = _
    have hmul : star Ta * SP ^ (j - 1) * (SP ^ (j - 1) * Ta) =
        l2LeftConv (groupGramPow j a) := by
      have h1 : star Ta * SP ^ (j - 1) * (SP ^ (j - 1) * Ta) =
          star Ta * (Ta * star Ta) ^ (j - 1) * Ta := by
        dsimp [P'] at hSP_pow
        rw [mul_assoc (star Ta), ← mul_assoc (SP ^ (j - 1)), ← pow_add, ← two_mul, hSP_pow,
          ← mul_assoc]
      have h2 : star Ta * (Ta * star Ta) ^ (j - 1) * Ta = (star Ta * Ta) ^ j := by
        have hshift : ∀ m : ℕ, star Ta * (Ta * star Ta) ^ m * Ta = (star Ta * Ta) ^ (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
              calc star Ta * (Ta * star Ta) ^ (m + 1) * Ta
                  = (star Ta * (Ta * star Ta) ^ m * Ta) * (star Ta * Ta) := by
                      rw [pow_succ]; simp only [mul_assoc]
                _ = (star Ta * Ta) ^ (m + 1) * (star Ta * Ta) := by rw [ihm]
                _ = (star Ta * Ta) ^ (m + 2) := (pow_succ _ (m + 1)).symm
        rw [hshift (j - 1), Nat.sub_add_cancel hj]
      rw [h1, h2]
      dsimp [Ta]
      rw [groupGramPow_def, star_l2LeftConv, ← l2LeftConv_mul, ← l2LeftConv_pow]
    rw [hmul, inner_single_one_l2LeftConv]
  have hQ'_pow : (inner ℂ e₁ ((Q' ^ j) e₁)).re = ((groupGramPow j k).coeff 1).re := by
    have hQ'_eq : Q' = l2RightConv (k * groupInvolution k) := by
      dsimp [Q', Tk]
      rw [star_l2RightConv, ← l2RightConv_mul]
      have hinv : groupInvolution (groupInvolution k) = k := by ext γ; simp
      rw [hinv]
    rw [hQ'_eq, ← l2RightConv_pow, inner_single_one_l2RightConv]
    have hshift : ((k * groupInvolution k) ^ j).coeff 1 = ((groupGramPow j k).coeff 1) := by
      have hpow_shift : ∀ m : ℕ, (k * groupInvolution k) ^ (m + 1) =
          k * (groupInvolution k * k) ^ m * groupInvolution k := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            calc (k * groupInvolution k) ^ (m + 2)
                = (k * groupInvolution k) ^ (m + 1) * (k * groupInvolution k) := pow_succ _ (m + 1)
              _ = (k * (groupInvolution k * k) ^ m * groupInvolution k) *
                    (k * groupInvolution k) := by rw [ihm]
              _ = k * ((groupInvolution k * k) ^ m * (groupInvolution k * k)) *
                    groupInvolution k := by simp only [mul_assoc]
              _ = k * (groupInvolution k * k) ^ (m + 1) * groupInvolution k := by
                    rw [← pow_succ]
      rw [← Nat.sub_add_cancel hj, hpow_shift (j - 1), coeff_mul_one_comm,
        ← mul_assoc (groupInvolution k), ← pow_succ', groupGramPow_def]
    rw [hshift]
  have hP'_pow : (inner ℂ e₁ ((P' ^ j) e₁)).re = ((groupGramPow j a).coeff 1).re := by
    have hP'_eq : P' = l2LeftConv (a * groupInvolution a) := by
      dsimp [P', Ta]; rw [star_l2LeftConv, l2LeftConv_mul]
    rw [hP'_eq, ← l2LeftConv_pow, inner_single_one_l2LeftConv]
    have hpow_shift : ∀ m : ℕ, (a * groupInvolution a) ^ (m + 1) =
        a * (groupInvolution a * a) ^ m * groupInvolution a := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          calc (a * groupInvolution a) ^ (m + 2)
              = (a * groupInvolution a) ^ (m + 1) * (a * groupInvolution a) := pow_succ _ (m + 1)
            _ = (a * (groupInvolution a * a) ^ m * groupInvolution a) *
                  (a * groupInvolution a) := by rw [ihm]
            _ = a * ((groupInvolution a * a) ^ m * (groupInvolution a * a)) *
                  groupInvolution a := by simp only [mul_assoc]
            _ = a * (groupInvolution a * a) ^ (m + 1) * groupInvolution a := by
                  rw [← pow_succ]
    rw [← Nat.sub_add_cancel hj, hpow_shift (j - 1), coeff_mul_one_comm,
      ← mul_assoc (groupInvolution a), ← pow_succ', groupGramPow_def]
  let ω : (lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2) →L[ℂ] ℂ :=
    (innerSL ℂ e₁).comp (ContinuousLinearMap.apply ℂ (lp (fun _ : Γ ↦ ℂ) 2) e₁)
  have hω_nonneg : ∀ T : lp (fun _ : Γ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ↦ ℂ) 2,
      0 ≤ T → 0 ≤ (ω T).re := by
    intro T hT
    obtain ⟨S, hS⟩ := cstarOpFactorCheck T hT
    dsimp [ω]
    rw [hS]
    change 0 ≤ (inner ℂ e₁ (star S (S e₁))).re
    rw [← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_star]
    exact inner_self_nonneg (𝕜 := ℂ)
  have hyoung := commuting_cstar_young_pow hQ'_nonneg hP'_nonneg hcomm_Q'_P' hj ω hω_nonneg
  dsimp [ω] at hyoung
  rw [hQ'_pow, hP'_pow] at hyoung
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hQ_nonneg : 0 ≤ ((groupGramPow j k).coeff 1).re := by
    rw [← hQ'_pow]; exact hω_nonneg _ (cstar_pow_nonneg hQ'_nonneg j)
  have hP_nonneg : 0 ≤ ((groupGramPow j a).coeff 1).re := by
    rw [← hP'_pow]; exact hω_nonneg _ (cstar_pow_nonneg hP'_nonneg j)
  have hleft_sqrt :
      ‖(star Tk * SP ^ (j - 1)) e₁‖ ≤
        (((groupGramPow j k).coeff 1).re) ^ (1 / (2 * (j : ℝ))) *
          (((groupGramPow j a).coeff 1).re) ^ (((j : ℝ) - 1) / (2 * (j : ℝ))) := by
    calc ‖(star Tk * SP ^ (j - 1)) e₁‖
        = Real.sqrt (‖(star Tk * SP ^ (j - 1)) e₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt ((inner ℂ e₁ ((Q' * P' ^ (j - 1)) e₁)).re) := by rw [hnorm_left]
      _ ≤ Real.sqrt ((((groupGramPow j k).coeff 1).re) ^ (1 / (j : ℝ)) *
            (((groupGramPow j a).coeff 1).re) ^ (((j : ℝ) - 1) / (j : ℝ))) :=
            Real.sqrt_le_sqrt hyoung
      _ = Real.sqrt ((((groupGramPow j k).coeff 1).re) ^ (1 / (j : ℝ))) *
            Real.sqrt ((((groupGramPow j a).coeff 1).re) ^ (((j : ℝ) - 1) / (j : ℝ))) :=
            Real.sqrt_mul (Real.rpow_nonneg hQ_nonneg _) _
      _ = (((groupGramPow j k).coeff 1).re) ^ (1 / (2 * (j : ℝ))) *
            (((groupGramPow j a).coeff 1).re) ^ (((j : ℝ) - 1) / (2 * (j : ℝ))) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hQ_nonneg,
              ← Real.rpow_mul hP_nonneg]
            congr 2 <;> ring
  have hright_sqrt :
      ‖(SP ^ (j - 1) * Ta) e₁‖ = (((groupGramPow j a).coeff 1).re) ^ (1 / (2 : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_right, Real.sqrt_eq_rpow]
  calc ‖(groupInvolution k * groupAltPow j a).coeff 1‖
      = ‖inner ℂ ((star Tk * SP ^ (j - 1)) e₁) ((SP ^ (j - 1) * Ta) e₁)‖ := by
          rw [hlhs_eq, hinner_split]
    _ ≤ ‖(star Tk * SP ^ (j - 1)) e₁‖ * ‖(SP ^ (j - 1) * Ta) e₁‖ :=
          norm_inner_le_norm _ _
    _ ≤ ((((groupGramPow j k).coeff 1).re) ^ (1 / (2 * (j : ℝ))) *
          (((groupGramPow j a).coeff 1).re) ^ (((j : ℝ) - 1) / (2 * (j : ℝ)))) *
          (((groupGramPow j a).coeff 1).re) ^ (1 / (2 : ℝ)) := by
          rw [hright_sqrt]
          exact mul_le_mul_of_nonneg_right hleft_sqrt (Real.rpow_nonneg hP_nonneg _)
    _ = (((groupGramPow j k).coeff 1).re) ^ (1 / (2 * (j : ℝ))) *
          (((groupGramPow j a).coeff 1).re) ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
          have hexp_ne : ((j : ℝ) - 1) / (2 * (j : ℝ)) + 1 / (2 : ℝ) ≠ 0 := by
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            positivity
          rw [mul_assoc, ← Real.rpow_add' hP_nonneg hexp_ne]
          congr 2
          field_simp
          ring

/-- **Remark 4.4**: convolution Hölder inequality on
`AddMonoidAlgebra ℂ ℤ`:
$$\left|\left[\tilde k * (a * \tilde a)^{*(j-1)} * a\right](0)\right| \le
\left[(\tilde k * k)^{*j}(0)\right]^{1/(2j)}
\left[(\tilde a * a)^{*j}(0)\right]^{(2j-1)/(2j)}.$$ -/
theorem convolution_hoelder_int {j : ℕ} (hj : 1 ≤ j) (a k : AddMonoidAlgebra ℂ ℤ) :
    ‖(discreteInvolution k * discreteAltPow j a).coeff 0‖ ≤
      (((discreteGramPow j k).coeff 0).re) ^ (1 / (2 * (j : ℝ))) *
        (((discreteGramPow j a).coeff 0).re) ^ ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) := by
  let e : AddMonoidAlgebra ℂ ℤ ≃+* MonoidAlgebra ℂ (Multiplicative ℤ) :=
    AddMonoidAlgebra.toMultiplicative ℂ ℤ
  have he_coeff : ∀ (u : AddMonoidAlgebra ℂ ℤ) (m : ℤ),
      (e u).coeff (Multiplicative.ofAdd m) = u.coeff m := by
    intro u m
    change (u.coeff.mapDomain Multiplicative.ofAdd) (Multiplicative.ofAdd m) = u.coeff m
    rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single m]
    · simp
    · intro r _ hr; simp [hr]
    · intro _; simp
  have he_inv : ∀ u : AddMonoidAlgebra ℂ ℤ, e (discreteInvolution u) = groupInvolution (e u) := by
    intro u
    ext γ
    obtain ⟨m, rfl⟩ := Multiplicative.ofAdd.surjective γ
    rw [he_coeff, coeff_discreteInvolution, coeff_groupInvolution, ← ofAdd_neg, he_coeff]
  have he_gram : ∀ u : AddMonoidAlgebra ℂ ℤ, e (discreteGramPow j u) = groupGramPow j (e u) := by
    intro u
    rw [discreteGramPow_def, groupGramPow_def, map_pow, map_mul, he_inv]
  have he_alt : ∀ u : AddMonoidAlgebra ℂ ℤ, e (discreteAltPow j u) = groupAltPow j (e u) := by
    intro u
    rw [discreteAltPow_def, groupAltPow_def, map_mul, map_pow, map_mul, he_inv]
  have h := convolution_hoelder_group (Γ := Multiplicative ℤ) hj (e a) (e k)
  have h1 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (0 : ℤ) := rfl
  rw [h1, ← he_inv, ← he_alt, ← map_mul, he_coeff, ← he_gram, he_coeff, ← he_gram, he_coeff] at h
  exact h

end GroupConvolutionHoelder

end Papers.arxiv_2105_11642
