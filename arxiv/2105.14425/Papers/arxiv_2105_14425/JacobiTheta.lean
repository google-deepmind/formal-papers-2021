module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Multivariate Shifted Jacobi Theta Series and Modular Transformation

Convergence and Poisson-resummation modular transformation for `n`-dimensional shifted lattice
theta series associated with a real positive-definite matrix `Y`, together with the Matsubara
loop-sum specialization used in the near-bulk parametric representation (`arXiv:2105.14425v2`).

## Main declarations

* `Papers.arxiv_2105_14425.summable_cexp_neg_quadraticForm`: absolute convergence of the
  `n`-dimensional shifted Jacobi theta series for any real positive-definite matrix `Y` and `0 < t`.
* `Papers.arxiv_2105_14425.tsum_cexp_neg_quadraticForm`: multivariate shifted Jacobi theta
  modular transformation formula.
* `Papers.arxiv_2105_14425.tsum_cexp_neg_matsubara_quadraticForm`: specialization to the
  Matsubara loop lattice sum with `t = 4 * π / L_α^2`, `g = -Y⁻¹ *ᵥ btilde`, and `h = 0`,
  reindexed via `a ↦ -a` to match the near-bulk phase convention.

## Source correspondence

* `CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
  - Section 4 (``), Eqs. (508)–(515) and (519)–(538):
    `summable_cexp_neg_quadraticForm`, `tsum_cexp_neg_quadraticForm`,
    `tsum_cexp_neg_matsubara_quadraticForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2105_14425

private lemma posDef_eigenvectorUnitary_mul_transpose {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma posDef_spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    A = (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.isHermitian.eigenvalues *
      (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hA.isHermitian.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h

private lemma summable_exp_neg_mul_add_sq {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-c * ((k : ℝ) + u) ^ 2) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h_nat : Summable fun n : ℕ ↦
      Real.exp (c * u ^ 2) * ((c / 2)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      simpa using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (h1.mul_left (c / 2)⁻¹).mul_left _
  have h_bound : ∀ m : ℕ,
      Real.exp (-(c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) ≤
        (c / 2)⁻¹ * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    intro m
    have hm_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h_exp : (c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
        Real.exp ((c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2)]
    rw [show -(c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2 = -((c / 2) * ((m + 1 : ℕ) : ℝ) ^ 2) by ring,
      Real.exp_neg, one_div (((m + 1 : ℕ) : ℝ) ^ 2), ← mul_inv]
    exact inv_anti₀ (mul_pos hc2 hm_pos) h_exp
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_nat_add_iff 1).mp ?_, (summable_nat_add_iff 1).mp ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) h_nat
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 / 2 - u ^ 2 ≤ (((n + 1 : ℕ) : ℝ) + u) ^ 2 := by
      linarith [sq_nonneg (((n + 1 : ℕ) : ℝ) + 2 * u)]
    have hexp : Real.exp (-c * (((n + 1 : ℕ) : ℝ) + u) ^ 2) ≤
        Real.exp (c * u ^ 2) * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    simpa using hexp.trans (mul_le_mul_of_nonneg_left (h_bound n) (Real.exp_pos _).le)
  · refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_) h_nat
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 / 2 - u ^ 2 ≤ (-((n + 1 : ℕ) : ℝ) + u) ^ 2 := by
      linarith [sq_nonneg (-((n + 1 : ℕ) : ℝ) + 2 * u)]
    have hexp : Real.exp (-c * (-((n + 1 : ℕ) : ℝ) + u) ^ 2) ≤
        Real.exp (c * u ^ 2) * Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    simpa using hexp.trans (mul_le_mul_of_nonneg_left (h_bound n) (Real.exp_pos _).le)

private lemma summable_pi_int_of_nonneg {n : ℕ} {f : Fin n → ℤ → ℝ}
    (hf_nonneg : ∀ i k, 0 ≤ f i k) (hf_sum : ∀ i, Summable (f i)) :
    Summable fun a : Fin n → ℤ ↦ ∏ i : Fin n, f i (a i) := by
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    let e : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    have h_eq : (fun p : ℤ × (Fin m → ℤ) ↦ ∏ i : Fin (m + 1), f i (e p i)) =
        fun p : ℤ × (Fin m → ℤ) ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
      ext p
      simp [e, Fin.prod_univ_succ]
    rw [← e.summable_iff]
    change Summable fun p : ℤ × (Fin m → ℤ) ↦ ∏ i : Fin (m + 1), f i (e p i)
    rw [h_eq]
    refine (summable_prod_of_nonneg
      (f := fun p : ℤ × (Fin m → ℤ) ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
      fun p ↦ mul_nonneg (hf_nonneg 0 p.1)
        (Finset.prod_nonneg fun j _ ↦ hf_nonneg j.succ (p.2 j))).mpr ⟨?_, ?_⟩
    · intro k
      exact (ih (fun j ↦ hf_nonneg j.succ) (fun j ↦ hf_sum j.succ)).mul_left (f 0 k)
    · simp_rw [tsum_mul_left]
      exact (hf_sum 0).mul_right _

/-- Summability of the `n`-dimensional shifted Jacobi theta series for a real positive-definite
matrix `Y` and parameter `0 < t`. -/
theorem summable_cexp_neg_quadraticForm {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (g h : Fin n → ℝ) :
    Summable fun a : Fin n → ℤ ↦
      Complex.exp (-Real.pi * t * dotProduct (fun i ↦ (a i : ℝ) + g i)
        (Y *ᵥ fun i ↦ (a i : ℝ) + g i) +
        2 * Real.pi * Complex.I * dotProduct h (fun i ↦ (a i : ℝ))) := by
  cases n with
  | zero => exact (hasSum_fintype _).summable
  | succ m =>
    let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hY.isHermitian.eigenvectorUnitary
    let d : Fin (m + 1) → ℝ := hY.isHermitian.eigenvalues
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hY.eigenvalues_pos i
    have hUU : U * Uᵀ = 1 := posDef_eigenvectorUnitary_mul_transpose hY
    have h_quad_lb (x : Fin (m + 1) → ℝ) :
        c * (∑ i : Fin (m + 1), x i ^ 2) ≤ dotProduct x (Y *ᵥ x) := by
      have h1 : dotProduct x (Y *ᵥ x) = ∑ i : Fin (m + 1), d i * (Uᵀ *ᵥ x) i ^ 2 := by
        rw [posDef_spectral_eq hY]
        simp only [← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i : Fin (m + 1), (Uᵀ *ᵥ x) i ^ 2 = ∑ i : Fin (m + 1), x i ^ 2 := by
        have h_dot : dotProduct (Uᵀ *ᵥ x) (Uᵀ *ᵥ x) = dotProduct x x := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
            Matrix.one_mulVec]
        simpa [dotProduct, sq] using h_dot
      rw [h1, ← h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Finset.inf'_le d (Finset.mem_univ i)
    have h_dom : Summable fun a : Fin (m + 1) → ℤ ↦
        ∏ i : Fin (m + 1), Real.exp (-(Real.pi * t * c) * ((a i : ℝ) + g i) ^ 2) :=
      summable_pi_int_of_nonneg
        (f := fun (i : Fin (m + 1)) (k : ℤ) ↦ Real.exp (-(Real.pi * t * c) * ((k : ℝ) + g i) ^ 2))
        (fun _ _ ↦ (Real.exp_pos _).le)
        (fun i ↦ summable_exp_neg_mul_add_sq (by positivity) (g i))
    refine h_dom.of_norm_bounded fun a ↦ ?_
    rw [Complex.norm_exp]
    have h_re : (-Real.pi * t * dotProduct (fun i ↦ (a i : ℝ) + g i)
          (Y *ᵥ fun i ↦ (a i : ℝ) + g i) +
          2 * Real.pi * Complex.I * dotProduct h (fun i ↦ (a i : ℝ))).re =
        -Real.pi * t * dotProduct (fun i ↦ (a i : ℝ) + g i)
          (Y *ᵥ fun i ↦ (a i : ℝ) + g i) := by
      have hz : ((-Real.pi * t * dotProduct (fun i ↦ (a i : ℝ) + g i)
            (Y *ᵥ fun i ↦ (a i : ℝ) + g i) : ℝ) : ℂ) +
          ((2 * Real.pi * dotProduct h (fun i ↦ (a i : ℝ)) : ℝ) : ℂ) * Complex.I =
          -Real.pi * t * dotProduct (fun i ↦ (a i : ℝ) + g i)
            (Y *ᵥ fun i ↦ (a i : ℝ) + g i) +
          2 * Real.pi * Complex.I * dotProduct h (fun i ↦ (a i : ℝ)) := by
        push_cast
        ring
      rw [← hz, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    rw [h_re, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hlb := h_quad_lb (fun i ↦ (a i : ℝ) + g i)
    have h_sum_eq : (∑ i : Fin (m + 1), -(Real.pi * t * c) * ((a i : ℝ) + g i) ^ 2) =
        -Real.pi * t * (c * ∑ i : Fin (m + 1), ((a i : ℝ) + g i) ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    rw [h_sum_eq]
    have hmul := mul_le_mul_of_nonneg_left hlb (mul_nonneg Real.pi_pos.le ht.le)
    linarith

private def finSuccEquivUnitSum (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ ↦ 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ ↦ rfl) i
  right_inv x := Sum.casesOn x (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma dotProduct_finSucc {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.PosDef) (x₀ : ℝ) (x' : Fin n → ℝ) :
    dotProduct (Fin.cons x₀ x') (Y *ᵥ Fin.cons x₀ x') =
      Y 0 0 * x₀ ^ 2 + 2 * dotProduct (fun j ↦ Y 0 j.succ) x' * x₀ +
        dotProduct x' (Y.submatrix Fin.succ Fin.succ *ᵥ x') := by
  have hsymm : ∀ j : Fin n, Y j.succ 0 = Y 0 j.succ := fun j ↦ by
    have h := congrFun (congrFun hY.isHermitian.eq 0) j.succ
    simpa using h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have h1 : (∑ i : Fin n, x₀ * (Y 0 i.succ * x' i)) =
      (∑ i : Fin n, Y 0 i.succ * x' i) * x₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin n, x' i * (Y i.succ 0 * x₀ + ∑ j : Fin n, Y i.succ j.succ * x' j)) =
      (∑ i : Fin n, Y 0 i.succ * x' i) * x₀ +
        ∑ i : Fin n, x' i * ∑ j : Fin n, Y i.succ j.succ * x' j := by
    simp_rw [mul_add, Finset.sum_add_distrib, hsymm]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [Matrix.submatrix_apply]
  rw [mul_add, Finset.mul_sum, h1, h2]
  ring

private lemma schurComplement_posDef {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.PosDef) :
    (Y.submatrix Fin.succ Fin.succ -
      (Y 0 0)⁻¹ • Matrix.vecMulVec (fun j : Fin n ↦ Y 0 j.succ)
        (fun j : Fin n ↦ Y 0 j.succ)).PosDef := by
  let y₀₀ : ℝ := Y 0 0
  let b : Fin n → ℝ := fun j ↦ Y 0 j.succ
  let Y' : Matrix (Fin n) (Fin n) ℝ := Y.submatrix Fin.succ Fin.succ
  let S : Matrix (Fin n) (Fin n) ℝ := Y' - y₀₀⁻¹ • Matrix.vecMulVec b b
  have hy₀₀ : 0 < y₀₀ := hY.diag_pos
  have hS_symm : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    have hY' : Y' j i = Y' i j := by
      have h := congrFun (congrFun hY.isHermitian.eq i.succ) j.succ
      simpa [Y'] using h
    simp only [Matrix.transpose_apply, S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, b]
    rw [hY', mul_comm (Y 0 j.succ) (Y 0 i.succ)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_symm fun v hv ↦ ?_
  let w : Fin (n + 1) → ℝ := Fin.cons (-y₀₀⁻¹ * dotProduct b v) v
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    ext j
    have hj := congrFun h0 j.succ
    simpa [w] using hj
  have h_eq : dotProduct w (Y *ᵥ w) = dotProduct v (S *ᵥ v) := by
    rw [dotProduct_finSucc Y hY (-y₀₀⁻¹ * dotProduct b v) v]
    have hS_quad : dotProduct v (S *ᵥ v) =
        dotProduct v (Y' *ᵥ v) - y₀₀⁻¹ * (dotProduct b v) ^ 2 := by
      simp only [S, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      congr 2
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq]
      have h_term : ∀ i j : Fin n, v i * (b i * b j * v j) = (b j * v j) * (b i * v i) :=
        fun i j ↦ by ring
      simp_rw [h_term, ← Finset.sum_mul]
    rw [hS_quad]
    change y₀₀ * (-y₀₀⁻¹ * dotProduct b v) ^ 2 +
        2 * dotProduct b v * (-y₀₀⁻¹ * dotProduct b v) + dotProduct v (Y' *ᵥ v) =
      dotProduct v (Y' *ᵥ v) - y₀₀⁻¹ * dotProduct b v ^ 2
    field_simp [hy₀₀.ne']
    ring
  change 0 < dotProduct v (S *ᵥ v)
  rw [← h_eq]
  exact hY.dotProduct_mulVec_pos hw

private lemma det_eq_zero_zero_mul_schur {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.PosDef) :
    Y.det = Y 0 0 * (Y.submatrix Fin.succ Fin.succ -
      (Y 0 0)⁻¹ • Matrix.vecMulVec (fun j : Fin n ↦ Y 0 j.succ)
        (fun j : Fin n ↦ Y 0 j.succ)).det := by
  let e := finSuccEquivUnitSum n
  let y₀₀ : ℝ := Y 0 0
  let b : Fin n → ℝ := fun j ↦ Y 0 j.succ
  let Y' : Matrix (Fin n) (Fin n) ℝ := Y.submatrix Fin.succ Fin.succ
  let A₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ y₀₀
  let B : Matrix Unit (Fin n) ℝ := Matrix.replicateRow Unit b
  let C : Matrix (Fin n) Unit ℝ := Matrix.replicateCol Unit b
  have hy₀₀ : y₀₀ ≠ 0 := hY.diag_pos.ne'
  have hsub : Y.submatrix e.symm e.symm = Matrix.fromBlocks A₁₁ B C Y' := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [e, finSuccEquivUnitSum, A₁₁, y₀₀]
    · simp [e, finSuccEquivUnitSum, B, b]
    · have hsymm : Y i.succ 0 = Y 0 i.succ := by
        have h := congrFun (congrFun hY.isHermitian.eq 0) i.succ
        simpa using h
      simp [e, finSuccEquivUnitSum, C, b, hsymm]
    · simp [e, finSuccEquivUnitSum, Y']
  have hInvA : Invertible A₁₁ := invertibleOfLeftInverse _ (Matrix.of fun _ _ ↦ y₀₀⁻¹) (by
    ext i j
    simp [A₁₁, Matrix.mul_apply, hy₀₀])
  have hinvA : ⅟A₁₁ = Matrix.of fun _ _ ↦ y₀₀⁻¹ := by
    refine invOf_eq_left_inv ?_
    ext i j
    simp [A₁₁, Matrix.mul_apply, hy₀₀]
  have h_schur : Y' - C * ⅟A₁₁ * B = Y' - y₀₀⁻¹ • Matrix.vecMulVec b b := by
    rw [hinvA]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, C, B,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    ring
  rw [← Matrix.det_submatrix_equiv_self e.symm Y, hsub, Matrix.det_fromBlocks₁₁, h_schur]
  simp only [Matrix.det_unique, Matrix.of_apply, A₁₁, y₀₀, Y', b]

private lemma inv_quad_finSucc {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hY : Y.PosDef) (v₀ : ℝ) (v' : Fin n → ℝ) :
    dotProduct (Fin.cons v₀ v') (Y⁻¹ *ᵥ Fin.cons v₀ v') =
      v₀ ^ 2 / Y 0 0 +
        dotProduct (v' - (v₀ / Y 0 0) • fun j ↦ Y 0 j.succ)
          ((Y.submatrix Fin.succ Fin.succ -
            (Y 0 0)⁻¹ • Matrix.vecMulVec (fun j : Fin n ↦ Y 0 j.succ)
              (fun j : Fin n ↦ Y 0 j.succ))⁻¹ *ᵥ
            (v' - (v₀ / Y 0 0) • fun j ↦ Y 0 j.succ)) := by
  let e := finSuccEquivUnitSum n
  let y₀₀ : ℝ := Y 0 0
  let b : Fin n → ℝ := fun j ↦ Y 0 j.succ
  let Y' : Matrix (Fin n) (Fin n) ℝ := Y.submatrix Fin.succ Fin.succ
  let S : Matrix (Fin n) (Fin n) ℝ := Y' - y₀₀⁻¹ • Matrix.vecMulVec b b
  have hy₀₀ : y₀₀ ≠ 0 := hY.diag_pos.ne'
  have hS_pd : S.PosDef := schurComplement_posDef Y hY
  let A₁₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ y₀₀
  let B : Matrix Unit (Fin n) ℝ := Matrix.replicateRow Unit b
  let C : Matrix (Fin n) Unit ℝ := Matrix.replicateCol Unit b
  have hsub : Y.submatrix e.symm e.symm = Matrix.fromBlocks A₁₁ B C Y' := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [e, finSuccEquivUnitSum, A₁₁, y₀₀]
    · simp [e, finSuccEquivUnitSum, B, b]
    · have hsymm : Y i.succ 0 = Y 0 i.succ := by
        have h := congrFun (congrFun hY.isHermitian.eq 0) i.succ
        simpa using h
      simp [e, finSuccEquivUnitSum, C, b, hsymm]
    · simp [e, finSuccEquivUnitSum, Y']
  have hInvA : Invertible A₁₁ := invertibleOfLeftInverse _ (Matrix.of fun _ _ ↦ y₀₀⁻¹) (by
    ext i j
    simp [A₁₁, Matrix.mul_apply, hy₀₀])
  have hinvA : ⅟A₁₁ = Matrix.of fun _ _ ↦ y₀₀⁻¹ := by
    refine invOf_eq_left_inv ?_
    ext i j
    simp [A₁₁, Matrix.mul_apply, hy₀₀]
  have h_schur : Y' - C * ⅟A₁₁ * B = S := by
    rw [hinvA]
    ext i j
    simp only [S, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, C, B,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.vecMulVec_apply]
    ring
  have hInvS : Invertible S := hS_pd.isUnit.invertible
  have hInvSchur : Invertible (Y' - C * ⅟A₁₁ * B) := h_schur ▸ hInvS
  have hInvBlocks : Invertible (Matrix.fromBlocks A₁₁ B C Y') :=
    Matrix.fromBlocks₁₁Invertible A₁₁ B C Y'
  have h_inv_blocks : (Y.submatrix e.symm e.symm)⁻¹ =
      Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ y₀₀⁻¹ + y₀₀⁻¹ ^ 2 * dotProduct b (S⁻¹ *ᵥ b))
        (-(Matrix.replicateRow Unit (y₀₀⁻¹ • (S⁻¹ *ᵥ b))))
        (-(Matrix.replicateCol Unit (y₀₀⁻¹ • (S⁻¹ *ᵥ b))))
        S⁻¹ := by
    rw [hsub, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
    have hS_inv_symm : S⁻¹ᵀ = S⁻¹ := by
      have h := hS_pd.inv.isHermitian.eq
      simpa using h
    have hS_sym : ∀ i j : Fin n, S⁻¹ i j = S⁻¹ j i := fun i j ↦
      (congrFun (congrFun hS_inv_symm i) j).symm
    have h_inv_schur : ⅟(Y' - C * ⅟A₁₁ * B) = S⁻¹ := by
      refine invOf_eq_left_inv ?_
      rw [h_schur, Matrix.nonsing_inv_mul _ hS_pd.det_pos.ne'.isUnit]
    rw [h_inv_schur, hinvA]
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Fintype.sum_unique, B, C, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
        dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hS_sym l k]
      ring
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.mul_apply,
        Fintype.sum_unique, Matrix.of_apply, B, Matrix.replicateRow_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [hS_sym k j]
      ring
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.mul_apply,
        Fintype.sum_unique, Matrix.of_apply, C, Matrix.replicateCol_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
      ring
    · simp
  let w : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ v₀) v'
  have hw_eq : (Fin.cons v₀ v') ∘ e.symm = w := by
    ext x
    rcases x with ⟨⟩ | j <;> rfl
  have h_re : dotProduct (Fin.cons v₀ v') (Y⁻¹ *ᵥ Fin.cons v₀ v') =
      dotProduct w ((Y.submatrix e.symm e.symm)⁻¹ *ᵥ w) := by
    rw [← hw_eq, Matrix.inv_submatrix_equiv]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact (e.symm.sum_comp _).symm
  rw [h_re, h_inv_blocks]
  have hS_inv_symm : S⁻¹ᵀ = S⁻¹ := by
    have h := hS_pd.inv.isHermitian.eq
    simpa using h
  have h_sym_dot : dotProduct b (S⁻¹ *ᵥ v') = dotProduct v' (S⁻¹ *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_inv_symm, dotProduct_comm]
  have h_lhs : dotProduct w
      (Matrix.fromBlocks
        (Matrix.of fun _ _ ↦ y₀₀⁻¹ + y₀₀⁻¹ ^ 2 * dotProduct b (S⁻¹ *ᵥ b))
        (-(Matrix.replicateRow Unit (y₀₀⁻¹ • (S⁻¹ *ᵥ b))))
        (-(Matrix.replicateCol Unit (y₀₀⁻¹ • (S⁻¹ *ᵥ b))))
        S⁻¹ *ᵥ w) =
      v₀ * ((y₀₀⁻¹ + y₀₀⁻¹ ^ 2 * dotProduct b (S⁻¹ *ᵥ b)) * v₀ -
        y₀₀⁻¹ * dotProduct v' (S⁻¹ *ᵥ b)) -
        y₀₀⁻¹ * v₀ * dotProduct v' (S⁻¹ *ᵥ b) +
        dotProduct v' (S⁻¹ *ᵥ v') := by
    rw [Matrix.fromBlocks_mulVec]
    have h_inl : (w ∘ Sum.inl) = fun _ : Unit ↦ v₀ := rfl
    have h_inr : (w ∘ Sum.inr) = v' := rfl
    rw [h_inl, h_inr, Matrix.neg_mulVec, Matrix.neg_mulVec]
    simp only [w, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
      Sum.elim_inr, Pi.add_apply, Pi.neg_apply]
    have h_blk11 : ((Matrix.of fun (_ _ : Unit) ↦ y₀₀⁻¹ + y₀₀⁻¹ ^ 2 *
        (∑ i : Fin n, b i * (S⁻¹ *ᵥ b) i)) *ᵥ (fun _ : Unit ↦ v₀)) default =
        (y₀₀⁻¹ + y₀₀⁻¹ ^ 2 * (∑ i : Fin n, b i * (S⁻¹ *ᵥ b) i)) * v₀ := by
      simp [Matrix.mulVec]
    have h_blk12 : (Matrix.replicateRow Unit (y₀₀⁻¹ • (S⁻¹ *ᵥ b)) *ᵥ v') default =
        y₀₀⁻¹ * ∑ i : Fin n, v' i * (S⁻¹ *ᵥ b) i := by
      simp only [Matrix.mulVec, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h_blk21 : (Matrix.replicateCol Unit (y₀₀⁻¹ • (S⁻¹ *ᵥ b)) *ᵥ (fun _ : Unit ↦ v₀)) =
        (y₀₀⁻¹ * v₀) • (S⁻¹ *ᵥ b) := by
      ext i
      simp only [dotProduct, Matrix.mulVec, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_unique]
      ring
    rw [h_blk11, h_blk12, h_blk21]
    have h_term : ∀ i : Fin n,
        v' i * (-((y₀₀⁻¹ * v₀) • (S⁻¹ *ᵥ b)) i) = -(y₀₀⁻¹ * v₀) * (v' i * (S⁻¹ *ᵥ b) i) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [mul_add, Finset.sum_add_distrib, h_term, ← Finset.mul_sum]
    ring
  have h_rhs : dotProduct (v' - (v₀ / y₀₀) • b) (S⁻¹ *ᵥ (v' - (v₀ / y₀₀) • b)) =
      dotProduct v' (S⁻¹ *ᵥ v') -
        2 * (v₀ / y₀₀) * dotProduct v' (S⁻¹ *ᵥ b) +
        (v₀ / y₀₀) ^ 2 * dotProduct b (S⁻¹ *ᵥ b) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, h_sym_dot]
    ring
  rw [h_lhs]
  change _ = v₀ ^ 2 / y₀₀ + dotProduct (v' - (v₀ / y₀₀) • b) (S⁻¹ *ᵥ (v' - (v₀ / y₀₀) • b))
  rw [h_rhs]
  ring

private lemma tsum_cexp_neg_quadraticForm_step1 {a : ℝ} (ha : 0 < a) (u h₀ : ℝ) :
    (∑' k : ℤ, Complex.exp (-Real.pi * a * ((k : ℝ) + u) ^ 2 +
      2 * Real.pi * Complex.I * h₀ * k)) =
      ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (-Real.pi / a * ((m : ℝ) - h₀) ^ 2 +
          2 * Real.pi * Complex.I * u * ((m : ℝ) - h₀)) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  let β : ℂ := Complex.I * h₀ - a * u
  have h_rew (k : ℤ) :
      Complex.exp (-Real.pi * a * ((k : ℝ) + u) ^ 2 + 2 * Real.pi * Complex.I * h₀ * k) =
        Complex.exp (-Real.pi * a * u ^ 2) *
          Complex.exp (-Real.pi * (a : ℂ) * (k : ℂ) ^ 2 + 2 * Real.pi * β * (k : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [β]
    push_cast
    ring
  simp_rw [h_rew, tsum_mul_left, Complex.tsum_exp_neg_quadratic haC β]
  have h_pref : (1 / (a : ℂ) ^ (1 / 2 : ℂ)) = ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ha.le, Complex.ofReal_inv,
      Complex.ofReal_cpow ha.le]
    simp
  rw [h_pref, ← mul_assoc, mul_comm (Complex.exp _) ((a ^ (-(1 : ℝ) / 2) : ℝ) : ℂ), mul_assoc,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  simp only [β]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring,
    show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
  ring

private lemma summable_prod_mul_of_nonneg {α β : Type*}
    {f : α → ℝ} {g : β → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (hf : Summable f) (hg : Summable g) :
    Summable fun p : α × β ↦ f p.1 * g p.2 := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf₀ p.1) (hg₀ p.2)).mpr
    ⟨fun x ↦ hg.mul_left (f x), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' y, g y)

private lemma tsum_theta_swap_aux {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS_pd : S.PosDef)
    {t y₀₀ : ℝ} (ht : 0 < t) (hy₀₀ : 0 < y₀₀) (b g' h' : Fin m → ℝ) (g₀ h₀ : ℝ) :
    (∑' a' : Fin m → ℤ,
      Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
        (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
        2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
      (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∑' k' : ℤ, Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
        2 * Real.pi * Complex.I * (g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀) *
          ((k' : ℝ) - h₀))) =
      (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' k' : ℤ, ∑' a' : Fin m → ℤ,
          Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
            (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
            2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
          Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
            2 * Real.pi * Complex.I * (g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀) *
              ((k' : ℝ) - h₀)) := by
  let F : (Fin m → ℤ) → ℤ → ℂ := fun a' k' ↦
    Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
      (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
      2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
    Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
      2 * Real.pi * Complex.I * (g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀) *
        ((k' : ℝ) - h₀))
  have hS_sum : Summable fun a' : Fin m → ℤ ↦
      Real.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
        (S *ᵥ fun j ↦ (a' j : ℝ) + g' j)) := by
    have hs := (summable_cexp_neg_quadraticForm hS_pd ht g' 0).norm
    refine hs.congr fun a' ↦ ?_
    rw [Complex.norm_exp]
    have h_re0 : (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
          (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
          2 * Real.pi * Complex.I * dotProduct (0 : Fin m → ℝ) (fun j ↦ (a' j : ℝ))).re =
        -Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
          (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) := by
      simp
    rw [h_re0]
  have hk_sum : Summable fun k' : ℤ ↦
      Real.exp (-Real.pi / (t * y₀₀) * ((k' : ℝ) - h₀) ^ 2) := by
    simpa [sub_eq_add_neg, neg_div] using
      summable_exp_neg_mul_add_sq (div_pos Real.pi_pos (mul_pos ht hy₀₀)) (-h₀)
  have h_prod_sum := summable_prod_mul_of_nonneg
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) hS_sum hk_sum
  have hF_sum : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded h_prod_sum fun p ↦ ?_
    simp only [Function.uncurry, F, norm_mul, Complex.norm_exp]
    have h1 : (-Real.pi * t * dotProduct (fun j ↦ (p.1 j : ℝ) + g' j)
          (S *ᵥ fun j ↦ (p.1 j : ℝ) + g' j) +
          2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (p.1 j : ℝ))).re =
        -Real.pi * t * dotProduct (fun j ↦ (p.1 j : ℝ) + g' j)
          (S *ᵥ fun j ↦ (p.1 j : ℝ) + g' j) := by
      norm_cast
      simp
    have h2 : (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((p.2 : ℝ) - h₀) ^ 2 +
          2 * Real.pi * Complex.I * (g₀ + dotProduct b (fun j ↦ (p.1 j : ℝ) + g' j) / y₀₀) *
            ((p.2 : ℝ) - h₀)).re =
        -Real.pi / (t * y₀₀) * ((p.2 : ℝ) - h₀) ^ 2 := by
      have h_split :
          (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((p.2 : ℝ) - h₀) ^ 2 +
            2 * Real.pi * Complex.I *
              (g₀ + dotProduct b (fun j ↦ (p.1 j : ℝ) + g' j) / y₀₀) *
              ((p.2 : ℝ) - h₀)) =
            ((-Real.pi / (t * y₀₀) * ((p.2 : ℝ) - h₀) ^ 2 : ℝ) : ℂ) +
              (((2 * Real.pi * (g₀ + dotProduct b (fun j ↦ (p.1 j : ℝ) + g' j) / y₀₀) *
                ((p.2 : ℝ) - h₀) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [h_split, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    rw [h1, h2]
  have h1 : (fun a' : Fin m → ℤ ↦
      Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
        (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
        2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
      (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
      ∑' k' : ℤ, Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
        2 * Real.pi * Complex.I * (g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀) *
          ((k' : ℝ) - h₀))) =
      fun a' : Fin m → ℤ ↦ (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * ∑' k' : ℤ, F a' k' := by
    ext a'
    rw [mul_comm _ (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
  rw [h1, tsum_mul_left, Summable.tsum_comm hF_sum]

/-- Multivariate shifted Jacobi theta transformation formula for any real positive-definite matrix
`Y` and `0 < t`. -/
theorem tsum_cexp_neg_quadraticForm {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) {t : ℝ} (ht : 0 < t) (g h : Fin n → ℝ) :
    (∑' a : Fin n → ℤ,
      Complex.exp (-Real.pi * t * dotProduct (fun i ↦ (a i : ℝ) + g i)
        (Y *ᵥ fun i ↦ (a i : ℝ) + g i) +
        2 * Real.pi * Complex.I * dotProduct h (fun i ↦ (a i : ℝ)))) =
      Complex.exp (-2 * Real.pi * Complex.I * dotProduct h g) *
        ((t ^ (-(n : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' a : Fin n → ℤ,
          Complex.exp (-Real.pi / t * dotProduct (fun i ↦ (a i : ℝ) - h i)
            (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ) - h i) +
            2 * Real.pi * Complex.I * dotProduct (fun i ↦ (a i : ℝ)) g) := by
  induction n with
  | zero =>
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | succ m ih =>
    let y₀₀ : ℝ := Y 0 0
    let b : Fin m → ℝ := fun j ↦ Y 0 j.succ
    let Y' : Matrix (Fin m) (Fin m) ℝ := Y.submatrix Fin.succ Fin.succ
    let S : Matrix (Fin m) (Fin m) ℝ := Y' - y₀₀⁻¹ • Matrix.vecMulVec b b
    have hy₀₀ : 0 < y₀₀ := hY.diag_pos
    have hS_pd : S.PosDef := schurComplement_posDef Y hY
    let g₀ : ℝ := g 0
    let g' : Fin m → ℝ := fun j ↦ g j.succ
    let h₀ : ℝ := h 0
    let h' : Fin m → ℝ := fun j ↦ h j.succ
    let e : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) :=
      (Equiv.prodComm (Fin m → ℤ) ℤ).trans (Fin.consEquiv (fun _ ↦ ℤ))
    have h_sum_all := summable_cexp_neg_quadraticForm hY ht g h
    have h_sum_prod : Summable fun p : (Fin m → ℤ) × ℤ ↦
        Complex.exp (-Real.pi * t * dotProduct (fun i ↦ (e p i : ℝ) + g i)
          (Y *ᵥ fun i ↦ (e p i : ℝ) + g i) +
          2 * Real.pi * Complex.I * dotProduct h (fun i ↦ (e p i : ℝ))) :=
      e.summable_iff.mpr h_sum_all
    rw [← e.tsum_eq,
      Summable.tsum_prod' h_sum_prod
        (fun b ↦ h_sum_prod.comp_injective (Prod.mk_right_injective b))]
    let uFn : (Fin m → ℤ) → ℝ := fun a' ↦
      g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀
    have h_split_exp (a' : Fin m → ℤ) (k : ℤ) :
        Complex.exp (-Real.pi * t * dotProduct (fun i ↦ (e (a', k) i : ℝ) + g i)
            (Y *ᵥ fun i ↦ (e (a', k) i : ℝ) + g i) +
            2 * Real.pi * Complex.I * dotProduct h (fun i ↦ (e (a', k) i : ℝ))) =
          Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
            (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
            2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
          Complex.exp (-Real.pi * ((t * y₀₀ : ℝ) : ℂ) * ((k : ℝ) + uFn a') ^ 2 +
            2 * Real.pi * Complex.I * h₀ * k) := by
      rw [← Complex.exp_add]
      congr 1
      have hx_cons : (fun i : Fin (m + 1) ↦ (e (a', k) i : ℝ) + g i) =
          Fin.cons ((k : ℝ) + g₀) (fun j ↦ (a' j : ℝ) + g' j) := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, g₀, g']
      have h_quad : dotProduct (fun i ↦ (e (a', k) i : ℝ) + g i)
            (Y *ᵥ fun i ↦ (e (a', k) i : ℝ) + g i) =
          y₀₀ * ((k : ℝ) + uFn a') ^ 2 +
            dotProduct (fun j ↦ (a' j : ℝ) + g' j) (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) := by
        rw [hx_cons, dotProduct_finSucc Y hY]
        have hS_quad : dotProduct (fun j ↦ (a' j : ℝ) + g' j)
              (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) =
            dotProduct (fun j ↦ (a' j : ℝ) + g' j) (Y' *ᵥ fun j ↦ (a' j : ℝ) + g' j) -
              y₀₀⁻¹ * (dotProduct b (fun j ↦ (a' j : ℝ) + g' j)) ^ 2 := by
          simp only [S, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
            smul_eq_mul]
          congr 2
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, sq]
          have h_term : ∀ i j : Fin m,
              ((a' i : ℝ) + g' i) * (b i * b j * ((a' j : ℝ) + g' j)) =
                (b j * ((a' j : ℝ) + g' j)) * (b i * ((a' i : ℝ) + g' i)) :=
            fun i j ↦ by ring
          simp_rw [h_term, ← Finset.sum_mul]
        rw [hS_quad]
        simp only [uFn]
        change y₀₀ * ((k : ℝ) + g₀) ^ 2 +
            2 * dotProduct b (fun j ↦ (a' j : ℝ) + g' j) * ((k : ℝ) + g₀) +
            dotProduct (fun j ↦ (a' j : ℝ) + g' j) (Y' *ᵥ fun j ↦ (a' j : ℝ) + g' j) =
          y₀₀ * ((k : ℝ) + (g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀)) ^ 2 +
            (dotProduct (fun j ↦ (a' j : ℝ) + g' j) (Y' *ᵥ fun j ↦ (a' j : ℝ) + g' j) -
              y₀₀⁻¹ * dotProduct b (fun j ↦ (a' j : ℝ) + g' j) ^ 2)
        field_simp [hy₀₀.ne']
        ring
      have h_lin : dotProduct h (fun i : Fin (m + 1) ↦ (e (a', k) i : ℝ)) =
          h₀ * (k : ℝ) + dotProduct h' (fun j ↦ (a' j : ℝ)) := by
        have ha_cons : (fun i : Fin (m + 1) ↦ (e (a', k) i : ℝ)) =
            Fin.cons (k : ℝ) (fun j ↦ (a' j : ℝ)) := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
        have hh_cons : h = Fin.cons h₀ h' := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
        rw [ha_cons, hh_cons]
        simp [dotProduct, Fin.sum_univ_succ]
      rw [h_quad, h_lin]
      push_cast
      ring
    simp_rw [h_split_exp, tsum_mul_left, tsum_cexp_neg_quadraticForm_step1 (mul_pos ht hy₀₀)]
    let F : (Fin m → ℤ) → ℤ → ℂ := fun a' k' ↦
      Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
        (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
        2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
      Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
        2 * Real.pi * Complex.I * uFn a' * ((k' : ℝ) - h₀))
    dsimp only [uFn]
    simp_rw [← mul_assoc]
    have h_swap := tsum_theta_swap_aux hS_pd ht hy₀₀ b g' h' g₀ h₀
    have h_swap' :
        (∑' a' : Fin m → ℤ,
          Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
            (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
            2 * Real.pi * Complex.I * dotProduct h' (fun j ↦ (a' j : ℝ))) *
          (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∑' k' : ℤ, Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
            2 * Real.pi * Complex.I *
              ((g₀ + dotProduct b (fun j ↦ (a' j : ℝ) + g' j) / y₀₀ : ℝ) : ℂ) *
              ((k' : ℝ) - h₀))) =
          (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' k' : ℤ, ∑' a' : Fin m → ℤ, F a' k' := by
      simpa only [F, uFn, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul] using h_swap
    rw [h_swap']
    have h_inner_ih (k' : ℤ) : (∑' a' : Fin m → ℤ, F a' k') =
        Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
          2 * Real.pi * Complex.I * (g₀ + dotProduct b g' / y₀₀) * ((k' : ℝ) - h₀)) *
        (Complex.exp (-2 * Real.pi * Complex.I *
          dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) g') *
        ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∑' a' : Fin m → ℤ, Complex.exp (-Real.pi / t *
          dotProduct (fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j))
            (S⁻¹ *ᵥ fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j)) +
          2 * Real.pi * Complex.I * dotProduct (fun j ↦ (a' j : ℝ)) g')) := by
      have hF_rew : (fun a' : Fin m → ℤ ↦ F a' k') = fun a' : Fin m → ℤ ↦
          Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
            2 * Real.pi * Complex.I * (g₀ + dotProduct b g' / y₀₀) * ((k' : ℝ) - h₀)) *
          Complex.exp (-Real.pi * t * dotProduct (fun j ↦ (a' j : ℝ) + g' j)
            (S *ᵥ fun j ↦ (a' j : ℝ) + g' j) +
            2 * Real.pi * Complex.I *
              dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) (fun j ↦ (a' j : ℝ))) := by
        ext a'
        simp only [F]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hu_split : uFn a' = (g₀ + dotProduct b g' / y₀₀) +
            dotProduct b (fun j ↦ (a' j : ℝ)) / y₀₀ := by
          dsimp only [uFn]
          have hsum_fn : (fun j ↦ (a' j : ℝ) + g' j) = g' + fun j ↦ (a' j : ℝ) :=
            funext fun j ↦ add_comm _ _
          rw [hsum_fn, dotProduct_add, add_div]
          ring
        have h_dot_split : dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b)
              (fun j ↦ (a' j : ℝ)) =
            dotProduct h' (fun j ↦ (a' j : ℝ)) +
              (((k' : ℝ) - h₀) / y₀₀) * dotProduct b (fun j ↦ (a' j : ℝ)) := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [hu_split, h_dot_split]
        push_cast
        ring
      rw [hF_rew, tsum_mul_left, ih hS_pd g' (h' + (((k' : ℝ) - h₀) / y₀₀) • b)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [h_inner_ih]
    have h_pref_all :
        (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
        ((t ^ (-((m + 1 : ℕ) : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [Real.mul_rpow ht.le hy₀₀.le]
      have ht_pow : t ^ (-(1 : ℝ) / 2) * t ^ (-(m : ℝ) / 2) = t ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_add ht]
        congr 1
        push_cast
        ring
      have hdet_pow : y₀₀ ^ (-(1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) = Y.det ^ (-(1 : ℝ) / 2) := by
        rw [← Real.mul_rpow hy₀₀.le hS_pd.det_pos.le, ← det_eq_zero_zero_mul_schur Y hY]
      calc
        t ^ (-(1 : ℝ) / 2) * y₀₀ ^ (-(1 : ℝ) / 2) * (t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))
            = (t ^ (-(1 : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) *
              (y₀₀ ^ (-(1 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) := by ring
        _ = t ^ (-((m + 1 : ℕ) : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) := by rw [ht_pow, hdet_pow]
    have h_sum_rhs : Summable fun p : (Fin m → ℤ) × ℤ ↦
        Complex.exp (-Real.pi / t * dotProduct (fun i ↦ (e p i : ℝ) - h i)
          (Y⁻¹ *ᵥ fun i ↦ (e p i : ℝ) - h i) +
          2 * Real.pi * Complex.I * dotProduct (fun i ↦ (e p i : ℝ)) g) := by
      have hs := (summable_cexp_neg_quadraticForm hY.inv (inv_pos.mpr ht) (-h) g).congr
        fun a : Fin (m + 1) → ℤ ↦ by
          change Complex.exp (-Real.pi * (t⁻¹ : ℝ) * dotProduct (fun i ↦ (a i : ℝ) + (-h) i)
              (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ) + (-h) i) +
              2 * Real.pi * Complex.I * dotProduct g (fun i ↦ (a i : ℝ))) =
            Complex.exp (-Real.pi / t * dotProduct (fun i ↦ (a i : ℝ) - h i)
              (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ) - h i) +
              2 * Real.pi * Complex.I * dotProduct (fun i ↦ (a i : ℝ)) g)
          congr 1
          simp only [Pi.neg_apply, sub_eq_add_neg, div_eq_mul_inv, dotProduct_comm g,
            Complex.ofReal_inv]
      exact e.summable_iff.mpr hs
    rw [← e.tsum_eq,
      Summable.tsum_prod' h_sum_rhs (fun b ↦ h_sum_rhs.comp_injective (Prod.mk_right_injective b))]
    have h_factor_out :
        (((t * y₀₀) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∑' k' : ℤ,
            Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
              2 * Real.pi * Complex.I * (g₀ + dotProduct b g' / y₀₀) * ((k' : ℝ) - h₀)) *
            (Complex.exp (-2 * Real.pi * Complex.I *
              dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) g') *
            ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' a' : Fin m → ℤ, Complex.exp (-Real.pi / t *
              dotProduct (fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j))
                (S⁻¹ *ᵥ fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j)) +
              2 * Real.pi * Complex.I * dotProduct (fun j ↦ (a' j : ℝ)) g')) =
        Complex.exp (-2 * Real.pi * Complex.I * dotProduct h g) *
          ((t ^ (-((m + 1 : ℕ) : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          ∑' a' : Fin m → ℤ, ∑' k' : ℤ,
            Complex.exp (-Real.pi / t * dotProduct (fun i ↦ (e (a', k') i : ℝ) - h i)
              (Y⁻¹ *ᵥ fun i ↦ (e (a', k') i : ℝ) - h i) +
              2 * Real.pi * Complex.I * dotProduct (fun i ↦ (e (a', k') i : ℝ)) g) := by
      let G : ℤ → (Fin m → ℤ) → ℂ := fun k' a' ↦
        Complex.exp (-Real.pi / t * dotProduct (fun i ↦ (e (a', k') i : ℝ) - h i)
          (Y⁻¹ *ᵥ fun i ↦ (e (a', k') i : ℝ) - h i) +
          2 * Real.pi * Complex.I * dotProduct (fun i ↦ (e (a', k') i : ℝ)) g)
      have hG_sum : Summable (Function.uncurry G) := by
        let e' : ℤ × (Fin m → ℤ) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
        have hs' : Summable fun a : Fin (m + 1) → ℤ ↦
            Complex.exp (-Real.pi / t * dotProduct (fun i ↦ (a i : ℝ) - h i)
              (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ) - h i) +
              2 * Real.pi * Complex.I * dotProduct (fun i ↦ (a i : ℝ)) g) :=
          (summable_cexp_neg_quadraticForm hY.inv (inv_pos.mpr ht) (-h) g).congr fun a ↦ by
            congr 1
            simp only [Pi.neg_apply, sub_eq_add_neg, div_eq_mul_inv, dotProduct_comm g,
              Complex.ofReal_inv]
        have hs := e'.summable_iff.mpr hs'
        refine hs.congr fun p ↦ ?_
        rfl
      have h_term (k' : ℤ) (a' : Fin m → ℤ) :
          Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
            2 * Real.pi * Complex.I * (g₀ + dotProduct b g' / y₀₀) * ((k' : ℝ) - h₀)) *
          Complex.exp (-2 * Real.pi * Complex.I *
            dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) g') *
          Complex.exp (-Real.pi / t *
            dotProduct (fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j))
              (S⁻¹ *ᵥ fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j)) +
            2 * Real.pi * Complex.I * dotProduct (fun j ↦ (a' j : ℝ)) g') =
          Complex.exp (-2 * Real.pi * Complex.I * dotProduct h g) * G k' a' := by
        simp only [G, ← Complex.exp_add]
        congr 1
        have ha_cons : (fun i : Fin (m + 1) ↦ (e (a', k') i : ℝ) - h i) =
            Fin.cons ((k' : ℝ) - h₀) (fun j ↦ (a' j : ℝ) - h' j) := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e, h₀, h']
        have h_inv_q : dotProduct (fun i ↦ (e (a', k') i : ℝ) - h i)
              (Y⁻¹ *ᵥ fun i ↦ (e (a', k') i : ℝ) - h i) =
            ((k' : ℝ) - h₀) ^ 2 / y₀₀ +
              dotProduct (fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j))
                (S⁻¹ *ᵥ fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j)) := by
          rw [ha_cons, inv_quad_finSucc Y hY]
          congr 1
          have h_vec : (fun j ↦ (a' j : ℝ) - h' j) - (((k' : ℝ) - h₀) / y₀₀) • b =
              fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j) := by
            ext j
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [h_vec]
        have h_dot_hg : dotProduct h g = h₀ * g₀ + dotProduct h' g' := by
          have hh_cons : h = Fin.cons h₀ h' := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          have hg_cons : g = Fin.cons g₀ g' := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [hh_cons, hg_cons]
          simp [dotProduct, Fin.sum_univ_succ]
        have h_dot_ag : dotProduct (fun i ↦ (e (a', k') i : ℝ)) g =
            (k' : ℝ) * g₀ + dotProduct (fun j ↦ (a' j : ℝ)) g' := by
          have ha_cons' : (fun i : Fin (m + 1) ↦ (e (a', k') i : ℝ)) =
              Fin.cons (k' : ℝ) (fun j ↦ (a' j : ℝ)) := by
            ext i
            refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
          have hg_cons : g = Fin.cons g₀ g' := by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [ha_cons', hg_cons]
          simp [dotProduct, Fin.sum_univ_succ]
        have h_dot_hm : dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) g' =
            dotProduct h' g' + (((k' : ℝ) - h₀) / y₀₀) * dotProduct b g' := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [h_inv_q, h_dot_hg, h_dot_ag, h_dot_hm]
        push_cast
        ring
      have h_pull :
          (∑' k' : ℤ,
            Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
              2 * Real.pi * Complex.I * (g₀ + dotProduct b g' / y₀₀) * ((k' : ℝ) - h₀)) *
            (Complex.exp (-2 * Real.pi * Complex.I *
              dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) g') *
            ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' a' : Fin m → ℤ, Complex.exp (-Real.pi / t *
              dotProduct (fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j))
                (S⁻¹ *ᵥ fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j)) +
              2 * Real.pi * Complex.I * dotProduct (fun j ↦ (a' j : ℝ)) g'))) =
          ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * dotProduct h g) *
            ∑' k' : ℤ, ∑' a' : Fin m → ℤ, G k' a' := by
        have h_rew_k (k' : ℤ) :
            Complex.exp (-Real.pi / ((t * y₀₀ : ℝ) : ℂ) * ((k' : ℝ) - h₀) ^ 2 +
              2 * Real.pi * Complex.I * (g₀ + dotProduct b g' / y₀₀) * ((k' : ℝ) - h₀)) *
            (Complex.exp (-2 * Real.pi * Complex.I *
              dotProduct (h' + (((k' : ℝ) - h₀) / y₀₀) • b) g') *
            ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
            ∑' a' : Fin m → ℤ, Complex.exp (-Real.pi / t *
              dotProduct (fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j))
                (S⁻¹ *ᵥ fun j ↦ (a' j : ℝ) - (h' j + (((k' : ℝ) - h₀) / y₀₀) * b j)) +
              2 * Real.pi * Complex.I * dotProduct (fun j ↦ (a' j : ℝ)) g')) =
            ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * dotProduct h g) *
              ∑' a' : Fin m → ℤ, G k' a' := by
          rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
          refine tsum_congr fun a' ↦ ?_
          linear_combination
            ((t ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * h_term k' a'
        simp_rw [h_rew_k, tsum_mul_left]
      rw [h_pull, ← mul_assoc, ← mul_assoc, h_pref_all,
        mul_comm ((t ^ (-((m + 1 : ℕ) : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ),
        Summable.tsum_comm hG_sum]
    exact h_factor_out

/-- Specialization of `tsum_cexp_neg_quadraticForm` to the Matsubara loop lattice sum
with `t = 4 * π / L_α^2`, `g = -Y⁻¹ *ᵥ btilde`, and `h = 0`, reindexed via `a ↦ -a` to match
the near-bulk representation (`Eqs. 519–538`). -/
theorem tsum_cexp_neg_matsubara_quadraticForm {L : ℕ} {Y : Matrix (Fin L) (Fin L) ℝ}
    (hY : Y.PosDef) {Lα : ℝ} (hLα : 0 < Lα) (btilde : Fin L → ℝ) :
    ((∑' a : Fin L → ℤ,
      Real.exp (-(4 * Real.pi ^ 2 / Lα ^ 2) *
        dotProduct (fun ℓ ↦ (a ℓ : ℝ) - (Y⁻¹ *ᵥ btilde) ℓ)
          (Y *ᵥ fun ℓ ↦ (a ℓ : ℝ) - (Y⁻¹ *ᵥ btilde) ℓ)) : ℝ) : ℂ) =
      (((Lα ^ L / ((4 * Real.pi) ^ ((L : ℝ) / 2) * Y.det ^ ((1 : ℝ) / 2)) : ℝ) : ℂ)) *
        ∑' a : Fin L → ℤ,
          Complex.exp (-((Lα ^ 2 / 4 : ℝ) : ℂ) *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ fun ℓ ↦ (a ℓ : ℝ)) : ℝ) +
            2 * Real.pi * Complex.I *
              (dotProduct (fun ℓ ↦ (a ℓ : ℝ)) (Y⁻¹ *ᵥ btilde) : ℝ)) := by
  have ht : 0 < 4 * Real.pi / Lα ^ 2 := by positivity
  have htheta := tsum_cexp_neg_quadraticForm hY ht (-(Y⁻¹ *ᵥ btilde)) 0
  simp only [Pi.neg_apply] at htheta
  have hlhs :
      ((∑' a : Fin L → ℤ,
        Real.exp (-(4 * Real.pi ^ 2 / Lα ^ 2) *
          dotProduct (fun ℓ ↦ (a ℓ : ℝ) - (Y⁻¹ *ᵥ btilde) ℓ)
            (Y *ᵥ fun ℓ ↦ (a ℓ : ℝ) - (Y⁻¹ *ᵥ btilde) ℓ)) : ℝ) : ℂ) =
        ∑' a : Fin L → ℤ,
          Complex.exp (-Real.pi * ((4 * Real.pi / Lα ^ 2 : ℝ) : ℂ) *
            dotProduct (fun i ↦ (a i : ℝ) + -(Y⁻¹ *ᵥ btilde) i)
              (Y *ᵥ fun i ↦ (a i : ℝ) + -(Y⁻¹ *ᵥ btilde) i) +
            2 * Real.pi * Complex.I * dotProduct (0 : Fin L → ℝ) (fun i ↦ (a i : ℝ))) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun a ↦ ?_
    rw [Complex.ofReal_exp]
    congr 1
    simp only [sub_eq_add_neg, zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero]
    push_cast
    ring
  rw [hlhs, htheta]
  have hzero :
      Complex.exp (-2 * Real.pi * Complex.I *
        dotProduct (0 : Fin L → ℝ) (-(Y⁻¹ *ᵥ btilde))) = 1 := by
    simp
  rw [hzero, one_mul]
  have hpref :
      ((4 * Real.pi / Lα ^ 2) ^ (-(L : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) : ℝ) =
        Lα ^ L / ((4 * Real.pi) ^ ((L : ℝ) / 2) * Y.det ^ ((1 : ℝ) / 2)) := by
    have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
    rw [show -(L : ℝ) / 2 = -((L : ℝ) / 2) by ring,
      Real.rpow_neg (div_nonneg h4pi.le (sq_nonneg Lα)),
      Real.div_rpow h4pi.le (sq_nonneg Lα), inv_div,
      ← Real.rpow_natCast Lα 2, ← Real.rpow_mul hLα.le,
      show ((2 : ℕ) : ℝ) * ((L : ℝ) / 2) = (L : ℝ) by push_cast; ring, Real.rpow_natCast,
      show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hY.det_pos.le]
    ring
  rw [hpref]
  congr 1
  let e : (Fin L → ℤ) ≃ (Fin L → ℤ) := Equiv.neg (Fin L → ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have ha_neg : (fun i : Fin L ↦ ((e a i : ℤ) : ℝ)) = - fun i : Fin L ↦ (a i : ℝ) := by
    ext i
    change ((-a i : ℤ) : ℝ) = -(a i : ℝ)
    push_cast
    rfl
  have hquad :
      dotProduct (fun i : Fin L ↦ ((e a i : ℤ) : ℝ) - (0 : Fin L → ℝ) i)
          (Y⁻¹ *ᵥ fun i : Fin L ↦ ((e a i : ℤ) : ℝ) - (0 : Fin L → ℝ) i) =
        dotProduct (fun i : Fin L ↦ (a i : ℝ)) (Y⁻¹ *ᵥ fun i : Fin L ↦ (a i : ℝ)) := by
    simp only [Pi.zero_apply, sub_zero]
    rw [ha_neg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hlin :
      dotProduct (fun i : Fin L ↦ ((e a i : ℤ) : ℝ)) (-(Y⁻¹ *ᵥ btilde)) =
        dotProduct (fun i : Fin L ↦ (a i : ℝ)) (Y⁻¹ *ᵥ btilde) := by
    rw [ha_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [hquad, hlin]
  congr 1
  have hpi : (Real.pi : ℂ) / ((4 * Real.pi / Lα ^ 2 : ℝ) : ℂ) = ((Lα ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [neg_div, hpi]

end Papers.arxiv_2105_14425

end
