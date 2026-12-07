module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Blanes, F. Casas, A. Escorihuela-Tomàs,
   "Applying splitting methods with complex coefficients to the numerical integration of unitary
   problems", arXiv:2104.02412 (v2), https://arxiv.org/abs/2104.02412. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ComplexSplitting
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# $\mathrm{SU}(2)$ Pauli Algebra, Exponential Identities, and Reflection Symmetry

This module develops the algebraic and analytic identities in $\mathrm{SU}(2)$ used in Section 2
of Blanes–Casas–Escorihuela-Tomàs (`Schro-RC-R1tex.tex:312-508`), using only standard Lean
axioms:
1. Skew-Hermitian generators `su2GenA`, `su2GenB`, Hamiltonian `su2Ham`, and exact propagator
   `su2Exact`, with skew-adjointness, tracelessness, commutator
   `[su2GenA a, su2GenB b] = (-2 * I) • pauli (a ⨯₃ b)`, unitarity, and unit determinant of
   every splitting evaluation `S.eval (su2GenA a) (su2GenB b) h`.
2. Closed-form hyperbolic and trigonometric Pauli exponential formulas for unit vectors and
   unitarity of `exp (-i t (v · σ))` for general `v : Fin 3 → ℝ`.
3. The processor conjugation formula for `exp (s (C · σ)) * (x · σ) * exp (-s (C · σ))` and its
   specialization to the orthogonal pair `(c, d)` (`Schro-RC-R1tex.tex:476-485`).
4. Reflection symmetry `N * S.eval A B h * N = S.eval A B (-h)` for `N = pauli n` with
   `n ⬝ᵥ n = 1` and `n ⬝ᵥ a = n ⬝ᵥ b = 0`, and the resulting Pauli decomposition of any matrix `M`
   satisfying `Mᴴ = N * M * N` and `M.det = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_02412

open Matrix Complex
open scoped ComplexConjugate Matrix.Norms.Operator

/-! ### 1. $\mathfrak{su}(2)$ Generators, Exact Propagator, and Determinant One -/

/-- First skew-Hermitian $\mathfrak{su}(2)$ generator `A = -i (a · σ)`. -/
@[expose, nolint defsWithUnderscore]
def su2GenA (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := -Complex.I • TauCeti.pauli a

/-- Definitional unfolding of `su2GenA`. -/
theorem su2GenA_def : su2GenA = fun a : Fin 3 → ℝ ↦ -Complex.I • TauCeti.pauli a := rfl

/-- Evaluation formula for `su2GenA`. -/
@[simp] theorem su2GenA_apply (a : Fin 3 → ℝ) : su2GenA a = -Complex.I • TauCeti.pauli a := rfl

/-- Second skew-Hermitian $\mathfrak{su}(2)$ generator `B = -i (b · σ)`. -/
@[expose, nolint defsWithUnderscore]
def su2GenB (b : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := -Complex.I • TauCeti.pauli b

/-- Definitional unfolding of `su2GenB`. -/
theorem su2GenB_def : su2GenB = fun b : Fin 3 → ℝ ↦ -Complex.I • TauCeti.pauli b := rfl

/-- Evaluation formula for `su2GenB`. -/
@[simp] theorem su2GenB_apply (b : Fin 3 → ℝ) : su2GenB b = -Complex.I • TauCeti.pauli b := rfl

/-- Two-level quantum Hamiltonian `H = a · σ + b · σ`. -/
@[expose, nolint defsWithUnderscore]
def su2Ham (a b : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli a + TauCeti.pauli b

/-- Definitional unfolding of `su2Ham`. -/
theorem su2Ham_def : su2Ham = fun a b : Fin 3 → ℝ ↦ TauCeti.pauli a + TauCeti.pauli b := rfl

/-- Evaluation formula for `su2Ham`. -/
@[simp] theorem su2Ham_apply (a b : Fin 3 → ℝ) : su2Ham a b = TauCeti.pauli a + TauCeti.pauli b :=
  rfl

/-- Exact $\mathrm{SU}(2)$ propagator `U_ex(h) = exp (-i h H)` after one time step `h`. -/
@[expose, nolint defsWithUnderscore]
def su2Exact (a b : Fin 3 → ℝ) (h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * (h : ℂ)) • su2Ham a b)

/-- Definitional unfolding of `su2Exact`. -/
theorem su2Exact_def :
    su2Exact = fun (a b : Fin 3 → ℝ) (h : ℝ) ↦
      NormedSpace.exp ((-Complex.I * (h : ℂ)) • su2Ham a b) := rfl

/-- Evaluation formula for `su2Exact`. -/
@[simp] theorem su2Exact_apply (a b : Fin 3 → ℝ) (h : ℝ) :
    su2Exact a b h = NormedSpace.exp ((-Complex.I * (h : ℂ)) • su2Ham a b) := rfl

/-- `su2GenA a` is skew-Hermitian. -/
theorem su2GenA_conjTranspose (a : Fin 3 → ℝ) : (su2GenA a)ᴴ = -su2GenA a := by
  rw [su2GenA_apply, Matrix.conjTranspose_smul, (TauCeti.isHermitian_pauli a).eq]
  have hstar : star (-Complex.I) = -(-Complex.I) := by simp
  rw [hstar, neg_smul]

/-- `su2GenB b` is skew-Hermitian. -/
theorem su2GenB_conjTranspose (b : Fin 3 → ℝ) : (su2GenB b)ᴴ = -su2GenB b := su2GenA_conjTranspose b

/-- `star (su2GenA a) = -su2GenA a` in the star-ring `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem star_su2GenA (a : Fin 3 → ℝ) : star (su2GenA a) = -su2GenA a := su2GenA_conjTranspose a

/-- `star (su2GenB b) = -su2GenB b` in the star-ring `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem star_su2GenB (b : Fin 3 → ℝ) : star (su2GenB b) = -su2GenB b := su2GenB_conjTranspose b

/-- `su2GenA a` is traceless. -/
theorem trace_su2GenA (a : Fin 3 → ℝ) : (su2GenA a).trace = 0 := by
  rw [su2GenA_apply, Matrix.trace_smul, TauCeti.trace_pauli, smul_zero]

/-- `su2GenB b` is traceless. -/
theorem trace_su2GenB (b : Fin 3 → ℝ) : (su2GenB b).trace = 0 := trace_su2GenA b

/-- `su2Ham a b` is Hermitian. -/
theorem isHermitian_su2Ham (a b : Fin 3 → ℝ) : (su2Ham a b).IsHermitian :=
  (TauCeti.isHermitian_pauli a).add (TauCeti.isHermitian_pauli b)

/-- `su2Ham a b` is traceless. -/
theorem trace_su2Ham (a b : Fin 3 → ℝ) : (su2Ham a b).trace = 0 := by
  rw [su2Ham_apply, Matrix.trace_add, TauCeti.trace_pauli, TauCeti.trace_pauli, add_zero]

/-- Commutator of `su2GenA a` and `su2GenB b` (`Schro-RC-R1tex.tex:434`):
`[-i (a · σ), -i (b · σ)] = -2 i ((a × b) · σ)`. -/
theorem su2GenA_comm_su2GenB (a b : Fin 3 → ℝ) :
    su2GenA a * su2GenB b - su2GenB b * su2GenA a =
      (-2 * Complex.I) • TauCeti.pauli (a ⨯₃ b) := by
  rw [su2GenA_apply, su2GenB_apply]
  have hmul :
      (-Complex.I • TauCeti.pauli a) * (-Complex.I • TauCeti.pauli b) -
        (-Complex.I • TauCeti.pauli b) * (-Complex.I • TauCeti.pauli a) =
      ((-Complex.I) * (-Complex.I)) •
        (TauCeti.pauli a * TauCeti.pauli b - TauCeti.pauli b * TauCeti.pauli a) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
  rw [hmul, TauCeti.pauli_mul_sub_mul_pauli, smul_smul]
  congr 1
  linear_combination 2 * Complex.I * Complex.I_sq

/-- When `a ⨯₃ b = 0`, the generators `su2GenA a` and `su2GenB b` commute. -/
theorem commute_su2GenA_su2GenB_of_cross_eq_zero {a b : Fin 3 → ℝ} (hab : a ⨯₃ b = 0) :
    Commute (su2GenA a) (su2GenB b) := by
  rw [commute_iff_eq, ← sub_eq_zero, su2GenA_comm_su2GenB, hab, map_zero, smul_zero]

private lemma exp_negI_smul_mem_specialUnitaryGroup {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (htr : H.trace = 0) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  set X : Matrix (Fin n) (Fin n) ℂ := (-Complex.I * (t : ℂ)) • H
  have hstar : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by simp [star_mul]; ring
  have hX : Xᴴ = -X := by dsimp [X]; rw [Matrix.conjTranspose_smul, hH.eq, hstar, neg_smul]
  have hexp_star : NormedSpace.exp X * star (NormedSpace.exp X) = 1 := by
    change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
    rw [← Matrix.exp_conjTranspose, hX,
      ← Matrix.exp_add_of_commute X (-X) (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  have hdet : (NormedSpace.exp X).det = 1 := by
    rw [Matrix.det_exp]
    have htrX : X.trace = 0 := by dsimp [X]; rw [Matrix.trace_smul, htr, smul_zero]
    rw [htrX, NormedSpace.exp_zero]
  exact ⟨hexp_star, hdet⟩

/-- The exact propagator `su2Exact a b h` belongs to `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem su2Exact_mem_specialUnitaryGroup (a b : Fin 3 → ℝ) (h : ℝ) :
    su2Exact a b h ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [su2Exact_apply]
  exact exp_negI_smul_mem_specialUnitaryGroup (isHermitian_su2Ham a b) (trace_su2Ham a b) h

private lemma det_exp_smul_of_trace_eq_zero {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (htr : X.trace = 0) (c : ℂ) : (NormedSpace.exp (c • X)).det = 1 := by
  rw [Matrix.det_exp, Matrix.trace_smul, htr, smul_zero, NormedSpace.exp_zero]

private lemma det_foldl_eval_eq_one {n s : ℕ}
    (S : NumericalAnalysis.ComplexSplittingScheme s) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.trace = 0) (hB : B.trace = 0) (h : ℂ) (l : List (Fin s))
    (acc : Matrix (Fin n) (Fin n) ℂ) (hacc : acc.det = 1) :
    (l.foldl
      (fun acc j ↦
        NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc)
      acc).det = 1 := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons j tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_
    rw [Matrix.det_mul, Matrix.det_mul, det_exp_smul_of_trace_eq_zero hB,
      det_exp_smul_of_trace_eq_zero hA, hacc, one_mul, one_mul]

/-- Every complex splitting scheme applied to `su2GenA a` and `su2GenB b` has determinant `1`
for all `h : ℂ` (`Schro-RC-R1tex.tex:391`). -/
theorem det_eval_su2Gen {s : ℕ} (S : NumericalAnalysis.ComplexSplittingScheme s)
    (a b : Fin 3 → ℝ) (h : ℂ) :
    (S.eval (su2GenA a) (su2GenB b) h).det = 1 := by
  rw [NumericalAnalysis.ComplexSplittingScheme.eval_def]
  exact det_foldl_eval_eq_one S (trace_su2GenA a) (trace_su2GenB b) h (List.finRange s) _
    (det_exp_smul_of_trace_eq_zero (trace_su2GenB b) _)

/-! ### 2. Pauli Exponential Formulas -/

/-- Complex Pauli exponential formula: for unit `u : Fin 3 → ℝ` (`u ⬝ᵥ u = 1`) and `z : ℂ`,
`exp (z • pauli u) = cosh z • 1 + sinh z • pauli u`. -/
theorem exp_smul_pauli (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (z : ℂ) :
    NormedSpace.exp (z • TauCeti.pauli u) =
      Complex.cosh z • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.sinh z • TauCeti.pauli u := by
  set P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli u
  have hP2 : P * P = 1 := by
    dsimp [P]; rw [TauCeti.pauli_mul_self u, hu, Complex.ofReal_one, one_smul]
  set F : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun w ↦ NormedSpace.exp (w • (-P)) * (Complex.cosh w • 1 + Complex.sinh w • P)
  have hderiv : ∀ w : ℂ, HasDerivAt F 0 w := by
    intro w
    have h1 : HasDerivAt (fun t : ℂ ↦ NormedSpace.exp (t • (-P)))
        (NormedSpace.exp (w • (-P)) * (-P)) w := hasDerivAt_exp_smul_const (-P) w
    have h2 : HasDerivAt (fun t : ℂ ↦ Complex.cosh t • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.sinh t • P)
        (Complex.sinh w • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.cosh w • P) w :=
      ((Complex.hasDerivAt_cosh w).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add
        ((Complex.hasDerivAt_sinh w).smul_const P)
    refine (h1.mul h2).congr_deriv ?_
    have hzero :
        (-P) * (Complex.cosh w • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.sinh w • P) +
          (Complex.sinh w • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.cosh w • P) = 0 := by
      rw [neg_mul, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hP2]; abel
    rw [mul_assoc (NormedSpace.exp (w • (-P))) (-P), ← mul_add, hzero, mul_zero]
  have hFz : NormedSpace.exp (z • (-P)) * (Complex.cosh z • 1 + Complex.sinh z • P) = 1 := by
    simpa [F] using is_const_of_deriv_eq_zero (fun w ↦ (hderiv w).differentiableAt)
      (fun w ↦ (hderiv w).deriv) z 0
  have hinv : NormedSpace.exp (z • P) * NormedSpace.exp (z • (-P)) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute (z • P) (-(z • P)) (Commute.neg_right rfl),
      add_neg_cancel, NormedSpace.exp_zero]
  conv_lhs => rw [← mul_one (NormedSpace.exp (z • P)), ← hFz]
  rw [← mul_assoc, hinv, one_mul]

/-- Real hyperbolic Pauli exponential formula: for `u : Fin 3 → ℝ` with `u ⬝ᵥ u = 1` and
`s : ℝ`, `exp (s • pauli u) = cosh s • 1 + sinh s • pauli u`. -/
theorem exp_real_smul_pauli (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • TauCeti.pauli u) =
      (Real.cosh s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sinh s : ℂ) • TauCeti.pauli u := by
  rw [exp_smul_pauli u hu (s : ℂ), Complex.ofReal_cosh, Complex.ofReal_sinh]

/-- Real trigonometric Pauli exponential formula: for `u : Fin 3 → ℝ` with `u ⬝ᵥ u = 1` and
`t : ℝ`, `exp (-i t • pauli u) = cos t • 1 - (i sin t) • pauli u`. -/
theorem exp_negI_smul_pauli (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli u) =
      (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin t : ℂ)) • TauCeti.pauli u := by
  rw [exp_smul_pauli u hu (-Complex.I * (t : ℂ))]
  have hcosh : Complex.cosh (-Complex.I * (t : ℂ)) = (Real.cos t : ℂ) := by
    rw [neg_mul, Complex.cosh_neg, mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]
  have hsinh : Complex.sinh (-Complex.I * (t : ℂ)) = -(Complex.I * (Real.sin t : ℂ)) := by
    rw [neg_mul, Complex.sinh_neg, mul_comm, Complex.sinh_mul_I, Complex.ofReal_sin, mul_comm]
  rw [hcosh, hsinh, neg_smul, sub_eq_add_neg]

/-- For every `v : Fin 3 → ℝ` and `t : ℝ`, `exp (-i t • pauli v)` lies in
`Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
theorem exp_negI_smul_pauli_mem_specialUnitaryGroup (v : Fin 3 → ℝ) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • TauCeti.pauli v) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  exp_negI_smul_mem_specialUnitaryGroup (TauCeti.isHermitian_pauli v) (TauCeti.trace_pauli v) t

/-! ### 3. Processor Conjugation Identity -/

/-- General processor conjugation identity (`Schro-RC-R1tex.tex:476-485`):
for unit `C : Fin 3 → ℝ` (`C ⬝ᵥ C = 1`) and `x : Fin 3 → ℝ` with `x ⬝ᵥ C = 0`,
`exp (s (C · σ)) * (x · σ) * exp (-s (C · σ)) = cosh (2 s) (x · σ) + i sinh (2 s) ((C × x) · σ)`. -/
theorem exp_pauli_conj_pauli (C x : Fin 3 → ℝ) (hC : C ⬝ᵥ C = 1) (hx : x ⬝ᵥ C = 0) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • TauCeti.pauli C) * TauCeti.pauli x *
        NormedSpace.exp ((-s : ℂ) • TauCeti.pauli C) =
      (Real.cosh (2 * s) : ℂ) • TauCeti.pauli x +
        (Complex.I * (Real.sinh (2 * s) : ℂ)) • TauCeti.pauli (C ⨯₃ x) := by
  have hCx : C ⬝ᵥ x = 0 := by rw [dotProduct_comm, hx]
  have hPCx : TauCeti.pauli C * TauCeti.pauli x = Complex.I • TauCeti.pauli (C ⨯₃ x) := by
    rw [TauCeti.pauli_mul_pauli, hCx, Complex.ofReal_zero, zero_smul, zero_add]
  have hPxC : TauCeti.pauli x * TauCeti.pauli C = -Complex.I • TauCeti.pauli (C ⨯₃ x) := by
    rw [TauCeti.pauli_mul_pauli, hx, Complex.ofReal_zero, zero_smul, zero_add, ← cross_anticomm,
      map_neg, smul_neg, neg_smul]
  have hCxC_dot : (C ⨯₃ x) ⬝ᵥ C = 0 := by rw [dotProduct_comm, dot_self_cross]
  have hCxC_cross : (C ⨯₃ x) ⨯₃ C = x := by
    rw [cross_cross_eq_smul_sub_smul, hC, hx, one_smul, zero_smul, sub_zero]
  have hPCxC : TauCeti.pauli (C ⨯₃ x) * TauCeti.pauli C = Complex.I • TauCeti.pauli x := by
    rw [TauCeti.pauli_mul_pauli, hCxC_dot, Complex.ofReal_zero, zero_smul, zero_add, hCxC_cross]
  rw [exp_real_smul_pauli C hC s, ← Complex.ofReal_neg s, exp_real_smul_pauli C hC (-s),
    Real.cosh_neg, Real.sinh_neg]
  set ch : ℂ := (Real.cosh s : ℂ)
  set sh : ℂ := (Real.sinh s : ℂ)
  have hneg_sh : ((-Real.sinh s : ℝ) : ℂ) = -sh := by simp [sh]
  have hstep1 :
      (ch • (1 : Matrix (Fin 2) (Fin 2) ℂ) + sh • TauCeti.pauli C) * TauCeti.pauli x =
        ch • TauCeti.pauli x + (sh * Complex.I) • TauCeti.pauli (C ⨯₃ x) := by
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hPCx, smul_smul]
  have hstep2 :
      (ch • TauCeti.pauli x + (sh * Complex.I) • TauCeti.pauli (C ⨯₃ x)) *
          (ch • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((-Real.sinh s : ℝ) : ℂ) • TauCeti.pauli C) =
        (ch * ch - sh * sh * (Complex.I * Complex.I)) • TauCeti.pauli x +
          (Complex.I * (2 * sh * ch)) • TauCeti.pauli (C ⨯₃ x) := by
    rw [hneg_sh, mul_add, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, hPxC, hPCxC, smul_smul]
    module
  rw [hstep1, hstep2, Complex.I_mul_I]
  congr 1
  · congr 1; dsimp [ch, sh]; rw [Real.cosh_two_mul]; push_cast; ring
  · congr 1; dsimp [ch, sh]; rw [Real.sinh_two_mul]; push_cast; ring

/-- Unit processor axis `C = (d × c) / ‖d × c‖` for orthogonal nonzero `c, d : Fin 3 → ℝ`
(`Schro-RC-R1tex.tex:462`). -/
@[expose, nolint defsWithUnderscore]
def processorAxis (c d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / Real.sqrt (c ⬝ᵥ c * (d ⬝ᵥ d))) • (d ⨯₃ c)

/-- Definitional unfolding of `processorAxis`. -/
theorem processorAxis_def :
    processorAxis = fun c d : Fin 3 → ℝ ↦
      (1 / Real.sqrt (c ⬝ᵥ c * (d ⬝ᵥ d))) • (d ⨯₃ c) := rfl

/-- Evaluation formula for `processorAxis`. -/
@[simp]
theorem processorAxis_apply (c d : Fin 3 → ℝ) :
    processorAxis c d = (1 / Real.sqrt (c ⬝ᵥ c * (d ⬝ᵥ d))) • (d ⨯₃ c) := rfl

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact lt_of_le_of_ne hnn (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

/-- `processorAxis c d` is a unit vector when `c ⬝ᵥ d = 0`, `c ≠ 0`, and `d ≠ 0`. -/
theorem processorAxis_dot_self {c d : Fin 3 → ℝ} (hcd : c ⬝ᵥ d = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    processorAxis c d ⬝ᵥ processorAxis c d = 1 := by
  have hprod_pos : 0 < c ⬝ᵥ c * (d ⬝ᵥ d) :=
    mul_pos (dotProduct_self_pos_of_ne_zero hc) (dotProduct_self_pos_of_ne_zero hd)
  have hcross_norm : (d ⨯₃ c) ⬝ᵥ (d ⨯₃ c) = c ⬝ᵥ c * (d ⬝ᵥ d) := by
    rw [cross_dot_cross, dotProduct_comm d c, hcd]; ring
  set r : ℝ := Real.sqrt (c ⬝ᵥ c * (d ⬝ᵥ d))
  have hsq : c ⬝ᵥ c * (d ⬝ᵥ d) = r * r := (Real.mul_self_sqrt hprod_pos.le).symm
  have hne : r ≠ 0 := Real.sqrt_ne_zero'.mpr hprod_pos
  rw [processorAxis_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hcross_norm]
  change (1 / r) * ((1 / r) * (c ⬝ᵥ c * (d ⬝ᵥ d))) = 1
  rw [hsq]
  field_simp

/-- `c` is orthogonal to `processorAxis c d`. -/
theorem dot_processorAxis_left (c d : Fin 3 → ℝ) : c ⬝ᵥ processorAxis c d = 0 := by
  rw [processorAxis_apply, dotProduct_smul, dot_cross_self, smul_zero]

/-- `d` is orthogonal to `processorAxis c d`. -/
theorem dot_processorAxis_right (c d : Fin 3 → ℝ) : d ⬝ᵥ processorAxis c d = 0 := by
  rw [processorAxis_apply, dotProduct_smul, dot_self_cross, smul_zero]

/-- Cross product `C ⨯₃ c = -(‖c‖ / ‖d‖) • d` (`Schro-RC-R1tex.tex:467`). -/
theorem processorAxis_cross_left {c d : Fin 3 → ℝ} (hcd : c ⬝ᵥ d = 0)
    (hc : c ≠ 0) (_hd : d ≠ 0) :
    processorAxis c d ⨯₃ c = -(Real.sqrt (c ⬝ᵥ c) / Real.sqrt (d ⬝ᵥ d)) • d := by
  have hc_pos : 0 < c ⬝ᵥ c := dotProduct_self_pos_of_ne_zero hc
  set rc : ℝ := Real.sqrt (c ⬝ᵥ c)
  set rd : ℝ := Real.sqrt (d ⬝ᵥ d)
  have hcc : c ⬝ᵥ c = rc * rc := (Real.mul_self_sqrt hc_pos.le).symm
  have hne : rc ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
  rw [processorAxis_apply, LinearMap.map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
    dotProduct_comm d c, hcd, zero_smul, zero_sub, smul_neg, neg_smul, smul_smul,
    Real.sqrt_mul hc_pos.le (d ⬝ᵥ d)]
  congr 2
  change (1 / (rc * rd)) * (c ⬝ᵥ c) = rc / rd
  rw [hcc]
  field_simp

/-- Cross product `C ⨯₃ d = (‖d‖ / ‖c‖) • c` (`Schro-RC-R1tex.tex:466`). -/
theorem processorAxis_cross_right {c d : Fin 3 → ℝ} (hcd : c ⬝ᵥ d = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) :
    processorAxis c d ⨯₃ d = (Real.sqrt (d ⬝ᵥ d) / Real.sqrt (c ⬝ᵥ c)) • c := by
  have hc_pos : 0 < c ⬝ᵥ c := dotProduct_self_pos_of_ne_zero hc
  have hd_pos : 0 < d ⬝ᵥ d := dotProduct_self_pos_of_ne_zero hd
  set rc : ℝ := Real.sqrt (c ⬝ᵥ c)
  set rd : ℝ := Real.sqrt (d ⬝ᵥ d)
  have hdd : d ⬝ᵥ d = rd * rd := (Real.mul_self_sqrt hd_pos.le).symm
  have hne : rd ≠ 0 := Real.sqrt_ne_zero'.mpr hd_pos
  rw [processorAxis_apply, LinearMap.map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
    hcd, zero_smul, sub_zero, smul_smul, Real.sqrt_mul hc_pos.le (d ⬝ᵥ d)]
  congr 1
  change (1 / (rc * rd)) * (d ⬝ᵥ d) = rd / rc
  rw [hdd]
  field_simp

private lemma real_smul_pauli (r : ℝ) (v : Fin 3 → ℝ) :
    r • TauCeti.pauli v = (r : ℂ) • TauCeti.pauli v := by
  ext i j; simp [Complex.real_smul]

/-- Processor conjugation of `pauli c` (`Schro-RC-R1tex.tex:477`):
`exp (s (C · σ)) * (c · σ) * exp (-s (C · σ)) =`
`cosh (2 s) (c · σ) - i sinh (2 s) (‖c‖/‖d‖) (d · σ)`. -/
theorem exp_processorAxis_conj_pauli_left {c d : Fin 3 → ℝ} (hcd : c ⬝ᵥ d = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • TauCeti.pauli (processorAxis c d)) * TauCeti.pauli c *
        NormedSpace.exp ((-s : ℂ) • TauCeti.pauli (processorAxis c d)) =
      (Real.cosh (2 * s) : ℂ) • TauCeti.pauli c -
        (Complex.I * (Real.sinh (2 * s) : ℂ) *
          ((Real.sqrt (c ⬝ᵥ c) / Real.sqrt (d ⬝ᵥ d) : ℝ) : ℂ)) • TauCeti.pauli d := by
  rw [exp_pauli_conj_pauli (processorAxis c d) c
    (processorAxis_dot_self hcd hc hd) (dot_processorAxis_left c d) s,
    processorAxis_cross_left hcd hc hd, map_smul TauCeti.pauli, real_smul_pauli, smul_smul]
  module

/-- Processor conjugation of `pauli d` (`Schro-RC-R1tex.tex:479`):
`exp (s (C · σ)) * (d · σ) * exp (-s (C · σ)) =`
`cosh (2 s) (d · σ) + i sinh (2 s) (‖d‖/‖c‖) (c · σ)`. -/
theorem exp_processorAxis_conj_pauli_right {c d : Fin 3 → ℝ} (hcd : c ⬝ᵥ d = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • TauCeti.pauli (processorAxis c d)) * TauCeti.pauli d *
        NormedSpace.exp ((-s : ℂ) • TauCeti.pauli (processorAxis c d)) =
      (Real.cosh (2 * s) : ℂ) • TauCeti.pauli d +
        (Complex.I * (Real.sinh (2 * s) : ℂ) *
          ((Real.sqrt (d ⬝ᵥ d) / Real.sqrt (c ⬝ᵥ c) : ℝ) : ℂ)) • TauCeti.pauli c := by
  rw [exp_pauli_conj_pauli (processorAxis c d) d
    (processorAxis_dot_self hcd hc hd) (dot_processorAxis_right c d) s,
    processorAxis_cross_right hcd hc hd, map_smul TauCeti.pauli, real_smul_pauli, smul_smul]

/-! ### 4. Reflection Symmetry and Hermitian-Reflection Pauli Decomposition -/

/-- For a unit vector `n : Fin 3 → ℝ`, `pauli n * pauli n = 1`. -/
theorem pauli_mul_pauli_self_of_dot_eq_one {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    TauCeti.pauli n * TauCeti.pauli n = 1 := by
  rw [TauCeti.pauli_mul_self, hn, Complex.ofReal_one, one_smul]

/-- For unit `n` orthogonal to `x`, conjugation by `pauli n` negates `pauli x`. -/
theorem pauli_conj_pauli_of_dot_eq_zero {n x : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (hx : n ⬝ᵥ x = 0) :
    TauCeti.pauli n * TauCeti.pauli x * TauCeti.pauli n = -TauCeti.pauli x := by
  have hnx : TauCeti.pauli n * TauCeti.pauli x = Complex.I • TauCeti.pauli (n ⨯₃ x) := by
    rw [TauCeti.pauli_mul_pauli, hx, Complex.ofReal_zero, zero_smul, zero_add]
  have hxn : TauCeti.pauli x * TauCeti.pauli n = -(TauCeti.pauli n * TauCeti.pauli x) := by
    have hx' : x ⬝ᵥ n = 0 := by rw [dotProduct_comm, hx]
    rw [TauCeti.pauli_mul_pauli, hx', Complex.ofReal_zero, zero_smul, zero_add,
      ← cross_anticomm, map_neg, smul_neg, hnx]
  rw [mul_assoc, hxn, mul_neg, ← mul_assoc, pauli_mul_pauli_self_of_dot_eq_one hn, one_mul]

private lemma pauli_conj_exp_of_conj_neg {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {N X : R} (hN2 : N * N = 1) (hX : N * X * N = -X) (c h : ℂ) :
    N * NormedSpace.exp ((c * h) • X) * N = NormedSpace.exp ((c * -h) • X) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  let u : Rˣ := ⟨N, N, hN2, hN2⟩
  have hconj : (u : R) * ((c * h) • X) * (↑u⁻¹ : R) = (c * -h) • X := by
    change N * ((c * h) • X) * N = (c * -h) • X
    rw [mul_smul_comm, smul_mul_assoc, hX, smul_neg, mul_neg, neg_smul]
  have hexp := (NormedSpace.exp_units_conj u ((c * h) • X)).symm
  change N * NormedSpace.exp ((c * h) • X) * N =
    NormedSpace.exp ((u : R) * ((c * h) • X) * (↑u⁻¹ : R)) at hexp
  rwa [hconj] at hexp

private lemma pauli_conj_foldl_eval {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {s : ℕ} (S : NumericalAnalysis.ComplexSplittingScheme s)
    {N A B : R} (hN2 : N * N = 1) (hA : N * A * N = -A) (hB : N * B * N = -B) (h : ℂ)
    (l : List (Fin s)) (acc : R) :
    N * (l.foldl (fun acc j ↦
      NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc) acc) * N =
    l.foldl (fun acc j ↦
      NormedSpace.exp ((S.b j.succ * -h) • B) * NormedSpace.exp ((S.a j * -h) • A) * acc)
      (N * acc * N) := by
  induction l generalizing acc with
  | nil => simp
  | cons j tl ih =>
    simp only [List.foldl_cons]
    have hstep :
        N * (NormedSpace.exp ((S.b j.succ * h) • B) *
          NormedSpace.exp ((S.a j * h) • A) * acc) * N =
        NormedSpace.exp ((S.b j.succ * -h) • B) *
          NormedSpace.exp ((S.a j * -h) • A) * (N * acc * N) := by
      calc
        N * (NormedSpace.exp ((S.b j.succ * h) • B) *
            NormedSpace.exp ((S.a j * h) • A) * acc) * N
          = (N * NormedSpace.exp ((S.b j.succ * h) • B) * N) *
              (N * NormedSpace.exp ((S.a j * h) • A) * N) * (N * acc * N) := by
            simp only [mul_assoc]
            rw [← mul_assoc N N, hN2, one_mul, ← mul_assoc N N, hN2, one_mul]
        _ = NormedSpace.exp ((S.b j.succ * -h) • B) *
              NormedSpace.exp ((S.a j * -h) • A) * (N * acc * N) := by
            rw [pauli_conj_exp_of_conj_neg hN2 hB, pauli_conj_exp_of_conj_neg hN2 hA]
    rw [ih, hstep]

/-- Reflection symmetry for any splitting scheme in $\mathrm{SU}(2)$:
if `n ⬝ᵥ n = 1` and `n ⬝ᵥ a = n ⬝ᵥ b = 0`, then conjugation by `N = pauli n` sends
`S.eval (su2GenA a) (su2GenB b) h` to `S.eval (su2GenA a) (su2GenB b) (-h)`. -/
theorem reflection_eval_su2Gen {s : ℕ} (S : NumericalAnalysis.ComplexSplittingScheme s)
    {a b n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hna : n ⬝ᵥ a = 0) (hnb : n ⬝ᵥ b = 0)
    (h : ℝ) :
    TauCeti.pauli n * S.eval (su2GenA a) (su2GenB b) (h : ℂ) * TauCeti.pauli n =
      S.eval (su2GenA a) (su2GenB b) ((-h : ℝ) : ℂ) := by
  set N : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli n
  have hN2 : N * N = 1 := pauli_mul_pauli_self_of_dot_eq_one hn
  have hA : N * su2GenA a * N = -su2GenA a := by
    rw [su2GenA_apply, mul_smul_comm, smul_mul_assoc, pauli_conj_pauli_of_dot_eq_zero hn hna,
      smul_neg]
  have hB : N * su2GenB b * N = -su2GenB b := by
    rw [su2GenB_apply, mul_smul_comm, smul_mul_assoc, pauli_conj_pauli_of_dot_eq_zero hn hnb,
      smul_neg]
  rw [NumericalAnalysis.ComplexSplittingScheme.eval_def,
    NumericalAnalysis.ComplexSplittingScheme.eval_def, Complex.ofReal_neg,
    pauli_conj_foldl_eval S hN2 hA hB (h : ℂ), pauli_conj_exp_of_conj_neg hN2 hB (S.b 0) (h : ℂ)]

/-- If `n ⬝ᵥ n = 1` and `Mᴴ = pauli n * M * pauli n`, then `(M.trace).im = 0`. -/
theorem trace_im_eq_zero_of_conjTranspose_eq_reflection {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ = TauCeti.pauli n * M * TauCeti.pauli n) :
    (M.trace).im = 0 := by
  have htr : star (M.trace) = M.trace := by
    calc
      star (M.trace) = (Mᴴ).trace := (Matrix.trace_conjTranspose M).symm
      _ = (TauCeti.pauli n * (M * TauCeti.pauli n)).trace := by rw [hM, mul_assoc]
      _ = (M * TauCeti.pauli n * TauCeti.pauli n).trace := Matrix.trace_mul_comm _ _
      _ = M.trace := by rw [mul_assoc, pauli_mul_pauli_self_of_dot_eq_one hn, mul_one]
  exact Complex.conj_eq_iff_im.mp htr

private lemma det_add_smul_one_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : X.trace = 0) (τ : ℂ) :
    (τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + X).det = τ ^ 2 + X.det := by
  have h11 : X 1 1 = -X 0 0 := by rw [Matrix.trace_fin_two] at htr; linear_combination htr
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fin.isValue]
  simp [h11]; ring

private lemma det_pauli_sub_I_smul_pauli {c d : Fin 3 → ℝ} (hcd : c ⬝ᵥ d = 0) :
    (TauCeti.pauli c - Complex.I • TauCeti.pauli d).det =
      (((d ⬝ᵥ d - c ⬝ᵥ c : ℝ)) : ℂ) := by
  simp only [TauCeti.pauli_apply, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, dotProduct, Fin.sum_univ_three] at hcd ⊢
  have hcdC : (c 0 : ℂ) * d 0 + c 1 * d 1 + c 2 * d 2 = 0 := by exact_mod_cast hcd
  set z₀ : ℂ := c 0 - Complex.I * d 0
  set z₁ : ℂ := c 1 - Complex.I * d 1
  set z₂ : ℂ := c 2 - Complex.I * d 2
  have hA : (c 0 : ℂ) - c 1 * Complex.I - Complex.I * (d 0 - d 1 * Complex.I) =
      z₀ - Complex.I * z₁ := by dsimp [z₀, z₁]; ring
  have hB : (c 0 : ℂ) + c 1 * Complex.I - Complex.I * (d 0 + d 1 * Complex.I) =
      z₀ + Complex.I * z₁ := by dsimp [z₀, z₁]; ring
  have h01 : ((c 0 : ℂ) - c 1 * Complex.I - Complex.I * (d 0 - d 1 * Complex.I)) *
      ((c 0 : ℂ) + c 1 * Complex.I - Complex.I * (d 0 + d 1 * Complex.I)) = z₀ ^ 2 + z₁ ^ 2 := by
    rw [hA, hB]; linear_combination -z₁ ^ 2 * Complex.I_sq
  have h22 : ((c 2 : ℂ) - Complex.I * d 2) * (-(c 2 : ℂ) - Complex.I * -d 2) = -(z₂ ^ 2) := by
    dsimp [z₂]; ring
  rw [h01, h22]; dsimp [z₀, z₁, z₂]; push_cast
  linear_combination -((d 0 : ℂ) ^ 2 + d 1 ^ 2 + d 2 ^ 2) * Complex.I_sq + 2 * Complex.I * hcdC

/-- Pauli decomposition of a `2 × 2` complex matrix satisfying reflection symmetry
`Mᴴ = pauli n * M * pauli n` and `M.det = 1`:
`M = (M.trace / 2) • 1 + pauli c - i • pauli d` with `c ⬝ᵥ d = 0` and
`(M.trace.re / 2) ^ 2 + d ⬝ᵥ d - c ⬝ᵥ c = 1`. -/
theorem exists_pauli_decomp_of_conjTranspose_eq_reflection {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : Mᴴ = TauCeti.pauli n * M * TauCeti.pauli n) (hdet : M.det = 1) :
    ∃ c d : Fin 3 → ℝ,
      c ⬝ᵥ d = 0 ∧
      (M.trace.re / 2) ^ 2 + d ⬝ᵥ d - c ⬝ᵥ c = 1 ∧
      M = (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        TauCeti.pauli c - Complex.I • TauCeti.pauli d := by
  set τ : ℂ := M.trace / 2
  set M₀ : Matrix (Fin 2) (Fin 2) ℂ := M - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have htr_im : (M.trace).im = 0 := trace_im_eq_zero_of_conjTranspose_eq_reflection hn hM
  have hτ_conj : star τ = τ := by rw [Complex.star_def, Complex.conj_eq_iff_im]; simp [τ, htr_im]
  have htr_M₀ : M₀.trace = 0 := by
    dsimp [M₀, τ]; rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat]; ring
  have htr_M₀H : (M₀ᴴ).trace = 0 := by rw [Matrix.trace_conjTranspose, htr_M₀, star_zero]
  set H₁ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (M₀ + M₀ᴴ)
  set H₂ : Matrix (Fin 2) (Fin 2) ℂ := (Complex.I / 2 : ℂ) • (M₀ - M₀ᴴ)
  have hH₁_herm : H₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, show star (1 / 2 : ℂ) = 1 / 2 by simp, add_comm]
  have hH₂_herm : H₂.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose,
      show star (Complex.I / 2 : ℂ) = -(Complex.I / 2) by simp [star_div₀]; ring,
      neg_smul, ← smul_neg, neg_sub]
  obtain ⟨c, hc⟩ := TauCeti.exists_pauli_eq_iff.mpr ⟨hH₁_herm, by
    dsimp [H₁]; rw [Matrix.trace_smul, Matrix.trace_add, htr_M₀, htr_M₀H, add_zero, smul_zero]⟩
  obtain ⟨d, hd⟩ := TauCeti.exists_pauli_eq_iff.mpr ⟨hH₂_herm, by
    dsimp [H₂]; rw [Matrix.trace_smul, Matrix.trace_sub, htr_M₀, htr_M₀H, sub_zero, smul_zero]⟩
  have hM_decomp :
      M = τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli c - Complex.I • TauCeti.pauli d := by
    rw [hc, hd]; dsimp [H₁, H₂, M₀]
    rw [smul_smul, show Complex.I * (Complex.I / 2) = -1 / 2 by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq]
    module
  have hN2 : TauCeti.pauli n * TauCeti.pauli n = 1 := pauli_mul_pauli_self_of_dot_eq_one hn
  have hM₀H_refl : M₀ᴴ = TauCeti.pauli n * M₀ * TauCeti.pauli n := by
    dsimp [M₀]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      hτ_conj, hM, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hN2]
  have hM₀_refl : TauCeti.pauli n * M₀ᴴ * TauCeti.pauli n = M₀ := by
    rw [hM₀H_refl, ← mul_assoc, ← mul_assoc, hN2, one_mul, mul_assoc, hN2, mul_one]
  have hc_refl : TauCeti.pauli n * TauCeti.pauli c * TauCeti.pauli n = TauCeti.pauli c := by
    rw [hc]; dsimp [H₁]
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hM₀_refl, ← hM₀H_refl, add_comm]
  have hd_refl : TauCeti.pauli n * TauCeti.pauli d * TauCeti.pauli n = -TauCeti.pauli d := by
    rw [hd]; dsimp [H₂]
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hM₀_refl, ← hM₀H_refl, ← neg_sub,
      smul_neg]
  have hcd : c ⬝ᵥ d = 0 := by
    have h1 : (TauCeti.pauli c * TauCeti.pauli d).trace =
        (TauCeti.pauli n * (TauCeti.pauli c * TauCeti.pauli n * TauCeti.pauli d)).trace := by
      conv_lhs => rw [← hc_refl]
      simp only [mul_assoc]
    have h2 : (TauCeti.pauli n * (TauCeti.pauli c * TauCeti.pauli n * TauCeti.pauli d)).trace =
        ((TauCeti.pauli c * TauCeti.pauli n * TauCeti.pauli d) * TauCeti.pauli n).trace :=
      Matrix.trace_mul_comm _ _
    have h3 : ((TauCeti.pauli c * TauCeti.pauli n * TauCeti.pauli d) * TauCeti.pauli n).trace =
        -(TauCeti.pauli c * TauCeti.pauli d).trace := by
      have hassoc : (TauCeti.pauli c * TauCeti.pauli n * TauCeti.pauli d) * TauCeti.pauli n =
          TauCeti.pauli c * (TauCeti.pauli n * TauCeti.pauli d * TauCeti.pauli n) := by
        simp only [mul_assoc]
      rw [hassoc, hd_refl, mul_neg, Matrix.trace_neg]
    have htr_cd : (TauCeti.pauli c * TauCeti.pauli d).trace = 0 := by
      linear_combination (h1.trans (h2.trans h3)) / 2
    rw [TauCeti.trace_pauli_mul_pauli] at htr_cd
    exact Complex.ofReal_eq_zero.mp (by linear_combination htr_cd / 2)
  have hX_tr : (TauCeti.pauli c - Complex.I • TauCeti.pauli d).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, TauCeti.trace_pauli, TauCeti.trace_pauli, smul_zero,
      sub_zero]
  have hdet_eq : ((M.trace.re / 2) ^ 2 + d ⬝ᵥ d - c ⬝ᵥ c : ℝ) = 1 := by
    have hτ_real : τ = ((M.trace.re / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [τ, htr_im]
    have hM' : M = τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (TauCeti.pauli c - Complex.I • TauCeti.pauli d) := by rw [hM_decomp, add_sub_assoc]
    have h1 : (1 : ℂ) = M.det := hdet.symm
    rw [hM', det_add_smul_one_of_trace_eq_zero hX_tr τ, det_pauli_sub_I_smul_pauli hcd,
      hτ_real, Complex.ofReal_sub] at h1
    have h1' : (((M.trace.re / 2) ^ 2 + d ⬝ᵥ d - c ⬝ᵥ c : ℝ) : ℂ) = (1 : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow]; linear_combination -h1
    exact Complex.ofReal_inj.mp h1'
  exact ⟨c, d, hcd, hdet_eq, hM_decomp⟩

end Papers.arxiv_2104_02412
