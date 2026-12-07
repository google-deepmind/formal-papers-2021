module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Edgar Solomonik, "Fast and
   Accurate Randomized Algorithms for Low-rank Tensor Decompositions", arXiv:2104.01101,
   https://arxiv.org/abs/2104.01101. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorSketch
public import Papers.arxiv_2104_01101.LeverageSamplingLS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# TensorSketch and DFT/FFT Least-Squares Bounds for Kronecker Chains

This module formalizes the mixed-radix and uniform-mode TensorSketch matrix definitions and
discrete Fourier transform (DFT/FFT) Khatri–Rao identity (Section 3.1, eq. (3.5)), approximate
matrix multiplication and singular-value concentration (Lemmas A.4 and A.5), `(1/2, δ, ε)`-accurate
sketching guarantees (Lemma A.6), unconstrained and rank-constrained Kronecker least-squares bounds
(Theorem A.7 and Theorem 4.1), and general constrained linear least-squares bounds (Appendix B,
Theorem B.1) of Linjian Ma and Edgar Solomonik, *Fast and Accurate Randomized Algorithms for
Low-rank Tensor Decompositions* (`arXiv:2104.01101v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_01101

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Complex

/-! ### 1. Mixed-Radix and Uniform TensorSketch Matrices & DFT/FFT Formula (Section 3.1) -/

/-- Mixed-radix order-`d` TensorSketch matrix in `Matrix (Fin m) (Fin (∏ k, s k)) ℝ`, flattened via
column-major indexing `(Matrix.colMajorEquiv s).symm`. -/
def flatTensorSketchMatrix {d m : ℕ} [NeZero m] {s : Fin d → ℕ}
    (H : (k : Fin d) → Fin (s k) → Fin m) (S : (k : Fin d) → Fin (s k) → ℝ) :
    Matrix (Fin m) (Fin (∏ k, s k)) ℝ :=
  (Matrix.tensorSketchMatrix H S).submatrix id (Matrix.colMajorEquiv s).symm

/-- Definitional expansion of `flatTensorSketchMatrix`. -/
theorem flatTensorSketchMatrix_def {d m : ℕ} [NeZero m] {s : Fin d → ℕ}
    (H : (k : Fin d) → Fin (s k) → Fin m) (S : (k : Fin d) → Fin (s k) → ℝ) :
    flatTensorSketchMatrix H S =
      (Matrix.tensorSketchMatrix H S).submatrix id (Matrix.colMajorEquiv s).symm := by rfl

/-- Entrywise formula for `flatTensorSketchMatrix`. -/
@[simp, grind =]
theorem flatTensorSketchMatrix_apply {d m : ℕ} [NeZero m] {s : Fin d → ℕ}
    (H : (k : Fin d) → Fin (s k) → Fin m) (S : (k : Fin d) → Fin (s k) → ℝ)
    (b : Fin m) (i : Fin (∏ k, s k)) :
    flatTensorSketchMatrix H S b i =
      if b = ∑ k : Fin d, H k ((Matrix.colMajorEquiv s).symm i k) then
        ∏ k : Fin d, S k ((Matrix.colMajorEquiv s).symm i k)
      else 0 := by
  rw [flatTensorSketchMatrix_def, Matrix.submatrix_apply, id_eq, Matrix.tensorSketchMatrix_apply]

/-- Uniform-mode order-`d` TensorSketch matrix in `Matrix (Fin m) (Fin (s ^ d)) ℝ`. -/
def uniformTensorSketchMatrix {d m s : ℕ} [NeZero m]
    (H : Fin d → Fin s → Fin m) (S : Fin d → Fin s → ℝ) :
    Matrix (Fin m) (Fin (s ^ d)) ℝ :=
  (flatTensorSketchMatrix H S).submatrix id (Fin.cast (by simp))

/-- Definitional expansion of `uniformTensorSketchMatrix`. -/
theorem uniformTensorSketchMatrix_def {d m s : ℕ} [NeZero m]
    (H : Fin d → Fin s → Fin m) (S : Fin d → Fin s → ℝ) :
    uniformTensorSketchMatrix H S =
      (flatTensorSketchMatrix H S).submatrix id (Fin.cast (by simp)) := by rfl

/-- Entrywise formula for `uniformTensorSketchMatrix`. -/
@[simp, grind =]
theorem uniformTensorSketchMatrix_apply {d m s : ℕ} [NeZero m]
    (H : Fin d → Fin s → Fin m) (S : Fin d → Fin s → ℝ)
    (b : Fin m) (i : Fin (s ^ d)) :
    uniformTensorSketchMatrix H S b i =
      if b = ∑ k : Fin d,
          H k ((Matrix.colMajorEquiv (fun _ : Fin d ↦ s)).symm (Fin.cast (by simp) i) k) then
        ∏ k : Fin d,
          S k ((Matrix.colMajorEquiv (fun _ : Fin d ↦ s)).symm (Fin.cast (by simp) i) k)
      else 0 := by
  rw [uniformTensorSketchMatrix_def, Matrix.submatrix_apply, id_eq, flatTensorSketchMatrix_apply]

/-- Measurability of `flatTensorSketchMatrix` from modewise hash and sign measurability. -/
theorem measurable_flatTensorSketchMatrix {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ} [NeZero m]
    {s : Fin d → ℕ} {H : (k : Fin d) → Ω → Fin (s k) → Fin m}
    {S : (k : Fin d) → Ω → Fin (s k) → ℝ}
    (hH : ∀ k i, Measurable fun ω ↦ H k ω i) (hS : ∀ k i, Measurable fun ω ↦ S k ω i) :
    Measurable fun ω ↦ flatTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) := by
  rw [Matrix.measurable_iff]; intro b i
  have hm := Matrix.measurable_tensorSketchMatrix hH hS
  rw [Matrix.measurable_iff] at hm
  simpa only [flatTensorSketchMatrix_def, Matrix.submatrix_apply, id_eq] using
    hm b ((Matrix.colMajorEquiv s).symm i)

/-- Measurability of `uniformTensorSketchMatrix` from modewise hash and sign measurability. -/
theorem measurable_uniformTensorSketchMatrix {Ω : Type*} [MeasurableSpace Ω] {d m s : ℕ}
    [NeZero m] {H : Fin d → Ω → Fin s → Fin m} {S : Fin d → Ω → Fin s → ℝ}
    (hH : ∀ k i, Measurable fun ω ↦ H k ω i) (hS : ∀ k i, Measurable fun ω ↦ S k ω i) :
    Measurable fun ω ↦ uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) := by
  rw [Matrix.measurable_iff]; intro b i
  have hm := measurable_flatTensorSketchMatrix hH hS
  rw [Matrix.measurable_iff] at hm
  simpa only [uniformTensorSketchMatrix_def, Matrix.submatrix_apply, id_eq] using
    hm b (Fin.cast (by simp) i)

/-- Mixed-radix Kronecker cyclic-convolution identity: applying `flatTensorSketchMatrix H S` to
`kronChainMatrix A` equals the `d`-fold cyclic convolution over `Fin m` of the modewise
CountSketched factors `Matrix.countSketchOp (H k) (S k) * A k`. -/
theorem flatTensorSketchMatrix_mul_kronChainMatrix {d m : ℕ} [NeZero m] {s R : Fin d → ℕ}
    (H : (k : Fin d) → Fin (s k) → Fin m) (S : (k : Fin d) → Fin (s k) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ)
    (b : Fin m) (j : Fin (∏ k, R k)) :
    (flatTensorSketchMatrix H S * kronChainMatrix A) b j =
      ∑ c ∈ Finset.univ.filter (fun c : Fin d → Fin m ↦ ∑ k, c k = b),
        ∏ k : Fin d,
          (Matrix.countSketchOp (H k) (S k) * A k) (c k) ((Matrix.colMajorEquiv R).symm j k) :=
by
  have he : (flatTensorSketchMatrix H S * kronChainMatrix A) =
      (Matrix.tensorSketchMatrix H S * Matrix.modeKronOp A).submatrix id
        (Matrix.colMajorEquiv R).symm := by
    rw [flatTensorSketchMatrix_def, kronChainMatrix_def, Matrix.submatrix_mul_equiv]
  rw [he, Matrix.submatrix_apply, id_eq, Matrix.tensorSketchMatrix_mul_modeKronOp]

/-- Columnwise 1D Discrete Fourier Transform `colDFT M` of `M : Matrix (Fin m) β ℂ`. -/
noncomputable def colDFT {m : ℕ} {β : Type*} (M : Matrix (Fin m) β ℂ) : Matrix (Fin m) β ℂ :=
  Matrix.of fun ξ j ↦ ∑ b : Fin m,
    Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) * M b j

/-- Definitional expansion of `colDFT`. -/
theorem colDFT_def {m : ℕ} {β : Type*} (M : Matrix (Fin m) β ℂ) :
    colDFT M = Matrix.of fun ξ j ↦ ∑ b : Fin m,
      Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) * M b j := by
  rfl

/-- Entrywise evaluation formula for `colDFT`. -/
@[simp]
theorem colDFT_apply {m : ℕ} {β : Type*} (M : Matrix (Fin m) β ℂ) (ξ : Fin m) (j : β) :
    colDFT M ξ j = ∑ b : Fin m,
      Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) * M b j := by
  rfl

/-- Columnwise 1D Inverse Discrete Fourier Transform `colInvDFT M` of `M : Matrix (Fin m) β ℂ`. -/
noncomputable def colInvDFT {m : ℕ} {β : Type*} (M : Matrix (Fin m) β ℂ) :
    Matrix (Fin m) β ℂ :=
  Matrix.of fun b j ↦ (1 / (m : ℂ)) * ∑ ξ : Fin m,
    Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) * M ξ j

/-- Definitional expansion of `colInvDFT`. -/
theorem colInvDFT_def {m : ℕ} {β : Type*} (M : Matrix (Fin m) β ℂ) :
    colInvDFT M = Matrix.of fun b j ↦ (1 / (m : ℂ)) * ∑ ξ : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) * M ξ j := by
  rfl

/-- Entrywise evaluation formula for `colInvDFT`. -/
@[simp]
theorem colInvDFT_apply {m : ℕ} {β : Type*} (M : Matrix (Fin m) β ℂ) (b : Fin m) (j : β) :
    colInvDFT M b j = (1 / (m : ℂ)) * ∑ ξ : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) * M ξ j := by
  rfl

private theorem dft_character_orthogonality {m : ℕ} [NeZero m] (b c : Fin m) :
    (1 / (m : ℂ)) * ∑ ξ : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * ((b.1 : ℂ) - (c.1 : ℂ)) / (m : ℂ)) =
      if b = c then 1 else 0 := by
  have hm_ne : m ≠ 0 := NeZero.ne m
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((b.1 : ℂ) - (c.1 : ℂ)) / (m : ℂ))
  have hsum_pow : (∑ ξ : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * ((b.1 : ℂ) - (c.1 : ℂ)) / (m : ℂ))) =
      ∑ ξ ∈ Finset.range m, r ^ ξ := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hrm : r ^ m = 1 := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    have hexp : (m : ℂ) * (2 * Real.pi * Complex.I * ((b.1 : ℂ) - (c.1 : ℂ)) / (m : ℂ)) =
        (((b.1 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hmC]; push_cast; ring
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  rw [hsum_pow]
  by_cases hbc : b = c
  · subst hbc; have hr1 : r = 1 := by simp [r]
    simp [hr1, hmC]
  · have hr_ne1 : r ≠ 1 := by
      intro hr1
      dsimp only [r] at hr1
      rw [show (2 * Real.pi * Complex.I * ((b.1 : ℂ) - (c.1 : ℂ)) / (m : ℂ)) =
          ((b.1 : ℤ) - (c.1 : ℤ) : ℤ) * (2 * Real.pi * Complex.I / (m : ℂ)) by
          push_cast; ring] at hr1
      rcases Complex.exp_eq_one_iff.mp hr1 with ⟨k, hk⟩
      have hk' : (((b.1 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) = (k : ℂ) * (m : ℂ) := by
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hk1 : (((b.1 : ℤ) - (c.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
            (k : ℂ) * (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) := by
          calc _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = _ := by field_simp [hmC]
        exact mul_right_cancel₀ (div_ne_zero h2piI hmC) hk1
      have hzk : (b.1 : ℤ) - (c.1 : ℤ) = k * (m : ℤ) := by exact_mod_cast hk'
      have hdiv : (m : ℤ) ∣ (b.1 : ℤ) - (c.1 : ℤ) := ⟨k, by linarith⟩
      have hbd1 : -(m : ℤ) < (b.1 : ℤ) - (c.1 : ℤ) := by omega
      have hbd2 : (b.1 : ℤ) - (c.1 : ℤ) < (m : ℤ) := by omega
      rcases hdiv with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      have hbeqc : (b.1 : ℤ) = (c.1 : ℤ) := by rw [hq0, mul_zero] at hq; omega
      exact hbc (Fin.ext (Int.ofNat.inj hbeqc))
    rw [geom_sum_eq hr_ne1 m, hrm, sub_self, zero_div, mul_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hbc)]

/-- Eq. (3.5) (`contents/sketching.tex:61-67`): over `ℂ`, applying `flatTensorSketchMatrix H S` to
`kronChainMatrix A` equals the columnwise inverse DFT of the transposed Khatri–Rao product of the
transposed columnwise DFTs of the modewise CountSketched factors `S^{(k)} A^{(k)}`. -/
theorem flatTensorSketchMatrix_mul_kronChainMatrix_eq_fft {d m : ℕ} [NeZero m] {s R : Fin d → ℕ}
    (H : (k : Fin d) → Fin (s k) → Fin m) (S : (k : Fin d) → Fin (s k) → ℝ)
    (A : (k : Fin d) → Matrix (Fin (s k)) (Fin (R k)) ℝ) :
    (flatTensorSketchMatrix H S * kronChainMatrix A).map Complex.ofReal =
      colInvDFT ((Matrix.piKhatriRao (fun k ↦
        (colDFT ((Matrix.countSketchOp (H k) (S k) * A k).map Complex.ofReal))ᵀ))ᵀ.submatrix
          id (Matrix.colMajorEquiv R).symm) := by
  ext b j
  rw [Matrix.map_apply, flatTensorSketchMatrix_mul_kronChainMatrix, Complex.ofReal_sum]
  simp only [colInvDFT_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
    Matrix.piKhatriRao_apply, colDFT_apply, Matrix.map_apply]
  let P : (Fin d → Fin m) → ℂ := fun c ↦
    ∏ k : Fin d, ((Matrix.countSketchOp (H k) (S k) * A k) (c k)
      ((Matrix.colMajorEquiv R).symm j k) : ℂ)
  have hprod_dft : ∀ ξ : Fin m,
      (∏ k : Fin d, ∑ c : Fin m,
        Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (c.1 : ℂ) / (m : ℂ)) *
          ((Matrix.countSketchOp (H k) (S k) * A k) c
            ((Matrix.colMajorEquiv R).symm j k) : ℂ)) =
      ∑ c : Fin d → Fin m,
        Complex.exp
            (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, (c k).1 : ℂ) / (m : ℂ)) *
          P c := by
    intro ξ
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Complex.exp_sum]
    congr 1; simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  have hval_sum : ∀ (T : Finset (Fin d)) (f : Fin d → Fin m),
      ((∑ k ∈ T, f k).1 : ℕ) = (∑ k ∈ T, (f k).1) % m := fun T f ↦ by
    classical
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Fin.val_zero, Nat.zero_mod]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih, Nat.add_mod_mod]
  have horth : ∀ c : Fin d → Fin m,
      (1 / (m : ℂ)) * (∑ ξ : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) *
          Complex.exp
            (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, (c k).1 : ℂ) / (m : ℂ))) =
      if b = ∑ k : Fin d, c k then 1 else 0 := by
    intro c
    have hle : (∑ k : Fin d, c k).1 ≤ ∑ k : Fin d, (c k).1 := by
      rw [hval_sum Finset.univ c]; exact Nat.mod_le _ _
    have hdvd : m ∣ ∑ k : Fin d, (c k).1 - (∑ k : Fin d, c k).1 := by
      rw [hval_sum Finset.univ c]; exact Nat.dvd_sub_mod _
    rcases hdvd with ⟨q, hq⟩
    have hexp_mul : ∀ ξ : Fin m,
        Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) *
          Complex.exp
            (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, (c k).1 : ℂ) / (m : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
          ((b.1 : ℂ) - ((∑ k : Fin d, c k).1 : ℂ)) / (m : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
            (((∑ k : Fin d, (c k).1) - (∑ k : Fin d, c k).1 : ℕ) : ℂ) / (m : ℂ)) := by
      intro ξ
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hsub : (∑ k : Fin d, ((c k).1 : ℂ)) =
          ((∑ k : Fin d, c k).1 : ℂ) +
            (((∑ k : Fin d, (c k).1) - (∑ k : Fin d, c k).1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub hle, ← Nat.cast_sum]; ring
      rw [show (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ) +
          -2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, ((c k).1 : ℂ)) / (m : ℂ)) =
          (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) -
            2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
              (((∑ k : Fin d, c k).1 : ℂ) +
                (((∑ k : Fin d, (c k).1) - (∑ k : Fin d, c k).1 : ℕ) : ℂ))) / (m : ℂ) by
          rw [← hsub]; ring]
      ring
    have hmod_eq : ∀ ξ : Fin m,
        Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
          (((∑ k : Fin d, (c k).1) - (∑ k : Fin d, c k).1 : ℕ) : ℂ) / (m : ℂ)) = 1 := by
      intro ξ
      have harg : -2 * Real.pi * Complex.I * (ξ.1 : ℂ) *
          (((∑ k : Fin d, (c k).1) - (∑ k : Fin d, c k).1 : ℕ) : ℂ) / (m : ℂ) =
          (-(ξ.1 * q : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
        rw [hq]; push_cast
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
        field_simp [hmC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hexp_mul, hmod_eq, mul_one]
    exact dft_character_orthogonality b (∑ k : Fin d, c k)
  calc
    ∑ c ∈ Finset.univ.filter (fun c : Fin d → Fin m ↦ ∑ k, c k = b),
        ((∏ k : Fin d, (Matrix.countSketchOp (H k) (S k) * A k) (c k)
          ((Matrix.colMajorEquiv R).symm j k) : ℝ) : ℂ)
      = ∑ c ∈ Finset.univ.filter (fun c : Fin d → Fin m ↦ ∑ k, c k = b), P c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Complex.ofReal_prod]
    _ = ∑ c : Fin d → Fin m, (if b = ∑ k : Fin d, c k then 1 else 0) * P c := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hcb : ∑ k : Fin d, c k = b
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcb h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hcb.symm h), one_mul]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcb),
              ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hcb), zero_mul]
    _ = ∑ c : Fin d → Fin m, ((1 / (m : ℂ)) * ∑ ξ : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) *
            Complex.exp
              (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, (c k).1 : ℂ) / (m : ℂ))) *
          P c := by
          refine Finset.sum_congr rfl fun c _ ↦ by rw [horth c]
    _ = ∑ c : Fin d → Fin m, ∑ ξ : Fin m, (1 / (m : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) *
            (Complex.exp
                (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, (c k).1 : ℂ) / (m : ℂ)) *
              P c)) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ by ring
    _ = (1 / (m : ℂ)) * ∑ ξ : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) *
            ∑ c : Fin d → Fin m,
              Complex.exp
                  (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (∑ k : Fin d, (c k).1 : ℂ) / (m : ℂ)) *
                P c := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = (1 / (m : ℂ)) * ∑ ξ : Fin m,
          Complex.exp (2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (b.1 : ℂ) / (m : ℂ)) *
            ∏ k : Fin d, ∑ c : Fin m,
              Complex.exp (-2 * Real.pi * Complex.I * (ξ.1 : ℂ) * (c.1 : ℂ) / (m : ℂ)) *
                ((Matrix.countSketchOp (H k) (S k) * A k) c
                  ((Matrix.colMajorEquiv R).symm j k) : ℂ) := by
          refine congrArg ((1 / (m : ℂ)) * ·) (Finset.sum_congr rfl fun ξ _ ↦ ?_)
          rw [hprod_dft ξ]

/-! ### 2. Approximate Matrix Multiplication with TensorSketch
(``) -/

private theorem frobenius_norm_submatrix_equiv_left {α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e : α' ≃ α) (M : Matrix α β ℝ) : ‖M.submatrix e id‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp_rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  rw [← e.sum_comp (fun a ↦ ∑ b : β, M a b * M a b)]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ rfl

/-- General-width approximate matrix multiplication bound for `uniformTensorSketchMatrix`:
for `P : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ`, `B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ`,
`0 < ε`, `0 < δ`, and `(2 + 3 ^ (N - 1)) / (ε ^ 2 * δ) ≤ m`,
`‖Pᵀ * (Φ ω)ᵀ * Φ ω * B - Pᵀ * B‖_F^2 ≤ ε^2 * ‖P‖_F^2 * ‖B‖_F^2` holds with prob `≥ 1 - δ`. -/
theorem tensorSketch_approx_matmul_gen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s q m n : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    (P : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ) (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : ((2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * δ)) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Pᵀ * B‖ ^ 2 ≤
        ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} := by
  let e : (Fin (N - 1) → Fin s) ≃ Fin (s ^ (N - 1)) :=
    (Matrix.colMajorEquiv (fun _ : Fin (N - 1) ↦ s)).trans (finCongr (by simp))
  let P' : Matrix (Fin (N - 1) → Fin s) (Fin q) ℝ := P.submatrix e id
  let B' : Matrix (Fin (N - 1) → Fin s) (Fin n) ℝ := B.submatrix e id
  have hamm := Matrix.measureReal_frobenius_norm_sq_sub_tensorSketch_le
    hind_modes hind_HS hH hS P' B' hε hδ hm
  have hnorm_P : ‖P'‖ = ‖P‖ := frobenius_norm_submatrix_equiv_left e P
  have hnorm_B : ‖B'‖ = ‖B‖ := frobenius_norm_submatrix_equiv_left e B
  have hmat : ∀ ω : Ω,
      Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Pᵀ * B =
      P'ᵀ * (Matrix.tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        Matrix.tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B' - P'ᵀ * B' := by
    intro ω
    let Φ₀ := Matrix.tensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω)
    have hΦ_eq : uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) =
        Φ₀.submatrix id e.symm := rfl
    have hP_eq : P = P'.submatrix e.symm id := by ext i j; simp [P', Matrix.submatrix_apply]
    have hB_eq : B = B'.submatrix e.symm id := by ext i j; simp [B', Matrix.submatrix_apply]
    have hmulP : uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P = Φ₀ * P' := by
      conv_lhs => rw [hΦ_eq, hP_eq]
      rw [Matrix.submatrix_mul_equiv]; rfl
    have hmulB : uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B = Φ₀ * B' := by
      conv_lhs => rw [hΦ_eq, hB_eq]
      rw [Matrix.submatrix_mul_equiv]; rfl
    have hPtB : Pᵀ * B = P'ᵀ * B' := by
      conv_lhs => rw [hP_eq, hB_eq, Matrix.transpose_submatrix]
      rw [Matrix.submatrix_mul_equiv]; rfl
    have h4 : Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
          uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B =
        P'ᵀ * Φ₀ᵀ * Φ₀ * B' := by
      calc Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
            uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B
          = (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P)ᵀ *
              (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Φ₀ * P')ᵀ * (Φ₀ * B') := by rw [hmulP, hmulB]
        _ = P'ᵀ * Φ₀ᵀ * Φ₀ * B' := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h4, hPtB]
  simpa only [hmat, hnorm_P, hnorm_B] using hamm

/-- Lemma A.4 (``): approximate matrix multiplication with an
order-`(N - 1)` TensorSketch matrix on `P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ`
and `B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ`. -/
theorem tensorSketch_approx_matmul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m n : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    (P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : ((2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * δ)) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Pᵀ * B‖ ^ 2 ≤
        ε ^ 2 * ‖P‖ ^ 2 * ‖B‖ ^ 2} :=
  tensorSketch_approx_matmul_gen hind_modes hind_HS hH hS P B hε hδ hm

/-! ### 3. Singular Value Bound for TensorSketch (``) -/

private theorem singularValue_sq_bounds_of_gram_sub_one_le {m q : ℕ}
    {M : Matrix (Fin m) (Fin q) ℝ} {γ : ℝ} (hnorm : ‖Mᵀ * M - 1‖ ≤ γ) (i : Fin q) :
    1 - γ ≤ M.singularValue i ^ 2 ∧ M.singularValue i ^ 2 ≤ 1 + γ := by
  let E : Matrix (Fin q) (Fin q) ℝ := Mᵀ * M - 1
  have hE : ‖E‖ ≤ γ := hnorm
  let A := M.toEuclideanLin
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin q)) = q := by simp
  let x : EuclideanSpace ℝ (Fin q) := A.rightSingularBasis (Fin.cast hfin.symm i)
  have hx_norm : ‖x‖ = 1 := A.rightSingularBasis.orthonormal.1 _
  have hAx : ‖A x‖ = M.singularValue i := by
    simp [x, A, Matrix.singularValue_def]
  have hquad : ‖A x‖ ^ 2 = ‖x‖ ^ 2 + ⟪x, E.toEuclideanLin x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq (A x), ← real_inner_self_eq_norm_sq x,
      ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hMM : (Mᵀ * M).toEuclideanLin = (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin +
        E.toEuclideanLin := by
      rw [← map_add]; congr 1; simp [E]
    have hcomp : Mᵀ.toEuclideanLin (M.toEuclideanLin x) = (Mᵀ * M).toEuclideanLin x :=
      WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
    have hone : (1 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin x = x :=
      WithLp.ofLp_injective 2 (by simp)
    rw [show A x = M.toEuclideanLin x from rfl, hcomp, hMM, LinearMap.add_apply, hone,
      inner_add_right]
  have hEx : |⟪x, E.toEuclideanLin x⟫_ℝ| ≤ γ := by
    calc |⟪x, E.toEuclideanLin x⟫_ℝ|
        ≤ ‖x‖ * ‖E.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (Matrix.spectralNorm E * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm E x) (norm_nonneg _)
      _ ≤ ‖x‖ * (‖E‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm E) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖E‖ * ‖x‖ ^ 2 := by ring
      _ ≤ γ * 1 ^ 2 := by rw [hx_norm]; gcongr
      _ = γ := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp hEx
  rw [hAx, hx_norm, one_pow] at hquad
  exact ⟨by linarith, by linarith⟩

/-- Singular-value concentration for `uniformTensorSketchMatrix` applied to any orthonormal-column
matrix `Q : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ`: when
`(q : ℝ) ^ 2 * (2 + 3 ^ (N - 1)) / (γ ^ 2 * δ) ≤ m`, every singular value of `Φ ω * Q` satisfies
`1 - γ ≤ σ_i^2 ≤ 1 + γ` with probability at least `1 - δ`. -/
theorem tensorSketch_singularValue_bounds_of_isOrthonormalCols {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N s q m : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {Q : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ} (hQ : Q.IsOrthonormalCols)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hm : (q : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (γ ^ 2 * δ) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω | ∀ i : Fin q,
      1 - γ ≤ (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q).singularValue i ^ 2 ∧
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q).singularValue i ^ 2 ≤
          1 + γ} := by
  by_cases hq0 : q = 0
  · subst hq0
    have huniv : {ω : Ω | ∀ i : Fin 0,
        1 - γ ≤
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q).singularValue i ^ 2 ∧
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q).singularValue i ^ 2 ≤
          1 + γ} = Set.univ :=
      Set.eq_univ_of_forall fun _ i ↦ Fin.elim0 i
    rw [huniv, probReal_univ]; linarith
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    let ε' : ℝ := γ / (q : ℝ)
    have hε' : 0 < ε' := div_pos hγ hq_pos
    have hm_amm : (2 + 3 ^ (N - 1) : ℝ) / (ε' ^ 2 * δ) ≤ (m : ℝ) := by
      have heq : (2 + 3 ^ (N - 1) : ℝ) / (ε' ^ 2 * δ) =
          (q : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (γ ^ 2 * δ) := by
        dsimp only [ε']; field_simp [hq_pos.ne', hγ.ne', hδ.ne']
      rwa [heq]
    have hamm := tensorSketch_approx_matmul_gen hind_modes hind_HS hH hS Q Q hε' hδ hm_amm
    refine hamm.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
    simp only [Set.mem_ofPred] at hω ⊢
    have hQ_gram : Qᵀ * Q = 1 := Matrix.isOrthonormalCols_iff.mp hQ
    have hQ_norm_sq : ‖Q‖ ^ 2 = (q : ℝ) := by
      rw [frobenius_norm_sq_of_isOrthonormalCols hQ, Fintype.card_fin]
    have hmat_eq : Qᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
        uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q - Qᵀ * Q =
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q)ᵀ *
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q) - 1 := by
      rw [hQ_gram, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    have hrhs_eq : ε' ^ 2 * ‖Q‖ ^ 2 * ‖Q‖ ^ 2 = γ ^ 2 := by
      rw [hQ_norm_sq]; dsimp only [ε']; field_simp [hq_pos.ne']
    rw [hmat_eq, hrhs_eq] at hω
    have hnorm_le :
        ‖(uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q)ᵀ *
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q) - 1‖ ≤ γ :=
      (sq_le_sq₀ (norm_nonneg _) hγ.le).mp hω
    exact singularValue_sq_bounds_of_gram_sub_one_le hnorm_le

/-- General-width basis-free singular-value bound (used by Theorem B.1): for any full-column-rank
`P : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ`, there exists an orthonormal basis `Q_P` of `range P`
whose TensorSketch singular values satisfy `1 - γ ≤ σ_i^2 ≤ 1 + γ` with probability `≥ 1 - δ`. -/
theorem tensorSketch_singularValue_bounds_gen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s q m : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ} (hP : Function.Injective P.mulVec)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hm : (q : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (γ ^ 2 * δ) ≤ (m : ℝ)) :
    ∃ Q_P : Matrix (Fin (s ^ (N - 1))) (Fin q) ℝ,
      Q_P.IsOrthonormalCols ∧
      LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin ∧
      1 - δ ≤ μ.real {ω | ∀ i : Fin q,
        1 - γ ≤
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q_P).singularValue i ^ 2 ∧
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q_P).singularValue i ^ 2 ≤
          1 + γ} := by
  have hinj : Function.Injective P.toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2 (hP (congrArg WithLp.ofLp hxy))
  obtain ⟨Q_P, hQ_conj, hrange⟩ := Matrix.exists_orthonormal_range_eq_of_injective hinj
  have hQ : Q_P.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rwa [show Q_Pᵀ = Q_Pᴴ by ext i j; simp])
  exact ⟨Q_P, hQ, hrange,
    tensorSketch_singularValue_bounds_of_isOrthonormalCols hind_modes hind_HS hH hS hQ hγ hδ hm⟩

/-- Lemma A.5 (``): for any full-column-rank
`P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ` and sketch size
`R ^ (2 * (N - 1)) * (2 + 3 ^ (N - 1)) / (γ ^ 2 * δ) ≤ m`, there exists an orthonormal basis `Q_P`
of `range P` such that all singular values of `Φ ω * Q_P` lie in `[1 - γ, 1 + γ]` squared with
probability at least `1 - δ`. -/
theorem tensorSketch_singularValue_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (hm : (R : ℝ) ^ (2 * (N - 1)) * (2 + 3 ^ (N - 1) : ℝ) / (γ ^ 2 * δ) ≤ (m : ℝ)) :
    ∃ Q_P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ,
      Q_P.IsOrthonormalCols ∧
      LinearMap.range P.toEuclideanLin = LinearMap.range Q_P.toEuclideanLin ∧
      1 - δ ≤ μ.real {ω | ∀ i : Fin (R ^ (N - 1)),
        1 - γ ≤
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q_P).singularValue i ^ 2 ∧
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * Q_P).singularValue i ^ 2 ≤
          1 + γ} := by
  have hm' : ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (γ ^ 2 * δ) ≤ (m : ℝ) := by
    have hpow : ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 = (R : ℝ) ^ (2 * (N - 1)) := by
      push_cast; rw [← pow_mul, mul_comm]
    rwa [hpow]
  exact tensorSketch_singularValue_bounds_gen hind_modes hind_HS hH hS hP hγ hδ hm'

/-! ### 4. `(1/2, δ, ε)`-Accurate TensorSketch Matrix (``) -/

/-- Lemma A.6 (``): for any full-column-rank
`P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ`, `0 < ε`, `0 < δ`, and
`8 * (2 + 3 ^ (N - 1)) * R ^ (N - 1) / δ * (R ^ (N - 1) + 1 / ε ^ 2) ≤ m`, the order-`(N - 1)`
TensorSketch matrix is a `(1 / 2, δ, ε)`-accurate sketching matrix for `P`. -/
theorem isAccurateSketchingMatrix_tensorSketch {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 8 * (2 + 3 ^ (N - 1) : ℝ) * ((R ^ (N - 1) : ℕ) : ℝ) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) ≤ (m : ℝ)) :
    IsAccurateSketchingMatrix μ
      (fun ω ↦ uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω)) P (1 / 2) δ ε := by
  have hinj : Function.Injective P.toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2 (hP (congrArg WithLp.ofLp hxy))
  obtain ⟨Q_P, hQ_conj, hrange⟩ := Matrix.exists_orthonormal_range_eq_of_injective hinj
  have hQ : Q_P.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rwa [show Q_Pᵀ = Q_Pᴴ by ext i j; simp])
  rw [isAccurateSketchingMatrix_iff_of_orthonormal_basis hQ hrange]
  refine ⟨measurable_uniformTensorSketchMatrix (fun k i ↦ (hH k).measurable i)
    (fun k i ↦ (hS k).measurable i), ?_, ?_⟩
  · have hm_sv : ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) /
        ((1 / 2 : ℝ) ^ 2 * (δ / 2)) ≤ (m : ℝ) := by
      let D : ℝ := ((R ^ (N - 1) : ℕ) : ℝ)
      have hD_nn : 0 ≤ D := Nat.cast_nonneg _
      have heq : D ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (δ / 2)) =
          8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * D := by ring
      have hle : 8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * D ≤
          8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (D + 1 / ε ^ 2) := by
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      exact (heq.trans_le hle).trans hm
    exact tensorSketch_singularValue_bounds_of_isOrthonormalCols
      hind_modes hind_HS hH hS hQ (by norm_num) (half_pos hδ) hm_sv
  · intro n B
    by_cases hD0 : R ^ (N - 1) = 0
    · have huniv : {ω : Ω | ‖Q_Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω)
          (fun k ↦ S k ω))ᵀ * uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B -
          Q_Pᵀ * B‖ ^ 2 ≤ ε ^ 2 * ‖B‖ ^ 2} = Set.univ := by
        refine Set.eq_univ_of_forall fun ω ↦ ?_
        have hzero : Q_Pᵀ * (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω))ᵀ *
            uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B - Q_Pᵀ * B = 0 := by
          ext i j; exact Fin.elim0 (Fin.cast hD0 i)
        simp only [Set.mem_ofPred]
        rw [hzero, norm_zero, zero_pow two_ne_zero]; positivity
      rw [huniv, probReal_univ]; linarith
    · let D : ℝ := ((R ^ (N - 1) : ℕ) : ℝ)
      have hD_pos : 0 < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD0)
      let ε' : ℝ := ε / Real.sqrt D
      have hε' : 0 < ε' := div_pos hε (Real.sqrt_pos.mpr hD_pos)
      have hε'_sq : ε' ^ 2 = ε ^ 2 / D := by
        dsimp only [ε']; rw [div_pow, Real.sq_sqrt hD_pos.le]
      have hm_amm : (2 + 3 ^ (N - 1) : ℝ) / (ε' ^ 2 * (δ / 2)) ≤ (m : ℝ) := by
        have heq : (2 + 3 ^ (N - 1) : ℝ) / (ε' ^ 2 * (δ / 2)) =
            2 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2) := by
          rw [hε'_sq]; field_simp [hD_pos.ne', hε.ne', hδ.ne']
        have hle1 : 2 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2) ≤
            8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2) := by
          have hc : 0 ≤ (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2) := by positivity
          calc 2 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2)
              = 2 * ((2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2)) := by ring
            _ ≤ 8 * ((2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2)) := by linarith
            _ = 8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2) := by ring
        have hle2 : 8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (1 / ε ^ 2) ≤
            8 * (2 + 3 ^ (N - 1) : ℝ) * D / δ * (D + 1 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD_pos.le) (by positivity)
        exact ((heq.trans_le hle1).trans hle2).trans hm
      have hamm := tensorSketch_approx_matmul_gen hind_modes hind_HS hH hS Q_P B
        hε' (half_pos hδ) hm_amm
      have hrhs : ε' ^ 2 * ‖Q_P‖ ^ 2 * ‖B‖ ^ 2 = ε ^ 2 * ‖B‖ ^ 2 := by
        rw [hε'_sq, frobenius_norm_sq_of_isOrthonormalCols hQ, Fintype.card_fin,
          div_mul_cancel₀ _ hD_pos.ne']
      simpa only [hrhs] using hamm

/-- Scaled `O(R^{N-1} · 3^{N-1} / δ · (R^{N-1} + 1 / ε^2))` form of Lemma A.6: replacing
`8 * (2 + 3 ^ (N - 1))` by `24 * 3 ^ (N - 1)`. -/
theorem isAccurateSketchingMatrix_tensorSketch_scaled {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N s R m : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) ≤ (m : ℝ)) :
    IsAccurateSketchingMatrix μ
      (fun ω ↦ uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω)) P (1 / 2) δ ε := by
  have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have h2 : 8 * (2 + 3 ^ (N - 1) : ℝ) * ((R ^ (N - 1) : ℕ) : ℝ) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) ≤
      24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
        (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) := by
    have hcoeff : 8 * (2 + (3 : ℝ) ^ (N - 1)) ≤ 24 * (3 : ℝ) ^ (N - 1) := by linarith
    have hfac : 0 ≤ ((R ^ (N - 1) : ℕ) : ℝ) / δ * (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) := by
      positivity
    calc 8 * (2 + (3 : ℝ) ^ (N - 1)) * ((R ^ (N - 1) : ℕ) : ℝ) / δ *
          (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2)
        = (8 * (2 + (3 : ℝ) ^ (N - 1))) *
            (((R ^ (N - 1) : ℕ) : ℝ) / δ * (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2)) := by ring
      _ ≤ (24 * (3 : ℝ) ^ (N - 1)) *
            (((R ^ (N - 1) : ℕ) : ℝ) / δ * (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_right hcoeff hfac
      _ = _ := by ring
  exact isAccurateSketchingMatrix_tensorSketch hind_modes hind_HS hH hS hP hε hδ (h2.trans hm)

/-! ### 5. Unconstrained and Rank-Constrained TensorSketch Least Squares
(``, ``) -/

/-- Theorem A.7 (``): for full-column-rank
`P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ`, `0 < ε`, `0 < δ`, optimal unconstrained
least-squares solution `X_opt`, and sketch size
`24 * R ^ (N - 1) * 3 ^ (N - 1) / δ * (R ^ (N - 1) + 1 / ε) ≤ m`, every sketched least-squares
minimizer `X_tilde` satisfies `‖P * X_tilde - B‖_F^2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖_F^2`
with probability at least `1 - δ`. -/
theorem tensorSketch_unconstrained_ls {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m n : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {X_opt : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ} (hX_opt : P.IsMatrixLeastSquaresSol B X_opt)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm : 24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ∀ X_tilde : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P).IsMatrixLeastSquaresSol
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B) X_tilde →
          ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖ ^ 2} := by
  have hm_sqrt : 24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / (Real.sqrt ε) ^ 2) ≤ (m : ℝ) := by
    rwa [Real.sq_sqrt hε.le]
  have hacc := isAccurateSketchingMatrix_tensorSketch_scaled hind_modes hind_HS hH hS hP
    (Real.sqrt_pos.mpr hε) hδ hm_sqrt
  simpa only [Real.sq_sqrt hε.le] using
    unconstrained_ls_residual_of_accurateSketch hP B hacc hX_opt

/-- General-rank TensorSketch rank-constrained least-squares theorem on an orthonormal-column
Kronecker chain `P = uniformKronChainMatrix A`. -/
theorem tensorSketch_rank_constrained_ls_general {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m n r : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {A : Fin (N - 1) → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {X_r : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ}
    (hX_r : IsRankConstrainedLSSol (uniformKronChainMatrix A) B r X_r)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hm : 24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ∀ X_tilde_opt X_tilde_r : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) *
            uniformKronChainMatrix A).IsMatrixLeastSquaresSol
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B) X_tilde_opt →
        IsBestRankApprox X_tilde_opt X_tilde_r r →
          ‖uniformKronChainMatrix A * X_tilde_r - B‖ ^ 2 ≤
            (1 + 24 * ε) * ‖uniformKronChainMatrix A * X_r - B‖ ^ 2} := by
  have hP_orth : (uniformKronChainMatrix A).IsOrthonormalCols :=
    isOrthonormalCols_uniformKronChainMatrix hA
  have hP_inj : Function.Injective (uniformKronChainMatrix A).mulVec :=
    mulVec_injective_of_isOrthonormalCols hP_orth
  have hacc := isAccurateSketchingMatrix_tensorSketch_scaled hind_modes hind_HS hH hS hP_inj
    hε0 hδ hm
  exact rank_constrained_ls_of_accurateSketch hP_orth B r hε0.le hε1 hacc hX_r

/-- Theorem 4.1 (``): rank-`R` HOOI specialization of
`tensorSketch_rank_constrained_ls_general` for an order-`N` Kronecker chain
`P = uniformKronChainMatrix A` of column-orthonormal factors `A^{(k)} ∈ ℝ^{s × R}`. -/
theorem tensorSketch_rank_constrained_ls {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m n : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {A : Fin (N - 1) → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {X_R : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ}
    (hX_R : IsRankConstrainedLSSol (uniformKronChainMatrix A) B R X_R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hm : 24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ∀ X_tilde_opt X_tilde_R : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) *
            uniformKronChainMatrix A).IsMatrixLeastSquaresSol
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B) X_tilde_opt →
        IsBestRankApprox X_tilde_opt X_tilde_R R →
          ‖uniformKronChainMatrix A * X_tilde_R - B‖ ^ 2 ≤
            (1 + 24 * ε) * ‖uniformKronChainMatrix A * X_R - B‖ ^ 2} :=
  tensorSketch_rank_constrained_ls_general hind_modes hind_HS hH hS hA B hX_R hε0 hε1 hδ hm

/-- Concrete `pinv` + `truncatedSVD` realization of Theorem 4.1 (``):
with probability at least `1 - δ`, the truncated-SVD estimator
`((Φ ω * P).pinv * (Φ ω * B)).truncatedSVD R` achieves `(1 + 24 * ε)` relative squared residual. -/
theorem tensorSketch_rank_constrained_ls_truncatedSVD {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N s R m n : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {A : Fin (N - 1) → Matrix (Fin s) (Fin R) ℝ} (hA : ∀ k, (A k).IsOrthonormalCols)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    {X_R : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ}
    (hX_R : IsRankConstrainedLSSol (uniformKronChainMatrix A) B R X_R)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hm : 24 * ((R ^ (N - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (N - 1) / δ *
      (((R ^ (N - 1) : ℕ) : ℝ) + 1 / ε ^ 2) ≤ (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ‖uniformKronChainMatrix A *
        (((uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) *
            uniformKronChainMatrix A).pinv *
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B)).truncatedSVD R) -
          B‖ ^ 2 ≤
        (1 + 24 * ε) * ‖uniformKronChainMatrix A * X_R - B‖ ^ 2} := by
  have hP_orth : (uniformKronChainMatrix A).IsOrthonormalCols :=
    isOrthonormalCols_uniformKronChainMatrix hA
  have hP_inj : Function.Injective (uniformKronChainMatrix A).mulVec :=
    mulVec_injective_of_isOrthonormalCols hP_orth
  have hacc := isAccurateSketchingMatrix_tensorSketch_scaled hind_modes hind_HS hH hS hP_inj
    hε0 hδ hm
  exact rank_constrained_ls_truncatedSVD_of_accurateSketch hP_orth B R hε0.le hε1 hacc hX_R

/-! ### 6. TensorSketch for General Constrained Least Squares (``) -/

private theorem frobenius_norm_sq_eq_sum_col_norm_sq_real {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs, ← sq]

private theorem exists_colSpace_aug_orthonormal_basis {s q : ℕ}
    {P : Matrix (Fin s) (Fin q) ℝ} (hP : Function.Injective P.mulVec)
    (b : EuclideanSpace ℝ (Fin s)) :
    ∃ (q' : ℕ) (Q : Matrix (Fin s) (Fin q') ℝ),
      q' ≤ q + 1 ∧ Q.IsOrthonormalCols ∧
      LinearMap.range P.toEuclideanLin ≤ LinearMap.range Q.toEuclideanLin ∧
      b ∈ LinearMap.range Q.toEuclideanLin := by
  have hinj : Function.Injective P.toEuclideanLin :=
    fun x y hxy ↦ WithLp.ofLp_injective 2 (hP (congrArg WithLp.ofLp hxy))
  obtain ⟨Q_P, hQ_conj, hrangeP⟩ := Matrix.exists_orthonormal_range_eq_of_injective hinj
  have hQ_unit : Q_P.IsUnitaryCols := Matrix.isUnitaryCols_iff.mpr hQ_conj
  have hQ_orth : Q_P.IsOrthonormalCols :=
    Matrix.isOrthonormalCols_iff.mpr (by rwa [show Q_Pᵀ = Q_Pᴴ by ext i j; simp])
  rcases Matrix.exists_isUnitaryCols_extension hQ_unit b with hb | ⟨Q_tilde, hQt_unit, hsub, hb⟩
  · exact ⟨q, Q_P, Nat.le_succ q, hQ_orth, hrangeP.le, hrangeP ▸ hb⟩
  · let e1 : Fin 1 ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
    let e : Fin (q + 1) ≃ Fin q ⊕ Unit :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) e1)
    let Q : Matrix (Fin s) (Fin (q + 1)) ℝ := Q_tilde.submatrix id e
    have hQ_orth' : Q.IsOrthonormalCols := by
      have hQt_orth : Q_tilde.IsOrthonormalCols :=
        Matrix.isOrthonormalCols_iff.mpr
          (by rw [show Q_tildeᵀ = Q_tildeᴴ by ext i j; simp]
              exact Matrix.isUnitaryCols_iff.mp hQt_unit)
      rw [Matrix.isOrthonormalCols_iff, show Q = Q_tilde.submatrix id e from rfl,
        Matrix.transpose_submatrix, show (id : Fin s → Fin s) = ⇑(Equiv.refl (Fin s)) from rfl,
        Matrix.submatrix_mul_equiv, Matrix.isOrthonormalCols_iff.mp hQt_orth,
        Matrix.submatrix_one_equiv]
    have hrange_eq : LinearMap.range Q_tilde.toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        refine ⟨WithLp.toLp 2 (fun i ↦ x.ofLp (e i)), WithLp.ofLp_injective 2 ?_⟩
        change Q *ᵥ (fun i ↦ x.ofLp (e i)) = Q_tilde *ᵥ x.ofLp
        ext r; simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact e.sum_comp (fun y ↦ Q_tilde r y * x.ofLp y)
      · rintro _ ⟨y, rfl⟩
        refine ⟨WithLp.toLp 2 (fun j ↦ y.ofLp (e.symm j)), WithLp.ofLp_injective 2 ?_⟩
        change Q_tilde *ᵥ (fun j ↦ y.ofLp (e.symm j)) = Q *ᵥ y.ofLp
        ext r; simp only [Q, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact (e.sum_comp (fun j ↦ Q_tilde r j * y.ofLp (e.symm j))).symm.trans
          (Finset.sum_congr rfl fun i _ ↦ by simp)
    exact ⟨q + 1, Q, le_rfl, hQ_orth', (hrangeP ▸ hsub).trans hrange_eq.le, hrange_eq ▸ hb⟩

private theorem measurableSet_isSubspaceEmbedding_fin {Ω : Type*} [MeasurableSpace Ω] {m s q : ℕ}
    {S : Ω → Matrix (Fin m) (Fin s) ℝ} (hS : Measurable S)
    {Q : Matrix (Fin s) (Fin q) ℝ} (hQ : Q.IsOrthonormalCols) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    MeasurableSet {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ} := by
  let castRat : (Fin q → ℚ) → EuclideanSpace ℝ (Fin q) :=
    fun v ↦ WithLp.toLp 2 (fun j ↦ (v j : ℝ))
  have hdense : DenseRange castRat := by
    rw [Metric.denseRange_iff]
    intro x δ hδ
    have hc : 0 < δ / ((q : ℝ) + 1) := div_pos hδ (by positivity)
    choose v hv1 hv2 using fun j : Fin q ↦ exists_rat_btwn (sub_lt_self (x.ofLp j) hc)
    refine ⟨v, ?_⟩; rw [dist_eq_norm]
    have hsq : ‖x - castRat v‖ ^ 2 ≤ (q : ℝ) * (δ / ((q : ℝ) + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin q, ‖x.ofLp j - (v j : ℝ)‖ ^ 2
          ≤ ∑ _ : Fin q, (δ / ((q : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hv2 j], by linarith [hv1 j]⟩) 2
        _ = (q : ℝ) * (δ / ((q : ℝ) + 1)) ^ 2 := by simp
    have hlt : (q : ℝ) * (δ / ((q : ℝ) + 1)) ^ 2 < δ ^ 2 := by
      have hpos : 0 < ((q : ℝ) + 1) ^ 2 := by positivity
      have hqlt : (q : ℝ) < ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      rw [div_pow, mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [sq_pos_of_pos hδ]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (hsq.trans_lt hlt)
  have heq : {ω | (S ω).IsSubspaceEmbedding (LinearMap.range Q.toEuclideanLin) γ} =
      ⋂ v : Fin q → ℚ,
        {ω | (1 - γ) * ‖castRat v‖ ^ 2 ≤ ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2} ∩
        {ω | ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2 ≤ (1 + γ) * ‖castRat v‖ ^ 2} := by
    ext ω; simp only [Set.mem_ofPred, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro hemb v
      have hmul : (S ω).toEuclideanLin (Q.toEuclideanLin (castRat v)) =
          (S ω * Q).toEuclideanLin (castRat v) :=
        WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
      have hb := hemb.2.2 (Q.toEuclideanLin (castRat v)) ⟨castRat v, rfl⟩
      rwa [hQ.norm_toEuclideanLin, hmul] at hb
    · intro hv
      refine ⟨hγ0, hγ1, ?_⟩; rintro _ ⟨x, rfl⟩
      have hmul : (S ω).toEuclideanLin (Q.toEuclideanLin x) = (S ω * Q).toEuclideanLin x :=
        WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])
      rw [hQ.norm_toEuclideanLin, hmul]
      let L := (S ω * Q).toEuclideanLin.toContinuousLinearMap
      have hcl₁ : IsClosed {z : EuclideanSpace ℝ (Fin q) | (1 - γ) * ‖z‖ ^ 2 ≤ ‖L z‖ ^ 2} :=
        isClosed_le (continuous_const.mul (continuous_norm.pow 2))
          ((continuous_norm.comp L.continuous).pow 2)
      have hcl₂ : IsClosed {z : EuclideanSpace ℝ (Fin q) | ‖L z‖ ^ 2 ≤ (1 + γ) * ‖z‖ ^ 2} :=
        isClosed_le ((continuous_norm.comp L.continuous).pow 2)
          (continuous_const.mul (continuous_norm.pow 2))
      exact ⟨hcl₁.closure_subset_iff.mpr (by rintro _ ⟨v, rfl⟩; exact (hv v).1) (hdense x),
        hcl₂.closure_subset_iff.mpr (by rintro _ ⟨v, rfl⟩; exact (hv v).2) (hdense x)⟩
  rw [heq]; refine MeasurableSet.iInter fun v ↦ ?_
  have hS_entry : ∀ a b, Measurable fun ω ↦ S ω a b := Matrix.measurable_iff.mp hS
  have hfn : Measurable fun ω ↦ ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2 := by
    have hexpr : (fun ω ↦ ‖(S ω * Q).toEuclideanLin (castRat v)‖ ^ 2) =
        fun ω ↦ ∑ a : Fin m, (∑ j : Fin q, (∑ b : Fin s, S ω a b * Q b j) * (v j : ℝ)) ^ 2 := by
      ext ω; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]; congr 1
    rw [hexpr]
    refine Finset.measurable_sum _ fun a _ ↦ (Finset.measurable_sum _ fun j _ ↦ ?_).pow_const 2
    exact (Finset.measurable_sum _ fun b _ ↦ (hS_entry a b).mul measurable_const).mul
      measurable_const
  exact (measurableSet_le measurable_const hfn).inter (measurableSet_le hfn measurable_const)

/-- Theorem B.1 (``): TensorSketch for general constrained linear least
squares. Given full-column-rank `P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ`, right-hand
side `B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ`, arbitrary feasible set `C_feas`, feasible point
`X_opt ∈ C_feas` (in particular any constrained minimizer), `0 < ε ≤ 1 / 2`, `0 < δ`, and
`n * (R ^ (N - 1) + 1) ^ 2 * (2 + 3 ^ (N - 1)) / (ε ^ 2 * δ) ≤ m`, every sketched constrained
minimizer `X_tilde ∈ C_feas` satisfies
`‖P * X_tilde - B‖_F^2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖_F^2` with probability at least `1 - δ`.
-/
theorem tensorSketch_general_constrained_ls {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m n : ℕ} [NeZero m]
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    (C_feas : Set (Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ))
    {X_opt : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ} (hX_opt_mem : X_opt ∈ C_feas)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hm : (n : ℝ) * (((R ^ (N - 1) : ℕ) : ℝ) + 1) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * δ) ≤
      (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ∀ X_tilde ∈ C_feas,
        (∀ X ∈ C_feas,
          ‖uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P * X_tilde -
            uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B‖ ≤
          ‖uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P * X -
            uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B‖) →
        ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖ ^ 2} := by
  let Φ : Ω → Matrix (Fin m) (Fin (s ^ (N - 1))) ℝ :=
    fun ω ↦ uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω)
  by_cases hn0 : n = 0
  · subst hn0
    have huniv : {ω : Ω | ∀ X_tilde ∈ C_feas,
        (∀ X ∈ C_feas, ‖Φ ω * P * X_tilde - Φ ω * B‖ ≤ ‖Φ ω * P * X - Φ ω * B‖) →
          ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖ ^ 2} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω X_tilde _ _ ↦ ?_
      have h0 : P * X_tilde - B = 0 := Subsingleton.elim _ _
      have h1 : P * X_opt - B = 0 := Subsingleton.elim _ _
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, mul_zero]
    rw [huniv, probReal_univ]; linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hε_lt1 : ε < 1 := by linarith
    choose q' Q hq'_le hQ hsub hmem using fun j : Fin n ↦
      exists_colSpace_aug_orthonormal_basis hP (WithLp.toLp 2 (B.col j))
    let E : Fin n → Set Ω :=
      fun j ↦ {ω | (Φ ω).IsSubspaceEmbedding (LinearMap.range (Q j).toEuclideanLin) ε}
    have hΦ_meas : Measurable Φ :=
      measurable_uniformTensorSketchMatrix (fun k i ↦ (hH k).measurable i)
        (fun k i ↦ (hS k).measurable i)
    have hE_meas : ∀ j : Fin n, MeasurableSet (E j) :=
      fun j ↦ measurableSet_isSubspaceEmbedding_fin hΦ_meas (hQ j) hε0.le hε_lt1
    have hE_prob : ∀ j : Fin n, 1 - δ / (n : ℝ) ≤ μ.real (E j) := fun j ↦ by
      have hm_j : (q' j : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * (δ / (n : ℝ))) ≤ (m : ℝ) := by
        have hq_cast : (q' j : ℝ) ≤ ((R ^ (N - 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hq'_le j
        have heq : (q' j : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * (δ / (n : ℝ))) =
            (n : ℝ) * (q' j : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * δ) := by
          field_simp [hn_pos.ne', hε0.ne', hδ.ne']
        have hle : (n : ℝ) * (q' j : ℝ) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * δ) ≤
            (n : ℝ) * (((R ^ (N - 1) : ℕ) : ℝ) + 1) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) /
              (ε ^ 2 * δ) := by
          gcongr
        exact (heq.trans_le hle).trans hm
      have hsv := tensorSketch_singularValue_bounds_of_isOrthonormalCols hind_modes hind_HS hH hS
        (hQ j) hε0 (div_pos hδ hn_pos) hm_j
      refine hsv.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _))
      exact isSubspaceEmbedding_of_singularValue_sq_bounds (hQ j) hε0.le hε_lt1 hω
    have hE_compl : ∀ j : Fin n, μ.real (E j)ᶜ ≤ δ / (n : ℝ) := fun j ↦ by
      have hadd := measureReal_compl (hE_meas j) (μ := μ)
      rw [probReal_univ] at hadd; linarith [hE_prob j]
    let E_all : Set Ω := ⋂ j : Fin n, E j
    have hE_all_meas : MeasurableSet E_all := MeasurableSet.iInter hE_meas
    have hcompl_all : μ.real E_allᶜ ≤ δ := by
      have hceq : E_allᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin n)), (E j)ᶜ := by
        ext ω; simp [E_all]
      rw [hceq]
      calc μ.real (⋃ j ∈ (Finset.univ : Finset (Fin n)), (E j)ᶜ)
          ≤ ∑ j : Fin n, μ.real (E j)ᶜ :=
            measureReal_biUnion_finset_le Finset.univ (fun j ↦ (E j)ᶜ)
        _ ≤ ∑ _ : Fin n, δ / (n : ℝ) := Finset.sum_le_sum fun j _ ↦ hE_compl j
        _ = δ := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    have hprob_all : 1 - δ ≤ μ.real E_all := by
      have hadd := measureReal_compl hE_all_meas (μ := μ)
      rw [probReal_univ] at hadd; linarith
    refine hprob_all.trans (measureReal_mono (fun ω hω X_tilde hX_tilde_mem hX_tilde_opt ↦ ?_)
      (measure_ne_top μ _))
    simp only [E_all, Set.mem_iInter] at hω
    have hcol_bd : ∀ (X : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ) (j : Fin n),
        (1 - ε) * ‖WithLp.toLp 2 ((P * X - B).col j)‖ ^ 2 ≤
          ‖WithLp.toLp 2 ((Φ ω * P * X - Φ ω * B).col j)‖ ^ 2 ∧
        ‖WithLp.toLp 2 ((Φ ω * P * X - Φ ω * B).col j)‖ ^ 2 ≤
          (1 + ε) * ‖WithLp.toLp 2 ((P * X - B).col j)‖ ^ 2 := fun X j ↦ by
      let y : EuclideanSpace ℝ (Fin (s ^ (N - 1))) := WithLp.toLp 2 ((P * X - B).col j)
      have hy_eq : y = P.toEuclideanLin (WithLp.toLp 2 (X.col j)) - WithLp.toLp 2 (B.col j) := by
        ext i; simp [y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hy_mem : y ∈ LinearMap.range (Q j).toEuclideanLin := by
        rw [hy_eq]
        exact Submodule.sub_mem _ (hsub j ⟨WithLp.toLp 2 (X.col j), rfl⟩) (hmem j)
      have hΦy : (Φ ω).toEuclideanLin y = WithLp.toLp 2 ((Φ ω * P * X - Φ ω * B).col j) := by
        ext i
        have hmat_col : Φ ω * P * X - Φ ω * B = Φ ω * (P * X - B) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc]
        simp only [y, hmat_col, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, WithLp.ofLp_toLp, Matrix.col_apply, Matrix.mul_apply]
      have hemb := (hω j).2.2 y hy_mem
      simpa only [y, hΦy] using hemb
    have hfrob_bd : ∀ X : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ,
        (1 - ε) * ‖P * X - B‖ ^ 2 ≤ ‖Φ ω * P * X - Φ ω * B‖ ^ 2 ∧
        ‖Φ ω * P * X - Φ ω * B‖ ^ 2 ≤ (1 + ε) * ‖P * X - B‖ ^ 2 := fun X ↦ by
      rw [frobenius_norm_sq_eq_sum_col_norm_sq_real (P * X - B),
        frobenius_norm_sq_eq_sum_col_norm_sq_real (Φ ω * P * X - Φ ω * B),
        Finset.mul_sum, Finset.mul_sum]
      exact ⟨Finset.sum_le_sum fun j _ ↦ (hcol_bd X j).1,
        Finset.sum_le_sum fun j _ ↦ (hcol_bd X j).2⟩
    have hmin_sq : ‖Φ ω * P * X_tilde - Φ ω * B‖ ^ 2 ≤ ‖Φ ω * P * X_opt - Φ ω * B‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hX_tilde_opt X_opt hX_opt_mem) 2
    have hchain : (1 - ε) * ‖P * X_tilde - B‖ ^ 2 ≤ (1 + ε) * ‖P * X_opt - B‖ ^ 2 :=
      (hfrob_bd X_tilde).1.trans (hmin_sq.trans (hfrob_bd X_opt).2)
    have h1_sub_pos : 0 < 1 - ε := by linarith
    have hratio : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
      rw [div_le_iff₀ h1_sub_pos]
      nlinarith [sq_nonneg ε]
    have hdiv : ‖P * X_tilde - B‖ ^ 2 ≤ ((1 + ε) / (1 - ε)) * ‖P * X_opt - B‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1_sub_pos]; linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hratio (sq_nonneg _))

/-- Scaled `O(n R^{2(N-1)} · 3^{N-1} / (ε^2 δ))` form of Theorem B.1
(``) for `1 ≤ R`. -/
theorem tensorSketch_general_constrained_ls_scaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N s R m n : ℕ} [NeZero m] (hR : 1 ≤ R)
    {H : Fin (N - 1) → Ω → Fin s → Fin m} {S : Fin (N - 1) → Ω → Fin s → ℝ}
    (hind_modes : iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ)
    (hind_HS : ∀ k, IndepFun (H k) (S k) μ)
    (hH : ∀ k, Matrix.IsThreeWiseUniformHash μ (H k))
    (hS : ∀ k, Matrix.IsFourWiseRademacherSign μ (S k))
    {P : Matrix (Fin (s ^ (N - 1))) (Fin (R ^ (N - 1))) ℝ} (hP : Function.Injective P.mulVec)
    (B : Matrix (Fin (s ^ (N - 1))) (Fin n) ℝ)
    (C_feas : Set (Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ))
    {X_opt : Matrix (Fin (R ^ (N - 1))) (Fin n) ℝ} (hX_opt_mem : X_opt ∈ C_feas)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hm : 12 * (n : ℝ) * ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (N - 1) / (ε ^ 2 * δ) ≤
      (m : ℝ)) :
    1 - δ ≤ μ.real {ω |
      ∀ X_tilde ∈ C_feas,
        (∀ X ∈ C_feas,
          ‖uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P * X_tilde -
            uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B‖ ≤
          ‖uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P * X -
            uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B‖) →
        ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * ε) * ‖P * X_opt - B‖ ^ 2} := by
  have hD1 : (1 : ℝ) ≤ ((R ^ (N - 1) : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_pow (N - 1) R hR)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (N - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
  have hle : (n : ℝ) * (((R ^ (N - 1) : ℕ) : ℝ) + 1) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) / (ε ^ 2 * δ) ≤
      12 * (n : ℝ) * ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (N - 1) / (ε ^ 2 * δ) := by
    have hsq : (((R ^ (N - 1) : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have hpow : (2 + (3 : ℝ) ^ (N - 1)) ≤ 3 * (3 : ℝ) ^ (N - 1) := by linarith
    have hnum : (n : ℝ) * (((R ^ (N - 1) : ℕ) : ℝ) + 1) ^ 2 * (2 + 3 ^ (N - 1) : ℝ) ≤
        12 * (n : ℝ) * ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (N - 1) := by
      calc (n : ℝ) * (((R ^ (N - 1) : ℕ) : ℝ) + 1) ^ 2 * (2 + 3 ^ (N - 1) : ℝ)
          ≤ (n : ℝ) * (4 * ((R ^ (N - 1) : ℕ) : ℝ) ^ 2) * (3 * (3 : ℝ) ^ (N - 1)) := by
            gcongr
        _ = 12 * (n : ℝ) * ((R ^ (N - 1) : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (N - 1) := by ring
    exact div_le_div_of_nonneg_right hnum (by positivity)
  exact tensorSketch_general_constrained_ls hind_modes hind_HS hH hS hP B C_feas hX_opt_mem
    hε0 hε1 hδ (hle.trans hm)

/-! ### 7. Non-Vacuity Witnesses (`N = 3, s = 4, R = 2, n ∈ {2, 3}`) -/

/-- Concrete intended-domain witness
(`N = 3, s = 4, R = 2, n = 3, m = 13824, ε = 1 / 2, δ = 1 / 2`) jointly inhabiting all hypotheses
of `tensorSketch_rank_constrained_ls` via `Matrix.exists_tensorSketch_prob_space`, with rectangular
orthonormal-column Kronecker factors (`R = 2 < s = 4`), non-zero orthogonal residual
`0 < ‖P * (Pᵀ * B) - B‖_F`, active rank-`2` truncation error `0 < ‖X_R - Pᵀ * B‖_F`, and
strictly positive rank-constrained residual `0 < ‖P * X_R - B‖_F`. -/
theorem tensorSketch_rank_constrained_ls_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (H : Fin (3 - 1) → Ω → Fin 4 → Fin 13824) (S : Fin (3 - 1) → Ω → Fin 4 → ℝ)
      (A : Fin (3 - 1) → Matrix (Fin 4) (Fin 2) ℝ)
      (B : Matrix (Fin (4 ^ (3 - 1))) (Fin 3) ℝ)
      (X_R : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ),
      let P := uniformKronChainMatrix A
      IsProbabilityMeasure μ ∧ iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ ∧
      (∀ k, IndepFun (H k) (S k) μ) ∧ (∀ k, Matrix.IsThreeWiseUniformHash μ (H k)) ∧
      (∀ k, Matrix.IsFourWiseRademacherSign μ (S k)) ∧ (∀ k, (A k).IsOrthonormalCols) ∧
      IsRankConstrainedLSSol P B 2 X_R ∧ 0 < ‖P * (Pᵀ * B) - B‖ ∧
      0 < ‖X_R - Pᵀ * B‖ ∧ 0 < ‖P * X_R - B‖ ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        ∀ X_tilde_opt X_tilde_R : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ,
          (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) *
              P).IsMatrixLeastSquaresSol
            (uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B) X_tilde_opt →
          IsBestRankApprox X_tilde_opt X_tilde_R 2 →
            ‖P * X_tilde_R - B‖ ^ 2 ≤ (1 + 24 * (1 / 2 : ℝ)) * ‖P * X_R - B‖ ^ 2} := by
  obtain ⟨Ω, instM, μ, H, S, hprob, hind_modes, hind_HS, hH, hS⟩ :=
    Matrix.exists_tensorSketch_prob_space 2 13824 (fun _ : Fin 2 ↦ Fin 4)
  let A : Fin (3 - 1) → Matrix (Fin 4) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hA : ∀ k, (A k).IsOrthonormalCols := fun _ ↦ by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  let P := uniformKronChainMatrix A
  have hP : P.IsOrthonormalCols := isOrthonormalCols_uniformKronChainMatrix hA
  let c_act : Fin 3 → Fin (2 ^ (3 - 1)) := fun k ↦ ⟨k.1, by omega⟩
  have hc_inj : Function.Injective c_act :=
    fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (2 ^ (3 - 1)) ↦ x.1) h)
  let i_act : Fin 3 → Fin (4 ^ (3 - 1)) := fun k ↦
    Fin.cast (by simp)
      (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) fun d ↦
        ⟨((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
            (Fin.cast (by simp) (c_act k)) d).1,
          by
            have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
              (Fin.cast (by simp) (c_act k)) d).2
            omega⟩)
  let i_inact : Fin (4 ^ (3 - 1)) :=
    Fin.cast (by simp) (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) (fun _ ↦ ⟨2, by decide⟩))
  let B : Matrix (Fin (4 ^ (3 - 1))) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      (if i = i_act 0 ∧ j = 0 then 3 else 0) +
      (if i = i_act 1 ∧ j = 1 then 2 else 0) +
      (if i = i_act 2 ∧ j = 2 then 1 else 0) +
      (if i = i_inact ∧ j = 0 then 1 else 0)
  let X_R : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ := (Pᵀ * B).truncatedSVD 2
  have hX_R : IsRankConstrainedLSSol P B 2 X_R := isRankConstrainedLSSol_truncatedSVD hP B 2
  have hP_inact : ∀ c : Fin (2 ^ (3 - 1)), P i_inact c = 0 := fun c ↦ by
    dsimp only [P, i_inact]; rw [uniformKronChainMatrix_apply]
    have hcast : Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) (fun _ ↦ ⟨2, by decide⟩)) :
        Fin (4 ^ (3 - 1))) =
        Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) (fun _ ↦ ⟨2, by decide⟩) := by ext; simp
    rw [hcast, Equiv.symm_apply_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (3 - 1))) ?_
    have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm (Fin.cast (by simp) c) 0).2
    simp [A]; omega
  have hP_act : ∀ (k : Fin 3) (c : Fin (2 ^ (3 - 1))),
      P (i_act k) c = if c = c_act k then 1 else 0 := fun k c ↦ by
    dsimp only [P, i_act]; rw [uniformKronChainMatrix_apply]
    have hcast : Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) fun d ↦
          ⟨((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
              (Fin.cast (by simp) (c_act k)) d).1,
            by
              have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
                (Fin.cast (by simp) (c_act k)) d).2
              omega⟩) :
        Fin (4 ^ (3 - 1))) =
        Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) fun d ↦
          ⟨((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
              (Fin.cast (by simp) (c_act k)) d).1,
            by
              have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
                (Fin.cast (by simp) (c_act k)) d).2
              omega⟩ := by ext; simp
    rw [hcast, Equiv.symm_apply_apply]
    split_ifs with hc
    · subst hc
      exact Finset.prod_eq_one fun _ _ ↦ by simp [A]
    · have hne : (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
          (Fin.cast (by simp) (c_act k)) ≠
          (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm
          (Fin.cast (by simp) c) := fun h ↦
        hc (Fin.ext (by
          have h' := (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm.injective h
          simpa using congrArg Fin.val h'.symm))
      obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
      refine Finset.prod_eq_zero (Finset.mem_univ d) ?_
      simp [A, Fin.val_ne_of_ne hd]
  have hi_ne : ∀ k : Fin 3, i_inact ≠ i_act k := fun k h ↦ by
    have h1 := hP_act k (c_act k)
    simp [← h, hP_inact] at h1
  have hpos_res : ∀ Y : Matrix (Fin (2 ^ (3 - 1))) (Fin 3) ℝ, 0 < ‖P * Y - B‖ := fun Y ↦ by
    rw [norm_pos_iff]; intro h0
    have hentry := congrArg (fun M : Matrix (Fin (4 ^ (3 - 1))) (Fin 3) ℝ ↦ M i_inact 0) h0
    simp only [Matrix.sub_apply, Matrix.mul_apply, hP_inact, zero_mul, Finset.sum_const_zero,
      B, Matrix.of_apply, hi_ne 0, hi_ne 1, hi_ne 2, false_and, ↓reduceIte, and_self,
      zero_add, zero_sub, Matrix.zero_apply] at hentry
    norm_num at hentry
  have hB_perp_pos : 0 < ‖P * (Pᵀ * B) - B‖ := hpos_res (Pᵀ * B)
  have hres_pos : 0 < ‖P * X_R - B‖ := hpos_res X_R
  have htrunc_pos : 0 < ‖X_R - Pᵀ * B‖ := by
    rw [norm_pos_iff, sub_ne_zero]; intro heq
    let K : Matrix (Fin 3) (Fin (2 ^ (3 - 1))) ℝ :=
      Matrix.of fun r c ↦ if c = c_act r then 1 else 0
    have hKPB : K * (Pᵀ * B) = Matrix.diagonal ![3, 2, 1] := by
      ext r j
      have hrow : (K * (Pᵀ * B)) r j = (Pᵀ * B) (c_act r) j := by
        simp [K, Matrix.mul_apply]
      rw [hrow, Matrix.mul_apply]
      have hsum : ∑ i : Fin (4 ^ (3 - 1)), Pᵀ (c_act r) i * B i j =
          (if r = 0 ∧ j = 0 then (3 : ℝ) else 0) +
          (if r = 1 ∧ j = 1 then (2 : ℝ) else 0) +
          (if r = 2 ∧ j = 2 then (1 : ℝ) else 0) := by
        simp only [Matrix.transpose_apply, B, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
          mul_ite, mul_zero]
        have hterm : ∀ (k : Fin 3) (j₀ : Fin 3) (v : ℝ),
            (∑ i : Fin (4 ^ (3 - 1)),
              if i = i_act k ∧ j = j₀ then P i (c_act r) * v else 0) =
              if r = k ∧ j = j₀ then v else 0 := fun k j₀ v ↦ by
          by_cases hj : j = j₀
          · simp [hj, hP_act, hc_inj.eq_iff]
          · simp [hj]
        have hinact :
            (∑ i : Fin (4 ^ (3 - 1)),
              if i = i_inact ∧ j = 0 then P i (c_act r) * (1 : ℝ) else 0) = 0 := by
          by_cases hj : j = 0 <;> simp [hj, hP_inact]
        rw [hterm 0 0 3, hterm 1 1 2, hterm 2 2 1, hinact, add_zero]
      rw [hsum]
      fin_cases r <;> fin_cases j <;> simp [Matrix.diagonal]
    have hdet : (K * (Pᵀ * B)).det ≠ 0 := by
      rw [hKPB, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
    have hu : IsUnit (K * (Pᵀ * B)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hrank3 : (K * (Pᵀ * B)).rank = 3 := by
      simpa using Matrix.rank_of_isUnit (K * (Pᵀ * B)) hu
    have hle : 3 ≤ (Pᵀ * B).rank := hrank3.symm.le.trans (Matrix.rank_mul_le_right K (Pᵀ * B))
    have hrank2 : X_R.rank ≤ 2 := (Pᵀ * B).rank_truncatedSVD_le 2
    rw [heq] at hrank2; omega
  have hm_bd : 24 * ((2 ^ (3 - 1) : ℕ) : ℝ) * (3 : ℝ) ^ (3 - 1) / (1 / 2 : ℝ) *
      (((2 ^ (3 - 1) : ℕ) : ℝ) + 1 / (1 / 2 : ℝ) ^ 2) ≤ (13824 : ℕ) := by norm_num
  exact ⟨Ω, instM, μ, H, S, A, B, X_R, hprob, hind_modes, hind_HS, hH, hS, hA, hX_R,
    hB_perp_pos, htrunc_pos, hres_pos,
    tensorSketch_rank_constrained_ls hind_modes hind_HS hH hS hA B hX_R (by norm_num) (by norm_num)
      (by norm_num) hm_bd⟩

/-- Concrete intended-domain witness
(`N = 3, s = 4, R = 2, n = 2, m = 27648, ε = 1 / 2, δ = 1 / 2`)
jointly inhabiting `tensorSketch_general_constrained_ls_scaled` on an affine feasible set `C_feas`
with a true constrained minimizer `X_opt ∈ C_feas` and strictly positive residual
`0 < ‖P * X_opt - B‖_F`. -/
theorem tensorSketch_general_constrained_ls_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (H : Fin (3 - 1) → Ω → Fin 4 → Fin 27648) (S : Fin (3 - 1) → Ω → Fin 4 → ℝ)
      (P : Matrix (Fin (4 ^ (3 - 1))) (Fin (2 ^ (3 - 1))) ℝ)
      (B : Matrix (Fin (4 ^ (3 - 1))) (Fin 2) ℝ)
      (C_feas : Set (Matrix (Fin (2 ^ (3 - 1))) (Fin 2) ℝ))
      (X_opt : Matrix (Fin (2 ^ (3 - 1))) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun (fun k ω ↦ (H k ω, S k ω)) μ ∧
      (∀ k, IndepFun (H k) (S k) μ) ∧ (∀ k, Matrix.IsThreeWiseUniformHash μ (H k)) ∧
      (∀ k, Matrix.IsFourWiseRademacherSign μ (S k)) ∧ Function.Injective P.mulVec ∧
      X_opt ∈ C_feas ∧ (∀ X ∈ C_feas, ‖P * X_opt - B‖ ≤ ‖P * X - B‖) ∧ 0 < ‖P * X_opt - B‖ ∧
      1 - (1 / 2 : ℝ) ≤ μ.real {ω |
        ∀ X_tilde ∈ C_feas,
          (∀ X ∈ C_feas,
            ‖uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P * X_tilde -
              uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B‖ ≤
            ‖uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * P * X -
              uniformTensorSketchMatrix (fun k ↦ H k ω) (fun k ↦ S k ω) * B‖) →
          ‖P * X_tilde - B‖ ^ 2 ≤ (1 + 4 * (1 / 2 : ℝ)) * ‖P * X_opt - B‖ ^ 2} := by
  obtain ⟨Ω, instM, μ, H, S, hprob, hind_modes, hind_HS, hH, hS⟩ :=
    Matrix.exists_tensorSketch_prob_space 2 27648 (fun _ : Fin 2 ↦ Fin 4)
  let A : Fin (3 - 1) → Matrix (Fin 4) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hA : ∀ k, (A k).IsOrthonormalCols := fun _ ↦ by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  let P := uniformKronChainMatrix A
  have hP_orth : P.IsOrthonormalCols := isOrthonormalCols_uniformKronChainMatrix hA
  have hP_inj : Function.Injective P.mulVec := mulVec_injective_of_isOrthonormalCols hP_orth
  let i_inact : Fin (4 ^ (3 - 1)) :=
    Fin.cast (by simp) (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) (fun _ ↦ ⟨2, by decide⟩))
  let B : Matrix (Fin (4 ^ (3 - 1))) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = i_inact ∧ j = 0 then 1 else 0
  let C_feas : Set (Matrix (Fin (2 ^ (3 - 1))) (Fin 2) ℝ) := {X | X 0 0 = 1}
  let X_opt : Matrix (Fin (2 ^ (3 - 1))) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hX_mem : X_opt ∈ C_feas := by simp [C_feas, X_opt]
  have hP_inact : ∀ c : Fin (2 ^ (3 - 1)), P i_inact c = 0 := fun c ↦ by
    dsimp only [P, i_inact]; rw [uniformKronChainMatrix_apply]
    have hcast : Fin.cast (by simp) (Fin.cast (by simp)
        (Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) (fun _ ↦ ⟨2, by decide⟩)) :
        Fin (4 ^ (3 - 1))) =
        Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 4) (fun _ ↦ ⟨2, by decide⟩) := by ext; simp
    rw [hcast, Equiv.symm_apply_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (3 - 1))) ?_
    have hlt := ((Matrix.colMajorEquiv (fun _ : Fin (3 - 1) ↦ 2)).symm (Fin.cast (by simp) c) 0).2
    simp [A]; omega
  have hPtB : Pᵀ * B = 0 := by
    ext c j
    change ∑ i : Fin (4 ^ (3 - 1)), P i c * B i j = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = i_inact
    · subst hi; simp [hP_inact c]
    · simp [B, hi]
  have hX_min : ∀ X ∈ C_feas, ‖P * X_opt - B‖ ≤ ‖P * X - B‖ := fun X hX ↦ by
    have hX_opt_ls := isMatrixLeastSquaresSol_transpose_mul_of_isOrthonormalCols hP_orth B
    have hpy1 : ‖P * X_opt - B‖ ^ 2 = ‖P * (Pᵀ * B) - B‖ ^ 2 + ‖X_opt - Pᵀ * B‖ ^ 2 :=
      orthonormal_ls_pythagoras hP_orth hX_opt_ls X_opt
    have hpy2 : ‖P * X - B‖ ^ 2 = ‖P * (Pᵀ * B) - B‖ ^ 2 + ‖X - Pᵀ * B‖ ^ 2 :=
      orthonormal_ls_pythagoras hP_orth hX_opt_ls X
    have hle_norm : ‖X_opt - Pᵀ * B‖ ^ 2 ≤ ‖X - Pᵀ * B‖ ^ 2 := by
      rw [hPtB, sub_zero, sub_zero, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
      have hXopt_sq : ∑ i : Fin (2 ^ (3 - 1)), ∑ j : Fin 2, X_opt i j * X_opt i j = 1 := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0] <;> simp [X_opt]
        · intro i _ hi; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [X_opt, hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hX_ge : 1 ≤ ∑ i : Fin (2 ^ (3 - 1)), ∑ j : Fin 2, X i j * X i j := by
        have h00 : (1 : ℝ) ≤ X 0 0 * X 0 0 := by rw [show X 0 0 = 1 from hX]; norm_num
        have hrow : X 0 0 * X 0 0 ≤ ∑ j : Fin 2, X 0 j * X 0 j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (X 0 j)) (Finset.mem_univ 0)
        have hall : ∑ j : Fin 2, X 0 j * X 0 j ≤
            ∑ i : Fin (2 ^ (3 - 1)), ∑ j : Fin 2, X i j * X i j :=
          Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (X i j))
            (Finset.mem_univ 0)
        exact h00.trans (hrow.trans hall)
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  have hres_pos : 0 < ‖P * X_opt - B‖ := by
    rw [norm_pos_iff]; intro h0
    have hentry := congrArg (fun M : Matrix (Fin (4 ^ (3 - 1))) (Fin 2) ℝ ↦ M i_inact 0) h0
    simp only [Matrix.sub_apply, Matrix.mul_apply, hP_inact, zero_mul, Finset.sum_const_zero,
      B, Matrix.of_apply, and_self, ↓reduceIte, zero_sub, Matrix.zero_apply] at hentry
    norm_num at hentry
  have hm_bd : 12 * (2 : ℝ) * ((2 ^ (3 - 1) : ℕ) : ℝ) ^ 2 * (3 : ℝ) ^ (3 - 1) /
      ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ)) ≤ (27648 : ℕ) := by norm_num
  exact ⟨Ω, instM, μ, H, S, P, B, C_feas, X_opt, hprob, hind_modes, hind_HS, hH, hS, hP_inj,
    hX_mem, hX_min, hres_pos, tensorSketch_general_constrained_ls_scaled (N := 3) (by decide)
      hind_modes hind_HS hH hS hP_inj B C_feas hX_mem (by norm_num) (by norm_num)
      (by norm_num) hm_bd⟩

end Papers.arxiv_2104_01101
