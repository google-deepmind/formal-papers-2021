module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11501.QuantumAnglesDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linear Polarization of Light as a Quantum Measurement

This module formalizes Section 3.3 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles
in the Plane* (`arXiv:2111.11501v2`), modeling partially linearly polarized light passing through a
polarizer as a quantum measurement process on `ℝ² ⊗ ℝ²`.

## Main declarations

- `stokesMatrix`: the complex `2 × 2` polarization density (Stokes) matrix
  `ρ_{r,φ} + (A / 2) σ₂ = ((1 + r)/2) E_φ + ((1 - r)/2) E_{φ + π/2} + i (A / 2) τ₂`,
  together with its Hermiticity, unit trace, determinant `(1 - r² - A²) / 4`, density-matrix
  characterization `r² + A² ≤ 1`, and reduction at `A = 0` to `ρ_{r,φ}`.
- `exp_smul_tau2`, `exp_smul_tau2_kronecker`: closed forms `exp (θ τ₂) = R(θ)` and
  `exp (θ (τ₂ ⊗ P)) = R(θ) ⊗ P + 1 ⊗ (1 - P)` for idempotent matrices `P`.
- `polHamiltonian`, `polEvolution`: the interaction generator `g (τ₂ ⊗ ρ_{r,φ})` and orthogonal
  evolution operator `U(G) = exp (G (τ₂ ⊗ ρ_{r,φ}))`, its projector decomposition, unitarity
  (`U ∈ orthogonalGroup`), Dirac-sequence window reduction, and Dirac-sequence limit theorem.
- `polEvolution_conj_mixedState_kronecker`: the exact four-term evolved composite state
  `U (ρ^M_{s₀,θ₀} ⊗ ρ^L_{r₀,φ₀}) Uᵀ`.
- `malus_parallel`, `malus_perp`, `malus_parallel_pure`, `malus_perp_pure`: Malus's laws for
  partially and completely linearly polarized light.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 3.3:
- Lines 497–508: `stokesMatrix`, `stokesMatrix_eq_proj`, `stokesMatrix_isHermitian`,
  `stokesMatrix_trace`, `stokesMatrix_det`, `stokesMatrix_isDensityMatrix_iff`,
  `stokesMatrix_zero_right`.
- `\label{tau2act}`: `tau2_inv`, `mixedState_conj_tau2_inv`.
- `\label{intham}`, `\label{nevop1}`:
  `polHamiltonian`, `polEvolution`, `exp_smul_tau2`, `exp_smul_tau2_kronecker`, `polEvolution_eq`,
  `polEvolution_mem_orthogonalGroup`, `intervalIntegral_eq_one_of_support_subset_Ioo`,
  `polEvolution_diracWindow`, `tendsto_integral_mul_diracSeq`.
- Lines 601–604, `\label{ pointerphiorth}`:
  `polEvolution_conj_mixedState_kronecker`, `malus_parallel`, `malus_perp`,
  `malus_parallel_pure`, `malus_perp_pure`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Kronecker Matrix MatrixOrder
open Filter MeasureTheory

namespace Papers.arxiv_2111_11501

section StokesMatrix

/-- Complex `2 × 2` polarization (Stokes) matrix
`ρ_{r,φ} + (A / 2) σ₂ = (mixedState r φ).map Complex.ofReal + (A / 2) • sigma2C`. -/
noncomputable def stokesMatrix (r φ A : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (mixedState r φ).map Complex.ofReal + (A / 2 : ℂ) • sigma2C

/-- Definitional expansion of `stokesMatrix`. -/
lemma stokesMatrix_def (r φ A : ℝ) :
    stokesMatrix r φ A = (mixedState r φ).map Complex.ofReal + (A / 2 : ℂ) • sigma2C := by rfl

/-- Explicit matrix entries of `stokesMatrix`. -/
lemma stokesMatrix_eq_matrix (r φ A : ℝ) :
    stokesMatrix r φ A =
      !![((1 / 2 + r / 2 * Real.cos (2 * φ) : ℝ) : ℂ),
          ((r / 2 * Real.sin (2 * φ) : ℝ) : ℂ) - (A / 2 : ℂ) * Complex.I;
        ((r / 2 * Real.sin (2 * φ) : ℝ) : ℂ) + (A / 2 : ℂ) * Complex.I,
          ((1 / 2 - r / 2 * Real.cos (2 * φ) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stokesMatrix_def, sigma2C_def]
  ring

@[simp]
lemma stokesMatrix_00 (r φ A : ℝ) :
    stokesMatrix r φ A 0 0 = ((1 / 2 + r / 2 * Real.cos (2 * φ) : ℝ) : ℂ) := by
  rw [stokesMatrix_eq_matrix]; rfl

@[simp]
lemma stokesMatrix_01 (r φ A : ℝ) :
    stokesMatrix r φ A 0 1 = ((r / 2 * Real.sin (2 * φ) : ℝ) : ℂ) - (A / 2 : ℂ) * Complex.I := by
  rw [stokesMatrix_eq_matrix]; rfl

@[simp]
lemma stokesMatrix_10 (r φ A : ℝ) :
    stokesMatrix r φ A 1 0 = ((r / 2 * Real.sin (2 * φ) : ℝ) : ℂ) + (A / 2 : ℂ) * Complex.I := by
  rw [stokesMatrix_eq_matrix]; rfl

@[simp]
lemma stokesMatrix_11 (r φ A : ℝ) :
    stokesMatrix r φ A 1 1 = ((1 / 2 - r / 2 * Real.cos (2 * φ) : ℝ) : ℂ) := by
  rw [stokesMatrix_eq_matrix]; rfl

/-- Spectral and circular decomposition of the Stokes matrix:
`stokesMatrix r φ A = ((1 + r) / 2) E_φ + ((1 - r) / 2) E_{φ + π/2} + i (A / 2) τ₂`. -/
theorem stokesMatrix_eq_proj (r φ A : ℝ) :
    stokesMatrix r φ A =
      ((1 + r) / 2 : ℂ) • (pureProj φ).map Complex.ofReal +
        ((1 - r) / 2 : ℂ) • (pureProj (φ + Real.pi / 2)).map Complex.ofReal +
        (Complex.I * (A / 2 : ℂ)) • tau2.map Complex.ofReal := by
  have hmix :
      (mixedState r φ).map Complex.ofReal =
        ((1 + r) / 2 : ℂ) • (pureProj φ).map Complex.ofReal +
          ((1 - r) / 2 : ℂ) • (pureProj (φ + Real.pi / 2)).map Complex.ofReal := by
    ext i j; simp [mixedState_def]
  have htau : (Complex.I * (A / 2 : ℂ)) • tau2.map Complex.ofReal = (A / 2 : ℂ) • sigma2C := by
    rw [tau2_complex_eq, smul_smul]
    have hcoeff : Complex.I * (A / 2 : ℂ) * -Complex.I = (A / 2 : ℂ) := by
      calc Complex.I * (A / 2 : ℂ) * -Complex.I
          = -(Complex.I * Complex.I) * (A / 2 : ℂ) := by ring
        _ = (A / 2 : ℂ) := by simp
    rw [hcoeff]
  rw [stokesMatrix_def, hmix, htau]

/-- The Stokes matrix is Hermitian for all real parameters `r`, `φ`, `A`. -/
lemma stokesMatrix_isHermitian (r φ A : ℝ) : (stokesMatrix r φ A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, stokesMatrix_def, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
    map_div₀, map_ofNat]
  rw [(mixedState_isSymm r φ).apply i j]
  fin_cases i <;> fin_cases j <;> simp [sigma2C_def]

/-- The Stokes matrix has unit trace `Tr(stokesMatrix r φ A) = 1`. -/
@[simp]
lemma stokesMatrix_trace (r φ A : ℝ) : (stokesMatrix r φ A).trace = 1 := by
  rw [Matrix.trace_fin_two]; simp; ring

/-- Determinant of the Stokes matrix: `det(stokesMatrix r φ A) = (1 - r² - A²) / 4`. -/
lemma stokesMatrix_det (r φ A : ℝ) :
    (stokesMatrix r φ A).det = ((1 - r ^ 2 - A ^ 2) / 4 : ℂ) := by
  rw [stokesMatrix_eq_matrix, Matrix.det_fin_two_of]
  have hcsC : (Real.cos (2 * φ) : ℂ) ^ 2 + (Real.sin (2 * φ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * φ)
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  calc
    (1 / 2 + (r : ℂ) / 2 * Real.cos (2 * φ)) * (1 / 2 - (r : ℂ) / 2 * Real.cos (2 * φ)) -
        ((r : ℂ) / 2 * Real.sin (2 * φ) - (A : ℂ) / 2 * Complex.I) *
          ((r : ℂ) / 2 * Real.sin (2 * φ) + (A : ℂ) / 2 * Complex.I)
      = 1 / 4 - ((r : ℂ) ^ 2 / 4) * ((Real.cos (2 * φ) : ℂ) ^ 2 + (Real.sin (2 * φ) : ℂ) ^ 2) +
          ((A : ℂ) ^ 2 / 4) * Complex.I ^ 2 := by ring
    _ = (1 - (r : ℂ) ^ 2 - (A : ℂ) ^ 2) / 4 := by rw [hcsC, Complex.I_sq]; ring

/-- Positive semidefiniteness of `stokesMatrix r φ A` holds iff `r² + A² ≤ 1`. -/
theorem stokesMatrix_posSemidef_iff (r φ A : ℝ) :
    (stokesMatrix r φ A).PosSemidef ↔ r ^ 2 + A ^ 2 ≤ 1 := by
  rw [(stokesMatrix_isHermitian r φ A).posSemidef_iff_trace_nonneg_and_det_nonneg,
    stokesMatrix_trace, stokesMatrix_det]
  have hdet_eq :
      ((1 - r ^ 2 - A ^ 2) / 4 : ℂ) = (((1 - r ^ 2 - A ^ 2) / 4 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [hdet_eq]
  simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_le_one, true_and, and_true]
  constructor <;> intro h <;> linarith

/-- The Stokes matrix is a complex `2 × 2` density matrix iff `(r, A)` lies in the closed unit
disk `r² + A² ≤ 1`. -/
theorem stokesMatrix_isDensityMatrix_iff (r φ A : ℝ) :
    (stokesMatrix r φ A).IsDensityMatrix ↔ r ^ 2 + A ^ 2 ≤ 1 := by
  rw [Matrix.isDensityMatrix_iff, stokesMatrix_posSemidef_iff, stokesMatrix_trace]
  exact and_iff_left rfl

/-- Density-matrix validity forces `|r| ≤ 1` and `|A| ≤ 1` (in particular `-1 ≤ A ≤ 1`). -/
lemma stokesMatrix_abs_le_one {r φ A : ℝ} (h : (stokesMatrix r φ A).IsDensityMatrix) :
    |r| ≤ 1 ∧ |A| ≤ 1 := by
  have hsq : r ^ 2 + A ^ 2 ≤ 1 := (stokesMatrix_isDensityMatrix_iff r φ A).mp h
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg A]
  have hA2 : A ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- When circular polarization vanishes (`A = 0`), `stokesMatrix` reduces to the real mixed state
`ρ_{r,φ}` embedded into `M₂(ℂ)`. -/
@[simp]
lemma stokesMatrix_zero_right (r φ : ℝ) :
    stokesMatrix r φ 0 = (mixedState r φ).map Complex.ofReal := by
  simp [stokesMatrix_def]

end StokesMatrix

section MatrixExponentialAndEvolution

/-- The inverse of `τ₂` is `-τ₂`. -/
lemma tau2_inv : tau2⁻¹ = -tau2 := by
  refine Matrix.inv_eq_right_inv ?_; rw [Matrix.mul_neg, tau2_sq, neg_neg]

/-- Conjugation of `ρ_{s,θ}` by `τ₂` (`τ₂ ρ_{s,θ} τ₂⁻¹ = ρ_{s, θ + π/2}`, Eq. `tau2act`). -/
lemma mixedState_conj_tau2_inv (s θ : ℝ) :
    tau2 * mixedState s θ * tau2⁻¹ = mixedState s (θ + Real.pi / 2) := by
  rw [tau2_inv, mixedState_conj_tau2]

/-- Algebraic decomposition `R(θ) = cos θ • I₂ + sin θ • τ₂`. -/
lemma rot2D_eq_cos_one_add_sin_tau2 (θ : ℝ) :
    rot2D θ = Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • tau2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix exponential of the planar rotation generator: `exp (θ τ₂) = R(θ)`. -/
theorem exp_smul_tau2 (θ : ℝ) : NormedSpace.exp (θ • tau2) = rot2D θ := by
  open scoped Matrix.Norms.Operator in
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ rot2D (-t) * NormedSpace.exp (t • tau2)
  have hrot (t : ℝ) : HasDerivAt (fun u : ℝ ↦ rot2D (-u)) (-(rot2D (-t) * tau2)) t := by
    have hfun : (fun u : ℝ ↦ rot2D (-u)) =
        (fun u : ℝ ↦ Real.cos u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
          (fun u : ℝ ↦ Real.sin u • tau2) := by
      funext u; simp only [Pi.sub_apply]
      rw [rot2D_eq_cos_one_add_sin_tau2, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
    have hd := ((Real.hasDerivAt_cos t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).sub
      ((Real.hasDerivAt_sin t).smul_const tau2)
    rw [← hfun] at hd
    refine hd.congr_deriv ?_
    rw [rot2D_eq_cos_one_add_sin_tau2, Real.cos_neg, Real.sin_neg, neg_smul]
    simp only [add_mul, smul_mul_assoc, one_mul, tau2_sq, smul_neg]; module
  have hexp (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • tau2))
        (tau2 * NormedSpace.exp (t • tau2)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) tau2 t
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    refine ((hrot t).mul (hexp t)).congr_deriv ?_
    simp only [neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ (hf t).deriv) θ 0
  dsimp only [f] at hconst
  simp only [neg_zero, rot2D_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at hconst
  calc NormedSpace.exp (θ • tau2)
      = (rot2D θ * rot2D (-θ)) * NormedSpace.exp (θ • tau2) := by
        rw [rot2D_mul, add_neg_cancel, rot2D_zero, Matrix.one_mul]
    _ = rot2D θ * (rot2D (-θ) * NormedSpace.exp (θ • tau2)) := by rw [Matrix.mul_assoc]
    _ = rot2D θ := by rw [hconst, Matrix.mul_one]

/-- Exponential of `θ (τ₂ ⊗ P)` for any idempotent matrix `P` (`P * P = P`, Eq. `expP`):
`exp (θ (τ₂ ⊗ P)) = R(θ) ⊗ P + I₂ ⊗ (I - P)`. -/
theorem exp_smul_tau2_kronecker {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P * P = P) (θ : ℝ) :
    NormedSpace.exp (θ • (tau2 ⊗ₖ P)) =
      rot2D θ ⊗ₖ P + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 - P) := by
  open scoped Matrix.Norms.Operator in
  let g : ℝ → Matrix (Fin 2 × n) (Fin 2 × n) ℝ :=
    fun t ↦ rot2D t ⊗ₖ P + (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 - P)
  have hg_zero : g 0 = 1 := by
    simp only [g, rot2D_zero, ← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one]
  have hg_mul_neg (t : ℝ) : g t * g (-t) = 1 := by
    have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
    have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
    have h11 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.mul_sub, Matrix.mul_one, h1P, sub_zero]
    simp only [g, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, hP, hP1, h1P, h11,
      Matrix.kronecker_zero, add_zero, zero_add, Matrix.one_mul, rot2D_mul, add_neg_cancel,
      rot2D_zero]
    rw [← Matrix.kronecker_add, add_sub_cancel, Matrix.one_kronecker_one]
  have hg_deriv (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ g (-u)) (-(g (-t) * (tau2 ⊗ₖ P))) t := by
    have hfun : (fun u : ℝ ↦ g (-u)) =
        ((fun u : ℝ ↦ Real.cos u • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ P)) -
          (fun u : ℝ ↦ Real.sin u • (tau2 ⊗ₖ P))) +
          (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 - P)) := by
      funext u; simp only [g, Pi.add_apply, Pi.sub_apply]
      rw [rot2D_eq_cos_one_add_sin_tau2, Real.cos_neg, Real.sin_neg, Matrix.add_kronecker,
        Matrix.smul_kronecker, Matrix.smul_kronecker, neg_smul, ← sub_eq_add_neg]
    have hd := (((Real.hasDerivAt_cos t).smul_const
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ P)).sub
      ((Real.hasDerivAt_sin t).smul_const (tau2 ⊗ₖ P))).add
      (hasDerivAt_const t ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ (1 - P)))
    rw [← hfun] at hd
    refine hd.congr_deriv ?_
    have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
    have hrot_tau : rot2D (-t) * tau2 =
        Real.sin t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • tau2 := by
      rw [rot2D_eq_cos_one_add_sin_tau2, Real.cos_neg, Real.sin_neg, Matrix.add_mul,
        smul_mul_assoc, smul_mul_assoc, Matrix.one_mul, tau2_sq, neg_smul, smul_neg]; module
    have hmul : g (-t) * (tau2 ⊗ₖ P) =
        Real.sin t • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ P) + Real.cos t • (tau2 ⊗ₖ P) := by
      simp only [g, Matrix.add_mul, ← Matrix.mul_kronecker_mul, hP, h1P, Matrix.kronecker_zero,
        add_zero, hrot_tau, Matrix.add_kronecker, Matrix.smul_kronecker]
    rw [hmul]; module
  let f : ℝ → Matrix (Fin 2 × n) (Fin 2 × n) ℝ :=
    fun t ↦ g (-t) * NormedSpace.exp (t • (tau2 ⊗ₖ P))
  have hexp (t : ℝ) :
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (tau2 ⊗ₖ P)))
        ((tau2 ⊗ₖ P) * NormedSpace.exp (t • (tau2 ⊗ₖ P))) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (tau2 ⊗ₖ P) t
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    refine ((hg_deriv t).mul (hexp t)).congr_deriv ?_
    simp only [neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ (hf t).deriv) θ 0
  dsimp only [f] at hconst
  simp only [neg_zero, hg_zero, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] at hconst
  calc NormedSpace.exp (θ • (tau2 ⊗ₖ P))
      = (g θ * g (-θ)) * NormedSpace.exp (θ • (tau2 ⊗ₖ P)) := by
        rw [hg_mul_neg, Matrix.one_mul]
    _ = g θ * (g (-θ) * NormedSpace.exp (θ • (tau2 ⊗ₖ P))) := by rw [Matrix.mul_assoc]
    _ = g θ := by rw [hconst, Matrix.mul_one]

/-- Interaction (pseudo-)Hamiltonian generator `g (τ₂ ⊗ ρ_{r,φ})` for linear polarization
measurement (Eq. `intham`). -/
noncomputable def polHamiltonian (g r φ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  g • (tau2 ⊗ₖ mixedState r φ)

/-- Definitional expansion of `polHamiltonian`. -/
lemma polHamiltonian_def (g r φ : ℝ) :
    polHamiltonian g r φ = g • (tau2 ⊗ₖ mixedState r φ) := by rfl

/-- Entrywise evaluation of `polHamiltonian`. -/
@[simp]
lemma polHamiltonian_apply (g r φ : ℝ) (i j : Fin 2 × Fin 2) :
    polHamiltonian g r φ i j = g * (tau2 i.1 j.1 * mixedState r φ i.2 j.2) := by rfl

/-- Entrywise interval integral of the interaction generator `polHamiltonian (g τ) r φ` equals
`(∫ τ in t₀..t, g τ) • (τ₂ ⊗ ρ_{r,φ})`. -/
lemma entrywise_intervalIntegral_polHamiltonian (g : ℝ → ℝ) (t₀ t r φ : ℝ) :
    (Matrix.of fun i j ↦ ∫ τ in t₀..t, polHamiltonian (g τ) r φ i j) =
      (∫ τ in t₀..t, g τ) • (tau2 ⊗ₖ mixedState r φ) := by
  ext i j
  simp only [Matrix.of_apply, polHamiltonian_apply, Matrix.smul_apply, smul_eq_mul,
    intervalIntegral.integral_mul_const]
  rfl

/-- Orthogonal evolution operator `U = exp (G (τ₂ ⊗ ρ_{r,φ}))` (Eq. `nevop`). -/
noncomputable def polEvolution (G r φ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  NormedSpace.exp (G • (tau2 ⊗ₖ mixedState r φ))

/-- Definitional expansion of `polEvolution`. -/
lemma polEvolution_def (G r φ : ℝ) :
    polEvolution G r φ = NormedSpace.exp (G • (tau2 ⊗ₖ mixedState r φ)) := by rfl

/-- Reversed orthogonality `E_{φ + π/2} E_φ = 0`. -/
@[simp]
lemma pureProj_perp_mul (φ : ℝ) : pureProj (φ + Real.pi / 2) * pureProj φ = 0 := by
  rw [pureProj_mul_pureProj, show φ + Real.pi / 2 - φ = Real.pi / 2 by ring,
    Real.cos_pi_div_two, zero_smul]

/-- Projector decomposition of the evolution operator (Eq. `nevop1t`):
`U(G) = R(G (1 + r)/2) ⊗ E_φ + R(G (1 - r)/2) ⊗ E_{φ + π/2}`. -/
theorem polEvolution_eq (G r φ : ℝ) :
    polEvolution G r φ =
      rot2D (G * ((1 + r) / 2)) ⊗ₖ pureProj φ +
        rot2D (G * ((1 - r) / 2)) ⊗ₖ pureProj (φ + Real.pi / 2) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    (G * ((1 + r) / 2)) • (tau2 ⊗ₖ pureProj φ)
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    (G * ((1 - r) / 2)) • (tau2 ⊗ₖ pureProj (φ + Real.pi / 2))
  have hsum : G • (tau2 ⊗ₖ mixedState r φ) = A + B := by
    simp only [A, B, mixedState_def, Matrix.kronecker_add, Matrix.kronecker_smul, smul_add,
      smul_smul]
  have hAB : A * B = 0 := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      pureProj_mul_perp, Matrix.kronecker_zero, smul_zero]
  have hBA : B * A = 0 := by
    simp only [A, B, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
      pureProj_perp_mul, Matrix.kronecker_zero, smul_zero]
  rw [polEvolution_def, hsum, Matrix.exp_add_of_commute A B (hAB.trans hBA.symm)]
  rw [exp_smul_tau2_kronecker (pureProj_mul_self φ),
    exp_smul_tau2_kronecker (pureProj_mul_self (φ + Real.pi / 2))]
  have h1sub1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) - pureProj φ = pureProj (φ + Real.pi / 2) :=
    sub_eq_of_eq_add' (pureProj_add_pi_div_two φ).symm
  have h1sub2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) - pureProj (φ + Real.pi / 2) = pureProj φ :=
    sub_eq_of_eq_add (pureProj_add_pi_div_two φ).symm
  rw [h1sub1, h1sub2]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, pureProj_mul_self,
    pureProj_mul_perp, pureProj_perp_mul, Matrix.kronecker_zero, Matrix.mul_one, Matrix.one_mul,
    add_zero, zero_add]
  exact add_comm _ _

/-- Transposing `polEvolution G r φ` negates `G`. -/
lemma polEvolution_transpose (G r φ : ℝ) :
    (polEvolution G r φ)ᵀ = polEvolution (-G) r φ := by
  have hneg : (-tau2) ⊗ₖ mixedState r φ = -(tau2 ⊗ₖ mixedState r φ) := by ext i j; simp
  rw [polEvolution_def, polEvolution_def, ← Matrix.exp_transpose, Matrix.transpose_smul,
    ← Matrix.kroneckerMap_transpose, tau2_transpose, (mixedState_isSymm r φ).eq,
    hneg, smul_neg, ← neg_smul]

/-- Right orthogonality `U * Uᵀ = 1`. -/
lemma polEvolution_mul_transpose (G r φ : ℝ) :
    polEvolution G r φ * (polEvolution G r φ)ᵀ = 1 := by
  rw [polEvolution_transpose, polEvolution_def, polEvolution_def, neg_smul]
  exact Matrix.exp_mul_exp_neg _

/-- Left orthogonality `Uᵀ * U = 1`. -/
lemma polEvolution_transpose_mul (G r φ : ℝ) :
    (polEvolution G r φ)ᵀ * polEvolution G r φ = 1 := by
  rw [polEvolution_transpose, polEvolution_def, polEvolution_def, neg_smul]
  exact Matrix.exp_neg_mul_exp _

/-- The evolution operator `polEvolution G r φ` is orthogonal (unitary over `ℝ`). -/
theorem polEvolution_mem_orthogonalGroup (G r φ : ℝ) :
    polEvolution G r φ ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using polEvolution_transpose_mul G r φ

/-- If `g` is supported in `(tM - η, tM + η)` (`0 < η`) with total integral `1`, then for
`t₀ < tM - η` and `tM + η < t` its interval integral over `t₀..t` equals `1`. -/
theorem intervalIntegral_eq_one_of_support_subset_Ioo {g : ℝ → ℝ} {tM η t₀ t : ℝ}
    (hη : 0 < η) (ht₀ : t₀ < tM - η) (ht : tM + η < t)
    (hsupp : ∀ τ, τ ∉ Set.Ioo (tM - η) (tM + η) → g τ = 0)
    (hnorm : ∫ τ, g τ = 1) :
    ∫ τ in t₀..t, g τ = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hcompl : ∀ τ, τ ∉ Set.Ioc t₀ t → g τ = 0 := fun τ hτ ↦
    hsupp τ fun hmem ↦ hτ ⟨ht₀.trans hmem.1, (hmem.2.trans ht).le⟩
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hnorm]

/-- Post-measurement evolution operator (Eq. `nevop1`): for `t₀ < tM - η` and `t > tM + η`,
`U(t, t₀) = R((1 + r)/2) ⊗ E_φ + R((1 - r)/2) ⊗ E_{φ + π/2}`. -/
theorem polEvolution_diracWindow {g : ℝ → ℝ} {tM η t₀ t : ℝ}
    (hη : 0 < η) (ht₀ : t₀ < tM - η) (ht : tM + η < t)
    (hsupp : ∀ τ, τ ∉ Set.Ioo (tM - η) (tM + η) → g τ = 0)
    (hnorm : ∫ τ, g τ = 1) (r φ : ℝ) :
    polEvolution (∫ τ in t₀..t, g τ) r φ =
      rot2D ((1 + r) / 2) ⊗ₖ pureProj φ +
        rot2D ((1 - r) / 2) ⊗ₖ pureProj (φ + Real.pi / 2) := by
  rw [intervalIntegral_eq_one_of_support_subset_Ioo hη ht₀ ht hsupp hnorm, polEvolution_eq]
  simp only [one_mul]

/-- Dirac-sequence approximation theorem (`lim_{η → 0⁺} ∫ f(t) g_η(t) dt = f(tM)`) for families
`g η` nonnegative, normalized, and supported in `(tM - η, tM + η)`. -/
theorem tendsto_integral_mul_diracSeq {g : ℝ → ℝ → ℝ} {tM : ℝ}
    (hsupp : ∀ η > 0, ∀ t, t ∉ Set.Ioo (tM - η) (tM + η) → g η t = 0)
    (hnonneg : ∀ η > 0, ∀ t, 0 ≤ g η t)
    (hnorm : ∀ η > 0, ∫ t, g η t = 1)
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_cont : ContinuousAt f tM) :
    Tendsto (fun η ↦ ∫ t, f t * g η t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f tM)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hf₁⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  obtain ⟨δ₀, hδ₀, hf₀⟩ := Metric.continuousAt_iff.mp hf_cont 1 zero_lt_one
  refine ⟨min δ₁ δ₀, lt_min hδ₁ hδ₀, fun {η} hη0 hη_dist ↦ ?_⟩
  have hη_mem : η ∈ Set.Ioi (0 : ℝ) := hη0
  have hη_lt : η < min δ₁ δ₀ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hη_mem] at hη_dist
  have hg_int : Integrable (g η) volume := by
    by_contra hn
    exact one_ne_zero ((hnorm η hη_mem).symm.trans (MeasureTheory.integral_undef hn))
  have hfg_int : Integrable (fun t ↦ f t * g η t) volume := by
    refine (hg_int.const_mul (|f tM| + 1)).mono' (hf_meas.mul hg_int.1) ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo (tM - η) (tM + η)
    · have hdist : dist t tM < δ₀ := by
        rw [Real.dist_eq, abs_lt]
        have hlt : η < δ₀ := hη_lt.trans_le (min_le_right _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hf_bdd : |f t| ≤ |f tM| + 1 := by
        have hsub : |f t - f tM| < 1 := by simpa [Real.dist_eq] using hf₀ hdist
        linarith [abs_sub_abs_le_abs_sub (f t) (f tM)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg η hη_mem t)]
      exact mul_le_mul_of_nonneg_right hf_bdd (hnonneg η hη_mem t)
    · rw [hsupp η hη_mem t ht, mul_zero, norm_zero]; positivity
  have hconst : ∫ t, f tM * g η t = f tM := by
    rw [MeasureTheory.integral_const_mul, hnorm η hη_mem, mul_one]
  have hsub : (∫ t, f t * g η t) - f tM = ∫ t, (f t - f tM) * g η t := by
    calc (∫ t, f t * g η t) - f tM
        = (∫ t, f t * g η t) - ∫ t, f tM * g η t := by rw [hconst]
      _ = ∫ t, (f t - f tM) * g η t := by
          rw [← MeasureTheory.integral_sub hfg_int (hg_int.const_mul (f tM))]
          congr 1; ext t; ring
  rw [Real.dist_eq, hsub]
  have hdiff_int : Integrable (fun t ↦ (f t - f tM) * g η t) volume :=
    (hfg_int.sub (hg_int.const_mul (f tM))).congr
      (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)
  have hnorm_le : |∫ t, (f t - f tM) * g η t| ≤ ∫ t, (ε / 2) * g η t := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.integral_mono hdiff_int.norm (hg_int.const_mul (ε / 2)) fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo (tM - η) (tM + η)
    · have hdist : dist t tM < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have hlt : η < δ₁ := hη_lt.trans_le (min_le_left _ _)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdiff : |f t - f tM| ≤ ε / 2 := le_of_lt (by simpa [Real.dist_eq] using hf₁ hdist)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg η hη_mem t)]
      exact mul_le_mul_of_nonneg_right hdiff (hnonneg η hη_mem t)
    · rw [hsupp η hη_mem t ht, mul_zero, norm_zero, mul_zero]
  have hval : ∫ t, (ε / 2) * g η t = ε / 2 := by
    rw [MeasureTheory.integral_const_mul, hnorm η hη_mem, mul_one]
  linarith

/-- Dirac-sequence approximation specialized to globally continuous test functions `f`. -/
theorem tendsto_integral_mul_diracSeq_of_continuous {g : ℝ → ℝ → ℝ} {tM : ℝ}
    (hsupp : ∀ η > 0, ∀ t, t ∉ Set.Ioo (tM - η) (tM + η) → g η t = 0)
    (hnonneg : ∀ η > 0, ∀ t, 0 ≤ g η t)
    (hnorm : ∀ η > 0, ∫ t, g η t = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun η ↦ ∫ t, f t * g η t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f tM)) :=
  tendsto_integral_mul_diracSeq hsupp hnonneg hnorm hf.aestronglyMeasurable hf.continuousAt

/-- Joint satisfiability witness for the Dirac-sequence hypotheses using normalized box kernels
on `(tM - η, tM + η)`. -/
theorem exists_diracSeq (tM : ℝ) :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ η > 0, ∀ t, t ∉ Set.Ioo (tM - η) (tM + η) → g η t = 0) ∧
      (∀ η > 0, ∀ t, 0 ≤ g η t) ∧
      (∀ η > 0, ∫ t, g η t = 1) := by
  refine ⟨fun η t ↦ Set.indicator (Set.Ioo (tM - η) (tM + η)) (fun _ ↦ (2 * η)⁻¹) t,
    fun η _ t ht ↦ Set.indicator_of_notMem ht _, fun η hη t ↦ ?_, fun η hη ↦ ?_⟩
  · dsimp only; rw [Set.indicator_apply]; split_ifs <;> positivity
  · rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul,
      show tM + η - (tM - η) = 2 * η by ring, mul_inv_cancel₀ (by linarith)]

end MatrixExponentialAndEvolution

section EvolvedStateAndMalusLaws

private lemma vecMulVec_mul_vecMulVec (u v w z : Fin 2 → ℝ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Fin.sum_univ_two]
  ring

private lemma pureKet_vecMul_sigmaAngle_dot (φ φ₀ : ℝ) :
    ((pureKet φ).ofLp ᵥ* sigmaAngle (2 * φ₀)) ⬝ᵥ (pureKet φ).ofLp =
      Real.cos (2 * (φ - φ₀)) := by
  have hcos2 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    rw [two_mul, Real.cos_add, sq, sq]
  have hsin2 : Real.sin (2 * φ) = 2 * Real.cos φ * Real.sin φ := by
    rw [two_mul, Real.sin_add]; ring
  rw [show 2 * (φ - φ₀) = 2 * φ - 2 * φ₀ by ring, Real.cos_sub, hcos2, hsin2]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

private lemma pureKet_vecMul_sigmaAngle_perp_dot (φ φ₀ : ℝ) :
    ((pureKet φ).ofLp ᵥ* sigmaAngle (2 * φ₀)) ⬝ᵥ (pureKet (φ + Real.pi / 2)).ofLp =
      -Real.sin (2 * (φ - φ₀)) := by
  have hcos2 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    rw [two_mul, Real.cos_add, sq, sq]
  have hsin2 : Real.sin (2 * φ) = 2 * Real.cos φ * Real.sin φ := by
    rw [two_mul, Real.sin_add]; ring
  rw [show 2 * (φ - φ₀) = 2 * φ - 2 * φ₀ by ring, Real.sin_sub, hcos2, hsin2]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  ring

private lemma vecMulVec_pureKet_perp_eq_neg_mul_tau2 (φ : ℝ) :
    Matrix.vecMulVec (pureKet φ).ofLp (pureKet (φ + Real.pi / 2)).ofLp =
      -(pureProj φ * tau2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma pureProj_mul_mixedState_mul_pureProj (φ r₀ φ₀ : ℝ) :
    pureProj φ * mixedState r₀ φ₀ * pureProj φ =
      ((1 + r₀ * Real.cos (2 * (φ - φ₀))) / 2) • pureProj φ := by
  rw [mixedState_eq_half_add_sigmaAngle, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, pureProj_mul_self, Matrix.mul_smul, Matrix.smul_mul]
  have hmid : pureProj φ * sigmaAngle (2 * φ₀) * pureProj φ =
      Real.cos (2 * (φ - φ₀)) • pureProj φ := by
    rw [pureProj_def, Matrix.vecMulVec_mul, vecMulVec_mul_vecMulVec,
      pureKet_vecMul_sigmaAngle_dot]
  rw [hmid, smul_add, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

private lemma pureProj_perp_mul_mixedState_mul_pureProj_perp (φ r₀ φ₀ : ℝ) :
    pureProj (φ + Real.pi / 2) * mixedState r₀ φ₀ * pureProj (φ + Real.pi / 2) =
      ((1 - r₀ * Real.cos (2 * (φ - φ₀))) / 2) • pureProj (φ + Real.pi / 2) := by
  rw [pureProj_mul_mixedState_mul_pureProj]
  have hcos : Real.cos (2 * (φ + Real.pi / 2 - φ₀)) = -Real.cos (2 * (φ - φ₀)) := by
    rw [show 2 * (φ + Real.pi / 2 - φ₀) = 2 * (φ - φ₀) + Real.pi by ring, Real.cos_add_pi]
  rw [hcos]; congr 1; ring

private lemma pureProj_mul_mixedState_mul_pureProj_perp (φ r₀ φ₀ : ℝ) :
    pureProj φ * mixedState r₀ φ₀ * pureProj (φ + Real.pi / 2) =
      ((r₀ * Real.sin (2 * (φ - φ₀))) / 2) • (pureProj φ * tau2) := by
  rw [mixedState_eq_half_add_sigmaAngle, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, pureProj_mul_perp, zero_add, Matrix.mul_smul, Matrix.smul_mul]
  have hmid : pureProj φ * sigmaAngle (2 * φ₀) * pureProj (φ + Real.pi / 2) =
      Real.sin (2 * (φ - φ₀)) • (pureProj φ * tau2) := by
    rw [pureProj_def, pureProj_def, Matrix.vecMulVec_mul, vecMulVec_mul_vecMulVec,
      pureKet_vecMul_sigmaAngle_perp_dot, vecMulVec_pureKet_perp_eq_neg_mul_tau2,
      smul_neg, neg_smul, neg_neg, ← pureProj_def]
  rw [hmid, smul_smul, smul_smul]; congr 1; ring

private lemma pureProj_perp_mul_mixedState_mul_pureProj (φ r₀ φ₀ : ℝ) :
    pureProj (φ + Real.pi / 2) * mixedState r₀ φ₀ * pureProj φ =
      (-(r₀ * Real.sin (2 * (φ - φ₀)) / 2)) • (tau2 * pureProj φ) := by
  have h := congrArg Matrix.transpose (pureProj_mul_mixedState_mul_pureProj_perp φ r₀ φ₀)
  simp only [Matrix.transpose_mul, (pureProj_isSymm _).eq, (mixedState_isSymm _ _).eq,
    Matrix.transpose_smul, tau2_transpose, Matrix.neg_mul, smul_neg, ← neg_smul,
    Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h

private lemma rot2D_mul_mixedState_mul_rot2D_neg (α β s₀ θ₀ : ℝ) :
    rot2D α * mixedState s₀ θ₀ * rot2D (-β) =
      (1 / 2 : ℝ) • (rot2D (α - β) + s₀ • sigmaAngle (2 * θ₀ + α + β)) := by
  rw [mixedState_eq_half_add_sigmaAngle, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_one, rot2D_mul, Matrix.mul_smul, Matrix.smul_mul,
    rot2D_mul_sigmaAngle, sigmaAngle_mul_rot2D]
  rw [show α + -β = α - β by ring, show 2 * θ₀ + α - -β = 2 * θ₀ + α + β by ring, smul_add]

/-- General `G` four-term expansion of `U(G) (ρ^M_{s₀,θ₀} ⊗ ρ^L_{r₀,φ₀}) U(G)ᵀ`. -/
theorem polEvolution_conj_mixedState_kronecker_general (G r φ s₀ θ₀ r₀ φ₀ : ℝ) :
    polEvolution G r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) * (polEvolution G r φ)ᵀ =
      ((1 + r₀ * Real.cos (2 * (φ - φ₀))) / 2) •
          (mixedState s₀ (θ₀ + G * ((1 + r) / 2)) ⊗ₖ pureProj φ) +
        ((1 - r₀ * Real.cos (2 * (φ - φ₀))) / 2) •
          (mixedState s₀ (θ₀ + G * ((1 - r) / 2)) ⊗ₖ pureProj (φ + Real.pi / 2)) +
        ((r₀ * Real.sin (2 * (φ - φ₀))) / 4) •
          ((rot2D (G * r) + s₀ • sigmaAngle (2 * θ₀ + G)) ⊗ₖ (pureProj φ * tau2)) -
        ((r₀ * Real.sin (2 * (φ - φ₀))) / 4) •
          ((rot2D (-(G * r)) + s₀ • sigmaAngle (2 * θ₀ + G)) ⊗ₖ (tau2 * pureProj φ)) := by
  set α₁ : ℝ := G * ((1 + r) / 2)
  set α₂ : ℝ := G * ((1 - r) / 2)
  set E₁ : Matrix (Fin 2) (Fin 2) ℝ := pureProj φ
  set E₂ : Matrix (Fin 2) (Fin 2) ℝ := pureProj (φ + Real.pi / 2)
  have hU : polEvolution G r φ = rot2D α₁ ⊗ₖ E₁ + rot2D α₂ ⊗ₖ E₂ := polEvolution_eq G r φ
  have hUt : (polEvolution G r φ)ᵀ = rot2D (-α₁) ⊗ₖ E₁ + rot2D (-α₂) ⊗ₖ E₂ := by
    rw [hU, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose,
      ← Matrix.kroneckerMap_transpose, rot2D_transpose, rot2D_transpose,
      (pureProj_isSymm φ).eq, (pureProj_isSymm (φ + Real.pi / 2)).eq]
  rw [hUt, hU]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul]
  rw [mixedState_conj_rot2D s₀ α₁ θ₀, mixedState_conj_rot2D s₀ α₂ θ₀,
    rot2D_mul_mixedState_mul_rot2D_neg α₁ α₂ s₀ θ₀,
    rot2D_mul_mixedState_mul_rot2D_neg α₂ α₁ s₀ θ₀,
    pureProj_mul_mixedState_mul_pureProj φ r₀ φ₀,
    pureProj_perp_mul_mixedState_mul_pureProj_perp φ r₀ φ₀,
    pureProj_mul_mixedState_mul_pureProj_perp φ r₀ φ₀,
    pureProj_perp_mul_mixedState_mul_pureProj φ r₀ φ₀]
  rw [show α₁ - α₂ = G * r by dsimp only [α₁, α₂]; ring,
    show α₂ - α₁ = -(G * r) by dsimp only [α₁, α₂]; ring,
    show 2 * θ₀ + α₁ + α₂ = 2 * θ₀ + G by dsimp only [α₁, α₂]; ring,
    show 2 * θ₀ + α₂ + α₁ = 2 * θ₀ + G by dsimp only [α₁, α₂]; ring]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rw [show (r₀ * Real.sin (2 * (φ - φ₀)) / 2) * (1 / 2 : ℝ) =
      r₀ * Real.sin (2 * (φ - φ₀)) / 4 by ring,
    show (-(r₀ * Real.sin (2 * (φ - φ₀)) / 2)) * (1 / 2 : ℝ) =
      -(r₀ * Real.sin (2 * (φ - φ₀)) / 4) by ring, neg_smul]
  abel

/-- Exact four-term evolved composite state after interaction with the polarizer (`G = 1`):
`U (ρ^M_{s₀,θ₀} ⊗ ρ^L_{r₀,φ₀}) Uᵀ`. -/
theorem polEvolution_conj_mixedState_kronecker (r φ s₀ θ₀ r₀ φ₀ : ℝ) :
    polEvolution 1 r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) * (polEvolution 1 r φ)ᵀ =
      ((1 + r₀ * Real.cos (2 * (φ - φ₀))) / 2) •
          (mixedState s₀ (θ₀ + (1 + r) / 2) ⊗ₖ pureProj φ) +
        ((1 - r₀ * Real.cos (2 * (φ - φ₀))) / 2) •
          (mixedState s₀ (θ₀ + (1 - r) / 2) ⊗ₖ pureProj (φ + Real.pi / 2)) +
        ((r₀ * Real.sin (2 * (φ - φ₀))) / 4) •
          ((rot2D r + s₀ • sigmaAngle (2 * θ₀ + 1)) ⊗ₖ (pureProj φ * tau2)) -
        ((r₀ * Real.sin (2 * (φ - φ₀))) / 4) •
          ((rot2D (-r) + s₀ • sigmaAngle (2 * θ₀ + 1)) ⊗ₖ (tau2 * pureProj φ)) := by
  simpa only [one_mul] using polEvolution_conj_mixedState_kronecker_general 1 r φ s₀ θ₀ r₀ φ₀

/-- The evolved composite state `U(G) (ρ^M_{s₀,θ₀} ⊗ ρ^L_{r₀,φ₀}) U(G)ᵀ` is a density matrix on
`Fin 2 × Fin 2` whenever `0 ≤ s₀ ≤ 1` and `0 ≤ r₀ ≤ 1`. -/
theorem isDensityMatrix_polEvolution_conj {s₀ r₀ : ℝ} (hs0 : 0 ≤ s₀) (hs1 : s₀ ≤ 1)
    (hr0 : 0 ≤ r₀) (hr1 : r₀ ≤ 1) (G r φ θ₀ φ₀ : ℝ) :
    (polEvolution G r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) *
      (polEvolution G r φ)ᵀ).IsDensityMatrix := by
  have hprod : (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨(mixedState_posSemidef hs0 hs1 θ₀).kronecker (mixedState_posSemidef hr0 hr1 φ₀), ?_⟩
    rw [Matrix.trace_kronecker, mixedState_trace, mixedState_trace, mul_one]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hprod.conj_of_conjTranspose_mul_self (W := polEvolution G r φ)
      (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        polEvolution_transpose_mul G r φ)

private lemma trace_pureProj_mul_tau2_mul_pureProj (φ : ℝ) :
    (pureProj φ * (tau2 * pureProj φ)).trace = 0 := by
  have hsym : (pureProj φ * (tau2 * pureProj φ))ᵀ = -(pureProj φ * (tau2 * pureProj φ)) := by
    simp only [Matrix.transpose_mul, (pureProj_isSymm _).eq, tau2_transpose, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have htr : (pureProj φ * (tau2 * pureProj φ)).trace =
      -(pureProj φ * (tau2 * pureProj φ)).trace := by
    calc (pureProj φ * (tau2 * pureProj φ)).trace
        = ((pureProj φ * (tau2 * pureProj φ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = -(pureProj φ * (tau2 * pureProj φ)).trace := by rw [hsym, Matrix.trace_neg]
  linarith

private lemma trace_tau2_mul_pureProj (φ : ℝ) : (tau2 * pureProj φ).trace = 0 := by
  have htr : (tau2 * pureProj φ).trace = -(tau2 * pureProj φ).trace := by
    calc (tau2 * pureProj φ).trace
        = ((tau2 * pureProj φ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (pureProj φ * (-tau2)).trace := by
          rw [Matrix.transpose_mul, (pureProj_isSymm _).eq, tau2_transpose]
      _ = -(pureProj φ * tau2).trace := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -(tau2 * pureProj φ).trace := by rw [Matrix.trace_mul_comm]
  linarith

private lemma trace_pureProj_mul_tau2_mul_perp (φ : ℝ) :
    (pureProj φ * (tau2 * pureProj (φ + Real.pi / 2))).trace = 0 := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, pureProj_perp_mul, Matrix.zero_mul,
    Matrix.trace_zero]

/-- Malus's law for the polarization direction `φ` with arbitrary integrated strength `G`:
`Tr((U(G) (ρ^M_{s₀,θ₀} ⊗ ρ^L_{r₀,φ₀}) U(G)ᵀ) (1 ⊗ E_φ)) = (1 + r₀ cos(2(φ - φ₀))) / 2`. -/
theorem malus_parallel_general (G r φ s₀ θ₀ r₀ φ₀ : ℝ) :
    ((polEvolution G r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) * (polEvolution G r φ)ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ pureProj φ)).trace =
      (1 + r₀ * Real.cos (2 * (φ - φ₀))) / 2 := by
  rw [polEvolution_conj_mixedState_kronecker_general G r φ s₀ θ₀ r₀ φ₀]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, pureProj_mul_self, pureProj_perp_mul, Matrix.kronecker_zero, smul_zero,
    add_zero, Matrix.mul_assoc]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_kronecker,
    mixedState_trace, pureProj_trace, mul_one, trace_pureProj_mul_tau2_mul_pureProj,
    trace_tau2_mul_pureProj, mul_zero, smul_eq_mul, sub_zero, add_zero]

/-- Malus's law for the orthogonal direction `φ + π/2` with arbitrary integrated strength `G`:
`Tr((U(G) (ρ^M_{s₀,θ₀} ⊗ ρ^L_{r₀,φ₀}) U(G)ᵀ) (1 ⊗ E_{φ + π/2})) = (1 - r₀ cos(2(φ - φ₀))) / 2`. -/
theorem malus_perp_general (G r φ s₀ θ₀ r₀ φ₀ : ℝ) :
    ((polEvolution G r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) * (polEvolution G r φ)ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ pureProj (φ + Real.pi / 2))).trace =
      (1 - r₀ * Real.cos (2 * (φ - φ₀))) / 2 := by
  rw [polEvolution_conj_mixedState_kronecker_general G r φ s₀ θ₀ r₀ φ₀]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, pureProj_mul_perp, pureProj_mul_self, Matrix.kronecker_zero, smul_zero,
    zero_add, Matrix.mul_assoc]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_kronecker,
    mixedState_trace, pureProj_trace, mul_one, trace_pureProj_mul_tau2_mul_perp,
    Matrix.kronecker_zero, Matrix.trace_zero, mul_zero, smul_eq_mul, sub_zero, add_zero]

/-- Malus's law along `φ` at post-measurement unit strength `G = 1` (Eq. `pointerphi`). -/
theorem malus_parallel (r φ s₀ θ₀ r₀ φ₀ : ℝ) :
    ((polEvolution 1 r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) * (polEvolution 1 r φ)ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ pureProj φ)).trace =
      (1 + r₀ * Real.cos (2 * (φ - φ₀))) / 2 :=
  malus_parallel_general 1 r φ s₀ θ₀ r₀ φ₀

/-- Malus's law along `φ + π/2` at post-measurement unit strength `G = 1`
(Eq. `pointerphiorth`). -/
theorem malus_perp (r φ s₀ θ₀ r₀ φ₀ : ℝ) :
    ((polEvolution 1 r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState r₀ φ₀) * (polEvolution 1 r φ)ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ pureProj (φ + Real.pi / 2))).trace =
      (1 - r₀ * Real.cos (2 * (φ - φ₀))) / 2 :=
  malus_perp_general 1 r φ s₀ θ₀ r₀ φ₀

/-- Classical Malus's law `cos²(φ - φ₀)` for completely linearly polarized light (`r₀ = 1`). -/
theorem malus_parallel_pure (r φ s₀ θ₀ φ₀ : ℝ) :
    ((polEvolution 1 r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState 1 φ₀) * (polEvolution 1 r φ)ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ pureProj φ)).trace =
      Real.cos (φ - φ₀) ^ 2 := by
  rw [malus_parallel, one_mul, Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (φ - φ₀)]

/-- Classical Malus's law `sin²(φ - φ₀)` for the perpendicular channel when `r₀ = 1`. -/
theorem malus_perp_pure (r φ s₀ θ₀ φ₀ : ℝ) :
    ((polEvolution 1 r φ * (mixedState s₀ θ₀ ⊗ₖ mixedState 1 φ₀) * (polEvolution 1 r φ)ᵀ) *
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ pureProj (φ + Real.pi / 2))).trace =
      Real.sin (φ - φ₀) ^ 2 := by
  rw [malus_perp, one_mul, Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq (φ - φ₀)]

end EvolvedStateAndMalusLaws

end Papers.arxiv_2111_11501
