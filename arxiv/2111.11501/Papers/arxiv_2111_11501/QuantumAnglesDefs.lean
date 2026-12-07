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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum States, Observables, and Mixed Density Matrices in the Euclidean Plane

This module formalizes the basic definitions and identities of Section 3.1 (together with the
rotational action of `τ₂` from Section 3.3) of Beneduci, Frion, and Gazeau,
*Quantum Description of Angles in the Plane* (`arXiv:2111.11501v2`).

## Main declarations

- `pureKet`, `pureProj`: pure quantum state `|φ⟩ = (cos φ, sin φ)ᵀ` in `EuclideanSpace ℝ (Fin 2)`
  and its rank-one orthogonal projector `E_φ = |φ⟩⟨φ|`.
- `sigma1`, `sigma3`, `sigma2C`, `tau2`, `rot2D`, `sigmaAngle`: real Pauli matrices `σ₁`, `σ₃`,
  the rotation generator `τ₂ = -i σ₂`, planar rotation `R(φ)`, and the directional observable
  `σ_φ = cos φ σ₃ + sin φ σ₁ = R(φ) σ₃`, including spectral eigenvalues `{±1}` and
  compatibility with `TauCeti.pauli`.
- `mixedState`: mixed-state real `2 × 2` density matrix
  `ρ_{r,φ} = ((1 + r)/2) E_φ + ((1 - r)/2) E_{φ + π/2} = (1/2) (1 + r σ_{2φ})`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`):
- Figure `\ref{figure quantum states}` and Eq. (3.1): `pureKet`, `pureProj`,
  `pureProj_zero_add_pi_div_two`.
- Eq. (3.2)–(3.3): `pureProj_eq_matrix`, `mixedState`.
- Eq. (3.4): `mixedState_eq_rot2D`, `mixedState_eq_matrix`,
  `mixedState_eq_half_add_sigmaAngle`.
- Eq. (3.5): `sigmaAngle`, `sigmaAngle_eq_rot2D_mul_sigma3`,
  `sigmaAngle_mulVec_half`, `sigmaAngle_mulVec_half_add_pi`, `sigmaAngle_eigenvalue_dichotomy`.
- Eq. (3.15): `mixedState_conj_tau2`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_11501

section PureStates

/-- Pure quantum state `|φ⟩ = (cos φ, sin φ)ᵀ` in the Euclidean plane. -/
noncomputable def pureKet (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

lemma pureKet_def (φ : ℝ) :
    pureKet φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := by rfl

@[simp]
lemma pureKet_zero_idx (φ : ℝ) : pureKet φ 0 = Real.cos φ := by rfl

@[simp]
lemma pureKet_one_idx (φ : ℝ) : pureKet φ 1 = Real.sin φ := by rfl

lemma pureKet_apply (φ : ℝ) (i : Fin 2) :
    pureKet φ i = ![Real.cos φ, Real.sin φ] i := by rfl

/-- The horizontal state `|0⟩ = (1, 0)ᵀ`. -/
lemma pureKet_zero : pureKet 0 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- The vertical state `|π/2⟩ = (0, 1)ᵀ`. -/
lemma pureKet_pi_div_two : pureKet (Real.pi / 2) = EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single]

/-- Decomposition `|φ⟩ = cos φ |0⟩ + sin φ |π/2⟩`. -/
lemma pureKet_eq_cos_smul_add_sin_smul (φ : ℝ) :
    pureKet φ = Real.cos φ • pureKet 0 + Real.sin φ • pureKet (Real.pi / 2) := by
  ext i
  fin_cases i <;> simp

/-- Inner product of two pure orientation states: `⟨φ | ψ⟩ = cos (φ - ψ)`. -/
@[simp]
lemma inner_pureKet (φ ψ : ℝ) :
    ⟪pureKet φ, pureKet ψ⟫_ℝ = Real.cos (φ - ψ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [Real.cos_sub]
  ring

/-- Normalization `‖|φ⟩‖ = 1`. -/
@[simp]
lemma norm_pureKet (φ : ℝ) : ‖pureKet φ‖ = 1 := by
  have hsq : ‖pureKet φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_pureKet, sub_self, Real.cos_zero]
  nlinarith [norm_nonneg (pureKet φ)]

/-- Orthogonality of horizontal and vertical orientations `⟨0 | π/2⟩ = 0`. -/
lemma inner_pureKet_zero_pi_div_two :
    ⟪pureKet 0, pureKet (Real.pi / 2)⟫_ℝ = 0 := by simp

/-- Overlap with horizontal basis `⟨0 | φ⟩ = cos φ`. -/
lemma inner_pureKet_zero (φ : ℝ) : ⟪pureKet 0, pureKet φ⟫_ℝ = Real.cos φ := by simp

/-- Overlap with vertical basis `⟨π/2 | φ⟩ = sin φ`. -/
lemma inner_pureKet_pi_div_two (φ : ℝ) :
    ⟪pureKet (Real.pi / 2), pureKet φ⟫_ℝ = Real.sin φ := by simp [Real.cos_sub]

/-- Periodicity `|φ + 2π⟩ = |φ⟩`. -/
lemma pureKet_add_two_pi (φ : ℝ) : pureKet (φ + 2 * Real.pi) = pureKet φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Half-turn sign flip `|φ + π⟩ = -|φ⟩`. -/
lemma pureKet_add_pi (φ : ℝ) : pureKet (φ + Real.pi) = -pureKet φ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Orthogonal projector `E_φ = |φ⟩⟨φ|` in `M₂(ℝ)`. -/
noncomputable def pureProj (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.vecMulVec (pureKet φ).ofLp (pureKet φ).ofLp

lemma pureProj_def (φ : ℝ) :
    pureProj φ = Matrix.vecMulVec (pureKet φ).ofLp (pureKet φ).ofLp := by rfl

@[simp]
lemma pureProj_apply (φ : ℝ) (i j : Fin 2) :
    pureProj φ i j = (pureKet φ i) * (pureKet φ j) := by rfl

lemma pureProj_eq_matrix (φ : ℝ) :
    pureProj φ =
      !![Real.cos φ ^ 2, Real.cos φ * Real.sin φ;
        Real.cos φ * Real.sin φ, Real.sin φ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, mul_comm]

/-- Action of `E_φ` on `EuclideanSpace ℝ (Fin 2)` as `v ↦ ⟨φ | v⟩ |φ⟩`. -/
lemma pureProj_toEuclideanLin (φ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (pureProj φ).toEuclideanLin v = ⟪pureKet φ, v⟫_ℝ • pureKet φ := by
  ext i
  rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp <;> ring

/-- Projector multiplication `E_φ E_ψ = cos(φ - ψ) |φ⟩⟨ψ|`. -/
lemma pureProj_mul_pureProj (φ ψ : ℝ) :
    pureProj φ * pureProj ψ =
      Real.cos (φ - ψ) • Matrix.vecMulVec (pureKet φ).ofLp (pureKet ψ).ofLp := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.vecMulVec_apply]
  simp only [pureProj_apply, smul_eq_mul]
  have hcos : Real.cos (φ - ψ) =
      Real.cos φ * Real.cos ψ + Real.sin φ * Real.sin ψ := Real.cos_sub φ ψ
  fin_cases i <;> fin_cases j <;> simp [hcos] <;> ring

/-- Idempotence `E_φ² = E_φ`. -/
@[simp]
lemma pureProj_mul_self (φ : ℝ) : pureProj φ * pureProj φ = pureProj φ := by
  rw [pureProj_mul_pureProj, sub_self, Real.cos_zero, one_smul, pureProj_def]

/-- Orthogonality `E_φ E_{φ + π/2} = 0`. -/
@[simp]
lemma pureProj_mul_perp (φ : ℝ) :
    pureProj φ * pureProj (φ + Real.pi / 2) = 0 := by
  rw [pureProj_mul_pureProj, show φ - (φ + Real.pi / 2) = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.cos_pi_div_two, zero_smul]

/-- Symmetry `E_φᵀ = E_φ`. -/
lemma pureProj_isSymm (φ : ℝ) : (pureProj φ).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Hermitian property of `E_φ`. -/
lemma pureProj_isHermitian (φ : ℝ) : (pureProj φ).IsHermitian :=
  pureProj_isSymm φ

/-- Positive semidefiniteness of `E_φ`. -/
lemma pureProj_posSemidef (φ : ℝ) : (pureProj φ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pureProj_isHermitian φ) fun x ↦ ?_
  have h : (star x) ⬝ᵥ (pureProj φ *ᵥ x) =
      (Real.cos φ * x 0 + Real.sin φ * x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, pureProj_apply,
      pureKet_zero_idx, pureKet_one_idx]
    ring
  rw [h]
  exact sq_nonneg _

/-- Unit trace `Tr(E_φ) = 1`. -/
@[simp]
lemma pureProj_trace (φ : ℝ) : (pureProj φ).trace = 1 := by
  rw [Matrix.trace_fin_two]
  simpa [sq] using Real.cos_sq_add_sin_sq φ

/-- Every pure-state projector `E_φ` is a real density matrix. -/
theorem pureProj_isDensityMatrix (φ : ℝ) : (pureProj φ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨pureProj_posSemidef φ, pureProj_trace φ⟩

/-- Resolution of the identity `E_φ + E_{φ + π/2} = I₂`. -/
lemma pureProj_add_pi_div_two (φ : ℝ) :
    pureProj φ + pureProj (φ + Real.pi / 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureProj_eq_matrix, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.cos_sq_add_sin_sq] <;> ring

/-- Resolution of the identity in the standard basis `|0⟩⟨0| + |π/2⟩⟨π/2| = I₂`. -/
theorem pureProj_zero_add_pi_div_two :
    pureProj 0 + pureProj (Real.pi / 2) = 1 := by
  simpa using pureProj_add_pi_div_two 0

/-- `π`-periodicity of orientation projectors `E_{φ + π} = E_φ`. -/
lemma pureProj_add_pi (φ : ℝ) : pureProj (φ + Real.pi) = pureProj φ := by
  ext i j
  simp [pureKet_add_pi]

end PureStates

section PauliAndRotations

/-- First real Pauli matrix `σ₁ = !![0, 1; 1, 0]`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Third real Pauli matrix `σ₃ = !![1, 0; 0, -1]`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Second complex Pauli matrix `σ₂ = !![0, -i; i, 0]`. -/
def sigma2C : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Real antisymmetric generator of planar rotations `τ₂ = !![0, -1; 1, 0] = -i σ₂`. -/
def tau2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

lemma sigma1_def : sigma1 = !![0, 1; 1, 0] := by rfl
lemma sigma3_def : sigma3 = !![1, 0; 0, -1] := by rfl
lemma sigma2C_def : sigma2C = !![0, -Complex.I; Complex.I, 0] := by rfl
lemma tau2_def : tau2 = !![0, -1; 1, 0] := by rfl

@[simp] lemma sigma1_00 : sigma1 0 0 = 0 := by rfl
@[simp] lemma sigma1_01 : sigma1 0 1 = 1 := by rfl
@[simp] lemma sigma1_10 : sigma1 1 0 = 1 := by rfl
@[simp] lemma sigma1_11 : sigma1 1 1 = 0 := by rfl

@[simp] lemma sigma3_00 : sigma3 0 0 = 1 := by rfl
@[simp] lemma sigma3_01 : sigma3 0 1 = 0 := by rfl
@[simp] lemma sigma3_10 : sigma3 1 0 = 0 := by rfl
@[simp] lemma sigma3_11 : sigma3 1 1 = -1 := by rfl

@[simp] lemma tau2_00 : tau2 0 0 = 0 := by rfl
@[simp] lemma tau2_01 : tau2 0 1 = -1 := by rfl
@[simp] lemma tau2_10 : tau2 1 0 = 1 := by rfl
@[simp] lemma tau2_11 : tau2 1 1 = 0 := by rfl

@[simp]
lemma tau2_transpose : tau2ᵀ = -tau2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma tau2_sq : tau2 * tau2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma sigma1_sq : sigma1 * sigma1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma sigma3_sq : sigma3 * sigma3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Commutation relations `[σ₃, σ₁] = -2 τ₂` via `σ₃ σ₁ = -τ₂`. -/
lemma sigma3_mul_sigma1 : sigma3 * sigma1 = -tau2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma sigma1_mul_sigma3 : sigma1 * sigma3 = tau2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma tau2_complex_eq :
    tau2.map Complex.ofReal = -Complex.I • sigma2C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigma2C_def]

/-- Planar rotation matrix `R(φ) = !![cos φ, -sin φ; sin φ, cos φ]`. -/
noncomputable def rot2D (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

lemma rot2D_def (φ : ℝ) :
    rot2D φ = !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] := by rfl

@[simp] lemma rot2D_00 (φ : ℝ) : rot2D φ 0 0 = Real.cos φ := by rfl
@[simp] lemma rot2D_01 (φ : ℝ) : rot2D φ 0 1 = -Real.sin φ := by rfl
@[simp] lemma rot2D_10 (φ : ℝ) : rot2D φ 1 0 = Real.sin φ := by rfl
@[simp] lemma rot2D_11 (φ : ℝ) : rot2D φ 1 1 = Real.cos φ := by rfl

@[simp]
lemma rot2D_zero : rot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma rot2D_transpose (φ : ℝ) : (rot2D φ)ᵀ = rot2D (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]

lemma rot2D_mul (φ ψ : ℝ) : rot2D φ * rot2D ψ = rot2D (φ + ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot2D_mul_transpose (φ : ℝ) : rot2D φ * (rot2D φ)ᵀ = 1 := by
  rw [rot2D_transpose, rot2D_mul, add_neg_cancel, rot2D_zero]

lemma rot2D_transpose_mul (φ : ℝ) : (rot2D φ)ᵀ * rot2D φ = 1 := by
  rw [rot2D_transpose, rot2D_mul, neg_add_cancel, rot2D_zero]

lemma rot2D_mem_orthogonalGroup (φ : ℝ) :
    rot2D φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using rot2D_transpose_mul φ

lemma rot2D_det (φ : ℝ) : (rot2D φ).det = 1 := by
  rw [rot2D_def, Matrix.det_fin_two_of]
  linarith [Real.cos_sq_add_sin_sq φ]

lemma rot2D_mulVec_pureKet (θ φ : ℝ) :
    rot2D θ *ᵥ (pureKet φ).ofLp = (pureKet (φ + θ)).ofLp := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Real.cos_add, Real.sin_add] <;> ring

lemma rot2D_mulVec_pureKet_zero (φ : ℝ) :
    rot2D φ *ᵥ (pureKet 0).ofLp = (pureKet φ).ofLp := by
  simpa using rot2D_mulVec_pureKet φ 0

lemma rot2D_conj_pureProj (θ φ : ℝ) :
    rot2D θ * pureProj φ * rot2D (-θ) = pureProj (φ + θ) := by
  rw [← rot2D_transpose, pureProj_def, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, rot2D_mulVec_pureKet]
  rfl

/-- Directional Pauli observable `σ_φ = cos φ σ₃ + sin φ σ₁`. -/
noncomputable def sigmaAngle (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos φ • sigma3 + Real.sin φ • sigma1

lemma sigmaAngle_def (φ : ℝ) :
    sigmaAngle φ = Real.cos φ • sigma3 + Real.sin φ • sigma1 := by rfl

lemma sigmaAngle_eq_matrix (φ : ℝ) :
    sigmaAngle φ =
      !![Real.cos φ, Real.sin φ; Real.sin φ, -Real.cos φ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaAngle_def]

@[simp] lemma sigmaAngle_00 (φ : ℝ) : sigmaAngle φ 0 0 = Real.cos φ := by
  simp [sigmaAngle_eq_matrix]

@[simp] lemma sigmaAngle_01 (φ : ℝ) : sigmaAngle φ 0 1 = Real.sin φ := by
  simp [sigmaAngle_eq_matrix]

@[simp] lemma sigmaAngle_10 (φ : ℝ) : sigmaAngle φ 1 0 = Real.sin φ := by
  simp [sigmaAngle_eq_matrix]

@[simp] lemma sigmaAngle_11 (φ : ℝ) : sigmaAngle φ 1 1 = -Real.cos φ := by
  simp [sigmaAngle_eq_matrix]

/-- Compatibility of `sigmaAngle` with `TauCeti.pauli`. -/
theorem map_ofReal_sigmaAngle_eq_pauli (φ : ℝ) :
    (sigmaAngle φ).map Complex.ofReal = TauCeti.pauli ![Real.sin φ, 0, Real.cos φ] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-- Factorization `σ_φ = R(φ) σ₃`. -/
lemma sigmaAngle_eq_rot2D_mul_sigma3 (φ : ℝ) :
    sigmaAngle φ = rot2D φ * sigma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Action of rotation on the right: `σ_φ R(ψ) = σ_{φ - ψ}`. -/
lemma sigmaAngle_mul_rot2D (φ ψ : ℝ) :
    sigmaAngle φ * rot2D ψ = sigmaAngle (φ - ψ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sub, Real.sin_sub] <;> ring

/-- Action of rotation on the left: `R(ψ) σ_φ = σ_{φ + ψ}`. -/
lemma rot2D_mul_sigmaAngle (ψ φ : ℝ) :
    rot2D ψ * sigmaAngle φ = sigmaAngle (φ + ψ) := by
  rw [sigmaAngle_eq_rot2D_mul_sigma3, ← Matrix.mul_assoc, rot2D_mul,
    add_comm ψ φ, ← sigmaAngle_eq_rot2D_mul_sigma3]

lemma sigmaAngle_isSymm (φ : ℝ) : (sigmaAngle φ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma sigmaAngle_sq (φ : ℝ) : sigmaAngle φ * sigmaAngle φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq] <;> ring

@[simp]
lemma sigmaAngle_trace (φ : ℝ) : (sigmaAngle φ).trace = 0 := by
  simp [Matrix.trace_fin_two]

@[simp]
lemma sigmaAngle_det (φ : ℝ) : (sigmaAngle φ).det = -1 := by
  rw [sigmaAngle_eq_matrix, Matrix.det_fin_two_of]
  linarith [Real.cos_sq_add_sin_sq φ]

/-- Positive eigenvector `σ_φ |φ/2⟩ = |φ/2⟩`. -/
theorem sigmaAngle_mulVec_half (φ : ℝ) :
    sigmaAngle φ *ᵥ (pureKet (φ / 2)).ofLp = (pureKet (φ / 2)).ofLp := by
  ext i
  have hcos : Real.cos φ = Real.cos (φ / 2) * Real.cos (φ / 2) -
      Real.sin (φ / 2) * Real.sin (φ / 2) := by
    have h := Real.cos_add (φ / 2) (φ / 2)
    rwa [show φ / 2 + φ / 2 = φ by ring] at h
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have h := Real.sin_add (φ / 2) (φ / 2)
    rw [show φ / 2 + φ / 2 = φ by ring] at h
    linarith
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos, hsin]
    linear_combination Real.cos (φ / 2) * Real.cos_sq_add_sin_sq (φ / 2)
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos, hsin]
    linear_combination Real.sin (φ / 2) * Real.cos_sq_add_sin_sq (φ / 2)

/-- Negative eigenvector `σ_φ |(φ + π)/2⟩ = -|(φ + π)/2⟩`. -/
theorem sigmaAngle_mulVec_half_add_pi (φ : ℝ) :
    sigmaAngle φ *ᵥ (pureKet ((φ + Real.pi) / 2)).ofLp =
      -(pureKet ((φ + Real.pi) / 2)).ofLp := by
  ext i
  have hcos_p : Real.cos ((φ + Real.pi) / 2) = -Real.sin (φ / 2) := by
    rw [show (φ + Real.pi) / 2 = φ / 2 + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
  have hsin_p : Real.sin ((φ + Real.pi) / 2) = Real.cos (φ / 2) := by
    rw [show (φ + Real.pi) / 2 = φ / 2 + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  have hcos : Real.cos φ = Real.cos (φ / 2) * Real.cos (φ / 2) -
      Real.sin (φ / 2) * Real.sin (φ / 2) := by
    have h := Real.cos_add (φ / 2) (φ / 2)
    rwa [show φ / 2 + φ / 2 = φ by ring] at h
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have h := Real.sin_add (φ / 2) (φ / 2)
    rw [show φ / 2 + φ / 2 = φ by ring] at h
    linarith
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos_p, hsin_p, hcos, hsin]
    linear_combination Real.sin (φ / 2) * Real.cos_sq_add_sin_sq (φ / 2)
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos_p, hsin_p, hcos, hsin]
    linear_combination -Real.cos (φ / 2) * Real.cos_sq_add_sin_sq (φ / 2)

/-- Every eigenvalue of `σ_φ` is `1` or `-1`. -/
theorem sigmaAngle_eigenvalue_dichotomy (φ μ : ℝ)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) (heig : sigmaAngle φ *ᵥ v = μ • v) :
    μ = 1 ∨ μ = -1 := by
  have hsq : sigmaAngle φ *ᵥ (sigmaAngle φ *ᵥ v) = (μ * μ) • v := by
    rw [heig, Matrix.mulVec_smul, heig, smul_smul]
  rw [Matrix.mulVec_mulVec, sigmaAngle_sq, Matrix.one_mulVec] at hsq
  have hdiff : (μ ^ 2 - 1) • v = 0 := by
    rw [sub_smul, one_smul, pow_two]
    exact sub_eq_zero.mpr hsq.symm
  rcases smul_eq_zero.mp hdiff with hμ | hv0
  · have : (μ - 1) * (μ + 1) = 0 := by linear_combination hμ
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · exact absurd hv0 hv

end PauliAndRotations

section MixedStates

/-- Mixed state `ρ_{r,φ} = ((1 + r)/2) E_φ + ((1 - r)/2) E_{φ + π/2}` in `M₂(ℝ)`. -/
noncomputable def mixedState (r φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 + r) / 2) • pureProj φ + ((1 - r) / 2) • pureProj (φ + Real.pi / 2)

lemma mixedState_def (r φ : ℝ) :
    mixedState r φ =
      ((1 + r) / 2) • pureProj φ + ((1 - r) / 2) • pureProj (φ + Real.pi / 2) := by rfl

/-- Explicit matrix entries of `ρ_{r,φ}`. -/
theorem mixedState_eq_matrix (r φ : ℝ) :
    mixedState r φ =
      !![1 / 2 + r / 2 * Real.cos (2 * φ), r / 2 * Real.sin (2 * φ);
        r / 2 * Real.sin (2 * φ), 1 / 2 - r / 2 * Real.cos (2 * φ)] := by
  ext i j
  have hcos2 : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := by
    rw [two_mul, Real.cos_add, sq, sq]
  have hsin2 : Real.sin (2 * φ) = 2 * Real.cos φ * Real.sin φ := by
    rw [two_mul, Real.sin_add]; ring
  fin_cases i <;> fin_cases j <;>
    simp [mixedState_def, pureProj_eq_matrix, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, hcos2, hsin2] <;>
    nlinarith [Real.cos_sq_add_sin_sq φ]

@[simp]
lemma mixedState_00 (r φ : ℝ) :
    mixedState r φ 0 0 = 1 / 2 + r / 2 * Real.cos (2 * φ) := by
  rw [mixedState_eq_matrix]; rfl

@[simp]
lemma mixedState_01 (r φ : ℝ) :
    mixedState r φ 0 1 = r / 2 * Real.sin (2 * φ) := by
  rw [mixedState_eq_matrix]; rfl

@[simp]
lemma mixedState_10 (r φ : ℝ) :
    mixedState r φ 1 0 = r / 2 * Real.sin (2 * φ) := by
  rw [mixedState_eq_matrix]; rfl

@[simp]
lemma mixedState_11 (r φ : ℝ) :
    mixedState r φ 1 1 = 1 / 2 - r / 2 * Real.cos (2 * φ) := by
  rw [mixedState_eq_matrix]; rfl

/-- Representation `ρ_{r,φ} = (1/2) (I₂ + r σ_{2φ})`. -/
theorem mixedState_eq_half_add_sigmaAngle (r φ : ℝ) :
    mixedState r φ = (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + r • sigmaAngle (2 * φ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Representation `ρ_{r,φ} = (1/2) I₂ + (r/2) R(φ) σ₃ R(-φ)`. -/
theorem mixedState_eq_rot2D (r φ : ℝ) :
    mixedState r φ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (r / 2) • (rot2D φ * sigma3 * rot2D (-φ)) := by
  have h : rot2D φ * sigma3 * rot2D (-φ) = sigmaAngle (2 * φ) := by
    rw [← sigmaAngle_eq_rot2D_mul_sigma3, sigmaAngle_mul_rot2D]
    ring_nf
  rw [h, mixedState_eq_half_add_sigmaAngle, smul_add, smul_smul]
  ring_nf

lemma mixedState_isSymm (r φ : ℝ) : (mixedState r φ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma mixedState_trace (r φ : ℝ) : (mixedState r φ).trace = 1 := by
  rw [Matrix.trace_fin_two]; simp; ring

lemma mixedState_det (r φ : ℝ) : (mixedState r φ).det = (1 - r ^ 2) / 4 := by
  rw [mixedState_eq_matrix, Matrix.det_fin_two_of]
  nlinarith [Real.cos_sq_add_sin_sq (2 * φ)]

lemma mixedState_posSemidef {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ : ℝ) :
    (mixedState r φ).PosSemidef := by
  have h1 : 0 ≤ (1 + r) / 2 := by linarith
  have h2 : 0 ≤ (1 - r) / 2 := by linarith
  exact ((pureProj_posSemidef φ).smul h1).add ((pureProj_posSemidef (φ + Real.pi / 2)).smul h2)

/-- Every `ρ_{r,φ}` with `0 ≤ r ≤ 1` is a real density matrix. -/
theorem mixedState_isDensityMatrix {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ : ℝ) :
    (mixedState r φ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨mixedState_posSemidef hr0 hr1 φ, mixedState_trace r φ⟩

@[simp]
lemma mixedState_zero_left (φ : ℝ) :
    mixedState 0 φ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma mixedState_one_left (φ : ℝ) : mixedState 1 φ = pureProj φ := by
  simp [mixedState_def]

lemma mixedState_add_pi (r φ : ℝ) : mixedState r (φ + Real.pi) = mixedState r φ := by
  ext i j
  have hcos : Real.cos (2 * (φ + Real.pi)) = Real.cos (2 * φ) := by
    rw [mul_add, Real.cos_add_two_pi]
  have hsin : Real.sin (2 * (φ + Real.pi)) = Real.sin (2 * φ) := by
    rw [mul_add, Real.sin_add_two_pi]
  fin_cases i <;> fin_cases j <;> simp [hcos, hsin]

/-- Rotation conjugation `R(θ) ρ_{r,φ} R(-θ) = ρ_{r, φ + θ}`. -/
lemma mixedState_conj_rot2D (r θ φ : ℝ) :
    rot2D θ * mixedState r φ * rot2D (-θ) = mixedState r (φ + θ) := by
  rw [mixedState_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, rot2D_conj_pureProj, rot2D_conj_pureProj,
    show φ + Real.pi / 2 + θ = (φ + θ) + Real.pi / 2 by ring, ← mixedState_def]

/-- Action of `τ₂`: `τ₂ ρ_{s,θ} τ₂⁻¹ = -τ₂ ρ_{s,θ} τ₂ = ρ_{s, θ + π/2}` (Eq. `tau2act`). -/
theorem mixedState_conj_tau2 (s θ : ℝ) :
    tau2 * mixedState s θ * (-tau2) = mixedState s (θ + Real.pi / 2) := by
  have htau : tau2 = rot2D (Real.pi / 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hneg : -tau2 = rot2D (-(Real.pi / 2)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg]
  calc tau2 * mixedState s θ * (-tau2)
      = rot2D (Real.pi / 2) * mixedState s θ * rot2D (-(Real.pi / 2)) := by rw [hneg, htau]
    _ = mixedState s (θ + Real.pi / 2) := mixedState_conj_rot2D s (Real.pi / 2) θ

end MixedStates

end Papers.arxiv_2111_11501

end
