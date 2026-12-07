module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.SkyrmeModel
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.Analysis.Matrix.CauchyBinetMinors
import PaperLib.Analysis.Matrix.ContinuumStrain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Support
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# `SU(2)` Chiral Bridge, Metric Strain Invariants, Radial Decomposition, and Field Equations

Formalization of the remaining structural results of Section 2 (eq. (76)–(125) and (151)–(155))
from Fadhilla–Gunara–Atmaja (`arXiv:2108.08694v3`), proved under standard Lean axioms:

- **3+1 `SU(2)` chiral field bridge** (eq. (76)–(82)): Pauli matrices `pauliMatrix`, chiral field
  `su2ChiralField`, equivalence with `Matrix.specialUnitaryGroup (Fin 2) ℂ` on the unit 3-sphere,
  realness of the left-invariant chiral current `su2Current`, and the Manton strain-invariant
  identities for `su2CurrentReal` and `skyrmeFieldStrength`.
- **Metric-weighted antisymmetric Skyrme terms** (eq. (98), (102)): `skyrmeTermAntisymMetric`,
  reduction to `skyrmeTermAntisym n (weightedJacobian J gInv)` and elementary symmetric polynomials
  of the metric-weighted strain tensor eigenvalues.
- **Repaired radial-angular strain decomposition** (eq. (151) repaired): exact decomposition of
  `Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x)` into the radial map's
  `M` tensor and the rank-1 projection `x_i x_j / ‖x‖²` (noting the paper's `x̃_i x̃_j / r²` slip),
  together with Euler's homogeneity theorem for radially constant `n`.
- **Topological charge density determinant identity** (eq. (112)): `(topologicalChargeDensity φ x)²`
  equals `(Matrix.rightCauchyGreen (skyrmeJacobian φ x)).det`.
- **Euler–Lagrange derivative and cofactor tensor** (eq. (117) → (122)): exact variational
  derivative `skyrmeTermAntisymDeriv n J b k` equals
  `2 * n / (n! * (d - n)!) * ∑ i, J b i * skyrmeCofactorH n d (Jᵀ * J) i k` for all
  `1 ≤ n ≤ d` and arbitrary `J`.
-/

public section

namespace Papers.arxiv_2108_08694

open Finset
open scoped Matrix InnerProductSpace ComplexConjugate Quaternion

/-! ### 1. 3+1 `SU(2)` Chiral Field Bridge and Manton Invariants -/

section SU2ChiralBridge

/-- The three Pauli matrices `σ₁, σ₂, σ₃ : Matrix (Fin 2) (Fin 2) ℂ` via `TauCeti.pauli`. -/
def pauliMatrix (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

/-- Definitional equation for `pauliMatrix`. -/
theorem pauliMatrix_def (a : Fin 3) : pauliMatrix a = TauCeti.pauli (Pi.single a 1) := by rfl

/-- Explicit matrix entries of `pauliMatrix 0` (`σ₁`). -/
theorem pauliMatrix_zero : pauliMatrix 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply]

/-- Explicit matrix entries of `pauliMatrix 1` (`σ₂`). -/
theorem pauliMatrix_one : pauliMatrix 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply]

/-- Explicit matrix entries of `pauliMatrix 2` (`σ₃`). -/
theorem pauliMatrix_two : pauliMatrix 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix_def, TauCeti.pauli_apply]

/-- Every Pauli matrix is Hermitian. -/
theorem isHermitian_pauliMatrix (a : Fin 3) : (pauliMatrix a).IsHermitian :=
  TauCeti.isHermitian_pauli (Pi.single a 1)

/-- Conjugate transpose of a Pauli matrix equals itself. -/
@[simp]
theorem conjTranspose_pauliMatrix (a : Fin 3) : (pauliMatrix a)ᴴ = pauliMatrix a :=
  (isHermitian_pauliMatrix a).eq

/-- Every Pauli matrix has trace zero. -/
@[simp]
theorem trace_pauliMatrix (a : Fin 3) : (pauliMatrix a).trace = 0 :=
  TauCeti.trace_pauli (Pi.single a 1)

/-- Squaring a Pauli matrix yields the identity matrix `1`. -/
@[simp]
theorem pauliMatrix_mul_self (a : Fin 3) : pauliMatrix a * pauliMatrix a = 1 := by
  rw [pauliMatrix_def, TauCeti.pauli_mul_self]
  have hdot : (Pi.single a (1 : ℝ)) ⬝ᵥ (Pi.single a (1 : ℝ)) = 1 := by
    fin_cases a <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, Complex.ofReal_one, one_smul]

/-- `pauliMatrix a ^ 2 = 1`. -/
@[simp]
theorem pauliMatrix_sq (a : Fin 3) : pauliMatrix a ^ 2 = 1 := by rw [sq, pauliMatrix_mul_self]

private lemma single_cross_single_apply (a b c : Fin 3) :
    ((Pi.single a (1 : ℝ) ⨯₃ Pi.single b 1) c) =
      Matrix.det ![Pi.single a (1 : ℝ), Pi.single b 1, Pi.single c 1] := by
  have h1 : ((Pi.single a (1 : ℝ) ⨯₃ Pi.single b 1) c) =
      (Pi.single c (1 : ℝ)) ⬝ᵥ (Pi.single a 1 ⨯₃ Pi.single b 1) := by
    rw [single_dotProduct, one_mul]
  rw [h1, triple_product_permutation, triple_product_eq_det]

/-- Pauli matrix multiplication rule `σ_a * σ_b = δ_{ab} I + i ∑_c ε_{abc} σ_c`. -/
theorem pauliMatrix_mul_pauliMatrix (a b : Fin 3) :
    pauliMatrix a * pauliMatrix b =
      (if a = b then (1 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • ∑ c : Fin 3,
          ((Matrix.det ![Pi.single a (1 : ℝ), Pi.single b 1, Pi.single c 1] : ℝ) : ℂ) •
            pauliMatrix c := by
  rw [pauliMatrix_def, pauliMatrix_def, TauCeti.pauli_mul_pauli]
  have hdot : ((Pi.single a (1 : ℝ) ⬝ᵥ Pi.single b 1 : ℝ) : ℂ) = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> simp [dotProduct, Fin.sum_univ_three]
  have hvec : (Pi.single a (1 : ℝ) ⨯₃ Pi.single b 1) =
      ∑ c : Fin 3,
        Matrix.det ![Pi.single a (1 : ℝ), Pi.single b 1, Pi.single c 1] • Pi.single c (1 : ℝ) := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single c]
    · simp [single_cross_single_apply]
    · intro x _ hxc; simp [Ne.symm hxc]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), r • M = (r : ℂ) • M := fun r M ↦ by
    ext i j; simp [Complex.real_smul]
  rw [hdot, hvec, map_sum]
  simp only [map_smul, ← pauliMatrix_def, Finset.smul_sum, hsmul, smul_smul]

/-- `SU(2)`-valued chiral field `U(φ) = φ⁰ I + i (φ¹ σ₁ + φ² σ₂ + φ³ σ₃)` (eq. (79)). -/
noncomputable def su2ChiralField (φ : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (φ 0 : ℂ) • 1 +
    Complex.I • ((φ 1 : ℂ) • pauliMatrix 0 + (φ 2 : ℂ) • pauliMatrix 1 +
      (φ 3 : ℂ) • pauliMatrix 2)

/-- Definitional equation for `su2ChiralField`. -/
theorem su2ChiralField_def (φ : Fin 4 → ℝ) :
    su2ChiralField φ = (φ 0 : ℂ) • 1 +
      Complex.I • ((φ 1 : ℂ) • pauliMatrix 0 + (φ 2 : ℂ) • pauliMatrix 1 +
        (φ 3 : ℂ) • pauliMatrix 2) := by rfl

private def vec4Tail (φ : Fin 4 → ℝ) : Fin 3 → ℝ := ![φ 1, φ 2, φ 3]

private lemma pauli_vec4Tail (φ : Fin 4 → ℝ) :
    TauCeti.pauli (vec4Tail φ) =
      (φ 1 : ℂ) • pauliMatrix 0 + (φ 2 : ℂ) • pauliMatrix 1 + (φ 3 : ℂ) • pauliMatrix 2 := by
  have hvec : vec4Tail φ = φ 1 • Pi.single 0 1 + φ 2 • Pi.single 1 1 + φ 3 • Pi.single 2 1 := by
    ext a; fin_cases a <;> simp [vec4Tail]
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), r • M = (r : ℂ) • M := fun r M ↦ by
    ext i j; simp [Complex.real_smul]
  rw [hvec, map_add, map_add, map_smul, map_smul, map_smul,
    ← pauliMatrix_def 0, ← pauliMatrix_def 1, ← pauliMatrix_def 2, hsmul, hsmul, hsmul]

/-- Expression of `su2ChiralField` via `TauCeti.pauli`. -/
theorem su2ChiralField_eq_pauli (φ : Fin 4 → ℝ) :
    su2ChiralField φ = (φ 0 : ℂ) • 1 + Complex.I • TauCeti.pauli ![φ 1, φ 2, φ 3] := by
  rw [su2ChiralField_def, ← pauli_vec4Tail φ]; rfl

/-- Embedding identification between `su2ChiralField φ` and `Quaternion.toComplexMatrix`. -/
theorem su2ChiralField_eq_toComplexMatrix (φ : Fin 4 → ℝ) :
    su2ChiralField φ = Quaternion.toComplexMatrix ⟨φ 0, φ 3, φ 2, φ 1⟩ := by
  rw [su2ChiralField_eq_pauli, Quaternion.toComplexMatrix_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, Complex.ext_iff]

/-- `su2ChiralField φ` lies in `SU(2)` if and only if `∑ a, φ a ^ 2 = 1`. -/
theorem su2ChiralField_mem_specialUnitaryGroup_iff (φ : Fin 4 → ℝ) :
    su2ChiralField φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ∑ a : Fin 4, φ a ^ 2 = 1 := by
  rw [su2ChiralField_eq_toComplexMatrix]
  let q : ℍ[ℝ] := ⟨φ 0, φ 3, φ 2, φ 1⟩
  have hnorm : Quaternion.normSq q = ∑ a : Fin 4, φ a ^ 2 := by
    rw [Quaternion.normSq_def', Fin.sum_univ_four]; dsimp [q]; ring
  constructor
  · intro hmem
    have hdet : (Quaternion.toComplexMatrix q).det = 1 :=
      (Matrix.mem_specialUnitaryGroup_iff.mp hmem).2
    rw [Quaternion.det_toComplexMatrix, hnorm, ← Complex.ofReal_one, Complex.ofReal_inj] at hdet
    exact hdet
  · intro hsum
    refine Quaternion.mem_specialUnitaryGroup_toComplexMatrix ?_
    rwa [Quaternion.mem_unitary_iff_normSq_eq_one, hnorm]

/-- Left-invariant chiral current `ℬ_i^a = (1 / (2i)) Tr(U† σ^a ∂_i U)` (eq. (79)). -/
noncomputable def su2Current
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) : ℂ :=
  (1 / (2 * Complex.I)) *
    Matrix.trace
      ((su2ChiralField (fun k ↦ φ x k))ᴴ * pauliMatrix a *
        su2ChiralField (fun k ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) k))

/-- Definitional equation for `su2Current`. -/
theorem su2Current_def
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) :
    su2Current φ x i a =
      (1 / (2 * Complex.I)) *
        Matrix.trace
          ((su2ChiralField (fun k ↦ φ x k))ᴴ * pauliMatrix a *
            su2ChiralField (fun k ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) k)) := by rfl

/-- Real chiral current vector `su2CurrentReal φ x i a = (su2Current φ x i a).re`. -/
noncomputable def su2CurrentReal
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) : ℝ :=
  (su2Current φ x i a).re

/-- Definitional equation for `su2CurrentReal`. -/
theorem su2CurrentReal_def
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) :
    su2CurrentReal φ x i a = (su2Current φ x i a).re := by rfl

private lemma trace_su2ChiralField_conjTranspose_mul_pauli_mul (u v : Fin 4 → ℝ) (a : Fin 3) :
    (1 / (2 * Complex.I)) *
        Matrix.trace ((su2ChiralField u)ᴴ * pauliMatrix a * su2ChiralField v) =
      ((u 0 * v a.succ - v 0 * u a.succ + (vec4Tail v ⨯₃ vec4Tail u) a : ℝ) : ℂ) := by
  rw [su2ChiralField_eq_pauli u, su2ChiralField_eq_pauli v, pauliMatrix_def a]
  set uvec : Fin 3 → ℝ := ![u 1, u 2, u 3]
  set vvec : Fin 3 → ℝ := ![v 1, v 2, v 3]
  set ea : Fin 3 → ℝ := Pi.single a 1
  have hUstar :
      ((u 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Complex.I • TauCeti.pauli uvec)ᴴ =
        (u 0 : ℂ) • 1 - Complex.I • TauCeti.pauli uvec := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply, sub_eq_add_neg]
  have hright :
      TauCeti.pauli ea * ((v 0 : ℂ) • 1 + Complex.I • TauCeti.pauli vvec) =
        (Complex.I * ((ea ⬝ᵥ vvec : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (v 0 : ℂ) • TauCeti.pauli ea - TauCeti.pauli (ea ⨯₃ vvec) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      TauCeti.pauli_mul_pauli ea vvec, smul_add, smul_smul, smul_smul, Complex.I_mul_I,
      neg_one_smul]; abel
  have hprod :
      ((u 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • TauCeti.pauli uvec) *
          ((Complex.I * ((ea ⬝ᵥ vvec : ℝ) : ℂ)) • 1 +
            (v 0 : ℂ) • TauCeti.pauli ea - TauCeti.pauli (ea ⨯₃ vvec)) =
        ((u 0 : ℂ) * (Complex.I * ((ea ⬝ᵥ vvec : ℝ) : ℂ))) • 1 +
          (u 0 : ℂ) • ((v 0 : ℂ) • TauCeti.pauli ea - TauCeti.pauli (ea ⨯₃ vvec)) -
          (Complex.I * (Complex.I * ((ea ⬝ᵥ vvec : ℝ) : ℂ))) • TauCeti.pauli uvec -
          Complex.I • (TauCeti.pauli uvec *
            ((v 0 : ℂ) • TauCeti.pauli ea - TauCeti.pauli (ea ⨯₃ vvec))) := by
    simp only [sub_mul, mul_sub, mul_add, smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_mul_assoc]; abel
  rw [hUstar, Matrix.mul_assoc, hright, hprod, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Matrix.trace_sub, Matrix.trace_smul, TauCeti.trace_pauli,
    TauCeti.trace_pauli, TauCeti.trace_pauli, smul_zero, sub_zero, smul_zero, smul_zero,
    add_zero, sub_zero, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    TauCeti.trace_pauli_mul_pauli, TauCeti.trace_pauli_mul_pauli]
  have hea_dot_v : ea ⬝ᵥ vvec = v a.succ := by
    fin_cases a <;> simp [ea, vvec, dotProduct, Fin.sum_univ_three]
  have hu_dot_ea : uvec ⬝ᵥ ea = u a.succ := by
    fin_cases a <;> simp [ea, uvec, dotProduct, Fin.sum_univ_three]
  have hu_dot_cross : uvec ⬝ᵥ (ea ⨯₃ vvec) = (vvec ⨯₃ uvec) a := by
    fin_cases a <;> simp [ea, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring
  rw [hea_dot_v, hu_dot_ea, hu_dot_cross]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, uvec, vvec, vec4Tail]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]; push_cast; ring

/-- The chiral current `su2Current φ x i a` always has zero imaginary part. -/
theorem su2Current_im_eq_zero
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) : (su2Current φ x i a).im = 0 := by
  rw [su2Current_def, trace_su2ChiralField_conjTranspose_mul_pauli_mul, Complex.ofReal_im]

/-- Every `su2Current φ x i a` equals `(su2CurrentReal φ x i a : ℂ)`. -/
theorem su2Current_eq_ofReal
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) :
    su2Current φ x i a = (su2CurrentReal φ x i a : ℂ) :=
  Complex.ext rfl (su2Current_im_eq_zero φ x i a)

private lemma su2CurrentReal_eq_vec (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i a : Fin 3) :
    su2CurrentReal φ x i a =
      φ x 0 * fderiv ℝ φ x (EuclideanSpace.single i 1) a.succ -
        fderiv ℝ φ x (EuclideanSpace.single i 1) 0 * φ x a.succ +
          (vec4Tail (fun k ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) k) ⨯₃
            vec4Tail (fun k ↦ φ x k)) a := by
  rw [su2CurrentReal_def, su2Current_def, trace_su2ChiralField_conjTranspose_mul_pauli_mul,
    Complex.ofReal_re]

/-- Whenever `‖φ x‖² = 1` and `⟪φ x, ∂_i φ x⟫ = 0`, the inner product of chiral currents
`∑ a, ℬ_i^a ℬ_j^a` equals the `(i, j)` entry of the right Cauchy–Green strain tensor `Jᵀ J`. -/
theorem sum_su2CurrentReal_mul_eq_rightCauchyGreen
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hsphere : ‖φ x‖ ^ 2 = 1)
    (horth : ∀ m : Fin 3, ⟪φ x, fderiv ℝ φ x (EuclideanSpace.single m 1)⟫_ℝ = 0)
    (i j : Fin 3) :
    ∑ a : Fin 3, su2CurrentReal φ x i a * su2CurrentReal φ x j a =
      Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j := by
  set u : Fin 4 → ℝ := fun k ↦ φ x k
  set p : Fin 4 → ℝ := fun k ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) k
  set r : Fin 4 → ℝ := fun k ↦ fderiv ℝ φ x (EuclideanSpace.single j 1) k
  have hu2 : u 0 ^ 2 + vec4Tail u ⬝ᵥ vec4Tail u = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_four] at hsphere
    simp only [RCLike.inner_apply, conj_trivial] at hsphere
    simp [u, vec4Tail, dotProduct, Fin.sum_univ_three]; linarith
  have hup : u 0 * p 0 + vec4Tail u ⬝ᵥ vec4Tail p = 0 := by
    have hi := horth i
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hi
    simp only [RCLike.inner_apply, conj_trivial] at hi
    simp [u, p, vec4Tail, dotProduct, Fin.sum_univ_three]; linarith
  have hur : u 0 * r 0 + vec4Tail u ⬝ᵥ vec4Tail r = 0 := by
    have hj := horth j
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hj
    simp only [RCLike.inner_apply, conj_trivial] at hj
    simp [u, r, vec4Tail, dotProduct, Fin.sum_univ_three]; linarith
  let B : (Fin 4 → ℝ) → Fin 3 → ℝ := fun v ↦
    (u 0 • vec4Tail v - v 0 • vec4Tail u) + (vec4Tail v ⨯₃ vec4Tail u)
  have hBi : (fun a ↦ su2CurrentReal φ x i a) = B p := by
    ext a; rw [su2CurrentReal_eq_vec]
    fin_cases a <;> simp [B, u, p, vec4Tail, cross_apply]
  have hBj : (fun a ↦ su2CurrentReal φ x j a) = B r := by
    ext a; rw [su2CurrentReal_eq_vec]
    fin_cases a <;> simp [B, u, r, vec4Tail, cross_apply]
  change (fun a ↦ su2CurrentReal φ x i a) ⬝ᵥ (fun a ↦ su2CurrentReal φ x j a) = _
  rw [hBi, hBj]
  have hcross_ortho : ∀ v : Fin 4 → ℝ, (vec4Tail v ⨯₃ vec4Tail u) ⬝ᵥ vec4Tail u = 0 := fun v ↦ by
    rw [dotProduct_comm, dot_cross_self]
  have hc2 : (u 0 • vec4Tail p - p 0 • vec4Tail u) ⬝ᵥ (vec4Tail r ⨯₃ vec4Tail u) +
      (vec4Tail p ⨯₃ vec4Tail u) ⬝ᵥ (u 0 • vec4Tail r - r 0 • vec4Tail u) = 0 := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dot_cross_self, hcross_ortho, mul_zero, sub_zero]
    simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
  have hBdot : B p ⬝ᵥ B r =
      (u 0 ^ 2 + vec4Tail u ⬝ᵥ vec4Tail u) * (p 0 * r 0 + vec4Tail p ⬝ᵥ vec4Tail r) -
        (u 0 * p 0 + vec4Tail u ⬝ᵥ vec4Tail p) * (u 0 * r 0 + vec4Tail u ⬝ᵥ vec4Tail r) := by
    have hsplit : B p ⬝ᵥ B r =
        (u 0 • vec4Tail p - p 0 • vec4Tail u) ⬝ᵥ (u 0 • vec4Tail r - r 0 • vec4Tail u) +
          ((u 0 • vec4Tail p - p 0 • vec4Tail u) ⬝ᵥ (vec4Tail r ⨯₃ vec4Tail u) +
            (vec4Tail p ⨯₃ vec4Tail u) ⬝ᵥ (u 0 • vec4Tail r - r 0 • vec4Tail u)) +
          (vec4Tail p ⨯₃ vec4Tail u) ⬝ᵥ (vec4Tail r ⨯₃ vec4Tail u) := by
      simp only [B, add_dotProduct, dotProduct_add]; ring
    rw [hsplit, hc2, add_zero, cross_dot_cross]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm (vec4Tail u) (vec4Tail r), dotProduct_comm (vec4Tail u) (vec4Tail p)]
    ring
  rw [hBdot, hu2, hup, hur, one_mul, zero_mul, sub_zero,
    Matrix.rightCauchyGreen_apply, Fin.sum_univ_four]
  simp [p, r, vec4Tail, dotProduct, Fin.sum_univ_three, skyrmeJacobian_apply]; ring

/-- `SU(2)` field strength `𝒞_{ik}^a = (ℬ_i × ℬ_k)^a` (eq. (79)). -/
noncomputable def skyrmeFieldStrength
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) : Fin 3 → ℝ :=
  (fun b ↦ su2CurrentReal φ x i b) ⨯₃ (fun b ↦ su2CurrentReal φ x k b)

/-- Definitional equation for `skyrmeFieldStrength`. -/
theorem skyrmeFieldStrength_def
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i k : Fin 3) :
    skyrmeFieldStrength φ x i k =
      (fun b ↦ su2CurrentReal φ x i b) ⨯₃ (fun b ↦ su2CurrentReal φ x k b) := by rfl

/-- Component formula for `skyrmeFieldStrength`. -/
@[simp]
theorem skyrmeFieldStrength_apply
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4))
    (x : EuclideanSpace ℝ (Fin 3)) (i k a : Fin 3) :
    skyrmeFieldStrength φ x i k a =
      ((fun b ↦ su2CurrentReal φ x i b) ⨯₃ (fun b ↦ su2CurrentReal φ x k b)) a := by rfl

/-- First Manton strain-invariant bridge in `d = 3`:
`∑ i a, (ℬ_i^a)² = e₁(λ₁², λ₂², λ₃²)`. -/
theorem sum_sq_su2CurrentReal_eq_esymm_one
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hsphere : ‖φ x‖ ^ 2 = 1)
    (horth : ∀ m : Fin 3, ⟪φ x, fderiv ℝ φ x (EuclideanSpace.single m 1)⟫_ℝ = 0) :
    ∑ i : Fin 3, ∑ a : Fin 3, su2CurrentReal φ x i a ^ 2 =
      (MvPolynomial.esymm (Fin 3) ℝ 1).eval
        (Matrix.isHermitian_rightCauchyGreen (skyrmeJacobian φ x)).eigenvalues := by
  have hsum :
      (∑ i : Fin 3, ∑ a : Fin 3, su2CurrentReal φ x i a ^ 2) =
        ∑ i : Fin 3, Matrix.rightCauchyGreen (skyrmeJacobian φ x) i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [sq, sum_su2CurrentReal_mul_eq_rightCauchyGreen hsphere horth i i]
  have hesymm :
      (MvPolynomial.esymm (Fin 3) ℝ 1).eval
          (Matrix.isHermitian_rightCauchyGreen (skyrmeJacobian φ x)).eigenvalues =
        skyrmeTermAntisym 1 (skyrmeJacobian φ x) :=
    (skyrmeTermAntisym_eq_esymm_eigenvalues (d := 3) (n := 1) (by decide)
      (skyrmeJacobian φ x)).symm
  have hterm : ∀ I : Fin 1 → Fin 3,
      (∑ A : Fin 1 → Fin 4, ((skyrmeJacobian φ x).submatrix A I).det ^ 2) =
        Matrix.rightCauchyGreen (skyrmeJacobian φ x) (I 0) (I 0) := fun I ↦ by
    simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply, sq,
      Matrix.rightCauchyGreen_apply]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
      (fun A ↦ skyrmeJacobian φ x (A 0) (I 0) * skyrmeJacobian φ x (A 0) (I 0))
      (fun a ↦ skyrmeJacobian φ x a (I 0) * skyrmeJacobian φ x a (I 0)) (fun _ ↦ rfl)
  rw [hsum, hesymm, skyrmeTermAntisym_def]
  simp only [Nat.factorial_one, Nat.cast_one, one_zpow, one_mul, hterm]
  exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3))
    (fun I ↦ Matrix.rightCauchyGreen (skyrmeJacobian φ x) (I 0) (I 0))
    (fun i ↦ Matrix.rightCauchyGreen (skyrmeJacobian φ x) i i) (fun _ ↦ rfl)).symm

/-- Second Manton strain-invariant bridge in `d = 3`:
`∑ i k a, (𝒞_{ik}^a)² = 2 * e₂(λ₁², λ₂², λ₃²)`. -/
theorem sum_sq_skyrmeFieldStrength_eq_two_mul_esymm_two
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hsphere : ‖φ x‖ ^ 2 = 1)
    (horth : ∀ m : Fin 3, ⟪φ x, fderiv ℝ φ x (EuclideanSpace.single m 1)⟫_ℝ = 0) :
    ∑ i : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, skyrmeFieldStrength φ x i k a ^ 2 =
      2 * (MvPolynomial.esymm (Fin 3) ℝ 2).eval
        (Matrix.isHermitian_rightCauchyGreen (skyrmeJacobian φ x)).eigenvalues := by
  let J := skyrmeJacobian φ x
  let D := Matrix.rightCauchyGreen J
  have hB : ∀ i k : Fin 3,
      (∑ a : Fin 3, skyrmeFieldStrength φ x i k a ^ 2) = D i i * D k k - D i k ^ 2 := by
    intro i k
    have hdot : (∑ a : Fin 3, skyrmeFieldStrength φ x i k a ^ 2) =
        skyrmeFieldStrength φ x i k ⬝ᵥ skyrmeFieldStrength φ x i k := by simp [dotProduct, sq]
    rw [hdot, skyrmeFieldStrength_def, cross_dot_cross]
    have h1 := sum_su2CurrentReal_mul_eq_rightCauchyGreen hsphere horth i i
    have h2 := sum_su2CurrentReal_mul_eq_rightCauchyGreen hsphere horth k k
    have h3 := sum_su2CurrentReal_mul_eq_rightCauchyGreen hsphere horth i k
    have h4 := sum_su2CurrentReal_mul_eq_rightCauchyGreen hsphere horth k i
    simp only [dotProduct]
    change (∑ a, _) * (∑ a, _) - (∑ a, _) * (∑ a, _) = D i i * D k k - D i k ^ 2
    rw [h1, h2, h3, h4]
    have hsym : Matrix.rightCauchyGreen J k i = Matrix.rightCauchyGreen J i k :=
      (Matrix.isSymm_rightCauchyGreen J).apply i k
    change D i i * D k k - D i k * Matrix.rightCauchyGreen J k i = _
    rw [hsym, sq]
  have hesymm :
      (MvPolynomial.esymm (Fin 3) ℝ 2).eval
          (Matrix.isHermitian_rightCauchyGreen J).eigenvalues = skyrmeTermAntisym 2 J :=
    (skyrmeTermAntisym_eq_esymm_eigenvalues (d := 3) (n := 2) (by decide) J).symm
  have hA : ∀ I : Fin 2 → Fin 3,
      (∑ A : Fin 2 → Fin 4, (J.submatrix A I).det ^ 2) =
        2 * (D (I 0) (I 0) * D (I 1) (I 1) - D (I 0) (I 1) ^ 2) := fun I ↦ by
    let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
      { toFun := fun A ↦ (A 0, A 1), invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun A ↦ by ext r; fin_cases r <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦ (J p.1 (I 0) * J p.2 (I 1) -
      J p.1 (I 1) * J p.2 (I 0)) ^ 2) (fun A ↦ by simp [e, Matrix.det_fin_two]),
      Fintype.sum_prod_type]
    simp only [D, Matrix.rightCauchyGreen_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring
  have hI :
      (∑ I : Fin 2 → Fin 3, 2 * (D (I 0) (I 0) * D (I 1) (I 1) - D (I 0) (I 1) ^ 2)) =
        2 * ∑ i : Fin 3, ∑ k : Fin 3, (D i i * D k k - D i k ^ 2) := by
    let eI : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
      { toFun := fun I ↦ (I 0, I 1), invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun I ↦ by ext r; fin_cases r <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    rw [Fintype.sum_equiv eI
      (fun I ↦ 2 * (D (I 0) (I 0) * D (I 1) (I 1) - D (I 0) (I 1) ^ 2))
      (fun p ↦ 2 * (D p.1 p.1 * D p.2 p.2 - D p.1 p.2 ^ 2)) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    dsimp only; simp_rw [← Finset.mul_sum]
  rw [hesymm, skyrmeTermAntisym_def]
  simp_rw [hB, hA, hI]
  norm_num [Nat.factorial]; ring

end SU2ChiralBridge

/-! ### 2. Metric-Weighted Antisymmetric Skyrme Terms -/

section MetricAntisym

/-- Metric-weighted antisymmetrized `2n`-derivative Skyrme term
`(n!)⁻² ∑_I (∏_m gInv (I m)) ∑_A (det J[A, I])²` (eq. (98), (102)). -/
noncomputable def skyrmeTermAntisymMetric {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) : ℝ :=
  (Nat.factorial n : ℝ) ^ (-2 : ℤ) *
    ∑ I : Fin n → Fin d, (∏ m : Fin n, gInv (I m)) *
      ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det ^ 2

/-- Definitional equation for `skyrmeTermAntisymMetric`. -/
theorem skyrmeTermAntisymMetric_def {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    skyrmeTermAntisymMetric n J gInv =
      (Nat.factorial n : ℝ) ^ (-2 : ℤ) *
        ∑ I : Fin n → Fin d, (∏ m : Fin n, gInv (I m)) *
          ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det ^ 2 := by rfl

/-- At `n = 0`, `skyrmeTermAntisymMetric 0 J gInv = 1`. -/
@[simp]
theorem skyrmeTermAntisymMetric_zero {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    skyrmeTermAntisymMetric 0 J gInv = 1 := by simp [skyrmeTermAntisymMetric_def]

/-- For the flat inverse metric `gInv = fun _ ↦ 1`, `skyrmeTermAntisymMetric` reduces to
`skyrmeTermAntisym`. -/
@[simp]
theorem skyrmeTermAntisymMetric_one_metric {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisymMetric n J (fun _ ↦ 1) = skyrmeTermAntisym n J := by
  simp [skyrmeTermAntisymMetric_def, skyrmeTermAntisym_def]

/-- Nonnegativity of `skyrmeTermAntisymMetric` for nonnegative inverse metric weights. -/
theorem skyrmeTermAntisymMetric_nonneg {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i) :
    0 ≤ skyrmeTermAntisymMetric n J gInv := by
  rw [skyrmeTermAntisymMetric_def]
  exact mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Finset.prod_nonneg fun m _ ↦ hg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Equivalence of `skyrmeTermAntisymMetric n J gInv` and
`skyrmeTermAntisym n (weightedJacobian J gInv)` for nonnegative `gInv`. -/
theorem skyrmeTermAntisymMetric_eq_skyrmeTermAntisym {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i) :
    skyrmeTermAntisymMetric n J gInv = skyrmeTermAntisym n (weightedJacobian J gInv) := by
  rw [skyrmeTermAntisymMetric_def, skyrmeTermAntisym_def]
  congr 1; refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hsub : (weightedJacobian J gInv).submatrix A I =
      (J.submatrix A I) * Matrix.diagonal (fun m ↦ Real.sqrt (gInv (I m))) := by
    ext r m; simp [weightedJacobian_apply]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, mul_pow, ← Finset.prod_pow, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun m _ ↦ (Real.sq_sqrt (hg (I m))).symm

/-- For `n ≤ d` and `∀ i, 0 ≤ gInv i`, `skyrmeTermAntisymMetric n J gInv` equals the `n`-th
elementary symmetric polynomial of the eigenvalues of `metricStrainTensor J gInv`. -/
theorem skyrmeTermAntisymMetric_eq_esymm_eigenvalues {d : ℕ} {n : ℕ} (hn : n ≤ d)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ} (hg : ∀ i, 0 ≤ gInv i) :
    skyrmeTermAntisymMetric n J gInv =
      (MvPolynomial.esymm (Fin d) ℝ n).eval
        (Matrix.isHermitian_rightCauchyGreen (weightedJacobian J gInv)).eigenvalues := by
  rw [skyrmeTermAntisymMetric_eq_skyrmeTermAntisym n J hg,
    skyrmeTermAntisym_eq_esymm_eigenvalues hn]

end MetricAntisym

/-! ### 3. Repaired Radial-Angular Strain Decomposition -/

section RadialStrainDecomposition

/-- Radial-angular Skyrme field ansatz `φ(x) = (cos(ξ(‖x‖)), sin(ξ(‖x‖)) n(x))`. -/
noncomputable def radialSkyrmeAnsatz {d : ℕ} (ξ : ℝ → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ ‖x‖))
    (fun a ↦ Real.sin (ξ ‖x‖) * n x a))

/-- Definitional equation for `radialSkyrmeAnsatz`. -/
theorem radialSkyrmeAnsatz_def {d : ℕ} (ξ : ℝ → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    radialSkyrmeAnsatz ξ n x =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ ‖x‖))
        (fun a ↦ Real.sin (ξ ‖x‖) * n x a)) := by rfl

/-- `0`-th component of `radialSkyrmeAnsatz`. -/
@[simp]
theorem radialSkyrmeAnsatz_apply_zero {d : ℕ} (ξ : ℝ → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    radialSkyrmeAnsatz ξ n x 0 = Real.cos (ξ ‖x‖) := by rfl

/-- Spatial `a.succ` component of `radialSkyrmeAnsatz`. -/
@[simp]
theorem radialSkyrmeAnsatz_apply_succ {d : ℕ} (ξ : ℝ → ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    radialSkyrmeAnsatz ξ n x a.succ = Real.sin (ξ ‖x‖) * n x a := by rfl

/-- Sphere constraint preservation `‖radialSkyrmeAnsatz ξ n x‖² = 1` when `‖n x‖² = 1`. -/
theorem norm_sq_radialSkyrmeAnsatz {d : ℕ} (ξ : ℝ → ℝ)
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hn : ‖n x‖ ^ 2 = 1) :
    ‖radialSkyrmeAnsatz ξ n x‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial, radialSkyrmeAnsatz_apply_zero,
    radialSkyrmeAnsatz_apply_succ]
  have hsum : (∑ a : Fin d, (Real.sin (ξ ‖x‖) * n x a) * (Real.sin (ξ ‖x‖) * n x a)) =
      Real.sin (ξ ‖x‖) ^ 2 * ‖n x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hsum, hn, mul_one, ← sq, Real.cos_sq_add_sin_sq]

/-- Scaled angular map `x̃(y) = ‖y‖ • n y` used to define `M_{ij} = ∑_a ∂_i x̃^a ∂_j x̃^a`. -/
noncomputable def radialTildeMap {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖y‖ • n y

/-- Definitional equation for `radialTildeMap`. -/
theorem radialTildeMap_def {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    radialTildeMap n = fun y ↦ ‖y‖ • n y := by rfl

/-- Application formula for `radialTildeMap`. -/
@[simp]
theorem radialTildeMap_apply {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    radialTildeMap n y = ‖y‖ • n y := by rfl

/-- Metric tensor `M_{ij} = ∑_a ∂_i x̃^a ∂_j x̃^a` of `radialTildeMap n` (eq. (155)). -/
noncomputable def radialTildeStrainMatrix {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.rightCauchyGreen
    (Matrix.of fun a k ↦ fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single k 1) a)

/-- Definitional equation for `radialTildeStrainMatrix`. -/
theorem radialTildeStrainMatrix_def {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    radialTildeStrainMatrix n x =
      Matrix.rightCauchyGreen
        (Matrix.of fun a k ↦ fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single k 1) a) := by rfl

/-- Inner product formula for entries of `radialTildeStrainMatrix`. -/
@[simp]
theorem radialTildeStrainMatrix_apply {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    radialTildeStrainMatrix n x i j =
      ⟪fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single i 1),
        fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single j 1)⟫_ℝ := by
  rw [radialTildeStrainMatrix_def, Matrix.rightCauchyGreen_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma fderiv_radialSkyrmeAnsatz_apply {d : ℕ} {ξ : ℝ → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hξ : DifferentiableAt ℝ ξ ‖x‖) (hn : DifferentiableAt ℝ n x) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (radialSkyrmeAnsatz ξ n) x v =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ)
        (-Real.sin (ξ ‖x‖) * deriv ξ ‖x‖ * (⟪x, v⟫_ℝ / ‖x‖))
        (fun a ↦ (Real.cos (ξ ‖x‖) * deriv ξ ‖x‖ * (⟪x, v⟫_ℝ / ‖x‖)) * n x a +
          Real.sin (ξ ‖x‖) * fderiv ℝ n x v a)) := by
  have hnorm := TauCeti.hasFDerivAt_norm_of_ne hx
  have hξnorm := (hξ.hasDerivAt).comp_hasFDerivAt x hnorm
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (ξ ‖y‖))
      ((-Real.sin (ξ ‖x‖)) • ((deriv ξ ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_cos (ξ ‖x‖)).comp_hasFDerivAt x hξnorm
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sin (ξ ‖y‖))
      ((Real.cos (ξ ‖x‖)) • ((deriv ξ ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sin (ξ ‖x‖)).comp_hasFDerivAt x hξnorm
  let L₁ := (-Real.sin (ξ ‖x‖)) • ((deriv ξ ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x))
  let L₂ : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun a ↦
    (Real.sin (ξ ‖x‖)) • ((EuclideanSpace.proj a).comp (fderiv ℝ n x)) +
      (n x a) • ((Real.cos (ξ ‖x‖)) • ((deriv ξ ‖x‖) • (‖x‖⁻¹ • innerSL ℝ x)))
  have hcomp : ∀ a : Fin d, HasFDerivAt (fun y ↦ Real.sin (ξ ‖y‖) * n y a) (L₂ a) x := by
    intro a
    let proj_a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj a
    have hna : HasFDerivAt (fun y ↦ proj_a (n y)) (proj_a.comp (fderiv ℝ n x)) x :=
      proj_a.hasFDerivAt.comp x hn.hasFDerivAt
    exact hsin.mul hna
  have hpi : HasFDerivAt (fun y ↦ Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ ‖y‖))
      (fun a ↦ Real.sin (ξ ‖y‖) * n y a)) (ContinuousLinearMap.pi (Fin.cases L₁ L₂)) x := by
    refine hasFDerivAt_pi.mpr (Fin.cases ?_ ?_)
    · simpa [L₁] using hcos
    · intro a; simpa using hcomp a
  have hfull : HasFDerivAt (radialSkyrmeAnsatz ξ n)
      ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (Fin.cases L₁ L₂))) x :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  rw [hfull.fderiv]
  ext k; refine Fin.cases ?_ ?_ k
  · simp [L₁, innerSL_apply_apply, div_eq_inv_mul]; ring
  · intro a; simp [L₂, EuclideanSpace.proj, innerSL_apply_apply, div_eq_inv_mul]; ring

private lemma fderiv_radialTildeMap_apply {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hn : DifferentiableAt ℝ n x)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (radialTildeMap n) x v =
      (⟪x, v⟫_ℝ / ‖x‖) • n x + ‖x‖ • fderiv ℝ n x v := by
  have hnorm := TauCeti.hasFDerivAt_norm_of_ne hx
  have hmul : HasFDerivAt (radialTildeMap n)
      (‖x‖ • fderiv ℝ n x + (‖x‖⁻¹ • innerSL ℝ x).smulRight (n x)) x :=
    hnorm.smul hn.hasFDerivAt
  rw [hmul.fderiv]
  simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, div_eq_inv_mul, mul_comm,
    add_comm]

private lemma inner_unit_fderiv_eq_zero {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsphere : ∀ y, ‖n y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hn : DifferentiableAt ℝ n x) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪n x, fderiv ℝ n x v⟫_ℝ = 0 := by
  have hnorm_deriv : fderiv ℝ (fun y ↦ ‖n y‖ ^ 2) x =
      (2 : ℕ) • ((innerSL ℝ (n x)).comp (fderiv ℝ n x)) := (hn.hasFDerivAt.norm_sq).fderiv
  have hconst_deriv : fderiv ℝ (fun y ↦ ‖n y‖ ^ 2) x = 0 := by
    have hfun : (fun y ↦ ‖n y‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext hsphere
    rw [hfun, fderiv_const_apply]
  have happly : (2 : ℝ) * ⟪n x, fderiv ℝ n x v⟫_ℝ = 0 := by
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v)
      (hnorm_deriv.symm.trans hconst_deriv)
    simpa [smul_apply, nsmul_eq_mul, innerSL_apply_apply] using h0
  exact (mul_eq_zero.mp happly).resolve_left two_ne_zero

/-- **Repaired radial-angular strain decomposition** (eq. (151) repaired): for `x ≠ 0` and
`φ(x) = (cos(ξ(‖x‖)), sin(ξ(‖x‖)) n(x))` with `∀ y, ‖n y‖² = 1`,
`D_{ij} = (sin(ξ(‖x‖)) / ‖x‖)² M_{ij} + (ξ'(‖x‖)² - (sin(ξ(‖x‖)) / ‖x‖)²) (x_i x_j / ‖x‖²)`.
Note that the rank-1 projection uses `x_i x_j / ‖x‖²` rather than `x̃_i x̃_j / ‖x‖²`. -/
theorem rightCauchyGreen_radialSkyrmeAnsatz {d : ℕ} {ξ : ℝ → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hsphere : ∀ y, ‖n y‖ ^ 2 = 1)
    (hξ : DifferentiableAt ℝ ξ ‖x‖) (hn : DifferentiableAt ℝ n x) (i j : Fin d) :
    Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) i j =
      (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * radialTildeStrainMatrix n x i j +
        (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) * (x i * x j / ‖x‖ ^ 2) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnn : ⟪n x, n x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hsphere x]
  have hn_i := inner_unit_fderiv_eq_zero hsphere hn (EuclideanSpace.single i 1)
  have hn_i' : ⟪fderiv ℝ n x (EuclideanSpace.single i 1), n x⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hn_i
  have hn_j := inner_unit_fderiv_eq_zero hsphere hn (EuclideanSpace.single j 1)
  have hxi : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by
    simp [EuclideanSpace.inner_single_right]
  have hxj : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
    simp [EuclideanSpace.inner_single_right]
  have hM : radialTildeStrainMatrix n x i j =
      (x i * x j / ‖x‖ ^ 2) + ‖x‖ ^ 2 * ⟪fderiv ℝ n x (EuclideanSpace.single i 1),
        fderiv ℝ n x (EuclideanSpace.single j 1)⟫_ℝ := by
    rw [radialTildeStrainMatrix_apply,
      fderiv_radialTildeMap_apply hx hn (EuclideanSpace.single i 1),
      fderiv_radialTildeMap_apply hx hn (EuclideanSpace.single j 1), hxi, hxj,
      inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hnn, hn_j, hn_i']
    ring
  have hD : Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) i j =
      deriv ξ ‖x‖ ^ 2 * (x i * x j / ‖x‖ ^ 2) +
        Real.sin (ξ ‖x‖) ^ 2 * ⟪fderiv ℝ n x (EuclideanSpace.single i 1),
          fderiv ℝ n x (EuclideanSpace.single j 1)⟫_ℝ := by
    rw [rightCauchyGreen_skyrmeJacobian_apply,
      fderiv_radialSkyrmeAnsatz_apply hx hξ hn (EuclideanSpace.single i 1),
      fderiv_radialSkyrmeAnsatz_apply hx hξ hn (EuclideanSpace.single j 1), hxi, hxj,
      PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [RCLike.inner_apply, conj_trivial, Fin.cons_zero, Fin.cons_succ]
    set c1 := Real.cos (ξ ‖x‖) * deriv ξ ‖x‖ * (x i / ‖x‖)
    set c2 := Real.cos (ξ ‖x‖) * deriv ξ ‖x‖ * (x j / ‖x‖)
    set s := Real.sin (ξ ‖x‖)
    have hspatial :
        (∑ a : Fin d,
          (c2 * n x a + s * fderiv ℝ n x (EuclideanSpace.single j 1) a) *
          (c1 * n x a + s * fderiv ℝ n x (EuclideanSpace.single i 1) a)) =
        Real.cos (ξ ‖x‖) ^ 2 * deriv ξ ‖x‖ ^ 2 * (x i * x j / ‖x‖ ^ 2) +
          Real.sin (ξ ‖x‖) ^ 2 * ⟪fderiv ℝ n x (EuclideanSpace.single i 1),
            fderiv ℝ n x (EuclideanSpace.single j 1)⟫_ℝ := by
      have hterm : ∀ a : Fin d,
          (c2 * n x a + s * fderiv ℝ n x (EuclideanSpace.single j 1) a) *
            (c1 * n x a + s * fderiv ℝ n x (EuclideanSpace.single i 1) a) =
          (c2 * c1) * (n x a * n x a) +
            (c2 * s) * (n x a * fderiv ℝ n x (EuclideanSpace.single i 1) a) +
            (c1 * s) * (n x a * fderiv ℝ n x (EuclideanSpace.single j 1) a) +
            s ^ 2 * (fderiv ℝ n x (EuclideanSpace.single j 1) a *
              fderiv ℝ n x (EuclideanSpace.single i 1) a) := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ a : Fin d, n x a * n x a) = 1 := by
        rw [PiLp.inner_apply] at hnn; simpa [RCLike.inner_apply, conj_trivial, ← sq] using hnn
      have h2 : (∑ a : Fin d, n x a * fderiv ℝ n x (EuclideanSpace.single i 1) a) = 0 := by
        rw [PiLp.inner_apply] at hn_i
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hn_i
      have h3 : (∑ a : Fin d, n x a * fderiv ℝ n x (EuclideanSpace.single j 1) a) = 0 := by
        rw [PiLp.inner_apply] at hn_j
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hn_j
      have h4 : (∑ a : Fin d, fderiv ℝ n x (EuclideanSpace.single j 1) a *
            fderiv ℝ n x (EuclideanSpace.single i 1) a) =
          ⟪fderiv ℝ n x (EuclideanSpace.single i 1),
            fderiv ℝ n x (EuclideanSpace.single j 1)⟫_ℝ := by
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [h1, h2, h3, h4]; simp only [c1, c2, s]; ring
    rw [hspatial]
    have hcs := Real.sin_sq_add_cos_sq (ξ ‖x‖)
    calc (-Real.sin (ξ ‖x‖) * deriv ξ ‖x‖ * (x j / ‖x‖)) *
          (-Real.sin (ξ ‖x‖) * deriv ξ ‖x‖ * (x i / ‖x‖)) +
          (Real.cos (ξ ‖x‖) ^ 2 * deriv ξ ‖x‖ ^ 2 * (x i * x j / ‖x‖ ^ 2) +
            Real.sin (ξ ‖x‖) ^ 2 * ⟪fderiv ℝ n x (EuclideanSpace.single i 1),
              fderiv ℝ n x (EuclideanSpace.single j 1)⟫_ℝ)
        = (Real.sin (ξ ‖x‖) ^ 2 + Real.cos (ξ ‖x‖) ^ 2) *
            (deriv ξ ‖x‖ ^ 2 * (x i * x j / ‖x‖ ^ 2)) +
          Real.sin (ξ ‖x‖) ^ 2 * ⟪fderiv ℝ n x (EuclideanSpace.single i 1),
            fderiv ℝ n x (EuclideanSpace.single j 1)⟫_ℝ := by ring
      _ = _ := by rw [hcs, one_mul]
  rw [hD, hM]; field_simp [hr]; ring

/-- Euler's homogeneous function identity for a degree-0 radially constant map `n`:
`fderiv ℝ n x x = 0`. -/
theorem fderiv_radial_eq_zero_of_homog {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ n x)
    (hhom : ∀ t : ℝ, 0 < t → n (t • x) = n x) :
    fderiv ℝ n x x = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hdiff1 : HasFDerivAt n (fderiv ℝ n x) ((1 : ℝ) • x) := by
    simpa only [one_smul] using hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ n (t • x)) (fderiv ℝ n x x) 1 :=
    hdiff1.comp_hasDerivAt 1 hline
  have hev : (fun t : ℝ ↦ n (t • x)) =ᶠ[nhds (1 : ℝ)] fun _ ↦ n x :=
    Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht ↦ hhom t ht
  exact hcomp.unique ((hasDerivAt_const (1 : ℝ) (n x)).congr_of_eventuallyEq hev)

/-- When `n` is radially constant (`∀ t > 0, n (t • x) = n x`), `x` is an eigenvector of
`radialTildeStrainMatrix n x` with eigenvalue `1`. -/
theorem radialTildeStrainMatrix_mulVec_self {d : ℕ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hsphere : ∀ y, ‖n y‖ ^ 2 = 1)
    (hn : DifferentiableAt ℝ n x) (hhom : ∀ t : ℝ, 0 < t → n (t • x) = n x) (i : Fin d) :
    (radialTildeStrainMatrix n x *ᵥ x) i = x i := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hrad0 : fderiv ℝ n x x = 0 := fderiv_radial_eq_zero_of_homog hn hhom
  have hxsum : (∑ j : Fin d, x j • (EuclideanSpace.single j (1 : ℝ))) = x := by
    ext k; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have hfx : fderiv ℝ (radialTildeMap n) x x =
      ∑ j : Fin d, x j • fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single j 1) := by
    calc fderiv ℝ (radialTildeMap n) x x
        = fderiv ℝ (radialTildeMap n) x
            (∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ)) := by rw [hxsum]
      _ = ∑ j : Fin d, x j • fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single j 1) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
  have hmul : (radialTildeStrainMatrix n x *ᵥ x) i =
      ⟪fderiv ℝ (radialTildeMap n) x (EuclideanSpace.single i 1),
        fderiv ℝ (radialTildeMap n) x x⟫_ℝ := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [radialTildeStrainMatrix_apply]
    rw [hfx, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, mul_comm]
  have hxx : fderiv ℝ (radialTildeMap n) x x = ‖x‖ • n x := by
    rw [fderiv_radialTildeMap_apply hx hn x, hrad0, smul_zero, add_zero,
      real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hr]
  have hxi : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by
    simp [EuclideanSpace.inner_single_right]
  have hn_i' : ⟪fderiv ℝ n x (EuclideanSpace.single i 1), n x⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_unit_fderiv_eq_zero hsphere hn (EuclideanSpace.single i 1)
  rw [hmul, hxx, fderiv_radialTildeMap_apply hx hn (EuclideanSpace.single i 1), hxi,
    inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hsphere x, hn_i']
  field_simp [hr]; ring

/-- When `n` is radially constant (`∀ t > 0, n (t • x) = n x`), `x` is an eigenvector of the
strain tensor `D` with eigenvalue `deriv ξ ‖x‖ ^ 2`. -/
theorem rightCauchyGreen_radialSkyrmeAnsatz_mulVec_self {d : ℕ} {ξ : ℝ → ℝ}
    {n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hsphere : ∀ y, ‖n y‖ ^ 2 = 1)
    (hξ : DifferentiableAt ℝ ξ ‖x‖) (hn : DifferentiableAt ℝ n x)
    (hhom : ∀ t : ℝ, 0 < t → n (t • x) = n x) (i : Fin d) :
    (Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) *ᵥ x) i =
      deriv ξ ‖x‖ ^ 2 * x i := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnormsq : (∑ j : Fin d, x j * x j) = ‖x‖ ^ 2 := by
    have h := real_inner_self_eq_norm_sq x
    rw [PiLp.inner_apply] at h; simpa [RCLike.inner_apply, conj_trivial, ← sq] using h
  have hM := radialTildeStrainMatrix_mulVec_self hx hsphere hn hhom i
  rw [Matrix.mulVec, dotProduct] at hM ⊢
  simp_rw [rightCauchyGreen_radialSkyrmeAnsatz hx hsphere hξ hn, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin d, (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * radialTildeStrainMatrix n x i j *
      x j) = (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * x i := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hM]
  have h2 : (∑ j : Fin d, (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) *
      (x i * x j / ‖x‖ ^ 2) * x j) =
      (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) * x i := by
    have hproj : (∑ j : Fin d, (x i * x j / ‖x‖ ^ 2) * x j) = x i := by
      have ht : ∀ j : Fin d, (x i * x j / ‖x‖ ^ 2) * x j = (x i / ‖x‖ ^ 2) * (x j * x j) :=
        fun j ↦ by ring
      simp_rw [ht, ← Finset.mul_sum, hnormsq]; field_simp [hr]
    simp_rw [mul_assoc, ← Finset.mul_sum, hproj]
  rw [h1, h2]; ring

end RadialStrainDecomposition

/-! ### 4. Topological Charge Density Determinant Identity -/

section TopologicalChargeDensity

/-- Augmented `(d + 1) × (d + 1)` frame `[φ x, ∂_0 φ x, …, ∂_{d-1} φ x]` whose determinant is
the topological charge density (eq. (112)). -/
noncomputable def augmentedSkyrmeFrame {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun a ↦ Fin.cons (α := fun _ ↦ ℝ) (φ x a) (fun i ↦ skyrmeJacobian φ x a i)

/-- Definitional equation for `augmentedSkyrmeFrame`. -/
theorem augmentedSkyrmeFrame_def {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    augmentedSkyrmeFrame φ x =
      fun a ↦ Fin.cons (α := fun _ ↦ ℝ) (φ x a) (fun i ↦ skyrmeJacobian φ x a i) := by rfl

/-- Column `0` of `augmentedSkyrmeFrame φ x` is `φ x`. -/
@[simp]
theorem augmentedSkyrmeFrame_apply_zero {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1)) :
    augmentedSkyrmeFrame φ x a 0 = φ x a := by rfl

/-- Column `i.succ` of `augmentedSkyrmeFrame φ x` is `∂_i φ x`. -/
@[simp]
theorem augmentedSkyrmeFrame_apply_succ {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1)) (i : Fin d) :
    augmentedSkyrmeFrame φ x a i.succ = skyrmeJacobian φ x a i := by rfl

/-- Topological charge density `det [φ x, ∂_0 φ x, …, ∂_{d-1} φ x]` (eq. (112)). -/
noncomputable def topologicalChargeDensity {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (augmentedSkyrmeFrame φ x).det

/-- Definitional equation for `topologicalChargeDensity`. -/
theorem topologicalChargeDensity_def {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    topologicalChargeDensity φ x = (augmentedSkyrmeFrame φ x).det := by rfl

/-- **Topological charge density determinant identity** (eq. (112) / (240)): for a sphere-valued
differentiable Skyrme map, `(topologicalChargeDensity φ x)² = det (Jᵀ J)`. -/
theorem topologicalChargeDensity_sq_eq_det_rightCauchyGreen {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ φ x) :
    topologicalChargeDensity φ x ^ 2 = (Matrix.rightCauchyGreen (skyrmeJacobian φ x)).det := by
  let F := augmentedSkyrmeFrame φ x
  let G := Fᵀ * F
  have hsq : topologicalChargeDensity φ x ^ 2 = G.det := by
    rw [topologicalChargeDensity_def, sq]
    conv_lhs => arg 1; rw [← Matrix.det_transpose F]
    rw [← Matrix.det_mul]
  have h00 : G 0 0 = 1 := by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, F, augmentedSkyrmeFrame_apply_zero]
    have h := (real_inner_self_eq_norm_sq (φ x)).trans (hsphere x)
    rw [PiLp.inner_apply] at h; simpa [RCLike.inner_apply, conj_trivial, ← sq] using h
  have h0s : ∀ j : Fin d, G 0 j.succ = 0 := fun j ↦ by
    simp only [G, Matrix.mul_apply, Matrix.transpose_apply, F, augmentedSkyrmeFrame_apply_zero,
      augmentedSkyrmeFrame_apply_succ, skyrmeJacobian_apply]
    exact skyrmeField_inner_deriv_eq_zero hsphere hdiff j
  have hsub : G.submatrix Fin.succ Fin.succ = Matrix.rightCauchyGreen (skyrmeJacobian φ x) := by
    ext i j; simp [G, F, Matrix.mul_apply, Matrix.rightCauchyGreen_apply]
  rw [hsq, Matrix.det_succ_row_zero G, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, Fin.succAbove_zero, hsub, Fin.val_succ,
    h0s, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- Squared topological charge density equals `skyrmeTermAntisym d (skyrmeJacobian φ x)`. -/
theorem topologicalChargeDensity_sq_eq_skyrmeTermAntisym_top {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ φ x) :
    topologicalChargeDensity φ x ^ 2 = skyrmeTermAntisym d (skyrmeJacobian φ x) := by
  rw [topologicalChargeDensity_sq_eq_det_rightCauchyGreen hsphere hdiff, skyrmeTermAntisym_top]

end TopologicalChargeDensity

/-! ### 5. Euler–Lagrange Derivative vs Cofactor Tensor `Hᵢʲ(n, d)` (eq. 117 → 122) -/

section EulerLagrangeCofactor

/-- Entrywise derivative `∂(skyrmeTermAntisym n J) / ∂(J b k)` of the antisymmetrized `2n`-order
Skyrme term with respect to entry `(b, k)` of the Jacobian `J` (eq. (117)). -/
noncomputable def skyrmeTermAntisymDeriv {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (b : Fin (d + 1)) (k : Fin d) : ℝ :=
  deriv (fun t : ℝ ↦ skyrmeTermAntisym n (J + t • Matrix.single b k 1)) 0

/-- Definitional equation for `skyrmeTermAntisymDeriv`. -/
theorem skyrmeTermAntisymDeriv_def {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (b : Fin (d + 1)) (k : Fin d) :
    skyrmeTermAntisymDeriv n J b k =
      deriv (fun t : ℝ ↦ skyrmeTermAntisym n (J + t • Matrix.single b k 1)) 0 := by rfl

private lemma cauchyBinet_sum_det_mul_det {n : ℕ} {m : Type*} [Fintype m]
    (X : Matrix (Fin n) m ℝ) (Y : Matrix m (Fin n) ℝ) :
    ∑ A : Fin n → m, (X.submatrix id A).det * (Y.submatrix A id).det =
      (Nat.factorial n : ℝ) * (X * Y).det := by
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      (∑ A : Fin n → m, (∏ r : Fin n, X r (A (σ r))) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det)) = (X * Y).det := fun σ ↦ by
    rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix X Y]
    let e : (Fin n → m) ≃ (Fin n → m) :=
      { toFun := fun A ↦ A ∘ σ.symm, invFun := fun A ↦ A ∘ σ
        left_inv := fun A ↦ by ext r; simp, right_inv := fun A ↦ by ext r; simp }
    refine (Fintype.sum_equiv e _ _ fun A ↦ ?_).symm
    have hA : Y.submatrix (e A) id = (Y.submatrix A id).submatrix σ.symm id := rfl
    have hdet : (Y.submatrix (e A) id).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det := by
      rw [hA, Matrix.det_permute, Equiv.Perm.sign_symm]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      exact_mod_cast (by rw [← sq, ← Units.val_pow_eq_pow_val, Int.units_sq]; rfl :
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1)
    simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_apply_apply] at hdet ⊢
    rw [hdet, ← mul_assoc ((Equiv.Perm.sign σ : ℤ) : ℝ), hsq, one_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin n), ∑ A : Fin n → m, (∏ r : Fin n, X r (A (σ r))) *
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det)) =
      (Nat.factorial n : ℝ) * (X * Y).det := by
    simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  rw [← hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ r : Fin n, X r (A (σ r))) *
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * (Y.submatrix A id).det) =
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin n, X r (A (σ r))) * (Y.submatrix A id).det :=
    fun _ ↦ by ring
  simp_rw [hterm, ← Finset.sum_mul]; congr 1
  rw [Matrix.det_apply (X.submatrix id A)]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
  congr 1; exact Fintype.prod_equiv σ _ _ fun r ↦ by simp

private lemma hasDerivAt_det_submatrix_single {d n : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (b : Fin (d + 1)) (k : Fin d)
    (I : Fin n → Fin d) (A : Fin n → Fin (d + 1)) :
    HasDerivAt (fun t : ℝ ↦ ((J + t • Matrix.single b k 1).submatrix A I).det ^ 2)
      (if h : Function.Injective I ∧ ∃ p : Fin n, I p = k then
        2 * (J.submatrix A I).det *
          (Matrix.updateCol (J.submatrix A I) h.2.choose
            (fun r ↦ if A r = b then 1 else 0)).det
      else 0) 0 := by
  split_ifs with h
  · obtain ⟨hinj, hex⟩ := h
    set p : Fin n := hex.choose
    have hp : I p = k := hex.choose_spec
    let M : Matrix (Fin n) (Fin n) ℝ := J.submatrix A I
    let u : Fin n → ℝ := fun r ↦ if A r = b then 1 else 0
    have hmat : ∀ t : ℝ, (J + t • Matrix.single b k 1).submatrix A I =
        Matrix.updateCol M p ((fun r ↦ M r p) + t • u) := fun t ↦ by
      ext r c; by_cases hc : c = p
      · subst hc; simp only [M, u, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.updateCol_self, Pi.add_apply, Pi.smul_apply, hp]
        by_cases har : A r = b
        · simp [har, Matrix.single_apply_same]
        · simp [Matrix.single_apply_of_row_ne (Ne.symm har), har]
      · have hne : I c ≠ k := fun heq ↦ hc (hinj (heq.trans hp.symm))
        simp [M, Matrix.updateCol_ne hc, Matrix.single_apply_of_col_ne _ _ hne.symm]
    have hdet : ∀ t : ℝ, ((J + t • Matrix.single b k 1).submatrix A I).det =
        M.det + t * (Matrix.updateCol M p u).det := fun t ↦ by
      rw [hmat t, Matrix.det_updateCol_add]
      have hsmul : (M.updateCol p (t • u)).det = t * (M.updateCol p u).det := by
        rw [Matrix.det_updateCol_smul]
      have hsame : Matrix.updateCol M p (fun r ↦ M r p) = M := by
        ext r c; by_cases hc : c = p <;> simp [hc]
      rw [hsame, hsmul]
    simp_rw [hdet]
    have hd1 : HasDerivAt (fun t : ℝ ↦ M.det + t * (Matrix.updateCol M p u).det)
        (0 + 1 * (Matrix.updateCol M p u).det) 0 :=
      (hasDerivAt_const (0 : ℝ) M.det).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
    have hd2 : HasDerivAt (fun t : ℝ ↦ (M.det + t * (Matrix.updateCol M p u).det) ^ 2)
        (2 * (M.det + 0 * (Matrix.updateCol M p u).det) ^ 1 *
          (0 + 1 * (Matrix.updateCol M p u).det)) 0 := hd1.pow 2
    convert hd2 using 1; ring
  · have hconst : ∀ t : ℝ, ((J + t • Matrix.single b k 1).submatrix A I).det ^ 2 =
        (J.submatrix A I).det ^ 2 := fun t ↦ by
      by_cases hinj : Function.Injective I
      · have hno : ∀ c : Fin n, I c ≠ k := fun c hc ↦ h ⟨hinj, c, hc⟩
        have heq : (J + t • Matrix.single b k 1).submatrix A I = J.submatrix A I := by
          ext r c; simp [Matrix.single_apply_of_col_ne _ _ (hno c).symm]
        rw [heq]
      · obtain ⟨c₁, c₂, heq, hne⟩ := Function.not_injective_iff.mp hinj
        rw [Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [heq]),
          Matrix.det_zero_of_column_eq hne (fun r ↦ by simp [heq])]
    simp_rw [hconst]; exact hasDerivAt_const 0 ((J.submatrix A I).det ^ 2)

private def tailFixFinLt {n d : ℕ} (hnd : n ≤ d) : Fin n ≃ {m : Fin d // m.val < n} :=
  { toFun := fun m ↦ ⟨Fin.castLE hnd m, m.isLt⟩, invFun := fun m ↦ ⟨m.1.val, m.2⟩
    left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }

private lemma tailFix_pres {n d : ℕ} (τ σ : Equiv.Perm (Fin d))
    (hσ : ∀ m : Fin d, n ≤ m.val → σ m = τ m) (m : Fin d) :
    ((τ⁻¹ * σ) m).val < n ↔ m.val < n := by
  constructor
  · intro hpm; by_contra hm
    have hτm : (τ⁻¹ * σ) m = m := by simp [Equiv.Perm.mul_apply, hσ m (by omega)]
    rw [hτm] at hpm; exact hm hpm
  · intro hpm; by_contra hnot
    set y := (τ⁻¹ * σ) m
    have hmy : m = y :=
      (σ.injective ((hσ y (by omega)).trans (by simp [y, Equiv.Perm.mul_apply]))).symm
    rw [← hmy] at hnot; exact hnot hpm

private noncomputable def tailFixPermEquiv {n d : ℕ} (hnd : n ≤ d) (τ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin n) ≃
      {σ : Equiv.Perm (Fin d) // ∀ m : Fin d, n ≤ m.val → σ m = τ m} :=
  let finLt := tailFixFinLt hnd
  { toFun := fun π ↦ ⟨τ * π.extendDomain finLt, fun m hm ↦ by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype π finLt (by omega)]⟩
    invFun := fun ⟨σ, hσ⟩ ↦
      Equiv.permCongr finLt.symm ((τ⁻¹ * σ).subtypePerm (tailFix_pres τ σ hσ))
    left_inv := fun π ↦ Equiv.ext fun m ↦ Fin.ext (by
      have hmp : (Fin.castLE hnd m).val < n := m.isLt
      have h1 := Equiv.Perm.extendDomain_apply_subtype π finLt hmp
      have h2 : (τ⁻¹ * (τ * π.extendDomain finLt)) (Fin.castLE hnd m) = (finLt (π m)).1 := by
        rw [inv_mul_cancel_left, h1]; rfl
      change ((τ⁻¹ * (τ * π.extendDomain finLt)) (Fin.castLE hnd m)).val = (π m).val
      rw [h2]; rfl)
    right_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (by
      have hext : (Equiv.permCongr finLt.symm
          ((τ⁻¹ * σ).subtypePerm (tailFix_pres τ σ hσ))).extendDomain finLt = τ⁻¹ * σ := by
        ext m; by_cases hm : m.val < n
        · rw [Equiv.Perm.extendDomain_apply_subtype _ finLt hm]; rfl
        · rw [Equiv.Perm.extendDomain_apply_not_subtype _ finLt hm]
          simp [Equiv.Perm.mul_apply, hσ m (by omega)]
      change τ * _ = σ; rw [hext, mul_inv_cancel_left]) }

private lemma tailFixPermEquiv_apply_castLE {n d : ℕ} (hnd : n ≤ d) (τ : Equiv.Perm (Fin d))
    (π : Equiv.Perm (Fin n)) (m : Fin n) :
    (tailFixPermEquiv hnd τ π).1 (Fin.castLE hnd m) = τ (Fin.castLE hnd (π m)) := by
  have hmp : (Fin.castLE hnd m).val < n := m.isLt
  change (τ * π.extendDomain (tailFixFinLt hnd)) (Fin.castLE hnd m) = _
  rw [Equiv.Perm.mul_apply,
    Equiv.Perm.extendDomain_apply_subtype π (tailFixFinLt hnd) hmp]; rfl

private lemma tailFixPermEquiv_sign {n d : ℕ} (hnd : n ≤ d) (τ : Equiv.Perm (Fin d))
    (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (tailFixPermEquiv hnd τ π).1 * Equiv.Perm.sign τ = Equiv.Perm.sign π := by
  change Equiv.Perm.sign (τ * π.extendDomain (tailFixFinLt hnd)) * Equiv.Perm.sign τ = _
  rw [Equiv.Perm.sign_mul, mul_right_comm, ← sq, Int.units_sq, one_mul,
    Equiv.Perm.sign_extendDomain]

private lemma card_perm_agreeing_head {n d : ℕ} (hnd : n ≤ d)
    (I : Fin n → Fin d) (hinj : Function.Injective I) :
    Fintype.card {τ : Equiv.Perm (Fin d) // ∀ m : Fin n, τ (Fin.castLE hnd m) = I m} =
      Nat.factorial (d - n) := by
  classical
  let Ptail : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun m ↦ n ≤ m.val)
  let T : Finset (Fin d) := Finset.univ \ (Finset.univ.image I)
  have hPtail_card : Ptail.card = d - n := by
    let e : {m : Fin d // m ∈ Ptail} ≃ Fin (d - n) :=
      { toFun := fun m ↦ ⟨m.1.val - n, by
          have hm := (Finset.mem_filter.mp m.2).2; have hmd := m.1.isLt; omega⟩
        invFun := fun k ↦ ⟨⟨k.1 + n, by have hk := k.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        left_inv := fun m ↦ Subtype.ext (Fin.ext (by
          have hm := (Finset.mem_filter.mp m.2).2; dsimp; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_coe Ptail, Fintype.card_congr e, Fintype.card_fin]
  have hT_card : T.card = d - n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  let fAux (e : Ptail ≃ T) (m : Fin d) : Fin d :=
    if hm : m.val < n then I ⟨m.val, hm⟩
    else (e ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).1
  have hfAux_bij : ∀ e : Ptail ≃ T, Function.Bijective (fAux e) := fun e ↦ by
    refine (Fintype.bijective_iff_injective_and_card (fAux e)).mpr ⟨?_, rfl⟩
    intro a b hab
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [fAux, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hinj hab))
    · exfalso; simp only [fAux, ha, hb, ↓reduceDIte] at hab
      have hbmem : b ∈ Ptail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact (Finset.mem_sdiff.mp (e ⟨b, hbmem⟩).2).2
        (hab ▸ Finset.mem_image_of_mem I (Finset.mem_univ _))
    · exfalso; simp only [fAux, ha, hb, ↓reduceDIte] at hab
      have hamem : a ∈ Ptail := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact (Finset.mem_sdiff.mp (e ⟨a, hamem⟩).2).2
        (hab.symm ▸ Finset.mem_image_of_mem I (Finset.mem_univ _))
    · simp only [fAux, ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  have h_equiv :
      {τ : Equiv.Perm (Fin d) // ∀ m : Fin n, τ (Fin.castLE hnd m) = I m} ≃ (Ptail ≃ T) :=
    { toFun := fun τ ↦
        Equiv.ofBijective
          (fun m : Ptail ↦ ⟨τ.1 m.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun himg ↦ by
            rw [Finset.mem_image] at himg; rcases himg with ⟨r, _, hreq⟩
            have hm_eq : Fin.castLE hnd r = m.1 := τ.1.injective ((τ.2 r).trans hreq)
            have hmf := (Finset.mem_filter.mp m.2).2; have hrlt := r.isLt
            have hval := congrArg Fin.val hm_eq; dsimp at hval; omega⟩⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab ↦ Subtype.ext (τ.1.injective (congrArg Subtype.val hab)),
              by rw [Fintype.card_coe, Fintype.card_coe, hPtail_card, hT_card]⟩)
      invFun := fun e ↦
        ⟨Equiv.ofBijective (fAux e) (hfAux_bij e), fun m ↦ by
          simp [Equiv.ofBijective_apply, fAux, m.isLt]⟩
      left_inv := fun τ ↦ Subtype.ext (Equiv.ext fun m ↦ by
        simp only [Equiv.ofBijective_apply, fAux]
        split_ifs with hm
        · exact (τ.2 ⟨m.val, hm⟩).symm
        · rfl)
      right_inv := fun e ↦ Equiv.ext fun m ↦ Subtype.ext (by
        have hmf := (Finset.mem_filter.mp m.2).2; have hnot : ¬ m.1.val < n := by omega
        simp [Equiv.ofBijective_apply, fAux, hnot]) }
  rw [Fintype.card_congr h_equiv]
  have ePT : Ptail ≃ T :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPtail_card])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  rw [Fintype.card_equiv ePT, Fintype.card_coe, hPtail_card]

/-- **Exact Euler–Lagrange derivative formula via the cofactor tensor** (eq. (117) → eq. (122)):
for `1 ≤ n ≤ d` and arbitrary `J : Matrix (Fin (d + 1)) (Fin d) ℝ`,
`∂(skyrmeTermAntisym n J) / ∂(J b k) = (2n / (n! (d - n)!)) ∑ i, J b i * H_i^k(n, d)`. -/
theorem skyrmeTermAntisymDeriv_eq_cofactorH {d n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (b : Fin (d + 1)) (k : Fin d) :
    skyrmeTermAntisymDeriv n J b k =
      (2 * (n : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial (d - n) : ℝ))) *
        ∑ i : Fin d, J b i * skyrmeCofactorH n d (Matrix.rightCauchyGreen J) i k := by
  have hd : 0 < d := lt_of_lt_of_le hn1 hnd
  let z0n : Fin n := ⟨0, hn1⟩
  let z0d : Fin d := ⟨0, hd⟩
  let X (I : Fin n → Fin d) : Matrix (Fin n) (Fin (d + 1)) ℝ := fun r a ↦ J a (I r)
  let Y (I : Fin n → Fin d) : Matrix (Fin (d + 1)) (Fin n) ℝ :=
    fun a c ↦ if c = z0n then (if a = b then 1 else 0) else J a (I c)
  have hd_sum : HasDerivAt (fun t : ℝ ↦ skyrmeTermAntisym n (J + t • Matrix.single b k 1))
      ((Nat.factorial n : ℝ) ^ (-2 : ℤ) *
        ∑ I : Fin n → Fin d, ∑ A : Fin n → Fin (d + 1),
          (if h : Function.Injective I ∧ ∃ p : Fin n, I p = k then
            2 * (J.submatrix A I).det *
              (Matrix.updateCol (J.submatrix A I) h.2.choose
                (fun r ↦ if A r = b then 1 else 0)).det
          else 0)) 0 := by
    simp_rw [skyrmeTermAntisym_def]
    simpa only [Finset.sum_apply] using
      ((HasDerivAt.sum fun I _ ↦ HasDerivAt.sum fun A _ ↦
        hasDerivAt_det_submatrix_single J b k I A).const_mul _)
  rw [skyrmeTermAntisymDeriv_def, hd_sum.deriv]
  let G (I : Fin n → Fin d) (p : Fin n) : ℝ :=
    ∑ A : Fin n → Fin (d + 1), 2 * (J.submatrix A I).det *
      (Matrix.updateCol (J.submatrix A I) p (fun r ↦ if A r = b then 1 else 0)).det
  have hreidx :
      (∑ I : Fin n → Fin d, ∑ A : Fin n → Fin (d + 1),
        (if h : Function.Injective I ∧ ∃ p : Fin n, I p = k then
          2 * (J.submatrix A I).det *
            (Matrix.updateCol (J.submatrix A I) h.2.choose
              (fun r ↦ if A r = b then 1 else 0)).det
        else 0)) =
      ∑ p : Fin n, ∑ I : Fin n → Fin d,
        if Function.Injective I ∧ I p = k then G I p else 0 := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases h : Function.Injective I ∧ ∃ p : Fin n, I p = k
    · simp only [h]
      have hp0 := h.2.choose_spec
      rw [Finset.sum_eq_single h.2.choose]
      · simp [hp0, G]
      · intro p _ hne
        exact ite_eq_right_iff.mpr fun hp ↦ (hne (h.1 (hp.2.trans hp0.symm))).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have h0 : ∀ p : Fin n, ¬ (Function.Injective I ∧ I p = k) :=
        fun p hp ↦ h ⟨hp.1, p, hp.2⟩
      simp [h, h0]
  have hsym_p : ∀ p : Fin n,
      (∑ I : Fin n → Fin d, if Function.Injective I ∧ I p = k then G I p else 0) =
      ∑ I : Fin n → Fin d, if Function.Injective I ∧ I z0n = k then G I z0n else 0 := fun p ↦ by
    let s : Equiv.Perm (Fin n) := Equiv.swap z0n p
    let eI : (Fin n → Fin d) ≃ (Fin n → Fin d) :=
      { toFun := fun I ↦ I ∘ s, invFun := fun I ↦ I ∘ s
        left_inv := fun I ↦ by ext r; simp [s], right_inv := fun I ↦ by ext r; simp [s] }
    refine (Fintype.sum_equiv eI _ _ fun I ↦ ?_).symm
    have hinj_eq : Function.Injective (eI I) ↔ Function.Injective I :=
      ⟨fun h1 a b hab ↦ by
        have hss := h1 (show eI I (s.symm a) = eI I (s.symm b) by simpa [eI] using hab)
        simpa using congrArg s hss,
      fun h1 a b hab ↦ s.injective (h1 hab)⟩
    have hval_eq : (eI I) p = I z0n := by simp [eI, s]
    by_cases hc : Function.Injective I ∧ I z0n = k
    · have hc' : Function.Injective (eI I) ∧ (eI I) p = k := ⟨hinj_eq.mpr hc.1, hval_eq.trans hc.2⟩
      simp only [hc, hc']; dsimp only [G]; refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hJ : J.submatrix A (eI I) = (J.submatrix A I).submatrix id s := rfl
      have hU : Matrix.updateCol (J.submatrix A (eI I)) p (fun r ↦ if A r = b then 1 else 0) =
          (Matrix.updateCol (J.submatrix A I) z0n
            (fun r ↦ if A r = b then 1 else 0)).submatrix id s := by
        ext r c; by_cases hcp : c = p
        · subst hcp; simp [s]
        · have hsc : s c ≠ z0n :=
            fun hsc ↦ hcp (s.injective (hsc.trans (Equiv.swap_apply_right z0n p).symm))
          simp [Matrix.updateCol_ne hcp, Matrix.updateCol_ne hsc, eI]
      rw [hU, hJ, Matrix.det_permute', Matrix.det_permute']
      have hs2 : ((Equiv.Perm.sign s : ℤ) : ℝ) * ((Equiv.Perm.sign s : ℤ) : ℝ) = 1 := by
        exact_mod_cast (by rw [← sq, ← Units.val_pow_eq_pow_val, Int.units_sq]; rfl :
          (Equiv.Perm.sign s : ℤ) * (Equiv.Perm.sign s : ℤ) = 1)
      rw [← one_mul (2 * (J.submatrix A I).det * _), ← hs2]; ring
    · have hc' : ¬ (Function.Injective (eI I) ∧ (eI I) p = k) := by rwa [hinj_eq, hval_eq]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hc' h).elim)]
  have hG_CB : ∀ I : Fin n → Fin d,
      G I z0n = 2 * (Nat.factorial n : ℝ) * (X I * Y I).det := fun I ↦ by
    simp only [G]
    have hpull : ∀ A : Fin n → Fin (d + 1),
        2 * (J.submatrix A I).det *
          (Matrix.updateCol (J.submatrix A I) z0n (fun r ↦ if A r = b then 1 else 0)).det =
        2 * (((X I).submatrix id A).det * ((Y I).submatrix A id).det) := fun A ↦ by
      have hX : ((X I).submatrix id A).det = (J.submatrix A I).det := by
        rw [← Matrix.det_transpose]; rfl
      have hY : (Y I).submatrix A id =
          Matrix.updateCol (J.submatrix A I) z0n (fun r ↦ if A r = b then 1 else 0) := by
        ext r c; rw [Matrix.submatrix_apply]; by_cases hc : c = z0n <;> simp [Y, hc]
      rw [hX, hY, mul_assoc]
    simp_rw [hpull, ← Finset.mul_sum, cauchyBinet_sum_det_mul_det (X I) (Y I)]; ring
  have hRHS_expand :
      (∑ i : Fin d, J b i * skyrmeCofactorH n d (Matrix.rightCauchyGreen J) i k) =
      ∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun τ ↦ τ z0d = k),
        (X (fun m ↦ τ (Fin.castLE hnd m)) * Y (fun m ↦ τ (Fin.castLE hnd m))).det := by
    simp only [skyrmeCofactorH_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hσ_coll : ∀ σ : Equiv.Perm (Fin d),
        (∑ i : Fin d, ∑ τ : Equiv.Perm (Fin d),
          J b i * (if σ z0d = i ∧ τ z0d = k ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
            ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
                Matrix.rightCauchyGreen J (σ m) (τ m)
          else 0)) =
        ∑ τ : Equiv.Perm (Fin d),
          if τ z0d = k ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
            J b (σ z0d) * ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
                Matrix.rightCauchyGreen J (σ m) (τ m)
          else 0 := fun σ ↦ by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_eq_single (σ z0d)]
      · split_ifs <;> simp_all [mul_assoc]
      · intro i _ hi
        have hnot : ¬ (σ z0d = i ∧ τ z0d = k ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m)) :=
          fun h ↦ hi h.1.symm
        simp [hnot]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hsplit : ∀ τ : Equiv.Perm (Fin d),
        (∑ σ : Equiv.Perm (Fin d),
          if τ z0d = k ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
            J b (σ z0d) * ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
                Matrix.rightCauchyGreen J (σ m) (τ m)
          else 0) =
        if τ z0d = k then
          ∑ σ : {σ : Equiv.Perm (Fin d) // ∀ m : Fin d, n ≤ m.val → σ m = τ m},
            J b (σ.1 z0d) * ((Equiv.Perm.sign σ.1 * Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
                Matrix.rightCauchyGreen J (σ.1 m) (τ m)
        else 0 := fun τ ↦ by
      by_cases h : τ z0d = k
      · simp only [h, true_and, ite_true]
        rw [← Finset.sum_filter,
          Finset.sum_subtype (Finset.univ.filter fun σ : Equiv.Perm (Fin d) ↦
            ∀ m : Fin d, n ≤ m.val → σ m = τ m)
            (p := fun σ : Equiv.Perm (Fin d) ↦ ∀ m : Fin d, n ≤ m.val → σ m = τ m)
            (fun _ ↦ by simp)]
      · simp [h]
    rw [Finset.sum_congr rfl fun σ _ ↦ hσ_coll σ, Finset.sum_comm,
      Finset.sum_congr rfl fun τ _ ↦ hsplit τ, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτk : τ z0d = k := (Finset.mem_filter.mp hτ).2
    let Iτ : Fin n → Fin d := fun m ↦ τ (Fin.castLE hnd m)
    rw [← (tailFixPermEquiv hnd τ).sum_comp, Matrix.det_apply (X Iτ * Y Iτ)]
    refine Fintype.sum_equiv (Equiv.refl (Equiv.Perm (Fin n))) _ _ fun π ↦ ?_
    have hπ_val : ∀ m : Fin n, (tailFixPermEquiv hnd τ π).1 (Fin.castLE hnd m) = Iτ (π m) :=
      fun m ↦ tailFixPermEquiv_apply_castLE hnd τ π m
    have hsign : ((Equiv.Perm.sign (tailFixPermEquiv hnd τ π).1 * Equiv.Perm.sign τ : ℤ) : ℝ) =
        ((Equiv.Perm.sign π : ℤ) : ℝ) := by
      exact_mod_cast tailFixPermEquiv_sign hnd τ π
    have hprod_split : (∏ c : Fin n, (X Iτ * Y Iτ) (π c) c) =
        J b (Iτ (π z0n)) * ∏ c ∈ (Finset.univ : Finset (Fin n)).erase z0n,
          Matrix.rightCauchyGreen J (Iτ (π c)) (Iτ c) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ z0n)]
      congr 1
      · rw [Matrix.mul_apply]; simp [X, Y]
      · refine Finset.prod_congr rfl fun c hc ↦ ?_
        have hcz : c ≠ z0n := Finset.ne_of_mem_erase hc
        rw [Matrix.mul_apply, Matrix.rightCauchyGreen_apply]; simp [X, Y, hcz]
    have hprod_match :
        (∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
          Matrix.rightCauchyGreen J ((tailFixPermEquiv hnd τ π).1 m) (τ m)) =
        ∏ c ∈ (Finset.univ : Finset (Fin n)).erase z0n,
          Matrix.rightCauchyGreen J (Iτ (π c)) (Iτ c) := by
      refine Finset.prod_bij (fun m hm ↦ ⟨m.val, (Finset.mem_filter.mp hm).2.2⟩) ?_ ?_ ?_ ?_
      · intro m hm
        have hmf := (Finset.mem_filter.mp hm).2
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by
          have := congrArg Fin.val heq; dsimp [z0n] at this; omega, Finset.mem_univ _⟩
      · intro m₁ _ m₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)
      · intro c hc; have hcz := Finset.ne_of_mem_erase hc
        refine ⟨Fin.castLE hnd c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, c.isLt⟩,
          Fin.ext rfl⟩
        exact Nat.pos_of_ne_zero fun h0 ↦ hcz (Fin.ext h0)
      · intro m hm
        have hmf := (Finset.mem_filter.mp hm).2
        have hm_eq : Fin.castLE hnd ⟨m.val, hmf.2⟩ = m := Fin.ext rfl
        conv_lhs => rw [← hm_eq]
        rw [hπ_val ⟨m.val, hmf.2⟩]
    have hz0_eq : (tailFixPermEquiv hnd τ π).1 z0d = Iτ (π z0n) := by
      have hz : Fin.castLE hnd z0n = z0d := Fin.ext rfl
      rw [← hz, hπ_val z0n]
    simp only [Equiv.refl_apply, Units.smul_def, zsmul_eq_mul]
    rw [hz0_eq, hsign, hprod_match, hprod_split]; ring
  have hfib :
      (∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun τ ↦ τ z0d = k),
        (X (fun m ↦ τ (Fin.castLE hnd m)) * Y (fun m ↦ τ (Fin.castLE hnd m))).det) =
      (Nat.factorial (d - n) : ℝ) *
        ∑ I : Fin n → Fin d, if Function.Injective I ∧ I z0n = k then (X I * Y I).det else 0 := by
    let head (τ : Equiv.Perm (Fin d)) : Fin n → Fin d := fun m ↦ τ (Fin.castLE hnd m)
    have hmap : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun τ ↦ τ z0d = k),
        head τ ∈ (Finset.univ : Finset (Fin n → Fin d)).filter
          (fun I ↦ Function.Injective I ∧ I z0n = k) := fun τ hτ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun a b hab ↦ Fin.ext (by simpa [head] using congrArg Fin.val (τ.injective hab)),
        (Finset.mem_filter.mp hτ).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun τ ↦ (X (head τ) * Y (head τ)).det), ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hI' := (Finset.mem_filter.mp hI).2
    have hconst :
        (∑ τ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun τ ↦ τ z0d = k)).filter
          (fun τ ↦ head τ = I), (X (head τ) * Y (head τ)).det) =
        (((Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun τ ↦ τ z0d = k)).filter
          (fun τ ↦ head τ = I)).card * (X I * Y I).det := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]
    have hcard :
        (((Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun τ ↦ τ z0d = k)).filter
          (fun τ ↦ head τ = I)).card = Nat.factorial (d - n) := by
      rw [← card_perm_agreeing_head hnd I hI'.1, Fintype.card_subtype]
      congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, head]
      exact ⟨fun hτ m ↦ congrFun hτ.2 m,
        fun hτ ↦ ⟨by simpa [z0n, z0d] using (hτ z0n).trans hI'.2, funext hτ⟩⟩
    rw [hconst, hcard]
  rw [hreidx]
  simp_rw [hsym_p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRHS_G :
      (∑ I : Fin n → Fin d, if Function.Injective I ∧ I z0n = k then G I z0n else 0) =
      2 * (Nat.factorial n : ℝ) *
        ∑ I : Fin n → Fin d, if Function.Injective I ∧ I z0n = k then (X I * Y I).det else 0 := by
    have hite : ∀ I : Fin n → Fin d,
        (if Function.Injective I ∧ I z0n = k then G I z0n else 0) =
        (2 * (Nat.factorial n : ℝ)) *
          (if Function.Injective I ∧ I z0n = k then (X I * Y I).det else 0) := fun I ↦ by
      split_ifs
      · exact hG_CB I
      · simp
    simp_rw [hite, ← Finset.mul_sum]
  rw [hRHS_G, hRHS_expand, hfib]
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfdn : (Nat.factorial (d - n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - n))
  rw [zpow_neg, zpow_two, ← sq]; field_simp [hfn, hfdn]

/-- Diagonal specialization of `skyrmeTermAntisymDeriv_eq_cofactorH` when `Jᵀ * J` is diagonal. -/
theorem skyrmeTermAntisymDeriv_diagonal {d n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hdiag : Matrix.rightCauchyGreen J = Matrix.diagonal lam)
    (b : Fin (d + 1)) (k : Fin d) :
    skyrmeTermAntisymDeriv n J b k =
      2 * J b k * (MvPolynomial.esymm (Fin d) ℝ (n - 1)).eval (Function.update lam k 0) := by
  rw [skyrmeTermAntisymDeriv_eq_cofactorH hn1 hnd J b k, hdiag]
  have hsum : (∑ i : Fin d, J b i * skyrmeCofactorH n d (Matrix.diagonal lam) i k) =
      J b k * ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - n) : ℝ) *
        (MvPolynomial.esymm (Fin d) ℝ (n - 1)).eval (Function.update lam k 0)) := by
    rw [Finset.sum_eq_single k]
    · rw [skyrmeCofactorH_diagonal hn1 hnd lam k k, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · intro i _ hik
      rw [skyrmeCofactorH_diagonal hn1 hnd lam i k, ite_eq_right_iff.mpr (fun h ↦ (hik h).elim),
        mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  rw [hsum]
  have hfac_n : (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hfac1 : (Nat.factorial (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : (Nat.factorial (d - n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac_n]; field_simp [hn_ne, hfac1, hfac2]

end EulerLagrangeCofactor

end Papers.arxiv_2108_08694
