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

public import PaperLib.Analysis.Matrix.CauchyBinetMinors
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The Generalized Higher-Dimensional Skyrme Model

Formalization of Sections 1–2 (combinatorics, Girard–Newton recurrence, generalized static Skyrme
Lagrangian via strain-tensor invariants and antisymmetrized tensor contractions, metric-weighted
strain tensor, cofactor tensor `Hᵢʲ(n, d)`, and sphere-constraint derivative identities) from
Fadhilla–Gunara–Atmaja (`arXiv:2108.08694v3`).

## Main declarations

- `newtonGirardRecurrence`: Girard–Newton recurrence `k * e_k = ∑_{i=1}^k (-1)^{i-1} e_{k-i} p_i`
  (noting the typo `e_{k-1}` in eq. (3) of the source).
- `skyrmeJacobian`, `weightedJacobian`, `metricStrainTensor`: Jacobian matrix of a target-sphere
  map `φ : ℝ^d → ℝ^{d+1}`, right Cauchy–Green strain tensor `Jᵀ * J`, and metric-weighted
  strain tensor `(J * diag(√g⁻¹))ᵀ * (J * diag(√g⁻¹))`.
- `skyrmeTermAntisym`, `skyrmeTermAntisym_eq_esymm_eigenvalues`, `skyrmeTermAntisym_top`,
  `generalizedSkyrmeLagrangian`, `generalizedSkyrmeLagrangian_eq_esymm`: equivalence of the
  antisymmetrized `n`-fold derivative contraction and elementary symmetric polynomials of the
  strain-tensor eigenvalues.
- `skyrmeCofactorH`, `skyrmeCofactorH_diagonal`, `sum_diag_skyrmeCofactorH`: cofactor tensor
  `Hᵢʲ(n, d)` of eq. (125), its diagonal form for diagonal strain tensors, and contraction with
  `D` giving `n! (d - n)! e_n`.
- `skyrmeField_inner_deriv_eq_zero`, `skyrmeField_inner_secondDeriv_eq_neg_strain`: first- and
  second-order sphere-constraint differential identities `∑ φᵃ φᵃᵢ = 0` and
  `∑ φᵃ ∂ⱼ ∂ᵢ φᵃ = -(Jᵀ J)_{ij}`.
-/

public section

namespace Papers.arxiv_2108_08694

open Finset
open scoped Matrix ContDiff InnerProductSpace

/-! ### 1. Girard–Newton Recurrence for Elementary Symmetric Polynomials -/

section GirardNewton

/-- **Girard–Newton recurrence** for elementary symmetric polynomials and power sums in
`MvPolynomial σ R`: for all `k : ℕ`,
`k * e_k = ∑ i ∈ Icc 1 k, (-1)^(i - 1) * e_{k - i} * p_i`.
(Equation (3) of `arXiv:2108.08694v3` prints `e_{k-1}` in place of `e_{k-i}`.) -/
theorem newtonGirardRecurrence {σ R : Type*} [Fintype σ] [CommRing R] (k : ℕ) :
    (k : MvPolynomial σ R) * MvPolynomial.esymm σ R k =
      ∑ i ∈ Finset.Icc 1 k,
        (-1 : MvPolynomial σ R) ^ (i - 1) * MvPolynomial.esymm σ R (k - i) *
          MvPolynomial.psum σ R i := by
  classical
  rw [MvPolynomial.mul_esymm_eq_sum]
  have hbij :
      (∑ a ∈ (Finset.antidiagonal k).filter (fun a ↦ a.1 < k),
          (-1 : MvPolynomial σ R) ^ a.1 * MvPolynomial.esymm σ R a.1 *
            MvPolynomial.psum σ R a.2) =
        ∑ i ∈ Finset.Icc 1 k,
          (-1 : MvPolynomial σ R) ^ (k - i) * MvPolynomial.esymm σ R (k - i) *
            MvPolynomial.psum σ R i := by
    refine Finset.sum_bij (fun a _ ↦ a.2) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha hb
      exact Prod.ext (by omega) hab
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine ⟨(k - i, i), Finset.mem_filter.mpr ⟨?_, by omega⟩, rfl⟩
      rw [Finset.mem_antidiagonal]
      omega
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      rw [show a.1 = k - a.2 by omega]
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hpow : (-1 : MvPolynomial σ R) ^ (k + 1) * (-1 : MvPolynomial σ R) ^ (k - i) =
      (-1 : MvPolynomial σ R) ^ (i - 1) := by
    rw [← pow_add]
    have heven : Even ((k + 1) + (k - i) - (i - 1)) := ⟨k - i + 1, by omega⟩
    calc (-1 : MvPolynomial σ R) ^ (k + 1 + (k - i))
        = (-1 : MvPolynomial σ R) ^ (((k + 1) + (k - i) - (i - 1)) + (i - 1)) := by
          congr 1; omega
      _ = (-1 : MvPolynomial σ R) ^ ((k + 1) + (k - i) - (i - 1)) *
            (-1 : MvPolynomial σ R) ^ (i - 1) := pow_add _ _ _
      _ = (-1 : MvPolynomial σ R) ^ (i - 1) := by rw [heven.neg_one_pow, one_mul]
  calc (-1 : MvPolynomial σ R) ^ (k + 1) *
        ((-1 : MvPolynomial σ R) ^ (k - i) * MvPolynomial.esymm σ R (k - i) *
          MvPolynomial.psum σ R i)
      = ((-1 : MvPolynomial σ R) ^ (k + 1) * (-1 : MvPolynomial σ R) ^ (k - i)) *
          MvPolynomial.esymm σ R (k - i) * MvPolynomial.psum σ R i := by ring
    _ = (-1 : MvPolynomial σ R) ^ (i - 1) * MvPolynomial.esymm σ R (k - i) *
          MvPolynomial.psum σ R i := by rw [hpow]

end GirardNewton

/-! ### 2. Skyrme Map, Jacobian, and Metric-Weighted Strain Tensors -/

section StrainTensors

/-- Static Jacobian matrix `J a i = ∂_i φ^a(x)` of a map
`φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))` at `x`. -/
noncomputable def skyrmeJacobian {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin d) ℝ :=
  fun a i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) a

/-- Definitional equation for `skyrmeJacobian`. -/
theorem skyrmeJacobian_def {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    skyrmeJacobian φ x = fun a i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) a := by
  rfl

/-- Entry formula for `skyrmeJacobian`. -/
@[simp]
theorem skyrmeJacobian_apply {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin (d + 1)) (i : Fin d) :
    skyrmeJacobian φ x a i = fderiv ℝ φ x (EuclideanSpace.single i 1) a := by
  rfl

/-- The `(i, j)` entry of the right Cauchy–Green strain tensor `Jᵀ * J` of `skyrmeJacobian φ x`
equals the Euclidean inner product of the directional derivatives `∂_i φ(x)` and `∂_j φ(x)`. -/
theorem rightCauchyGreen_skyrmeJacobian_apply {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j =
      ⟪fderiv ℝ φ x (EuclideanSpace.single i 1),
        fderiv ℝ φ x (EuclideanSpace.single j 1)⟫_ℝ := by
  rw [Matrix.rightCauchyGreen_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [skyrmeJacobian_apply, skyrmeJacobian_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Metric-weighted Jacobian `J * diag(√g⁻¹)` associated to an inverse diagonal metric `gInv` on
`Fin d`. -/
noncomputable def weightedJacobian {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin d) ℝ :=
  J * Matrix.diagonal (fun i ↦ Real.sqrt (gInv i))

/-- Definitional equation for `weightedJacobian`. -/
theorem weightedJacobian_def {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    weightedJacobian J gInv = J * Matrix.diagonal (fun i ↦ Real.sqrt (gInv i)) := by
  rfl

/-- Entry formula for `weightedJacobian`. -/
@[simp]
theorem weightedJacobian_apply {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) (a : Fin (d + 1)) (i : Fin d) :
    weightedJacobian J gInv a i = J a i * Real.sqrt (gInv i) := by
  rw [weightedJacobian_def, Matrix.mul_diagonal]

/-- Metric-weighted strain tensor `(J * diag(√g⁻¹))ᵀ * (J * diag(√g⁻¹))`. -/
noncomputable def metricStrainTensor {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.rightCauchyGreen (weightedJacobian J gInv)

/-- Definitional equation for `metricStrainTensor`. -/
theorem metricStrainTensor_def {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    metricStrainTensor J gInv =
      (weightedJacobian J gInv)ᵀ * (weightedJacobian J gInv) := by
  rw [metricStrainTensor, Matrix.rightCauchyGreen_def]

/-- Entry formula for `metricStrainTensor`. -/
@[simp]
theorem metricStrainTensor_apply {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) (i j : Fin d) :
    metricStrainTensor J gInv i j =
      ∑ a : Fin (d + 1), J a i * J a j * Real.sqrt (gInv i) * Real.sqrt (gInv j) := by
  rw [metricStrainTensor, Matrix.rightCauchyGreen_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [weightedJacobian_apply, weightedJacobian_apply]
  ring

/-- Factorization of `metricStrainTensor` as `diag(√g⁻¹) * (Jᵀ * J) * diag(√g⁻¹)`. -/
theorem metricStrainTensor_eq_diag_mul_rightCauchyGreen_mul_diag {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (gInv : Fin d → ℝ) :
    metricStrainTensor J gInv =
      Matrix.diagonal (fun i ↦ Real.sqrt (gInv i)) * Matrix.rightCauchyGreen J *
        Matrix.diagonal (fun i ↦ Real.sqrt (gInv i)) := by
  rw [metricStrainTensor_def, weightedJacobian_def, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.rightCauchyGreen_def]
  simp only [Matrix.mul_assoc]

/-- Diagonal entry of `metricStrainTensor` under `0 ≤ gInv i`. -/
theorem metricStrainTensor_diag {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) {gInv : Fin d → ℝ}
    (hg : ∀ i, 0 ≤ gInv i) (i : Fin d) :
    metricStrainTensor J gInv i i = gInv i * Matrix.rightCauchyGreen J i i := by
  rw [metricStrainTensor_apply, Matrix.rightCauchyGreen_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc J a i * J a i * Real.sqrt (gInv i) * Real.sqrt (gInv i)
      = (Real.sqrt (gInv i) * Real.sqrt (gInv i)) * (J a i * J a i) := by ring
    _ = gInv i * (J a i * J a i) := by rw [Real.mul_self_sqrt (hg i)]

/-- On the unit metric `gInv = 1`, `metricStrainTensor` coincides with `Matrix.rightCauchyGreen`. -/
@[simp]
theorem metricStrainTensor_one {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    metricStrainTensor J (fun _ ↦ 1) = Matrix.rightCauchyGreen J := by
  ext i j
  simp [metricStrainTensor_apply, Matrix.rightCauchyGreen_apply]

end StrainTensors

/-! ### 3. Antisymmetrized Skyrme Terms and Generalized Skyrme Lagrangian -/

section GeneralizedLagrangian

/-- Antisymmetrized `2n`-derivative Skyrme Lagrangian density
`ℒ_{2n} = (n!)⁻² ∑_{I, A} (det J[A, I])²` (eq. (98) of `arXiv:2108.08694v3`). -/
noncomputable def skyrmeTermAntisym {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) : ℝ :=
  (Nat.factorial n : ℝ) ^ (-2 : ℤ) *
    ∑ I : Fin n → Fin d, ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det ^ 2

/-- Definitional equation for `skyrmeTermAntisym`. -/
theorem skyrmeTermAntisym_def {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisym n J =
      (Nat.factorial n : ℝ) ^ (-2 : ℤ) *
        ∑ I : Fin n → Fin d, ∑ A : Fin n → Fin (d + 1), (J.submatrix A I).det ^ 2 := by
  rfl

/-- `skyrmeTermAntisym n J` is always nonnegative. -/
theorem skyrmeTermAntisym_nonneg {d : ℕ} (n : ℕ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    0 ≤ skyrmeTermAntisym n J := by
  rw [skyrmeTermAntisym_def]
  exact mul_nonneg (zpow_nonneg (Nat.cast_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- At `n = 0`, `skyrmeTermAntisym 0 J = 1`. -/
@[simp]
theorem skyrmeTermAntisym_zero {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisym 0 J = 1 := by
  simp [skyrmeTermAntisym_def]

/-- **Equivalence with strain-tensor eigenvalue invariants**: for `n ≤ d`, the antisymmetrized
tensor term `skyrmeTermAntisym n J` equals the `n`-th elementary symmetric polynomial
`e_n(λ₁², …, λ_d²)` of the eigenvalues of the strain tensor `D = Jᵀ * J`. -/
theorem skyrmeTermAntisym_eq_esymm_eigenvalues {d : ℕ} {n : ℕ} (hn : n ≤ d)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisym n J =
      (MvPolynomial.esymm (Fin d) ℝ n).eval
        (Matrix.isHermitian_rightCauchyGreen J).eigenvalues := by
  rw [skyrmeTermAntisym_def, zpow_neg, zpow_two, ← sq, ← div_eq_inv_mul,
    ← Matrix.sum_sq_minors_eq_sum_sq_fullMinors_div J,
    Matrix.esymm_eigenvalues_rightCauchyGreen_eq_sum_sq_minors J
      (by simpa [Fintype.card_fin] using hn)]

/-- **Top-order term identity**: at `n = d`, `skyrmeTermAntisym d J` equals `det (Jᵀ * J)`. -/
theorem skyrmeTermAntisym_top {d : ℕ} (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    skyrmeTermAntisym d J = (Matrix.rightCauchyGreen J).det := by
  rw [skyrmeTermAntisym_eq_esymm_eigenvalues (le_refl d)]
  have hprod : (MvPolynomial.esymm (Fin d) ℝ d).eval
      (Matrix.isHermitian_rightCauchyGreen J).eigenvalues =
      ∏ i : Fin d, (Matrix.isHermitian_rightCauchyGreen J).eigenvalues i := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    have hpow : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.powersetCard_self (Finset.univ : Finset (Fin d))
    rw [hpow, Finset.sum_singleton]
  rw [hprod, (Matrix.isHermitian_rightCauchyGreen J).det_eq_prod_eigenvalues]
  rfl

/-- **Generalized static Skyrme Lagrangian** in `d` spatial dimensions (eq. (86) / (102) of
`arXiv:2108.08694v3`): `ℒ = -(γ₀ V + ∑_{n=1}^d γ_n ℒ_{2n})`. -/
noncomputable def generalizedSkyrmeLagrangian (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) : ℝ :=
  -(γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermAntisym n J)

/-- Definitional equation for `generalizedSkyrmeLagrangian`. -/
theorem generalizedSkyrmeLagrangian_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    generalizedSkyrmeLagrangian d γ₀ γ V J =
      -(γ₀ * V + ∑ n ∈ Finset.Icc 1 d, γ n * skyrmeTermAntisym n J) := by
  rfl

/-- **Generalized Lagrangian via strain-tensor eigenvalues**: rewriting
`generalizedSkyrmeLagrangian` in terms of elementary symmetric polynomials `e_n(λ₁², …, λ_d²)`. -/
theorem generalizedSkyrmeLagrangian_eq_esymm (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) :
    generalizedSkyrmeLagrangian d γ₀ γ V J =
      -(γ₀ * V +
        ∑ n ∈ Finset.Icc 1 d,
          γ n * (MvPolynomial.esymm (Fin d) ℝ n).eval
            (Matrix.isHermitian_rightCauchyGreen J).eigenvalues) := by
  rw [generalizedSkyrmeLagrangian_def]
  congr 2
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  rw [skyrmeTermAntisym_eq_esymm_eigenvalues hn.2]

end GeneralizedLagrangian

/-! ### 4. Cofactor Tensor `Hᵢʲ(n, d)` and Contraction Identities -/

section CofactorTensor

/-- Cofactor tensor `Hᵢʲ(n, d)` of eq. (125) in `arXiv:2108.08694v3`:
`Hᵢʲ(n, d) = ε_{i i₂…i_n k_{n+1}…k_d} ε^{j j₂…j_n k_{n+1}…k_d} ∏_{m=2}^n D_{j_m}^{i_m}`.
The summation runs over permutations `σ, τ` of `Fin d` satisfying `σ 0 = i`, `τ 0 = j`, and
`σ m = τ m` on tail indices `n ≤ m.val`, weighted by Levi-Civita signs. For `d = 0`, `Fin 0`
is empty and the sum is `0`. -/
noncomputable def skyrmeCofactorH (n d : ℕ) (D : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
    if σ ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩ = i ∧
        τ ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩ = j ∧
        (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
      ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
          D (σ m) (τ m)
    else 0

/-- Definitional equation for `skyrmeCofactorH`. -/
theorem skyrmeCofactorH_def (n d : ℕ) (D : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    skyrmeCofactorH n d D i j =
      ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
        if σ ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩ = i ∧
            τ ⟨0, Nat.pos_of_ne_zero (Fin.pos i).ne'⟩ = j ∧
            (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
            ∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
              D (σ m) (τ m)
        else 0 := by
  rfl

private lemma perm_eq_of_diagonal_prod_ne_zero {n d : ℕ} (hd : 0 < d)
    {D : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ a b : Fin d, a ≠ b → D a b = 0)
    {σ τ : Equiv.Perm (Fin d)}
    (h0 : σ ⟨0, hd⟩ = τ ⟨0, hd⟩ → False)
    (htail : ∀ m : Fin d, n ≤ m.val → σ m = τ m)
    (hm : ∀ m : Fin d, 1 ≤ m.val → m.val < n → D (σ m) (τ m) ≠ 0) : False := by
  have h1n : ∀ m : Fin d, 1 ≤ m.val → σ m = τ m := by
    intro m hm1
    by_cases hmn : m.val < n
    · by_contra hne
      exact hm m hm1 hmn (hdiag _ _ hne)
    · exact htail m (Nat.le_of_not_lt hmn)
  have hmem : ∀ a : Fin d, (∃ m : Fin d, 1 ≤ m.val ∧ τ m = a) ↔ a ≠ τ ⟨0, hd⟩ := by
    intro a
    constructor
    · rintro ⟨m, hm1, rfl⟩ heq
      have hm0 : m = ⟨0, hd⟩ := τ.injective heq
      have hmval : m.val = 0 := congrArg Fin.val hm0
      omega
    · intro hne
      refine ⟨τ.symm a, ?_, τ.apply_symm_apply a⟩
      by_contra h0'
      have hsym : τ.symm a = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
      exact hne (by simpa [hsym] using (τ.apply_symm_apply a).symm)
  have h0_eq : σ ⟨0, hd⟩ = τ ⟨0, hd⟩ := by
    by_contra hne
    have hnot : ¬ (∃ m : Fin d, 1 ≤ m.val ∧ τ m = σ ⟨0, hd⟩) := by
      intro ⟨m, hm1, hm_eq⟩
      have hm_eq' : σ m = σ ⟨0, hd⟩ := (h1n m hm1).trans hm_eq
      have hm0 : m = ⟨0, hd⟩ := σ.injective hm_eq'
      have hmval : m.val = 0 := congrArg Fin.val hm0
      omega
    have hEq := (hmem (σ ⟨0, hd⟩)).not.mp hnot
    exact hne (not_ne_iff.mp hEq)
  exact h0 h0_eq

private lemma perm_eq_of_diagonal_prod_full {n d : ℕ} (hd : 0 < d)
    {lam : Fin d → ℝ} {σ τ : Equiv.Perm (Fin d)} {i j : Fin d}
    (hσ0 : σ ⟨0, hd⟩ = i) (hτ0 : τ ⟨0, hd⟩ = j)
    (htail : ∀ m : Fin d, n ≤ m.val → σ m = τ m)
    (hprod : (∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
        Matrix.diagonal lam (σ m) (τ m)) ≠ 0) :
    i = j ∧ ∀ m : Fin d, σ m = τ m := by
  have hm : ∀ m : Fin d, 1 ≤ m.val → m.val < n →
      Matrix.diagonal lam (σ m) (τ m) ≠ 0 := by
    intro m hm1 hmn heq
    apply hprod
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1, hmn⟩) heq
  have h1n : ∀ m : Fin d, 1 ≤ m.val → σ m = τ m := by
    intro m hm1
    by_cases hmn : m.val < n
    · by_contra hne
      exact hm m hm1 hmn (Matrix.diagonal_apply_ne lam hne)
    · exact htail m (Nat.le_of_not_lt hmn)
  have hij : i = j := by
    by_contra hne
    exact perm_eq_of_diagonal_prod_ne_zero hd
      (fun a b hab ↦ Matrix.diagonal_apply_ne lam hab)
      (fun h0 ↦ hne (hσ0.symm.trans (h0.trans hτ0)))
      htail hm
  have hall : ∀ m : Fin d, σ m = τ m := by
    intro m
    rcases Nat.eq_zero_or_pos m.val with hm0 | hm1
    · have hm' : m = ⟨0, hd⟩ := Fin.ext hm0
      rw [hm', hσ0, hτ0, hij]
    · exact h1n m hm1
  exact ⟨hij, hall⟩

/-- For a diagonal matrix `D = Matrix.diagonal lam`, off-diagonal components of `skyrmeCofactorH`
vanish. -/
theorem skyrmeCofactorH_diagonal_ne (n d : ℕ) (lam : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    skyrmeCofactorH n d (Matrix.diagonal lam) i j = 0 := by
  have hd : 0 < d := Fin.pos i
  rw [skyrmeCofactorH_def]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  split_ifs with h
  · have hprod_eq : (∏ m ∈ (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n),
        Matrix.diagonal lam (σ m) (τ m)) = 0 := by
      by_contra hne
      exact hij (perm_eq_of_diagonal_prod_full hd h.1 h.2.1 h.2.2 hne).1
    rw [hprod_eq, mul_zero]
  · rfl

private lemma esymm_update_zero_eq_sum_erase {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] (k : ℕ) (f : α → R) (i : α) :
    (MvPolynomial.esymm α R k).eval (Function.update f i 0) =
      ∑ S ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ S, f j := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset α).powersetCard k)
    (fun S ↦ i ∈ S)]
  have h1 : (∑ S ∈ ((Finset.univ : Finset α).powersetCard k).filter (fun S ↦ i ∈ S),
      ∏ j ∈ S, Function.update f i 0 j) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [Finset.mem_filter] at hS
    exact Finset.prod_eq_zero hS.2 (Function.update_self i 0 f)
  have h2 : (∑ S ∈ ((Finset.univ : Finset α).powersetCard k).filter (fun S ↦ i ∉ S),
      ∏ j ∈ S, Function.update f i 0 j) =
      ∑ S ∈ (Finset.univ.erase i).powersetCard k, ∏ j ∈ S, f j := by
    refine Finset.sum_congr ?_ fun S hS ↦ ?_
    · ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase,
        Finset.subset_univ, true_and]
      tauto
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hS
      exact Function.update_of_ne (by rintro rfl; exact hS.1.2 hj) 0 f
  rw [h1, zero_add, h2]

private lemma card_fin_filter_Ico {n d : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    ((Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n)).card = n - 1 := by
  let P₁ : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n)
  let e : {m : Fin d // m ∈ P₁} ≃ Fin (n - 1) :=
    { toFun := fun m ↦ ⟨m.1.val - 1, by
        have hm := (Finset.mem_filter.mp m.2).2
        omega⟩
      invFun := fun k ↦ ⟨⟨k.1 + 1, by have hk := k.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
          by dsimp; have hk := k.2; omega⟩⟩
      left_inv := fun m ↦ Subtype.ext (Fin.ext (by
        have hm := (Finset.mem_filter.mp m.2).2
        dsimp; omega))
      right_inv := fun k ↦ Fin.ext rfl }
  rw [← Fintype.card_coe P₁, Fintype.card_congr e, Fintype.card_fin]

private lemma card_perm_fixing_at_zero_and_subset {n d : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d)
    (i : Fin d) (S : Finset (Fin d)) (hiS : i ∉ S) (hScard : S.card = n - 1) :
    Fintype.card {σ : Equiv.Perm (Fin d) //
      σ ⟨0, Nat.lt_of_lt_of_le hn1 hnd⟩ = i ∧ Finset.image σ
        ((Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n)) = S} =
      Nat.factorial (n - 1) * Nat.factorial (d - n) := by
  classical
  have hd : 0 < d := Nat.lt_of_lt_of_le hn1 hnd
  let z0 : Fin d := ⟨0, hd⟩
  let P₁ : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n)
  let P₂ : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d)).filter (fun m ↦ n ≤ m.val)
  let T : Finset (Fin d) := (Finset.univ.erase i) \ S
  have hP₁_card : P₁.card = n - 1 := card_fin_filter_Ico hn1 hnd
  have hP₂_card : P₂.card = d - n := by
    let e : {m : Fin d // m ∈ P₂} ≃ Fin (d - n) :=
      { toFun := fun m ↦ ⟨m.1.val - n, by
          have hm := (Finset.mem_filter.mp m.2).2
          have hmd := m.1.isLt
          omega⟩
        invFun := fun k ↦ ⟨⟨k.1 + n, by have hk := k.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
        left_inv := fun m ↦ Subtype.ext (Fin.ext (by
          have hm := (Finset.mem_filter.mp m.2).2
          dsimp; omega))
        right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
    rw [← Fintype.card_coe P₂, Fintype.card_congr e, Fintype.card_fin]
  have hT_card : T.card = d - n := by
    have hSsub : S ⊆ Finset.univ.erase i :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩
    rw [Finset.card_sdiff_of_subset hSsub, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, hScard]
    omega
  have hmP₂ : ∀ {m : Fin d}, m ≠ z0 → m ∉ P₁ → m ∈ P₂ := fun {m} hm0 hm1 ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hz0 : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h)
      have hnp1 : ¬ (1 ≤ m.val ∧ m.val < n) := fun h ↦
        hm1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega⟩
  let fAux (e₁ : P₁ ≃ S) (e₂ : P₂ ≃ T) (m : Fin d) : Fin d :=
    if hm0 : m = z0 then i
    else if hm1 : m ∈ P₁ then (e₁ ⟨m, hm1⟩).1
    else (e₂ ⟨m, hmP₂ hm0 hm1⟩).1
  have hfAux_bij : ∀ (e₁ : P₁ ≃ S) (e₂ : P₂ ≃ T), Function.Bijective (fAux e₁ e₂) := by
    intro e₁ e₂
    refine (Fintype.bijective_iff_injective_and_card (fAux e₁ e₂)).mpr ⟨?_, rfl⟩
    intro a b hab
    by_cases ha0 : a = z0 <;> by_cases hb0 : b = z0
    · rw [ha0, hb0]
    · exfalso
      by_cases hb1 : b ∈ P₁
      · simp only [fAux, ha0, hb0, hb1, ↓reduceDIte] at hab
        exact hiS (hab ▸ (e₁ ⟨b, hb1⟩).2)
      · simp only [fAux, ha0, hb0, hb1, ↓reduceDIte] at hab
        have hmem := (Finset.mem_sdiff.mp (e₂ ⟨b, hmP₂ hb0 hb1⟩).2).1
        exact (Finset.mem_erase.mp hmem).1 hab.symm
    · exfalso
      by_cases ha1 : a ∈ P₁
      · simp only [fAux, ha0, hb0, ha1, ↓reduceDIte] at hab
        exact hiS (hab.symm ▸ (e₁ ⟨a, ha1⟩).2)
      · simp only [fAux, ha0, hb0, ha1, ↓reduceDIte] at hab
        have hmem := (Finset.mem_sdiff.mp (e₂ ⟨a, hmP₂ ha0 ha1⟩).2).1
        exact (Finset.mem_erase.mp hmem).1 hab
    · by_cases ha1 : a ∈ P₁ <;> by_cases hb1 : b ∈ P₁
      · simp only [fAux, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
        exact congrArg Subtype.val (e₁.injective (Subtype.ext hab))
      · exfalso
        simp only [fAux, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
        have hbT := (Finset.mem_sdiff.mp (e₂ ⟨b, hmP₂ hb0 hb1⟩).2).2
        exact hbT (hab ▸ (e₁ ⟨a, ha1⟩).2)
      · exfalso
        simp only [fAux, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
        have haT := (Finset.mem_sdiff.mp (e₂ ⟨a, hmP₂ ha0 ha1⟩).2).2
        exact haT (hab.symm ▸ (e₁ ⟨b, hb1⟩).2)
      · simp only [fAux, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
        exact congrArg Subtype.val (e₂.injective (Subtype.ext hab))
  have h_equiv :
      {σ : Equiv.Perm (Fin d) // σ z0 = i ∧ Finset.image σ P₁ = S} ≃
        (P₁ ≃ S) × (P₂ ≃ T) :=
    { toFun := fun σ ↦
        (Equiv.ofBijective
          (fun m : P₁ ↦ ⟨σ.1 m.1,
            Eq.mp (congrArg (σ.1 m.1 ∈ ·) σ.2.2) (Finset.mem_image_of_mem σ.1 m.2)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab ↦ Subtype.ext (σ.1.injective (congrArg Subtype.val hab)),
              by rw [Fintype.card_coe, Fintype.card_coe, hP₁_card, hScard]⟩),
        Equiv.ofBijective
          (fun m : P₂ ↦ ⟨σ.1 m.1, by
            have hm2 := (Finset.mem_filter.mp m.2).2
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro h0
              have hm0 : m.1 = z0 := σ.1.injective (h0.trans σ.2.1.symm)
              have hmval : m.1.val = 0 := congrArg Fin.val hm0
              omega
            · intro hmemS
              have himg : σ.1 m.1 ∈ Finset.image σ.1 P₁ := by
                have h22 := σ.2.2
                rw [h22]
                exact hmemS
              rw [Finset.mem_image] at himg
              rcases himg with ⟨k, hk1, hkeq⟩
              have hkm : k = m.1 := σ.1.injective hkeq
              have hk1' := (Finset.mem_filter.mp hk1).2
              omega⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun a b hab ↦ Subtype.ext (σ.1.injective (congrArg Subtype.val hab)),
              by rw [Fintype.card_coe, Fintype.card_coe, hP₂_card, hT_card]⟩))
      invFun := fun ⟨e₁, e₂⟩ ↦
        ⟨Equiv.ofBijective (fAux e₁ e₂) (hfAux_bij e₁ e₂),
          by simp [Equiv.ofBijective_apply, fAux],
          by
            ext y
            simp only [Finset.mem_image, Equiv.ofBijective_apply]
            constructor
            · rintro ⟨m, hm, rfl⟩
              have hm0 : m ≠ z0 := by
                intro hm0'
                have hmf := (Finset.mem_filter.mp hm).2
                have hmval : m.val = 0 := congrArg Fin.val hm0'
                omega
              simp only [fAux, hm0, hm, ↓reduceDIte]
              exact (e₁ ⟨m, hm⟩).2
            · intro hyS
              obtain ⟨m, hm⟩ := e₁.surjective ⟨y, hyS⟩
              refine ⟨m.1, m.2, ?_⟩
              have hm0 : m.1 ≠ z0 := by
                intro hm0'
                have hmf := (Finset.mem_filter.mp m.2).2
                have hmval : m.1.val = 0 := congrArg Fin.val hm0'
                omega
              simp only [fAux, hm0, m.2, ↓reduceDIte]
              exact congrArg Subtype.val hm⟩
      left_inv := fun σ ↦ by
        ext m
        simp only [Equiv.ofBijective_apply, fAux]
        split_ifs with hm0 hm1
        · rw [hm0, σ.2.1]
        · rfl
        · rfl
      right_inv := fun ⟨e₁, e₂⟩ ↦ by
        ext m <;> simp only [Equiv.ofBijective_apply, fAux]
        · have hm0 : m.1 ≠ z0 := by
            intro hm0'
            have hmf := (Finset.mem_filter.mp m.2).2
            have hmval : m.1.val = 0 := congrArg Fin.val hm0'
            omega
          simp [hm0, m.2]
        · have hm0 : m.1 ≠ z0 := by
            intro hm0'
            have hmf := (Finset.mem_filter.mp m.2).2
            have hmval : m.1.val = 0 := congrArg Fin.val hm0'
            omega
          have hm1 : m.1 ∉ P₁ := by
            intro hm1'
            have h1 := (Finset.mem_filter.mp hm1').2
            have h2 := (Finset.mem_filter.mp m.2).2
            omega
          simp [hm0, hm1] }
  rw [Fintype.card_congr h_equiv, Fintype.card_prod]
  have e1_eq : Fintype.card (P₁ ≃ S) = Nat.factorial (n - 1) := by
    have eS : P₁ ≃ S :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP₁_card])).trans
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    rw [Fintype.card_equiv eS, Fintype.card_coe, hP₁_card]
  have e2_eq : Fintype.card (P₂ ≃ T) = Nat.factorial (d - n) := by
    have eT : P₂ ≃ T :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hP₂_card])).trans
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
    rw [Fintype.card_equiv eT, Fintype.card_coe, hP₂_card]
  rw [e1_eq, e2_eq]

/-- **Diagonal form of the cofactor tensor** (Section 2 of `arXiv:2108.08694v3`): for a diagonal
strain tensor `D = Matrix.diagonal lam` and `1 ≤ n ≤ d`,
`skyrmeCofactorH n d (Matrix.diagonal lam) i j =
  if i = j then (n - 1)! * (d - n)! * e_{n-1}(lam with λᵢ ↦ 0) else 0`. -/
theorem skyrmeCofactorH_diagonal {n d : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d)
    (lam : Fin d → ℝ) (i j : Fin d) :
    skyrmeCofactorH n d (Matrix.diagonal lam) i j =
      if i = j then
        (Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - n) : ℝ) *
          (MvPolynomial.esymm (Fin d) ℝ (n - 1)).eval (Function.update lam i 0)
      else 0 := by
  classical
  split_ifs with hij
  · subst hij
    have hd : 0 < d := Nat.lt_of_lt_of_le hn1 hnd
    let z0 : Fin d := ⟨0, hd⟩
    let P₁ : Finset (Fin d) :=
      (Finset.univ : Finset (Fin d)).filter (fun m ↦ 1 ≤ m.val ∧ m.val < n)
    have hP₁_card : P₁.card = n - 1 := card_fin_filter_Ico hn1 hnd
    rw [skyrmeCofactorH_def]
    have hinner : ∀ σ : Equiv.Perm (Fin d),
        (∑ τ : Equiv.Perm (Fin d),
          if σ z0 = i ∧ τ z0 = i ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
            ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ m ∈ P₁, Matrix.diagonal lam (σ m) (τ m)
          else 0) =
        if σ z0 = i then ∏ m ∈ P₁, lam (σ m) else 0 := by
      intro σ
      by_cases hσ0 : σ z0 = i
      · simp only [hσ0, true_and]
        rw [Finset.sum_eq_single σ]
        · have htau : ∀ m : Fin d, n ≤ m.val → σ m = σ m := fun _ _ ↦ rfl
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hσ0, htau⟩).elim)]
          have hsign : ((Equiv.Perm.sign σ * Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
            have hs : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
              rw [← sq, ← Units.val_pow_eq_pow_val, Int.units_sq]; rfl
            exact_mod_cast hs
          rw [hsign, one_mul]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          rw [Matrix.diagonal_apply_eq]
        · intro τ _ hτσ
          split_ifs with hτ
          · have hprod0 : ∏ m ∈ P₁, Matrix.diagonal lam (σ m) (τ m) = 0 := by
              by_contra hne
              have hall := (perm_eq_of_diagonal_prod_full hd hσ0 hτ.1 hτ.2 hne).2
              exact hτσ (Equiv.ext fun m ↦ (hall m).symm)
            rw [hprod0, mul_zero]
          · rfl
        · intro hmem
          exact (hmem (Finset.mem_univ σ)).elim
      · simp only [hσ0, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hsum_inner :
        (∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
          if σ z0 = i ∧ τ z0 = i ∧ (∀ m : Fin d, n ≤ m.val → σ m = τ m) then
            ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℝ) *
              ∏ m ∈ P₁, Matrix.diagonal lam (σ m) (τ m)
          else 0) =
        ∑ σ : Equiv.Perm (Fin d), if σ z0 = i then ∏ m ∈ P₁, lam (σ m) else 0 :=
      Finset.sum_congr rfl fun σ _ ↦ hinner σ
    rw [hsum_inner, ← Finset.sum_filter]
    have hfib :
        (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))).filter (fun σ ↦ σ z0 = i),
          ∏ m ∈ P₁, lam (σ m)) =
        ∑ S ∈ (Finset.univ.erase i).powersetCard (n - 1),
          ∑ σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
            (fun σ ↦ σ z0 = i)).filter (fun σ : Equiv.Perm (Fin d) ↦ Finset.image (⇑σ) P₁ = S),
            ∏ m ∈ P₁, lam (σ m) := by
      refine (Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin d) ↦ Finset.image (⇑σ) P₁) (fun σ hσ ↦ ?_)
        (fun σ ↦ ∏ m ∈ P₁, lam (σ m))).symm
      rw [Finset.mem_filter] at hσ
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · intro hi_img
        rw [Finset.mem_image] at hi_img
        rcases hi_img with ⟨m, hm1, hmeq⟩
        have hm0 : m = z0 := σ.injective (hmeq.trans hσ.2.symm)
        have hmf := (Finset.mem_filter.mp hm1).2
        have hmval : m.val = 0 := congrArg Fin.val hm0
        omega
      · rw [Finset.card_image_of_injective P₁ σ.injective, hP₁_card]
    rw [hfib, esymm_update_zero_eq_sum_erase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powersetCard, Finset.subset_erase] at hS
    have hterm :
        (∑ σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
            (fun σ ↦ σ z0 = i)).filter (fun σ : Equiv.Perm (Fin d) ↦ Finset.image (⇑σ) P₁ = S),
          ∏ m ∈ P₁, lam (σ m)) =
        ∑ _ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
            (fun σ ↦ σ z0 = i)).filter (fun σ : Equiv.Perm (Fin d) ↦ Finset.image (⇑σ) P₁ = S),
          ∏ k ∈ S, lam k := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_filter] at hσ
      rw [← hσ.2, Finset.prod_image (fun a _ b _ hab ↦ σ.injective hab)]
    rw [hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_fib :
        (((Finset.univ : Finset (Equiv.Perm (Fin d))).filter
          (fun σ ↦ σ z0 = i)).filter
            (fun σ : Equiv.Perm (Fin d) ↦ Finset.image (⇑σ) P₁ = S)).card =
        Nat.factorial (n - 1) * Nat.factorial (d - n) := by
      rw [← card_perm_fixing_at_zero_and_subset hn1 hnd i S hS.1.2 hS.2, Fintype.card_subtype,
        Finset.filter_filter]
    rw [hcard_fib, Nat.cast_mul, mul_assoc]
  · exact skyrmeCofactorH_diagonal_ne n d lam hij

private lemma sum_update_zero_esymm_pred {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] {n : ℕ} (hn1 : 1 ≤ n) (f : α → R) :
    ∑ i : α, f i * (MvPolynomial.esymm α R (n - 1)).eval (Function.update f i 0) =
      (n : R) * (MvPolynomial.esymm α R n).eval f := by
  simp_rw [esymm_update_zero_eq_sum_erase, Finset.mul_sum]
  have h1 :
      (∑ i : α, ∑ S ∈ (Finset.univ.erase i).powersetCard (n - 1), f i * ∏ j ∈ S, f j) =
      ∑ i : α, ∑ T ∈ ((Finset.univ : Finset α).powersetCard n).filter (fun T ↦ i ∈ T),
        ∏ j ∈ T, f j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_bij (fun S _ ↦ insert i S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_insert_self i S⟩
      rw [Finset.card_insert_of_notMem hS.1.2, hS.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ h12
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hS₁ hS₂
      rw [← Finset.erase_insert hS₁.1.2, h12, Finset.erase_insert hS₂.1.2]
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.erase i, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i hT.1.1, ?_⟩, Finset.insert_erase hT.2⟩
      rw [Finset.card_erase_of_mem hT.2, hT.1.2]
    · intro S hS
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hS
      rw [Finset.prod_insert hS.1.2]
  rw [h1]
  have h2 :
      (∑ i : α, ∑ T ∈ ((Finset.univ : Finset α).powersetCard n).filter (fun T ↦ i ∈ T),
        ∏ j ∈ T, f j) =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard n,
        ∑ i ∈ T, ∏ j ∈ T, f j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  rw [h2]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h3 :
      (∑ T ∈ (Finset.univ : Finset α).powersetCard n, (T.card : R) * ∏ j ∈ T, f j) =
      ∑ T ∈ (Finset.univ : Finset α).powersetCard n, (n : R) * ∏ j ∈ T, f j := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [h3, ← Finset.mul_sum]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]

/-- **Contraction of the diagonal cofactor tensor** with `lam`:
`∑ i, lam i * Hᵢⁱ(n, d) = n! * (d - n)! * e_n(lam)` for `1 ≤ n ≤ d`. -/
theorem sum_diag_skyrmeCofactorH {n d : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d)
    (lam : Fin d → ℝ) :
    ∑ i : Fin d, lam i * skyrmeCofactorH n d (Matrix.diagonal lam) i i =
      (Nat.factorial n : ℝ) * (Nat.factorial (d - n) : ℝ) *
        (MvPolynomial.esymm (Fin d) ℝ n).eval lam := by
  have hdiag : ∀ i : Fin d,
      lam i * skyrmeCofactorH n d (Matrix.diagonal lam) i i =
      ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - n) : ℝ)) *
        (lam i * (MvPolynomial.esymm (Fin d) ℝ (n - 1)).eval (Function.update lam i 0)) := by
    intro i
    rw [skyrmeCofactorH_diagonal hn1 hnd lam i i, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    ring
  simp_rw [hdiag, ← Finset.mul_sum, sum_update_zero_esymm_pred hn1 lam]
  have hfac : (n : ℝ) * (Nat.factorial (n - 1) : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  calc ((Nat.factorial (n - 1) : ℝ) * (Nat.factorial (d - n) : ℝ)) *
        ((n : ℝ) * (MvPolynomial.esymm (Fin d) ℝ n).eval lam)
      = ((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) * (Nat.factorial (d - n) : ℝ) *
          (MvPolynomial.esymm (Fin d) ℝ n).eval lam := by ring
    _ = (Nat.factorial n : ℝ) * (Nat.factorial (d - n) : ℝ) *
          (MvPolynomial.esymm (Fin d) ℝ n).eval lam := by rw [hfac]

end CofactorTensor

/-! ### 5. Sphere-Constraint Differential Identities -/

section SphereConstraintIdentities

/-- **First-order sphere-constraint differential identity** (`impEq1` of `arXiv:2108.08694v3`):
if `φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))` satisfies `‖φ y‖ ^ 2 = 1` for
all `y` and is differentiable at `x`, then `⟪φ x, ∂_i φ x⟫ = 0`, i.e.,
`∑ a, φ x a * ∂_i φ x a = 0`. -/
theorem skyrmeField_inner_deriv_eq_zero {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ φ x) (i : Fin d) :
    ∑ a : Fin (d + 1), φ x a * fderiv ℝ φ x (EuclideanSpace.single i 1) a = 0 := by
  have hnorm_deriv : fderiv ℝ (fun y ↦ ‖φ y‖ ^ 2) x =
      (2 : ℕ) • ((innerSL ℝ (φ x)).comp (fderiv ℝ φ x)) :=
    (hdiff.hasFDerivAt.norm_sq).fderiv
  have hconst_deriv : fderiv ℝ (fun y ↦ ‖φ y‖ ^ 2) x = 0 := by
    have hfun : (fun y ↦ ‖φ y‖ ^ 2) = fun _ ↦ (1 : ℝ) := funext hsphere
    rw [hfun, fderiv_const_apply]
  have happly : (2 : ℝ) * ⟪φ x, fderiv ℝ φ x (EuclideanSpace.single i 1)⟫_ℝ = 0 := by
    have h0 := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      (hnorm_deriv.symm.trans hconst_deriv)
    simpa [smul_apply, nsmul_eq_mul, innerSL_apply_apply] using h0
  have hinner0 : ⟪φ x, fderiv ℝ φ x (EuclideanSpace.single i 1)⟫_ℝ = 0 :=
    (mul_eq_zero.mp happly).resolve_left two_ne_zero
  rw [PiLp.inner_apply] at hinner0
  simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinner0

/-- **Second-order sphere-constraint differential identity** (`impEq2` of `arXiv:2108.08694v3`):
for `ContDiff ℝ 2 φ` with `∀ y, ‖φ y‖ ^ 2 = 1`, differentiating `∑ a, φ y a * ∂_i φ y a = 0` in
direction `j` yields
`∑ a, φ x a * (fderiv ℝ (fun y ↦ ∂_i φ y) x (e_j)) a = -(Jᵀ J)_{ij}`. -/
theorem skyrmeField_inner_secondDeriv_eq_neg_strain {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) (hC2 : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∑ a : Fin (d + 1),
        φ x a *
          fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
            (EuclideanSpace.single j 1) a =
      - Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j := by
  have hdiff : Differentiable ℝ φ := hC2.differentiable (by decide)
  have hC1_fderiv : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hC2.fderiv_right (by norm_num)
  have hdiff_fderiv : Differentiable ℝ (fderiv ℝ φ) :=
    hC1_fderiv.differentiable one_ne_zero
  let vi : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let vj : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hdiff_di : Differentiable ℝ (fun y ↦ fderiv ℝ φ y vi) :=
    fun y ↦ (hdiff_fderiv y).clm_apply (differentiableAt_const vi)
  have hinner_zero : (fun y ↦ ⟪φ y, fderiv ℝ φ y vi⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
    ext y
    rw [PiLp.inner_apply]
    have hy := skyrmeField_inner_deriv_eq_zero hsphere (hdiff y) i
    simpa [vi, RCLike.inner_apply, conj_trivial, mul_comm] using hy
  have hderiv_apply :
      fderiv ℝ (fun y ↦ ⟪φ y, fderiv ℝ φ y vi⟫_ℝ) x vj = 0 := by
    rw [hinner_zero, fderiv_const_apply]
    rfl
  rw [fderiv_inner_apply (ℝ) (hdiff x) (hdiff_di x) vj] at hderiv_apply
  have hprod : ⟪φ x, fderiv ℝ (fun y ↦ fderiv ℝ φ y vi) x vj⟫_ℝ =
      - ⟪fderiv ℝ φ x vj, fderiv ℝ φ x vi⟫_ℝ :=
    eq_neg_of_add_eq_zero_left hderiv_apply
  rw [PiLp.inner_apply] at hprod
  have hlhs :
      (∑ a : Fin (d + 1), φ x a * fderiv ℝ (fun y ↦ fderiv ℝ φ y vi) x vj a) =
        ∑ a : Fin (d + 1), ⟪φ x a, fderiv ℝ (fun y ↦ fderiv ℝ φ y vi) x vj a⟫_ℝ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hlhs, hprod, rightCauchyGreen_skyrmeJacobian_apply, real_inner_comm]

end SphereConstraintIdentities

end Papers.arxiv_2108_08694
