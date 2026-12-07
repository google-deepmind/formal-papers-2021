module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Conditional
   Distributions for Quantum Systems", arXiv:2102.01529 (v3), https://arxiv.org/abs/2102.01529,
   DOI: https://doi.org/10.4204/EPTCS.343.1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_01529.MatrixCategory
public import «Papers».arxiv_2102_01529.MatrixConditionals

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Petz Recovery Map Equivalence for Self-Adjoint Matrix Bayes Maps (Example 3.13)

This module completes Example 3.13 (`ex:BayesQM`) of Arthur J. Parzygnat, *Conditional
Distributions for Quantum Systems* (`arXiv:2102.01529v3`).

## Main declarations

* `posDef_inv_spectral_sqrt`, `posSemidef_spectral_sqrt` — spectral decompositions of $\rho^{-1}$,
  $\sqrt{\rho^{-1}}$ for positive definite $\rho > 0$, and $\sqrt{\sigma}$ for positive
  semidefinite $\sigma \ge 0$.
* `matrix_starPreserving_bayes_petz`, `matrix_exists_starPreserving_bayes_petz` — when $F$ is
  $*$-preserving, $\rho > 0$, and $\sigma \ge 0$, $\overline{F}^L = \overline{F}^R$
  (equivalently, existence of a $*$-preserving Bayes map) implies the Petz recovery map formula
  $\overline{F}(X) = \sqrt{\rho^{-1}} F^*(\sqrt{\sigma} X \sqrt{\sigma}) \sqrt{\rho^{-1}}$
  (Eq. 3.15).
* `petzRecoveryLin_isPositiveMap`, `petzRecoveryLin_isCompletelyPositiveMap`,
  `petzRecoveryLin_unital`, `petzRecoveryLin_pu`, `petzRecoveryLin_cpu` — preservation of
  positivity, complete positivity, unitality, PU, and CPU by the Petz recovery map.
* `matrix_starPreserving_bayes_isBayesianInverse`, `matrix_exists_bayesianInverse_petz` —
  existence and uniqueness of Bayesian inverses in `(fdCAlgPUObjectProperty, fdCAlgPUSubcategory)`
  and identification with the Petz recovery map.
* `fdCAlgCPUSubcategory`, `fdCAlgCPUSubcategory_id`, `fdCAlgCPUSubcategory_comp`,
  `stateOfDensity_mem_fdCAlgCPUSubcategory`, `matrix_starPreserving_bayes_isCPUBayesianInverse`,
  `matrix_exists_cpu_bayesianInverse_petz`, `matrix_exists_cpuSubcategory_bayesianInverse_petz` —
  completely positive unital subcategory $\mathbf{fdC\text{*-}AlgCPU}^{\op}$ and CPU
  preservation for Bayesian inverses (Example 3.13).
* `ex3_13_petz_witness` — concrete non-scalar / rank-1 CPU witness on `Fin 2`.
-/

@[expose] public section

namespace Papers.arxiv_2102_01529

open CategoryTheory MatrixAlgOpObj
open scoped ComplexOrder Kronecker Matrix MatrixOrder

universe u

private theorem spectral_cfc_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A V Vstar : Matrix n n ℂ) (d : n → ℝ)
    (hA : A = V * Matrix.diagonal (fun i => (d i : ℂ)) * Vstar)
    (hstar_V : Vstar * V = 1) (hVstar : Vstar = Vᴴ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt A = V * Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Vstar := by
  let Dsqrt := Matrix.diagonal (fun i : n => (Real.sqrt (d i) : ℂ))
  let M := V * Dsqrt * Vstar
  have hM_sq : M * M = A := by
    have hDsq : Dsqrt * Dsqrt = Matrix.diagonal (fun i => (d i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simpa [Dsqrt] using (by exact_mod_cast Real.mul_self_sqrt (hd i) :
          (Real.sqrt (d i) : ℂ) * (Real.sqrt (d i) : ℂ) = (d i : ℂ))
      · simp [Dsqrt, hij]
    simp only [M, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vstar V, hstar_V, one_mul,
      ← Matrix.mul_assoc Dsqrt, hDsq, ← Matrix.mul_assoc, ← hA]
  have hM_psd : M.PosSemidef := by
    have h1 := (Matrix.PosSemidef.diagonal fun i : n =>
      Complex.zero_le_real.mpr (Real.sqrt_nonneg (d i))).mul_mul_conjTranspose_same V
    rwa [← hVstar] at h1
  have hsqrtM : CFC.sqrt (M ^ 2) = M := CFC.sqrt_sq M (Matrix.nonneg_iff_posSemidef.mpr hM_psd)
  rwa [sq, hM_sq] at hsqrtM

/-- Spectral decompositions of $\rho^{-1}$ and $\sqrt{\rho^{-1}}$ for a positive definite
matrix $\rho > 0$. -/
theorem posDef_inv_spectral_sqrt {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) :
    let U : Matrix m m ℂ := (hρ_pos.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
    let Ustar : Matrix m m ℂ := (star hρ_pos.isHermitian.eigenvectorUnitary : Matrix m m ℂ)
    ρ⁻¹ = U * Matrix.diagonal (fun i => ((hρ_pos.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Ustar ∧
    CFC.sqrt ρ⁻¹ =
      U * Matrix.diagonal (fun i =>
        (Real.sqrt (hρ_pos.isHermitian.eigenvalues i)⁻¹ : ℂ)) * Ustar := by
  intro U Ustar
  have hρ := hρ_pos.isHermitian
  have hU_mul : U * Ustar = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hstar_U : Ustar * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hρ_spec : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ.spectral_theorem
  let Dinv := Matrix.diagonal (fun i : m => ((hρ.eigenvalues i)⁻¹ : ℂ))
  have hDinv_mul : Matrix.diagonal (fun i : m => (hρ.eigenvalues i : ℂ)) * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Dinv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ_pos.eigenvalues_pos i).ne')]
    · simp [Dinv, hij]
  have hinv_eq :
      ρ⁻¹ = U * Matrix.diagonal (fun i => (((hρ.eigenvalues i)⁻¹ : ℝ) : ℂ)) * Ustar := by
    have hmul : ρ * (U * Dinv * Ustar) = 1 := by
      rw [hρ_spec]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ustar U, hstar_U, one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), hDinv_mul, one_mul, hU_mul]
    have h1 : ρ⁻¹ = U * Dinv * Ustar := by
      rw [← mul_one ρ⁻¹, ← hmul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hρ_pos.det_pos.ne'.isUnit, one_mul]
    simpa only [Dinv, Complex.ofReal_inv] using h1
  refine ⟨?_, spectral_cfc_sqrt ρ⁻¹ U Ustar _ hinv_eq hstar_U rfl
    fun i => inv_nonneg.mpr (hρ_pos.eigenvalues_pos i).le⟩
  simpa only [Complex.ofReal_inv] using hinv_eq

/-- Spectral decompositions of $\sigma$ and $\sqrt{\sigma}$ for a positive semidefinite
matrix $\sigma \ge 0$. -/
theorem posSemidef_spectral_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ_psd : σ.PosSemidef) :
    let V : Matrix n n ℂ := (hσ_psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
    let Vstar : Matrix n n ℂ := (star hσ_psd.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
    σ = V * Matrix.diagonal (fun j => (hσ_psd.isHermitian.eigenvalues j : ℂ)) * Vstar ∧
    CFC.sqrt σ =
      V * Matrix.diagonal (fun j =>
        (Real.sqrt (hσ_psd.isHermitian.eigenvalues j) : ℂ)) * Vstar := by
  intro V Vstar
  have hσ := hσ_psd.isHermitian
  have hσ_spec : σ = V * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * Vstar := by
    simpa [V, Vstar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ.spectral_theorem
  exact ⟨hσ_spec, spectral_cfc_sqrt σ V Vstar _ hσ_spec
    (Unitary.coe_star_mul_self hσ.eigenvectorUnitary) rfl hσ_psd.eigenvalues_nonneg⟩

/-- **Example 3.13 (Eq. 3.15, Petz recovery map)** (`ex:BayesQM`): when $\rho > 0$ is positive
definite, $\sigma \ge 0$ is positive semidefinite, and $\overline{F}^L = \overline{F}^R$, the
left Bayes map equals the Petz recovery map
$\overline{F}(X) = \sqrt{\rho^{-1}} F^*(\sqrt{\sigma} X \sqrt{\sigma}) \sqrt{\rho^{-1}}$. -/
theorem matrix_starPreserving_bayes_petz {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (ρ : Matrix m m ℂ) (hρ_pos : ρ.PosDef)
    (σ : Matrix n n ℂ) (hσ_psd : σ.PosSemidef)
    (heq : matrixLeftBayesLin F ρ σ = matrixRightBayesLin F ρ σ) :
    matrixLeftBayesLin F ρ σ = petzRecoveryLin F ρ σ := by
  have hρ := hρ_pos.isHermitian
  have hσ := hσ_psd.isHermitian
  have hρ_det_unit : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  let U : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)
  let Ustar : Matrix m m ℂ := (star hρ.eigenvectorUnitary : Matrix m m ℂ)
  let V : Matrix n n ℂ := (hσ.eigenvectorUnitary : Matrix n n ℂ)
  let Vstar : Matrix n n ℂ := (star hσ.eigenvectorUnitary : Matrix n n ℂ)
  have hU_mul : U * Ustar = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hstar_U : Ustar * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hV_mul : V * Vstar = 1 := Unitary.coe_mul_star_self hσ.eigenvectorUnitary
  have hstar_V : Vstar * V = 1 := Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  obtain ⟨hρ_inv_spec, hρ_sqrt_spec⟩ := posDef_inv_spectral_sqrt hρ_pos
  obtain ⟨hσ_spec, hσ_sqrt_spec⟩ := posSemidef_spectral_sqrt hσ_psd
  have hρ_spec : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ.spectral_theorem
  have hcomm : ∀ Y : Matrix n n ℂ,
      Matrix.adjointMap F (σ * Y) * ρ = ρ * Matrix.adjointMap F (Y * σ) := by
    intro Y
    have hmat := congrArg (fun M => ρ * M * ρ) (LinearMap.congr_fun heq Y)
    dsimp only [matrixLeftBayesLin, matrixRightBayesLin, LinearMap.coe_mk, AddHom.coe_mk] at hmat
    rw [← Matrix.mul_assoc ρ ρ⁻¹ _, Matrix.mul_nonsing_inv _ hρ_det_unit, one_mul,
      Matrix.mul_assoc ρ (Matrix.adjointMap F (Y * σ) * ρ⁻¹) ρ,
      Matrix.mul_assoc (Matrix.adjointMap F (Y * σ)) ρ⁻¹ ρ,
      Matrix.nonsing_inv_mul _ hρ_det_unit, mul_one] at hmat
    exact hmat
  let Φtilde : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun Z => Ustar * Matrix.adjointMap F (V * Z * Vstar) * U
      map_add' := fun Z₁ Z₂ => by simp [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c Z => by simp [map_smul] }
  have htilde_comm : ∀ Z : Matrix n n ℂ,
      Φtilde (Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * Z) *
        Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        Φtilde (Z * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) := by
    intro Z
    have hc := congrArg (fun M => Ustar * M * U) (hcomm (V * Z * Vstar))
    have hσL : σ * (V * Z * Vstar) =
        V * (Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * Z) * Vstar := by
      conv_lhs => rw [hσ_spec]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vstar V, hstar_V, one_mul]
    have hσR : (V * Z * Vstar) * σ =
        V * (Z * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) * Vstar := by
      conv_lhs => rw [hσ_spec]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vstar V, hstar_V, one_mul]
    rw [hσL, hσR] at hc
    calc
      Φtilde (Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * Z) *
          Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) =
        Ustar * (Matrix.adjointMap F
          (V * (Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ)) * Z) * Vstar) * ρ) * U := by
        conv_rhs => rw [hρ_spec]
        simp only [Φtilde, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc, hstar_U, mul_one]
      _ = Ustar * (ρ * Matrix.adjointMap F
          (V * (Z * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) * Vstar)) * U := hc
      _ = Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
          Φtilde (Z * Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))) := by
        conv_lhs => rw [hρ_spec]
        simp only [Φtilde, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Ustar U, hstar_U, one_mul]
  have hunit_id : ∀ (j j' : n),
      Matrix.diagonal (fun i => ((hρ.eigenvalues i)⁻¹ : ℂ)) *
        Φtilde (Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) *
          Matrix.single j j' (1 : ℂ)) =
      Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ)) *
        Φtilde (Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ)) *
          Matrix.single j j' (1 : ℂ) *
          Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ))) *
        Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ)) := by
    intro j j'
    have hL : Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) *
        Matrix.single j j' (1 : ℂ) =
        (hσ.eigenvalues j : ℂ) • Matrix.single j j' (1 : ℂ) := by
      ext a b
      by_cases haj : j = a <;> simp [Matrix.single_apply, haj]
    have hR : Matrix.single j j' (1 : ℂ) *
        Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) =
        (hσ.eigenvalues j' : ℂ) • Matrix.single j j' (1 : ℂ) := by
      ext a b
      by_cases hbj : j' = b <;> simp [Matrix.mul_diagonal, Matrix.single_apply, hbj, mul_comm]
    have hsq : Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ)) *
        Matrix.single j j' (1 : ℂ) *
        Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ)) =
        ((Real.sqrt (hσ.eigenvalues j) : ℂ) * (Real.sqrt (hσ.eigenvalues j') : ℂ)) •
          Matrix.single j j' (1 : ℂ) := by
      ext a b
      by_cases haj : j = a <;> by_cases hbj : j' = b
      · subst haj; subst hbj
        simp [Matrix.mul_diagonal]
      · simp [Matrix.mul_diagonal, haj, hbj]
      · simp [Matrix.mul_diagonal, haj]
      · simp [Matrix.mul_diagonal, haj]
    have heig := htilde_comm (Matrix.single j j' (1 : ℂ))
    rw [hL, hR, map_smul, map_smul] at heig
    ext i i'
    have hij := congrFun (congrFun heig i) i'
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hij
    rw [hL, hsq, map_smul, map_smul]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h0 : Φtilde (Matrix.single j j' (1 : ℂ)) i i' = 0
    · simp [h0]
    · have h_ratio_r : hσ.eigenvalues j * hρ.eigenvalues i' =
          hρ.eigenvalues i * hσ.eigenvalues j' := by
        have h1 : ((hσ.eigenvalues j : ℂ) * (hρ.eigenvalues i' : ℂ) -
            (hρ.eigenvalues i : ℂ) * (hσ.eigenvalues j' : ℂ)) *
            Φtilde (Matrix.single j j' (1 : ℂ)) i i' = 0 := by linear_combination hij
        exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h0)
      have hri : 0 < hρ.eigenvalues i := hρ_pos.eigenvalues_pos i
      have hri' : 0 < hρ.eigenvalues i' := hρ_pos.eigenvalues_pos i'
      have hsj_nn : 0 ≤ hσ.eigenvalues j := hσ_psd.eigenvalues_nonneg j
      have hsj'_nn : 0 ≤ hσ.eigenvalues j' := hσ_psd.eigenvalues_nonneg j'
      have hscalar_r : (hρ.eigenvalues i)⁻¹ * hσ.eigenvalues j =
          Real.sqrt (hρ.eigenvalues i)⁻¹ *
            (Real.sqrt (hσ.eigenvalues j) * Real.sqrt (hσ.eigenvalues j')) *
            Real.sqrt (hρ.eigenvalues i')⁻¹ := by
        rcases eq_or_lt_of_le hsj_nn with hsj0 | hsj
        · have hsj'0 : hσ.eigenvalues j' = 0 :=
            (mul_eq_zero.mp (by rw [← h_ratio_r, ← hsj0, zero_mul])).resolve_left hri.ne'
          simp [← hsj0, hsj'0]
        · have hsj' : 0 < hσ.eigenvalues j' := by
            by_contra hle
            push Not at hle
            have hmul0 : hσ.eigenvalues j * hρ.eigenvalues i' = 0 := by
              rw [h_ratio_r, le_antisymm hle hsj'_nn, mul_zero]
            exact (mul_eq_zero.mp hmul0).elim hsj.ne' hri'.ne'
          rw [Real.sqrt_inv, Real.sqrt_inv]
          have hsqrt_eq : Real.sqrt (hσ.eigenvalues j) * Real.sqrt (hρ.eigenvalues i') =
              Real.sqrt (hρ.eigenvalues i) * Real.sqrt (hσ.eigenvalues j') := by
            rw [← Real.sqrt_mul hsj.le, ← Real.sqrt_mul hri.le, h_ratio_r]
          have hdiv : Real.sqrt (hσ.eigenvalues j) / Real.sqrt (hρ.eigenvalues i) =
              Real.sqrt (hσ.eigenvalues j') / Real.sqrt (hρ.eigenvalues i') := by
            rw [div_eq_div_iff (Real.sqrt_pos.mpr hri).ne' (Real.sqrt_pos.mpr hri').ne']
            simpa [mul_comm] using hsqrt_eq
          calc
            (hρ.eigenvalues i)⁻¹ * hσ.eigenvalues j =
                (Real.sqrt (hσ.eigenvalues j) / Real.sqrt (hρ.eigenvalues i)) *
                (Real.sqrt (hσ.eigenvalues j) / Real.sqrt (hρ.eigenvalues i)) := by
              rw [div_mul_div_comm, Real.mul_self_sqrt hsj.le, Real.mul_self_sqrt hri.le,
                div_eq_inv_mul]
            _ = (Real.sqrt (hσ.eigenvalues j) / Real.sqrt (hρ.eigenvalues i)) *
                (Real.sqrt (hσ.eigenvalues j') / Real.sqrt (hρ.eigenvalues i')) :=
              congrArg ((Real.sqrt (hσ.eigenvalues j) / Real.sqrt (hρ.eigenvalues i)) * ·) hdiv
            _ = (Real.sqrt (hρ.eigenvalues i))⁻¹ *
                (Real.sqrt (hσ.eigenvalues j) * Real.sqrt (hσ.eigenvalues j')) *
                (Real.sqrt (hρ.eigenvalues i'))⁻¹ := by ring
      have hscalar_c : ((hρ.eigenvalues i)⁻¹ : ℂ) * (hσ.eigenvalues j : ℂ) =
          (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ) *
            ((Real.sqrt (hσ.eigenvalues j) : ℂ) * (Real.sqrt (hσ.eigenvalues j') : ℂ)) *
            (Real.sqrt (hρ.eigenvalues i')⁻¹ : ℂ) := by exact_mod_cast hscalar_r
      rw [← mul_assoc, hscalar_c]
      ring
  ext Y i i'
  let Z := Vstar * Y * V
  have hYZ : Y = V * Z * Vstar := by
    simp only [Z, Matrix.mul_assoc, ← Matrix.mul_assoc V Vstar, hV_mul, one_mul, mul_one]
  have hZ_expand : Z = ∑ j : n, ∑ j' : n, Z j j' • Matrix.single j j' (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp [Matrix.smul_single]
  have hZ_id : Matrix.diagonal (fun i => ((hρ.eigenvalues i)⁻¹ : ℂ)) *
      Φtilde (Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) * Z) =
    Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ)) *
      Φtilde (Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ)) * Z *
        Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ))) *
      Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ)) := by
    conv_lhs => rw [hZ_expand]
    conv_rhs => rw [hZ_expand]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      map_sum, map_smul, hunit_id]
  have hconj := congrArg (fun M => U * M * Ustar) hZ_id
  have hLHS : U * (Matrix.diagonal (fun i => ((hρ.eigenvalues i)⁻¹ : ℂ)) *
      Φtilde (Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) * Z)) * Ustar =
      matrixLeftBayesLin F ρ σ Y := by
    change _ = ρ⁻¹ * Matrix.adjointMap F (σ * Y)
    have harg : σ * Y = V * (Matrix.diagonal (fun k => (hσ.eigenvalues k : ℂ)) * Z) * Vstar := by
      conv_lhs => rw [hσ_spec, hYZ]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vstar V, hstar_V, one_mul]
    rw [harg]
    conv_rhs => rw [hρ_inv_spec]
    simp only [Φtilde, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [hU_mul, mul_one]
  have hRHS : U * (Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ)) *
      Φtilde (Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ)) * Z *
        Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ))) *
      Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ))) * Ustar =
      petzRecoveryLin F ρ σ Y := by
    change _ = CFC.sqrt ρ⁻¹ * Matrix.adjointMap F (CFC.sqrt σ * Y * CFC.sqrt σ) * CFC.sqrt ρ⁻¹
    have harg : CFC.sqrt σ * Y * CFC.sqrt σ =
        V * (Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ)) * Z *
          Matrix.diagonal (fun k => (Real.sqrt (hσ.eigenvalues k) : ℂ))) * Vstar := by
      conv_lhs => rw [hσ_sqrt_spec, hYZ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vstar V, hstar_V, one_mul, ← Matrix.mul_assoc Vstar V, hstar_V,
        one_mul]
    rw [harg]
    conv_rhs => rw [hρ_sqrt_spec]
    simp only [Φtilde, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rfl
  rw [hLHS, hRHS] at hconj
  exact congrFun (congrFun hconj i) i'

/-- **Example 3.13 (positivity of Petz recovery map, line 962)**: if $F$ is a positive linear
map (`Matrix.IsPositiveMap`), then the Petz recovery map $\overline{F}$ is also positive. -/
theorem petzRecoveryLin_isPositiveMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hF : Matrix.IsPositiveMap F) (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ) :
    Matrix.IsPositiveMap (petzRecoveryLin F ρ σ) := by
  intro X hX
  have hσ_sqrt_herm : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).1
  have hρ_inv_sqrt_herm : (CFC.sqrt ρ⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ⁻¹)).1
  have hmid : (CFC.sqrt σ * X * CFC.sqrt σ).PosSemidef := by
    have h1 := hX.mul_mul_conjTranspose_same (CFC.sqrt σ)
    rwa [hσ_sqrt_herm.eq] at h1
  have hadj : (Matrix.adjointMap F (CFC.sqrt σ * X * CFC.sqrt σ)).PosSemidef :=
    hF.adjointMap hmid
  rw [petzRecoveryLin_apply]
  have hout := hadj.mul_mul_conjTranspose_same (CFC.sqrt ρ⁻¹)
  rwa [hρ_inv_sqrt_herm.eq] at hout

private theorem one_kronecker_inv {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) (k : ℕ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ)⁻¹ =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ⁻¹ := by
  have h1 : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ) *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hρ_pos.det_pos.ne'.isUnit,
      one_mul, one_kronecker_one]
  have hprod_pos : ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ).PosDef :=
    Matrix.PosDef.one.kronecker hρ_pos
  calc
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ)⁻¹ =
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ)⁻¹ *
          (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ) *
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ⁻¹)) := by rw [h1, mul_one]
    _ = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hprod_pos.det_pos.ne'.isUnit, one_mul]

private theorem idTensorMap_adjointMap {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] (k : Type*) [Fintype k] [DecidableEq k]
    (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix.idTensorMap k (Matrix.adjointMap F) =
      Matrix.adjointMap (Matrix.idTensorMap k F) := by
  have := Fintype.ofFinite m
  ext P ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, Matrix.adjointMap_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_comm, Finset.sum_eq_single b]
    · have hsub : (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (b, ·) (a, ·) =
          Matrix.single j i (1 : ℂ) := by
        ext x y; simp [Matrix.single_apply, Prod.mk.injEq]
      rw [hsub]
      refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      simp
    · intro q₁ _ hqb
      have hsub : (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (q₁, ·) (a, ·) = 0 := by
        ext x y; simp [Prod.mk.injEq, hqb.symm]
      simp [hsub]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  · intro p₁ _ hpa
    refine Finset.sum_eq_zero fun p₂ _ => Finset.sum_eq_zero fun q₁ _ =>
      Finset.sum_eq_zero fun q₂ _ => ?_
    have hsub : (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (q₁, ·) (p₁, ·) = 0 := by
      ext x y; simp [Prod.mk.injEq, hpa.symm]
    simp [hsub]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private theorem one_kronecker_mul_submatrix {k m n : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] (A : Matrix n m ℂ) (X : Matrix (k × m) (k × m) ℂ)
    (B : Matrix m n ℂ) (a b : k) :
    (((1 : Matrix k k ℂ) ⊗ₖ A) * X * ((1 : Matrix k k ℂ) ⊗ₖ B)).submatrix (a, ·) (b, ·) =
      A * X.submatrix (a, ·) (b, ·) * B := by
  have hleft (c : k) (i : n) (d : k) (q : m) :
      (((1 : Matrix k k ℂ) ⊗ₖ A) * X) (c, i) (d, q) = ∑ p : m, A i p * X (c, p) (d, q) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single c]
    · simp
    · intro r _ hrc; simp [hrc.symm]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, hleft,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_mul, mul_assoc]
  · intro d _ hdb; simp [hdb]
  · intro h0; exact False.elim (h0 (Finset.mem_univ _))

private theorem idTensorMap_petzRecoveryLin {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (k : ℕ) (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) {σ : Matrix n n ℂ} (hσ_psd : σ.PosSemidef) :
    Matrix.idTensorMap (Fin k) (petzRecoveryLin F ρ σ) =
      petzRecoveryLin (Matrix.idTensorMap (Fin k) F)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ σ) := by
  have hcfc_m : CFC.sqrt ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ⁻¹) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt ρ⁻¹ := by
    let S : Matrix (Fin k × m) (Fin k × m) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt ρ⁻¹
    have hS_psd : S.PosSemidef :=
      Matrix.PosDef.one.posSemidef.kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ⁻¹))
    have hS_sq : S ^ 2 = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ρ⁻¹ := by
      rw [sq]
      change ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt ρ⁻¹) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt ρ⁻¹) = _
      rw [← Matrix.mul_kronecker_mul, one_mul,
        CFC.sqrt_mul_sqrt_self ρ⁻¹ (Matrix.nonneg_iff_posSemidef.mpr hρ_pos.inv.posSemidef)]
    have h := CFC.sqrt_sq S (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
    rwa [hS_sq] at h
  have hcfc_n : CFC.sqrt ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ σ) =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt σ := by
    let S : Matrix (Fin k × n) (Fin k × n) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt σ
    have hS_psd : S.PosSemidef :=
      Matrix.PosDef.one.posSemidef.kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ))
    have hS_sq : S ^ 2 = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ σ := by
      rw [sq]
      change ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt σ) *
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt σ) = _
      rw [← Matrix.mul_kronecker_mul, one_mul,
        CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ_psd)]
    have h := CFC.sqrt_sq S (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
    rwa [hS_sq] at h
  ext X ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, petzRecoveryLin_apply, one_kronecker_inv hρ_pos k,
    hcfc_m, hcfc_n, ← idTensorMap_adjointMap (Fin k) F]
  let Y : Matrix (Fin k × n) (Fin k × n) ℂ :=
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt σ) * X *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ CFC.sqrt σ)
  have hmid : Y.submatrix (a, ·) (b, ·) =
      CFC.sqrt σ * X.submatrix (a, ·) (b, ·) * CFC.sqrt σ :=
    one_kronecker_mul_submatrix (CFC.sqrt σ) X (CFC.sqrt σ) a b
  have hadj_sub :
      (Matrix.idTensorMap (Fin k) (Matrix.adjointMap F) Y).submatrix (a, ·) (b, ·) =
        Matrix.adjointMap F (Y.submatrix (a, ·) (b, ·)) := rfl
  have hout := one_kronecker_mul_submatrix (CFC.sqrt ρ⁻¹)
    (Matrix.idTensorMap (Fin k) (Matrix.adjointMap F) Y) (CFC.sqrt ρ⁻¹) a b
  simpa only [Matrix.submatrix_apply, hadj_sub, hmid] using (congrFun (congrFun hout i) j).symm

/-- **Example 3.13 (complete positivity of Petz recovery map, line 962)**: if $F$ is completely
positive (`Matrix.IsCompletelyPositiveMap`) and $\rho > 0$ is positive definite, $\sigma \ge 0$ is
positive semidefinite, then the Petz recovery map $\overline{F}$ is completely positive. -/
theorem petzRecoveryLin_isCompletelyPositiveMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hF : Matrix.IsCompletelyPositiveMap F) {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef)
    {σ : Matrix n n ℂ} (hσ_psd : σ.PosSemidef) :
    Matrix.IsCompletelyPositiveMap (petzRecoveryLin F ρ σ) := by
  intro k
  rw [idTensorMap_petzRecoveryLin k F hρ_pos hσ_psd]
  exact petzRecoveryLin_isPositiveMap (hF k) _ _

/-- **Example 3.13 (unitality of Petz recovery map, line 962)**: when $F$ is state-preserving
from $(\mathcal{A}, \omega_\rho)$ to $(\mathcal{B}, \xi_\sigma)$ with $\rho > 0$ and
$\sigma \ge 0$, i.e. $\mathrm{Tr}(\sigma F(A)) = \mathrm{Tr}(\rho A)$ for all $A$, the Petz
recovery map $\overline{F}$ is unital ($\overline{F}(\mathds{1}_n) = \mathds{1}_m$). -/
theorem petzRecoveryLin_unital {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef) {σ : Matrix n n ℂ} (hσ_psd : σ.PosSemidef)
    (hstate : ∀ A : Matrix m m ℂ, (σ * F A).trace = (ρ * A).trace) :
    petzRecoveryLin F ρ σ 1 = 1 := by
  have hadj_σ : Matrix.adjointMap F σ = ρ :=
    trace_mul_eq_iff.mp fun A => (Matrix.trace_mul_adjointMap_eq F σ A).trans (hstate A)
  change CFC.sqrt ρ⁻¹ * Matrix.adjointMap F (CFC.sqrt σ * 1 * CFC.sqrt σ) * CFC.sqrt ρ⁻¹ = 1
  rw [mul_one, CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ_psd), hadj_σ]
  obtain ⟨_, hρ_sqrt_spec⟩ := posDef_inv_spectral_sqrt hρ_pos
  have hρ := hρ_pos.isHermitian
  let U : Matrix m m ℂ := (hρ.eigenvectorUnitary : Matrix m m ℂ)
  let Ustar : Matrix m m ℂ := (star hρ.eigenvectorUnitary : Matrix m m ℂ)
  have hU_mul : U * Ustar = 1 := Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hstar_U : Ustar * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hρ_eig : ρ = U * Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ.spectral_theorem
  have hdiag :
      Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ)) *
        (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hri : 0 < hρ.eigenvalues i := hρ_pos.eigenvalues_pos i
      have hsq : (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ) * (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ) =
          ((hρ.eigenvalues i)⁻¹ : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (inv_nonneg.mpr hri.le)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [mul_comm (hρ.eigenvalues i : ℂ), ← mul_assoc, hsq,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hri.ne')]
    · simp [hij]
  conv_lhs => arg 1; arg 1; rw [hρ_sqrt_spec]
  conv_lhs => arg 1; arg 2; rw [hρ_eig]
  conv_lhs => arg 2; rw [hρ_sqrt_spec]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ustar U, hstar_U, one_mul,
    ← Matrix.mul_assoc Ustar U, hstar_U, one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal (fun i => (hρ.eigenvalues i : ℂ))),
    ← Matrix.mul_assoc (Matrix.diagonal (fun i => (Real.sqrt (hρ.eigenvalues i)⁻¹ : ℂ))),
    hdiag, one_mul, hU_mul]

/-- **Example 3.13 (PU preservation of Petz recovery map, line 962)**: if $F$ is positive and
state-preserving with $\rho > 0$ and $\sigma \ge 0$, then the Petz recovery map $\overline{F}$
is positive and unital (PU). -/
theorem petzRecoveryLin_pu {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hF : Matrix.IsPositiveMap F) {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef)
    {σ : Matrix n n ℂ} (hσ_psd : σ.PosSemidef)
    (hstate : ∀ A : Matrix m m ℂ, (σ * F A).trace = (ρ * A).trace) :
    Matrix.IsPositiveMap (petzRecoveryLin F ρ σ) ∧ petzRecoveryLin F ρ σ 1 = 1 :=
  ⟨petzRecoveryLin_isPositiveMap hF ρ σ, petzRecoveryLin_unital F hρ_pos hσ_psd hstate⟩

/-- **Example 3.13 (CPU preservation of Petz recovery map, line 962)**: if $F$ is completely
positive and state-preserving with $\rho > 0$ and $\sigma \ge 0$, then the Petz recovery map
$\overline{F}$ is completely positive and unital (CPU). -/
theorem petzRecoveryLin_cpu {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hF : Matrix.IsCompletelyPositiveMap F) {ρ : Matrix m m ℂ} (hρ_pos : ρ.PosDef)
    {σ : Matrix n n ℂ} (hσ_psd : σ.PosSemidef)
    (hstate : ∀ A : Matrix m m ℂ, (σ * F A).trace = (ρ * A).trace) :
    Matrix.IsCompletelyPositiveMap (petzRecoveryLin F ρ σ) ∧ petzRecoveryLin F ρ σ 1 = 1 :=
  ⟨petzRecoveryLin_isCompletelyPositiveMap hF hρ_pos hσ_psd,
    petzRecoveryLin_unital F hρ_pos hσ_psd hstate⟩

/-- Every density matrix $\rho \ge 0$ with $\mathrm{Tr}(\rho) = 1$ induces a morphism in
`fdCAlgPUSubcategory` (Example 3.13). -/
theorem stateOfDensity_mem_fdCAlgPUSubcategory (A : MatrixAlgOpObj.{u})
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_psd : ρ.PosSemidef) :
    fdCAlgPUSubcategory (stateOfDensity A ρ hρ) := by
  intro X hX
  obtain ⟨C, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self ρ).mp hρ_psd
  obtain ⟨D, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self X).mp hX
  let E : Matrix A.Index A.Index ℂ := C * Dᴴ
  have htr : ((Cᴴ * C) * (Dᴴ * D)).trace = (Eᴴ * E).trace := by
    calc
      ((Cᴴ * C) * (Dᴴ * D)).trace = ((Dᴴ * D) * (Cᴴ * C)).trace := Matrix.trace_mul_comm _ _
      _ = (D * (Cᴴ * (C * Dᴴ))).trace := by
        simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm Dᴴ]; simp only [Matrix.mul_assoc]
      _ = (Eᴴ * E).trace := by
        simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
  let B : Matrix (A.Index × A.Index) PUnit.{u + 1} ℂ := Matrix.of fun p _ => E p.2 p.1
  have hmat : (stateOfDensity A (Cᴴ * C) hρ).toLinearMap (Dᴴ * D) = Bᴴ * B := by
    change Matrix.of (fun _ _ => ((Cᴴ * C) * (Dᴴ * D)).trace) = Bᴴ * B
    rw [htr]
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, B, Fintype.sum_prod_type]
  rw [hmat]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Every Hermitian trace-one matrix $\rho^{\dagger} = \rho$ induces a $*$-preserving state
`stateOfDensity A ρ hρ` in `MatrixAlgOpObj.{u}` (Example 3.13). -/
theorem stateOfDensity_isStarPreserving (A : MatrixAlgOpObj.{u})
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_herm : ρ.IsHermitian) :
    IsStarPreserving (stateOfDensity A ρ hρ) := by
  rw [isStarPreserving_iff_isStarPreservingMap, Matrix.isStarPreservingMap_iff]
  intro X; ext ⟨⟩ ⟨⟩
  simp only [stateOfDensity_apply]
  calc
    (ρ * Xᴴ).trace = (ρᴴ * Xᴴ).trace := by rw [hρ_herm.eq]
    _ = ((X * ρ)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
    _ = star (X * ρ).trace := Matrix.trace_conjTranspose _
    _ = star (ρ * X).trace := by rw [Matrix.trace_mul_comm]

/-- **Example 3.13 (categorical Petz recovery equivalence, Eqs. 3.14–3.15)** (`ex:BayesQM`):
for a $*$-preserving, state-preserving morphism $F : (B, \sigma) \to (A, \rho)$ in
`MatrixAlgOpObj.{u}` with $\rho > 0$ and $\sigma \ge 0$, a $*$-preserving Bayes map
$f_B : A \to B$ exists if and only if $\overline{F}^L = \overline{F}^R$, in which case
$f_B$ is uniquely given by the Petz recovery map
$\overline{F}(X) = \sqrt{\rho^{-1}} F^*(\sqrt{\sigma} X \sqrt{\sigma}) \sqrt{\rho^{-1}}$. -/
theorem matrix_exists_starPreserving_bayes_petz {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (hF : IsStarPreserving F)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_pos : ρ.PosDef)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_psd : σ.PosSemidef)
    (hpres : IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F) :
    ((∃ fB : A ⟶ B, IsStarPreserving fB ∧
        IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) ↔
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ) ∧
    (∀ fB : A ⟶ B, IsStarPreserving fB →
        IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB →
        fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ) := by
  have hρ_inv : IsUnit ρ.det := hρ_pos.det_pos.ne'.isUnit
  have hiff_full := matrix_bayesMap_eq_iff_exists_starPreserving F hF ρ hρ hρ_pos.isHermitian
    hρ_inv σ hσ hσ_psd.isHermitian hpres
  have hex : (∃ fB : A ⟶ B, IsStarPreserving fB ∧
      IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) ↔
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ := by
    constructor
    · rintro ⟨fB, hfB_star, hfB_L⟩
      have hfB_R := (isLeftBayesMap_iff_isRightBayesMap_of_isStarPreserving
        (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB
        (stateOfDensity_isStarPreserving B σ hσ hσ_psd.isHermitian)
        (stateOfDensity_isStarPreserving A ρ hρ hρ_pos.isHermitian) hF hfB_star).mp hfB_L
      exact hiff_full.mpr ⟨fB, hfB_L, hfB_R, hfB_star⟩
    · intro heq
      obtain ⟨fB, hfB_L, _, hfB_star⟩ := hiff_full.mp heq
      exact ⟨fB, hfB_star, hfB_L⟩
  refine ⟨hex, fun fB hfB_star hfB_L => ?_⟩
  obtain ⟨FL, _, hFL_lin, _, hFL_uniq, _⟩ := matrix_bayesMap_unique F ρ hρ hρ_inv σ hσ hpres
  calc
    fB.toLinearMap = FL.toLinearMap := by rw [(hFL_uniq fB).mp hfB_L]
    _ = matrixLeftBayesLin F.toLinearMap ρ σ := hFL_lin
    _ = petzRecoveryLin F.toLinearMap ρ σ :=
      matrix_starPreserving_bayes_petz F.toLinearMap ρ hρ_pos σ hσ_psd
        (hex.mp ⟨fB, hfB_star, hfB_L⟩)

/-- **Example 3.13 (Bayesian inverse in $\mathbf{fdC\text{*-}AlgPU}^{\op}$, line 962)**: when
$F : B \to A$ lies in `fdCAlgPUSubcategory` with $\rho > 0$ and $\sigma \ge 0$, any
$*$-preserving left Bayes map $f_B : A \to B$ is both a left and a right Bayesian inverse in
`(fdCAlgPUObjectProperty, fdCAlgPUSubcategory)` and equals the Petz recovery map. -/
theorem matrix_starPreserving_bayes_isBayesianInverse {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (hF : fdCAlgPUSubcategory F)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_pos : ρ.PosDef)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_psd : σ.PosSemidef)
    (fB : A ⟶ B) (hfB_star : IsStarPreserving fB)
    (hfB_L : IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) :
    IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
    IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
    fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ := by
  have hF_star : IsStarPreserving F := isStarPreserving_of_fdCAlgPUSubcategory hF
  have hpetz : fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ :=
    (matrix_exists_starPreserving_bayes_petz F hF_star ρ hρ hρ_pos σ hσ hσ_psd
      hfB_L.isStatePreserving).2 fB hfB_star hfB_L
  have hfB_pu : fdCAlgPUSubcategory fB := by
    change Matrix.IsPositiveMap fB.toLinearMap
    rw [hpetz]
    exact petzRecoveryLin_isPositiveMap hF ρ σ
  have hL : IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB :=
    ⟨trivial, trivial, trivial,
      stateOfDensity_mem_fdCAlgPUSubcategory B σ hσ hσ_psd,
      stateOfDensity_mem_fdCAlgPUSubcategory A ρ hρ hρ_pos.posSemidef,
      hF, hfB_pu, hfB_L⟩
  have hR : IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB :=
    (isLeftBayesianInverse_iff_isRightBayesianInverse_of_isStarPreserving
      fdCAlgPUObjectProperty fdCAlgPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB
      (stateOfDensity_isStarPreserving B σ hσ hσ_psd.isHermitian)
      (stateOfDensity_isStarPreserving A ρ hρ hρ_pos.isHermitian) hF_star hfB_star).mp hL
  exact ⟨hL, hR, hpetz⟩

/-- **Example 3.13 (existence & uniqueness of Bayesian inverse in
$\mathbf{fdC\text{*-}AlgPU}^{\op}$, line 962)**: when $F : B \to A$ lies in
`fdCAlgPUSubcategory` with $\rho > 0$ and $\sigma \ge 0$, a two-sided Bayesian inverse in
`(fdCAlgPUObjectProperty, fdCAlgPUSubcategory)` exists if and only if
$\overline{F}^L = \overline{F}^R$, in which case any left Bayesian inverse equals the Petz
recovery map. -/
theorem matrix_exists_bayesianInverse_petz {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (hF : fdCAlgPUSubcategory F)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_pos : ρ.PosDef)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_psd : σ.PosSemidef)
    (hpres : IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F) :
    ((∃ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
        IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) ↔
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ) ∧
    (∀ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB →
        fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ) := by
  have hmain := matrix_exists_starPreserving_bayes_petz F
    (isStarPreserving_of_fdCAlgPUSubcategory hF) ρ hρ hρ_pos σ hσ hσ_psd hpres
  refine ⟨⟨?_, ?_⟩, fun fB hL =>
    hmain.2 fB (isStarPreserving_of_fdCAlgPUSubcategory hL.2.2.2.2.2.2.1) hL.isLeftBayesMap⟩
  · rintro ⟨fB, hL, _⟩
    exact hmain.1.mp ⟨fB, isStarPreserving_of_fdCAlgPUSubcategory hL.2.2.2.2.2.2.1,
      hL.isLeftBayesMap⟩
  · intro heq
    obtain ⟨fB, hfB_star, hfB_L⟩ := hmain.1.mpr heq
    obtain ⟨hL, hR, _⟩ :=
      matrix_starPreserving_bayes_isBayesianInverse F hF ρ hρ hρ_pos σ hσ hσ_psd fB hfB_star hfB_L
    exact ⟨fB, hL, hR⟩

/-- Concrete non-degenerate Example 3.13 witness on `Fin 2`: a faithful non-scalar target
density matrix $\rho = \mathrm{diag}(1/3, 2/3) > 0$, a singular rank-1 pure source density matrix
$\sigma = \mathrm{diag}(1, 0) \ge 0$ ($\neg \sigma.\mathrm{PosDef}$), and a completely positive
unital state-preserving channel $F : (B, \sigma) \to (A, \rho)$ admitting a unique Bayesian
inverse $f_B = \overline{F}$ in `(fdCAlgPUObjectProperty, fdCAlgPUSubcategory)` which is CPU and
agrees with `petzRecoveryLin F.toLinearMap ρ σ`. -/
theorem ex3_13_petz_witness :
    ∃ (A B : MatrixAlgOpObj.{0}) (F : B ⟶ A) (fB : A ⟶ B)
      (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1)
      (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1),
      ρ.PosDef ∧ (¬ ∃ c : ℂ, ρ = c • 1) ∧
      σ.PosSemidef ∧ ¬ σ.PosDef ∧
      Matrix.IsCompletelyPositiveMap F.toLinearMap ∧
      IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F ∧
      IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
        (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
      IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
        (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
      Matrix.IsCompletelyPositiveMap fB.toLinearMap ∧
      fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ := by
  let M₂ : MatrixAlgOpObj.{0} := ⟨Fin 2⟩
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 3 : ℂ), (2 / 3 : ℂ)]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (0 : ℂ)]
  have hρ_tr : ρ.trace = 1 := by simp [ρ, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hσ_tr : σ.trace = 1 := by simp [σ, Matrix.trace_diagonal, Fin.sum_univ_two]
  have hρ_pos : ρ.PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hρ_nonscalar : ¬ ∃ c : ℂ, ρ = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp only [ρ, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00 h11
    rw [← h00] at h11; norm_num at h11
  have hσ_psd : σ.PosSemidef := Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
  have hσ_not_pos : ¬ σ.PosDef := by
    intro hpos
    have hquad := hpos.dotProduct_mulVec_pos
      (x := fun i : Fin 2 => if i = 1 then (1 : ℂ) else 0)
      (fun h0 => by have := congrFun h0 1; simp at this)
    simp [σ, dotProduct, Matrix.mulVec] at hquad
  let F : M₂ ⟶ M₂ :=
    { toLinearMap :=
        { toFun := fun X => (ρ * X).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)
          map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.trace_add, add_smul]
          map_smul' := fun c X => by simp [Matrix.trace_smul, smul_smul] }
      map_one' := by
        change (ρ * 1).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
        rw [mul_one, hρ_tr, one_smul] }
  have hF_cp : Matrix.IsCompletelyPositiveMap F.toLinearMap := by
    intro k X hX
    have hcomb : ((1 / 3 : ℝ) • X.submatrix (·, 0) (·, 0) +
        (2 / 3 : ℝ) • X.submatrix (·, 1) (·, 1)).PosSemidef :=
      ((hX.submatrix (·, 0)).smul (by norm_num : (0 : ℝ) ≤ 1 / 3)).add
        ((hX.submatrix (·, 1)).smul (by norm_num : (0 : ℝ) ≤ 2 / 3))
    have hid : Matrix.idTensorMap (Fin k) F.toLinearMap X =
        ((1 / 3 : ℝ) • X.submatrix (·, 0) (·, 0) + (2 / 3 : ℝ) • X.submatrix (·, 1) (·, 1)) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp only [Matrix.idTensorMap_apply, LinearMap.coe_mk, AddHom.coe_mk, F,
        Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        Matrix.submatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_two, ρ]
      fin_cases i <;> fin_cases j <;> simp
    rw [hid]
    exact hcomb.kronecker Matrix.PosDef.one.posSemidef
  have hadj_F : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.adjointMap F.toLinearMap Y = Y.trace • ρ := by
    refine fun Y => trace_mul_eq_iff.mp fun A => ?_
    rw [Matrix.trace_mul_adjointMap_eq]
    change (Y * ((ρ * A).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace = ((Y.trace • ρ) * A).trace
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      mul_comm]
  have hpres : IsStatePreserving (stateOfDensity M₂ σ hσ_tr) (stateOfDensity M₂ ρ hρ_tr) F := by
    rw [isStatePreserving_stateOfDensity, hadj_F σ, hσ_tr, one_smul]
  have heq : matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ := by
    ext Y i j
    simp only [matrixLeftBayesLin_apply, matrixRightBayesLin_apply, hadj_F]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hρ_pos.det_pos.ne'.isUnit,
      Matrix.mul_nonsing_inv _ hρ_pos.det_pos.ne'.isUnit, Matrix.trace_mul_comm σ Y]
  have hex := matrix_exists_bayesianInverse_petz F hF_cp.isPositiveMap ρ hρ_tr hρ_pos σ hσ_tr
    hσ_psd hpres
  obtain ⟨fB, hL, hR⟩ := hex.1.mpr heq
  have hpetz : fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ := hex.2 fB hL
  exact ⟨M₂, M₂, F, fB, ρ, hρ_tr, σ, hσ_tr, hρ_pos, hρ_nonscalar, hσ_psd, hσ_not_pos,
    hF_cp, hpres, hL, hR, hpetz ▸ petzRecoveryLin_isCompletelyPositiveMap hF_cp hρ_pos hσ_psd,
      hpetz⟩

/-- Completely positive unital subcategory $\mathbf{fdC\text{*-}AlgCPU}^{\op}$ of
`MatrixAlgOpObj.{u}` (Notation 3.11, Example 3.13): morphisms are unital completely positive
$\mathbb{C}$-linear maps (unitality is enforced by `MatrixAlgOpEvenHom`). -/
def fdCAlgCPUSubcategory : CategoryTheory.MorphismProperty MatrixAlgOpObj.{u} :=
  fun _ _ f => Matrix.IsCompletelyPositiveMap f.toLinearMap

@[simp]
theorem fdCAlgCPUSubcategory_iff {A B : MatrixAlgOpObj.{u}} (f : A ⟶ B) :
    fdCAlgCPUSubcategory f ↔ Matrix.IsCompletelyPositiveMap f.toLinearMap :=
  Iff.rfl

/-- Identity morphisms belong to `fdCAlgCPUSubcategory`. -/
theorem fdCAlgCPUSubcategory_id (A : MatrixAlgOpObj.{u}) :
    fdCAlgCPUSubcategory (𝟙 A) := by
  intro k X hX
  have hid : (𝟙 A : A ⟶ A).toLinearMap = LinearMap.id := rfl
  rwa [hid, Matrix.idTensorMap_id]

/-- `fdCAlgCPUSubcategory` is closed under morphism composition. -/
theorem fdCAlgCPUSubcategory_comp {A B C : MatrixAlgOpObj.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : fdCAlgCPUSubcategory f) (hg : fdCAlgCPUSubcategory g) :
    fdCAlgCPUSubcategory (f ≫ g) := by
  intro k X hX
  have hcomp : (f ≫ g).toLinearMap = f.toLinearMap.comp g.toLinearMap := rfl
  rw [hcomp, Matrix.idTensorMap_comp]
  exact hf k (hg k hX)

/-- Every density matrix $\rho \ge 0$ with $\mathrm{Tr}(\rho) = 1$ induces a completely positive
unital state in `fdCAlgCPUSubcategory` (Example 3.13). -/
theorem stateOfDensity_mem_fdCAlgCPUSubcategory (A : MatrixAlgOpObj.{u})
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_psd : ρ.PosSemidef) :
    fdCAlgCPUSubcategory (stateOfDensity A ρ hρ) := by
  intro k Y hY
  obtain ⟨C, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self ρ).mp hρ_psd
  obtain ⟨D, rfl⟩ := (posSemidef_iff_exists_conjTranspose_mul_self Y).mp hY
  let B : Matrix (A.Index × (Fin k × A.Index)) (Fin k × PUnit.{u + 1}) ℂ :=
    Matrix.of fun ir au => ∑ j : A.Index, star (C ir.1 j) * D ir.2 (au.1, j)
  have hmat :
      Matrix.idTensorMap (Fin k) (stateOfDensity A (Cᴴ * C) hρ).toLinearMap (Dᴴ * D) =
        Bᴴ * B := by
    ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    have hlhs :
        Matrix.idTensorMap (Fin k) (stateOfDensity A (Cᴴ * C) hρ).toLinearMap (Dᴴ * D)
          (a, PUnit.unit) (b, PUnit.unit) =
          ∑ l : A.Index, ∑ j : A.Index,
            (∑ i : A.Index, star (C i l) * C i j) *
              (∑ r : Fin k × A.Index, star (D r (a, j)) * D r (b, l)) := by
      simp only [Matrix.idTensorMap_apply, stateOfDensity_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    have hrhs :
        (Bᴴ * B) (a, PUnit.unit) (b, PUnit.unit) =
          ∑ i : A.Index, ∑ r : Fin k × A.Index,
            (∑ j : A.Index, C i j * star (D r (a, j))) *
              (∑ l : A.Index, star (C i l) * D r (b, l)) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, B, star_sum, star_mul', star_star]
    calc
      Matrix.idTensorMap (Fin k) (stateOfDensity A (Cᴴ * C) hρ).toLinearMap (Dᴴ * D)
          (a, PUnit.unit) (b, PUnit.unit)
          = ∑ l : A.Index, ∑ j : A.Index,
              (∑ i : A.Index, star (C i l) * C i j) *
                (∑ r : Fin k × A.Index, star (D r (a, j)) * D r (b, l)) := hlhs
      _ = ∑ i : A.Index, ∑ r : Fin k × A.Index,
            (∑ j : A.Index, C i j * star (D r (a, j))) *
              (∑ l : A.Index, star (C i l) * D r (b, l)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          conv_lhs => arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          refine Finset.sum_congr (M := ℂ) rfl fun i _ => Finset.sum_congr (M := ℂ) rfl fun r _ =>
            Finset.sum_congr (M := ℂ) rfl fun j _ => Finset.sum_congr (M := ℂ) rfl fun l _ => ?_
          ring
      _ = (Bᴴ * B) (a, PUnit.unit) (b, PUnit.unit) := hrhs.symm
  rw [hmat]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- **Example 3.13 (Bayesian inverse in $\mathbf{fdC\text{*-}AlgCPU}^{\op}$, line 962)**: when
$F : B \to A$ lies in `fdCAlgCPUSubcategory` with $\rho > 0$ and $\sigma \ge 0$, any
$*$-preserving left Bayes map $f_B : A \to B$ is both a left and a right Bayesian inverse in
`(fdCAlgPUObjectProperty, fdCAlgCPUSubcategory)` and equals the Petz recovery map. -/
theorem matrix_starPreserving_bayes_isCPUBayesianInverse {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (hF : fdCAlgCPUSubcategory F)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_pos : ρ.PosDef)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_psd : σ.PosSemidef)
    (fB : A ⟶ B) (hfB_star : IsStarPreserving fB)
    (hfB_L : IsLeftBayesMap (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) :
    IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
    IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
    fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ := by
  have hF_star : IsStarPreserving F := isStarPreserving_of_fdCAlgPUSubcategory hF.isPositiveMap
  have hpetz : fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ :=
    (matrix_exists_starPreserving_bayes_petz F hF_star ρ hρ hρ_pos σ hσ hσ_psd
      hfB_L.isStatePreserving).2 fB hfB_star hfB_L
  have hfB_cpu : fdCAlgCPUSubcategory fB := by
    change Matrix.IsCompletelyPositiveMap fB.toLinearMap
    rw [hpetz]
    exact petzRecoveryLin_isCompletelyPositiveMap hF hρ_pos hσ_psd
  have hL : IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB :=
    ⟨trivial, trivial, trivial,
      stateOfDensity_mem_fdCAlgCPUSubcategory B σ hσ hσ_psd,
      stateOfDensity_mem_fdCAlgCPUSubcategory A ρ hρ hρ_pos.posSemidef,
      hF, hfB_cpu, hfB_L⟩
  have hR : IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB :=
    (isLeftBayesianInverse_iff_isRightBayesianInverse_of_isStarPreserving
      fdCAlgPUObjectProperty fdCAlgCPUSubcategory
      (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB
      (stateOfDensity_isStarPreserving B σ hσ hσ_psd.isHermitian)
      (stateOfDensity_isStarPreserving A ρ hρ hρ_pos.isHermitian) hF_star hfB_star).mp hL
  exact ⟨hL, hR, hpetz⟩

/-- **Example 3.13 (CPU preservation for Bayesian inverses, line 962)**: when $F : B \to A$ is
completely positive and unital (`Matrix.IsCompletelyPositiveMap F.toLinearMap`) and
state-preserving with $\rho > 0$ and $\sigma \ge 0$, a two-sided Bayesian inverse $f_B$ in
`(fdCAlgPUObjectProperty, fdCAlgPUSubcategory)` exists if and only if
$\overline{F}^L = \overline{F}^R$, in which case any left Bayesian inverse $f_B$ equals the Petz
recovery map and is completely positive and unital (CPU). -/
theorem matrix_exists_cpu_bayesianInverse_petz {A B : MatrixAlgOpObj.{u}} (F : B ⟶ A)
    (hF : Matrix.IsCompletelyPositiveMap F.toLinearMap)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_pos : ρ.PosDef)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_psd : σ.PosSemidef)
    (hpres : IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F) :
    ((∃ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
        IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) ↔
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ) ∧
    (∀ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB →
        fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ ∧
        Matrix.IsCompletelyPositiveMap fB.toLinearMap ∧
        fB.toLinearMap 1 = 1) := by
  have hmain :=
    matrix_exists_bayesianInverse_petz F hF.isPositiveMap ρ hρ hρ_pos σ hσ hσ_psd hpres
  refine ⟨hmain.1, fun fB hL => ?_⟩
  have hpetz : fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ := hmain.2 fB hL
  refine ⟨hpetz, ?_, fB.map_one'⟩
  rw [hpetz]
  exact petzRecoveryLin_isCompletelyPositiveMap hF hρ_pos hσ_psd

/-- **Example 3.13 (existence & uniqueness of Bayesian inverse in
$\mathbf{fdC\text{*-}AlgCPU}^{\op}$, line 962)**: when $F : B \to A$ lies in
`fdCAlgCPUSubcategory` with $\rho > 0$ and $\sigma \ge 0$, existence of a two-sided (equivalently,
left) Bayesian inverse in `(fdCAlgPUObjectProperty, fdCAlgCPUSubcategory)` is equivalent to
$\overline{F}^L = \overline{F}^R$, in which case any left Bayesian inverse equals the Petz
recovery map. -/
theorem matrix_exists_cpuSubcategory_bayesianInverse_petz {A B : MatrixAlgOpObj.{u}}
    (F : B ⟶ A) (hF : fdCAlgCPUSubcategory F)
    (ρ : Matrix A.Index A.Index ℂ) (hρ : ρ.trace = 1) (hρ_pos : ρ.PosDef)
    (σ : Matrix B.Index B.Index ℂ) (hσ : σ.trace = 1) (hσ_psd : σ.PosSemidef)
    (hpres : IsStatePreserving (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F) :
    ((∃ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB ∧
        IsRightBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) ↔
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ) ∧
    ((∃ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB) ↔
      matrixLeftBayesLin F.toLinearMap ρ σ = matrixRightBayesLin F.toLinearMap ρ σ) ∧
    (∀ fB : A ⟶ B,
        IsLeftBayesianInverse fdCAlgPUObjectProperty fdCAlgCPUSubcategory
          (stateOfDensity B σ hσ) (stateOfDensity A ρ hρ) F fB →
        fB.toLinearMap = petzRecoveryLin F.toLinearMap ρ σ) := by
  have hmain := matrix_exists_starPreserving_bayes_petz F
    (isStarPreserving_of_fdCAlgPUSubcategory hF.isPositiveMap) ρ hρ hρ_pos σ hσ hσ_psd hpres
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun fB hL =>
    hmain.2 fB (isStarPreserving_of_fdCAlgPUSubcategory hL.2.2.2.2.2.2.1.isPositiveMap)
      hL.isLeftBayesMap⟩
  · rintro ⟨fB, hL, _⟩
    exact hmain.1.mp ⟨fB,
      isStarPreserving_of_fdCAlgPUSubcategory hL.2.2.2.2.2.2.1.isPositiveMap,
      hL.isLeftBayesMap⟩
  · intro heq
    obtain ⟨fB, hfB_star, hfB_L⟩ := hmain.1.mpr heq
    obtain ⟨hL, hR, _⟩ :=
      matrix_starPreserving_bayes_isCPUBayesianInverse F hF ρ hρ hρ_pos σ hσ hσ_psd fB
        hfB_star hfB_L
    exact ⟨fB, hL, hR⟩
  · rintro ⟨fB, hL⟩
    exact hmain.1.mp ⟨fB,
      isStarPreserving_of_fdCAlgPUSubcategory hL.2.2.2.2.2.2.1.isPositiveMap,
      hL.isLeftBayesMap⟩
  · intro heq
    obtain ⟨fB, hfB_star, hfB_L⟩ := hmain.1.mpr heq
    obtain ⟨hL, _, _⟩ :=
      matrix_starPreserving_bayes_isCPUBayesianInverse F hF ρ hρ hρ_pos σ hσ hσ_psd fB
        hfB_star hfB_L
    exact ⟨fB, hL⟩

end Papers.arxiv_2102_01529
