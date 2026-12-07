module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.LSEstimatorConsistency

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularized Least-Squares Estimator and Asymptotic Properties for FIR Models

Formalization of Section IV (eqs. (19)–(28b) and Theorem 7, Parts 1–4; Appendix A.6) of
`arXiv:2112.10319v2` under standard Lean axioms, for both pre-windowed (`firDesignMatrix`) and
stationary (`stationaryDesignMatrix`) FIR design matrices:

1. **Definitions & positivity (eqs. (19)–(21))**: `rlsCovMatrix`, `rlsHatS`, kernel-form
   estimator (`rlsEstimator_eq_mul_rlsCovMatrix_inv_mulVec`), and positivity (`posDef_rlsHatS`,
   `eventually_posDef_rlsHatS`, `eventually_posDef_stationary_rlsHatS`).
2. **Resolvent & derivative identities (Theorem 7 Part 4, eqs. (26)–(28b))**:
   `rlsHatS_inv_sub_inv_eq`, `partialDeriv_rlsHatS_inv`, `secondPartialDeriv_rlsHatS_inv`.
3. **Pointwise a.s. convergence (Theorem 7 Part 1, eqs. (22a)–(22e))**: eq. (22a) is
   `tendstoAE_sqrt_N_mul_inv_gram` (`tendstoAE_sqrt_N_mul_inv_stationaryGram`) from
   `LSEstimatorConsistency`; eqs. (22b)–(22e) cover `rlsHatS⁻¹`, its $\sqrt{N}$-rate difference,
   and first partial derivatives (both designs).
4. **Frobenius bounds & uniform compact convergence (Theorem 7 Part 2, eq. (23))**:
   `frobenius_norm_rlsHatS_inv_le`, `frobenius_norm_rlsHatS_inv_lt`, zero-noise counterexample,
   and a.s. uniform compact / convergent-estimate convergence (`tendstoAE_rlsHatS_inv_*`).
5. **Mean-value expansions & counterexample (Theorem 7 Part 3, eqs. (24)–(25))**: entrywise
   Lagrange MVT, Bochner-integral MVT, isotropic scalar specialization, their `eventually_ae_*`
   versions, and `not_exists_single_point_mvt_rlsHatS_diag_posDef`.

## Formalization Notes

1. **Theorem 7(2) (line 518)**: writes strict $\|\hat{S}^{-1}\|_F < \|P^{-1}\|_F$, which fails
   when $\widehat{\sigma^2} = 0$ or $n = 0$ (`exists_rlsHatS_inv_norm_eq_of_zero_noise`);
   non-strict $\le$ holds for $n \le N$ and strict $<$ holds for $n > 0, \widehat{\sigma^2} > 0$.
   It also omits $\hat{\eta}_N \in \widetilde{\Omega}$ eventually a.s. (present in Lemma B.17,
   line 1616; implied by $\eta^* \in \mathrm{int}(\widetilde{\Omega})$).
2. **Theorem 7(3) (eq. (24), lines 526–533)**: writes a single evaluation point $\tilde{\eta}_N$
   across all entries; Lagrange MVT holds entrywise (`rlsHatS_inv_sub_P_inv_entrywise_mvt`) or
   as a Bochner integral (`rlsHatS_inv_sub_P_inv_integral_mvt`), while a single point fails for
   smooth positive-definite diagonal families (`not_exists_single_point_mvt_rlsHatS_diag_posDef`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Section IV Definitions and Positivity (Eqs. (19)–(21)) -/

section RLSDefinitionsAndPositivity

/-- Regularized output covariance matrix $Q = \Phi P \Phi^\top + \sigma^2 I_N$ (eq. (20)). -/
noncomputable def rlsCovMatrix {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (σ_sq : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ)

lemma rlsCovMatrix_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (σ_sq : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    rlsCovMatrix Φ σ_sq P = Φ * P * Φᵀ + σ_sq • (1 : Matrix (Fin N) (Fin N) ℝ) := by rfl

@[simp, grind =]
lemma rlsCovMatrix_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (σ_sq : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin N) :
    rlsCovMatrix Φ σ_sq P i j =
      (Φ * P * Φᵀ) i j + σ_sq * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  simp [rlsCovMatrix_def]

/-- Positive definiteness of `rlsCovMatrix Φ σ_sq P` when `0 < σ_sq` and `P.PosSemidef`. -/
theorem rlsCovMatrix_posDef {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) : (rlsCovMatrix Φ σ_sq P).PosDef := by
  rw [rlsCovMatrix_def]; exact posDef_rlsCovMatrix Φ hσ hP

/-- Kernel-form expression `rlsQMatrix Φ σ_sq P = P * Φᵀ * (rlsCovMatrix Φ σ_sq P)⁻¹`
(eqs. (19c)–(20)). -/
theorem rlsQMatrix_eq_mul_rlsCovMatrix_inv {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (σ_sq : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    rlsQMatrix Φ σ_sq P = P * Φᵀ * (rlsCovMatrix Φ σ_sq P)⁻¹ := by
  rw [rlsQMatrix_def, rlsCovMatrix_def]

/-- Regularized LS estimator via `rlsCovMatrix` (eq. (19c)). -/
theorem rlsEstimator_eq_mul_rlsCovMatrix_inv_mulVec {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Fin N → ℝ) (σ_sq : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    rlsEstimator Φ Y σ_sq P = (P * Φᵀ * (rlsCovMatrix Φ σ_sq P)⁻¹) *ᵥ Y := by
  rw [rlsEstimator_def, rlsQMatrix_eq_mul_rlsCovMatrix_inv]

/-- Empirical regularized prior covariance matrix
$\hat{S}(\eta) = P(\eta) + \widehat{\sigma^2}(\Phi^\top \Phi)^{-1}$ (eq. (21)). -/
noncomputable def rlsHatS {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P + lsNoiseVarEstimator Φ Y • (Φᵀ * Φ)⁻¹

lemma rlsHatS_def {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    rlsHatS Φ Y P = P + lsNoiseVarEstimator Φ Y • (Φᵀ * Φ)⁻¹ := by rfl

@[simp, grind =]
lemma rlsHatS_apply {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rlsHatS Φ Y P i j = P i j + lsNoiseVarEstimator Φ Y * (Φᵀ * Φ)⁻¹ i j := by
  simp [rlsHatS_def]

/-- Nonnegativity of `lsNoiseVarEstimator Φ Y` whenever `n ≤ N`. -/
theorem lsNoiseVarEstimator_nonneg_of_le {N n : ℕ} (hnN : n ≤ N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) : 0 ≤ lsNoiseVarEstimator Φ Y := by
  rw [lsNoiseVarEstimator_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sub_nonneg.mpr (Nat.cast_le.mpr hnN))

/-- Positive definiteness of `rlsHatS Φ Y P` when `Φᵀ * Φ` and `P` are positive definite and
`0 ≤ lsNoiseVarEstimator Φ Y`. -/
theorem posDef_rlsHatS {N n : ℕ} {Φ : Matrix (Fin N) (Fin n) ℝ} {Y : Fin N → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hGram : (Φᵀ * Φ).PosDef) (hP : P.PosDef)
    (hσ : 0 ≤ lsNoiseVarEstimator Φ Y) : (rlsHatS Φ Y P).PosDef := by
  rw [rlsHatS_def]; exact hP.add_posSemidef (hGram.inv.posSemidef.smul hσ)

/-- Positive definiteness of `rlsHatS Φ Y P` whenever `n ≤ N`, `(Φᵀ * Φ).PosDef`, and
`P.PosDef`. -/
theorem posDef_rlsHatS_of_le {N n : ℕ} (hnN : n ≤ N) {Φ : Matrix (Fin N) (Fin n) ℝ}
    {Y : Fin N → ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hGram : (Φᵀ * Φ).PosDef) (hP : P.PosDef) :
    (rlsHatS Φ Y P).PosDef :=
  posDef_rlsHatS hGram hP (lsNoiseVarEstimator_nonneg_of_le hnN Φ Y)

private theorem eventually_posDef_rlsHatS_of_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) (Y : (N : ℕ) → Ω → Fin N → ℝ)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef)
    (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, (rlsHatS (M N ω) (Y N ω) P_η).PosDef := by
  filter_upwards [hgram] with ω hω
  filter_upwards [hω, eventually_ge_atTop n] with N hGram hN
  exact posDef_rlsHatS_of_le hN hGram hP_η

/-- Eventual a.e. positive definiteness of `rlsHatS` for the pre-windowed FIR design. -/
theorem eventually_posDef_rlsHatS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) P_η).PosDef :=
  eventually_posDef_rlsHatS_of_gram _ _ hP_η (eventually_posDef_gram hu)

/-- Eventual a.e. positive definiteness of `rlsHatS` for the stationary FIR design. -/
theorem eventually_posDef_stationary_rlsHatS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, (rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) P_η).PosDef :=
  eventually_posDef_rlsHatS_of_gram _ _ hP_η (eventually_posDef_stationaryGram hu)

end RLSDefinitionsAndPositivity

/-! ### 2. Exact Resolvent and Inverse-Derivative Identities (Theorem 7 Part 4) -/

section ResolventAndInverseDerivatives

/-- Unscaled resolvent identity for `rlsHatS Φ Y P_η` with positive-definite `P_η` and
`rlsHatS Φ Y P_η`. -/
theorem rlsHatS_inv_sub_inv_unscaled {N n : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP : P_η.PosDef) (hS : (rlsHatS Φ Y P_η).PosDef) :
    (rlsHatS Φ Y P_η)⁻¹ - P_η⁻¹ =
      -(lsNoiseVarEstimator Φ Y • ((rlsHatS Φ Y P_η)⁻¹ * (Φᵀ * Φ)⁻¹ * P_η⁻¹)) := by
  have hP_unit : IsUnit P_η.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hS_unit : IsUnit (rlsHatS Φ Y P_η).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [matrix_inv_sub_inv hP_unit hS_unit, rlsHatS_def, sub_add_cancel_left, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact $N$-scaled resolvent identity (Section IV, Theorem 7 Part 4, eq. (26)). -/
theorem rlsHatS_inv_sub_inv_eq {N n : ℕ} (hN : 0 < N) (Φ : Matrix (Fin N) (Fin n) ℝ)
    (Y : Fin N → ℝ) {P_η : Matrix (Fin n) (Fin n) ℝ} (hGram : (Φᵀ * Φ).PosDef)
    (hP : P_η.PosDef) (hσ : 0 ≤ lsNoiseVarEstimator Φ Y) :
    (rlsHatS Φ Y P_η)⁻¹ - P_η⁻¹ =
      -(1 / (N : ℝ)) • (lsNoiseVarEstimator Φ Y •
        ((rlsHatS Φ Y P_η)⁻¹ * ((N : ℝ) • (Φᵀ * Φ)⁻¹) * P_η⁻¹)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [rlsHatS_inv_sub_inv_unscaled Φ Y hP (posDef_rlsHatS hGram hP hσ), Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, smul_smul, ← neg_smul, neg_smul]
  rw [← neg_smul]; congr 1; field_simp [hN0]

/-- First-order partial derivative of a parameterized matrix inverse (eq. (27a)). -/
theorem partialDeriv_matrix_inv_eq {p n : ℕ}
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η) (hP_pos : (P_map η).PosDef) :
    partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η =
      -(P_map η)⁻¹ * partialDeriv P_map k η * (P_map η)⁻¹ :=
  partialDeriv_matrix_inv k hP_diff hP_pos

/-- First partial derivatives of `rlsHatS Φ Y (P_map ζ)` equal those of `P_map`. -/
theorem partialDeriv_rlsHatS {N n p : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k : Fin p) (η : Fin p → ℝ) :
    partialDeriv (fun ζ ↦ rlsHatS Φ Y (P_map ζ)) k η = partialDeriv P_map k η := by
  ext r s; simp only [partialDeriv_apply, rlsHatS_apply, fderiv_add_const]

/-- First-order partial derivative of $\hat{S}(\eta)^{-1}$ (Theorem 7 Part 4, eq. (27b)). -/
theorem partialDeriv_rlsHatS_inv {N n p : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η)
    (hGram : (Φᵀ * Φ).PosDef) (hP_pos : (P_map η).PosDef) (hσ : 0 ≤ lsNoiseVarEstimator Φ Y) :
    partialDeriv (fun ζ ↦ (rlsHatS Φ Y (P_map ζ))⁻¹) k η =
      -(rlsHatS Φ Y (P_map η))⁻¹ * partialDeriv P_map k η * (rlsHatS Φ Y (P_map η))⁻¹ := by
  rw [partialDeriv_matrix_inv k
      (fun i j ↦ by simpa only [rlsHatS_apply] using (hP_diff i j).add_const _)
      (posDef_rlsHatS hGram hP_pos hσ),
    partialDeriv_rlsHatS Φ Y P_map k η]

/-- Second-order partial derivative of a parameterized matrix inverse (eq. (28a)). -/
theorem secondPartialDeriv_matrix_inv_eq {p n : ℕ}
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)} {η : Fin p → ℝ}
    (hU : IsOpen U) (hη : η ∈ U) (hP_c2 : ∀ i j, ContDiffOn ℝ 2 (fun ζ ↦ P_map ζ i j) U)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (k l : Fin p) :
    secondPartialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k l η =
      (P_map η)⁻¹ * partialDeriv P_map l η * (P_map η)⁻¹ * partialDeriv P_map k η * (P_map η)⁻¹ -
        (P_map η)⁻¹ * secondPartialDeriv P_map k l η * (P_map η)⁻¹ +
        (P_map η)⁻¹ * partialDeriv P_map k η * (P_map η)⁻¹ * partialDeriv P_map l η *
          (P_map η)⁻¹ :=
  secondPartialDeriv_matrix_inv hU hη hP_c2 hP_pos k l

/-- Second partial derivatives of `rlsHatS Φ Y (P_map ζ)` equal those of `P_map`. -/
theorem secondPartialDeriv_rlsHatS {N n p : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    (P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l : Fin p) (η : Fin p → ℝ) :
    secondPartialDeriv (fun ζ ↦ rlsHatS Φ Y (P_map ζ)) k l η =
      secondPartialDeriv P_map k l η := by
  ext r s; simp_rw [secondPartialDeriv_apply, partialDeriv_rlsHatS]

/-- Second-order partial derivative of $\hat{S}(\eta)^{-1}$ (Theorem 7 Part 4, eq. (28b)). -/
theorem secondPartialDeriv_rlsHatS_inv {N n p : ℕ} (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)} {η : Fin p → ℝ}
    (hU : IsOpen U) (hη : η ∈ U) (hP_c2 : ∀ i j, ContDiffOn ℝ 2 (fun ζ ↦ P_map ζ i j) U)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (hGram : (Φᵀ * Φ).PosDef)
    (hσ : 0 ≤ lsNoiseVarEstimator Φ Y) (k l : Fin p) :
    secondPartialDeriv (fun ζ ↦ (rlsHatS Φ Y (P_map ζ))⁻¹) k l η =
      (rlsHatS Φ Y (P_map η))⁻¹ * partialDeriv P_map l η * (rlsHatS Φ Y (P_map η))⁻¹ *
          partialDeriv P_map k η * (rlsHatS Φ Y (P_map η))⁻¹ -
        (rlsHatS Φ Y (P_map η))⁻¹ * secondPartialDeriv P_map k l η * (rlsHatS Φ Y (P_map η))⁻¹ +
        (rlsHatS Φ Y (P_map η))⁻¹ * partialDeriv P_map k η * (rlsHatS Φ Y (P_map η))⁻¹ *
          partialDeriv P_map l η * (rlsHatS Φ Y (P_map η))⁻¹ := by
  rw [secondPartialDeriv_matrix_inv hU hη
      (fun i j ↦ by simpa only [rlsHatS_apply] using (hP_c2 i j).add contDiffOn_const)
      (fun ζ hζ ↦ posDef_rlsHatS hGram (hP_pos ζ hζ) hσ) k l,
    partialDeriv_rlsHatS Φ Y P_map l η, partialDeriv_rlsHatS Φ Y P_map k η,
    secondPartialDeriv_rlsHatS Φ Y P_map k l η]

end ResolventAndInverseDerivatives

/-! ### 3. Theorem 7 Part 1: Pointwise Almost-Sure Convergence (Eqs. (22a)–(22e)) -/

section TheoremSevenPartOne

private theorem tendstoAE_inv_gram_zero_of_N_mul_inv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hNinv : TendstoAE (fun N ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P) :
    TendstoAE (fun N ω ↦ ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ 0) P := by
  have hprod : TendstoAE (fun N ω ↦ (N : ℝ)⁻¹ • ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹))
      (fun _ ↦ (0 : ℝ) • S₀⁻¹) P :=
    (tendstoAE_iff.mpr (ae_of_all _ fun _ ↦ tendsto_inv_nat)).smul hNinv
  refine hprod.congr_eventually (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ zero_smul ℝ _)
  filter_upwards [eventually_ge_atTop 1] with N hN1
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

private theorem tendstoAE_rlsHatS_inv_of_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) (Y : (N : ℕ) → Ω → Fin N → ℝ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {σ_sq : ℝ} {P_η : Matrix (Fin n) (Fin n) ℝ}
    (hP_η : P_η.PosDef)
    (hNinv : TendstoAE (fun N ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P)
    (hσ : TendstoAE (fun N ω ↦ lsNoiseVarEstimator (M N ω) (Y N ω)) (fun _ ↦ σ_sq) P) :
    TendstoAE (fun N ω ↦ (rlsHatS (M N ω) (Y N ω) P_η)⁻¹) (fun _ ↦ P_η⁻¹) P := by
  have hS_lim : TendstoAE (fun N ω ↦ rlsHatS (M N ω) (Y N ω) P_η) (fun _ ↦ P_η) P := by
    have hadd := (TendstoAE.const (fun _ ↦ P_η) P).add
      (hσ.smul (tendstoAE_inv_gram_zero_of_N_mul_inv M hNinv))
    exact hadd.congr_eventually (ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      (ae_of_all _ fun _ ↦ by rw [smul_zero, add_zero])
  rw [tendstoAE_iff] at hS_lim ⊢
  filter_upwards [hS_lim] with ω hω
  exact hP_η.tendsto_inv hω

/-- Almost-sure convergence of $\hat{S}(\eta)^{-1}$ (pre-windowed design, eq. (22b)). -/
theorem tendstoAE_rlsHatS_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    TendstoAE (fun N ω ↦ (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) P_η)⁻¹)
      (fun _ ↦ P_η⁻¹) P :=
  tendstoAE_rlsHatS_inv_of_blocks _ _ hP_η (tendstoAE_N_mul_inv_gram hu)
    (tendstoAE_lsNoiseVarEstimator θ₀ hu hv hind)

/-- Almost-sure convergence of $\hat{S}(\eta)^{-1}$ (stationary design, eq. (22b)). -/
theorem tendstoAE_stationary_rlsHatS_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    TendstoAE (fun N ω ↦ (rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) P_η)⁻¹) (fun _ ↦ P_η⁻¹) P :=
  tendstoAE_rlsHatS_inv_of_blocks _ _ hP_η (tendstoAE_N_mul_inv_stationaryGram hu)
    (tendstoAE_stationary_lsNoiseVarEstimator θ₀ hu hv hind)

private theorem tendstoAE_sqrt_N_mul_rlsHatS_inv_sub_inv_of_blocks {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (Y : (N : ℕ) → Ω → Fin N → ℝ) {σ_sq : ℝ} {P_η : Matrix (Fin n) (Fin n) ℝ}
    (hP_η : P_η.PosDef) (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef)
    (hsqrt : TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ 0) P)
    (hσ : TendstoAE (fun N ω ↦ lsNoiseVarEstimator (M N ω) (Y N ω)) (fun _ ↦ σ_sq) P)
    (hSinv : TendstoAE (fun N ω ↦ (rlsHatS (M N ω) (Y N ω) P_η)⁻¹) (fun _ ↦ P_η⁻¹) P) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • ((rlsHatS (M N ω) (Y N ω) P_η)⁻¹ - P_η⁻¹))
      (fun _ ↦ 0) P := by
  have hprod : TendstoAE (fun N ω ↦ -(lsNoiseVarEstimator (M N ω) (Y N ω) •
      ((rlsHatS (M N ω) (Y N ω) P_η)⁻¹ * (Real.sqrt (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) * P_η⁻¹)))
      (fun _ ↦ 0) P := by
    rw [tendstoAE_iff] at hsqrt hσ hSinv ⊢
    filter_upwards [hsqrt, hσ, hSinv] with ω hω_sq hω_σ hω_S
    have hlim := (hω_σ.smul ((hω_S.mul hω_sq).mul (tendsto_const_nhds (x := P_η⁻¹)))).neg
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, neg_zero] using hlim
  refine hprod.congr_eventually ?_ EventuallyEq.rfl
  filter_upwards [hgram] with ω hω
  filter_upwards [hω, eventually_ge_atTop n] with N hGram hN
  rw [rlsHatS_inv_sub_inv_unscaled (M N ω) (Y N ω) hP_η (posDef_rlsHatS_of_le hN hGram hP_η),
    smul_neg, neg_inj, smul_comm, Matrix.mul_smul, Matrix.smul_mul]

/-- $\sqrt{N}$-rate a.s. convergence of $\hat{S}(\eta)^{-1} - P(\eta)^{-1}$
(pre-windowed design, eq. (22c)). -/
theorem tendstoAE_sqrt_N_mul_rlsHatS_inv_sub_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • ((rlsHatS (firDesignMatrix n N u ω)
      (firOutputVec n N u v θ₀ ω) P_η)⁻¹ - P_η⁻¹)) (fun _ ↦ 0) P :=
  tendstoAE_sqrt_N_mul_rlsHatS_inv_sub_inv_of_blocks _ _ hP_η (eventually_posDef_gram hu)
    (tendstoAE_sqrt_N_mul_inv_gram hu) (tendstoAE_lsNoiseVarEstimator θ₀ hu hv hind)
    (tendstoAE_rlsHatS_inv θ₀ hu hv hind hP_η)

/-- $\sqrt{N}$-rate a.s. convergence of $\hat{S}(\eta)^{-1} - P(\eta)^{-1}$
(stationary design, eq. (22c)). -/
theorem tendstoAE_sqrt_N_mul_stationary_rlsHatS_inv_sub_inv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • ((rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) P_η)⁻¹ - P_η⁻¹)) (fun _ ↦ 0) P :=
  tendstoAE_sqrt_N_mul_rlsHatS_inv_sub_inv_of_blocks _ _ hP_η
    (eventually_posDef_stationaryGram hu) (tendstoAE_sqrt_N_mul_inv_stationaryGram hu)
    (tendstoAE_stationary_lsNoiseVarEstimator θ₀ hu hv hind)
    (tendstoAE_stationary_rlsHatS_inv θ₀ hu hv hind hP_η)

private theorem tendstoAE_partialDeriv_rlsHatS_inv_of_blocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (Y : (N : ℕ) → Ω → Fin N → ℝ) {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {η : Fin p → ℝ} (k : Fin p) (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η)
    (hP_pos : (P_map η).PosDef) (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef)
    (hSinv : TendstoAE (fun N ω ↦ (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹)
      (fun _ ↦ (P_map η)⁻¹) P) :
    TendstoAE (fun N ω ↦ partialDeriv (fun ζ ↦ (rlsHatS (M N ω) (Y N ω) (P_map ζ))⁻¹) k η)
      (fun _ ↦ partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η) P := by
  have hlim : TendstoAE (fun N ω ↦ -(rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ *
        partialDeriv P_map k η * (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹)
      (fun _ ↦ -(P_map η)⁻¹ * partialDeriv P_map k η * (P_map η)⁻¹) P := by
    rw [tendstoAE_iff] at hSinv ⊢
    filter_upwards [hSinv] with ω hω
    exact (hω.neg.mul tendsto_const_nhds).mul hω
  refine hlim.congr_eventually ?_
    (ae_of_all _ fun _ ↦ (partialDeriv_matrix_inv k hP_diff hP_pos).symm)
  filter_upwards [hgram] with ω hω
  filter_upwards [hω, eventually_ge_atTop n] with N hGram hN
  exact (partialDeriv_rlsHatS_inv (M N ω) (Y N ω) k hP_diff hGram hP_pos
    (lsNoiseVarEstimator_nonneg_of_le hN (M N ω) (Y N ω))).symm

/-- Almost-sure convergence of $\partial \hat{S}(\eta)^{-1} / \partial \eta_k$
(pre-windowed design, eq. (22d)). -/
theorem tendstoAE_partialDeriv_rlsHatS_inv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η) (hP_pos : (P_map η).PosDef) :
    TendstoAE (fun N ω ↦ partialDeriv (fun ζ ↦
      (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map ζ))⁻¹) k η)
      (fun _ ↦ partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η) P :=
  tendstoAE_partialDeriv_rlsHatS_inv_of_blocks _ _ k hP_diff hP_pos (eventually_posDef_gram hu)
    (tendstoAE_rlsHatS_inv θ₀ hu hv hind hP_pos)

/-- Almost-sure convergence of $\partial \hat{S}(\eta)^{-1} / \partial \eta_k$
(stationary design, eq. (22d)). -/
theorem tendstoAE_stationary_partialDeriv_rlsHatS_inv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η) (hP_pos : (P_map η).PosDef) :
    TendstoAE (fun N ω ↦ partialDeriv (fun ζ ↦ (rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) (P_map ζ))⁻¹) k η)
      (fun _ ↦ partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η) P :=
  tendstoAE_partialDeriv_rlsHatS_inv_of_blocks _ _ k hP_diff hP_pos
    (eventually_posDef_stationaryGram hu) (tendstoAE_stationary_rlsHatS_inv θ₀ hu hv hind hP_pos)

private theorem tendstoAE_sqrt_N_mul_partialDeriv_rlsHatS_inv_sub_of_blocks {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ}
    (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) (Y : (N : ℕ) → Ω → Fin N → ℝ)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η) (hP_pos : (P_map η).PosDef)
    (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef)
    (hSinv : TendstoAE (fun N ω ↦ (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹)
      (fun _ ↦ (P_map η)⁻¹) P)
    (hSsqrt : TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) •
      ((rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ - (P_map η)⁻¹)) (fun _ ↦ 0) P) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) •
      (partialDeriv (fun ζ ↦ (rlsHatS (M N ω) (Y N ω) (P_map ζ))⁻¹) k η -
        partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η)) (fun _ ↦ 0) P := by
  let dP := partialDeriv P_map k η; let Pinv := (P_map η)⁻¹
  have hprod : TendstoAE (fun N ω ↦
      (-(Real.sqrt (N : ℝ) • ((rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ - Pinv))) * dP * Pinv +
        (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ * dP *
          (-(Real.sqrt (N : ℝ) • ((rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ - Pinv))))
      (fun _ ↦ 0) P := by
    rw [tendstoAE_iff] at hSinv hSsqrt ⊢
    filter_upwards [hSinv, hSsqrt] with ω hω_S hω_sq
    have h1 := ((hω_sq.neg.mul (tendsto_const_nhds (x := dP))).mul
      (tendsto_const_nhds (x := Pinv))).add
      ((hω_S.mul (tendsto_const_nhds (x := dP))).mul hω_sq.neg)
    simpa only [neg_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero] using h1
  refine hprod.congr_eventually ?_ EventuallyEq.rfl
  filter_upwards [hgram] with ω hω
  filter_upwards [hω, eventually_ge_atTop n] with N hGram hN
  rw [partialDeriv_rlsHatS_inv (M N ω) (Y N ω) k hP_diff hGram hP_pos
      (lsNoiseVarEstimator_nonneg_of_le hN (M N ω) (Y N ω)),
    partialDeriv_matrix_inv k hP_diff hP_pos]
  let Sinv := (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹
  change -(Real.sqrt (N : ℝ) • (Sinv - Pinv)) * dP * Pinv +
      Sinv * dP * -(Real.sqrt (N : ℝ) • (Sinv - Pinv)) =
    Real.sqrt (N : ℝ) • (-Sinv * dP * Sinv - -Pinv * dP * Pinv)
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_neg, ← smul_neg, ← smul_add]
  congr 1; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, sub_neg_eq_add]; abel

/-- $\sqrt{N}$-rate a.s. convergence of
$\partial \hat{S}(\eta)^{-1} / \partial \eta_k - \partial P(\eta)^{-1} / \partial \eta_k$
(pre-windowed design, eq. (22e)). -/
theorem tendstoAE_sqrt_N_mul_partialDeriv_rlsHatS_inv_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η : Fin p → ℝ} (k : Fin p)
    (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η) (hP_pos : (P_map η).PosDef) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • (partialDeriv (fun ζ ↦
      (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map ζ))⁻¹) k η -
      partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η)) (fun _ ↦ 0) P :=
  tendstoAE_sqrt_N_mul_partialDeriv_rlsHatS_inv_sub_of_blocks _ _ k hP_diff hP_pos
    (eventually_posDef_gram hu) (tendstoAE_rlsHatS_inv θ₀ hu hv hind hP_pos)
    (tendstoAE_sqrt_N_mul_rlsHatS_inv_sub_inv θ₀ hu hv hind hP_pos)

/-- $\sqrt{N}$-rate a.s. convergence of
$\partial \hat{S}(\eta)^{-1} / \partial \eta_k - \partial P(\eta)^{-1} / \partial \eta_k$
(stationary design, eq. (22e)). -/
theorem tendstoAE_sqrt_N_mul_stationary_partialDeriv_rlsHatS_inv_sub {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ}
    {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {η : Fin p → ℝ} (k : Fin p) (hP_diff : ∀ i j, DifferentiableAt ℝ (fun ζ ↦ P_map ζ i j) η)
    (hP_pos : (P_map η).PosDef) :
    TendstoAE (fun N ω ↦ Real.sqrt (N : ℝ) • (partialDeriv (fun ζ ↦
      (rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
        (P_map ζ))⁻¹) k η - partialDeriv (fun ζ ↦ (P_map ζ)⁻¹) k η)) (fun _ ↦ 0) P :=
  tendstoAE_sqrt_N_mul_partialDeriv_rlsHatS_inv_sub_of_blocks _ _ k hP_diff hP_pos
    (eventually_posDef_stationaryGram hu) (tendstoAE_stationary_rlsHatS_inv θ₀ hu hv hind hP_pos)
    (tendstoAE_sqrt_N_mul_stationary_rlsHatS_inv_sub_inv θ₀ hu hv hind hP_pos)

end TheoremSevenPartOne

/-! ### 4. Theorem 7 Part 2: Frobenius Bounds and Uniform Compact Convergence (Eq. (23)) -/

section TheoremSevenPartTwo

open scoped Matrix Matrix.Norms.Frobenius Topology

/-- Non-strict Frobenius-norm bound $\|\hat{S}(\eta)^{-1}\|_F \le \|P(\eta)^{-1}\|_F$ for
`n ≤ N` and positive-definite `Φᵀ * Φ` and `P_η`. -/
theorem frobenius_norm_rlsHatS_inv_le {N n : ℕ} (hnN : n ≤ N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) {P_η : Matrix (Fin n) (Fin n) ℝ}
    (hGram : (Φᵀ * Φ).PosDef) (hP : P_η.PosDef) : ‖(rlsHatS Φ Y P_η)⁻¹‖ ≤ ‖P_η⁻¹‖ := by
  rw [rlsHatS_def]
  exact frobenius_norm_inv_add_le hP
    (hGram.inv.posSemidef.smul (lsNoiseVarEstimator_nonneg_of_le hnN Φ Y))

/-- Strict Frobenius-norm bound $\|\hat{S}(\eta)^{-1}\|_F < \|P(\eta)^{-1}\|_F$ when `0 < n` and
`0 < lsNoiseVarEstimator Φ Y`. -/
theorem frobenius_norm_rlsHatS_inv_lt {N n : ℕ} (hn : 0 < n)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) {P_η : Matrix (Fin n) (Fin n) ℝ}
    (hGram : (Φᵀ * Φ).PosDef) (hP : P_η.PosDef) (hσ : 0 < lsNoiseVarEstimator Φ Y) :
    ‖(rlsHatS Φ Y P_η)⁻¹‖ < ‖P_η⁻¹‖ := by
  rw [rlsHatS_def]; exact frobenius_norm_inv_add_lt hn hP (hGram.inv.smul hσ)

/-- Eventual strict Frobenius-norm bound $\|\hat{S}(\eta)^{-1}\|_F < \|P(\eta)^{-1}\|_F$ a.s.
when `0 < n`. -/
theorem eventually_frobenius_norm_rlsHatS_inv_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {P_η : Matrix (Fin n) (Fin n) ℝ} (hP_η : P_η.PosDef) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      ‖(rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) P_η)⁻¹‖ < ‖P_η⁻¹‖ := by
  have hσ_lim := tendstoAE_iff.mp (tendstoAE_lsNoiseVarEstimator θ₀ hu hv hind)
  filter_upwards [eventually_posDef_gram hu, hσ_lim] with ω hω_gram hω_σ
  filter_upwards [hω_gram, hω_σ.eventually (Ioi_mem_nhds hv.sigma_pos)] with N hGram hσ
  exact frobenius_norm_rlsHatS_inv_lt hn _ _ hGram hP_η hσ

/-- Counterexample showing strict `<` in Theorem 7(2) fails in the noiseless case
(`lsNoiseVarEstimator Φ Y = 0`), even for `0 < n < N` and positive-definite `Φᵀ * Φ` and `P`. -/
theorem exists_rlsHatS_inv_norm_eq_of_zero_noise :
    ∃ (N n : ℕ) (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      0 < n ∧ n < N ∧ (Φᵀ * Φ).PosDef ∧ P.PosDef ∧
        lsNoiseVarEstimator Φ Y = 0 ∧ ‖(rlsHatS Φ Y P)⁻¹‖ = ‖P⁻¹‖ := by
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let Y : Fin 2 → ℝ := 0; let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hgram : Φᵀ * Φ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
  have hls : lsEstimator Φ Y = 0 := by
    rw [lsEstimator_eq_inv_gram_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hσ0 : lsNoiseVarEstimator Φ Y = 0 := by simp [lsNoiseVarEstimator_apply, hls, Y]
  have hS : rlsHatS Φ Y P = P := by rw [rlsHatS_def, hσ0, zero_smul, add_zero]
  refine ⟨2, 1, Φ, Y, P, Nat.one_pos, by omega, hgram ▸ Matrix.PosDef.one, Matrix.PosDef.one,
    hσ0, by rw [hS]⟩

private lemma continuousOn_matrix_inv_of_posDef {p n : ℕ} {K : Set (Fin p → ℝ)}
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef) :
    ContinuousOn (fun η ↦ (P_map η)⁻¹) K := fun η hη ↦ by
  have hcont_inv : ContinuousAt Inv.inv (P_map η) := by
    apply continuousAt_matrix_inv (P_map η)
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hP_pos η hη).det_pos.ne'
  exact hcont_inv.comp_continuousWithinAt (hP_cont η hη)

private theorem tendstoAE_rlsHatS_inv_uniform_compact_of_blocks {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (Y : (N : ℕ) → Ω → Fin N → ℝ) {S₀ : Matrix (Fin n) (Fin n) ℝ} {σ_sq : ℝ}
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsCompact K) (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef)
    (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef)
    (hNinv : TendstoAE (fun N ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P)
    (hσ : TendstoAE (fun N ω ↦ lsNoiseVarEstimator (M N ω) (Y N ω)) (fun _ ↦ σ_sq) P) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun N η ↦ (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹)
      (fun η ↦ (P_map η)⁻¹) atTop K := by
  have hnorm_cont : ContinuousOn (fun η ↦ ‖(P_map η)⁻¹‖) K :=
    continuous_norm.comp_continuousOn (continuousOn_matrix_inv_of_posDef hP_cont hP_pos)
  obtain ⟨B, hB_nonneg, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ η ∈ K, ‖(P_map η)⁻¹‖ ≤ B := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ hη ↦ False.elim hη⟩
    · obtain ⟨η₀, _, hmax⟩ := hK.exists_isMaxOn hKne hnorm_cont
      exact ⟨‖(P_map η₀)⁻¹‖, norm_nonneg _, fun η hη ↦ hmax hη⟩
  have hinv_zero := tendstoAE_inv_gram_zero_of_N_mul_inv M hNinv
  rw [tendstoAE_iff] at hinv_zero hσ
  filter_upwards [hgram, hinv_zero, hσ] with ω hω_gram hω_inv hω_σ
  have hbound_lim : Tendsto
      (fun N ↦ B ^ 2 * lsNoiseVarEstimator (M N ω) (Y N ω) * ‖((M N ω)ᵀ * M N ω)⁻¹‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      ((tendsto_const_nhds (x := B ^ 2)).mul hω_σ).mul hω_inv.norm
  change @TendstoUniformlyOn (Fin p → ℝ) (Matrix (Fin n) (Fin n) ℝ) ℕ
    PseudoMetricSpace.toUniformSpace
    (fun N η ↦ (rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹) (fun η ↦ (P_map η)⁻¹) atTop K
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hω_gram, eventually_ge_atTop n, (tendsto_order.mp hbound_lim).2 ε hε]
    with N hGram hN hN_eps η hη
  have hσ_nn := lsNoiseVarEstimator_nonneg_of_le hN (M N ω) (Y N ω)
  have hPη := hP_pos η hη
  have hS_le : ‖(rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹‖ ≤ B :=
    (frobenius_norm_rlsHatS_inv_le hN (M N ω) (Y N ω) hGram hPη).trans (hB η hη)
  rw [dist_comm, dist_eq_norm,
    rlsHatS_inv_sub_inv_unscaled (M N ω) (Y N ω) hPη (posDef_rlsHatS hGram hPη hσ_nn),
    norm_neg, norm_smul, Real.norm_of_nonneg hσ_nn]
  have hmul_le :
      ‖(rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ * ((M N ω)ᵀ * M N ω)⁻¹ * (P_map η)⁻¹‖ ≤
        B * ‖((M N ω)ᵀ * M N ω)⁻¹‖ * B :=
    (frobenius_norm_mul_le _ _).trans (mul_le_mul ((frobenius_norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hS_le (norm_nonneg _))) (hB η hη) (norm_nonneg _)
      (mul_nonneg hB_nonneg (norm_nonneg _)))
  calc
    lsNoiseVarEstimator (M N ω) (Y N ω) *
        ‖(rlsHatS (M N ω) (Y N ω) (P_map η))⁻¹ * ((M N ω)ᵀ * M N ω)⁻¹ * (P_map η)⁻¹‖
        ≤ lsNoiseVarEstimator (M N ω) (Y N ω) * (B * ‖((M N ω)ᵀ * M N ω)⁻¹‖ * B) :=
      mul_le_mul_of_nonneg_left hmul_le hσ_nn
    _ = B ^ 2 * lsNoiseVarEstimator (M N ω) (Y N ω) * ‖((M N ω)ᵀ * M N ω)⁻¹‖ := by ring
    _ < ε := hN_eps

/-- Almost-sure uniform convergence of $\hat{S}(\eta)^{-1}$ to $P(\eta)^{-1}$ on compact sets
(pre-windowed design, Theorem 7 Part 2). -/
theorem tendstoAE_rlsHatS_inv_uniform_compact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsCompact K) (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N η ↦ (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map η))⁻¹)
      (fun η ↦ (P_map η)⁻¹) atTop K :=
  tendstoAE_rlsHatS_inv_uniform_compact_of_blocks _ _ hK hP_cont hP_pos
    (eventually_posDef_gram hu) (tendstoAE_N_mul_inv_gram hu)
    (tendstoAE_lsNoiseVarEstimator θ₀ hu hv hind)

/-- Almost-sure uniform convergence of $\hat{S}(\eta)^{-1}$ to $P(\eta)^{-1}$ on compact sets
(stationary design, Theorem 7 Part 2). -/
theorem tendstoAE_stationary_rlsHatS_inv_uniform_compact {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hK : IsCompact K) (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun N η ↦ (rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) (P_map η))⁻¹) (fun η ↦ (P_map η)⁻¹) atTop K :=
  tendstoAE_rlsHatS_inv_uniform_compact_of_blocks _ _ hK hP_cont hP_pos
    (eventually_posDef_stationaryGram hu) (tendstoAE_N_mul_inv_stationaryGram hu)
    (tendstoAE_stationary_lsNoiseVarEstimator θ₀ hu hv hind)

/-- Almost-sure convergence at a convergent hyperparameter estimate (pre-windowed design,
Theorem 7 Part 2 eq. (23)): $\hat{S}(\hat{\eta}_N)^{-1} \to P(\eta^*)^{-1}$ a.s. -/
theorem tendstoAE_rlsHatS_inv_at_convergent_estimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ} (hK : IsCompact K)
    (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef) (hη_star : η_star ∈ K)
    (hη_mem : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, η_hat N ω ∈ K)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    TendstoAE (fun N ω ↦ (rlsHatS (firDesignMatrix n N u ω)
      (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹) (fun _ ↦ (P_map η_star)⁻¹) P :=
  tendstoAE_eval_of_uniform_tendstoAE (α := Fin p → ℝ) (F := Matrix (Fin n) (Fin n) ℝ)
    (tendstoAE_rlsHatS_inv_uniform_compact θ₀ hu hv hind hK hP_cont hP_pos)
    (continuousOn_matrix_inv_of_posDef hP_cont hP_pos) hη_star hη_mem hη_lim

/-- Almost-sure convergence at a convergent hyperparameter estimate (stationary design,
Theorem 7 Part 2 eq. (23)). -/
theorem tendstoAE_stationary_rlsHatS_inv_at_convergent_estimate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ} (hK : IsCompact K)
    (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef) (hη_star : η_star ∈ K)
    (hη_mem : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, η_hat N ω ∈ K)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    TendstoAE (fun N ω ↦ (rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹) (fun _ ↦ (P_map η_star)⁻¹) P :=
  tendstoAE_eval_of_uniform_tendstoAE (α := Fin p → ℝ) (F := Matrix (Fin n) (Fin n) ℝ)
    (tendstoAE_stationary_rlsHatS_inv_uniform_compact θ₀ hu hv hind hK hP_cont hP_pos)
    (continuousOn_matrix_inv_of_posDef hP_cont hP_pos) hη_star hη_mem hη_lim

/-- Interior-point corollary of `tendstoAE_rlsHatS_inv_at_convergent_estimate`. -/
theorem tendstoAE_rlsHatS_inv_at_convergent_estimate_of_mem_interior {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ}
    {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P)
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ}
    (hK : IsCompact K) (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef)
    (hη_int : η_star ∈ interior K) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    TendstoAE (fun N ω ↦ (rlsHatS (firDesignMatrix n N u ω)
      (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹) (fun _ ↦ (P_map η_star)⁻¹) P :=
  tendstoAE_rlsHatS_inv_at_convergent_estimate θ₀ hu hv hind hK hP_cont hP_pos
    (interior_subset hη_int) ((tendstoAE_iff.mp hη_lim).mono fun _ hω ↦
      hω.eventually (mem_interior_iff_mem_nhds.mp hη_int)) hη_lim

/-- Interior-point corollary of `tendstoAE_stationary_rlsHatS_inv_at_convergent_estimate`. -/
theorem tendstoAE_stationary_rlsHatS_inv_at_convergent_estimate_of_mem_interior {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ}
    {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P)
    {K : Set (Fin p → ℝ)} {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ}
    (hK : IsCompact K) (hP_cont : ContinuousOn P_map K) (hP_pos : ∀ η ∈ K, (P_map η).PosDef)
    (hη_int : η_star ∈ interior K) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    TendstoAE (fun N ω ↦ (rlsHatS (stationaryDesignMatrix n N u ω)
      (stationaryOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹) (fun _ ↦ (P_map η_star)⁻¹) P :=
  tendstoAE_stationary_rlsHatS_inv_at_convergent_estimate θ₀ hu hv hind hK hP_cont hP_pos
    (interior_subset hη_int) ((tendstoAE_iff.mp hη_lim).mono fun _ hω ↦
      hω.eventually (mem_interior_iff_mem_nhds.mp hη_int)) hη_lim

end TheoremSevenPartTwo

/-! ### 5. Theorem 7 Part 3: Mean-Value Expansions and Counterexample (Eqs. (24)–(25)) -/

section TheoremSevenPartThree

private lemma hasDerivAt_affine_segment {p : ℕ} (η₀ δ : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ η₀ + τ • δ) δ t := by
  have h_each : ∀ k : Fin p, HasFDerivAt (fun τ : ℝ ↦ η₀ k + τ * δ k)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (δ k)) t := fun k ↦ by
    simpa using ((hasFDerivAt_id t).smul_const (δ k)).const_add (η₀ k)
  exact (hasFDerivAt_pi.mpr h_each).hasDerivAt.congr_deriv (by ext k; simp)

private lemma hasDerivAt_entry_along_segment {n p : ℕ}
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η₀ η₁ : Fin p → ℝ} {r s : Fin n} {t : ℝ}
    (hP_diff : DifferentiableAt ℝ (fun ζ ↦ P_map ζ r s) (η₀ + t • (η₁ - η₀))) :
    HasDerivAt (fun τ : ℝ ↦ P_map (η₀ + τ • (η₁ - η₀)) r s)
      (∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (η₀ + t • (η₁ - η₀)) r s) t := by
  let δ := η₁ - η₀
  have hcomp := (hP_diff.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_affine_segment η₀ δ t)
  change HasDerivAt (fun τ : ℝ ↦ P_map (η₀ + τ • (η₁ - η₀)) r s)
    (fderiv ℝ (fun ζ ↦ P_map ζ r s) (η₀ + t • (η₁ - η₀)) δ) t at hcomp
  have hδ_sum : δ = ∑ k : Fin p, (η₁ k - η₀ k) • Pi.single k (1 : ℝ) := by
    ext k; simp [δ, Finset.sum_apply, Pi.single_apply]
  refine hcomp.congr_deriv ?_
  conv_lhs => arg 2; rw [hδ_sum]
  simp [map_sum, map_smul]

/-- Exact resolvent decomposition comparing $\hat{S}(\eta_1)^{-1}$ and $P(\eta_0)^{-1}$
(Appendix A.6, eq. (1210)). -/
theorem rlsHatS_inv_sub_P_inv_eq {N n p : ℕ} (hnN : n ≤ N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η₀ η₁ : Fin p → ℝ}
    (hGram : (Φᵀ * Φ).PosDef) (hP₀ : (P_map η₀).PosDef) (hP₁ : (P_map η₁).PosDef) :
    (rlsHatS Φ Y (P_map η₁))⁻¹ - (P_map η₀)⁻¹ =
      -(rlsHatS Φ Y (P_map η₁))⁻¹ * (P_map η₁ - P_map η₀) * (P_map η₀)⁻¹ -
        lsNoiseVarEstimator Φ Y •
          ((rlsHatS Φ Y (P_map η₁))⁻¹ * (Φᵀ * Φ)⁻¹ * (P_map η₀)⁻¹) := by
  have hP₀_unit : IsUnit (P_map η₀).det := isUnit_iff_ne_zero.mpr hP₀.det_pos.ne'
  have hS₁_unit : IsUnit (rlsHatS Φ Y (P_map η₁)).det :=
    isUnit_iff_ne_zero.mpr (posDef_rlsHatS_of_le hnN hGram hP₁).det_pos.ne'
  rw [matrix_inv_sub_inv hP₀_unit hS₁_unit, rlsHatS_def]
  have hdiff : P_map η₀ - (P_map η₁ + lsNoiseVarEstimator Φ Y • (Φᵀ * Φ)⁻¹) =
      -(P_map η₁ - P_map η₀) - lsNoiseVarEstimator Φ Y • (Φᵀ * Φ)⁻¹ := by abel
  rw [hdiff, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, ← Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- Entrywise Lagrange mean-value expansion for $\hat{S}(\eta_1)^{-1} - P(\eta_0)^{-1}$
(Theorem 7 Part 3, eq. (24)). -/
theorem rlsHatS_inv_sub_P_inv_entrywise_mvt {N n p : ℕ} (hnN : n ≤ N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {η₀ η₁ : Fin p → ℝ}
    (hGram : (Φᵀ * Φ).PosDef) (hP₀ : (P_map η₀).PosDef) (hP₁ : (P_map η₁).PosDef)
    (hP_diff : ∀ r s, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun ζ ↦ P_map ζ r s) (η₀ + t • (η₁ - η₀))) :
    ∃ Θ : Matrix (Fin n) (Fin n) ℝ,
      (∀ r s : Fin n, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        Θ r s = ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (η₀ + t • (η₁ - η₀)) r s) ∧
      (rlsHatS Φ Y (P_map η₁))⁻¹ - (P_map η₀)⁻¹ =
        -(rlsHatS Φ Y (P_map η₁))⁻¹ * Θ * (P_map η₀)⁻¹ -
          lsNoiseVarEstimator Φ Y •
            ((rlsHatS Φ Y (P_map η₁))⁻¹ * (Φᵀ * Φ)⁻¹ * (P_map η₀)⁻¹) := by
  refine ⟨P_map η₁ - P_map η₀, fun r s ↦ ?_, rlsHatS_inv_sub_P_inv_eq hnN Φ Y hGram hP₀ hP₁⟩
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ P_map (η₀ + τ • (η₁ - η₀)) r s)
        (∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (η₀ + t • (η₁ - η₀)) r s) t :=
    fun t ht ↦ hasDerivAt_entry_along_segment (hP_diff r s t ht)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun τ : ℝ ↦ P_map (η₀ + τ • (η₁ - η₀)) r s)
    (fun t ↦ ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (η₀ + t • (η₁ - η₀)) r s)
    zero_lt_one (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
  exact ⟨c, Set.Ioo_subset_Icc_self hc, by simpa [Matrix.sub_apply] using hslope.symm⟩

/-- Exact Bochner-integral mean-value expansion for $\hat{S}(\eta_1)^{-1} - P(\eta_0)^{-1}$
(Theorem 7 Part 3, eq. (24)). -/
theorem rlsHatS_inv_sub_P_inv_integral_mvt {N n p : ℕ} (hnN : n ≤ N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)} {η₀ η₁ : Fin p → ℝ}
    (hGram : (Φᵀ * Φ).PosDef) (hU : IsOpen U)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, η₀ + t • (η₁ - η₀) ∈ U)
    (hP_c1 : ∀ r s, ContDiffOn ℝ 1 (fun ζ ↦ P_map ζ r s) U)
    (hP₀ : (P_map η₀).PosDef) (hP₁ : (P_map η₁).PosDef) :
    (rlsHatS Φ Y (P_map η₁))⁻¹ - (P_map η₀)⁻¹ =
      -(rlsHatS Φ Y (P_map η₁))⁻¹ * (∑ k : Fin p, (η₁ k - η₀ k) •
          Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1, partialDeriv P_map k (η₀ + t • (η₁ - η₀)) r s) *
          (P_map η₀)⁻¹ -
        lsNoiseVarEstimator Φ Y •
          ((rlsHatS Φ Y (P_map η₁))⁻¹ * (Φᵀ * Φ)⁻¹ * (P_map η₀)⁻¹) := by
  suffices hP_int : P_map η₁ - P_map η₀ = ∑ k : Fin p, (η₁ k - η₀ k) •
      Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1, partialDeriv P_map k (η₀ + t • (η₁ - η₀)) r s by
    rw [rlsHatS_inv_sub_P_inv_eq hnN Φ Y hGram hP₀ hP₁, hP_int]
  ext r s
  let γ : ℝ → (Fin p → ℝ) := fun t ↦ η₀ + t • (η₁ - η₀)
  have hγ_cont : Continuous γ := by fun_prop
  have hPk_cont :
      ∀ k : Fin p, ContinuousOn (fun t : ℝ ↦ partialDeriv P_map k (γ t) r s) (Set.Icc 0 1) := by
    intro k t ht
    have hfd_cont : ContinuousAt (fderiv ℝ (fun ζ ↦ P_map ζ r s)) (γ t) :=
      (((hP_c1 r s).contDiffAt (hU.mem_nhds (hseg t ht))).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    simp only [partialDeriv_apply]
    exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).continuous.continuousAt.comp
      hfd_cont).comp hγ_cont.continuousAt).continuousWithinAt
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ P_map (γ τ) r s)
      (∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (γ t) r s) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_entry_along_segment
      (((hP_c1 r s).contDiffAt (hU.mem_nhds (hseg t ht))).differentiableAt one_ne_zero)
  have hint_each : ∀ k : Fin p,
      IntervalIntegrable (fun t : ℝ ↦ (η₁ k - η₀ k) * partialDeriv P_map k (γ t) r s)
        volume 0 1 := fun k ↦
    ((hPk_cont k).const_smul (η₁ k - η₀ k)).intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (γ t) r s) volume 0 1 := by
    have hsum := IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_each k
    rwa [show (∑ k : Fin p, fun t : ℝ ↦ (η₁ k - η₀ k) * partialDeriv P_map k (γ t) r s) =
      fun t : ℝ ↦ ∑ k : Fin p, (η₁ k - η₀ k) * partialDeriv P_map k (γ t) r s by ext t; simp]
      at hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_sum
  rw [show P_map (γ 1) r s = P_map η₁ r s by simp [γ],
    show P_map (γ 0) r s = P_map η₀ r s by simp [γ]] at hftc
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [← hftc, intervalIntegral.integral_finsetSum fun k _ ↦ hint_each k]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul (η₁ k - η₀ k) _

/-- Specialization of eq. (24) to $P(\eta) = \eta I_n$ with $\eta > 0$ (Theorem 7 Part 3,
eq. (25)). -/
theorem rlsHatS_inv_sub_P_inv_scalar_eq {N n : ℕ} (hnN : n ≤ N)
    (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ) {η₀ η₁ : Fin 1 → ℝ}
    (hGram : (Φᵀ * Φ).PosDef) (hη₀ : 0 < η₀ 0) (hη₁ : 0 < η₁ 0) :
    let P_map : (Fin 1 → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun η ↦ η 0 • 1
    (rlsHatS Φ Y (P_map η₁))⁻¹ - (P_map η₀)⁻¹ =
      -((η₁ 0 - η₀ 0) • ((rlsHatS Φ Y (P_map η₁))⁻¹ * (P_map η₀)⁻¹)) -
        lsNoiseVarEstimator Φ Y • ((rlsHatS Φ Y (P_map η₁))⁻¹ * (Φᵀ * Φ)⁻¹ * (P_map η₀)⁻¹) := by
  intro P_map
  rw [rlsHatS_inv_sub_P_inv_eq hnN Φ Y hGram
    (Matrix.PosDef.one.smul hη₀) (Matrix.PosDef.one.smul hη₁)]
  congr 1
  have hsub : P_map η₁ - P_map η₀ = (η₁ 0 - η₀ 0) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    dsimp [P_map]; rw [sub_smul]
  rw [hsub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.neg_mul, ← smul_neg,
    ← Matrix.neg_mul]

private lemma eventually_mem_convex_ball_of_open {p : ℕ} {U : Set (Fin p → ℝ)}
    {η_hat : ℕ → Fin p → ℝ} {η_star : Fin p → ℝ} (hU : IsOpen U) (hη_star : η_star ∈ U)
    (hlim : Tendsto η_hat atTop (𝓝 η_star)) :
    ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, η_star + t • (η_hat N - η_star) ∈ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU η_star hη_star
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds η_star hr_pos)] with N hN t ht
  refine hr_sub (Metric.mem_ball.mpr ?_)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (Metric.mem_ball.mp hN)

private theorem eventually_ae_rlsHatS_inv_sub_P_inv_entrywise_mvt_of_blocks {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (Y : (N : ℕ) → Ω → Fin N → ℝ) {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin p → ℝ)} {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ}
    (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef) (hU : IsOpen U)
    (hη_star : η_star ∈ U) (hP_diff : ∀ ζ ∈ U, ∀ r s, DifferentiableAt ℝ (fun ξ ↦ P_map ξ r s) ζ)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∃ Θ : Matrix (Fin n) (Fin n) ℝ,
      (∀ r s : Fin n, ∃ t ∈ Set.Icc (0 : ℝ) 1, Θ r s = ∑ k : Fin p,
        (η_hat N ω k - η_star k) * partialDeriv P_map k (η_star + t • (η_hat N ω - η_star)) r s) ∧
      (rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ - (P_map η_star)⁻¹ =
        -(rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ * Θ * (P_map η_star)⁻¹ -
          lsNoiseVarEstimator (M N ω) (Y N ω) • ((rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ *
            ((M N ω)ᵀ * M N ω)⁻¹ * (P_map η_star)⁻¹) := by
  filter_upwards [hgram, tendstoAE_iff.mp hη_lim] with ω hω_gram hω_lim
  filter_upwards [hω_gram, eventually_ge_atTop n,
    eventually_mem_convex_ball_of_open hU hη_star hω_lim] with N hGram hN hseg
  exact rlsHatS_inv_sub_P_inv_entrywise_mvt hN (M N ω) (Y N ω) hGram (hP_pos η_star hη_star)
    (hP_pos _ (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩))
    fun r s t ht ↦ hP_diff _ (hseg t ht) r s

/-- Eventual a.e. entrywise Lagrange MVT expansion at $\hat{\eta}_N \to \eta^*$ (pre-windowed
design, eq. (24)). -/
theorem eventually_ae_rlsHatS_inv_sub_P_inv_entrywise_mvt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)}
    {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ} (hU : IsOpen U) (hη_star : η_star ∈ U)
    (hP_diff : ∀ ζ ∈ U, ∀ r s, DifferentiableAt ℝ (fun ξ ↦ P_map ξ r s) ζ)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∃ Θ : Matrix (Fin n) (Fin n) ℝ,
      (∀ r s : Fin n, ∃ t ∈ Set.Icc (0 : ℝ) 1, Θ r s = ∑ k : Fin p,
        (η_hat N ω k - η_star k) * partialDeriv P_map k (η_star + t • (η_hat N ω - η_star)) r s) ∧
      (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ -
          (P_map η_star)⁻¹ =
        -(rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ *
            Θ * (P_map η_star)⁻¹ -
          lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) •
            ((rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω)
                (P_map (η_hat N ω)))⁻¹ *
              ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹ * (P_map η_star)⁻¹) :=
  eventually_ae_rlsHatS_inv_sub_P_inv_entrywise_mvt_of_blocks _ _ (eventually_posDef_gram hu)
    hU hη_star hP_diff hP_pos hη_lim

/-- Eventual a.e. entrywise Lagrange MVT expansion at $\hat{\eta}_N \to \eta^*$ (stationary
design, eq. (24)). -/
theorem eventually_ae_stationary_rlsHatS_inv_sub_P_inv_entrywise_mvt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ}
    {e u v : ℤ → Ω → ℝ} {σ_e_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin p → ℝ)} {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ} (hU : IsOpen U)
    (hη_star : η_star ∈ U) (hP_diff : ∀ ζ ∈ U, ∀ r s, DifferentiableAt ℝ (fun ξ ↦ P_map ξ r s) ζ)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ∃ Θ : Matrix (Fin n) (Fin n) ℝ,
      (∀ r s : Fin n, ∃ t ∈ Set.Icc (0 : ℝ) 1, Θ r s = ∑ k : Fin p,
        (η_hat N ω k - η_star k) * partialDeriv P_map k (η_star + t • (η_hat N ω - η_star)) r s) ∧
      (rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
          (P_map (η_hat N ω)))⁻¹ - (P_map η_star)⁻¹ =
        -(rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
            (P_map (η_hat N ω)))⁻¹ * Θ * (P_map η_star)⁻¹ -
          lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
              (stationaryOutputVec n N u v θ₀ ω) •
            ((rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
                (P_map (η_hat N ω)))⁻¹ *
              ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹ *
              (P_map η_star)⁻¹) :=
  eventually_ae_rlsHatS_inv_sub_P_inv_entrywise_mvt_of_blocks _ _
    (eventually_posDef_stationaryGram hu) hU hη_star hP_diff hP_pos hη_lim

private theorem eventually_ae_rlsHatS_inv_sub_P_inv_integral_mvt_of_blocks {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (Y : (N : ℕ) → Ω → Fin N → ℝ) {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin p → ℝ)} {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ}
    (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef) (hU : IsOpen U)
    (hη_star : η_star ∈ U) (hP_c1 : ∀ r s, ContDiffOn ℝ 1 (fun ζ ↦ P_map ζ r s) U)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ - (P_map η_star)⁻¹ =
        -(rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ *
            (∑ k : Fin p, (η_hat N ω k - η_star k) • Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1,
              partialDeriv P_map k (η_star + t • (η_hat N ω - η_star)) r s) * (P_map η_star)⁻¹ -
          lsNoiseVarEstimator (M N ω) (Y N ω) • ((rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ *
            ((M N ω)ᵀ * M N ω)⁻¹ * (P_map η_star)⁻¹) := by
  filter_upwards [hgram, tendstoAE_iff.mp hη_lim] with ω hω_gram hω_lim
  filter_upwards [hω_gram, eventually_ge_atTop n,
    eventually_mem_convex_ball_of_open hU hη_star hω_lim] with N hGram hN hseg
  exact rlsHatS_inv_sub_P_inv_integral_mvt hN (M N ω) (Y N ω) hGram hU hseg hP_c1
    (hP_pos η_star hη_star) (hP_pos _ (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩))

/-- Eventual a.e. Bochner-integral MVT expansion at $\hat{\eta}_N \to \eta^*$ (pre-windowed
design, eq. (24)). -/
theorem eventually_ae_rlsHatS_inv_sub_P_inv_integral_mvt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : Set (Fin p → ℝ)}
    {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ} (hU : IsOpen U) (hη_star : η_star ∈ U)
    (hP_c1 : ∀ r s, ContDiffOn ℝ 1 (fun ζ ↦ P_map ζ r s) U) (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ -
          (P_map η_star)⁻¹ =
        -(rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ *
            (∑ k : Fin p, (η_hat N ω k - η_star k) • Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1,
              partialDeriv P_map k (η_star + t • (η_hat N ω - η_star)) r s) * (P_map η_star)⁻¹ -
          lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) •
            ((rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω)
                (P_map (η_hat N ω)))⁻¹ *
              ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹ * (P_map η_star)⁻¹) :=
  eventually_ae_rlsHatS_inv_sub_P_inv_integral_mvt_of_blocks _ _ (eventually_posDef_gram hu)
    hU hη_star hP_c1 hP_pos hη_lim

/-- Eventual a.e. Bochner-integral MVT expansion at $\hat{\eta}_N \to \eta^*$ (stationary
design, eq. (24)). -/
theorem eventually_ae_stationary_rlsHatS_inv_sub_P_inv_integral_mvt {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n p : ℕ} {h : ℕ → ℝ}
    {e u v : ℤ → Ω → ℝ} {σ_e_sq : ℝ} (θ₀ : Fin n → ℝ)
    (hu : IsFIRInputProcess n h e u σ_e_sq P) {P_map : (Fin p → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (Fin p → ℝ)} {η_hat : ℕ → Ω → Fin p → ℝ} {η_star : Fin p → ℝ} (hU : IsOpen U)
    (hη_star : η_star ∈ U) (hP_c1 : ∀ r s, ContDiffOn ℝ 1 (fun ζ ↦ P_map ζ r s) U)
    (hP_pos : ∀ ζ ∈ U, (P_map ζ).PosDef) (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
          (P_map (η_hat N ω)))⁻¹ - (P_map η_star)⁻¹ =
        -(rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
            (P_map (η_hat N ω)))⁻¹ *
            (∑ k : Fin p, (η_hat N ω k - η_star k) • Matrix.of fun r s ↦ ∫ t in (0 : ℝ)..1,
              partialDeriv P_map k (η_star + t • (η_hat N ω - η_star)) r s) * (P_map η_star)⁻¹ -
          lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
              (stationaryOutputVec n N u v θ₀ ω) •
            ((rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
                (P_map (η_hat N ω)))⁻¹ *
              ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹ *
              (P_map η_star)⁻¹) :=
  eventually_ae_rlsHatS_inv_sub_P_inv_integral_mvt_of_blocks _ _
    (eventually_posDef_stationaryGram hu) hU hη_star hP_c1 hP_pos hη_lim

private theorem eventually_ae_rlsHatS_inv_sub_P_inv_scalar_eq_of_blocks {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ)
    (Y : (N : ℕ) → Ω → Fin N → ℝ) {η_hat : ℕ → Ω → Fin 1 → ℝ} {η_star : Fin 1 → ℝ}
    (hη_star : 0 < η_star 0) (hgram : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ((M N ω)ᵀ * M N ω).PosDef)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    let P_map : (Fin 1 → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun η ↦ η 0 • 1
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ - (P_map η_star)⁻¹ =
        -((η_hat N ω 0 - η_star 0) •
            ((rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ * (P_map η_star)⁻¹)) -
          lsNoiseVarEstimator (M N ω) (Y N ω) • ((rlsHatS (M N ω) (Y N ω) (P_map (η_hat N ω)))⁻¹ *
            ((M N ω)ᵀ * M N ω)⁻¹ * (P_map η_star)⁻¹) := by
  intro P_map
  filter_upwards [hgram, tendstoAE_iff.mp hη_lim] with ω hω_gram hω_lim
  have hη₀ : ∀ᶠ N in atTop, 0 < η_hat N ω 0 :=
    ((continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp hω_lim).eventually
      (Ioi_mem_nhds hη_star)
  filter_upwards [hω_gram, eventually_ge_atTop n, hη₀] with N hGram hN hη₁
  exact rlsHatS_inv_sub_P_inv_scalar_eq hN (M N ω) (Y N ω) hGram hη_star hη₁

/-- Eventual a.e. isotropic-prior expansion at $\hat{\eta}_N \to \eta^* > 0$ (pre-windowed design,
eq. (25)). -/
theorem eventually_ae_rlsHatS_inv_sub_P_inv_scalar_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    {η_hat : ℕ → Ω → Fin 1 → ℝ} {η_star : Fin 1 → ℝ} (hη_star : 0 < η_star 0)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    let P_map : (Fin 1 → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun η ↦ η 0 • 1
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ -
          (P_map η_star)⁻¹ =
        -((η_hat N ω 0 - η_star 0) • ((rlsHatS (firDesignMatrix n N u ω)
            (firOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ * (P_map η_star)⁻¹)) -
          lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) •
            ((rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω)
                (P_map (η_hat N ω)))⁻¹ *
              ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹ * (P_map η_star)⁻¹) :=
  eventually_ae_rlsHatS_inv_sub_P_inv_scalar_eq_of_blocks _ _ hη_star (eventually_posDef_gram hu)
    hη_lim

/-- Eventual a.e. isotropic-prior expansion at $\hat{\eta}_N \to \eta^* > 0$ (stationary design,
eq. (25)). -/
theorem eventually_ae_stationary_rlsHatS_inv_sub_P_inv_scalar_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    {η_hat : ℕ → Ω → Fin 1 → ℝ} {η_star : Fin 1 → ℝ} (hη_star : 0 < η_star 0)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) P) :
    let P_map : (Fin 1 → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun η ↦ η 0 • 1
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop,
      (rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
          (P_map (η_hat N ω)))⁻¹ - (P_map η_star)⁻¹ =
        -((η_hat N ω 0 - η_star 0) • ((rlsHatS (stationaryDesignMatrix n N u ω)
            (stationaryOutputVec n N u v θ₀ ω) (P_map (η_hat N ω)))⁻¹ * (P_map η_star)⁻¹)) -
          lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
              (stationaryOutputVec n N u v θ₀ ω) •
            ((rlsHatS (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω)
                (P_map (η_hat N ω)))⁻¹ *
              ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹ *
              (P_map η_star)⁻¹) :=
  eventually_ae_rlsHatS_inv_sub_P_inv_scalar_eq_of_blocks _ _ hη_star
    (eventually_posDef_stationaryGram hu) hη_lim

/-- Counterexample refuting a single-point $\tilde{\eta}$ in eq. (24) for `rlsHatS` even with
$n = 2 < N = 3$, full-rank $\Phi$, noiseless $Y = \Phi \cdot 0 = 0$, and smooth positive-definite
diagonal $P(\eta)$. -/
theorem not_exists_single_point_mvt_rlsHatS_diag_posDef :
    ∃ (N n : ℕ) (Φ : Matrix (Fin N) (Fin n) ℝ) (Y : Fin N → ℝ)
      (P_map : (Fin 1 → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      n < N ∧ (Φᵀ * Φ).PosDef ∧ Y = Φ *ᵥ 0 ∧ (∀ i j, ContDiff ℝ ⊤ (fun η ↦ P_map η i j)) ∧
      (∀ η : Fin 1 → ℝ, η 0 ∈ Set.Icc (0 : ℝ) 1 → (P_map η).PosDef) ∧
      ∃ η₀ η₁ : Fin 1 → ℝ, η₀ 0 = 0 ∧ η₁ 0 = 1 ∧ ¬ ∃ η_tilde : Fin 1 → ℝ,
        (rlsHatS Φ Y (P_map η₁))⁻¹ - (P_map η₀)⁻¹ =
          -(rlsHatS Φ Y (P_map η₁))⁻¹ *
              (∑ k : Fin 1, (η₁ k - η₀ k) • partialDeriv P_map k η_tilde) * (P_map η₀)⁻¹ -
            lsNoiseVarEstimator Φ Y •
              ((rlsHatS Φ Y (P_map η₁))⁻¹ * (Φᵀ * Φ)⁻¹ * (P_map η₀)⁻¹) := by
  obtain ⟨P_map, hP_smooth, hP_pos, η₀, η₁, hη₀, hη₁, hnot⟩ :=
    not_exists_single_point_mvt_diag_posDef
  let Φ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let Y : Fin 3 → ℝ := 0
  have hgram : Φᵀ * Φ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Φ, Matrix.mul_apply, Fin.sum_univ_three]
  have hls : lsEstimator Φ Y = 0 := by
    rw [lsEstimator_eq_inv_gram_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hσ0 : lsNoiseVarEstimator Φ Y = 0 := by simp [lsNoiseVarEstimator_apply, hls, Y]
  have hS : rlsHatS Φ Y (P_map η₁) = P_map η₁ := by rw [rlsHatS_def, hσ0, zero_smul, add_zero]
  refine ⟨3, 2, Φ, Y, P_map, by omega, hgram ▸ Matrix.PosDef.one,
    (Matrix.mulVec_zero Φ).symm, hP_smooth, hP_pos, η₀, η₁, hη₀, hη₁, ?_⟩
  rintro ⟨η_tilde, h_eq⟩
  rw [hS, hσ0, zero_smul, sub_zero] at h_eq
  have hP₀_unit : IsUnit (P_map η₀).det :=
    isUnit_iff_ne_zero.mpr (hP_pos η₀ ⟨hη₀.ge, by linarith⟩).det_pos.ne'
  have hP₁_unit : IsUnit (P_map η₁).det :=
    isUnit_iff_ne_zero.mpr (hP_pos η₁ ⟨by linarith, hη₁.le⟩).det_pos.ne'
  have hres : (P_map η₁)⁻¹ - (P_map η₀)⁻¹ =
      -(P_map η₁)⁻¹ * (P_map η₁ - P_map η₀) * (P_map η₀)⁻¹ := by
    rw [matrix_inv_sub_inv hP₀_unit hP₁_unit, Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
  have hcancel := congrArg (fun M ↦ (-(P_map η₁)) * M * P_map η₀) (hres.symm.trans h_eq)
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hP₁_unit, Matrix.nonsing_inv_mul _ hP₀_unit, Matrix.mul_one,
    ← Matrix.mul_assoc (P_map η₁), Matrix.one_mul] at hcancel
  exact hnot ⟨η_tilde, hcancel⟩

end TheoremSevenPartThree

end Papers.arxiv_2112_10319.FIRLeastSquares
