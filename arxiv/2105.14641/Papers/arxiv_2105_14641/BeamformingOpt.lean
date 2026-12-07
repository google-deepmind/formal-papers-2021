module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Derrick
   Wing Kwan Ng, Le-Nam Tran, "On the Secrecy Rate under Statistical QoS Provisioning for
   RIS-Assisted MISO Wiretap Channel", arXiv:2105.14641 (v1), https://arxiv.org/abs/2105.14641.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2105_14641.SystemModel

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Closed-Form Optimal Transmit Beamformer for Fixed RIS Phase Shifts

This module formalizes Section III.A (Eqs. (7)–(8), lines
360–378) of Kumar, Flanagan, Ng, and Tran (`arXiv:2105.14641v1`): for a fixed RIS phase-shift
vector `\boldsymbol{\theta}`, the transmit beamforming problem
`\max_{\mathbf{w} \in \mathcal{S}_w} f(\mathbf{w}, \boldsymbol{\theta})` reduces to a generalized
Rayleigh quotient whose solution is `\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}`, where
`\mathbf{u}_{\max}` is the unit eigenvector associated with the maximum eigenvalue of
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}(P\mathbf{Z}_b(\boldsymbol{\theta}) +
\mathbf{I})`.

## Main declarations

- `bobShiftedGram`, `eveShiftedGram`: positive-definite shifted Gram matrices
  `P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I}` and
  `P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I}` (`bobShiftedGram_posDef`,
  `eveShiftedGram_posDef`).
- `posDefSqrt`, `posDefInvSqrt`: Hermitian positive-definite matrix square root `B^{1/2}` and
  inverse square root `B^{-1/2}` constructed via the unitary eigendecomposition.
- `whitenedBobMatrix`, `rayleighPencilMatrix`: symmetrized Rayleigh matrix
  `B^{-1/2} A B^{-1/2}` and generalized pencil `(P\mathbf{Z}_e + \mathbf{I})^{-1}
  (P\mathbf{Z}_b + \mathbf{I})`.
- `maxGeneralizedEigenvalue`, `optimalUnitBeamformer`, `optimalBeamformer`: maximum generalized
  eigenvalue `\lambda_{\max}`, normalized eigenvector `\mathbf{u}_{\max}`, and closed-form
  beamformer `\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}`.
- `optimalBeamformer_mem_feasibleBeamformers`, `optimalUnitBeamformer_isEigenvector`,
  `eigenvalue_le_maxGeneralizedEigenvalue`, `sinrRatio_optimalBeamformer`,
  `sinrRatio_le_optimalBeamformer_of_norm_sq_eq`, `sinrRatio_le_optimalBeamformer_of_one_le`,
  `achievableSecrecyRate_le_optimalBeamformer_of_one_le`,
  `one_le_maxGeneralizedEigenvalue_of_two_le`.
- `exists_fin_one_optimalBeamformer_not_globalMax`: concrete `N = 1` counterexample where
  `\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}` is strictly suboptimal on
  `\mathcal{S}_w` compared to `\mathbf{0}`.
- `repairedOptimalBeamformer`, `repairedOptimalBeamformer_eq_optimalBeamformer_of_two_le`,
  `repairedOptimalBeamformer_mem_feasibleBeamformers`, `sinrRatio_repairedOptimalBeamformer`,
  `sinrRatio_le_repairedOptimalBeamformer`, `achievableSecrecyRate_le_repairedOptimalBeamformer`:
  sharp global beamforming optimizer valid for all `N \ge 1`.

## Source correspondence

`Draft_Vaibhav_v5.tex`:
- Section III.A, Eqs. (7)–(8) (lines 360–378): fixed-`\theta`
  beamforming subproblem and closed-form generalized-eigenvector solution.

## Formalization Notes

- **Single-antenna (`N = 1`) power-ball suboptimality in Section III.A (Eq. (8),
  lines 372–378)**: `\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}` satisfies
  `\Vert\mathbf{w}_{\mathrm{opt}}\Vert^2 = P` and maximizes `f(\mathbf{w}, \boldsymbol{\theta})`
  over the power sphere `\Vert\mathbf{w}\Vert^2 = P` with value `\lambda_{\max}`. However,
  `\mathbf{0} \in \mathcal{S}_w` achieves `f(\mathbf{0}, \boldsymbol{\theta}) = 1`. When `N = 1`
  and `\lvert z_b(\boldsymbol{\theta})\rvert < \lvert z_e(\boldsymbol{\theta})\rvert`,
  `\lambda_{\max} = (1 + P\lvert z_b(\boldsymbol{\theta})\rvert^2) /
  (1 + P\lvert z_e(\boldsymbol{\theta})\rvert^2) < 1`, so `\mathbf{w}_{\mathrm{opt}}` is strictly
  suboptimal over `\mathcal{S}_w = \{\mathbf{w} \mid \Vert\mathbf{w}\Vert^2 \le P\}` (witnessed by
  `exists_fin_one_optimalBeamformer_not_globalMax`), and the sharp optimizer on `\mathcal{S}_w`
  for all `N \ge 1` is `repairedOptimalBeamformer` (transmitting `\mathbf{w}_{\mathrm{opt}}` when
  `1 \le \lambda_{\max}` and `\mathbf{0}` otherwise; for `N \ge 2`, `1 \le \lambda_{\max}` holds
  unconditionally).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2105_14641

/-! ### Positive-Definite Matrix Square Root and Inverse Square Root -/

section PosDefSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mulVec_injective_of_isUnit {M : Matrix n n ℂ} (hM : IsUnit M) :
    Function.Injective M.mulVec := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  intro x y hxy
  calc x = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [hxy]
    _ = (M⁻¹ * M) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
    _ = y := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]

/-- Hermitian positive-definite square root `B^{1/2}` of a positive-definite complex matrix `B`,
defined via its unitary eigendecomposition. -/
noncomputable def posDefSqrt {B : Matrix n n ℂ} (hB : B.PosDef) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun j ↦ (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ))

theorem posDefSqrt_def {B : Matrix n n ℂ} (hB : B.PosDef) :
    posDefSqrt hB =
      Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ)) := by
  unfold posDefSqrt; rfl

/-- Hermitian positive-definite inverse square root `B^{-1/2}` of a positive-definite complex
matrix `B`. -/
noncomputable def posDefInvSqrt {B : Matrix n n ℂ} (hB : B.PosDef) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun j ↦ ((Real.sqrt (hB.isHermitian.eigenvalues j))⁻¹ : ℂ))

theorem posDefInvSqrt_def {B : Matrix n n ℂ} (hB : B.PosDef) :
    posDefInvSqrt hB =
      Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦ ((Real.sqrt (hB.isHermitian.eigenvalues j))⁻¹ : ℂ)) := by
  unfold posDefInvSqrt; rfl

theorem posDefSqrt_isHermitian {B : Matrix n n ℂ} (hB : B.PosDef) :
    (posDefSqrt hB).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, posDefSqrt_def, ← map_star]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem posDefInvSqrt_isHermitian {B : Matrix n n ℂ} (hB : B.PosDef) :
    (posDefInvSqrt hB).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, posDefInvSqrt_def, ← map_star]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem posDefSqrt_mul_posDefInvSqrt {B : Matrix n n ℂ} (hB : B.PosDef) :
    posDefSqrt hB * posDefInvSqrt hB = 1 := by
  rw [posDefSqrt_def, posDefInvSqrt_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun j ↦
      (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ) *
        ((Real.sqrt (hB.isHermitian.eigenvalues j))⁻¹ : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext j
    have hpos : Real.sqrt (hB.isHermitian.eigenvalues j) ≠ 0 :=
      (Real.sqrt_pos.mpr (hB.eigenvalues_pos j)).ne'
    exact_mod_cast mul_inv_cancel₀ hpos
  rw [hdiag, map_one]

theorem posDefInvSqrt_mul_posDefSqrt {B : Matrix n n ℂ} (hB : B.PosDef) :
    posDefInvSqrt hB * posDefSqrt hB = 1 := by
  rw [posDefSqrt_def, posDefInvSqrt_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun j ↦
      ((Real.sqrt (hB.isHermitian.eigenvalues j))⁻¹ : ℂ) *
        (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext j
    have hpos : Real.sqrt (hB.isHermitian.eigenvalues j) ≠ 0 :=
      (Real.sqrt_pos.mpr (hB.eigenvalues_pos j)).ne'
    exact_mod_cast inv_mul_cancel₀ hpos
  rw [hdiag, map_one]

theorem posDefSqrt_mul_self {B : Matrix n n ℂ} (hB : B.PosDef) :
    posDefSqrt hB * posDefSqrt hB = B := by
  rw [posDefSqrt_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun j ↦
      (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ) *
        (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ)) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) := by
    congr 1
    ext j
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast Real.mul_self_sqrt (hB.eigenvalues_pos j).le
  rw [hdiag, ← hB.isHermitian.spectral_theorem]

theorem posDefInvSqrt_mul_self {B : Matrix n n ℂ} (hB : B.PosDef) :
    posDefInvSqrt hB * posDefInvSqrt hB = B⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_ |>.symm
  calc (posDefInvSqrt hB * posDefInvSqrt hB) * B
      = (posDefInvSqrt hB * posDefInvSqrt hB) * (posDefSqrt hB * posDefSqrt hB) := by
          rw [posDefSqrt_mul_self hB]
    _ = posDefInvSqrt hB * (posDefInvSqrt hB * posDefSqrt hB) * posDefSqrt hB := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [posDefInvSqrt_mul_posDefSqrt hB, Matrix.mul_one, posDefInvSqrt_mul_posDefSqrt hB]

private lemma posDef_conjStarAlgAut {D : Matrix n n ℂ} (hD : D.PosDef)
    (u : Matrix.unitaryGroup n ℂ) :
    (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u D).PosDef := by
  rw [Unitary.conjStarAlgAut_apply]
  have hunit : IsUnit ((star u : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) :=
    ⟨⟨star u, u, u.2.1, u.2.2⟩, rfl⟩
  have h := hD.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hunit)
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose] using h

theorem posDefSqrt_posDef {B : Matrix n n ℂ} (hB : B.PosDef) :
    (posDefSqrt hB).PosDef := by
  have hdiag : (Matrix.diagonal fun j ↦ (Real.sqrt (hB.isHermitian.eigenvalues j) : ℂ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j ↦ by
      exact_mod_cast Real.sqrt_pos.mpr (hB.eigenvalues_pos j)
  rw [posDefSqrt_def]
  exact posDef_conjStarAlgAut hdiag _

theorem posDefInvSqrt_posDef {B : Matrix n n ℂ} (hB : B.PosDef) :
    (posDefInvSqrt hB).PosDef := by
  have hdiag : (Matrix.diagonal fun j ↦
      ((Real.sqrt (hB.isHermitian.eigenvalues j))⁻¹ : ℂ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun j ↦ by
      exact_mod_cast inv_pos.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos j))
  rw [posDefInvSqrt_def]
  exact posDef_conjStarAlgAut hdiag _

end PosDefSqrt

/-! ### Shifted Channel Gram Matrices and Generalized Rayleigh Pencil -/

section GeneralizedPencil

variable {N N_ris : ℕ}

private lemma posSemidef_smul_add_one {Z : Matrix (Fin N) (Fin N) ℂ} (hZ : Z.PosSemidef)
    {P : ℝ} (hP : 0 ≤ P) : ((P : ℂ) • Z + 1).PosDef :=
  Matrix.PosDef.posSemidef_add (hZ.smul (by exact_mod_cast hP)) Matrix.PosDef.one

/-- Positive-definite shifted Bob Gram matrix
`A = P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I}` (Section III.A). -/
def bobShiftedGram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (P : ℝ) (θ : Fin N_ris → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ + 1

theorem bobShiftedGram_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) (P : ℝ) (θ : Fin N_ris → ℂ) :
    bobShiftedGram H_ai h_ib_hat h_ab_hat P θ =
      (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ + 1 := by
  unfold bobShiftedGram; rfl

theorem bobShiftedGram_posDef (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat : Fin N_ris → ℂ)
    (h_ab_hat : Fin N → ℂ) {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    (bobShiftedGram H_ai h_ib_hat h_ab_hat P θ).PosDef := by
  rw [bobShiftedGram_def]
  exact posSemidef_smul_add_one (channelGramBob_posSemidef H_ai h_ib_hat h_ab_hat θ) hP

/-- Positive-definite shifted Eve Gram matrix
`B = P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I}` (Section III.A). -/
def eveShiftedGram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (P : ℝ) (θ : Fin N_ris → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (P : ℂ) • channelGramEve H_ai h_ie_hat h_ae_hat θ + 1

theorem eveShiftedGram_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) (P : ℝ) (θ : Fin N_ris → ℂ) :
    eveShiftedGram H_ai h_ie_hat h_ae_hat P θ =
      (P : ℂ) • channelGramEve H_ai h_ie_hat h_ae_hat θ + 1 := by
  unfold eveShiftedGram; rfl

theorem eveShiftedGram_posDef (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ie_hat : Fin N_ris → ℂ)
    (h_ae_hat : Fin N → ℂ) {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ).PosDef := by
  rw [eveShiftedGram_def]
  exact posSemidef_smul_add_one (channelGramEve_posSemidef H_ai h_ie_hat h_ae_hat θ) hP

/-- Symmetrized Rayleigh matrix
`M = (P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1/2}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})
(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1/2}`. -/
noncomputable def whitenedBobMatrix (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  let hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  posDefInvSqrt hB * bobShiftedGram H_ai h_ib_hat h_ab_hat P θ * posDefInvSqrt hB

theorem whitenedBobMatrix_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ =
      posDefInvSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ) *
        bobShiftedGram H_ai h_ib_hat h_ab_hat P θ *
        posDefInvSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ) := by
  unfold whitenedBobMatrix; rfl

theorem whitenedBobMatrix_isHermitian (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).IsHermitian := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  have hA : (bobShiftedGram H_ai h_ib_hat h_ab_hat P θ).IsHermitian :=
    (bobShiftedGram_posDef H_ai h_ib_hat h_ab_hat hP.le θ).isHermitian
  have hInv : (posDefInvSqrt hB).IsHermitian := posDefInvSqrt_isHermitian hB
  rw [whitenedBobMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hInv.eq, hA.eq, Matrix.mul_assoc]

theorem whitenedBobMatrix_posDef (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).PosDef := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  have hA := bobShiftedGram_posDef H_ai h_ib_hat h_ab_hat hP.le θ
  rw [whitenedBobMatrix_def]
  simpa only [(posDefInvSqrt_isHermitian hB).eq] using
    hA.conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit (posDefInvSqrt_posDef hB).isUnit)

/-- Generalized pencil matrix
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})`
(Section III.A, following Eq. (8)). -/
noncomputable def rayleighPencilMatrix (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (θ : Fin N_ris → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ)⁻¹ * bobShiftedGram H_ai h_ib_hat h_ab_hat P θ

theorem rayleighPencilMatrix_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ =
      (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ)⁻¹ *
        bobShiftedGram H_ai h_ib_hat h_ab_hat P θ := by
  unfold rayleighPencilMatrix; rfl

theorem rayleighPencilMatrix_eq_conj_whitenedBobMatrix (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ =
      posDefInvSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ) *
        whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *
        posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ) := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set A := bobShiftedGram H_ai h_ib_hat h_ab_hat P θ
  rw [rayleighPencilMatrix_def, whitenedBobMatrix_def]
  calc (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ)⁻¹ * A
      = (posDefInvSqrt hB * posDefInvSqrt hB) * A * (posDefInvSqrt hB * posDefSqrt hB) := by
          rw [posDefInvSqrt_mul_self hB, posDefInvSqrt_mul_posDefSqrt hB, Matrix.mul_one]
    _ = posDefInvSqrt hB * (posDefInvSqrt hB * A * posDefInvSqrt hB) * posDefSqrt hB := by
          simp only [Matrix.mul_assoc]

theorem whitenedBobMatrix_eq_conj_rayleighPencilMatrix (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ =
      posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ) *
        rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *
        posDefInvSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ) := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  rw [rayleighPencilMatrix_eq_conj_whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP θ]
  calc whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
      = (posDefSqrt hB * posDefInvSqrt hB) *
          whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *
          (posDefSqrt hB * posDefInvSqrt hB) := by
          rw [posDefSqrt_mul_posDefInvSqrt hB, Matrix.one_mul, Matrix.mul_one]
    _ = posDefSqrt hB *
          (posDefInvSqrt hB *
            whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *
            posDefSqrt hB) *
          posDefInvSqrt hB := by
          simp only [Matrix.mul_assoc]

end GeneralizedPencil

/-! ### Maximum Generalized Eigenvalue and Closed-Form Optimal Beamformer -/

section OptimalBeamformer

variable {N N_ris : ℕ} [NeZero N]

/-- Maximum generalized eigenvalue `\lambda_{\max}` of the matrix pencil
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` (Section III.A). -/
noncomputable def maxGeneralizedEigenvalue (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : ℝ :=
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  (whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).maxEigenvalue

theorem maxGeneralizedEigenvalue_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ =
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
      (whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        P hP θ).maxEigenvalue := by
  unfold maxGeneralizedEigenvalue; rfl

theorem maxGeneralizedEigenvalue_pos (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    0 < maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hM := whitenedBobMatrix_posDef H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  exact hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue

private lemma exists_maxWhitenedEigenvector_index (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    ∃ i : Fin N,
      (whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).eigenvalues
          i =
        maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hM := whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  rw [maxGeneralizedEigenvalue_def]
  exact hM.isGreatest_range_eigenvalues_maxEigenvalue.1

private noncomputable def maxWhitenedEigenvector (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : EuclideanSpace ℂ (Fin N) :=
  let hM := whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  hM.eigenvectorBasis (Classical.choose
    (exists_maxWhitenedEigenvector_index H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ))

private noncomputable def unnormalizedPencilEigenvector (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : EuclideanSpace ℂ (Fin N) :=
  let hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  (posDefInvSqrt hB).toEuclideanLin
    (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ)

private lemma whitenedBobMatrix_mulVec_maxEigenvector (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *ᵥ
        (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp =
      (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
        (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp := by
  have hM := whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  have hex := exists_maxWhitenedEigenvector_index H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  have heig : hM.eigenvalues (Classical.choose hex) =
      maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ :=
    Classical.choose_spec hex
  have hvec := hM.mulVec_eigenvectorBasis (Classical.choose hex)
  rw [heig] at hvec
  exact hvec

private lemma norm_maxWhitenedEigenvector (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    ‖maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ‖ = 1 :=
  (whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
    |>.eigenvectorBasis).norm_eq_one _

private lemma unnormalizedPencilEigenvector_ne_zero (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ ≠ 0 := by
  intro h0
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set v₀ := maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  have hv0 : v₀.ofLp = 0 := by
    calc v₀.ofLp = (posDefSqrt hB * posDefInvSqrt hB) *ᵥ v₀.ofLp := by
          rw [posDefSqrt_mul_posDefInvSqrt hB, Matrix.one_mulVec]
      _ = posDefSqrt hB *ᵥ (posDefInvSqrt hB *ᵥ v₀.ofLp) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by
          change posDefSqrt hB *ᵥ
            (unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp = 0
          rw [h0, WithLp.ofLp_zero, Matrix.mulVec_zero]
  have hnorm : ‖v₀‖ = 1 :=
    norm_maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  have hv0' : v₀ = 0 := WithLp.ofLp_injective 2 hv0
  rw [hv0', norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma rayleighPencilMatrix_mulVec_unnormalized (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *ᵥ
        (unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp =
      (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
        (unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set v₀ := maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  change rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *ᵥ
      (posDefInvSqrt hB *ᵥ v₀.ofLp) =
    (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
      (posDefInvSqrt hB *ᵥ v₀.ofLp)
  rw [rayleighPencilMatrix_eq_conj_whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
    P hP θ]
  calc (posDefInvSqrt hB *
          whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *
          posDefSqrt hB) *ᵥ (posDefInvSqrt hB *ᵥ v₀.ofLp)
      = posDefInvSqrt hB *ᵥ
          (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *ᵥ
            ((posDefSqrt hB * posDefInvSqrt hB) *ᵥ v₀.ofLp)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = posDefInvSqrt hB *ᵥ
          ((maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
            v₀.ofLp) := by
          rw [posDefSqrt_mul_posDefInvSqrt hB, Matrix.one_mulVec,
            whitenedBobMatrix_mulVec_maxEigenvector]
    _ = (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
          (posDefInvSqrt hB *ᵥ v₀.ofLp) := by
          rw [Matrix.mulVec_smul]

/-- Normalized eigenvector `\mathbf{u}_{\max}` (`\Vert\mathbf{u}_{\max}\Vert = 1`) associated
with `\lambda_{\max}` of
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})`
(Section III.A, following Eq. (8)). -/
noncomputable def optimalUnitBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : EuclideanSpace ℂ (Fin N) :=
  let v₁ := unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  (‖v₁‖⁻¹ : ℝ) • v₁

theorem norm_optimalUnitBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    ‖optimalUnitBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ‖ = 1 := by
  unfold optimalUnitBeamformer
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr
    (unnormalizedPencilEigenvector_ne_zero H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ))

/-- Closed-form optimal transmit beamformer
`\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}` for fixed `\boldsymbol{\theta}`. -/
noncomputable def optimalBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : EuclideanSpace ℂ (Fin N) :=
  Real.sqrt P • optimalUnitBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ

theorem optimalBeamformer_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ =
      Real.sqrt P • optimalUnitBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  unfold optimalBeamformer; rfl

theorem norm_sq_optimalBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    ‖optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ‖ ^ 2 = P := by
  rw [optimalBeamformer_def, norm_smul, norm_optimalUnitBeamformer, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg P)]
  exact Real.sq_sqrt hP.le

/-- Power-constraint feasibility `\mathbf{w}_{\mathrm{opt}} \in \mathcal{S}_w`. -/
theorem optimalBeamformer_mem_feasibleBeamformers (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ ∈
      feasibleBeamformers N P := by
  rw [mem_feasibleBeamformers_iff]
  exact (norm_sq_optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).le

/-- `\mathbf{u}_{\max}` is an eigenvector of
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` with eigenvalue `\lambda_{\max}`
(Section III.A, following Eq. (8)). -/
theorem optimalUnitBeamformer_isEigenvector (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *ᵥ
        (optimalUnitBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp =
      (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
        (optimalUnitBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp := by
  unfold optimalUnitBeamformer
  dsimp only
  rw [← IsScalarTower.algebraMap_smul ℂ]
  change rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *ᵥ
      ((algebraMap ℝ ℂ)
        ‖unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ‖⁻¹ •
        (unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp) =
    (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
      ((algebraMap ℝ ℂ)
        ‖unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ‖⁻¹ •
        (unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp)
  rw [Matrix.mulVec_smul, rayleighPencilMatrix_mulVec_unnormalized, smul_comm]

/-- Maximality of `\lambda_{\max}`: every real eigenvalue `\lambda` of
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` satisfies `\lambda \le \lambda_{\max}`. -/
theorem eigenvalue_le_maxGeneralizedEigenvalue (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    {lam : ℝ} {u : Fin N → ℂ} (hu : u ≠ 0)
    (heig : rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *ᵥ u =
      (lam : ℂ) • u) :
    lam ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set y : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (posDefSqrt hB *ᵥ u)
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hu
    calc u = (posDefInvSqrt hB * posDefSqrt hB) *ᵥ u := by
          rw [posDefInvSqrt_mul_posDefSqrt hB, Matrix.one_mulVec]
      _ = posDefInvSqrt hB *ᵥ y.ofLp := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by
          rw [hy0, WithLp.ofLp_zero, Matrix.mulVec_zero]
  have hy_eig : whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *ᵥ y.ofLp =
      (lam : ℂ) • y.ofLp := by
    change whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *ᵥ
        (posDefSqrt hB *ᵥ u) = (lam : ℂ) • (posDefSqrt hB *ᵥ u)
    rw [whitenedBobMatrix_eq_conj_rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      P hP θ]
    calc (posDefSqrt hB *
            rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *
            posDefInvSqrt hB) *ᵥ (posDefSqrt hB *ᵥ u)
        = posDefSqrt hB *ᵥ
            (rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ *ᵥ
              ((posDefInvSqrt hB * posDefSqrt hB) *ᵥ u)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = posDefSqrt hB *ᵥ ((lam : ℂ) • u) := by
            rw [posDefInvSqrt_mul_posDefSqrt hB, Matrix.one_mulVec, heig]
      _ = (lam : ℂ) • (posDefSqrt hB *ᵥ u) := by
            rw [Matrix.mulVec_smul]
  have hinner : RCLike.re
      ⟪y, (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin
        y⟫_ℂ = lam * ‖y‖ ^ 2 := by
    have hlin :
        (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin y =
        (lam : ℂ) • y := by
      apply WithLp.ofLp_injective 2
      exact hy_eig
    rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  have hub := (whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
    |>.re_inner_le_maxEigenvalue_mul_norm_sq y)
  rw [hinner, ← maxGeneralizedEigenvalue_def] at hub
  exact le_of_mul_le_mul_right hub (sq_pos_of_pos (norm_pos_iff.mpr hy_ne))

/-! ### Optimality of `\mathbf{w}_{\mathrm{opt}}` for Fixed `\boldsymbol{\theta}` -/

omit [NeZero N] in
private lemma re_inner_shiftedGram_eq (Z : Matrix (Fin N) (Fin N) ℂ) (P : ℝ)
    (w : EuclideanSpace ℂ (Fin N)) :
    RCLike.re ⟪w, ((P : ℂ) • Z + 1).toEuclideanLin w⟫_ℂ =
      P * RCLike.re ⟪w, Z.toEuclideanLin w⟫_ℂ + ‖w‖ ^ 2 := by
  have hlin : ((P : ℂ) • Z + 1).toEuclideanLin w =
      (P : ℂ) • Z.toEuclideanLin w + w := by
    apply WithLp.ofLp_injective 2
    simp [Matrix.toEuclideanLin, Matrix.smul_mulVec]
  rw [hlin, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_add,
    RCLike.re_to_complex, Complex.re_ofReal_mul]
  norm_cast

omit [NeZero N] in
private lemma re_inner_sqrt_self_eq_eveShiftedGram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    ‖(posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ)).toEuclideanLin w‖ ^ 2 =
      RCLike.re ⟪w, (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ).toEuclideanLin w⟫_ℂ := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set y := (posDefSqrt hB).toEuclideanLin w
  have hy_inner : ⟪y, y⟫_ℂ =
      ⟪w, (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ).toEuclideanLin w⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (posDefSqrt hB *ᵥ w.ofLp) ⬝ᵥ star (posDefSqrt hB *ᵥ w.ofLp) =
      (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ *ᵥ w.ofLp) ⬝ᵥ star w.ofLp
    rw [Matrix.star_mulVec, dotProduct_comm (posDefSqrt hB *ᵥ w.ofLp),
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      (posDefSqrt_isHermitian hB).eq, posDefSqrt_mul_self hB,
      ← Matrix.dotProduct_mulVec, dotProduct_comm (star w.ofLp)]
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hy_inner
  simpa only [RCLike.ofReal_re] using congrArg RCLike.re hy_inner

omit [NeZero N] in
private lemma re_inner_whitened_sqrt_eq_bobShiftedGram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    RCLike.re ⟪(posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ)).toEuclideanLin w,
        (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin
          ((posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ)).toEuclideanLin
            w)⟫_ℂ =
      RCLike.re ⟪w, (bobShiftedGram H_ai h_ib_hat h_ab_hat P θ).toEuclideanLin w⟫_ℂ := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set S := posDefSqrt hB
  set W := whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  set A := bobShiftedGram H_ai h_ib_hat h_ab_hat P θ
  refine congrArg RCLike.re ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (W *ᵥ (S *ᵥ w.ofLp)) ⬝ᵥ star (S *ᵥ w.ofLp) = (A *ᵥ w.ofLp) ⬝ᵥ star w.ofLp
  rw [Matrix.star_mulVec, dotProduct_comm (W *ᵥ (S *ᵥ w.ofLp)),
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    (posDefSqrt_isHermitian hB).eq,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
  have hmat : S * (W * S) = A := by
    dsimp [S, W]
    rw [whitenedBobMatrix_def]
    calc posDefSqrt hB * (posDefInvSqrt hB * A * posDefInvSqrt hB * posDefSqrt hB)
        = (posDefSqrt hB * posDefInvSqrt hB) * A * (posDefInvSqrt hB * posDefSqrt hB) := by
            simp only [Matrix.mul_assoc]
      _ = A := by
            rw [posDefSqrt_mul_posDefInvSqrt hB, posDefInvSqrt_mul_posDefSqrt hB,
              Matrix.one_mul, Matrix.mul_one]
  rw [hmat, ← Matrix.dotProduct_mulVec, dotProduct_comm (star w.ofLp)]

omit [NeZero N] in
private lemma sinrRatio_eq_rayleigh_of_norm_sq_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ^ 2 = P) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ =
      RCLike.re
          ⟪(posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ)).toEuclideanLin w,
            (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin
              ((posDefSqrt (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ)).toEuclideanLin
                w)⟫_ℂ /
        ‖(posDefSqrt
            (eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ)).toEuclideanLin w‖ ^ 2 := by
  rw [sinrRatio_eq_gram,
    re_inner_whitened_sqrt_eq_bobShiftedGram H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ,
    re_inner_sqrt_self_eq_eveShiftedGram H_ai h_ie_hat h_ae_hat P hP θ,
    bobShiftedGram_def, eveShiftedGram_def,
    re_inner_shiftedGram_eq, re_inner_shiftedGram_eq, hw]
  have hP_ne : P ≠ 0 := hP.ne'
  set xb := RCLike.re ⟪w, (channelGramBob H_ai h_ib_hat h_ab_hat θ).toEuclideanLin w⟫_ℂ
  set xe := RCLike.re ⟪w, (channelGramEve H_ai h_ie_hat h_ae_hat θ).toEuclideanLin w⟫_ℂ
  calc (1 + xb) / (1 + xe)
      = (P * (1 + xb)) / (P * (1 + xe)) := (mul_div_mul_left _ _ hP_ne).symm
    _ = (P * xb + P) / (P * xe + P) := by ring_nf

/-- Closed-form optimal SINR value
`f(\mathbf{w}_{\mathrm{opt}}, \boldsymbol{\theta}) = \lambda_{\max}`
(Section III.A). -/
theorem sinrRatio_optimalBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ =
      maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set wOpt := optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  set y := (posDefSqrt hB).toEuclideanLin wOpt
  rw [sinrRatio_eq_rayleigh_of_norm_sq_eq H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
    (norm_sq_optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ)]
  set c : ℝ := Real.sqrt P *
    ‖unnormalizedPencilEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ‖⁻¹
  have hy_eq : y = c • maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
    apply WithLp.ofLp_injective 2
    dsimp [y, wOpt]
    rw [optimalBeamformer_def]
    unfold optimalUnitBeamformer
    rw [smul_smul]
    change posDefSqrt hB *ᵥ
        (c • (posDefInvSqrt hB *ᵥ
          (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp)) =
      c • (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp
    rw [← IsScalarTower.algebraMap_smul ℂ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      posDefSqrt_mul_posDefInvSqrt hB, Matrix.one_mulVec, IsScalarTower.algebraMap_smul ℂ]
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hw0 : wOpt.ofLp = 0 := by
      calc wOpt.ofLp = (posDefInvSqrt hB * posDefSqrt hB) *ᵥ wOpt.ofLp := by
            rw [posDefInvSqrt_mul_posDefSqrt hB, Matrix.one_mulVec]
        _ = posDefInvSqrt hB *ᵥ (posDefSqrt hB *ᵥ wOpt.ofLp) := by
            rw [Matrix.mulVec_mulVec]
        _ = posDefInvSqrt hB *ᵥ y.ofLp := rfl
        _ = 0 := by
            rw [hy0, WithLp.ofLp_zero, Matrix.mulVec_zero]
    have hnorm : ‖wOpt‖ ^ 2 = P :=
      norm_sq_optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
    have hw0' : wOpt = 0 := WithLp.ofLp_injective 2 hw0
    rw [hw0', norm_zero] at hnorm
    linarith
  have hy_eig :
      (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin y =
      (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) • y := by
    apply WithLp.ofLp_injective 2
    rw [hy_eq]
    change whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ *ᵥ
        (c • (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp) =
      (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ : ℂ) •
        (c • (maxWhitenedEigenvector H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).ofLp)
    rw [← IsScalarTower.algebraMap_smul ℂ, Matrix.mulVec_smul,
      whitenedBobMatrix_mulVec_maxEigenvector, smul_comm, IsScalarTower.algebraMap_smul ℂ]
  have hinner : RCLike.re
      ⟪y, (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin
        y⟫_ℂ =
      maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ * ‖y‖ ^ 2 := by
    rw [hy_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  change RCLike.re
      ⟪y, (whitenedBobMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).toEuclideanLin
        y⟫_ℂ / ‖y‖ ^ 2 =
    maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  rw [hinner]
  exact mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hy_ne)).ne'

/-- Optimality of `\mathbf{w}_{\mathrm{opt}}` over the power sphere `\Vert\mathbf{w}\Vert^2 = P`. -/
theorem sinrRatio_le_optimalBeamformer_of_norm_sq_eq (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ^ 2 = P) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  set hB := eveShiftedGram_posDef H_ai h_ie_hat h_ae_hat hP.le θ
  set y := (posDefSqrt hB).toEuclideanLin w
  rw [sinrRatio_eq_rayleigh_of_norm_sq_eq H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ hw,
    sinrRatio_optimalBeamformer, maxGeneralizedEigenvalue_def]
  have hub := (whitenedBobMatrix_isHermitian H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
    |>.re_inner_le_maxEigenvalue_mul_norm_sq y)
  have hnonneg : 0 ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ :=
    (maxGeneralizedEigenvalue_pos H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ).le
  rw [maxGeneralizedEigenvalue_def] at hnonneg
  exact div_le_of_le_mul₀ (sq_nonneg _) hnonneg hub

/-- Global optimality of `\mathbf{w}_{\mathrm{opt}}` over the entire transmit power ball
`\mathcal{S}_w = \{\mathbf{w} \mid \Vert\mathbf{w}\Vert^2 \le P\}` whenever
`1 \le \lambda_{\max}` (Eqs. (7)–(8)). -/
theorem sinrRatio_le_optimalBeamformer_of_one_le (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    (hOne : 1 ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ feasibleBeamformers N P) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [sinrRatio_optimalBeamformer, sinrRatio_def]
    simp [hOne]
  · set a := ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w.ofLp‖ ^ 2
    set b := ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w.ofLp‖ ^ 2
    by_cases hab : a ≤ b
    · rw [sinrRatio_optimalBeamformer, sinrRatio_def]
      refine (div_le_one (by positivity)).mpr ?_ |>.trans hOne
      exact add_le_add_right hab 1
    · push Not at hab
      set t : ℝ := Real.sqrt P / ‖w‖
      set w' : EuclideanSpace ℂ (Fin N) := t • w
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have ht_nonneg : 0 ≤ t := div_nonneg (Real.sqrt_nonneg P) hw_pos.le
      have hw'_norm : ‖w'‖ ^ 2 = P := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
        dsimp [t]
        rw [div_mul_cancel₀ _ hw_pos.ne', Real.sq_sqrt hP.le]
      have ht_sq_ge : 1 ≤ t ^ 2 := by
        dsimp [t]
        rw [div_pow, Real.sq_sqrt hP.le, one_le_div (sq_pos_of_pos hw_pos)]
        exact mem_feasibleBeamformers_iff.mp hw
      have hw'_ratio : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ =
          (1 + t ^ 2 * a) / (1 + t ^ 2 * b) := by
        rw [sinrRatio_def]
        have hb_scale : ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w'.ofLp‖ ^ 2 =
            t ^ 2 * a := by
          dsimp [w', a]
          rw [dotProduct_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht_nonneg, mul_pow]
        have he_scale : ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w'.ofLp‖ ^ 2 =
            t ^ 2 * b := by
          dsimp [w', b]
          rw [dotProduct_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht_nonneg, mul_pow]
        rw [hb_scale, he_scale]
      have hmono : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
          sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ := by
        rw [sinrRatio_def, hw'_ratio]
        change (1 + a) / (1 + b) ≤ (1 + t ^ 2 * a) / (1 + t ^ 2 * b)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact hmono.trans
        (sinrRatio_le_optimalBeamformer_of_norm_sq_eq H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          P hP θ hw'_norm)

/-- Global optimality of `\mathbf{w}_{\mathrm{opt}}` for the achievable secrecy rate
`R_s(\mathbf{w}, \boldsymbol{\theta}) = \log_2 f(\mathbf{w}, \boldsymbol{\theta})` over
`\mathcal{S}_w` whenever `1 \le \lambda_{\max}`. -/
theorem achievableSecrecyRate_le_optimalBeamformer_of_one_le
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat h_ie_hat : Fin N_ris → ℂ)
    (h_ab_hat h_ae_hat : Fin N → ℂ) (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    (hOne : 1 ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ feasibleBeamformers N P) :
    achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
      achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ :=
  (achievableSecrecyRate_le_iff H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
    (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ θ).mpr
    (sinrRatio_le_optimalBeamformer_of_one_le H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      P hP θ hOne hw)

/-- Multi-antenna zero-forcing bound: whenever `2 \le N`, the eavesdropper effective channel
`\mathbf{z}_e(\boldsymbol{\theta})` has a nontrivial orthogonal complement, guaranteeing
`1 \le \lambda_{\max}` unconditionally. -/
theorem one_le_maxGeneralizedEigenvalue_of_two_le (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat h_ie_hat : Fin N_ris → ℂ)
    (h_ab_hat h_ae_hat : Fin N → ℂ) (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    1 ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  set v_e : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (star z_e)
  let φ : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ℂ := innerSL ℂ v_e
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  rw [finrank_euclideanSpace, Fintype.card_fin] at hsum
  have hrange : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
    simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  set u : EuclideanSpace ℂ (Fin N) := (‖u₀‖⁻¹ : ℝ) • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)
  have hu_orth : z_e ⬝ᵥ u.ofLp = 0 := by
    have hker : φ u₀ = 0 := LinearMap.mem_ker.mp hu₀_mem
    have hinner0 : ⟪v_e, u₀⟫_ℂ = 0 := by simpa [φ] using hker
    have hdot0 : z_e ⬝ᵥ u₀.ofLp = 0 := by
      have := EuclideanSpace.inner_eq_star_dotProduct v_e u₀
      rw [hinner0, dotProduct_comm] at this
      change (0 : ℂ) = star (star z_e) ⬝ᵥ u₀.ofLp at this
      rw [star_star] at this
      exact this.symm
    dsimp [u]
    rw [dotProduct_smul, hdot0, smul_zero]
  set w : EuclideanSpace ℂ (Fin N) := Real.sqrt P • u
  have hw_norm : ‖w‖ ^ 2 = P := by
    rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P)]
    exact Real.sq_sqrt hP.le
  have hw_eve : z_e ⬝ᵥ w.ofLp = 0 := by
    dsimp [w]
    rw [dotProduct_smul, hu_orth, smul_zero]
  have h1_le : 1 ≤ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ := by
    rw [sinrRatio_def]
    dsimp [z_e] at hw_eve
    rw [hw_eve]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      div_one, le_add_iff_nonneg_right]
    exact sq_nonneg _
  calc (1 : ℝ) ≤ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ := h1_le
    _ ≤ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ :=
        sinrRatio_le_optimalBeamformer_of_norm_sq_eq H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          P hP θ hw_norm
    _ = maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ :=
        sinrRatio_optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ

/-- Concrete counterexample for `N = 1` (`N_{\mathrm{ris}} = 1`, `P = 1`) showing that full-power
beamforming `\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}` can be
strictly worse than zero transmission `\mathbf{0} \in \mathcal{S}_w` when Eve's effective scalar
channel exceeds Bob's: here `f(\mathbf{w}_{\mathrm{opt}}, \boldsymbol{\theta}) = 2/5 < 1 =
f(\mathbf{0}, \boldsymbol{\theta})`. -/
theorem exists_fin_one_optimalBeamformer_not_globalMax :
    ∃ (H_ai : Matrix (Fin 1) (Fin 1) ℂ) (h_ib_hat h_ie_hat : Fin 1 → ℂ)
      (h_ab_hat h_ae_hat : Fin 1 → ℂ) (θ : Fin 1 → ℂ) (hP : (0 : ℝ) < 1),
      θ ∈ feasiblePhaseShifts 1 ∧
      (0 : EuclideanSpace ℂ (Fin 1)) ∈ feasibleBeamformers 1 1 ∧
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 hP θ) θ <
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 0 θ := by
  refine ⟨0, 0, 0, ![1], ![2], ![1], zero_lt_one, ?_, ?_, ?_⟩
  · rw [mem_feasiblePhaseShifts_iff]
    intro l
    fin_cases l
    simp
  · rw [mem_feasibleBeamformers_iff]
    norm_num
  · set wOpt := optimalBeamformer (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] 1 zero_lt_one ![1]
    have hnorm : ‖wOpt‖ ^ 2 = 1 :=
      norm_sq_optimalBeamformer (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 ![1] ![2] 1 zero_lt_one ![1]
    have hw0_sq : ‖wOpt.ofLp 0‖ ^ 2 = 1 := by
      simpa [EuclideanSpace.norm_sq_eq] using hnorm
    have hbob :
        ‖effectiveChannelBob (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![1] ![1] ⬝ᵥ wOpt.ofLp‖ ^ 2 = 1 := by
      have hdot : effectiveChannelBob (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![1] ![1] ⬝ᵥ wOpt.ofLp =
          wOpt.ofLp 0 := by
        simp [effectiveChannelBob_apply, dotProduct]
      rw [hdot, hw0_sq]
    have heve :
        ‖effectiveChannelEve (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![2] ![1] ⬝ᵥ wOpt.ofLp‖ ^ 2 = 4 := by
      have hdot : effectiveChannelEve (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 ![2] ![1] ⬝ᵥ wOpt.ofLp =
          2 * wOpt.ofLp 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      rw [hdot, norm_mul, mul_pow, hw0_sq]
      norm_num
    rw [sinrRatio_def, sinrRatio_def, hbob, heve]
    simp only [WithLp.ofLp_zero, dotProduct_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, div_one]
    norm_num

/-- Sharp optimal transmit beamformer over the entire power ball
`\mathcal{S}_w = \{\mathbf{w} \mid \Vert\mathbf{w}\Vert^2 \le P\}` valid for all `N \ge 1`:
transmits `\mathbf{w}_{\mathrm{opt}} = \sqrt{P}\mathbf{u}_{\max}` when `\lambda_{\max} \ge 1`,
and transmits `\mathbf{0}` when `\lambda_{\max} < 1` (which can occur only for `N = 1`). -/
noncomputable def repairedOptimalBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) : EuclideanSpace ℂ (Fin N) :=
  if 1 ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ then
    optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  else
    0

theorem repairedOptimalBeamformer_def (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ =
      if 1 ≤ maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ then
        optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
      else
        0 := by
  unfold repairedOptimalBeamformer; rfl

/-- For multi-antenna transmitters (`2 \le N`), `1 \le \lambda_{\max}` holds unconditionally, so
`repairedOptimalBeamformer` coincides identically with `optimalBeamformer`. -/
theorem repairedOptimalBeamformer_eq_optimalBeamformer_of_two_le (hN : 2 ≤ N)
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat h_ie_hat : Fin N_ris → ℂ)
    (h_ab_hat h_ae_hat : Fin N → ℂ) (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ =
      optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ := by
  rw [repairedOptimalBeamformer_def]
  exact ite_eq_left_iff.mpr fun hnot ↦
    False.elim (hnot (one_le_maxGeneralizedEigenvalue_of_two_le hN H_ai h_ib_hat h_ie_hat
      h_ab_hat h_ae_hat P hP θ))

/-- Power-constraint feasibility of `repairedOptimalBeamformer` over `\mathcal{S}_w` for all
`N \ge 1`. -/
theorem repairedOptimalBeamformer_mem_feasibleBeamformers (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ ∈
      feasibleBeamformers N P := by
  rw [repairedOptimalBeamformer_def]
  split_ifs with hOne
  · exact optimalBeamformer_mem_feasibleBeamformers H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
  · rw [mem_feasibleBeamformers_iff]
    simp [hP.le]

/-- Exact optimal SINR ratio value `f(\mathbf{w}_{\mathrm{opt}}^*, \boldsymbol{\theta}) =
\max(1, \lambda_{\max})` valid for all `N \ge 1`. -/
theorem sinrRatio_repairedOptimalBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ =
      max 1 (maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) := by
  rw [repairedOptimalBeamformer_def]
  split_ifs with hOne
  · rw [sinrRatio_optimalBeamformer, max_eq_right hOne]
  · push Not at hOne
    rw [sinrRatio_def, max_eq_left hOne.le]
    simp

/-- Unconditional global optimality of `repairedOptimalBeamformer` over the entire transmit power
ball `\mathcal{S}_w = \{\mathbf{w} \mid \Vert\mathbf{w}\Vert^2 \le P\}` valid for all
`N \ge 1`. -/
theorem sinrRatio_le_repairedOptimalBeamformer (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ feasibleBeamformers N P) :
    sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
      sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ := by
  rw [repairedOptimalBeamformer_def]
  split_ifs with hOne
  · exact sinrRatio_le_optimalBeamformer_of_one_le H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
      P hP θ hOne hw
  · push Not at hOne
    by_cases hw0 : w = 0
    · subst hw0; exact le_rfl
    · set a := ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w.ofLp‖ ^ 2
      set b := ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w.ofLp‖ ^ 2
      by_cases hab : a ≤ b
      · rw [sinrRatio_def, sinrRatio_def]
        simp only [WithLp.ofLp_zero, dotProduct_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, add_zero, div_one]
        exact (div_le_one (by positivity)).mpr (add_le_add_right hab 1)
      · push Not at hab
        set t : ℝ := Real.sqrt P / ‖w‖
        set w' : EuclideanSpace ℂ (Fin N) := t • w
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have ht_nonneg : 0 ≤ t := div_nonneg (Real.sqrt_nonneg P) hw_pos.le
        have hw'_norm : ‖w'‖ ^ 2 = P := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
          dsimp [t]
          rw [div_mul_cancel₀ _ hw_pos.ne', Real.sq_sqrt hP.le]
        have ht_sq_ge : 1 ≤ t ^ 2 := by
          dsimp [t]
          rw [div_pow, Real.sq_sqrt hP.le, one_le_div (sq_pos_of_pos hw_pos)]
          exact mem_feasibleBeamformers_iff.mp hw
        have hw'_ratio : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ =
            (1 + t ^ 2 * a) / (1 + t ^ 2 * b) := by
          rw [sinrRatio_def]
          have hb_scale : ‖effectiveChannelBob H_ai h_ib_hat h_ab_hat θ ⬝ᵥ w'.ofLp‖ ^ 2 =
              t ^ 2 * a := by
            dsimp [w', a]
            rw [dotProduct_smul, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht_nonneg, mul_pow]
          have he_scale : ‖effectiveChannelEve H_ai h_ie_hat h_ae_hat θ ⬝ᵥ w'.ofLp‖ ^ 2 =
              t ^ 2 * b := by
            dsimp [w', b]
            rw [dotProduct_smul, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg ht_nonneg, mul_pow]
          rw [hb_scale, he_scale]
        have hmono : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ := by
          rw [sinrRatio_def, hw'_ratio]
          change (1 + a) / (1 + b) ≤ (1 + t ^ 2 * a) / (1 + t ^ 2 * b)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h_le_one : sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ ≤
            sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 0 θ := by
          calc sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w' θ
              ≤ sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
                  (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ :=
                sinrRatio_le_optimalBeamformer_of_norm_sq_eq H_ai h_ib_hat h_ie_hat
                  h_ab_hat h_ae_hat P hP θ hw'_norm
            _ = maxGeneralizedEigenvalue H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ :=
                sinrRatio_optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ
            _ ≤ 1 := hOne.le
            _ = sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 0 θ := by
                rw [sinrRatio_def]; simp
        exact hmono.trans h_le_one

/-- Unconditional global optimality of `repairedOptimalBeamformer` for the achievable secrecy rate
`R_s(\mathbf{w}, \boldsymbol{\theta}) = \log_2 f(\mathbf{w}, \boldsymbol{\theta})` over
`\mathcal{S}_w` for all `N \ge 1`. -/
theorem achievableSecrecyRate_le_repairedOptimalBeamformer
    (H_ai : Matrix (Fin N_ris) (Fin N) ℂ) (h_ib_hat h_ie_hat : Fin N_ris → ℂ)
    (h_ab_hat h_ae_hat : Fin N → ℂ) (P : ℝ) (hP : 0 < P) (θ : Fin N_ris → ℂ)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ feasibleBeamformers N P) :
    achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ≤
      achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ :=
  (achievableSecrecyRate_le_iff H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w
    (repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ) θ θ).mpr
    (sinrRatio_le_repairedOptimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P hP θ hw)

end OptimalBeamformer

end Papers.arxiv_2105_14641
