module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gondzio, Spyridon Pougkakiotis, John
   W. Pearson, "General-purpose preconditioning for regularized interior point methods",
   arXiv:2107.06822v1, https://arxiv.org/abs/2107.06822. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06822.PreconditionerSpectral
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Block-Diagonal Saddle-Point Preconditioner and Spectral Analysis (Sec. 3.1 & App. A)

This module bridges Theorem 2.1 (`spectral_analysis_normalPrecond`) to original row coordinates
and `spectrum ℝ`, constructs the block-diagonal augmented-system preconditioner
$P_{AS,(k_c, k_r)}$ and its variants from Section 3.1 (`Eq. 3.1`–`Eq. 3.3`), and formalizes
Theorem 3.1 (`spectral_analysis_saddleBlockPrecond`) together with the Appendix A
Rayleigh-quotient spectral analysis of Jacek Gondzio, Spyridon Pougkakiotis, and John W. Pearson,
*"General-purpose preconditioning for regularized interior point methods"* (`arXiv:2107.06822v2`),
under standard Lean axioms.

## Main declarations

- Original-coordinate Theorem 2.1 bridge: `symmNormalPrecondOrig`,
  `posDef_symmNormalPrecondOrig`, `symmNormalPrecondOrig_eq_perm_symmNormalPrecond`,
  `charpoly_symmNormalPrecondOrig_eq`, `minEigenvalue_symmNormalPrecondOrig_eq`,
  `maxEigenvalue_symmNormalPrecondOrig_eq`, `one_le_maxEigenvalue_symmNormalPrecondOrig`,
  `normalSpectralUpperRatio`, `spectrum_permNormalPrecond_subset`,
  `spectrum_normalPrecond_subset`.
- Block-diagonal saddle-point preconditioner (Section 3.1): `saddleBlockPrecond`,
  `isSymm_saddleBlockPrecond`, `posDef_saddleBlockPrecond`, `symmRegHessian`,
  `posDef_symmRegHessian`, `trace_symmRegHessian_eq_card`,
  `minEigenvalue_symmRegHessian_le_one_le_maxEigenvalue`, `choleskySaddlePrecond`,
  `ldlSaddlePrecond`, `nonSeparableHessianApprox`,
  `perm_nonSeparableHessianApprox_submatrix_eq_fromBlocks`.
- Theorem 3.1 and Appendix A spectral analysis: `scaledSaddleOffDiag`, `symmSaddlePrecond`,
  `symmSaddlePrecond_eq_fromBlocks`, `scaledSaddleOffDiag_mul_transpose`,
  `spectral_analysis_saddleBlockPrecond`, `spectral_analysis_saddleBlockPrecond_m_zero`.

## Source correspondence

- `` (Theorem 2.1): `symmNormalPrecondOrig`,
  `spectrum_permNormalPrecond_subset`, `spectrum_normalPrecond_subset`.
- ``,
  `` (Eq. 3.1), `` (Eq. 3.2),
  `` (Eq. 3.3): `saddleBlockPrecond`,
  `symmRegHessian`, `minEigenvalue_symmRegHessian_le_one_le_maxEigenvalue`,
  `choleskySaddlePrecond`, `ldlSaddlePrecond`, `nonSeparableHessianApprox`,
  `perm_nonSeparableHessianApprox_submatrix_eq_fromBlocks`.
- `` (Theorem 3.1) and
  `` (Appendix A):
  `scaledSaddleOffDiag`, `symmSaddlePrecond`, `symmSaddlePrecond_eq_fromBlocks`,
  `scaledSaddleOffDiag_mul_transpose`, `spectral_analysis_saddleBlockPrecond`,
  `spectral_analysis_saddleBlockPrecond_m_zero`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2107_06822

/-! ### 1. Matrix Helpers and Theorem 2.1 Bridge to `spectrum ℝ` and Original Row Coordinates -/

private lemma isSymm_minEigenvalue_congr_local {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

private lemma isSymm_maxEigenvalue_congr_local {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma cfc_sqrt_transpose_mul_mul_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P U : Matrix ι ι ℝ} (hP : P.PosDef) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) :
    CFC.sqrt (Uᵀ * P * U) = Uᵀ * CFC.sqrt P * U := by
  have hP_orth : (Uᵀ * P * U).PosDef := hP.transpose_mul_mul_of_orthogonal hUtU
  have hS_psd : (Uᵀ * CFC.sqrt P * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).conjTranspose_mul_mul_same U
  have hS_sq : (Uᵀ * CFC.sqrt P * U) * (Uᵀ * CFC.sqrt P * U) = Uᵀ * P * U := by
    calc (Uᵀ * CFC.sqrt P * U) * (Uᵀ * CFC.sqrt P * U)
        = Uᵀ * CFC.sqrt P * (U * Uᵀ) * CFC.sqrt P * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (CFC.sqrt P * CFC.sqrt P) * U := by
          rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * P * U := by rw [CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  exact (CFC.sqrt_eq_iff (Uᵀ * P * U) (Uᵀ * CFC.sqrt P * U) hP_orth.posSemidef.nonneg
    hS_psd.nonneg).mpr hS_sq

private lemma invSqrt_transpose_mul_mul_of_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P U Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hUtU : Uᵀ * U = 1)
    (hUUt : U * Uᵀ = 1) (hQP : Q = Uᵀ * P * U) :
    hQ.invSqrt = Uᵀ * hP.invSqrt * U := by
  rw [PosDef.invSqrt_def, hQP, cfc_sqrt_transpose_mul_mul_of_orthogonal hP hUtU hUUt]
  apply Matrix.inv_eq_left_inv
  calc (Uᵀ * hP.invSqrt * U) * (Uᵀ * CFC.sqrt P * U)
      = Uᵀ * hP.invSqrt * (U * Uᵀ) * CFC.sqrt P * U := by simp only [Matrix.mul_assoc]
    _ = Uᵀ * (hP.invSqrt * CFC.sqrt P) * U := by
        rw [hUUt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Uᵀ * U := by rw [hP.invSqrt_mul_sqrt, Matrix.mul_one]
    _ = 1 := hUtU

private lemma exists_eigenvalue_of_mem_spectrum_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P S : Matrix ι ι ℝ} (hP : P.PosDef) (hS : S.IsSymm) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (P⁻¹ * S)) :
    let hT : (hP.invSqrt * S * hP.invSqrt).IsHermitian :=
      isHermitian_iff_isSymm.mpr (hP.isSymm_invSqrt_mul_mul_invSqrt hS)
    ∃ i : ι, lam = hT.eigenvalues i := by
  intro hT
  obtain ⟨v, hv0, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  set w : ι → ℝ := CFC.sqrt P *ᵥ v
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 <| by
    have h1 := congrArg (hP.invSqrt *ᵥ ·) h0
    rwa [mulVec_mulVec, hP.invSqrt_mul_sqrt, one_mulVec, mulVec_zero] at h1
  have hTw : (hP.invSqrt * S * hP.invSqrt) *ᵥ w = lam • w := by
    have hsqrt_inv : CFC.sqrt P * P⁻¹ = hP.invSqrt := by
      rw [← hP.invSqrt_mul_invSqrt, ← Matrix.mul_assoc, hP.sqrt_mul_invSqrt, Matrix.one_mul]
    have hv_eq : hP.invSqrt *ᵥ w = v := by
      dsimp [w]
      rw [mulVec_mulVec, hP.invSqrt_mul_sqrt, one_mulVec]
    calc (hP.invSqrt * S * hP.invSqrt) *ᵥ w
        = hP.invSqrt *ᵥ (S *ᵥ (hP.invSqrt *ᵥ w)) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (CFC.sqrt P * P⁻¹ * S) *ᵥ v := by
          rw [hv_eq, hsqrt_inv, mulVec_mulVec]
      _ = CFC.sqrt P *ᵥ ((P⁻¹ * S) *ᵥ v) := by simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = CFC.sqrt P *ᵥ (lam • v) := by rw [heig]
      _ = lam • w := by rw [mulVec_smul]
  have hspec : lam ∈ spectrum ℝ (hP.invSqrt * S * hP.invSqrt) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, hTw⟩
  rw [hT.spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, hi⟩ := hspec
  exact ⟨i, hi.symm⟩

private lemma exists_eigenvalue_of_mem_complex_spectrum_inv_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P S : Matrix ι ι ℝ} (hP : P.PosDef) (hS : S.IsSymm) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((P⁻¹ * S).map Complex.ofReal)) :
    let hT : (hP.invSqrt * S * hP.invSqrt).IsHermitian :=
      isHermitian_iff_isSymm.mpr (hP.isSymm_invSqrt_mul_mul_invSqrt hS)
    ∃ i : ι, μ = ((hT.eigenvalues i : ℝ) : ℂ) := by
  intro hT
  obtain ⟨v, hv0, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  set Csqrt : Matrix ι ι ℂ := (CFC.sqrt P).map Complex.ofReal
  set CinvSqrt : Matrix ι ι ℂ := hP.invSqrt.map Complex.ofReal
  have hC1 : Csqrt * CinvSqrt = 1 := by
    change Complex.ofRealHom.mapMatrix (CFC.sqrt P) * Complex.ofRealHom.mapMatrix hP.invSqrt = 1
    rw [← map_mul, hP.sqrt_mul_invSqrt, map_one]
  have hC2 : CinvSqrt * Csqrt = 1 := by
    change Complex.ofRealHom.mapMatrix hP.invSqrt * Complex.ofRealHom.mapMatrix (CFC.sqrt P) = 1
    rw [← map_mul, hP.invSqrt_mul_sqrt, map_one]
  set w : ι → ℂ := Csqrt *ᵥ v
  have hw0 : w ≠ 0 := fun h0 ↦ hv0 <| by
    have h1 := congrArg (CinvSqrt *ᵥ ·) h0
    rwa [mulVec_mulVec, hC2, one_mulVec, mulVec_zero] at h1
  have hconj : Csqrt * ((P⁻¹ * S).map Complex.ofReal) * CinvSqrt =
      (hP.invSqrt * S * hP.invSqrt).map Complex.ofReal := by
    have hreal : CFC.sqrt P * (P⁻¹ * S) * hP.invSqrt = hP.invSqrt * S * hP.invSqrt := by
      have hsqrt_inv : CFC.sqrt P * P⁻¹ = hP.invSqrt := by
        rw [← hP.invSqrt_mul_invSqrt, ← Matrix.mul_assoc, hP.sqrt_mul_invSqrt, Matrix.one_mul]
      calc CFC.sqrt P * (P⁻¹ * S) * hP.invSqrt
          = (CFC.sqrt P * P⁻¹) * S * hP.invSqrt := by simp only [Matrix.mul_assoc]
        _ = hP.invSqrt * S * hP.invSqrt := by rw [hsqrt_inv]
    change Complex.ofRealHom.mapMatrix (CFC.sqrt P) *
        Complex.ofRealHom.mapMatrix (P⁻¹ * S) *
        Complex.ofRealHom.mapMatrix hP.invSqrt =
      Complex.ofRealHom.mapMatrix (hP.invSqrt * S * hP.invSqrt)
    rw [← map_mul, ← map_mul, hreal]
  have hTw : ((hP.invSqrt * S * hP.invSqrt).map Complex.ofReal) *ᵥ w = μ • w := by
    calc ((hP.invSqrt * S * hP.invSqrt).map Complex.ofReal) *ᵥ w
        = (Csqrt * ((P⁻¹ * S).map Complex.ofReal) * CinvSqrt) *ᵥ (Csqrt *ᵥ v) := by
          rw [hconj]
      _ = Csqrt *ᵥ (((P⁻¹ * S).map Complex.ofReal) *ᵥ ((CinvSqrt * Csqrt) *ᵥ v)) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = Csqrt *ᵥ (((P⁻¹ * S).map Complex.ofReal) *ᵥ v) := by rw [hC2, one_mulVec]
      _ = Csqrt *ᵥ (μ • v) := by rw [heig]
      _ = μ • w := by rw [mulVec_smul]
  have hspec : μ ∈ spectrum ℂ ((hP.invSqrt * S * hP.invSqrt).map (algebraMap ℝ ℂ)) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, hTw⟩
  have hTc := hT.map_algebraMap_real (𝕜 := ℂ)
  rw [hTc.spectrum_eq_image_range] at hspec
  obtain ⟨r, ⟨i, hi⟩, hrμ⟩ := hspec
  refine ⟨i, ?_⟩
  have heig_eq := hT.eigenvalues_map_algebraMap_real (𝕜 := ℂ)
  rw [← hrμ, ← hi, heig_eq]
  rfl

/-- Symmetrized preconditioned approximate normal equations matrix in original row coordinates:
$\widetilde{M}_{NE,\mathrm{orig}} = P_{NE,\mathrm{orig}}^{-1/2} \widehat{M}
P_{NE,\mathrm{orig}}^{-1/2}$. -/
noncomputable def symmNormalPrecondOrig {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt *
    approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
    (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt

/-- Definitional unfolding of `symmNormalPrecondOrig`. -/
theorem symmNormalPrecondOrig_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ =
      (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt *
        approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
        (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt := by
  rfl

/-- Positive definiteness of `symmNormalPrecondOrig`. -/
theorem posDef_symmNormalPrecondOrig {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).PosDef :=
  (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).posDef_invSqrt_mul_mul_invSqrt
    (posDef_approxNormalMatrix hQ A Pc hkc diag1 diag2 hρ hδ)

/-- Orthogonal conjugation identity linking `symmNormalPrecondOrig` to `symmNormalPrecond`:
$\widetilde{M}_{NE,\mathrm{orig}} = \mathscr{P}_r^\top \widetilde{M}_{NE} \mathscr{P}_r$. -/
theorem symmNormalPrecondOrig_eq_perm_symmNormalPrecond {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ =
      (Pr.permMatrix ℝ)ᵀ * symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ *
        Pr.permMatrix ℝ := by
  set hP := posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set hPorig := posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  have hinv : hPorig.invSqrt = (Pr.permMatrix ℝ)ᵀ * hP.invSqrt * Pr.permMatrix ℝ :=
    invSqrt_transpose_mul_mul_of_orthogonal hP hPorig (permMatrix_transpose_mul_self Pr)
      (permMatrix_mul_transpose_self Pr) (normalPrecond_def Q A Pc Pr hkc hkr diag1 diag2 ρ δ)
  rw [symmNormalPrecondOrig_def, symmNormalPrecond_def, hinv]
  calc ((Pr.permMatrix ℝ)ᵀ * hP.invSqrt * Pr.permMatrix ℝ) *
        approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
        ((Pr.permMatrix ℝ)ᵀ * hP.invSqrt * Pr.permMatrix ℝ)
      = (Pr.permMatrix ℝ)ᵀ *
          (hP.invSqrt *
            (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
              (Pr.permMatrix ℝ)ᵀ) *
            hP.invSqrt) *
          Pr.permMatrix ℝ := by simp only [Matrix.mul_assoc]

/-- Characteristic polynomial equality between `symmNormalPrecondOrig` and `symmNormalPrecond`. -/
theorem charpoly_symmNormalPrecondOrig_eq {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).charpoly =
      (symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).charpoly := by
  rw [symmNormalPrecondOrig_eq_perm_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ,
    charpoly_mul_comm, ← Matrix.mul_assoc, permMatrix_mul_transpose_self, Matrix.one_mul]

/-- Eigenvalue tuple equality between `symmNormalPrecondOrig` and `symmNormalPrecond`. -/
theorem eigenvalues_symmNormalPrecondOrig_eq {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian.eigenvalues =
      (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian.eigenvalues :=
  (IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr
    (charpoly_symmNormalPrecondOrig_eq hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)

/-- Smallest eigenvalue invariance between `symmNormalPrecondOrig` and `symmNormalPrecond`. -/
theorem minEigenvalue_symmNormalPrecondOrig_eq {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ
        hδ).isHermitian.isSymm.minEigenvalue =
      (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ
        hδ).isHermitian.isSymm.minEigenvalue := by
  have hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian.isSymm
  have hcong := hT.minEigenvalue_congr_orthogonal (permMatrix_transpose_mul_self Pr)
  rw [isSymm_minEigenvalue_congr_local _ (hT.transpose_mul_mul (Pr.permMatrix ℝ))
    (symmNormalPrecondOrig_eq_perm_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)]
  exact hcong

/-- Largest eigenvalue invariance between `symmNormalPrecondOrig` and `symmNormalPrecond`. -/
theorem maxEigenvalue_symmNormalPrecondOrig_eq {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ
        hδ).isHermitian.isSymm.maxEigenvalue =
      (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ
        hδ).isHermitian.isSymm.maxEigenvalue := by
  have hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian.isSymm
  have hcong := hT.maxEigenvalue_congr_orthogonal (permMatrix_transpose_mul_self Pr)
  rw [isSymm_maxEigenvalue_congr_local _ (hT.transpose_mul_mul (Pr.permMatrix ℝ))
    (symmNormalPrecondOrig_eq_perm_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)]
  exact hcong

/-- When `0 < m`, the largest eigenvalue of `symmNormalPrecondOrig` is at least `1`. -/
theorem one_le_maxEigenvalue_symmNormalPrecondOrig {n m kc kr : ℕ} (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    1 ≤ (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ
      hδ).isHermitian.isSymm.maxEigenvalue := by
  rw [maxEigenvalue_symmNormalPrecondOrig_eq]
  exact one_le_maxEigenvalue_symmNormalPrecond hm hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ

private lemma symmNormalPrecond_kc_zero_kr_zero {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hkc0 : kc = 0) (hkr0 : kr = 0) :
    symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ = 1 := by
  subst hkc0
  subst hkr0
  have hPeq := permNormalPrecond_zero_zero hQ A Pc Pr diag1 diag2 hρ δ
  rw [symmNormalPrecond_def, ← hPeq]
  exact (posDef_permNormalPrecond Q A Pc Pr (Nat.zero_le n) (Nat.zero_le m) diag1 diag2 ρ
    hδ).invSqrt_mul_self_mul_invSqrt

private lemma eigenvalues_symmNormalPrecond_zero_zero {n m kc kr : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hkc0 : kc = 0) (hkr0 : kr = 0) (i : Fin m) :
    (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian.eigenvalues i =
      1 := by
  have hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
  let v : Fin m → ℝ := ⇑(hT.eigenvectorBasis i)
  have hv0 : v ≠ 0 := fun h0 ↦
    hT.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 (by simpa [v] using h0))
  have heig : (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = hT.eigenvalues i • v := by
    rw [← symmNormalPrecond_kc_zero_kr_zero hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ hkc0 hkr0]
    exact hT.mulVec_eigenvectorBasis i
  rw [one_mulVec] at heig
  have hdiff : (1 - hT.eigenvalues i) • v = 0 := by
    rw [sub_smul, one_smul, ← heig, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hv0)).symm

/-- Spectral ratio $\lambda_{\max}(B_{21} B_{21}^\top) / (\delta + \lambda_{\min}(B_{22}
B_{22}^\top))$ appearing in the normal-equations spectral upper bounds for `0 < kc`. -/
noncomputable def normalSpectralUpperRatio {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) : ℝ :=
  let B21 := scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
  let B22 := scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ
  let hB21_psd : (B21 * B21ᵀ).PosSemidef :=
    (conjTranspose_eq_transpose_of_trivial B21) ▸ posSemidef_self_mul_conjTranspose B21
  let hB22_psd : (B22 * B22ᵀ).PosSemidef :=
    (conjTranspose_eq_transpose_of_trivial B22) ▸ posSemidef_self_mul_conjTranspose B22
  hB21_psd.isHermitian.isSymm.maxEigenvalue / (δ + hB22_psd.isHermitian.isSymm.minEigenvalue)

/-- Definitional unfolding of `normalSpectralUpperRatio`. -/
theorem normalSpectralUpperRatio_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    normalSpectralUpperRatio Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      let B21 := scaledBlock21 Q A Pc Pr hkc hkr diag1 diag2 ρ
      let B22 := scaledBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ
      let hB21_psd : (B21 * B21ᵀ).PosSemidef :=
        (conjTranspose_eq_transpose_of_trivial B21) ▸ posSemidef_self_mul_conjTranspose B21
      let hB22_psd : (B22 * B22ᵀ).PosSemidef :=
        (conjTranspose_eq_transpose_of_trivial B22) ▸ posSemidef_self_mul_conjTranspose B22
      hB21_psd.isHermitian.isSymm.maxEigenvalue /
        (δ + hB22_psd.isHermitian.isSymm.minEigenvalue) := by
  rfl

private lemma symmNormalPrecond_eig_bounds {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (i : Fin m) :
    let hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
    let u := normalSpectralUpperRatio Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    (0 < kc → 0 < kr →
      hT.eigenvalues i ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) (2 + u)) ∧
    (0 < kc → kr = 0 → hT.eigenvalues i ∈ Set.Icc 1 (1 + u)) ∧
    (kc = 0 → 0 < kr →
      hT.eigenvalues i ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2) ∧
    (kc = 0 → kr = 0 → hT.eigenvalues i = 1) := by
  have hspec := (spectral_analysis_normalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).2 i
  exact ⟨hspec.1, hspec.2.1, hspec.2.2,
    fun h1 h2 ↦ eigenvalues_symmNormalPrecond_zero_zero hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
      h1 h2 i⟩

/-- **Real-spectrum enclosure in permuted row coordinates**: every `lam` in the real
spectrum of $P_{NE,(k_c,k_r)}^{-1} \mathscr{P}_r \widehat{M} \mathscr{P}_r^\top$ equals an
eigenvalue of `symmNormalPrecond` and lies in the corresponding regime interval (including
`{1}` when `kc = 0` and `kr = 0`). -/
theorem spectrum_permNormalPrecond_subset {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ
      ((permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
        (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
          (Pr.permMatrix ℝ)ᵀ))) :
    let hT := (posDef_symmNormalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
    let upperRatio := normalSpectralUpperRatio Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    (∃ i : Fin m, lam = hT.eigenvalues i) ∧
      (0 < kc → 0 < kr →
        lam ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) (2 + upperRatio)) ∧
      (0 < kc → kr = 0 → lam ∈ Set.Icc 1 (1 + upperRatio)) ∧
      (kc = 0 → 0 < kr →
        lam ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2) ∧
      (kc = 0 → kr = 0 → lam = 1) := by
  intro hT B upperRatio
  have hS_sym : (Pr.permMatrix ℝ * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ *
      (Pr.permMatrix ℝ)ᵀ).IsSymm := by
    rw [permMatrix_mul_mul_transpose]
    exact (isSymm_approxNormalMatrix hQ.isHermitian.isSymm A Pc hkc diag1 diag2 ρ δ).submatrix Pr
  obtain ⟨i, hi⟩ := exists_eigenvalue_of_mem_spectrum_inv_mul
    (posDef_permNormalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ) hS_sym hlam
  have hi' : lam = hT.eigenvalues i := by
    rw [hi]; congr 1
    exact (symmNormalPrecond_def hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).symm
  have hb := symmNormalPrecond_eig_bounds hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ i
  exact ⟨⟨i, hi'⟩, fun h1 h2 ↦ hi' ▸ hb.1 h1 h2, fun h1 h2 ↦ hi' ▸ hb.2.1 h1 h2,
    fun h1 h2 ↦ hi' ▸ hb.2.2.1 h1 h2, fun h1 h2 ↦ hi'.trans (hb.2.2.2 h1 h2)⟩

/-- **Real-spectrum enclosure in original row coordinates**: every `lam` in the real
spectrum of $P_{NE,\mathrm{orig}}^{-1} \widehat{M}$ equals an eigenvalue of
`symmNormalPrecondOrig` and lies in the corresponding regime interval (including `{1}` when
`kc = 0` and `kr = 0`). -/
theorem spectrum_normalPrecond_subset {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ
      ((normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
        approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ)) :
    let hT := (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
    let upperRatio := normalSpectralUpperRatio Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    (∃ i : Fin m, lam = hT.eigenvalues i) ∧
      (0 < kc → 0 < kr →
        lam ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) (2 + upperRatio)) ∧
      (0 < kc → kr = 0 → lam ∈ Set.Icc 1 (1 + upperRatio)) ∧
      (kc = 0 → 0 < kr →
        lam ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2) ∧
      (kc = 0 → kr = 0 → lam = 1) := by
  intro hT B upperRatio
  have hM_sym := isSymm_approxNormalMatrix hQ.isHermitian.isSymm A Pc hkc diag1 diag2 ρ δ
  obtain ⟨i, hi⟩ := exists_eigenvalue_of_mem_spectrum_inv_mul
    (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ) hM_sym hlam
  have hi' : lam = hT.eigenvalues i := by rw [hi]; congr 1
  have heig_eq := congrFun
    (eigenvalues_symmNormalPrecondOrig_eq hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ) i
  have hb := symmNormalPrecond_eig_bounds hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ i
  exact ⟨⟨i, hi'⟩, fun h1 h2 ↦ (hi'.trans heig_eq) ▸ hb.1 h1 h2,
    fun h1 h2 ↦ (hi'.trans heig_eq) ▸ hb.2.1 h1 h2,
    fun h1 h2 ↦ (hi'.trans heig_eq) ▸ hb.2.2.1 h1 h2,
    fun h1 h2 ↦ (hi'.trans heig_eq).trans (hb.2.2.2 h1 h2)⟩

/-! ### 2. Block-Diagonal Saddle-Point Preconditioner $P_{AS}$ (Section 3.1, Eq. 3.1–3.3) -/

private lemma posDef_fromBlocks_zero_local {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
      hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq]
  · rw [star_trivial]
    have hzd : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hzd, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
      simpa [dotProduct, star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have h2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
      simpa [dotProduct, star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
    change 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr))
    by_cases hl : z ∘ Sum.inl = 0
    · have hr : z ∘ Sum.inr ≠ 0 := fun hr0 ↦
        hz (by ext (i | j) <;> [exact congrFun hl i; exact congrFun hr0 j])
      have h2p : 0 < (z ∘ Sum.inr) ⬝ᵥ (B *ᵥ (z ∘ Sum.inr)) := by
        simpa [dotProduct, star_trivial] using hB.dotProduct_mulVec_pos hr
      linarith
    · have h1p : 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
        simpa [dotProduct, star_trivial] using hA.dotProduct_mulVec_pos hl
      linarith

/-- Block-diagonal saddle-point preconditioner:
$P_{AS,(k_c, k_r)} = \begin{bmatrix} \widehat{Q} + \rho I_n & 0 \\ 0 & P_{NE} \end{bmatrix}$
in original row and column coordinates. -/
noncomputable def saddleBlockPrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (approxRegHessian Q Pc hkc diag1 diag2 ρ) 0 0
    (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)

/-- Definitional unfolding of `saddleBlockPrecond`. -/
theorem saddleBlockPrecond_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ =
      Matrix.fromBlocks (approxRegHessian Q Pc hkc diag1 diag2 ρ) 0 0
        (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ) := by
  rfl

/-- Symmetry of `saddleBlockPrecond` when `Q` is symmetric. -/
theorem isSymm_saddleBlockPrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool) (ρ δ : ℝ) :
    (saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
  have hF : (approxRegHessian Q Pc hkc diag1 diag2 ρ).IsSymm := by
    rw [approxRegHessian_def]
    exact (isSymm_approxHessian hQ Pc hkc diag1 diag2).add (isSymm_one.smul ρ)
  have hP : (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
    rw [normalPrecond_def]
    refine IsSymm.transpose_mul_mul ?_ (Pr.permMatrix ℝ)
    rw [permNormalPrecond_def, IsSymm, transpose_submatrix, fromBlocks_transpose, transpose_zero,
      transpose_zero]
    have h1 : (permNormalBlock11 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
      rw [permNormalBlock11_def]
      refine IsSymm.add (IsSymm.add ?_ ?_) (isSymm_one.smul δ) <;> simp [IsSymm, transpose_mul]
    have h2 : (droppedNormalBlock22 Q A Pc Pr hkc hkr diag1 diag2 ρ δ).IsSymm := by
      rw [droppedNormalBlock22_eq]
      exact IsSymm.add (by simp [IsSymm, transpose_mul]) (isSymm_one.smul δ)
    rw [h1.eq, h2.eq]
  rw [saddleBlockPrecond_def, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, hF.eq,
    hP.eq]

/-- Positive definiteness of `saddleBlockPrecond` for positive semidefinite `Q` and `0 < ρ`,
`0 < δ`. -/
theorem posDef_saddleBlockPrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ).PosDef :=
  posDef_fromBlocks_zero_local (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ)
    (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ)

/-- Similarity-transformed regularized primal Hessian $\widetilde{F} = \widehat{F}^{-1/2} F
\widehat{F}^{-1/2}$. -/
noncomputable def symmRegHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).invSqrt * regHessian Q ρ *
    (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).invSqrt

/-- Definitional unfolding of `symmRegHessian`. -/
theorem symmRegHessian_def {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    symmRegHessian hQ Pc hkc diag1 diag2 hρ =
      (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).invSqrt * regHessian Q ρ *
        (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).invSqrt := by
  rfl

/-- Positive definiteness of `symmRegHessian`. -/
theorem posDef_symmRegHessian {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (symmRegHessian hQ Pc hkc diag1 diag2 hρ).PosDef :=
  (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).posDef_invSqrt_mul_mul_invSqrt
    (posDef_regHessian hQ hρ)

/-- Trace identity $\mathrm{Tr}(\widetilde{F}) = n$. -/
theorem trace_symmRegHessian_eq_card {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (symmRegHessian hQ Pc hkc diag1 diag2 hρ).trace = n := by
  have hFhat := posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ
  rw [symmRegHessian_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hFhat.invSqrt_mul_invSqrt]
  exact trace_approxRegHessian_inv_mul_regHessian hQ Pc hkc diag1 diag2 hρ

/-- Spectral enclosure of `1` by `symmRegHessian`: when `0 < n`,
$\alpha_F = \lambda_{\min}(\widetilde{F}) \le 1 \le \lambda_{\max}(\widetilde{F}) = \beta_F$. -/
theorem minEigenvalue_symmRegHessian_le_one_le_maxEigenvalue {n kc : ℕ} (hn : 0 < n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n)
    (diag1 diag2 : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian.isSymm.minEigenvalue ≤ 1 ∧
      1 ≤ (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian.isSymm.maxEigenvalue := by
  have hF := (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian
  have htr : ∑ i : Fin n, hF.eigenvalues i = (n : ℝ) := by
    simpa [hF.trace_eq_sum_eigenvalues] using
      trace_symmRegHessian_eq_card hQ Pc hkc diag1 diag2 hρ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : ∀ i : Fin n, hF.isSymm.minEigenvalue ≤ hF.eigenvalues i := fun i ↦ by
    rw [IsSymm.minEigenvalue_def]
    exact csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
  have hge : ∀ i : Fin n, hF.eigenvalues i ≤ hF.isSymm.maxEigenvalue := fun i ↦ by
    rw [IsSymm.maxEigenvalue_def]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have hsum_lo : (n : ℝ) * hF.isSymm.minEigenvalue ≤ n := by
    calc (n : ℝ) * hF.isSymm.minEigenvalue
        = ∑ _ : Fin n, hF.isSymm.minEigenvalue := by simp
      _ ≤ ∑ i : Fin n, hF.eigenvalues i := Finset.sum_le_sum fun i _ ↦ hle i
      _ = n := htr
  have hsum_hi : (n : ℝ) ≤ (n : ℝ) * hF.isSymm.maxEigenvalue := by
    calc (n : ℝ) = ∑ i : Fin n, hF.eigenvalues i := htr.symm
      _ ≤ ∑ _ : Fin n, hF.isSymm.maxEigenvalue := Finset.sum_le_sum fun i _ ↦ hge i
      _ = (n : ℝ) * hF.isSymm.maxEigenvalue := by simp
  exact ⟨le_of_mul_le_mul_left (by simpa using hsum_lo) hn_pos,
    le_of_mul_le_mul_left (by simpa using hsum_hi) hn_pos⟩

/-- Cholesky-based block-diagonal saddle-point preconditioner $P_{AS}^C$ (`diag1 = true`,
`diag2 = true`). -/
noncomputable def choleskySaddlePrecond {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (ρ δ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  saddleBlockPrecond Q A Pc Pr hkc hkr true true ρ δ

/-- Definitional unfolding of `choleskySaddlePrecond`. -/
theorem choleskySaddlePrecond_def {n m kc kr : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m))
    (hkc : kc ≤ n) (hkr : kr ≤ m) (ρ δ : ℝ) :
    choleskySaddlePrecond Q A Pc Pr hkc hkr ρ δ =
      saddleBlockPrecond Q A Pc Pr hkc hkr true true ρ δ := by
  rfl

/-- Positive definiteness of `choleskySaddlePrecond`. -/
theorem posDef_choleskySaddlePrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) : (choleskySaddlePrecond Q A Pc Pr hkc hkr ρ δ).PosDef :=
  posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr true true hρ hδ

/-- Implicit-$LDL^\top$-based block-diagonal saddle-point preconditioner
$\widehat{P}_{AS,(|\mathcal{N}|, 0)}^L$ (`diag1 = true`, `diag2 = false`, `kr = 0`, `Pr = 1`). -/
noncomputable def ldlSaddlePrecond {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (ρ δ : ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  saddleBlockPrecond Q A Pc 1 hkc (Nat.zero_le m) true false ρ δ

/-- Definitional unfolding of `ldlSaddlePrecond`. -/
theorem ldlSaddlePrecond_def {n m kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) (ρ δ : ℝ) :
    ldlSaddlePrecond Q A Pc hkc ρ δ =
      saddleBlockPrecond Q A Pc 1 hkc (Nat.zero_le m) true false ρ δ := by
  rfl

/-- Positive definiteness of `ldlSaddlePrecond`. -/
theorem posDef_ldlSaddlePrecond {n m kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    (ldlSaddlePrecond Q A Pc hkc ρ δ).PosDef :=
  posDef_saddleBlockPrecond hQ A Pc 1 hkc (Nat.zero_le m) true false hρ hδ

/-- Non-separable block Hessian approximation:
$\widehat{Q} = \mathscr{P}_c \mathrm{diag}(\mathrm{Diag}(Q_1), Q_2) \mathscr{P}_c^\top$. -/
def nonSeparableHessianApprox {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) : Matrix (Fin n) (Fin n) ℝ :=
  approxHessian Q Pc hkc true false

/-- Definitional unfolding of `nonSeparableHessianApprox`. -/
theorem nonSeparableHessianApprox_def {n kc : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    nonSeparableHessianApprox Q Pc hkc = approxHessian Q Pc hkc true false := by
  rfl

/-- Positive semidefiniteness of `nonSeparableHessianApprox`. -/
theorem posSemidef_nonSeparableHessianApprox {n kc : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    (nonSeparableHessianApprox Q Pc hkc).PosSemidef :=
  posSemidef_approxHessian hQ Pc hkc true false

/-- Block identity for the non-separable Hessian approximation:
$\mathscr{P}_c^\top \widehat{Q} \mathscr{P}_c$ equals
$\mathrm{diag}(\mathrm{Diag}(Q_1), Q_2)$ under `finSplitEquiv hkc`. -/
theorem perm_nonSeparableHessianApprox_submatrix_eq_fromBlocks {n kc : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n)) (hkc : kc ≤ n) :
    ((Pc.permMatrix ℝ)ᵀ * nonSeparableHessianApprox Q Pc hkc * Pc.permMatrix ℝ).submatrix
        (finSplitEquiv hkc) (finSplitEquiv hkc) =
      Matrix.fromBlocks (Matrix.diagonal (hessianBlock1 Q Pc hkc).diag) 0 0
        (hessianBlock2 Q Pc hkc) := by
  rw [nonSeparableHessianApprox_def, approxHessian_def, approxHessianBlock1_def,
    approxHessianBlock2_def, blockDiagChoice_true, blockDiagChoice_false]
  set M := (Matrix.fromBlocks (Matrix.diagonal (hessianBlock1 Q Pc hkc).diag) 0 0
    (hessianBlock2 Q Pc hkc)).submatrix (finSplitEquiv hkc).symm (finSplitEquiv hkc).symm
  have hmid : (Pc.permMatrix ℝ)ᵀ * (Pc.permMatrix ℝ * M * (Pc.permMatrix ℝ)ᵀ) *
      Pc.permMatrix ℝ = M := by
    calc (Pc.permMatrix ℝ)ᵀ * (Pc.permMatrix ℝ * M * (Pc.permMatrix ℝ)ᵀ) * Pc.permMatrix ℝ
        = ((Pc.permMatrix ℝ)ᵀ * Pc.permMatrix ℝ) * M *
            ((Pc.permMatrix ℝ)ᵀ * Pc.permMatrix ℝ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [permMatrix_transpose_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [hmid]
  ext (i | i) (j | j) <;> simp [M]

/-! ### 3. Theorem 3.1 and Appendix A Spectral Analysis of $P_{AS}^{-1} K$ -/

/-- Scaled off-diagonal coupling block $R = P_{NE}^{-1/2} A \widehat{F}^{-1/2}$ in original row
and column coordinates. -/
noncomputable def scaledSaddleOffDiag {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) : Matrix (Fin m) (Fin n) ℝ :=
  (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt * A *
    (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).invSqrt

/-- Definitional unfolding of `scaledSaddleOffDiag`. -/
theorem scaledSaddleOffDiag_def {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ =
      (posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ).invSqrt * A *
        (posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ).invSqrt := by
  rfl

/-- Symmetrized preconditioned saddle-point matrix $P_{AS}^{-1/2} K P_{AS}^{-1/2}$. -/
noncomputable def symmSaddlePrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).invSqrt *
    saddleMatrix Q A ρ δ *
    (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).invSqrt

/-- Definitional unfolding of `symmSaddlePrecond`. -/
theorem symmSaddlePrecond_def {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ =
      (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).invSqrt *
        saddleMatrix Q A ρ δ *
        (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).invSqrt := by
  rfl

/-- Symmetry of `symmSaddlePrecond` for positive semidefinite `Q` and `0 < ρ`, `0 < δ`. -/
theorem isSymm_symmSaddlePrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    (symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).IsSymm :=
  (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ
    hδ).isSymm_invSqrt_mul_mul_invSqrt (isSymm_saddleMatrix hQ.isHermitian.isSymm A ρ δ)

private lemma posSemidef_fromBlocks_zero_local {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero,
      hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq]
  · rw [star_trivial]
    have hzd : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hzd, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg
      (by simpa [dotProduct, star_trivial] using hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl))
      (by simpa [dotProduct, star_trivial] using hB.dotProduct_mulVec_nonneg (z ∘ Sum.inr))

private lemma fromBlocks_invSqrt_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hAB : (Matrix.fromBlocks A 0 0 B).PosDef) :
    hAB.invSqrt = Matrix.fromBlocks hA.invSqrt 0 0 hB.invSqrt := by
  set S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B)
  have hS_psd : S.PosSemidef :=
    posSemidef_fromBlocks_zero_local (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B))
  have hS_sq : S * S = Matrix.fromBlocks A 0 0 B := by
    dsimp [S]
    rw [fromBlocks_multiply]
    simp [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hsqrt : CFC.sqrt (Matrix.fromBlocks A 0 0 B) = S :=
    (CFC.sqrt_eq_iff (Matrix.fromBlocks A 0 0 B) S hAB.posSemidef.nonneg hS_psd.nonneg).mpr hS_sq
  rw [PosDef.invSqrt_def, hsqrt]
  apply Matrix.inv_eq_left_inv
  dsimp [S]
  rw [fromBlocks_multiply]
  simp [hA.invSqrt_mul_sqrt, hB.invSqrt_mul_sqrt]

/-- Block matrix formula for the symmetrized preconditioned saddle-point matrix:
$P_{AS}^{-1/2} K P_{AS}^{-1/2} = \begin{bmatrix} -\widetilde{F} & R^\top \\ R &
\delta P_{NE}^{-1} \end{bmatrix}$. -/
theorem symmSaddlePrecond_eq_fromBlocks {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ =
      Matrix.fromBlocks (-symmRegHessian hQ Pc hkc diag1 diag2 hρ)
        (scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)ᵀ
        (scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)
        (δ • (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹) := by
  set hFhat := posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ
  set hP := posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  set hPAS := posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  have hinv_eq : hPAS.invSqrt = Matrix.fromBlocks hFhat.invSqrt 0 0 hP.invSqrt :=
    fromBlocks_invSqrt_eq hFhat hP (by simpa [saddleBlockPrecond_def] using hPAS)
  rw [symmSaddlePrecond_def, saddleMatrix_def, hinv_eq, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [symmRegHessian_def, Matrix.mul_neg, Matrix.neg_mul]
  · rw [scaledSaddleOffDiag_def, transpose_mul, transpose_mul, hFhat.isSymm_invSqrt.eq,
      hP.isSymm_invSqrt.eq, Matrix.mul_assoc]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP.invSqrt_mul_invSqrt]

/-- Gram identity $R R^\top = \widetilde{M}_{NE,\mathrm{orig}} - \delta P_{NE}^{-1}$. -/
theorem scaledSaddleOffDiag_mul_transpose {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ *
        (scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)ᵀ =
      symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ -
        δ • (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ := by
  set hFhat := posDef_approxRegHessian hQ Pc hkc diag1 diag2 hρ
  set hP := posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  have hMsub : approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ - δ • 1 =
      A * approxInvHessian Q Pc hkc diag1 diag2 ρ * Aᵀ := by
    rw [approxNormalMatrix_def, add_sub_cancel_right]
  calc scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ *
        (scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)ᵀ
      = (hP.invSqrt * A * hFhat.invSqrt) * (hFhat.invSqrt * Aᵀ * hP.invSqrt) := by
          rw [scaledSaddleOffDiag_def, transpose_mul, transpose_mul, hFhat.isSymm_invSqrt.eq,
            hP.isSymm_invSqrt.eq]
          simp only [Matrix.mul_assoc]
    _ = hP.invSqrt * (A * (hFhat.invSqrt * hFhat.invSqrt) * Aᵀ) * hP.invSqrt := by
          simp only [Matrix.mul_assoc]
    _ = hP.invSqrt * (A * approxInvHessian Q Pc hkc diag1 diag2 ρ * Aᵀ) * hP.invSqrt := by
          rw [hFhat.invSqrt_mul_invSqrt, approxInvHessian_def]
    _ = hP.invSqrt * (approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ - δ • 1) * hP.invSqrt := by
          rw [hMsub]
    _ = hP.invSqrt * approxNormalMatrix Q A Pc hkc diag1 diag2 ρ δ * hP.invSqrt -
          δ • (hP.invSqrt * hP.invSqrt) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ -
          δ • (normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ := by
          rw [symmNormalPrecondOrig_def, hP.invSqrt_mul_invSqrt]

private lemma posDef_add_smul_one_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hF : F.IsSymm) {lam : ℝ} (hpos : -hF.minEigenvalue < lam) :
    (F + lam • 1).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (hF.add (isSymm_one.smul lam))) fun c hc ↦ ?_
  rw [star_trivial, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := c)).mpr hc
  nlinarith [hF.minEigenvalue_mul_dotProduct_le c]

private lemma isSymm_minEigenvalue_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : Matrix ι ι ℝ} (hF : F.IsSymm) : hF.neg.minEigenvalue = -hF.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hF.exists_unit_eigenvector_maxEigenvalue
    have hle := hF.neg.minEigenvalue_mul_dotProduct_le v
    rw [hv1, mul_one, neg_mulVec, dotProduct_neg, heig, dotProduct_smul, smul_eq_mul, hv1,
      mul_one] at hle
    exact hle
  · refine hF.neg.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [neg_mulVec, dotProduct_neg]
    linarith [hF.dotProduct_mulVec_le_maxEigenvalue_mul c]

private lemma isSymm_maxEigenvalue_neg {ι : Type*} [Fintype ι] [Nonempty ι]
    {F : Matrix ι ι ℝ} (hF : F.IsSymm) : hF.neg.maxEigenvalue = -hF.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine hF.neg.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [neg_mulVec, dotProduct_neg]
    linarith [hF.minEigenvalue_mul_dotProduct_le c]
  · obtain ⟨v, hv1, heig⟩ := hF.exists_unit_eigenvector_minEigenvalue
    have hle := hF.neg.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [hv1, mul_one, neg_mulVec, dotProduct_neg, heig, dotProduct_smul, smul_eq_mul, hv1,
      mul_one] at hle
    exact hle

private lemma rayleigh_inv_add_smul_one_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : Matrix ι ι ℝ} (hF : F.IsSymm) {lam : ℝ} (hpos : -hF.minEigenvalue < lam)
    {z : ι → ℝ} (hz : z ≠ 0) :
    IsUnit (F + lam • 1) ∧
      ∃ γ ∈ Set.Icc hF.minEigenvalue hF.maxEigenvalue,
        0 < γ + lam ∧ z ⬝ᵥ ((F + lam • 1)⁻¹ *ᵥ z) = (γ + lam)⁻¹ * (z ⬝ᵥ z) := by
  have hH := posDef_add_smul_one_of_pos hF hpos
  have hmin_ge : hF.minEigenvalue + lam ≤ hH.isHermitian.isSymm.minEigenvalue :=
    hH.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      linarith [hF.minEigenvalue_mul_dotProduct_le c]
  have hmax_le : hH.isHermitian.isSymm.maxEigenvalue ≤ hF.maxEigenvalue + lam :=
    hH.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      linarith [hF.dotProduct_mulVec_le_maxEigenvalue_mul c]
  have hmin_pos : 0 < hF.minEigenvalue + lam := by linarith
  have hinv_lo : (hF.maxEigenvalue + lam)⁻¹ ≤ hH.inv.isHermitian.isSymm.minEigenvalue := by
    rw [hH.minEigenvalue_inv]
    exact inv_anti₀ hH.maxEigenvalue_pos hmax_le
  have hinv_hi : hH.inv.isHermitian.isSymm.maxEigenvalue ≤ (hF.minEigenvalue + lam)⁻¹ := by
    rw [hH.maxEigenvalue_inv]
    exact inv_anti₀ hmin_pos hmin_ge
  have hz_pos : 0 < z ⬝ᵥ z := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := z)).mpr hz
  set r := (z ⬝ᵥ ((F + lam • 1)⁻¹ *ᵥ z)) / (z ⬝ᵥ z)
  have hr_lo : (hF.maxEigenvalue + lam)⁻¹ ≤ r := by
    rw [le_div_iff₀ hz_pos]
    calc (hF.maxEigenvalue + lam)⁻¹ * (z ⬝ᵥ z)
        ≤ hH.inv.isHermitian.isSymm.minEigenvalue * (z ⬝ᵥ z) :=
          mul_le_mul_of_nonneg_right hinv_lo hz_pos.le
      _ ≤ z ⬝ᵥ ((F + lam • 1)⁻¹ *ᵥ z) :=
          hH.inv.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le z
  have hr_hi : r ≤ (hF.minEigenvalue + lam)⁻¹ := by
    rw [div_le_iff₀ hz_pos]
    calc z ⬝ᵥ ((F + lam • 1)⁻¹ *ᵥ z)
        ≤ hH.inv.isHermitian.isSymm.maxEigenvalue * (z ⬝ᵥ z) :=
          hH.inv.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul z
      _ ≤ (hF.minEigenvalue + lam)⁻¹ * (z ⬝ᵥ z) :=
          mul_le_mul_of_nonneg_right hinv_hi hz_pos.le
  have hmax_pos : 0 < hF.maxEigenvalue + lam := by linarith [hF.minEigenvalue_le_maxEigenvalue]
  have hr_pos : 0 < r := lt_of_lt_of_le (inv_pos.mpr hmax_pos) hr_lo
  have hrinv_lo : hF.minEigenvalue + lam ≤ r⁻¹ := by
    rw [← inv_inv (hF.minEigenvalue + lam)]
    exact inv_anti₀ hr_pos hr_hi
  have hrinv_hi : r⁻¹ ≤ hF.maxEigenvalue + lam := by
    rw [← inv_inv (hF.maxEigenvalue + lam)]
    exact inv_anti₀ (inv_pos.mpr hmax_pos) hr_lo
  refine ⟨hH.isUnit, r⁻¹ - lam, ⟨by linarith, by linarith⟩, by linarith [inv_pos.mpr hr_pos], ?_⟩
  have hmul : r * (z ⬝ᵥ z) = z ⬝ᵥ ((F + lam • 1)⁻¹ *ᵥ z) := div_mul_cancel₀ _ hz_pos.ne'
  rw [sub_add_cancel, inv_inv, hmul]

private lemma rayleigh_inv_add_smul_one_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : Matrix ι ι ℝ} (hF : F.IsSymm) {lam : ℝ} (hneg : lam < -hF.maxEigenvalue)
    {z : ι → ℝ} (hz : z ≠ 0) :
    IsUnit (F + lam • 1) ∧
      ∃ γ ∈ Set.Icc hF.minEigenvalue hF.maxEigenvalue,
        γ + lam < 0 ∧ z ⬝ᵥ ((F + lam • 1)⁻¹ *ᵥ z) = (γ + lam)⁻¹ * (z ⬝ᵥ z) := by
  have hpos : -hF.neg.minEigenvalue < -lam := by rw [isSymm_minEigenvalue_neg hF]; linarith
  obtain ⟨hu, γ', hγ', _, hdot⟩ := rayleigh_inv_add_smul_one_of_pos hF.neg hpos hz
  have hsub : -F + (-lam) • 1 = -(F + lam • 1) := by rw [neg_smul, neg_add]
  rw [hsub] at hu hdot
  have hinv_neg : (F + lam • 1)⁻¹ = -(-(F + lam • 1))⁻¹ := by
    apply Matrix.inv_eq_left_inv
    have hdet : IsUnit (-(F + lam • 1)).det := (isUnit_iff_isUnit_det _).mp hu
    rw [Matrix.neg_mul, ← Matrix.mul_neg, nonsing_inv_mul _ hdet]
  refine ⟨by simpa using hu.neg, -γ', ⟨?_, ?_⟩, by linarith, ?_⟩
  · rw [isSymm_maxEigenvalue_neg hF] at hγ'; linarith [hγ'.2]
  · rw [isSymm_minEigenvalue_neg hF] at hγ'; linarith [hγ'.1]
  · have heq : -(γ' + -lam) = -γ' + lam := by ring
    rw [hinv_neg, neg_mulVec, dotProduct_neg, hdot, ← neg_mul, ← inv_neg, heq]

private lemma isUnit_add_smul_one_of_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {F : Matrix ι ι ℝ} (hF : F.IsSymm) {lam : ℝ}
    (hbranch : lam < -hF.maxEigenvalue ∨ -hF.minEigenvalue < lam) :
    IsUnit (F + lam • 1) := by
  rcases hbranch with hneg | hpos
  · have hpos' : -hF.neg.minEigenvalue < -lam := by rw [isSymm_minEigenvalue_neg hF]; linarith
    have hN : (-(F + lam • 1)).PosDef := by
      rw [show -(F + lam • 1) = -F + (-lam) • 1 from by rw [neg_add, neg_smul]]
      exact posDef_add_smul_one_of_pos hF.neg hpos'
    simpa using hN.isUnit.neg
  · exact (posDef_add_smul_one_of_pos hF hpos).isUnit

private lemma omega_bounds_of_normalPrecond {n m kc kr : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (Pc : Equiv.Perm (Fin n))
    (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m) (diag1 diag2 : Bool)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {w₂ : Fin m → ℝ} (hw₂ : w₂ ≠ 0) :
    let hM := (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let R := scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
    let P := normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    let ω := (w₂ ⬝ᵥ ((δ • P⁻¹) *ᵥ w₂)) / (w₂ ⬝ᵥ w₂)
    let γ_NE := (w₂ ⬝ᵥ (symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ *ᵥ w₂)) /
      (w₂ ⬝ᵥ w₂)
    let z := Rᵀ *ᵥ w₂
    0 < ω ∧ ω ≤ 1 ∧ γ_NE ∈ Set.Icc hM.isSymm.minEigenvalue hM.isSymm.maxEigenvalue ∧
      (z ⬝ᵥ z) / (w₂ ⬝ᵥ w₂) = γ_NE - ω ∧ ω ≤ γ_NE ∧ (z ≠ 0 → ω < γ_NE) ∧ (z = 0 → ω = γ_NE) := by
  intro hM R P ω γ_NE z
  have hP := posDef_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ hδ
  have hw_pos : 0 < w₂ ⬝ᵥ w₂ := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := w₂)).mpr hw₂
  have hδP_pd : (δ • P⁻¹).PosDef := hP.inv.smul hδ
  have hω_pos : 0 < ω := by
    refine div_pos ?_ hw_pos
    simpa only [star_trivial] using hδP_pd.dotProduct_mulVec_pos hw₂
  have hδ_le_P : δ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ P :=
    smul_one_le_normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  have hPinv_le : P⁻¹ ≤ δ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hinv := (PosDef.one.smul hδ).inv_le_inv hδ_le_P
    have hδ_inv : (δ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = δ⁻¹ • 1 := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hδ.ne',
        one_smul]
    rwa [hδ_inv] at hinv
  have hδPinv_le : δ • P⁻¹ ≤ 1 := by
    rw [Matrix.le_iff]
    have hsub : (δ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - P⁻¹).PosSemidef :=
      Matrix.le_iff.mp hPinv_le
    have heq : (1 : Matrix (Fin m) (Fin m) ℝ) - δ • P⁻¹ = δ • (δ⁻¹ • 1 - P⁻¹) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    rw [heq]
    exact hsub.smul hδ.le
  have hω_le : ω ≤ 1 := by
    rw [div_le_one hw_pos]
    have h := (Matrix.le_iff.mp hδPinv_le).dotProduct_mulVec_nonneg w₂
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, one_mulVec] at h
    exact h
  have hγ_mem : γ_NE ∈ Set.Icc hM.isSymm.minEigenvalue hM.isSymm.maxEigenvalue := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hw_pos]
      exact hM.isSymm.minEigenvalue_mul_dotProduct_le w₂
    · rw [div_le_iff₀ hw_pos]
      exact hM.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul w₂
  have hz_dot : z ⬝ᵥ z =
      w₂ ⬝ᵥ (symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ *ᵥ w₂) -
        w₂ ⬝ᵥ ((δ • P⁻¹) *ᵥ w₂) := by
    calc z ⬝ᵥ z = (Rᵀ *ᵥ w₂) ⬝ᵥ (Rᵀ *ᵥ w₂) := rfl
      _ = (w₂ ᵥ* R) ⬝ᵥ (Rᵀ *ᵥ w₂) := by rw [mulVec_transpose]
      _ = w₂ ⬝ᵥ (R *ᵥ (Rᵀ *ᵥ w₂)) := by rw [← dotProduct_mulVec]
      _ = w₂ ⬝ᵥ ((R * Rᵀ) *ᵥ w₂) := by rw [mulVec_mulVec]
      _ = w₂ ⬝ᵥ ((symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ -
            δ • P⁻¹) *ᵥ w₂) := by
          rw [scaledSaddleOffDiag_mul_transpose hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ]
      _ = _ := by rw [sub_mulVec, dotProduct_sub]
  have hratio : (z ⬝ᵥ z) / (w₂ ⬝ᵥ w₂) = γ_NE - ω := by
    dsimp [γ_NE, ω]
    rw [hz_dot, sub_div]
  have hle : ω ≤ γ_NE := by
    have hnn : 0 ≤ (z ⬝ᵥ z) / (w₂ ⬝ᵥ w₂) := div_nonneg
      (by simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)) hw_pos.le
    linarith
  refine ⟨hω_pos, hω_le, hγ_mem, hratio, hle, fun hz0 ↦ ?_, fun hz0 ↦ ?_⟩
  · have hz_pos : 0 < z ⬝ᵥ z := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := z)).mpr hz0
    have hdiv_pos : 0 < (z ⬝ᵥ z) / (w₂ ⬝ᵥ w₂) := div_pos hz_pos hw_pos
    linarith
  · rw [hz0, dotProduct_zero, zero_div] at hratio
    linarith

private lemma quadratic_neg_branch_lower {lam β_F γ_F ω γ_NE β_NE : ℝ}
    (hγF : γ_F ≤ β_F) (hβF : 0 < β_F) (hω : 0 < ω) (hγNE : γ_NE ≤ β_NE) (hβNE : 0 ≤ β_NE)
    (hlam : lam < -β_F) (hquad : lam ^ 2 + (γ_F - ω) * lam - (ω * (γ_F - 1) + γ_NE) = 0) :
    -β_F - Real.sqrt β_NE ≤ lam := by
  set s := Real.sqrt β_NE
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg β_NE
  have hs_sq : s ^ 2 = β_NE := Real.sq_sqrt hβNE
  set t₀ := -β_F - s
  have hft : t₀ ^ 2 + (γ_F - ω) * t₀ - (ω * (γ_F - 1) + γ_NE) =
      (β_F - γ_F) * (β_F + s + ω) + β_F * s + ω * s + ω + (β_NE - γ_NE) := by
    dsimp [t₀]
    rw [← hs_sq]
    ring
  have hft_nn : 0 ≤ t₀ ^ 2 + (γ_F - ω) * t₀ - (ω * (γ_F - 1) + γ_NE) := by
    rw [hft]
    nlinarith
  have hfac : (t₀ - lam) * (t₀ + lam + γ_F - ω) =
      (t₀ ^ 2 + (γ_F - ω) * t₀ - (ω * (γ_F - 1) + γ_NE)) -
        (lam ^ 2 + (γ_F - ω) * lam - (ω * (γ_F - 1) + γ_NE)) := by ring
  rw [hquad, sub_zero] at hfac
  by_contra hlt
  push Not at hlt
  have hpos : 0 < t₀ - lam := sub_pos.mpr hlt
  have hneg : t₀ + lam + γ_F - ω < 0 := by dsimp [t₀]; linarith
  nlinarith

private lemma quadratic_pos_branch_bounds {lam β_F γ_F ω α_NE γ_NE β_NE : ℝ}
    (hγF_pos : 0 < γ_F) (hγF_le : γ_F ≤ β_F) (hβF_ge : 1 ≤ β_F)
    (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hlam_ge_ω : ω ≤ lam)
    (hαNE_pos : 0 < α_NE) (hαNE_le : α_NE ≤ γ_NE) (hγNE_le : γ_NE ≤ β_NE) (hβNE_ge : 1 ≤ β_NE)
    (hquad : lam ^ 2 + (γ_F - ω) * lam - (ω * (γ_F - 1) + γ_NE) = 0) :
    0 < lam ∧ (1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE)) ≤ lam ∧
      lam ≤ 1 + Real.sqrt (β_NE - 1) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hω_pos hlam_ge_ω
  set t₂ := (1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE))
  have hsq2 : Real.sqrt (β_F ^ 2 + 4 * α_NE) ^ 2 = β_F ^ 2 + 4 * α_NE :=
    Real.sq_sqrt (by nlinarith)
  have ht₂_eq : t₂ ^ 2 + β_F * t₂ - α_NE = 0 := by dsimp [t₂]; nlinarith [hsq2]
  have ht₂_pos : 0 < t₂ := by
    dsimp [t₂]
    have hlt : β_F < Real.sqrt (β_F ^ 2 + 4 * α_NE) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  have hlam_poly_pos : 0 < lam ^ 2 + β_F * lam - α_NE := by
    have hid : lam ^ 2 + β_F * lam - α_NE =
        (lam ^ 2 + (γ_F - ω) * lam - (ω * (γ_F - 1) + γ_NE)) +
          (β_F - γ_F) * (lam - ω) + (γ_NE - α_NE) + ω * (β_F + lam - 1) := by ring
    rw [hid, hquad, zero_add]
    have h1 : 0 ≤ (β_F - γ_F) * (lam - ω) := mul_nonneg (sub_nonneg.mpr hγF_le) (by linarith)
    have h2 : 0 ≤ γ_NE - α_NE := sub_nonneg.mpr hαNE_le
    have h3 : 0 < ω * (β_F + lam - 1) := mul_pos hω_pos (by linarith)
    linarith
  have ht₂_le : t₂ ≤ lam := by
    have hfac : (lam - t₂) * (lam + t₂ + β_F) =
        (lam ^ 2 + β_F * lam - α_NE) - (t₂ ^ 2 + β_F * t₂ - α_NE) := by ring
    rw [ht₂_eq, sub_zero] at hfac
    have hsum2 : 0 < lam + t₂ + β_F := by linarith
    nlinarith
  set r := Real.sqrt (β_NE - 1)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = β_NE - 1 := Real.sq_sqrt (sub_nonneg.mpr hβNE_ge)
  set t₁ := 1 + r
  have hft₁ : t₁ ^ 2 + (γ_F - ω) * t₁ - (ω * (γ_F - 1) + γ_NE) =
      (1 - ω) * γ_F + (2 - ω + γ_F) * r + (β_NE - γ_NE) := by
    calc t₁ ^ 2 + (γ_F - ω) * t₁ - (ω * (γ_F - 1) + γ_NE)
        = (1 - ω) * γ_F + (2 - ω + γ_F) * r + (1 + r ^ 2 - γ_NE) := by dsimp [t₁]; ring
      _ = (1 - ω) * γ_F + (2 - ω + γ_F) * r + (β_NE - γ_NE) := by rw [hr_sq]; ring
  have hft₁_nn : 0 ≤ t₁ ^ 2 + (γ_F - ω) * t₁ - (ω * (γ_F - 1) + γ_NE) := by
    rw [hft₁]
    have h1 : 0 ≤ (1 - ω) * γ_F := mul_nonneg (sub_nonneg.mpr hω_le) hγF_pos.le
    have h2 : 0 ≤ (2 - ω + γ_F) * r := mul_nonneg (by linarith) hr_nn
    linarith
  have hlam_le : lam ≤ t₁ := by
    have hfac : (lam - t₁) * (lam + t₁ + γ_F - ω) =
        (lam ^ 2 + (γ_F - ω) * lam - (ω * (γ_F - 1) + γ_NE)) -
          (t₁ ^ 2 + (γ_F - ω) * t₁ - (ω * (γ_F - 1) + γ_NE)) := by ring
    rw [hquad, zero_sub] at hfac
    by_contra hgt
    push Not at hgt
    have hpos1 : 0 < lam - t₁ := sub_pos.mpr hgt
    have hpos2 : 0 < lam + t₁ + γ_F - ω := by dsimp [t₁]; linarith
    nlinarith
  exact ⟨hlam_pos, ht₂_le, hlam_le⟩

private lemma symmSaddlePrecond_eigenvalue_mem_union {n m kc kr : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {lam : ℝ} {w : Fin n ⊕ Fin m → ℝ} (hw : w ≠ 0)
    (heig : symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ *ᵥ w = lam • w) :
    let hF := (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian
    let hM := (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let α_F := hF.isSymm.minEigenvalue
    let β_F := hF.isSymm.maxEigenvalue
    let α_NE := hM.isSymm.minEigenvalue
    let β_NE := hM.isSymm.maxEigenvalue
    let I_minus := Set.Icc (-β_F - Real.sqrt β_NE) (-α_F)
    let I_plus :=
      Set.Icc ((1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE))) (1 + Real.sqrt (β_NE - 1))
    lam ∈ I_minus ∪ I_plus := by
  intro hF hM α_F β_F α_NE β_NE I_minus I_plus
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hαF_pos : 0 < α_F :=
    (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isSymm_minEigenvalue_pos
  have ⟨hαF_le1, h1_le_βF⟩ := minEigenvalue_symmRegHessian_le_one_le_maxEigenvalue hn hQ Pc hkc
    diag1 diag2 hρ
  have hβF_pos : 0 < β_F := lt_of_lt_of_le zero_lt_one h1_le_βF
  have hαNE_pos : 0 < α_NE :=
    (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isSymm_minEigenvalue_pos
  have h1_le_βNE : 1 ≤ β_NE :=
    one_le_maxEigenvalue_symmNormalPrecondOrig hm hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  have hβNE_nn : 0 ≤ β_NE := le_trans zero_le_one h1_le_βNE
  set Ftilde := symmRegHessian hQ Pc hkc diag1 diag2 hρ
  set R := scaledSaddleOffDiag hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  set P := normalPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ
  let w₁ : Fin n → ℝ := w ∘ Sum.inl
  let w₂ : Fin m → ℝ := w ∘ Sum.inr
  have hw_eq : w = Sum.elim w₁ w₂ := by ext (i | j) <;> rfl
  rw [symmSaddlePrecond_eq_fromBlocks, hw_eq, fromBlocks_mulVec] at heig
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at heig
  have heq1 : (Ftilde + lam • 1) *ᵥ w₁ = Rᵀ *ᵥ w₂ := by
    have h1 := congrArg (· ∘ Sum.inl) heig
    ext i
    have hi := congrFun h1 i
    simp only [Function.comp_apply, Sum.elim_inl, Pi.add_apply, neg_mulVec, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [add_mulVec, smul_mulVec, one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have heq2 : R *ᵥ w₁ + (δ • P⁻¹) *ᵥ w₂ = lam • w₂ := by
    have h2 := congrArg (· ∘ Sum.inr) heig
    ext j
    exact congrFun h2 j
  by_cases hw₂0 : w₂ = 0
  · refine Or.inl ?_
    have hw₁0 : w₁ ≠ 0 := fun h1 ↦ hw (by rw [hw_eq, h1, hw₂0]; ext (i | j) <;> rfl)
    rw [hw₂0, mulVec_zero] at heq1
    have hF_eig : Ftilde *ᵥ w₁ = (-lam) • w₁ := by
      rw [add_mulVec, smul_mulVec, one_mulVec] at heq1
      ext i
      have hi := congrFun heq1 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    have hmem := hF.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw₁0 hF_eig
    have hs_nn : 0 ≤ Real.sqrt β_NE := Real.sqrt_nonneg β_NE
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · by_cases hmid : lam ∈ Set.Icc (-β_F) (-α_F)
    · refine Or.inl ⟨by linarith [hmid.1, Real.sqrt_nonneg β_NE], hmid.2⟩
    · have hbranch : lam < -β_F ∨ -α_F < lam := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmid
        exact hmid
      obtain ⟨hω_pos, hω_le, hγNE_mem, hratio, _, hω_lt_γ, hω_eq_γ⟩ :=
        omega_bounds_of_normalPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ hw₂0
      set ω := (w₂ ⬝ᵥ ((δ • P⁻¹) *ᵥ w₂)) / (w₂ ⬝ᵥ w₂)
      set γ_NE := (w₂ ⬝ᵥ (symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ *ᵥ w₂)) /
        (w₂ ⬝ᵥ w₂)
      set z := Rᵀ *ᵥ w₂
      have hw₂_pos : 0 < w₂ ⬝ᵥ w₂ := by
        simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := w₂)).mpr hw₂0
      by_cases hz0 : z = 0
      · refine Or.inr ?_
        have hunit : IsUnit (Ftilde + lam • 1) := isUnit_add_smul_one_of_not_mem hF.isSymm hbranch
        have hw₁0 : w₁ = 0 := by
          have hmul0 : (Ftilde + lam • 1) *ᵥ w₁ = 0 := by rwa [hz0] at heq1
          exact (mulVec_injective_iff_isUnit.mpr hunit) (by simpa using hmul0)
        rw [hw₁0, mulVec_zero, zero_add] at heq2
        have hlam_eq_ω : lam = ω := by
          have hdot := congrArg (w₂ ⬝ᵥ ·) heq2
          rw [dotProduct_smul, smul_eq_mul] at hdot
          dsimp [ω]
          rw [hdot, mul_div_cancel_right₀ _ hw₂_pos.ne']
        have hquad0 : lam ^ 2 + (α_F - ω) * lam - (ω * (α_F - 1) + γ_NE) = 0 := by
          rw [hlam_eq_ω, ← hω_eq_γ hz0]
          ring
        obtain ⟨_, hlo, hhi⟩ := quadratic_pos_branch_bounds hαF_pos
          hF.isSymm.minEigenvalue_le_maxEigenvalue h1_le_βF hω_pos hω_le hlam_eq_ω.ge hαNE_pos
          hγNE_mem.1 hγNE_mem.2 h1_le_βNE hquad0
        exact ⟨hlo, hhi⟩
      · have hray :
            IsUnit (Ftilde + lam • 1) ∧
              ∃ γ_F ∈ Set.Icc α_F β_F,
                (lam < -β_F → γ_F + lam < 0) ∧ (-α_F < lam → 0 < γ_F + lam) ∧
                z ⬝ᵥ ((Ftilde + lam • 1)⁻¹ *ᵥ z) = (γ_F + lam)⁻¹ * (z ⬝ᵥ z) := by
          rcases hbranch with hneg | hpos
          · obtain ⟨hu, γ_F, hγ_mem, hγ_neg, hdot⟩ :=
              rayleigh_inv_add_smul_one_of_neg hF.isSymm hneg hz0
            exact ⟨hu, γ_F, hγ_mem, fun _ ↦ hγ_neg, fun hpos' ↦ by linarith [hγ_mem.1, hγ_mem.2],
              hdot⟩
          · obtain ⟨hu, γ_F, hγ_mem, hγ_pos, hdot⟩ :=
              rayleigh_inv_add_smul_one_of_pos hF.isSymm hpos hz0
            exact ⟨hu, γ_F, hγ_mem, fun hneg' ↦ by linarith [hγ_mem.1, hγ_mem.2], fun _ ↦ hγ_pos,
              hdot⟩
        obtain ⟨hunit, γ_F, hγF_mem, hγ_neg, hγ_pos, hz_dot⟩ := hray
        have hdet : IsUnit (Ftilde + lam • 1).det := (isUnit_iff_isUnit_det _).mp hunit
        have hw₁_eq : w₁ = (Ftilde + lam • 1)⁻¹ *ᵥ z := by
          have h1 := congrArg ((Ftilde + lam • 1)⁻¹ *ᵥ ·) heq1
          rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec] at h1
        have heq2' : R *ᵥ ((Ftilde + lam • 1)⁻¹ *ᵥ z) + (δ • P⁻¹) *ᵥ w₂ = lam • w₂ := by
          rwa [← hw₁_eq]
        have hdot2 := congrArg (w₂ ⬝ᵥ ·) heq2'
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot2
        have hcross : w₂ ⬝ᵥ (R *ᵥ ((Ftilde + lam • 1)⁻¹ *ᵥ z)) =
            z ⬝ᵥ ((Ftilde + lam • 1)⁻¹ *ᵥ z) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
        rw [hcross, hz_dot] at hdot2
        have hdiv := congrArg (· / (w₂ ⬝ᵥ w₂)) hdot2
        have h_ω_mul : ω * (w₂ ⬝ᵥ w₂) = w₂ ⬝ᵥ ((δ • P⁻¹) *ᵥ w₂) :=
          div_mul_cancel₀ _ hw₂_pos.ne'
        have h_z_mul : (γ_NE - ω) * (w₂ ⬝ᵥ w₂) = z ⬝ᵥ z := by
          rw [← hratio, div_mul_cancel₀ _ hw₂_pos.ne']
        have hlam_eq : (γ_F + lam)⁻¹ * (γ_NE - ω) + ω = lam := by
          have hstep :
              ((γ_F + lam)⁻¹ * (z ⬝ᵥ z) + w₂ ⬝ᵥ ((δ • P⁻¹) *ᵥ w₂)) / (w₂ ⬝ᵥ w₂) =
                (lam * (w₂ ⬝ᵥ w₂)) / (w₂ ⬝ᵥ w₂) := hdiv
          rw [← h_z_mul, ← h_ω_mul, mul_div_cancel_right₀ _ hw₂_pos.ne'] at hstep
          have hstep' :
              (γ_F + lam)⁻¹ * ((γ_NE - ω) * (w₂ ⬝ᵥ w₂)) / (w₂ ⬝ᵥ w₂) +
                ω * (w₂ ⬝ᵥ w₂) / (w₂ ⬝ᵥ w₂) = lam := by
            simpa only [add_div] using hstep
          rwa [← mul_assoc, mul_div_cancel_right₀ _ hw₂_pos.ne',
            mul_div_cancel_right₀ _ hw₂_pos.ne'] at hstep'
        have hsum_ne : γ_F + lam ≠ 0 := by
          rcases hbranch with hneg | hpos
          · exact (hγ_neg hneg).ne
          · exact (hγ_pos hpos).ne'
        have hquad : lam ^ 2 + (γ_F - ω) * lam - (ω * (γ_F - 1) + γ_NE) = 0 := by
          have hmul := congrArg ((γ_F + lam) * ·) hlam_eq
          have hmul' : (γ_F + lam) * ((γ_F + lam)⁻¹ * (γ_NE - ω) + ω) =
              (γ_NE - ω) + (γ_F + lam) * ω := by
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hsum_ne, one_mul]
          rw [hmul'] at hmul
          linarith
        rcases hbranch with hneg | hpos
        · exact Or.inl ⟨quadratic_neg_branch_lower hγF_mem.2 hβF_pos hω_pos hγNE_mem.2 hβNE_nn
            hneg hquad, by linarith⟩
        · have hlam_ge_ω : ω ≤ lam := by
            have hprod : (lam - ω) * (γ_F + lam) = γ_NE - ω := by linarith
            nlinarith [hγ_pos hpos, hω_lt_γ hz0]
          obtain ⟨_, hlo, hhi⟩ := quadratic_pos_branch_bounds
            (lt_of_lt_of_le hαF_pos hγF_mem.1) hγF_mem.2 h1_le_βF hω_pos hω_le hlam_ge_ω
            hαNE_pos hγNE_mem.1 hγNE_mem.2 h1_le_βNE hquad
          exact Or.inr ⟨hlo, hhi⟩

private lemma spectrum_inv_mul_mem_of_eigenvalues_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P S : Matrix ι ι ℝ} (hP : P.PosDef) (hS : S.IsSymm) (I : Set ℝ)
    (hmem : ∀ i : ι, (isHermitian_iff_isSymm.mpr
      (hP.isSymm_invSqrt_mul_mul_invSqrt hS)).eigenvalues i ∈ I) :
    (∀ lam ∈ spectrum ℝ (P⁻¹ * S), lam ∈ I) ∧
      (∀ μ ∈ spectrum ℂ ((P⁻¹ * S).map Complex.ofReal), μ.im = 0 ∧ μ.re ∈ I) := by
  refine ⟨fun lam hlam ↦ ?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := exists_eigenvalue_of_mem_spectrum_inv_mul hP hS hlam
    exact hmem i
  · obtain ⟨i, rfl⟩ := exists_eigenvalue_of_mem_complex_spectrum_inv_mul hP hS hμ
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    exact hmem i

/-- **Spectral Analysis of the Block-Diagonal Saddle-Point Preconditioner**:
for `0 < n`, `0 < m`, positive semidefinite `Q`, constraint matrix `A`, permutations `Pc`, `Pr`,
drop counts `kc ≤ n`, `kr ≤ m`, diagonal approximation flags `diag1, diag2`, and regularization
parameters `0 < ρ`, `0 < δ`:
1. $0 < \alpha_F \le 1 \le \beta_F$ and $0 < \alpha_{NE} \le \beta_{NE}$ with $1 \le \beta_{NE}$,
2. $\alpha_{NE}, \beta_{NE}$ satisfy the normal-equations regime interval bounds (for all four
   `(kc, kr)` regimes),
3. every eigenvalue of `symmSaddlePrecond` ($P_{AS}^{-1/2} K P_{AS}^{-1/2}$), every element of
   `spectrum ℝ (P_{AS}⁻¹ * K)`, and every element of `spectrum ℂ ((P_{AS}⁻¹ * K).map ofReal)`
   (which is purely real) lies in $I_- \cup I_+$, where
   $I_- = [-\beta_F - \sqrt{\beta_{NE}}, -\alpha_F]$ and
   $I_+ = [\frac{1}{2}(-\beta_F + \sqrt{\beta_F^2 + 4\alpha_{NE}}),
   1 + \sqrt{\beta_{NE} - 1}]$. -/
theorem spectral_analysis_saddleBlockPrecond {n m kc kr : ℕ} (hn : 0 < n) (hm : 0 < m)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let hF := (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian
    let hM := (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let α_F := hF.isSymm.minEigenvalue
    let β_F := hF.isSymm.maxEigenvalue
    let α_NE := hM.isSymm.minEigenvalue
    let β_NE := hM.isSymm.maxEigenvalue
    let B := scaledConstraint Q A Pc Pr hkc diag1 diag2 ρ
    let upperRatio := normalSpectralUpperRatio Q A Pc Pr hkc hkr diag1 diag2 ρ δ
    let I_minus := Set.Icc (-β_F - Real.sqrt β_NE) (-α_F)
    let I_plus :=
      Set.Icc ((1 / 2 : ℝ) * (-β_F + Real.sqrt (β_F ^ 2 + 4 * α_NE))) (1 + Real.sqrt (β_NE - 1))
    let hSym := isHermitian_iff_isSymm.mpr
      (isSymm_symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)
    (0 < α_F ∧ α_F ≤ 1 ∧ 1 ≤ β_F ∧ 0 < α_NE ∧ α_NE ≤ β_NE ∧ 1 ≤ β_NE) ∧
      ((0 < kc → 0 < kr →
          α_NE ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) (2 + upperRatio) ∧
          β_NE ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) (2 + upperRatio)) ∧
        (0 < kc → kr = 0 →
          α_NE ∈ Set.Icc 1 (1 + upperRatio) ∧ β_NE ∈ Set.Icc 1 (1 + upperRatio)) ∧
        (kc = 0 → 0 < kr →
          α_NE ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2 ∧
          β_NE ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2) ∧
        (kc = 0 → kr = 0 → α_NE = 1 ∧ β_NE = 1)) ∧
      (∀ i : Fin n ⊕ Fin m, hSym.eigenvalues i ∈ I_minus ∪ I_plus) ∧
      (∀ lam ∈ spectrum ℝ
          ((saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ * saddleMatrix Q A ρ δ),
        lam ∈ I_minus ∪ I_plus) ∧
      (∀ μ ∈ spectrum ℂ
          (((saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
            saddleMatrix Q A ρ δ).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ I_minus ∪ I_plus) := by
  intro hF hM α_F β_F α_NE β_NE B upperRatio I_minus I_plus hSym
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hαF_pos : 0 < α_F :=
    (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isSymm_minEigenvalue_pos
  have ⟨hαF_le1, h1_le_βF⟩ :=
    minEigenvalue_symmRegHessian_le_one_le_maxEigenvalue hn hQ Pc hkc diag1 diag2 hρ
  have hαNE_pos : 0 < α_NE :=
    (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isSymm_minEigenvalue_pos
  have h1_le_βNE : 1 ≤ β_NE :=
    one_le_maxEigenvalue_symmNormalPrecondOrig hm hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ
  have hM_eig_mem : ∀ x : ℝ, (∃ i : Fin m, x = hM.eigenvalues i) →
      (0 < kc → 0 < kr →
        x ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) (2 + upperRatio)) ∧
      (0 < kc → kr = 0 → x ∈ Set.Icc 1 (1 + upperRatio)) ∧
      (kc = 0 → 0 < kr →
        x ∈ Set.Icc (δ / (δ + (toEuclideanLin B).singularValues 0 ^ 2)) 2) ∧
      (kc = 0 → kr = 0 → x = 1) := by
    rintro x ⟨i, rfl⟩
    have heq := congrFun
      (eigenvalues_symmNormalPrecondOrig_eq hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ) i
    have hb := symmNormalPrecond_eig_bounds hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ i
    exact ⟨fun h1 h2 ↦ heq ▸ hb.1 h1 h2, fun h1 h2 ↦ heq ▸ hb.2.1 h1 h2,
      fun h1 h2 ↦ heq ▸ hb.2.2.1 h1 h2, fun h1 h2 ↦ heq.trans (hb.2.2.2 h1 h2)⟩
  have hidx : ∀ {v : Fin m → ℝ} {μ : ℝ}, v ⬝ᵥ v = 1 →
      symmNormalPrecondOrig Q A Pc Pr hkc hkr diag1 diag2 ρ hδ *ᵥ v = μ • v →
      ∃ i : Fin m, μ = hM.eigenvalues i := by
    intro v μ hv1 heig
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hspec := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, heig⟩
    rw [hM.spectrum_real_eq_range_eigenvalues] at hspec
    obtain ⟨i, hi⟩ := hspec
    exact ⟨i, hi.symm⟩
  obtain ⟨v₁, hv₁, heig₁⟩ := hM.isSymm.exists_unit_eigenvector_minEigenvalue
  obtain ⟨v₂, hv₂, heig₂⟩ := hM.isSymm.exists_unit_eigenvector_maxEigenvalue
  have hα_b := hM_eig_mem α_NE (hidx hv₁ heig₁)
  have hβ_b := hM_eig_mem β_NE (hidx hv₂ heig₂)
  have heig_mem : ∀ i : Fin n ⊕ Fin m, hSym.eigenvalues i ∈ I_minus ∪ I_plus := by
    intro i
    let v : Fin n ⊕ Fin m → ℝ := ⇑(hSym.eigenvectorBasis i)
    have hv0 : v ≠ 0 := fun h0 ↦
      hSym.eigenvectorBasis.orthonormal.ne_zero i
        (WithLp.ofLp_injective 2 (by simpa [v] using h0))
    exact symmSaddlePrecond_eigenvalue_mem_union hn hm hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ hv0
      (hSym.mulVec_eigenvectorBasis i)
  have hspec := spectrum_inv_mul_mem_of_eigenvalues_mem
    (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)
    (isSymm_saddleMatrix hQ.isHermitian.isSymm A ρ δ) (I_minus ∪ I_plus) heig_mem
  exact ⟨⟨hαF_pos, hαF_le1, h1_le_βF, hαNE_pos, hM.isSymm.minEigenvalue_le_maxEigenvalue,
      h1_le_βNE⟩,
    ⟨fun h1 h2 ↦ ⟨hα_b.1 h1 h2, hβ_b.1 h1 h2⟩, fun h1 h2 ↦ ⟨hα_b.2.1 h1 h2, hβ_b.2.1 h1 h2⟩,
      fun h1 h2 ↦ ⟨hα_b.2.2.1 h1 h2, hβ_b.2.2.1 h1 h2⟩,
      fun h1 h2 ↦ ⟨hα_b.2.2.2 h1 h2, hβ_b.2.2.2 h1 h2⟩⟩,
    heig_mem, hspec.1, hspec.2⟩

/-- Spectral enclosure for $P_{AS}^{-1} K$ in the unconstrained edge case `m = 0` (`hn : 0 < n`,
`hm : m = 0`): every eigenvalue of $P_{AS}^{-1} K$ lies in $[-\beta_F, -\alpha_F] \subseteq I_-$.
-/
theorem spectral_analysis_saddleBlockPrecond_m_zero {n m kc kr : ℕ} (hn : 0 < n) (hm : m = 0)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (Pc : Equiv.Perm (Fin n)) (Pr : Equiv.Perm (Fin m)) (hkc : kc ≤ n) (hkr : kr ≤ m)
    (diag1 diag2 : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    let hF := (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isHermitian
    let hM := (posDef_symmNormalPrecondOrig hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ).isHermitian
    let α_F := hF.isSymm.minEigenvalue
    let β_F := hF.isSymm.maxEigenvalue
    let β_NE := hM.isSymm.maxEigenvalue
    let I_minus := Set.Icc (-β_F - Real.sqrt β_NE) (-α_F)
    let hSym := isHermitian_iff_isSymm.mpr
      (isSymm_symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)
    (0 < α_F ∧ α_F ≤ 1 ∧ 1 ≤ β_F) ∧
      Set.Icc (-β_F) (-α_F) ⊆ I_minus ∧
      (∀ i : Fin n ⊕ Fin m, hSym.eigenvalues i ∈ Set.Icc (-β_F) (-α_F)) ∧
      (∀ lam ∈ spectrum ℝ
          ((saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ * saddleMatrix Q A ρ δ),
        lam ∈ Set.Icc (-β_F) (-α_F)) ∧
      (∀ μ ∈ spectrum ℂ
          (((saddleBlockPrecond Q A Pc Pr hkc hkr diag1 diag2 ρ δ)⁻¹ *
            saddleMatrix Q A ρ δ).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Icc (-β_F) (-α_F)) := by
  intro hF hM α_F β_F β_NE I_minus hSym
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : IsEmpty (Fin m) := hm ▸ inferInstance
  have hαF_pos : 0 < α_F :=
    (posDef_symmRegHessian hQ Pc hkc diag1 diag2 hρ).isSymm_minEigenvalue_pos
  have ⟨hαF_le1, h1_le_βF⟩ :=
    minEigenvalue_symmRegHessian_le_one_le_maxEigenvalue hn hQ Pc hkc diag1 diag2 hρ
  have hsub : Set.Icc (-β_F) (-α_F) ⊆ I_minus := fun x hx ↦
    ⟨by linarith [hx.1, Real.sqrt_nonneg β_NE], hx.2⟩
  have heig_mem : ∀ i : Fin n ⊕ Fin m, hSym.eigenvalues i ∈ Set.Icc (-β_F) (-α_F) := by
    intro i
    let w : Fin n ⊕ Fin m → ℝ := ⇑(hSym.eigenvectorBasis i)
    have hw0 : w ≠ 0 := fun h0 ↦
      hSym.eigenvectorBasis.orthonormal.ne_zero i
        (WithLp.ofLp_injective 2 (by simpa [w] using h0))
    let w₁ : Fin n → ℝ := w ∘ Sum.inl
    let w₂ : Fin m → ℝ := w ∘ Sum.inr
    have hw₂0 : w₂ = 0 := Subsingleton.elim _ _
    have hw₁0 : w₁ ≠ 0 := fun h1 ↦ hw0 (by
      ext (a | b)
      · exact congrFun h1 a
      · exact IsEmpty.elim' inferInstance b)
    let lam : ℝ := hSym.eigenvalues i
    have heig : symmSaddlePrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ *ᵥ w = lam • w :=
      hSym.mulVec_eigenvectorBasis i
    have hw_eq : w = Sum.elim w₁ w₂ := by ext (a | b) <;> rfl
    rw [symmSaddlePrecond_eq_fromBlocks, hw_eq, hw₂0, fromBlocks_mulVec] at heig
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero] at heig
    have hF_eig : symmRegHessian hQ Pc hkc diag1 diag2 hρ *ᵥ w₁ = (-lam) • w₁ := by
      have h1 := congrFun (congrArg (· ∘ Sum.inl) heig)
      ext a
      have ha := h1 a
      simp only [Function.comp_apply, Sum.elim_inl, neg_mulVec, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul] at ha ⊢
      linarith
    have hmem := hF.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw₁0 hF_eig
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hspec := spectrum_inv_mul_mem_of_eigenvalues_mem
    (posDef_saddleBlockPrecond hQ A Pc Pr hkc hkr diag1 diag2 hρ hδ)
    (isSymm_saddleMatrix hQ.isHermitian.isSymm A ρ δ) (Set.Icc (-β_F) (-α_F)) heig_mem
  exact ⟨⟨hαF_pos, hαF_le1, h1_le_βF⟩, hsub, heig_mem, hspec.1, hspec.2⟩

end Papers.arxiv_2107_06822

