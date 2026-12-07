module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.LinearAlgebra.Matrix.SylvesterRank
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.MimoKYP
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Passivity-Preserving Model Reduction via Spectral Factorization

This module formalizes Section 3 of Tobias Breiten and Benjamin Unger, *Passivity preserving model
reduction via spectral factorization* (`arXiv:2103.13194v3`): Algorithm 4, Remarks 1–4, the main
passivity-preservation theorem, Example 3.3, the Sylvester rank post-processing remark, and the
repaired dual Popov factorization of Remark 3.5.

## Main declarations

* Algorithm 4 constructions: `alg4D`, `alg4X`, `alg4C`, Lyapunov equation
  `alg4X_lyapunov`, uniqueness `eq_alg4X_of_lyapunov`, symmetry/definiteness
  `alg4X_posSemidef`, `alg4X_posDef`, and spectral-factor identity `alg4_isSpectralFactor`.
* Remark 1 (feedthrough invariance and arbitrary skew-symmetric part):
  `alg4D_eq_of_symm_eq`, `isSpectralFactor_of_skew_change`.
* Remark 2 (unique symmetric positive definite Lyapunov solution): `remark2_lyapunov_unique_posDef`.
* Remark 3 (repaired coordinate transformation to `Q = I` port-Hamiltonian form):
  `transferFun_conj_state`, `kypMatrix_conj_one`, `remark3_phRepresentation_of_cholesky`.
* Remark 4 (Petrov–Galerkin correction term, Wilson Sylvester equation, norm bound, and
  `A`-invariant subspace specialization): `alg4C_petrovGalerkin`,
  `wilson_correction_sylvester`, `exists_wilson_error_bound_frobenius`,
  `exists_wilson_error_bound_l2Op`, `wilson_eq_of_invariant_range`.
* Theorem (passivity, KYP, and port-Hamiltonian preservation of Algorithm 4):
  `alg4_isPassive`, `alg4_isPortHamiltonian`, `theorem_alg4_preserves_passivity`.
* Example 3.3 (non-minimality of the Algorithm 4 ROM): `exNoMinA`, `exNoMinB`, `exNoMinL`,
  `exNoMinM`, `exNoMin_isHurwitzStable`, `exNoMin_isMinimal`, `exNoMin_alg4X_eq_one`,
  `exNoMin_alg4C_eq_transpose`, `exNoMin_not_isObservable`, `exNoMin_not_isMinimal`.
* Remark 3.4 (Sylvester rank inequality for minimal post-processing):
  `isMinimal_of_markov_match_and_rank`.
* Remark 3.5 (dual KYP matrix and repaired dual Popov factorization):
  `dualKypMatrix_eq_kypMatrix`, `dual_popovFun_eq_dualKyp_quad`.

## Source correspondence

Corresponds to `BreU21.tex` (`arXiv:2103.13194v3`), Section 3:
* `\label{alg:MORspectralFactor}`, `\label{eqn:LyapunovSpectralFactorROM}`:
  `alg4D`, `alg4X`, `alg4C`, `alg4X_lyapunov`, `alg4_isSpectralFactor`.
* Remarks 1–4 (incl. `\label{eqn:correctionTerm}`):
  `alg4D_eq_of_symm_eq`, `isSpectralFactor_of_skew_change`, `remark2_lyapunov_unique_posDef`,
  `remark3_phRepresentation_of_cholesky`, `alg4C_petrovGalerkin`, `wilson_correction_sylvester`,
  `exists_wilson_error_bound_frobenius`, `exists_wilson_error_bound_l2Op`,
  `wilson_eq_of_invariant_range`.
* Main Algorithm 4 Theorem (`BreU21.tex`, lines 698–726): `theorem_alg4_preserves_passivity`.
* `\label{ex:no_minimality}`: `exNoMin_isMinimal`, `exNoMin_alg4X_eq_one`, `exNoMin_not_isMinimal`.
* Minimal post-processing remark (`BreU21.tex`, lines 749–755):
  `isMinimal_of_markov_match_and_rank`.
* Dual system `\label{eqn:dualFOM}` (`BreU21.tex`, lines 758–785):
  `dualKypMatrix_eq_kypMatrix`, `dual_popovFun_eq_dualKyp_quad`.

## Formalization Notes

* Remark 3 (`BreU21.tex`, line 667) writes `Ã_T = T⁻¹ Ã Tᵀ`, `B̃_T = T⁻¹ B̃`, `C̃_T = C̃ Tᵀ` for
  `X̃ = Tᵀ T`; the valid similarity transformation is `Ã_T = T Ã T⁻¹`, `B̃_T = T B̃`,
  `C̃_T = C̃ T⁻¹`, formalized in `remark3_phRepresentation_of_cholesky`.
* Remark 3.5 (`BreU21.tex`, lines 776–782) places `(s I_n + Aᵀ)⁻¹ (-C)ᵀ` on both sides of
  `W_d(X_d)`; the left factor must be evaluated at `-s`, i.e. `(-s I_n + Aᵀ)⁻¹ (-C)ᵀ`,
  formalized in `dual_popovFun_eq_dualKyp_quad`.
-/

open Complex Filter Matrix MeasureTheory Set Topology
open scoped Matrix ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 1. Algorithm 4 Definitions and Lyapunov Properties -/

section Algorithm4

variable {r m k : Type*}

/-- Step 4 of Algorithm 4: reduced feedthrough matrix `D̃ = (1/2) M̃ᵀ M̃ + skew(D)`. -/
def alg4D [Fintype k] (D : Matrix m m ℝ) (Mtilde : Matrix k m ℝ) : Matrix m m ℝ :=
  (1 / 2 : ℝ) • (Mtildeᵀ * Mtilde) + skewPart D

theorem alg4D_def [Fintype k] (D : Matrix m m ℝ) (Mtilde : Matrix k m ℝ) :
    alg4D D Mtilde = (1 / 2 : ℝ) • (Mtildeᵀ * Mtilde) + skewPart D := by rfl

@[simp]
theorem alg4D_apply [Fintype k] (D : Matrix m m ℝ) (Mtilde : Matrix k m ℝ) (i j : m) :
    alg4D D Mtilde i j = (1 / 2 : ℝ) * (Mtildeᵀ * Mtilde) i j + skewPart D i j := by rfl

/-- Step 5 of Algorithm 4: solution `X̃` to the reduced Lyapunov equation
`Ãᵀ X̃ + X̃ Ã + L̃ᵀ L̃ = 0`, defined canonically via the infinite-horizon controllability
Gramian of `(Ãᵀ, L̃ᵀ)`. -/
def alg4X [Fintype r] [DecidableEq r] [Fintype k]
    (Atilde : Matrix r r ℝ) (Ltilde : Matrix k r ℝ) : Matrix r r ℝ :=
  Matrix.infiniteControllabilityGramian Atildeᵀ Ltildeᵀ

theorem alg4X_def [Fintype r] [DecidableEq r] [Fintype k]
    (Atilde : Matrix r r ℝ) (Ltilde : Matrix k r ℝ) :
    alg4X Atilde Ltilde = Matrix.infiniteControllabilityGramian Atildeᵀ Ltildeᵀ := by rfl

/-- Step 6 of Algorithm 4: reduced output matrix `C̃ = B̃ᵀ X̃ + M̃ᵀ L̃`. -/
def alg4C [Fintype r] [Fintype k] (Btilde : Matrix r m ℝ) (Xtilde : Matrix r r ℝ)
    (Mtilde : Matrix k m ℝ) (Ltilde : Matrix k r ℝ) : Matrix m r ℝ :=
  Btildeᵀ * Xtilde + Mtildeᵀ * Ltilde

theorem alg4C_def [Fintype r] [Fintype k] (Btilde : Matrix r m ℝ) (Xtilde : Matrix r r ℝ)
    (Mtilde : Matrix k m ℝ) (Ltilde : Matrix k r ℝ) :
    alg4C Btilde Xtilde Mtilde Ltilde = Btildeᵀ * Xtilde + Mtildeᵀ * Ltilde := by rfl

@[simp]
theorem alg4C_apply [Fintype r] [Fintype k] (Btilde : Matrix r m ℝ) (Xtilde : Matrix r r ℝ)
    (Mtilde : Matrix k m ℝ) (Ltilde : Matrix k r ℝ) (i : m) (j : r) :
    alg4C Btilde Xtilde Mtilde Ltilde i j = (Btildeᵀ * Xtilde + Mtildeᵀ * Ltilde) i j := by rfl

/-- Symmetry of `alg4D + (alg4D)ᵀ = M̃ᵀ M̃`. -/
theorem alg4D_add_transpose [Fintype k] (D : Matrix m m ℝ) (Mtilde : Matrix k m ℝ) :
    alg4D D Mtilde + (alg4D D Mtilde)ᵀ = Mtildeᵀ * Mtilde := by
  rw [alg4D_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, transpose_skewPart]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- `alg4X` is always symmetric. -/
theorem alg4X_isSymm [Fintype r] [DecidableEq r] [Fintype k]
    (Atilde : Matrix r r ℝ) (Ltilde : Matrix k r ℝ) :
    (alg4X Atilde Ltilde).IsSymm := by
  rw [alg4X_def]
  exact Matrix.isSymm_infiniteControllabilityGramian Atildeᵀ Ltildeᵀ

/-- `alg4X` is always symmetric positive semidefinite. -/
theorem alg4X_posSemidef [Fintype r] [DecidableEq r] [Fintype k]
    (Atilde : Matrix r r ℝ) (Ltilde : Matrix k r ℝ) :
    (alg4X Atilde Ltilde).PosSemidef := by
  rw [alg4X_def]
  exact Matrix.posSemidef_infiniteControllabilityGramian Atildeᵀ Ltildeᵀ

/-- When `Ã` is Hurwitz stable, `X̃ = alg4X Ã L̃` satisfies the Lyapunov equation (3.3):
`Ãᵀ X̃ + X̃ Ã + L̃ᵀ L̃ = 0`. -/
theorem alg4X_lyapunov [Fintype r] [DecidableEq r] [Fintype k]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Ltilde : Matrix k r ℝ) :
    Atildeᵀ * alg4X Atilde Ltilde + alg4X Atilde Ltilde * Atilde + Ltildeᵀ * Ltilde = 0 := by
  have h := hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Ltildeᵀ
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at h
  rw [alg4X_def, h, neg_add_cancel]

/-- Negated form `-Ãᵀ X̃ - X̃ Ã = L̃ᵀ L̃` of the Lyapunov equation (3.3). -/
theorem alg4X_lyapunov_neg [Fintype r] [DecidableEq r] [Fintype k]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Ltilde : Matrix k r ℝ) :
    -Atildeᵀ * alg4X Atilde Ltilde - alg4X Atilde Ltilde * Atilde = Ltildeᵀ * Ltilde := by
  have h := alg4X_lyapunov hA Ltilde
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.sub_apply, Matrix.neg_mul,
    Matrix.neg_apply] at hij ⊢
  linarith

/-- Uniqueness of the solution to the Lyapunov equation (3.3) for Hurwitz-stable `Ã`. -/
theorem eq_alg4X_of_lyapunov [Fintype r] [DecidableEq r] [Fintype k]
    {Atilde X : Matrix r r ℝ} {Ltilde : Matrix k r ℝ} (hA : Atilde.IsHurwitzStable)
    (hX : Atildeᵀ * X + X * Atilde + Ltildeᵀ * Ltilde = 0) :
    X = alg4X Atilde Ltilde := by
  rw [alg4X_def]
  apply hA.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left hX

/-- When `Ã` is Hurwitz stable and `(Ã, L̃)` is observable, `alg4X Ã L̃` is positive definite. -/
theorem alg4X_posDef [Fintype r] [DecidableEq r] [Fintype k]
    {Atilde : Matrix r r ℝ} {Ltilde : Matrix k r ℝ}
    (hA : Atilde.IsHurwitzStable) (hobs : Atilde.IsObservable Ltilde) :
    (alg4X Atilde Ltilde).PosDef := by
  rw [alg4X_def]
  have hctrl : Atildeᵀ.IsControllable Ltildeᵀ :=
    Matrix.isObservable_iff_isControllable_transpose_field.mp hobs
  exact hA.transpose.posDef_infiniteControllabilityGramian hctrl

/-- The reduced-order model produced by Algorithm 4 has `(Ã, B̃, L̃, M̃)` as a spectral factor
with KYP solution `X̃ = alg4X Ã L̃`. -/
theorem alg4_isSpectralFactor [Fintype r] [DecidableEq r] [Fintype k]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Btilde : Matrix r m ℝ)
    (D : Matrix m m ℝ) (Ltilde : Matrix k r ℝ) (Mtilde : Matrix k m ℝ) :
    IsSpectralFactor Atilde Btilde (alg4C Btilde (alg4X Atilde Ltilde) Mtilde Ltilde)
      (alg4D D Mtilde) (alg4X Atilde Ltilde) Ltilde Mtilde := by
  rw [isSpectralFactor_iff]
  refine ⟨alg4X_posSemidef Atilde Ltilde, ?_⟩
  rw [kypMatrix_def]
  have h11 : -Atildeᵀ * alg4X Atilde Ltilde - alg4X Atilde Ltilde * Atilde = Ltildeᵀ * Ltilde :=
    alg4X_lyapunov_neg hA Ltilde
  have h21 : alg4C Btilde (alg4X Atilde Ltilde) Mtilde Ltilde -
      Btildeᵀ * alg4X Atilde Ltilde = Mtildeᵀ * Ltilde := by
    rw [alg4C_def, add_sub_cancel_left]
  have h12 : (alg4C Btilde (alg4X Atilde Ltilde) Mtilde Ltilde)ᵀ -
      alg4X Atilde Ltilde * Btilde = Ltildeᵀ * Mtilde := by
    rw [alg4C_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, (alg4X_isSymm Atilde Ltilde).eq,
      add_sub_cancel_left]
  have h22 : alg4D D Mtilde + (alg4D D Mtilde)ᵀ = Mtildeᵀ * Mtilde :=
    alg4D_add_transpose D Mtilde
  rw [h11, h12, h21, h22]

/-- The KYP block matrix `W̃(X̃)` of the Algorithm 4 ROM is symmetric positive semidefinite. -/
theorem alg4_kypMatrix_posSemidef [Fintype r] [DecidableEq r] [Fintype k] [Finite m]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Btilde : Matrix r m ℝ)
    (D : Matrix m m ℝ) (Ltilde : Matrix k r ℝ) (Mtilde : Matrix k m ℝ) :
    (kypMatrix Atilde Btilde (alg4C Btilde (alg4X Atilde Ltilde) Mtilde Ltilde)
      (alg4D D Mtilde) (alg4X Atilde Ltilde)).PosSemidef := by
  cases nonempty_fintype m
  have hsf := (isSpectralFactor_iff.mp (alg4_isSpectralFactor hA Btilde D Ltilde Mtilde)).2
  rw [hsf]
  have hfac : Matrix.fromBlocks (Ltildeᵀ * Ltilde) (Ltildeᵀ * Mtilde)
      (Mtildeᵀ * Ltilde) (Mtildeᵀ * Mtilde) =
      (Matrix.fromCols Ltilde Mtilde)ᴴ * Matrix.fromCols Ltilde Mtilde := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      Matrix.fromRows_mul_fromCols]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end Algorithm4

/-! ### 2. Remarks 1 and 2: Feedthrough Invariance and Unique Positive Definite `X̃` -/

section Remarks1And2

variable {r m k : Type*}

/-- **Remark 1 (part 1)**: When `M̃ = M` and `D + Dᵀ = Mᵀ M`, Algorithm 4 recovers `D̃ = D`. -/
theorem alg4D_eq_of_symm_eq [Fintype k] {D : Matrix m m ℝ} {Mtilde : Matrix k m ℝ}
    (hD : D + Dᵀ = Mtildeᵀ * Mtilde) :
    alg4D D Mtilde = D := by
  rw [alg4D_def, ← hD, ← symPart_def, symPart_add_skewPart]

/-- **Remark 1 (part 2)**: Replacing the skew-symmetric part of `D̃` by any skew-symmetric matrix
`N` (`Nᵀ = -N`) preserves the spectral factorization and hence passivity. -/
theorem isSpectralFactor_of_skew_change [Fintype r] [DecidableEq r] [Fintype k] [Fintype m]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Btilde : Matrix r m ℝ)
    (Ltilde : Matrix k r ℝ) (Mtilde : Matrix k m ℝ)
    {N : Matrix m m ℝ} (hN : Nᵀ = -N) :
    let Xtilde := alg4X Atilde Ltilde
    let Ctilde := alg4C Btilde Xtilde Mtilde Ltilde
    let Dtilde' := (1 / 2 : ℝ) • (Mtildeᵀ * Mtilde) + N
    IsSpectralFactor Atilde Btilde Ctilde Dtilde' Xtilde Ltilde Mtilde ∧
      IsPassive Atilde Btilde Ctilde Dtilde' := by
  intro Xtilde Ctilde Dtilde'
  have hD' : Dtilde' + Dtilde'ᵀ = Mtildeᵀ * Mtilde := by
    dsimp only [Dtilde']
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hN]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hsf_base := alg4_isSpectralFactor hA Btilde (0 : Matrix m m ℝ) Ltilde Mtilde
  have hkyp_eq : kypMatrix Atilde Btilde Ctilde Dtilde' Xtilde =
      kypMatrix Atilde Btilde Ctilde (alg4D (0 : Matrix m m ℝ) Mtilde) Xtilde := by
    rw [kypMatrix_def, kypMatrix_def, hD', alg4D_add_transpose]
  have hsf : IsSpectralFactor Atilde Btilde Ctilde Dtilde' Xtilde Ltilde Mtilde := by
    rw [isSpectralFactor_iff] at hsf_base ⊢
    exact ⟨hsf_base.1, hkyp_eq.trans hsf_base.2⟩
  refine ⟨hsf, ?_⟩
  have hkyp_psd : (kypMatrix Atilde Btilde Ctilde Dtilde' Xtilde).PosSemidef := by
    rw [hkyp_eq]
    exact alg4_kypMatrix_posSemidef hA Btilde 0 Ltilde Mtilde
  rw [isPassive_iff]
  refine ⟨fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (Xtilde *ᵥ x)), fun x ↦ ?_, fun x u y htraj t₀ t₁ ht ↦ ?_⟩
  · have hnn := (alg4X_posSemidef Atilde Ltilde).dotProduct_mulVec_nonneg x
    rw [star_trivial] at hnn
    positivity
  · exact kyp_dissipation_inequality (alg4X_isSymm Atilde Ltilde) hkyp_psd htraj ht

/-- **Remark 2**: Under Hurwitz stability of `Ã` and observability of `(Ã, L̃)`, the Lyapunov
equation `Ãᵀ X + X Ã + L̃ᵀ L̃ = 0` has a unique solution `X̃`, which is symmetric positive
definite. -/
theorem remark2_lyapunov_unique_posDef [Fintype r] [DecidableEq r] [Fintype k]
    {Atilde : Matrix r r ℝ} {Ltilde : Matrix k r ℝ}
    (hA : Atilde.IsHurwitzStable) (hobs : Atilde.IsObservable Ltilde) :
    (∃! X : Matrix r r ℝ, Atildeᵀ * X + X * Atilde + Ltildeᵀ * Ltilde = 0) ∧
      (alg4X Atilde Ltilde).IsSymm ∧ (alg4X Atilde Ltilde).PosDef :=
  ⟨⟨alg4X Atilde Ltilde, alg4X_lyapunov hA Ltilde, fun _ hX ↦ eq_alg4X_of_lyapunov hA hX⟩,
    alg4X_isSymm Atilde Ltilde, alg4X_posDef hA hobs⟩

end Remarks1And2

/-! ### 3. Remark 3: Repaired State-Space Transformation to `Q = I` Port-Hamiltonian Form -/

section Remark3

variable {r m : Type*}

private lemma map_ofReal_mul {p q l : Type*} [Fintype q]
    (P : Matrix p q ℝ) (Q : Matrix q l ℝ) :
    (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- Similarity invariance of the transfer function under `x_T = T x`:
`(T A T⁻¹, T B, C T⁻¹, D)` has the same transfer function as `(A, B, C, D)` whenever `T` is
invertible and `s • 1 - A_c` is invertible. -/
theorem transferFun_conj_state [Fintype r] [DecidableEq r]
    (A : Matrix r r ℝ) (B : Matrix r m ℝ) (C : Matrix m r ℝ) (D : Matrix m m ℝ)
    {T : Matrix r r ℝ} (hT : IsUnit T) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix r r ℂ) - A.map Complex.ofReal)) :
    transferFun (T * A * T⁻¹) (T * B) (C * T⁻¹) D s = transferFun A B C D s := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTdet
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hTcTic : T.map Complex.ofReal * T⁻¹.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hTTinv]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hTicTc : T⁻¹.map Complex.ofReal * T.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hTinvT]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  set Tc : Matrix r r ℂ := T.map Complex.ofReal
  set Tic : Matrix r r ℂ := T⁻¹.map Complex.ofReal
  set Ac : Matrix r r ℂ := A.map Complex.ofReal
  set Bc : Matrix r m ℂ := B.map Complex.ofReal
  set Cc : Matrix m r ℂ := C.map Complex.ofReal
  set M : Matrix r r ℂ := s • (1 : Matrix r r ℂ) - Ac
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hs
  have hconj : s • (1 : Matrix r r ℂ) - (T * A * T⁻¹).map Complex.ofReal = Tc * M * Tic := by
    rw [map_ofReal_mul (T * A) T⁻¹, map_ofReal_mul T A]
    calc s • (1 : Matrix r r ℂ) - Tc * Ac * Tic
        = s • (Tc * Tic) - Tc * Ac * Tic := by rw [hTcTic]
      _ = Tc * (s • (1 : Matrix r r ℂ)) * Tic - Tc * Ac * Tic := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = Tc * M * Tic := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hinv : (Tc * M * Tic)⁻¹ = Tc * M⁻¹ * Tic := by
    refine Matrix.inv_eq_right_inv ?_
    calc (Tc * M * Tic) * (Tc * M⁻¹ * Tic)
        = Tc * M * (Tic * Tc) * M⁻¹ * Tic := by simp only [Matrix.mul_assoc]
      _ = Tc * (M * M⁻¹) * Tic := by rw [hTicTc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Tc * Tic := by rw [Matrix.mul_nonsing_inv M hMdet, Matrix.mul_one]
      _ = 1 := hTcTic
  rw [transferFun_eq, transferFun_eq, hconj, hinv, map_ofReal_mul C T⁻¹, map_ofReal_mul T B]
  congr 1
  calc Cc * Tic * (Tc * M⁻¹ * Tic) * (Tc * Bc)
      = Cc * (Tic * Tc) * M⁻¹ * (Tic * Tc) * Bc := by simp only [Matrix.mul_assoc]
    _ = Cc * M⁻¹ * Bc := by rw [hTicTc, Matrix.mul_one, Matrix.mul_one]

/-- Block congruence for the KYP matrix under `X = Tᵀ T` and the repaired similarity
transformation `A_T = T A T⁻¹`, `B_T = T B`, `C_T = C T⁻¹`, `D_T = D`:
`W_T(I) = diag(T⁻ᵀ, I) * W(X) * diag(T⁻¹, I)`. -/
theorem kypMatrix_conj_one [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    (A : Matrix r r ℝ) (B : Matrix r m ℝ) (C : Matrix m r ℝ) (D : Matrix m m ℝ)
    {T : Matrix r r ℝ} (hT : IsUnit T) :
    kypMatrix (T * A * T⁻¹) (T * B) (C * T⁻¹) D (1 : Matrix r r ℝ) =
      (Matrix.fromBlocks T⁻¹ (0 : Matrix r m ℝ) (0 : Matrix m r ℝ) (1 : Matrix m m ℝ))ᵀ *
        kypMatrix A B C D (Tᵀ * T) *
        Matrix.fromBlocks T⁻¹ (0 : Matrix r m ℝ) (0 : Matrix m r ℝ) (1 : Matrix m m ℝ) := by
  have hTdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hTdet
  have hTinvT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hTdet
  have hTtTinvt : T⁻¹ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, hTTinv, Matrix.transpose_one]
  rw [kypMatrix_def, kypMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_zero, Matrix.transpose_one, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
      congr 1
      calc T⁻¹ᵀ * (Aᵀ * Tᵀ)
          = T⁻¹ᵀ * Aᵀ * Tᵀ * 1 := by simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = T⁻¹ᵀ * Aᵀ * Tᵀ * (T * T⁻¹) := by rw [hTTinv]
        _ = T⁻¹ᵀ * (Aᵀ * (Tᵀ * T)) * T⁻¹ := by simp only [Matrix.mul_assoc]
    · calc T * A * T⁻¹
          = 1 * T * A * T⁻¹ := by rw [Matrix.one_mul]
        _ = (T⁻¹ᵀ * Tᵀ) * T * A * T⁻¹ := by rw [hTtTinvt]
        _ = T⁻¹ᵀ * (Tᵀ * T * A) * T⁻¹ := by simp only [Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.mul_sub]
    congr 1
    calc T * B = 1 * (T * B) := (Matrix.one_mul _).symm
      _ = (T⁻¹ᵀ * Tᵀ) * (T * B) := by rw [hTtTinvt]
      _ = T⁻¹ᵀ * (Tᵀ * T * B) := by simp only [Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.sub_mul]
    congr 1
    calc Bᵀ * Tᵀ = Bᵀ * Tᵀ * 1 := (Matrix.mul_one _).symm
      _ = Bᵀ * Tᵀ * (T * T⁻¹) := by rw [hTTinv]
      _ = Bᵀ * (Tᵀ * T) * T⁻¹ := by simp only [Matrix.mul_assoc]

/-- General construction of a port-Hamiltonian representation from a positive definite solution
`X` of the KYP inequality (Remark 2.3 / Remark 3):
`Q = X`, `J = (1/2) (A X⁻¹ - X⁻¹ Aᵀ)`, `R = -(1/2) (A X⁻¹ + X⁻¹ Aᵀ)`,
`G = (1/2) (X⁻¹ Cᵀ + B)`, `P = (1/2) (X⁻¹ Cᵀ - B)`, `S = sym(D)`, `N = skew(D)`. -/
theorem isPHRepresentation_of_posDef_kypMatrix [Fintype r] [DecidableEq r] [Finite m]
    {A : Matrix r r ℝ} {B : Matrix r m ℝ} {C : Matrix m r ℝ} {D : Matrix m m ℝ}
    {X : Matrix r r ℝ} (hX : X.PosDef) (hkyp : (kypMatrix A B C D X).PosSemidef) :
    IsPHRepresentation A B C D
      ((1 / 2 : ℝ) • (A * X⁻¹ - X⁻¹ * Aᵀ))
      (-((1 / 2 : ℝ) • (A * X⁻¹ + X⁻¹ * Aᵀ)))
      X
      ((1 / 2 : ℝ) • (X⁻¹ * Cᵀ + B))
      ((1 / 2 : ℝ) • (X⁻¹ * Cᵀ - B))
      (symPart D)
      (skewPart D) := by
  classical
  cases nonempty_fintype m
  have hXdet : IsUnit X.det := isUnit_iff_ne_zero.mpr hX.det_pos.ne'
  have hXXinv : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hXdet
  have hXinvX : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hXdet
  have hXsymm : X.IsSymm := hX.isHermitian.isSymm
  have hXinv_symm : X⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hXsymm.eq]
  rw [isPHRepresentation_iff]
  refine ⟨hX, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hJR : (1 / 2 : ℝ) • (A * X⁻¹ - X⁻¹ * Aᵀ) - -((1 / 2 : ℝ) • (A * X⁻¹ + X⁻¹ * Aᵀ)) =
        A * X⁻¹ := by
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]; ring
    rw [hJR, Matrix.mul_assoc, hXinvX, Matrix.mul_one]
  · ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  · have hGP : (1 / 2 : ℝ) • (X⁻¹ * Cᵀ + B) + (1 / 2 : ℝ) • (X⁻¹ * Cᵀ - B) = X⁻¹ * Cᵀ := by
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hGP, Matrix.transpose_mul, Matrix.transpose_transpose, hXinv_symm.eq,
      Matrix.mul_assoc, hXinvX, Matrix.mul_one]
  · exact (symPart_add_skewPart D).symm
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.transpose_neg,
      Matrix.transpose_neg, Matrix.transpose_transpose, transpose_skewPart]
    congr 1
    · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hXinv_symm.eq]
      ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    · simp
  · set K : Matrix (r ⊕ m) (r ⊕ m) ℝ :=
      Matrix.fromBlocks X⁻¹ (0 : Matrix r m ℝ) (0 : Matrix m r ℝ) (1 : Matrix m m ℝ)
    have hK_symm : Kᵀ = K := by
      dsimp only [K]
      rw [Matrix.fromBlocks_transpose, hXinv_symm.eq, Matrix.transpose_zero,
        Matrix.transpose_zero, Matrix.transpose_one]
    have hblock : Matrix.fromBlocks
        (-((1 / 2 : ℝ) • (A * X⁻¹ + X⁻¹ * Aᵀ)))
        ((1 / 2 : ℝ) • (X⁻¹ * Cᵀ - B))
        ((1 / 2 : ℝ) • (X⁻¹ * Cᵀ - B))ᵀ
        (symPart D) =
        (1 / 2 : ℝ) • (Kᴴ * kypMatrix A B C D X * K) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hK_symm]
      dsimp only [K]
      rw [kypMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
        Matrix.mul_one, Matrix.fromBlocks_smul]
      congr 1
      · rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul]
        have h1 : X⁻¹ * (Aᵀ * X) * X⁻¹ = X⁻¹ * Aᵀ := by
          calc X⁻¹ * (Aᵀ * X) * X⁻¹
              = X⁻¹ * Aᵀ * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
            _ = X⁻¹ * Aᵀ := by rw [hXXinv, Matrix.mul_one]
        have h2 : X⁻¹ * (X * A) * X⁻¹ = A * X⁻¹ := by
          rw [← Matrix.mul_assoc X⁻¹ X A, hXinvX, Matrix.one_mul]
        rw [h1, h2]
        ext i j
        simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          smul_eq_mul]
        ring
      · rw [Matrix.mul_sub, ← Matrix.mul_assoc X⁻¹ X B, hXinvX, Matrix.one_mul]
      · rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.transpose_transpose, hXinv_symm.eq, Matrix.sub_mul, Matrix.mul_assoc Bᵀ X X⁻¹,
          hXXinv, Matrix.mul_one]
      · rw [symPart_def]
    rw [hblock]
    exact (hkyp.conjTranspose_mul_mul_same K).smul (by positivity)

/-- **Remark 3 (repaired)**: Given a Cholesky/square-root factorization `X̃ = Tᵀ T` with `T`
invertible and `W̃(X̃) ≥ 0`, the repaired state-space transformation
`Ã_T = T Ã T⁻¹`, `B̃_T = T B̃`, `C̃_T = C̃ T⁻¹`, `D̃_T = D̃` satisfies `W̃_T(I) ≥ 0` and admits
the `Q = I` port-Hamiltonian representation `J_T = skew(Ã_T)`, `R_T = -sym(Ã_T)`,
`G_T = (1/2)(C̃_Tᵀ + B̃_T)`, `P_T = (1/2)(C̃_Tᵀ - B̃_T)`, `S_T = sym(D̃_T)`,
`N_T = skew(D̃_T)`. -/
theorem remark3_phRepresentation_of_cholesky [Fintype r] [DecidableEq r] [Finite m]
    {Atilde : Matrix r r ℝ} {Btilde : Matrix r m ℝ} {Ctilde : Matrix m r ℝ}
    {Dtilde : Matrix m m ℝ} {T : Matrix r r ℝ} (hT : IsUnit T)
    (hkyp : (kypMatrix Atilde Btilde Ctilde Dtilde (Tᵀ * T)).PosSemidef) :
    let At := T * Atilde * T⁻¹
    let Bt := T * Btilde
    let Ct := Ctilde * T⁻¹
    (kypMatrix At Bt Ct Dtilde (1 : Matrix r r ℝ)).PosSemidef ∧
      IsPHRepresentation At Bt Ct Dtilde
        (skewPart At) (-symPart At) (1 : Matrix r r ℝ)
        ((1 / 2 : ℝ) • (Ctᵀ + Bt)) ((1 / 2 : ℝ) • (Ctᵀ - Bt))
        (symPart Dtilde) (skewPart Dtilde) := by
  classical
  cases nonempty_fintype m
  intro At Bt Ct
  have hkyp1 : (kypMatrix At Bt Ct Dtilde (1 : Matrix r r ℝ)).PosSemidef := by
    rw [kypMatrix_conj_one Atilde Btilde Ctilde Dtilde hT,
      ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hkyp.conjTranspose_mul_mul_same _
  refine ⟨hkyp1, ?_⟩
  have hph := isPHRepresentation_of_posDef_kypMatrix (Matrix.PosDef.one (n := r) (R := ℝ)) hkyp1
  have hone_inv : (1 : Matrix r r ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  simpa only [hone_inv, Matrix.mul_one, Matrix.one_mul, skewPart_def, symPart_def] using hph

end Remark3

/-! ### 4. Remark 4: Petrov–Galerkin Correction Term and Wilson Sylvester Equation -/

section Remark4

variable {n r m k : Type*}

/-- **Remark 4 (equation (3.4))**: Under Petrov–Galerkin projection `Ã = Wᵀ A V`, `B̃ = Wᵀ B`,
`L̃ = L V`, `M̃ = M` of a spectral factor `(X, L, M)` of `(A, B, C, D)`, Algorithm 4 yields
`C̃ = C V + Bᵀ (W X̃ - X V)` and `D̃ = D`. -/
theorem alg4C_petrovGalerkin [Fintype n] [Fintype r] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hsf : IsSpectralFactor A B C D X L M)
    (V W : Matrix n r ℝ) (Xtilde : Matrix r r ℝ) :
    alg4C (Wᵀ * B) Xtilde M (L * V) = C * V + Bᵀ * (W * Xtilde - X * V) ∧
      alg4D D M = D := by
  have hkyp := (isSpectralFactor_iff.mp hsf).2
  have h21 : C - Bᵀ * X = Mᵀ * L := by
    ext i j
    have hij := congrFun (congrFun hkyp (Sum.inr i)) (Sum.inl j)
    simpa [kypMatrix_def] using hij
  have h22 : D + Dᵀ = Mᵀ * M := by
    ext i j
    have hij := congrFun (congrFun hkyp (Sum.inr i)) (Sum.inr j)
    simpa [kypMatrix_def] using hij
  refine ⟨?_, alg4D_eq_of_symm_eq h22⟩
  rw [alg4C_def, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc Mᵀ L V,
    ← h21, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Bᵀ W Xtilde, Matrix.mul_assoc Bᵀ X V]
  abel

/-- **Remark 4 (Wilson Sylvester equation)**: Under the Wilson optimality conditions
`Aᵀ Z + Z Ã + Lᵀ L̃ = 0` and `B̃ᵀ X̃ = Bᵀ Z` with `L̃ = L V` and spectral factor `(X, L, M)`:
1. The Petrov–Galerkin correction term equals `Bᵀ (Z - X V)`.
2. `Z - X V` solves the Sylvester equation
   `Aᵀ (Z - X V) + (Z - X V) Ã + X V Ã - X A V = 0`. -/
theorem wilson_correction_sylvester [Fintype n] [Fintype r] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hsf : IsSpectralFactor A B C D X L M)
    {V W : Matrix n r ℝ} {Atilde Xtilde : Matrix r r ℝ} {Z : Matrix n r ℝ}
    (hZ : Aᵀ * Z + Z * Atilde + Lᵀ * (L * V) = 0)
    (hwilson : (Wᵀ * B)ᵀ * Xtilde = Bᵀ * Z) :
    Bᵀ * (W * Xtilde - X * V) = Bᵀ * (Z - X * V) ∧
      Aᵀ * (Z - X * V) + (Z - X * V) * Atilde + X * V * Atilde - X * A * V = 0 := by
  have hkyp := (isSpectralFactor_iff.mp hsf).2
  have h11 : -Aᵀ * X - X * A = Lᵀ * L := by
    ext i j
    have hij := congrFun (congrFun hkyp (Sum.inl i)) (Sum.inl j)
    simpa [kypMatrix_def] using hij
  have hBWX : Bᵀ * (W * Xtilde) = Bᵀ * Z := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hwilson
    rwa [← Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_sub, hBWX]
  · have hAX : (Aᵀ * X + X * A) * V = -(Lᵀ * (L * V)) := by
      rw [← Matrix.mul_assoc Lᵀ L V, ← h11]
      ext i j
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.add_apply,
        Matrix.sub_apply, Matrix.neg_apply]
      ring
    calc Aᵀ * (Z - X * V) + (Z - X * V) * Atilde + X * V * Atilde - X * A * V
        = (Aᵀ * Z + Z * Atilde) - (Aᵀ * X + X * A) * V := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul,
              Matrix.mul_assoc Aᵀ X V]
            abel
      _ = (Aᵀ * Z + Z * Atilde) + Lᵀ * (L * V) := by rw [hAX, sub_neg_eq_add]
      _ = 0 := hZ

/-- **Homogeneous Hurwitz Sylvester uniqueness**: if `A` and `B` are Hurwitz stable and
`A * Y + Y * B = 0`, then `Y = 0`. -/
theorem eq_zero_of_sylvester_hurwitz [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix r r ℝ} {Y : Matrix n r ℝ}
    (hA : A.IsHurwitzStable) (hB : B.IsHurwitzStable) (hY : A * Y + Y * B = 0) :
    Y = 0 := by
  open scoped Matrix.Norms.L2Operator in
  let f : ℝ → Matrix n r ℝ := fun t ↦ NormedSpace.exp (t • A) * Y * NormedSpace.exp (t • B)
  have hf_const : ∀ t : ℝ, f t = f 0 := by
    have hf_entry : ∀ (i : n) (j : r) (t : ℝ), f t i j = f 0 i j := fun i j t ↦ by
      have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ f τ i j) 0 s := fun s ↦ by
        have hEA : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A))
            (NormedSpace.exp (s • A) * A) s := by
          let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
          exact hasDerivAt_exp_smul_const A s
        have hEB : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • B))
            (B * NormedSpace.exp (s • B)) s := by
          let : NormedAlgebra ℚ (Matrix r r ℝ) := .restrictScalars ℚ ℝ _
          exact hasDerivAt_exp_smul_const' B s
        have hEA_e : ∀ a b, HasDerivAt (fun τ ↦ NormedSpace.exp (τ • A) a b)
            ((NormedSpace.exp (s • A) * A) a b) s := fun a b ↦
          ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hEA)
        have hEB_e : ∀ a b, HasDerivAt (fun τ ↦ NormedSpace.exp (τ • B) a b)
            ((B * NormedSpace.exp (s • B)) a b) s := fun a b ↦
          ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hEB)
        have hfun : (fun τ ↦ f τ i j) =
            fun τ ↦ ∑ c : r, (∑ b : n, NormedSpace.exp (τ • A) i b * Y b c) *
              NormedSpace.exp (τ • B) c j := by
          ext τ; simp [f, Matrix.mul_apply]
        rw [hfun]
        have hsum := HasDerivAt.fun_sum fun (c : r) (_ : c ∈ Finset.univ) ↦
          (HasDerivAt.fun_sum fun (b : n) (_ : b ∈ Finset.univ) ↦
            (hEA_e i b).mul_const (Y b c)).mul (hEB_e c j)
        refine hsum.congr_deriv ?_
        have hval : (NormedSpace.exp (s • A) * (A * Y + Y * B) * NormedSpace.exp (s • B)) i j =
            0 := by
          rw [hY, Matrix.mul_zero, Matrix.zero_mul]; rfl
        have hLHS_eq : (∑ c : r,
              ((∑ b : n, (NormedSpace.exp (s • A) * A) i b * Y b c) * NormedSpace.exp (s • B) c j +
                (∑ b : n, NormedSpace.exp (s • A) i b * Y b c) *
                  (B * NormedSpace.exp (s • B)) c j)) =
            (NormedSpace.exp (s • A) * (A * Y + Y * B) * NormedSpace.exp (s • B)) i j := by
          have h1 : (NormedSpace.exp (s • A) * A * Y * NormedSpace.exp (s • B)) i j =
              ∑ c : r, (∑ b : n, (NormedSpace.exp (s • A) * A) i b * Y b c) *
                NormedSpace.exp (s • B) c j := by
            simp only [Matrix.mul_apply]
          have h2 : (NormedSpace.exp (s • A) * Y * (B * NormedSpace.exp (s • B))) i j =
              ∑ c : r, (∑ b : n, NormedSpace.exp (s • A) i b * Y b c) *
                (B * NormedSpace.exp (s • B)) c j := by
            simp only [Matrix.mul_apply]
          have h3 : NormedSpace.exp (s • A) * (A * Y + Y * B) * NormedSpace.exp (s • B) =
              NormedSpace.exp (s • A) * A * Y * NormedSpace.exp (s • B) +
                NormedSpace.exp (s • A) * Y * (B * NormedSpace.exp (s • B)) := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
          rw [h3, Matrix.add_apply, h1, h2, ← Finset.sum_add_distrib]
        rw [hLHS_eq, hval]
      exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
    intro t; ext i j; exact hf_entry i j t
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h1 := hA.tendsto_exp_smul_atTop_zero
    have h2 := hB.tendsto_exp_smul_atTop_zero
    have hmul : Continuous (fun p : Matrix n n ℝ × Matrix r r ℝ ↦ p.1 * Y * p.2) := by
      refine continuous_matrix fun i j ↦ ?_
      simp only [Matrix.mul_apply]
      fun_prop
    have hc := hmul.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
    simpa [Function.comp_def, f, Matrix.zero_mul, Matrix.mul_zero] using hc
  have hf0 : f 0 = Y := by simp [f]
  exact tendsto_const_nhds_iff.mp (hlim.congr fun t ↦ by rw [hf_const t, hf0])

/-- Bijectivity of the Sylvester linear operator `Y ↦ Aᵀ Y + Y Ã` for Hurwitz-stable `A, Ã`. -/
theorem sylvester_hurwitz_bijective [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Atilde : Matrix r r ℝ}
    (hA : A.IsHurwitzStable) (hAtilde : Atilde.IsHurwitzStable) :
    Function.Bijective (Matrix.sylvesterAddLinearMap Aᵀ Atildeᵀ) := by
  have hinj : Function.Injective (Matrix.sylvesterAddLinearMap Aᵀ Atildeᵀ) := by
    rw [injective_iff_map_eq_zero]
    intro Y hY
    rw [Matrix.sylvesterAddLinearMap_apply, Matrix.transpose_transpose] at hY
    exact eq_zero_of_sylvester_hurwitz hA.transpose hAtilde hY
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Remark 4 (norm bound in Frobenius norm)**: When `A` and `Ã = Wᵀ A V` are Hurwitz stable
and `Z - X V` satisfies the Wilson Sylvester equation, there exists `c > 0` (depending only on
`A` and `Ã`) such that
`‖Z - X V‖_F ≤ c * ‖X V Ã - X A V‖_F ≤ c * ‖X‖_F * ‖(V Wᵀ - I) A V‖_F`. -/
theorem exists_wilson_error_bound_frobenius [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Atilde : Matrix r r ℝ}
    (hA : A.IsHurwitzStable) (hAtilde : Atilde.IsHurwitzStable) :
    open scoped Matrix.Norms.Frobenius in
    ∃ c : ℝ, 0 < c ∧
      ∀ (X : Matrix n n ℝ) (V W : Matrix n r ℝ) (Z : Matrix n r ℝ),
        Atilde = Wᵀ * A * V →
        Aᵀ * (Z - X * V) + (Z - X * V) * Atilde + X * V * Atilde - X * A * V = 0 →
        ‖Z - X * V‖ ≤ c * ‖X * V * Atilde - X * A * V‖ ∧
          c * ‖X * V * Atilde - X * A * V‖ ≤
            c * ‖X‖ * ‖(V * Wᵀ - (1 : Matrix n n ℝ)) * A * V‖ := by
  open scoped Matrix.Norms.Frobenius in
  let e : Matrix n r ℝ ≃ₗ[ℝ] Matrix n r ℝ :=
    LinearEquiv.ofBijective (Matrix.sylvesterAddLinearMap Aᵀ Atildeᵀ)
      (sylvester_hurwitz_bijective hA hAtilde)
  let eInv : Matrix n r ℝ →L[ℝ] Matrix n r ℝ := e.symm.toLinearMap.toContinuousLinearMap
  obtain ⟨C, hCpos, hC⟩ := eInv.bound
  refine ⟨C, hCpos, fun X V W Z hAt hSylv ↦ ?_⟩
  have hRHS : e (Z - X * V) = -(X * V * Atilde - X * A * V) := by
    change Matrix.sylvesterAddLinearMap Aᵀ Atildeᵀ (Z - X * V) = _
    rw [Matrix.sylvesterAddLinearMap_apply, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (by simpa [sub_eq_add_neg, add_assoc] using hSylv)
  have hsol : Z - X * V = eInv (-(X * V * Atilde - X * A * V)) := by
    change Z - X * V = e.symm (-(X * V * Atilde - X * A * V))
    rw [← hRHS, LinearEquiv.symm_apply_apply]
  have h1 : ‖Z - X * V‖ ≤ C * ‖X * V * Atilde - X * A * V‖ := by
    rw [hsol]
    calc ‖eInv (-(X * V * Atilde - X * A * V))‖
        ≤ C * ‖-(X * V * Atilde - X * A * V)‖ := hC _
      _ = C * ‖X * V * Atilde - X * A * V‖ := by rw [norm_neg]
  have hfac : X * V * Atilde - X * A * V = X * ((V * Wᵀ - (1 : Matrix n n ℝ)) * A * V) := by
    rw [hAt, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  have h2 : C * ‖X * V * Atilde - X * A * V‖ ≤
      C * ‖X‖ * ‖(V * Wᵀ - (1 : Matrix n n ℝ)) * A * V‖ := by
    rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul X _) hCpos.le
  exact ⟨h1, h2⟩

/-- **Remark 4 (norm bound in spectral / `L²`-operator norm)**: same estimate in the
`Matrix.Norms.L2Operator` norm. -/
theorem exists_wilson_error_bound_l2Op [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Atilde : Matrix r r ℝ}
    (hA : A.IsHurwitzStable) (hAtilde : Atilde.IsHurwitzStable) :
    open scoped Matrix.Norms.L2Operator in
    ∃ c : ℝ, 0 < c ∧
      ∀ (X : Matrix n n ℝ) (V W : Matrix n r ℝ) (Z : Matrix n r ℝ),
        Atilde = Wᵀ * A * V →
        Aᵀ * (Z - X * V) + (Z - X * V) * Atilde + X * V * Atilde - X * A * V = 0 →
        ‖Z - X * V‖ ≤ c * ‖X * V * Atilde - X * A * V‖ ∧
          c * ‖X * V * Atilde - X * A * V‖ ≤
            c * ‖X‖ * ‖(V * Wᵀ - (1 : Matrix n n ℝ)) * A * V‖ := by
  open scoped Matrix.Norms.L2Operator in
  let e : Matrix n r ℝ ≃ₗ[ℝ] Matrix n r ℝ :=
    LinearEquiv.ofBijective (Matrix.sylvesterAddLinearMap Aᵀ Atildeᵀ)
      (sylvester_hurwitz_bijective hA hAtilde)
  let eInv : Matrix n r ℝ →L[ℝ] Matrix n r ℝ := e.symm.toLinearMap.toContinuousLinearMap
  obtain ⟨C, hCpos, hC⟩ := eInv.bound
  refine ⟨C, hCpos, fun X V W Z hAt hSylv ↦ ?_⟩
  have hRHS : e (Z - X * V) = -(X * V * Atilde - X * A * V) := by
    change Matrix.sylvesterAddLinearMap Aᵀ Atildeᵀ (Z - X * V) = _
    rw [Matrix.sylvesterAddLinearMap_apply, Matrix.transpose_transpose]
    exact eq_neg_of_add_eq_zero_left (by simpa [sub_eq_add_neg, add_assoc] using hSylv)
  have hsol : Z - X * V = eInv (-(X * V * Atilde - X * A * V)) := by
    change Z - X * V = e.symm (-(X * V * Atilde - X * A * V))
    rw [← hRHS, LinearEquiv.symm_apply_apply]
  have h1 : ‖Z - X * V‖ ≤ C * ‖X * V * Atilde - X * A * V‖ := by
    rw [hsol]
    calc ‖eInv (-(X * V * Atilde - X * A * V))‖
        ≤ C * ‖-(X * V * Atilde - X * A * V)‖ := hC _
      _ = C * ‖X * V * Atilde - X * A * V‖ := by rw [norm_neg]
  have hfac : X * V * Atilde - X * A * V = X * ((V * Wᵀ - (1 : Matrix n n ℝ)) * A * V) := by
    rw [hAt, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  have h2 : C * ‖X * V * Atilde - X * A * V‖ ≤
      C * ‖X‖ * ‖(V * Wᵀ - (1 : Matrix n n ℝ)) * A * V‖ := by
    rw [hfac, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul X _) hCpos.le
  exact ⟨h1, h2⟩

/-- **Remark 4 (`A`-invariant subspace specialization)**: If `Ran(V)` is `A`-invariant and
`Wᵀ V = I_r`, then under the Wilson optimality conditions and Hurwitz stability of `A` and
`Ã = Wᵀ A V`, we have `Z = X V` and `C̃ = C V` (zero correction term). -/
theorem wilson_eq_of_invariant_range [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hsf : IsSpectralFactor A B C D X L M)
    {V W : Matrix n r ℝ} (hWV : Wᵀ * V = 1)
    (hinv : ∀ x : r → ℝ, ∃ y : r → ℝ, A *ᵥ (V *ᵥ x) = V *ᵥ y)
    {Xtilde : Matrix r r ℝ} {Z : Matrix n r ℝ}
    (hA : A.IsHurwitzStable) (hAtilde : (Wᵀ * A * V).IsHurwitzStable)
    (hZ : Aᵀ * Z + Z * (Wᵀ * A * V) + Lᵀ * (L * V) = 0)
    (hwilson : (Wᵀ * B)ᵀ * Xtilde = Bᵀ * Z) :
    Z = X * V ∧ alg4C (Wᵀ * B) Xtilde M (L * V) = C * V := by
  have hproj : V * Wᵀ * A * V = A * V := by
    have hvec : ∀ x : r → ℝ, (V * Wᵀ * A * V) *ᵥ x = (A * V) *ᵥ x := fun x ↦ by
      obtain ⟨y, hy⟩ := hinv x
      calc (V * Wᵀ * A * V) *ᵥ x
          = V *ᵥ (Wᵀ *ᵥ (A *ᵥ (V *ᵥ x))) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = V *ᵥ (Wᵀ *ᵥ (V *ᵥ y)) := by rw [hy]
        _ = V *ᵥ ((Wᵀ * V) *ᵥ y) := by rw [← Matrix.mulVec_mulVec]
        _ = V *ᵥ y := by rw [hWV, Matrix.one_mulVec]
        _ = A *ᵥ (V *ᵥ x) := hy.symm
        _ = (A * V) *ᵥ x := Matrix.mulVec_mulVec x A V
    ext i j
    simpa [Matrix.mulVec_single] using congrFun (hvec (Pi.single j 1)) i
  obtain ⟨hcorr, hsylv⟩ := wilson_correction_sylvester hsf hZ hwilson
  have hdiff : X * V * (Wᵀ * A * V) - X * A * V = 0 := by
    have h1 : X * V * (Wᵀ * A * V) = X * (V * Wᵀ * A * V) := by simp only [Matrix.mul_assoc]
    rw [h1, hproj, Matrix.mul_assoc, sub_self]
  have hhom : Aᵀ * (Z - X * V) + (Z - X * V) * (Wᵀ * A * V) = 0 := by
    have h2 : Aᵀ * (Z - X * V) + (Z - X * V) * (Wᵀ * A * V) +
        (X * V * (Wᵀ * A * V) - X * A * V) = 0 := by
      simpa [add_sub_assoc] using hsylv
    rwa [hdiff, add_zero] at h2
  have hZeq : Z = X * V := sub_eq_zero.mp (eq_zero_of_sylvester_hurwitz hA.transpose hAtilde hhom)
  refine ⟨hZeq, ?_⟩
  rw [(alg4C_petrovGalerkin hsf V W Xtilde).1, hcorr, hZeq, sub_self, Matrix.mul_zero, add_zero]

end Remark4

/-! ### 5. Main Passivity Preservation Theorem (Section 3, Theorem) -/

section MainTheorem

variable {n r m k : Type*}

/-- Passivity of the Algorithm 4 ROM for any Hurwitz-stable reduced spectral factor
`(Ã, B̃, L̃, M̃)` via the storage function `H̃(x) = (1/2) xᵀ X̃ x`. -/
theorem alg4_isPassive [Fintype r] [DecidableEq r] [Fintype k] [Fintype m]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Btilde : Matrix r m ℝ)
    (D : Matrix m m ℝ) (Ltilde : Matrix k r ℝ) (Mtilde : Matrix k m ℝ) :
    IsPassive Atilde Btilde (alg4C Btilde (alg4X Atilde Ltilde) Mtilde Ltilde)
      (alg4D D Mtilde) := by
  set Xtilde := alg4X Atilde Ltilde
  set Ctilde := alg4C Btilde Xtilde Mtilde Ltilde
  set Dtilde := alg4D D Mtilde
  rw [isPassive_iff]
  refine ⟨fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (Xtilde *ᵥ x)), fun x ↦ ?_,
    fun x u y htraj t₀ t₁ ht ↦ ?_⟩
  · have hnn := (alg4X_posSemidef Atilde Ltilde).dotProduct_mulVec_nonneg x
    rw [star_trivial] at hnn
    positivity
  · exact kyp_dissipation_inequality (alg4X_isSymm Atilde Ltilde)
      (alg4_kypMatrix_posSemidef hA Btilde D Ltilde Mtilde) htraj ht

/-- Port-Hamiltonian structure of the Algorithm 4 ROM when `Ã` is Hurwitz stable and `(Ã, L̃)`
is observable. -/
theorem alg4_isPortHamiltonian [Fintype r] [DecidableEq r] [Fintype k] [Finite m]
    {Atilde : Matrix r r ℝ} (hA : Atilde.IsHurwitzStable) (Btilde : Matrix r m ℝ)
    (D : Matrix m m ℝ) {Ltilde : Matrix k r ℝ} (hobs : Atilde.IsObservable Ltilde)
    (Mtilde : Matrix k m ℝ) :
    IsPortHamiltonian Atilde Btilde (alg4C Btilde (alg4X Atilde Ltilde) Mtilde Ltilde)
      (alg4D D Mtilde) := by
  classical
  set Xtilde := alg4X Atilde Ltilde
  set Ctilde := alg4C Btilde Xtilde Mtilde Ltilde
  set Dtilde := alg4D D Mtilde
  rw [isPortHamiltonian_iff]
  exact ⟨_, _, _, _, _, _, _, isPHRepresentation_of_posDef_kypMatrix
    (alg4X_posDef hA hobs) (alg4_kypMatrix_posSemidef hA Btilde D Ltilde Mtilde)⟩

/-- **Main Theorem of Section 3 (`BreU21.tex`, lines 698–726)**:
If the reduced spectral factor `(Ã, B̃, L̃, M̃)` is minimal and asymptotically (Hurwitz) stable,
then the ROM `(Ã, B̃, C̃, D̃)` constructed by Algorithm 4 is Hurwitz stable, admits a symmetric
positive definite KYP solution `X̃ = alg4X Ã L̃` with `W̃(X̃) ≥ 0`, is passive, positive real, and
port-Hamiltonian. -/
theorem theorem_alg4_preserves_passivity [Fintype r] [DecidableEq r] [Fintype k] [Fintype m]
    {Atilde : Matrix r r ℝ} {Btilde : Matrix r m ℝ} {Ltilde : Matrix k r ℝ}
    (Mtilde : Matrix k m ℝ) (D : Matrix m m ℝ)
    (hA : Atilde.IsHurwitzStable) (hmin : IsMinimal Atilde Btilde Ltilde) :
    let Xtilde := alg4X Atilde Ltilde
    let Ctilde := alg4C Btilde Xtilde Mtilde Ltilde
    let Dtilde := alg4D D Mtilde
    Atilde.IsHurwitzStable ∧
      Xtilde.PosDef ∧
      (kypMatrix Atilde Btilde Ctilde Dtilde Xtilde).PosSemidef ∧
      IsPassive Atilde Btilde Ctilde Dtilde ∧
      IsPositiveReal Atilde Btilde Ctilde Dtilde ∧
      IsPortHamiltonian Atilde Btilde Ctilde Dtilde := by
  intro Xtilde Ctilde Dtilde
  have hobs : Atilde.IsObservable Ltilde := (isMinimal_iff.mp hmin).2
  have hkyp := alg4_kypMatrix_posSemidef hA Btilde D Ltilde Mtilde
  refine ⟨hA, alg4X_posDef hA hobs, hkyp, alg4_isPassive hA Btilde D Ltilde Mtilde,
    isPositiveReal_of_kypMatrix_posSemidef hA Btilde Ctilde Dtilde hkyp,
    alg4_isPortHamiltonian hA Btilde D hobs Mtilde⟩

end MainTheorem

/-! ### 6. Example 3.3 (`ex:no_minimality`): Algorithm 4 Need Not Preserve Minimality -/

section Example34

/-- State matrix `Ã = [[-1, 0], [2, -2]]` of Example 3.3. -/
def exNoMinA : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 2, -2]

/-- Input matrix `B̃ = [[1], [0]]` of Example 3.3. -/
def exNoMinB : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

/-- Spectral-factor output matrix `L̃ = √2 • [[1, -1], [0, 1]]` of Example 3.3. -/
def exNoMinL : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt 2 • !![1, -1; 0, 1]

/-- Spectral-factor feedthrough matrix `M̃ = [[0], [0]]` of Example 3.3. -/
def exNoMinM : Matrix (Fin 2) (Fin 1) ℝ := !![0; 0]

theorem exNoMinA_def : exNoMinA = !![-1, 0; 2, -2] := by rfl
theorem exNoMinB_def : exNoMinB = !![1; 0] := by rfl
theorem exNoMinL_def : exNoMinL = Real.sqrt 2 • !![1, -1; 0, 1] := by rfl
theorem exNoMinM_def : exNoMinM = !![0; 0] := by rfl

/-- `exNoMinA` is Hurwitz stable (eigenvalues `-1` and `-2`). -/
theorem exNoMin_isHurwitzStable : exNoMinA.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  simp only [exNoMinA_def, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- The reduced spectral factor `(exNoMinA, exNoMinB, exNoMinL)` is controllable and observable,
hence minimal. -/
theorem exNoMin_isMinimal : IsMinimal exNoMinA exNoMinB exNoMinL := by
  rw [isMinimal_iff]
  constructor
  · rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, eq_top_iff]
    intro v _
    have hcomb : v = (exNoMinA ^ 0 * exNoMinB) *ᵥ ![v 0 + v 1 / 2] +
        (exNoMinA ^ 1 * exNoMinB) *ᵥ ![v 1 / 2] := by
      ext i
      fin_cases i
      · simp [exNoMinA_def, exNoMinB_def]
      · simp [exNoMinA_def, exNoMinB_def]
    rw [hcomb]
    exact Submodule.add_mem _
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) _)
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by decide) _)
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := hx 0
    simp only [pow_zero, Matrix.mul_one] at h0
    have h00 := congrFun h0 0
    have h01 := congrFun h0 1
    simp only [exNoMinL_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, Pi.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01
    have hsq : Real.sqrt 2 ≠ 0 := by positivity
    have hx1 : x 1 = 0 := by
      have h' : Real.sqrt 2 * x 1 = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hsq
    have hx0 : x 0 = 0 := by
      have h' : Real.sqrt 2 * x 0 = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hsq
    ext i; fin_cases i <;> assumption

/-- `exNoMinAᵀ + exNoMinA + exNoMinLᵀ * exNoMinL = 0`, so `alg4X exNoMinA exNoMinL = 1`. -/
theorem exNoMin_alg4X_eq_one : alg4X exNoMinA exNoMinL = 1 := by
  symm
  apply eq_alg4X_of_lyapunov exNoMin_isHurwitzStable
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exNoMinA_def, exNoMinL_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail, Function.swap]
  nlinarith

/-- Algorithm 4 gives `C̃ = B̃ᵀ` on Example 3.3. -/
theorem exNoMin_alg4C_eq_transpose :
    alg4C exNoMinB (alg4X exNoMinA exNoMinL) exNoMinM exNoMinL = exNoMinBᵀ := by
  rw [exNoMin_alg4X_eq_one, alg4C_def, Matrix.mul_one]
  ext i j
  fin_cases i; fin_cases j <;> simp [exNoMinM_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `(exNoMinA, exNoMinBᵀ)` is not observable: the vector `![0, 1]` lies in the unobservable
subspace. -/
theorem exNoMin_not_isObservable : ¬ exNoMinA.IsObservable exNoMinBᵀ := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro hobs
  have hv_pow : ∀ k : ℕ, exNoMinA ^ k *ᵥ ![0, 1] = ![0, (-2 : ℝ) ^ k] := by
    intro k
    induction k with
    | zero => ext i; fin_cases i <;> simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i; fin_cases i <;>
        simp [exNoMinA_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ']
  have hzero : ![0, (1 : ℝ)] = 0 := hobs ![0, 1] fun k ↦ by
    rw [← Matrix.mulVec_mulVec, hv_pow k]
    ext i; fin_cases i
    simp [exNoMinB_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 := congrFun hzero 1
  simp at h1

/-- **Example 3.3 (`ex:no_minimality`)**: The ROM constructed by Algorithm 4 on Example 3.3 is not
minimal, even though the reduced spectral factor is Hurwitz stable and minimal. -/
theorem exNoMin_not_isMinimal :
    ¬ IsMinimal exNoMinA exNoMinB
        (alg4C exNoMinB (alg4X exNoMinA exNoMinL) exNoMinM exNoMinL) := by
  rw [exNoMin_alg4C_eq_transpose, isMinimal_iff]
  exact fun h ↦ exNoMin_not_isObservable h.2

end Example34

/-! ### 7. Remark 3.4: Minimal Post-Processing via Sylvester's Rank Inequality -/

section Remark35

variable {r k m : Type*}

private def obsMatrixSteps [Fintype r] [DecidableEq r] (N : ℕ)
    (A : Matrix r r ℝ) (C : Matrix m r ℝ) : Matrix (Fin N × m) r ℝ :=
  Matrix.of fun p j ↦ (C * A ^ (p.1 : ℕ)) p.2 j

private def ctrlMatrixSteps [Fintype r] [DecidableEq r] (N : ℕ)
    (A : Matrix r r ℝ) (B : Matrix r m ℝ) : Matrix r (Fin N × m) ℝ :=
  Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B) i p.2

private lemma obsMatrixSteps_mul_ctrlMatrixSteps [Fintype r] [DecidableEq r]
    (N : ℕ) (A : Matrix r r ℝ) (B : Matrix r m ℝ) (C : Matrix m r ℝ) :
    obsMatrixSteps N A C * ctrlMatrixSteps N A B =
      Matrix.of fun (p q : Fin N × m) ↦ (C * A ^ ((p.1 : ℕ) + (q.1 : ℕ)) * B) p.2 q.2 := by
  ext p q
  have hmul : (C * A ^ (p.1 : ℕ)) * (A ^ (q.1 : ℕ) * B) =
      C * A ^ ((p.1 : ℕ) + (q.1 : ℕ)) * B := by
    rw [pow_add]; simp only [Matrix.mul_assoc]
  rw [Matrix.of_apply, ← hmul, Matrix.mul_apply, Matrix.mul_apply]
  rfl

private lemma range_ctrlMatrixSteps_eq_reachableUpTo [Fintype r] [DecidableEq r] [Fintype m]
    (N : ℕ) (A : Matrix r r ℝ) (B : Matrix r m ℝ) :
    LinearMap.range (ctrlMatrixSteps N A B).mulVecLin = Matrix.reachableSubmoduleUpTo A B N := by
  rw [Matrix.reachableSubmoduleUpTo_def]
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    have hsum : ctrlMatrixSteps N A B *ᵥ u =
        ∑ t : Fin N, (A ^ (t : ℕ) * B) *ᵥ (fun j : m ↦ u (t, j)) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, ctrlMatrixSteps, Matrix.of_apply,
        Finset.sum_apply, Fintype.sum_prod_type]
    change ctrlMatrixSteps N A B *ᵥ u ∈ _
    rw [hsum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    exact Submodule.mem_iSup_of_mem (t : ℕ)
      (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr t.isLt) ⟨fun j ↦ u (t, j), rfl⟩)
  · rw [iSup_le_iff]
    intro t
    rw [iSup_le_iff]
    intro ht
    rintro _ ⟨v, rfl⟩
    let tfin : Fin N := ⟨t, Finset.mem_range.mp ht⟩
    let u : Fin N × m → ℝ := fun p ↦ if p.1 = tfin then v p.2 else 0
    refine ⟨u, ?_⟩
    change ctrlMatrixSteps N A B *ᵥ u = (A ^ t * B) *ᵥ v
    ext i
    simp only [Matrix.mulVec, dotProduct, ctrlMatrixSteps, Matrix.of_apply,
      Fintype.sum_prod_type, u]
    rw [Finset.sum_eq_single tfin]
    · simp [tfin]
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ tfin) h

private lemma rank_ctrlMatrixSteps_eq_of_card_le [Fintype r] [DecidableEq r] [Fintype m]
    {N : ℕ} (hN : Fintype.card r ≤ N) (A : Matrix r r ℝ) (B : Matrix r m ℝ) :
    (ctrlMatrixSteps N A B).rank = (Matrix.controllabilityMatrix A B).rank := by
  rw [← Matrix.controllabilityRank_eq_rank, Matrix.controllabilityRank_def,
    Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.rank,
    range_ctrlMatrixSteps_eq_reachableUpTo, Matrix.reachableSubmoduleUpTo_eq_of_card_le hN]

/-- **Remark 3.4 (Sylvester rank inequality for minimal post-processing)**:
Assume `(Ã, B̃)` is controllable of dimension `r`, `rank(Õ) = k` with `k ≤ r`, and
`(Â, B̂, Ĉ)` of dimension `k` satisfies `rank(Ô) = k` and matching Markov parameters
`Ĉ Â^i B̂ = C̃ Ã^i B̃` for all `i : ℕ`. Then `(Â, B̂, Ĉ)` is controllable and observable, hence
minimal. -/
theorem isMinimal_of_markov_match_and_rank [Fintype r] [DecidableEq r]
    [Fintype k] [DecidableEq k] [Fintype m]
    {Atilde : Matrix r r ℝ} {Btilde : Matrix r m ℝ} {Ctilde : Matrix m r ℝ}
    {Ahat : Matrix k k ℝ} {Bhat : Matrix k m ℝ} {Chat : Matrix m k ℝ}
    (hctrl_tilde : Atilde.IsControllable Btilde)
    (hrank_Otilde : (Matrix.observabilityMatrix Atilde Ctilde).rank = Fintype.card k)
    (hrank_Ohat : (Matrix.observabilityMatrix Ahat Chat).rank = Fintype.card k)
    (hmarkov : ∀ i : ℕ, Chat * Ahat ^ i * Bhat = Ctilde * Atilde ^ i * Btilde) :
    IsMinimal Ahat Bhat Chat := by
  have hk_le_r : Fintype.card k ≤ Fintype.card r := by
    rw [← hrank_Otilde, ← Matrix.observabilityRank_eq_rank]
    exact Matrix.observabilityRank_le Atilde Ctilde
  set N := Fintype.card r
  have hOtilde_eq : obsMatrixSteps N Atilde Ctilde =
      Matrix.observabilityMatrix Atilde Ctilde := by
    ext p j; simp [obsMatrixSteps, Matrix.observabilityMatrix_apply, N]
  have hKtilde_eq : ctrlMatrixSteps N Atilde Btilde =
      Matrix.controllabilityMatrix Atilde Btilde := by
    ext i p; simp [ctrlMatrixSteps, Matrix.controllabilityMatrix_apply, N]
  have hHankel : obsMatrixSteps N Ahat Chat * ctrlMatrixSteps N Ahat Bhat =
      Matrix.observabilityMatrix Atilde Ctilde * Matrix.controllabilityMatrix Atilde Btilde := by
    rw [← hOtilde_eq, ← hKtilde_eq, obsMatrixSteps_mul_ctrlMatrixSteps,
      obsMatrixSteps_mul_ctrlMatrixSteps]
    ext p q
    simp only [Matrix.of_apply]
    exact congrFun (congrFun (hmarkov ((p.1 : ℕ) + (q.1 : ℕ))) p.2) q.2
  have hsylv : (Matrix.observabilityMatrix Atilde Ctilde).rank +
      (Matrix.controllabilityMatrix Atilde Btilde).rank ≤
      Fintype.card r +
        (Matrix.observabilityMatrix Atilde Ctilde *
          Matrix.controllabilityMatrix Atilde Btilde).rank := by
    have hlin := LinearMap.finrank_range_add_finrank_range_le
      (Matrix.observabilityMatrix Atilde Ctilde).mulVecLin
      (Matrix.controllabilityMatrix Atilde Btilde).mulVecLin
    rw [← Matrix.mulVecLin_mul, Module.finrank_pi] at hlin
    exact hlin
  have hrank_Ktilde : (Matrix.controllabilityMatrix Atilde Btilde).rank = Fintype.card r := by
    rw [← Matrix.controllabilityRank_eq_rank]
    exact (Matrix.controllabilityRank_eq_card_iff_isControllable Atilde Btilde).mpr hctrl_tilde
  have hrank_Hankel_ge : Fintype.card k ≤
      (obsMatrixSteps N Ahat Chat * ctrlMatrixSteps N Ahat Bhat).rank := by
    rw [hHankel]; omega
  have hrank_mul_le : (obsMatrixSteps N Ahat Chat * ctrlMatrixSteps N Ahat Bhat).rank ≤
      (ctrlMatrixSteps N Ahat Bhat).rank :=
    Matrix.rank_mul_le_right (obsMatrixSteps N Ahat Chat) (ctrlMatrixSteps N Ahat Bhat)
  have hrank_Khat_ge : Fintype.card k ≤ (Matrix.controllabilityMatrix Ahat Bhat).rank := by
    rw [← rank_ctrlMatrixSteps_eq_of_card_le hk_le_r Ahat Bhat]
    exact hrank_Hankel_ge.trans hrank_mul_le
  have hrank_Khat_le : (Matrix.controllabilityMatrix Ahat Bhat).rank ≤ Fintype.card k := by
    rw [← Matrix.controllabilityRank_eq_rank]
    exact Matrix.controllabilityRank_le Ahat Bhat
  rw [isMinimal_iff]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    omega
  · rw [← Matrix.observabilityRank_eq_card_iff_isObservable, Matrix.observabilityRank_eq_rank]
    exact hrank_Ohat

end Remark35

/-! ### 8. Remark 3.5: Dual KYP Matrix and Repaired Dual Popov Factorization -/

section Remark36

variable {n m : Type*}

/-- The dual KYP matrix `W_d(X_d)` coincides with the KYP matrix of the dual system
`(-Aᵀ, -Cᵀ, Bᵀ, Dᵀ)`. -/
theorem dualKypMatrix_eq_kypMatrix [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Xd : Matrix n n ℝ) :
    dualKypMatrix A B C D Xd = kypMatrix (-Aᵀ) (-Cᵀ) Bᵀ Dᵀ Xd := by
  rw [dualKypMatrix_def, kypMatrix_def]
  congr 1
  · rw [Matrix.transpose_neg, Matrix.transpose_transpose, neg_neg, Matrix.mul_neg, sub_neg_eq_add]
  · rw [Matrix.transpose_transpose, Matrix.mul_neg, sub_neg_eq_add]
  · rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, sub_neg_eq_add]
  · rw [Matrix.transpose_transpose, add_comm]

/-- **Remark 3.5 (repaired dual Popov factorization)**: For any `X_d` and any `s : ℂ` such that
both `s • 1 + Aᵀ_c` and `(-s) • 1 + Aᵀ_c` are invertible,
`Φ(s) = [((-s) I_n + Aᵀ)⁻¹ (-Cᵀ); I_m]ᵀ * W_d(X_d) * [(s I_n + Aᵀ)⁻¹ (-Cᵀ); I_m]`. -/
theorem dual_popovFun_eq_dualKyp_quad [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (Xd : Matrix n n ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix n n ℂ) + Aᵀ.map Complex.ofReal))
    (hns : IsUnit ((-s) • (1 : Matrix n n ℂ) + Aᵀ.map Complex.ofReal)) :
    popovFun A B C D s =
      (Matrix.fromRows
          (((-s) • (1 : Matrix n n ℂ) + Aᵀ.map Complex.ofReal)⁻¹ * (-Cᵀ).map Complex.ofReal)
          (1 : Matrix m m ℂ))ᵀ *
        (dualKypMatrix A B C D Xd).map Complex.ofReal *
        Matrix.fromRows
          ((s • (1 : Matrix n n ℂ) + Aᵀ.map Complex.ofReal)⁻¹ * (-Cᵀ).map Complex.ofReal)
          (1 : Matrix m m ℂ) := by
  have hs' : IsUnit (s • (1 : Matrix n n ℂ) - (-Aᵀ).map Complex.ofReal) := by
    convert hs using 1
    ext i j; simp [sub_eq_add_neg]
  have hns' : IsUnit ((-s) • (1 : Matrix n n ℂ) - (-Aᵀ).map Complex.ofReal) := by
    convert hns using 1
    ext i j; simp [sub_eq_add_neg]
  have hinv_neg : ∀ M : Matrix n n ℂ, IsUnit M → (-M)⁻¹ = -(M⁻¹) := fun M hM ↦ by
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv M hMdet]
  have hpop_dual : popovFun (-Aᵀ) (-Cᵀ) Bᵀ Dᵀ s = popovFun A B C D s := by
    rw [popovFun_def, popovFun_def]
    have htr : ∀ (z : ℂ), IsUnit (z • (1 : Matrix n n ℂ) - (-Aᵀ).map Complex.ofReal) →
        transferFun (-Aᵀ) (-Cᵀ) Bᵀ Dᵀ z = (transferFun A B C D (-z))ᵀ := fun z hz ↦ by
      rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one]
      have hneg : ((-z) • (1 : Matrix n n ℂ) - (A.map Complex.ofReal)ᵀ) =
          -(z • (1 : Matrix n n ℂ) - (-Aᵀ).map Complex.ofReal) := by
        ext i j; simp [Matrix.one_apply]; ring
      have hCmap : (-Cᵀ).map Complex.ofReal = -(C.map Complex.ofReal)ᵀ := by ext i j; simp
      have hBmap : Bᵀ.map Complex.ofReal = (B.map Complex.ofReal)ᵀ := by ext i j; simp
      have hDmap : Dᵀ.map Complex.ofReal = (D.map Complex.ofReal)ᵀ := by ext i j; simp
      rw [hneg, hinv_neg _ hz, hCmap, hBmap, hDmap, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
    rw [htr s hs', htr (-s) hns', neg_neg, Matrix.transpose_transpose, add_comm]
  rw [← hpop_dual, dualKypMatrix_eq_kypMatrix, popovFun_eq_kyp_quad (-Aᵀ) (-Cᵀ) Bᵀ Dᵀ Xd hs' hns']
  have hsub : ∀ z : ℂ, z • (1 : Matrix n n ℂ) - (-Aᵀ).map Complex.ofReal =
      z • (1 : Matrix n n ℂ) + Aᵀ.map Complex.ofReal := fun z ↦ by
    ext i j; simp [sub_eq_add_neg]
  rw [hsub s, hsub (-s)]

end Remark36

end Papers.arxiv_2103_13194
