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
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2103_13194.Defs
public import Papers.arxiv_2103_13194.HardyErrorBound

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_13194.BoundedRealKYP
import Papers.arxiv_2103_13194.PassivityKYP
import Papers.arxiv_2103_13194.WillemsSolutions
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hankel Singular Value Minimality, Bounded-Real Möbius Bounds, and Linear Poroelasticity

This module formalizes three parts of Tobias Breiten and Benjamin Unger, *Passivity preserving
model reduction via spectral factorization* (`arXiv:2103.13194v3`):

1. **Theorem 3.6 (`thm:HankelSingularValuesSpectralFactor`)**: For a minimal, Hurwitz-stable
   passive system `(A, B, C, D)`, the Hankel singular values of the spectral factor `(A, B, L, M)`
   associated with the minimal KYP solution `X_min` satisfy `σ_k(Σ_H) ≤ σ_k(Σ_{Ĥ})` for every
   `k : Fin (Fintype.card n)` and every KYP spectral factor `(A, B, L̂, M̂)`.
2. **Section 3 (Contractivity preserving model reduction)**: Bounded-real Lur'e dissipation and
   contractivity `∫_0^t ‖y(τ)‖² dτ ≤ ∫_0^t ‖u(τ)‖² dτ`, spectral factorization
   `Ψ(s) = H(-s)ᵀ H(s)`, unconditional bounded-real contractivity and spectral factorization from
   the MIMO Bounded Real Lemma (`BoundedRealKYP`), Möbius / Cayley transform inversion and
   positive-realness preservation, the exact difference identity
   `Ğ - Ğ̂ = (1/2) (I - Ğ̂) (G - Ĝ) (I - Ğ)`, the `H₂` error bound with `H∞` weights, and the
   combined bound via Theorem 3.1.
3. **Section 4.2 (Linear poroelasticity)**: The 3-block generalized port-Hamiltonian descriptor
   matrices `(E, J, R, B)` and artificially damped model `E ẋ = (J - R - η I) x + B v`, `y = Bᵀ x`,
   together with positive definiteness of `E`, skew-symmetry of `J`, positive semidefiniteness /
   definiteness of `R + η I`, coordinate conversion `z = E x` (`Q = E⁻¹`) to a standard
   port-Hamiltonian passive system, and Hurwitz stability for `η > 0`.

## Main declarations

* `observabilityGramian`, `hankelGramian`, `hankelSingularValues`,
  `charpoly_hankelGramian_eq`, `hankelSingularValues_sq_eq_of_factor`,
  `thm_HankelSingularValuesSpectralFactor`, `thm_HankelSingularValuesSpectralFactor_of_passive`.
* `boundedRealLure_dissipation_inequality`, `boundedRealLure_contractivity`,
  `boundedRealLure_spectralFactor_eq`, `isBoundedReal_of_isBoundedRealLureSolution`,
  `isBoundedReal_iff_exists_isBoundedRealLureSolution`, `exists_boundedReal_spectralFactor`,
  `boundedReal_dissipation_inequality`, `boundedReal_contractivity`,
  `duhamelState_boundedReal_contractivity`, `moebiusTransform_add_one_inv`,
  `moebiusTransformInv_moebiusTransform`, `moebiusTransform_sub_eq`,
  `h2RightNorm_moebius_sub_le`, `h2RightNorm_moebius_sub_le_spectralFactor`.
* `poroE`, `poroJ`, `poroR`, `poroRDamped`, `poroB`, `poroE_posDef`, `poroJ_skew`,
  `poroRDamped_posSemidef`, `poroRDamped_posDef`, `poro_isPHRepresentation`,
  `poro_isPortHamiltonian`, `poro_isPassive`, `isHurwitzStable_of_posDef_lyapunov`,
  `poro_isHurwitzStable`.

## Source correspondence

Corresponds to `BreU21.tex` (`arXiv:2103.13194v3`):
* Section 3, `\label{thm:HankelSingularValuesSpectralFactor}` (lines 791–824):
  `hankelSingularValues`, `thm_HankelSingularValuesSpectralFactor`,
  `thm_HankelSingularValuesSpectralFactor_of_passive`.
* Section 3, *Contractivity preserving model reduction* (lines 835–865):
  `boundedRealLure_dissipation_inequality`, `boundedRealLure_contractivity`,
  `boundedRealLure_spectralFactor_eq`, `isBoundedReal_of_isBoundedRealLureSolution`,
  `isBoundedReal_iff_exists_isBoundedRealLureSolution`, `exists_boundedReal_spectralFactor`,
  `boundedReal_dissipation_inequality`, `boundedReal_contractivity`,
  `duhamelState_boundedReal_contractivity`, `moebiusTransform_add_one_inv`,
  `moebiusTransformInv_moebiusTransform`, `moebiusTransform_sub_eq`,
  `h2RightNorm_moebius_sub_le`, `h2RightNorm_moebius_sub_le_spectralFactor`.
* Section 4.2, *Linear poroelasticity* (lines 978–1027):
  `poroE`, `poroJ`, `poroR`, `poroRDamped`, `poroB`, `poro_isPHRepresentation`,
  `poro_isPortHamiltonian`, `poro_isPassive`, `poro_isHurwitzStable`.

## Formalization Notes

In Section 3 (*Contractivity preserving model reduction*, line 852), the paper writes
"Provided that `det(I_m + Ğ(s)) ≠ 0` and `I_m + D̆` is invertible" before defining
`M(Ğ)(s) = (I_m - Ğ(s))⁻¹ (I_m + Ğ(s))`. The well-posedness condition required for
`(I_m - Ğ(s))⁻¹` and the subsequent identities is `IsUnit (1 - Ğ s)`.
-/

open Complex MeasureTheory Matrix
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 1. Hankel Singular Values and Theorem 3.6 -/

section HankelMinimality

variable {n m p : Type*}

/-- The infinite-horizon observability Gramian of `(A, C)`, defined as the infinite-horizon
controllability Gramian of `(Aᵀ, Cᵀ)`. When `A` is Hurwitz stable, it is the unique solution of
`Aᵀ Q + Q A + Cᵀ C = 0`. -/
def observabilityGramian [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Matrix n n ℝ :=
  Matrix.infiniteControllabilityGramian Aᵀ Cᵀ

theorem observabilityGramian_def [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    observabilityGramian A C = Matrix.infiniteControllabilityGramian Aᵀ Cᵀ := by rfl

theorem observabilityGramian_posSemidef [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (observabilityGramian A C).PosSemidef := by
  rw [observabilityGramian_def]
  exact Matrix.posSemidef_infiniteControllabilityGramian Aᵀ Cᵀ

theorem observabilityGramian_lyapunov [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) :
    Aᵀ * observabilityGramian A C + observabilityGramian A C * A = -(Cᵀ * C) := by
  rw [observabilityGramian_def]
  simpa [Matrix.transpose_transpose] using
    hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ

theorem eq_observabilityGramian_of_lyapunov [Fintype n] [DecidableEq n] [Fintype p]
    {A X : Matrix n n ℝ} {C : Matrix p n ℝ} (hA : A.IsHurwitzStable)
    (hX : Aᵀ * X + X * A = -(Cᵀ * C)) :
    X = observabilityGramian A C := by
  rw [observabilityGramian_def]
  exact hA.transpose.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    (by simpa [Matrix.transpose_transpose] using hX)

/-- The symmetric Hankel Gramian `Fᵀ Q F` where `F = √P` is the symmetric positive semidefinite
square root of the controllability Gramian `P` and `Q` is the observability Gramian. -/
def hankelGramian [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) : Matrix n n ℝ :=
  let F := CFC.sqrt (Matrix.infiniteControllabilityGramian A B)
  Fᵀ * observabilityGramian A C * F

theorem hankelGramian_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    hankelGramian A B C =
      (CFC.sqrt (Matrix.infiniteControllabilityGramian A B))ᵀ *
        observabilityGramian A C *
        CFC.sqrt (Matrix.infiniteControllabilityGramian A B) := by rfl

theorem hankelGramian_posSemidef [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    (hankelGramian A B C).PosSemidef := by
  rw [hankelGramian_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (observabilityGramian_posSemidef A C).conjTranspose_mul_mul_same
      (CFC.sqrt (Matrix.infiniteControllabilityGramian A B))

theorem hankelGramian_isHermitian [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    (hankelGramian A B C).IsHermitian :=
  (hankelGramian_posSemidef A B C).isHermitian

/-- The Hankel singular values `σ_0 ≥ σ_1 ≥ ... ≥ σ_{n-1} ≥ 0` of a real LTI system `(A, B, C)`,
defined as the square roots of the descending eigenvalues of the symmetric Hankel Gramian
`Fᵀ Q F` (`F = √P`). -/
def hankelSingularValues [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    Fin (Fintype.card n) → ℝ :=
  fun k ↦ Real.sqrt ((hankelGramian_isHermitian A B C).eigenvalues₀ k)

theorem hankelSingularValues_def [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    hankelSingularValues A B C =
      fun k ↦ Real.sqrt ((hankelGramian_isHermitian A B C).eigenvalues₀ k) := by rfl

@[simp]
theorem hankelSingularValues_apply [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (k : Fin (Fintype.card n)) :
    hankelSingularValues A B C k =
      Real.sqrt ((hankelGramian_isHermitian A B C).eigenvalues₀ k) := by rfl

theorem hankelSingularValues_nonneg [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (k : Fin (Fintype.card n)) :
    0 ≤ hankelSingularValues A B C k :=
  Real.sqrt_nonneg _

theorem hankelSingularValues_antitone [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    Antitone (hankelSingularValues A B C) := fun _ _ hij ↦
  Real.sqrt_le_sqrt ((hankelGramian_isHermitian A B C).eigenvalues₀_antitone hij)

theorem hankelSingularValues_sq [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (k : Fin (Fintype.card n)) :
    hankelSingularValues A B C k ^ 2 = (hankelGramian_isHermitian A B C).eigenvalues₀ k :=
  Real.sq_sqrt ((hankelGramian_posSemidef A B C).eigenvalues₀_nonneg k)

/-- For any invertible factor `F'` of `P = F' F'ᵀ`, `F'ᵀ Q F'` is similar to `P Q` via `F'`:
`F'⁻¹ (P Q) F' = F'ᵀ Q F'`, and therefore has the same characteristic polynomial as `P Q`. -/
theorem charpoly_factor_transpose_mul_eq [Fintype n] [DecidableEq n]
    {P Q F' : Matrix n n ℝ} (hF' : IsUnit F') (hP : F' * F'ᵀ = P) :
    (F'ᵀ * Q * F').charpoly = (P * Q).charpoly := by
  have hsim : F'⁻¹ * (P * Q) * F' = F'ᵀ * Q * F' := by
    rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul F' ((Matrix.isUnit_iff_isUnit_det F').mp hF'), Matrix.one_mul]
  rw [← hsim, Matrix.charpoly_mul_comm (F'⁻¹ * (P * Q)) F', ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv F' ((Matrix.isUnit_iff_isUnit_det F').mp hF'), Matrix.one_mul]

/-- When `(A, B)` is Hurwitz stable and controllable, `F = √P` is invertible and the symmetric
Hankel Gramian `Fᵀ Q F` has the exact same characteristic polynomial as `P Q`. -/
theorem charpoly_hankelGramian_eq [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B)
    (C : Matrix p n ℝ) :
    (hankelGramian A B C).charpoly =
      (Matrix.infiniteControllabilityGramian A B * observabilityGramian A C).charpoly := by
  set P := Matrix.infiniteControllabilityGramian A B
  set F := CFC.sqrt P
  have hP_pos : P.PosDef := hA.posDef_infiniteControllabilityGramian hctrl
  have hFF : F * Fᵀ = P := hP_pos.posSemidef.sqrt_mul_transpose_sqrt
  have hF_unit : IsUnit F := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : F.det * F.det = P.det := by
      calc F.det * F.det = F.det * Fᵀ.det := by rw [Matrix.det_transpose]
        _ = (F * Fᵀ).det := (Matrix.det_mul F Fᵀ).symm
        _ = P.det := by rw [hFF]
    have hne : F.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdet
      exact hP_pos.det_pos.ne' hdet.symm
    exact isUnit_iff_ne_zero.mpr hne
  rw [hankelGramian_def]
  exact charpoly_factor_transpose_mul_eq hF_unit hFF

/-- Invariance of Hankel singular values under any invertible factorization `P = F' F'ᵀ`
(e.g. Cholesky decomposition): `σ_k(A, B, C)^2 = λ_k(F'ᵀ Q F')`. -/
theorem hankelSingularValues_sq_eq_of_factor [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B)
    (C : Matrix p n ℝ) {F' : Matrix n n ℝ} (hF' : IsUnit F')
    (hP : F' * F'ᵀ = Matrix.infiniteControllabilityGramian A B)
    (k : Fin (Fintype.card n)) :
    hankelSingularValues A B C k ^ 2 =
      ((observabilityGramian_posSemidef A C).conjTranspose_mul_mul_same F').isHermitian.eigenvalues₀
        k := by
  have hH1 := hankelGramian_isHermitian A B C
  have hH2 :=
    ((observabilityGramian_posSemidef A C).conjTranspose_mul_mul_same F').isHermitian
  have hchar : (hankelGramian A B C).charpoly = (F'ᴴ * observabilityGramian A C * F').charpoly := by
    rw [charpoly_hankelGramian_eq hA hctrl C, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (charpoly_factor_transpose_mul_eq hF' hP).symm
  have heigs : hH1.eigenvalues = hH2.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hH1 hH2).mpr hchar
  rw [hankelSingularValues_sq]
  have h1 := hH1.eigenvalues_apply_equivOfCardEq k
  have h2 := hH2.eigenvalues_apply_equivOfCardEq k
  rw [← h1, ← h2, heigs]

private lemma real_inner_toEuclideanLin_eq_dotProduct [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    ⟪M.toEuclideanLin z, z⟫_ℝ = z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

/-- **Theorem 3.6 (`thm:HankelSingularValuesSpectralFactor`)**: Let `(A, B, C, D)` be Hurwitz
stable, let `Xmin` be the minimal solution of the KYP inequality with spectral factor
`(A, B, L, M)`, and let `X` be any solution of the KYP inequality with spectral factor
`(A, B, Lhat, Mhat)`. Then for every `k : Fin (Fintype.card n)`,
`σ_k(A, B, L) ≤ σ_k(A, B, Lhat)`. -/
theorem thm_HankelSingularValuesSpectralFactor {k₁ k₂ : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype k₁] [Fintype k₂]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {Xmin X : Matrix n n ℝ} {L : Matrix k₁ n ℝ} {M : Matrix k₁ m ℝ}
    {Lhat : Matrix k₂ n ℝ} {Mhat : Matrix k₂ m ℝ}
    (hA : A.IsHurwitzStable)
    (hXmin : IsMinimalKYPSolution A B C D Xmin)
    (hSFmin : IsSpectralFactor A B C D Xmin L M)
    (hSF : IsSpectralFactor A B C D X Lhat Mhat)
    (k : Fin (Fintype.card n)) :
    hankelSingularValues A B L k ≤ hankelSingularValues A B Lhat k := by
  rcases isMinimalKYPSolution_iff.mp hXmin with ⟨_, _, hXmin_le⟩
  rcases isSpectralFactor_iff.mp hSFmin with ⟨_, hWmin⟩
  rcases isSpectralFactor_iff.mp hSF with ⟨hX_psd, hW⟩
  have hKYP_X : (kypMatrix A B C D X).PosSemidef := by
    rw [hW]
    have hfac : Matrix.fromBlocks (Lhatᵀ * Lhat) (Lhatᵀ * Mhat) (Mhatᵀ * Lhat) (Mhatᵀ * Mhat) =
        (Matrix.fromCols Lhat Mhat)ᴴ * Matrix.fromCols Lhat Mhat := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
        Matrix.fromRows_mul_fromCols]
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hdiff_psd : (X - Xmin).PosSemidef := hXmin_le X hX_psd hKYP_X
  have hlyap_min : Aᵀ * Xmin + Xmin * A = -(Lᵀ * L) := by
    have h11 : -Aᵀ * Xmin - Xmin * A = Lᵀ * L := by
      ext i j
      simpa [kypMatrix_inl_inl] using congrFun (congrFun hWmin (Sum.inl i)) (Sum.inl j)
    rw [← h11, Matrix.neg_mul]; abel
  have hlyap_hat : Aᵀ * X + X * A = -(Lhatᵀ * Lhat) := by
    have h11 : -Aᵀ * X - X * A = Lhatᵀ * Lhat := by
      ext i j
      simpa [kypMatrix_inl_inl] using congrFun (congrFun hW (Sum.inl i)) (Sum.inl j)
    rw [← h11, Matrix.neg_mul]; abel
  have hQmin : observabilityGramian A L = Xmin :=
    (eq_observabilityGramian_of_lyapunov hA hlyap_min).symm
  have hQhat : observabilityGramian A Lhat = X :=
    (eq_observabilityGramian_of_lyapunov hA hlyap_hat).symm
  rw [hankelSingularValues_apply, hankelSingularValues_apply]
  refine Real.sqrt_le_sqrt ?_
  have hHmin := hankelGramian_isHermitian A B L
  have hHhat := hankelGramian_isHermitian A B Lhat
  change (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHmin).eigenvalues finrank_euclideanSpace k ≤
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHhat).eigenvalues finrank_euclideanSpace k
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHmin)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHhat)
    finrank_euclideanSpace (fun z ↦ ?_) k
  simp only [RCLike.re_to_real]
  rw [real_inner_toEuclideanLin_eq_dotProduct, real_inner_toEuclideanLin_eq_dotProduct,
    hankelGramian_def, hankelGramian_def, hQmin, hQhat]
  set F := CFC.sqrt (Matrix.infiniteControllabilityGramian A B)
  have hquad_nonneg : 0 ≤ z.ofLp ⬝ᵥ ((Fᵀ * (X - Xmin) * F) *ᵥ z.ofLp) := by
    have hpsd := hdiff_psd.conjTranspose_mul_mul_same F
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
    simpa using hpsd.dotProduct_mulVec_nonneg z.ofLp
  have hsub_eq : Fᵀ * (X - Xmin) * F = Fᵀ * X * F - Fᵀ * Xmin * F := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub_eq, Matrix.sub_mulVec, dotProduct_sub] at hquad_nonneg
  linarith

/-- End-to-end **Theorem 3.6** from passivity, minimality, and Hurwitz stability: there exist
`Xmin > 0` (the minimal KYP solution) and a minimal-rank spectral factor `(L, M)` whose Hankel
Gramian has the exact characteristic polynomial of `P * Xmin` and whose Hankel singular values
are entrywise minimal among all KYP spectral factors of `(A, B, C, D)`. -/
theorem thm_HankelSingularValuesSpectralFactor_of_passive
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    (hA : A.IsHurwitzStable) (hmin : IsMinimal A B C) (hpass : IsPassive A B C D) :
    ∃ (Xmin : Matrix n n ℝ) (L : Matrix (Fin (kypMatrix A B C D Xmin).rank) n ℝ)
      (M : Matrix (Fin (kypMatrix A B C D Xmin).rank) m ℝ),
      Xmin.PosDef ∧
      IsMinimalKYPSolution A B C D Xmin ∧
      IsSpectralFactor A B C D Xmin L M ∧
      (hankelGramian A B L).charpoly =
        (Matrix.infiniteControllabilityGramian A B * Xmin).charpoly ∧
      ∀ {k₂ : Type*} [Fintype k₂] {X : Matrix n n ℝ} {Lhat : Matrix k₂ n ℝ}
        {Mhat : Matrix k₂ m ℝ},
        IsSpectralFactor A B C D X Lhat Mhat →
        ∀ k : Fin (Fintype.card n),
          hankelSingularValues A B L k ≤ hankelSingularValues A B Lhat k := by
  have hpr : IsPositiveReal A B C D := isPositiveReal_of_isPassive hA hpass
  obtain ⟨Xmin, hXmin_pd, hXmin⟩ := exists_isMinimalKYPSolution hA hmin hpr
  have hkyp := (isMinimalKYPSolution_iff.mp hXmin).2.1
  obtain ⟨L, M, hlure⟩ := exists_minRank_isLureSolution_of_kypMatrix_posSemidef hXmin_pd hkyp
  have hSFmin : IsSpectralFactor A B C D Xmin L M :=
    (isLureSolution_iff_isSpectralFactor hXmin_pd).mp hlure
  have hQmin : observabilityGramian A L = Xmin := by
    have hWmin := (isSpectralFactor_iff.mp hSFmin).2
    have hlyap : Aᵀ * Xmin + Xmin * A = -(Lᵀ * L) := by
      have h11 : -Aᵀ * Xmin - Xmin * A = Lᵀ * L := by
        ext i j
        simpa [kypMatrix_inl_inl] using congrFun (congrFun hWmin (Sum.inl i)) (Sum.inl j)
      rw [← h11, Matrix.neg_mul]; abel
    exact (eq_observabilityGramian_of_lyapunov hA hlyap).symm
  have hchar : (hankelGramian A B L).charpoly =
      (Matrix.infiniteControllabilityGramian A B * Xmin).charpoly := by
    rw [charpoly_hankelGramian_eq hA (isMinimal_iff.mp hmin).1 L, hQmin]
  exact ⟨Xmin, L, M, hXmin_pd, hXmin, hSFmin, hchar,
    fun hSF k ↦ thm_HankelSingularValuesSpectralFactor hA hXmin hSFmin hSF k⟩

end HankelMinimality

/-! ### 2. Contractivity Preserving Model Reduction and Möbius Bounds (Section 3) -/

section BoundedRealMoebius

variable {n m k : Type*}

private lemma mulVec_dotProduct_mulVec {q r s : Type*} [Fintype q] [Fintype r] [Fintype s]
    (P₁ : Matrix r q ℝ) (P₂ : Matrix r s ℝ) (a : q → ℝ) (b : s → ℝ) :
    (P₁ *ᵥ a) ⬝ᵥ (P₂ *ᵥ b) = a ⬝ᵥ ((P₁ᵀ * P₂) *ᵥ b) := by
  symm
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Quadratic dissipation inequality for a bounded-real Lur'e solution:
`(1/2) (x(t₁)ᵀ X x(t₁) - x(t₀)ᵀ X x(t₀)) + (1/2) ∫_{t₀}^{t₁} ‖y‖² ≤ (1/2) ∫_{t₀}^{t₁} ‖u‖²`. -/
theorem boundedRealLure_dissipation_inequality [Fintype n] [Fintype m] [DecidableEq m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hBR : IsBoundedRealLureSolution A B C D X L M)
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} (htraj : IsLTITrajectory A B C D x u y)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (1 / 2 : ℝ) * (x t₁ ⬝ᵥ (X *ᵥ x t₁)) - (1 / 2 : ℝ) * (x t₀ ⬝ᵥ (X *ᵥ x t₀)) +
        (1 / 2 : ℝ) * ∫ τ in t₀..t₁, y τ ⬝ᵥ y τ ≤
      (1 / 2 : ℝ) * ∫ τ in t₀..t₁, u τ ⬝ᵥ u τ := by
  rw [isBoundedRealLureSolution_def] at hBR
  rcases hBR with ⟨hX_psd, h11, h12, h22⟩
  have hX_symm : X.IsSymm := hX_psd.isHermitian.isSymm
  rcases isLTITrajectory_iff.mp htraj with ⟨hu_cont, hx_deriv, hy_eq⟩
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hy_cont : Continuous y := by
    have heq : y = fun τ ↦ C *ᵥ x τ + D *ᵥ u τ := funext hy_eq
    rw [heq]
    exact (continuous_const.matrix_mulVec hx_cont).add (continuous_const.matrix_mulVec hu_cont)
  have hf'_cont : Continuous fun τ ↦ x τ ⬝ᵥ (X *ᵥ (A *ᵥ x τ + B *ᵥ u τ)) :=
    hx_cont.dotProduct (continuous_const.matrix_mulVec
      ((continuous_const.matrix_mulVec hx_cont).add (continuous_const.matrix_mulVec hu_cont)))
  have hyy_cont : Continuous fun τ ↦ y τ ⬝ᵥ y τ := hy_cont.dotProduct hy_cont
  have huu_cont : Continuous fun τ ↦ u τ ⬝ᵥ u τ := hu_cont.dotProduct hu_cont
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ Matrix.hasDerivAt_half_dotProduct_mulVec (Matrix.isHermitian_iff_isSymm.mpr hX_symm)
      (hx_deriv τ)) (hf'_cont.intervalIntegrable t₀ t₁),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hf'_cont.intervalIntegrable t₀ t₁)
      ((hyy_cont.const_mul _).intervalIntegrable t₀ t₁)]
  refine intervalIntegral.integral_mono_on ht
    ((hf'_cont.add (hyy_cont.const_mul _)).intervalIntegrable t₀ t₁)
    ((huu_cont.const_mul _).intervalIntegrable t₀ t₁) fun τ _ ↦ ?_
  set xτ := x τ
  set uτ := u τ
  have hpoint :
      2 * (xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ + B *ᵥ uτ))) + (y τ ⬝ᵥ y τ) - (uτ ⬝ᵥ uτ) =
        -((L *ᵥ xτ + M *ᵥ uτ) ⬝ᵥ (L *ᵥ xτ + M *ᵥ uτ)) := by
    have hAx : xτ ⬝ᵥ ((Aᵀ * X) *ᵥ xτ) = xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec,
        ← mulVec_transpose, hX_symm.eq, dotProduct_comm]
    have hXAx : xτ ⬝ᵥ ((X * A) *ᵥ xτ) = xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ)) := by
      rw [Matrix.mulVec_mulVec]
    have hXBu : xτ ⬝ᵥ ((X * B) *ᵥ uτ) = xτ ⬝ᵥ (X *ᵥ (B *ᵥ uτ)) := by
      rw [Matrix.mulVec_mulVec]
    have hDC : (D *ᵥ uτ) ⬝ᵥ (C *ᵥ xτ) = xτ ⬝ᵥ ((Cᵀ * D) *ᵥ uτ) := by
      rw [dotProduct_comm, mulVec_dotProduct_mulVec]
    have hML : (M *ᵥ uτ) ⬝ᵥ (L *ᵥ xτ) = xτ ⬝ᵥ ((Lᵀ * M) *ᵥ uτ) := by
      rw [dotProduct_comm, mulVec_dotProduct_mulVec]
    have heq11 : xτ ⬝ᵥ ((Lᵀ * L) *ᵥ xτ) =
        -(2 * (xτ ⬝ᵥ (X *ᵥ (A *ᵥ xτ))) + xτ ⬝ᵥ ((Cᵀ * C) *ᵥ xτ)) := by
      have := congrArg (fun N ↦ xτ ⬝ᵥ (N *ᵥ xτ)) h11
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
        hAx, hXAx] at this
      linarith
    have heq12 : xτ ⬝ᵥ ((Lᵀ * M) *ᵥ uτ) =
        -(xτ ⬝ᵥ (X *ᵥ (B *ᵥ uτ)) + xτ ⬝ᵥ ((Cᵀ * D) *ᵥ uτ)) := by
      have := congrArg (fun N ↦ xτ ⬝ᵥ (N *ᵥ uτ)) h12
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_neg,
        hXBu] at this
      linarith
    have heq22 : uτ ⬝ᵥ ((Mᵀ * M) *ᵥ uτ) = uτ ⬝ᵥ uτ - uτ ⬝ᵥ ((Dᵀ * D) *ᵥ uτ) := by
      have := congrArg (fun N ↦ uτ ⬝ᵥ (N *ᵥ uτ)) h22
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at this
      exact this.symm
    rw [hy_eq τ, Matrix.mulVec_add, dotProduct_add, add_dotProduct, dotProduct_add,
      dotProduct_add, add_dotProduct, dotProduct_add, dotProduct_add,
      mulVec_dotProduct_mulVec C C, mulVec_dotProduct_mulVec C D, hDC,
      mulVec_dotProduct_mulVec D D, mulVec_dotProduct_mulVec L L,
      mulVec_dotProduct_mulVec L M, hML, mulVec_dotProduct_mulVec M M,
      heq11, heq12, heq22]
    ring
  have hsq_nonneg : 0 ≤ (L *ᵥ xτ + M *ᵥ uτ) ⬝ᵥ (L *ᵥ xτ + M *ᵥ uτ) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith

/-- **Contractivity from the bounded-real Lur'e equations** (Section 3): for every trajectory
starting at `x(0) = 0` and every `t ≥ 0`, `∫_0^t ‖y(τ)‖² dτ ≤ ∫_0^t ‖u(τ)‖² dτ`. -/
theorem boundedRealLure_contractivity [Fintype n] [Fintype m] [DecidableEq m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hBR : IsBoundedRealLureSolution A B C D X L M)
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} (htraj : IsLTITrajectory A B C D x u y)
    (hx0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, y τ ⬝ᵥ y τ ≤ ∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ := by
  have hdiss := boundedRealLure_dissipation_inequality hBR htraj ht
  rw [isBoundedRealLureSolution_def] at hBR
  have hXt : 0 ≤ x t ⬝ᵥ (X *ᵥ x t) := by simpa using hBR.1.dotProduct_mulVec_nonneg (x t)
  rw [hx0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero] at hdiss
  linarith

private lemma map_ofReal_mul {p q r : Type*} [Fintype q]
    (A : Matrix p q ℝ) (B : Matrix q r ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- **Spectral factorization of the bounded-real characteristic function `Ψ(s)`**: if
`(X, L, M)` solves the bounded-real Lur'e equations, then
`Ψ(s) = I_m - G(-s)ᵀ G(s) = H(-s)ᵀ H(s)` whenever `s I_n - A` and `-s I_n - A` are invertible. -/
theorem boundedRealLure_spectralFactor_eq [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hBR : IsBoundedRealLureSolution A B C D X L M) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hns : IsUnit ((-s) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)) :
    boundedRealFun A B C D s = (transferFun A B L M (-s))ᵀ * transferFun A B L M s := by
  rw [isBoundedRealLureSolution_def] at hBR
  rcases hBR with ⟨hX_psd, h11, h12, h22⟩
  have hX_symm : X.IsSymm := hX_psd.isHermitian.isSymm
  have h21 : Bᵀ * X + Dᵀ * C = -(Mᵀ * L) := by
    have ht := congrArg Matrix.transpose h12
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg, hX_symm.eq] using ht
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  set Cc := C.map Complex.ofReal; set Dc := D.map Complex.ofReal
  set Xc := X.map Complex.ofReal; set Lc := L.map Complex.ofReal; set Mc := M.map Complex.ofReal
  set Rp := (s • (1 : Matrix n n ℂ) - Ac)⁻¹; set Rn := ((-s) • (1 : Matrix n n ℂ) - Ac)⁻¹
  have h11c : Ccᵀ * Cc + Lcᵀ * Lc =
      ((-s) • (1 : Matrix n n ℂ) - Acᵀ) * Xc + Xc * (s • (1 : Matrix n n ℂ) - Ac) := by
    have hm : Acᵀ * Xc + Xc * Ac + Ccᵀ * Cc = -(Lcᵀ * Lc) := by
      simpa [Ac, Cc, Xc, Lc, map_ofReal_mul, Matrix.map_add, Matrix.map_neg, Matrix.transpose_map]
        using congrArg (Matrix.map · Complex.ofReal) h11
    have hsum : Ccᵀ * Cc + Lcᵀ * Lc = -Acᵀ * Xc - Xc * Ac := by
      have : Acᵀ * Xc + Xc * Ac + (Ccᵀ * Cc + Lcᵀ * Lc) = 0 := by
        rw [← add_assoc, hm, neg_add_cancel]
      calc Ccᵀ * Cc + Lcᵀ * Lc
          = Acᵀ * Xc + Xc * Ac + (Ccᵀ * Cc + Lcᵀ * Lc) - Acᵀ * Xc - Xc * Ac := by abel
        _ = 0 - Acᵀ * Xc - Xc * Ac := by rw [this]
        _ = -Acᵀ * Xc - Xc * Ac := by rw [Matrix.neg_mul]; abel
    rw [hsum, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, neg_smul, Matrix.neg_mul]; abel
  have h12c : Ccᵀ * Dc + Lcᵀ * Mc = -(Xc * Bc) := by
    have hm : Xc * Bc + Ccᵀ * Dc = -(Lcᵀ * Mc) := by
      simpa [Bc, Cc, Dc, Xc, Lc, Mc, map_ofReal_mul, Matrix.map_add, Matrix.map_neg,
        Matrix.transpose_map] using congrArg (Matrix.map · Complex.ofReal) h12
    have h0 : Xc * Bc + (Ccᵀ * Dc + Lcᵀ * Mc) = 0 := by
      rw [← add_assoc, hm, neg_add_cancel]
    calc Ccᵀ * Dc + Lcᵀ * Mc
        = Xc * Bc + (Ccᵀ * Dc + Lcᵀ * Mc) - Xc * Bc := by abel
      _ = -(Xc * Bc) := by rw [h0, zero_sub]
  have h21c : Dcᵀ * Cc + Mcᵀ * Lc = -(Bcᵀ * Xc) := by
    have hm : Bcᵀ * Xc + Dcᵀ * Cc = -(Mcᵀ * Lc) := by
      simpa [Bc, Cc, Dc, Xc, Lc, Mc, map_ofReal_mul, Matrix.map_add, Matrix.map_neg,
        Matrix.transpose_map] using congrArg (Matrix.map · Complex.ofReal) h21
    have h0 : Bcᵀ * Xc + (Dcᵀ * Cc + Mcᵀ * Lc) = 0 := by
      rw [← add_assoc, hm, neg_add_cancel]
    calc Dcᵀ * Cc + Mcᵀ * Lc
        = Bcᵀ * Xc + (Dcᵀ * Cc + Mcᵀ * Lc) - Bcᵀ * Xc := by abel
      _ = -(Bcᵀ * Xc) := by rw [h0, zero_sub]
  have h22c : Dcᵀ * Dc + Mcᵀ * Mc = (1 : Matrix m m ℂ) := by
    have hm : (1 : Matrix m m ℂ) - Dcᵀ * Dc = Mcᵀ * Mc := by
      simpa [Dc, Mc, map_ofReal_mul, Matrix.map_sub, Matrix.map_one, Matrix.transpose_map]
        using congrArg (Matrix.map · Complex.ofReal) h22
    rw [← hm, add_sub_cancel]
  have hRp : (s • (1 : Matrix n n ℂ) - Ac) * Rp = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hs)
  have hRnT : Rnᵀ * ((-s) • (1 : Matrix n n ℂ) - Acᵀ) = 1 := by
    simpa [Rn, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one] using congrArg Matrix.transpose
        (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hns))
  have hmid : Rnᵀ * (Ccᵀ * Cc + Lcᵀ * Lc) * Rp = Xc * Rp + Rnᵀ * Xc := by
    rw [h11c, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rnᵀ, hRnT, Matrix.one_mul, hRp, Matrix.mul_one]
  suffices hsum :
      (transferFun A B C D (-s))ᵀ * transferFun A B C D s +
        (transferFun A B L M (-s))ᵀ * transferFun A B L M s = (1 : Matrix m m ℂ) by
    rw [boundedRealFun_def]
    calc (1 : Matrix m m ℂ) - (transferFun A B C D (-s))ᵀ * transferFun A B C D s
        = (transferFun A B C D (-s))ᵀ * transferFun A B C D s +
            (transferFun A B L M (-s))ᵀ * transferFun A B L M s -
            (transferFun A B C D (-s))ᵀ * transferFun A B C D s := by rw [hsum]
      _ = (transferFun A B L M (-s))ᵀ * transferFun A B L M s := by abel
  rw [transferFun_eq, transferFun_eq, transferFun_eq, transferFun_eq]
  change (Cc * Rn * Bc + Dc)ᵀ * (Cc * Rp * Bc + Dc) +
    (Lc * Rn * Bc + Mc)ᵀ * (Lc * Rp * Bc + Mc) = (1 : Matrix m m ℂ)
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]
  have hT1 : Bcᵀ * (Rnᵀ * (Ccᵀ * (Cc * (Rp * Bc)))) + Bcᵀ * (Rnᵀ * (Lcᵀ * (Lc * (Rp * Bc)))) =
      Bcᵀ * (Xc * (Rp * Bc)) + Bcᵀ * (Rnᵀ * (Xc * Bc)) := by
    have hcomb : Bcᵀ * (Rnᵀ * (Ccᵀ * (Cc * (Rp * Bc)))) +
        Bcᵀ * (Rnᵀ * (Lcᵀ * (Lc * (Rp * Bc)))) =
        Bcᵀ * ((Rnᵀ * (Ccᵀ * Cc + Lcᵀ * Lc) * Rp) * Bc) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [hcomb, hmid]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have hT2 : Bcᵀ * (Rnᵀ * (Ccᵀ * Dc)) + Bcᵀ * (Rnᵀ * (Lcᵀ * Mc)) =
      -(Bcᵀ * (Rnᵀ * (Xc * Bc))) := by
    have hcomb : Bcᵀ * (Rnᵀ * (Ccᵀ * Dc)) + Bcᵀ * (Rnᵀ * (Lcᵀ * Mc)) =
        Bcᵀ * (Rnᵀ * (Ccᵀ * Dc + Lcᵀ * Mc)) := by
      simp only [Matrix.mul_add]
    rw [hcomb, h12c, Matrix.mul_neg, Matrix.mul_neg]
  have hT3 : Dcᵀ * (Cc * (Rp * Bc)) + Mcᵀ * (Lc * (Rp * Bc)) = -(Bcᵀ * (Xc * (Rp * Bc))) := by
    have hcomb : Dcᵀ * (Cc * (Rp * Bc)) + Mcᵀ * (Lc * (Rp * Bc)) =
        (Dcᵀ * Cc + Mcᵀ * Lc) * (Rp * Bc) := by
      simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [hcomb, h21c, Matrix.neg_mul, Matrix.mul_assoc]
  calc
    Bcᵀ * (Rnᵀ * (Ccᵀ * (Cc * (Rp * Bc)))) + Dcᵀ * (Cc * (Rp * Bc)) +
        (Bcᵀ * (Rnᵀ * (Ccᵀ * Dc)) + Dcᵀ * Dc) +
      (Bcᵀ * (Rnᵀ * (Lcᵀ * (Lc * (Rp * Bc)))) + Mcᵀ * (Lc * (Rp * Bc)) +
        (Bcᵀ * (Rnᵀ * (Lcᵀ * Mc)) + Mcᵀ * Mc))
      = (Bcᵀ * (Rnᵀ * (Ccᵀ * (Cc * (Rp * Bc)))) + Bcᵀ * (Rnᵀ * (Lcᵀ * (Lc * (Rp * Bc))))) +
        (Bcᵀ * (Rnᵀ * (Ccᵀ * Dc)) + Bcᵀ * (Rnᵀ * (Lcᵀ * Mc))) +
        (Dcᵀ * (Cc * (Rp * Bc)) + Mcᵀ * (Lc * (Rp * Bc))) +
        (Dcᵀ * Dc + Mcᵀ * Mc) := by abel
    _ = (Bcᵀ * (Xc * (Rp * Bc)) + Bcᵀ * (Rnᵀ * (Xc * Bc))) +
        -(Bcᵀ * (Rnᵀ * (Xc * Bc))) + -(Bcᵀ * (Xc * (Rp * Bc))) + (1 : Matrix m m ℂ) := by
        rw [hT1, hT2, hT3, h22c]
    _ = (1 : Matrix m m ℂ) := by abel

private lemma transferFun_transpose_neg_imag_eq_conjTranspose [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix k n ℝ) (D : Matrix k m ℝ) (ω : ℝ) :
    (transferFun A B C D (-(I * (ω : ℂ))))ᵀ = (transferFun A B C D (I * (ω : ℂ)))ᴴ := by
  rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.conjTranspose_add,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
    Matrix.transpose_sub, Matrix.conjTranspose_sub,
    Matrix.transpose_smul, Matrix.conjTranspose_smul,
    Matrix.transpose_one, Matrix.conjTranspose_one]
  have hstar_s : star (I * (ω : ℂ)) = -(I * (ω : ℂ)) := by simp [mul_comm]
  have hA : (A.map Complex.ofReal)ᴴ = (A.map Complex.ofReal)ᵀ := by ext i j; simp
  have hB : (B.map Complex.ofReal)ᴴ = (B.map Complex.ofReal)ᵀ := by ext i j; simp
  have hC : (C.map Complex.ofReal)ᴴ = (C.map Complex.ofReal)ᵀ := by ext i j; simp
  have hD : (D.map Complex.ofReal)ᴴ = (D.map Complex.ofReal)ᵀ := by ext i j; simp
  rw [hstar_s, hA, hB, hC, hD]

/-- A Hurwitz-stable system admitting a bounded-real Lur'e solution is bounded real (`Ψ(iω) ≥ 0`
for all `ω : ℝ`). -/
theorem isBoundedReal_of_isBoundedRealLureSolution [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype k]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    (hA : A.IsHurwitzStable) (hBR : IsBoundedRealLureSolution A B C D X L M) :
    IsBoundedReal A B C D := by
  rw [isBoundedReal_def]
  intro ω
  have hfac := boundedRealLure_spectralFactor_eq hBR
    (isUnit_resolvent_of_isHurwitzStable hA (s := I * (ω : ℂ)) (by simp))
    (isUnit_resolvent_of_isHurwitzStable hA (s := -(I * (ω : ℂ))) (by simp))
  rw [hfac, transferFun_transpose_neg_imag_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Bounded Real Lemma equivalence** (Section 3): for a minimal, Hurwitz-stable LTI system
`(A, B, C, D)`, bounded realness `Ψ(iω) ≥ 0` is equivalent to the existence of a symmetric
positive definite solution `X > 0` and `(L, M)` solving the bounded-real Lur'e equations. -/
theorem isBoundedReal_iff_exists_isBoundedRealLureSolution
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) :
    IsBoundedReal A B C D ↔
      ∃ (X : Matrix n n ℝ) (L : Matrix (n ⊕ m) n ℝ) (M : Matrix (n ⊕ m) m ℝ),
        X.PosDef ∧ IsBoundedRealLureSolution A B C D X L M :=
  ⟨fun hbr ↦ exists_posDef_isBoundedRealLureSolution hA hmin D hbr,
    fun ⟨_, _, _, _, hBR⟩ ↦ isBoundedReal_of_isBoundedRealLureSolution hA hBR⟩

/-- **Unconditional bounded-real spectral factorization** (Section 3): for any minimal,
Hurwitz-stable, bounded-real system `(A, B, C, D)`, there exist `X > 0` and a spectral factor
`(A, B, L, M)` solving the bounded-real Lur'e equations with
`Ψ(s) = H(-s)ᵀ H(s)` whenever `s I_n - A` and `-s I_n - A` are invertible. -/
theorem exists_boundedReal_spectralFactor
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hbr : IsBoundedReal A B C D) :
    ∃ (X : Matrix n n ℝ) (L : Matrix (n ⊕ m) n ℝ) (M : Matrix (n ⊕ m) m ℝ),
      X.PosDef ∧ IsBoundedRealLureSolution A B C D X L M ∧
      ∀ s : ℂ, IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal) →
        IsUnit ((-s) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) →
        boundedRealFun A B C D s = (transferFun A B L M (-s))ᵀ * transferFun A B L M s := by
  obtain ⟨X, L, M, hX, hBR⟩ := exists_posDef_isBoundedRealLureSolution hA hmin D hbr
  exact ⟨X, L, M, hX, hBR, fun _ hs hns ↦ boundedRealLure_spectralFactor_eq hBR hs hns⟩

/-- **Unconditional bounded-real quadratic dissipation inequality** (Section 3): for any minimal,
Hurwitz-stable, bounded-real system `(A, B, C, D)`, there exists `X > 0` such that every LTI
trajectory `(x, u, y)` satisfies
`(1/2) (x(t₁)ᵀ X x(t₁) - x(t₀)ᵀ X x(t₀)) + (1/2) ∫_{t₀}^{t₁} ‖y‖² ≤ (1/2) ∫_{t₀}^{t₁} ‖u‖²`. -/
theorem boundedReal_dissipation_inequality
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hbr : IsBoundedReal A B C D) :
    ∃ X : Matrix n n ℝ, X.PosDef ∧
      ∀ {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ}, IsLTITrajectory A B C D x u y →
        ∀ {t₀ t₁ : ℝ}, t₀ ≤ t₁ →
          (1 / 2 : ℝ) * (x t₁ ⬝ᵥ (X *ᵥ x t₁)) - (1 / 2 : ℝ) * (x t₀ ⬝ᵥ (X *ᵥ x t₀)) +
              (1 / 2 : ℝ) * ∫ τ in t₀..t₁, y τ ⬝ᵥ y τ ≤
            (1 / 2 : ℝ) * ∫ τ in t₀..t₁, u τ ⬝ᵥ u τ := by
  obtain ⟨X, _, _, hX, hBR⟩ := exists_posDef_isBoundedRealLureSolution hA hmin D hbr
  exact ⟨X, hX, fun {_ _ _} htraj {_ _} ht ↦ boundedRealLure_dissipation_inequality hBR htraj ht⟩

/-- **Unconditional bounded-real contractivity** (Section 3): for any minimal, Hurwitz-stable,
bounded-real system `(A, B, C, D)`, every trajectory starting at `x(0) = 0` satisfies
`∫_0^t ‖y(τ)‖² dτ ≤ ∫_0^t ‖u(τ)‖² dτ` for all `t ≥ 0`. -/
theorem boundedReal_contractivity
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hbr : IsBoundedReal A B C D)
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} (htraj : IsLTITrajectory A B C D x u y)
    (hx0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∫ τ in (0 : ℝ)..t, y τ ⬝ᵥ y τ ≤ ∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ := by
  obtain ⟨_, _, _, _, hBR⟩ := exists_posDef_isBoundedRealLureSolution hA hmin D hbr
  exact boundedRealLure_contractivity hBR htraj hx0 ht

/-- **Unconditional bounded-real contractivity along the Duhamel trajectory** (Section 3): for any
minimal, Hurwitz-stable, bounded-real system `(A, B, C, D)` and any continuous input `u`, the
zero-initial-state Duhamel trajectory `(x, u, y)` satisfies `x(0) = 0`, `IsLTITrajectory`, and
`∫_0^t ‖y(τ)‖² dτ ≤ ∫_0^t ‖u(τ)‖² dτ` for all `t ≥ 0`. -/
theorem duhamelState_boundedReal_contractivity
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hbr : IsBoundedReal A B C D)
    {u : ℝ → m → ℝ} (hu : Continuous u) :
    let x := duhamelState A B 0 u
    let y := fun τ ↦ C *ᵥ x τ + D *ᵥ u τ
    x 0 = 0 ∧ IsLTITrajectory A B C D x u y ∧
      ∀ t : ℝ, 0 ≤ t → ∫ τ in (0 : ℝ)..t, y τ ⬝ᵥ y τ ≤ ∫ τ in (0 : ℝ)..t, u τ ⬝ᵥ u τ := by
  intro x y
  have hx0 : x 0 = 0 := duhamelState_zero A B 0 u
  have htraj : IsLTITrajectory A B C D x u y := duhamelState_isLTITrajectory A B C D 0 hu
  exact ⟨hx0, htraj, fun _ ht ↦ boundedReal_contractivity hA hmin D hbr htraj hx0 ht⟩

/-- **Möbius identity 1** (Section 3, line 856): if `I_m - Ğ(s)` is invertible and
`G = M(Ğ)`, then `G(s) + I_m` is invertible with `(G(s) + I_m)⁻¹ = (1/2) (I_m - Ğ(s))`. -/
theorem moebiusTransform_add_one_inv [Fintype m] [DecidableEq m]
    (Gbreve : ℂ → Matrix m m ℂ) {s : ℂ} (hu : IsUnit ((1 : Matrix m m ℂ) - Gbreve s)) :
    IsUnit (moebiusTransform Gbreve s + (1 : Matrix m m ℂ)) ∧
      (moebiusTransform Gbreve s + (1 : Matrix m m ℂ))⁻¹ =
        (1 / 2 : ℂ) • ((1 : Matrix m m ℂ) - Gbreve s) := by
  set M := (1 : Matrix m m ℂ) - Gbreve s
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  have hM_mul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  have hadd : moebiusTransform Gbreve s + (1 : Matrix m m ℂ) = (2 : ℂ) • M⁻¹ := by
    rw [moebiusTransform_def]
    calc M⁻¹ * (1 + Gbreve s) + 1
        = M⁻¹ * (1 + Gbreve s) + M⁻¹ * M := by rw [hM_mul']
      _ = M⁻¹ * ((1 + Gbreve s) + (1 - Gbreve s)) := by rw [← Matrix.mul_add]
      _ = M⁻¹ * ((2 : ℂ) • (1 : Matrix m m ℂ)) := by
          congr 1; ext i j; simp; ring
      _ = (2 : ℂ) • M⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hprod : (moebiusTransform Gbreve s + (1 : Matrix m m ℂ)) * ((1 / 2 : ℂ) • M) = 1 := by
    rw [hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM_mul']
    norm_num
  have hprod' : ((1 / 2 : ℂ) • M) * (moebiusTransform Gbreve s + (1 : Matrix m m ℂ)) = 1 := by
    rw [hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hM_mul]
    norm_num
  refine ⟨⟨⟨_, (1 / 2 : ℂ) • M, hprod, hprod'⟩, rfl⟩, ?_⟩
  exact Matrix.inv_eq_right_inv hprod

/-- **Möbius inversion identity** (Section 3, line 856): if `I_m - Ğ(s)` is invertible, then
`M⁻¹(M(Ğ))(s) = Ğ(s)`. -/
theorem moebiusTransformInv_moebiusTransform [Fintype m] [DecidableEq m]
    (Gbreve : ℂ → Matrix m m ℂ) {s : ℂ} (hu : IsUnit ((1 : Matrix m m ℂ) - Gbreve s)) :
    moebiusTransformInv (moebiusTransform Gbreve) s = Gbreve s := by
  set M := (1 : Matrix m m ℂ) - Gbreve s
  have hM_mul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  have hinv := (moebiusTransform_add_one_inv Gbreve hu).2
  have hsub : moebiusTransform Gbreve s - (1 : Matrix m m ℂ) = (2 : ℂ) • (M⁻¹ * Gbreve s) := by
    rw [moebiusTransform_def]
    calc M⁻¹ * (1 + Gbreve s) - 1
        = M⁻¹ * (1 + Gbreve s) - M⁻¹ * M := by rw [hM_mul']
      _ = M⁻¹ * ((1 + Gbreve s) - (1 - Gbreve s)) := by rw [← Matrix.mul_sub]
      _ = M⁻¹ * ((2 : ℂ) • Gbreve s) := by congr 1; ext i j; simp; ring
      _ = (2 : ℂ) • (M⁻¹ * Gbreve s) := by rw [Matrix.mul_smul]
  have hcomm : Gbreve s * M = M * Gbreve s := by
    simp only [M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  rw [moebiusTransformInv_def, hinv, hsub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have htwo : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [htwo, one_smul, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hM_mul', Matrix.one_mul]

/-- **Exact Möbius difference identity** (Section 3, eq. (858)):
if `I_m - Ğ(s)` and `I_m - Ğ̂(s)` are invertible, then
`Ğ(s) - Ğ̂(s) = (1/2) • ((I_m - Ğ̂(s)) * (M(Ğ)(s) - M(Ğ̂)(s)) * (I_m - Ğ(s)))`. -/
theorem moebiusTransform_sub_eq [Fintype m] [DecidableEq m]
    (Gbreve Gbrhat : ℂ → Matrix m m ℂ) {s : ℂ}
    (hu : IsUnit ((1 : Matrix m m ℂ) - Gbreve s))
    (huhat : IsUnit ((1 : Matrix m m ℂ) - Gbrhat s)) :
    Gbreve s - Gbrhat s =
      (1 / 2 : ℂ) • (((1 : Matrix m m ℂ) - Gbrhat s) *
        (moebiusTransform Gbreve s - moebiusTransform Gbrhat s) *
        ((1 : Matrix m m ℂ) - Gbreve s)) := by
  set M := (1 : Matrix m m ℂ) - Gbreve s
  set Mh := (1 : Matrix m m ℂ) - Gbrhat s
  have hM_comm : (1 + Gbreve s) * M = M * (1 + Gbreve s) := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have hM_mul' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hu)
  have hMh_mul : Mh * Mh⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Mh ((Matrix.isUnit_iff_isUnit_det Mh).mp huhat)
  have hG_right : moebiusTransform Gbreve s * M = (1 : Matrix m m ℂ) + Gbreve s := by
    rw [moebiusTransform_def, Matrix.mul_assoc, hM_comm, ← Matrix.mul_assoc, hM_mul',
      Matrix.one_mul]
  have hGhat_left : Mh * moebiusTransform Gbrhat s = (1 : Matrix m m ℂ) + Gbrhat s := by
    rw [moebiusTransform_def, ← Matrix.mul_assoc, hMh_mul, Matrix.one_mul]
  have hexpand : Mh * (moebiusTransform Gbreve s - moebiusTransform Gbrhat s) * M =
      (2 : ℂ) • (Gbreve s - Gbrhat s) := by
    calc Mh * (moebiusTransform Gbreve s - moebiusTransform Gbrhat s) * M
        = (Mh * moebiusTransform Gbreve s - Mh * moebiusTransform Gbrhat s) * M := by
            rw [Matrix.mul_sub Mh]
      _ = Mh * (moebiusTransform Gbreve s * M) - (Mh * moebiusTransform Gbrhat s) * M := by
            rw [Matrix.sub_mul, Matrix.mul_assoc]
      _ = Mh * (1 + Gbreve s) - (1 + Gbrhat s) * M := by rw [hG_right, hGhat_left]
      _ = (2 : ℂ) • (Gbreve s - Gbrhat s) := by
            simp only [M, Mh, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
              Matrix.one_mul, Matrix.mul_one, two_smul]
            abel
  rw [hexpand, smul_smul]
  norm_num

/-- **`H₂` error bound for Möbius-transformed systems** (Section 3, eq. (862)):
`‖Ğ - Ğ̂‖_{H₂} ≤ (1/2) ‖I_m - Ğ̂‖_{H∞} ‖M(Ğ) - M(Ğ̂)‖_{H₂} ‖I_m - Ğ‖_{H∞}`. -/
theorem h2RightNorm_moebius_sub_le [Fintype m] [DecidableEq m]
    (Gbreve Gbrhat : ℂ → Matrix m m ℂ)
    (hu : ∀ s ∈ Complex.openRightHalfPlane, IsUnit ((1 : Matrix m m ℂ) - Gbreve s))
    (huhat : ∀ s ∈ Complex.openRightHalfPlane, IsUnit ((1 : Matrix m m ℂ) - Gbrhat s))
    (hL : BddAbove {x : ℝ | ∃ z ∈ Complex.openRightHalfPlane,
      x = l2OpNorm ((1 : Matrix m m ℂ) - Gbrhat z)})
    (hDiff : IsInH2Right (fun s ↦ moebiusTransform Gbreve s - moebiusTransform Gbrhat s))
    (hR : BddAbove {x : ℝ | ∃ z ∈ Complex.openRightHalfPlane,
      x = l2OpNorm ((1 : Matrix m m ℂ) - Gbreve z)}) :
    h2RightNorm (fun s ↦ Gbreve s - Gbrhat s) ≤
      (1 / 2 : ℝ) * hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
        h2RightNorm (fun s ↦ moebiusTransform Gbreve s - moebiusTransform Gbrhat s) *
        hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := by
  have heq : h2RightNorm (fun s ↦ Gbreve s - Gbrhat s) =
      h2RightNorm (fun s ↦ (1 / 2 : ℂ) • (((1 : Matrix m m ℂ) - Gbrhat s) *
        (moebiusTransform Gbreve s - moebiusTransform Gbrhat s) *
        ((1 : Matrix m m ℂ) - Gbreve s))) := by
    rw [h2RightNorm_def, h2RightNorm_def, h2RightNormSq_def, h2RightNormSq_def]
    congr 2; ext r
    refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ ?_
    have hint :
        ∫ ω : ℝ, frobNormSq (Gbreve ((σ : ℂ) + I * (ω : ℂ)) - Gbrhat ((σ : ℂ) + I * (ω : ℂ))) =
          ∫ ω : ℝ, frobNormSq ((1 / 2 : ℂ) • (((1 : Matrix m m ℂ) -
            Gbrhat ((σ : ℂ) + I * (ω : ℂ))) *
            (moebiusTransform Gbreve ((σ : ℂ) + I * (ω : ℂ)) -
              moebiusTransform Gbrhat ((σ : ℂ) + I * (ω : ℂ))) *
            ((1 : Matrix m m ℂ) - Gbreve ((σ : ℂ) + I * (ω : ℂ))))) :=
      integral_congr_ae (ae_of_all _ fun ω : ℝ ↦ by
        have hz : ((σ : ℂ) + I * (ω : ℂ)) ∈ Complex.openRightHalfPlane := by
          rw [Complex.mem_openRightHalfPlane_iff]; simp [hσ]
        exact congrArg frobNormSq (moebiusTransform_sub_eq Gbreve Gbrhat (hu _ hz) (huhat _ hz)))
    rw [hint]
  rw [heq, h2RightNorm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]
  have h3 := h2RightNorm_mul_three_le
    (L := fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s)
    (F := fun s ↦ moebiusTransform Gbreve s - moebiusTransform Gbrhat s)
    (R := fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) hL hDiff hR
  calc (1 / 2 : ℝ) * h2RightNorm (fun s ↦ ((1 : Matrix m m ℂ) - Gbrhat s) *
          (moebiusTransform Gbreve s - moebiusTransform Gbrhat s) *
          ((1 : Matrix m m ℂ) - Gbreve s))
      ≤ (1 / 2 : ℝ) * (hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
          h2RightNorm (fun s ↦ moebiusTransform Gbreve s - moebiusTransform Gbrhat s) *
          hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = (1 / 2 : ℝ) * hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
          h2RightNorm (fun s ↦ moebiusTransform Gbreve s - moebiusTransform Gbrhat s) *
          hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := by ring

/-- **Combined Möbius + Spectral-Factor `H₂` error bound** (Section 3, line 864): combining the
Möbius `H₂` bound with Theorem 3.1 (`thm_H2errorSpectralFactor`) bounds `‖Ğ - Ğ̂‖_{H₂}` in terms
of the spectral factor `H₂` error `‖H - H̃‖_{H₂}`. -/
theorem h2RightNorm_moebius_sub_le_spectralFactor {ntilde : Type*}
    [Fintype n] [DecidableEq n] [Fintype ntilde] [DecidableEq ntilde]
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {Gbreve Gbrhat : ℂ → Matrix m m ℂ}
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ}
    {Atilde : Matrix ntilde ntilde ℝ} {Btilde : Matrix ntilde m ℝ}
    {Ctilde : Matrix m ntilde ℝ} {Dtilde : Matrix m m ℝ}
    {Xtilde : Matrix ntilde ntilde ℝ} {Ltilde : Matrix k ntilde ℝ} {Mtilde : Matrix k m ℝ}
    (hGeq : ∀ s ∈ Complex.openRightHalfPlane, moebiusTransform Gbreve s = transferFun A B C D s)
    (hGheq : ∀ s ∈ Complex.openRightHalfPlane,
      moebiusTransform Gbrhat s = transferFun Atilde Btilde Ctilde Dtilde s)
    (hu : ∀ s ∈ Complex.openRightHalfPlane, IsUnit ((1 : Matrix m m ℂ) - Gbreve s))
    (huhat : ∀ s ∈ Complex.openRightHalfPlane, IsUnit ((1 : Matrix m m ℂ) - Gbrhat s))
    (hL : BddAbove {x : ℝ | ∃ z ∈ Complex.openRightHalfPlane,
      x = l2OpNorm ((1 : Matrix m m ℂ) - Gbrhat z)})
    (hR : BddAbove {x : ℝ | ∃ z ∈ Complex.openRightHalfPlane,
      x = l2OpNorm ((1 : Matrix m m ℂ) - Gbreve z)})
    (hA : A.IsHurwitzStable) (hAtilde : Atilde.IsHurwitzStable)
    (hSF : IsSpectralFactor A B C D X L M)
    (hSFtilde : IsSpectralFactor Atilde Btilde Ctilde Dtilde Xtilde Ltilde Mtilde)
    (hG : IsInH2Right (fun s ↦ transferFun A B C D s -
      transferFun Atilde Btilde Ctilde Dtilde s))
    (hH : IsInH2Right (fun s ↦ transferFun A B L M s -
      transferFun Atilde Btilde Ltilde Mtilde s)) :
    h2RightNorm (fun s ↦ Gbreve s - Gbrhat s) ≤
      (1 / (2 * Real.sqrt 2)) *
        hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
        (lInfImagNorm (fun s ↦ (transferFun A B L M (-s))ᵀ) +
          lInfImagNorm (transferFun Atilde Btilde Ltilde Mtilde)) *
        h2RightNorm (fun s ↦ transferFun A B L M s -
          transferFun Atilde Btilde Ltilde Mtilde s) *
        hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := by
  have heq_sub : h2RightNorm (fun s ↦ Gbreve s - Gbrhat s) =
      h2RightNorm (fun s ↦ (1 / 2 : ℂ) • (((1 : Matrix m m ℂ) - Gbrhat s) *
        (transferFun A B C D s - transferFun Atilde Btilde Ctilde Dtilde s) *
        ((1 : Matrix m m ℂ) - Gbreve s))) := by
    rw [h2RightNorm_def, h2RightNorm_def, h2RightNormSq_def, h2RightNormSq_def]
    congr 2; ext r
    refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ ?_
    have hint :
        ∫ ω : ℝ, frobNormSq (Gbreve ((σ : ℂ) + I * (ω : ℂ)) - Gbrhat ((σ : ℂ) + I * (ω : ℂ))) =
          ∫ ω : ℝ, frobNormSq ((1 / 2 : ℂ) • (((1 : Matrix m m ℂ) -
            Gbrhat ((σ : ℂ) + I * (ω : ℂ))) *
            (transferFun A B C D ((σ : ℂ) + I * (ω : ℂ)) -
              transferFun Atilde Btilde Ctilde Dtilde ((σ : ℂ) + I * (ω : ℂ))) *
            ((1 : Matrix m m ℂ) - Gbreve ((σ : ℂ) + I * (ω : ℂ))))) :=
      integral_congr_ae (ae_of_all _ fun ω : ℝ ↦ by
        have hz : ((σ : ℂ) + I * (ω : ℂ)) ∈ Complex.openRightHalfPlane := by
          rw [Complex.mem_openRightHalfPlane_iff]; simp [hσ]
        exact congrArg frobNormSq (by
          rw [moebiusTransform_sub_eq Gbreve Gbrhat (hu _ hz) (huhat _ hz), hGeq _ hz,
            hGheq _ hz]))
    rw [hint]
  have hstep1 : h2RightNorm (fun s ↦ Gbreve s - Gbrhat s) ≤
      (1 / 2 : ℝ) * hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
        h2RightNorm (fun s ↦ transferFun A B C D s - transferFun Atilde Btilde Ctilde Dtilde s) *
        hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := by
    rw [heq_sub, h2RightNorm_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    have h3 := h2RightNorm_mul_three_le
      (L := fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s)
      (F := fun s ↦ transferFun A B C D s - transferFun Atilde Btilde Ctilde Dtilde s)
      (R := fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) hL hG hR
    linarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  have hstep2 := thm_H2errorSpectralFactor hA hAtilde hSF hSFtilde hG hH
  have hLnn := hInfRightNorm_nonneg (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s)
  have hRnn := hInfRightNorm_nonneg (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s)
  calc h2RightNorm (fun s ↦ Gbreve s - Gbrhat s)
      ≤ (1 / 2 : ℝ) * hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
          h2RightNorm (fun s ↦ transferFun A B C D s - transferFun Atilde Btilde Ctilde Dtilde s) *
          hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := hstep1
    _ ≤ (1 / 2 : ℝ) * hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
          ((1 / Real.sqrt 2) *
            (lInfImagNorm (fun s ↦ (transferFun A B L M (-s))ᵀ) +
              lInfImagNorm (transferFun Atilde Btilde Ltilde Mtilde)) *
            h2RightNorm (fun s ↦ transferFun A B L M s -
              transferFun Atilde Btilde Ltilde Mtilde s)) *
          hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := by
        gcongr
    _ = (1 / (2 * Real.sqrt 2)) *
          hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbrhat s) *
          (lInfImagNorm (fun s ↦ (transferFun A B L M (-s))ᵀ) +
            lInfImagNorm (transferFun Atilde Btilde Ltilde Mtilde)) *
          h2RightNorm (fun s ↦ transferFun A B L M s -
            transferFun Atilde Btilde Ltilde Mtilde s) *
          hInfRightNorm (fun s ↦ (1 : Matrix m m ℂ) - Gbreve s) := by ring

end BoundedRealMoebius

/-! ### 3. Passive Linear Poroelasticity pH Descriptor Model (Section 4.2) -/

section LinearPoroelasticity

variable {nu np mf mg : Type*}

/-- The 3-block state index type `(nu ⊕ nu) ⊕ np` for the linear poroelasticity state vector
`x = [w_h; u_h; p_h]` (Section 4.2). -/
abbrev PoroState (nu np : Type*) := (nu ⊕ nu) ⊕ np

/-- The mass / energy matrix `E = blkdiag(ρ M_u, K_u, (1/M) M_p)` of the linear poroelasticity
generalized pH model (Section 4.2). -/
def poroE (ρ M : ℝ) (Mu Ku : Matrix nu nu ℝ) (Mp : Matrix np np ℝ) :
    Matrix (PoroState nu np) (PoroState nu np) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks (ρ • Mu) 0 0 Ku) 0 0 ((1 / M) • Mp)

theorem poroE_def (ρ M : ℝ) (Mu Ku : Matrix nu nu ℝ) (Mp : Matrix np np ℝ) :
    poroE ρ M Mu Ku Mp =
      Matrix.fromBlocks (Matrix.fromBlocks (ρ • Mu) 0 0 Ku) 0 0 ((1 / M) • Mp) := by rfl

/-- The skew-symmetric interconnection matrix `J` of the linear poroelasticity model
(Section 4.2). -/
def poroJ (α : ℝ) (Ku : Matrix nu nu ℝ) (Dcoup : Matrix np nu ℝ) :
    Matrix (PoroState nu np) (PoroState nu np) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 (-Ku) Ku 0)
    (Matrix.fromRows (α • Dcoupᵀ) 0)
    (Matrix.fromCols (-(α • Dcoup)) 0)
    0

theorem poroJ_def (α : ℝ) (Ku : Matrix nu nu ℝ) (Dcoup : Matrix np nu ℝ) :
    poroJ α Ku Dcoup =
      Matrix.fromBlocks
        (Matrix.fromBlocks 0 (-Ku) Ku 0)
        (Matrix.fromRows (α • Dcoupᵀ) 0)
        (Matrix.fromCols (-(α • Dcoup)) 0)
        0 := by rfl

/-- The undamped dissipation matrix `R = blkdiag(0, 0, (κ/ν) K_p)` of the linear poroelasticity
model (Section 4.2). -/
def poroR (nu : Type*) (κ ν : ℝ) (Kp : Matrix np np ℝ) :
    Matrix (PoroState nu np) (PoroState nu np) ℝ :=
  Matrix.fromBlocks 0 0 0 ((κ / ν) • Kp)

theorem poroR_def (nu : Type*) (κ ν : ℝ) (Kp : Matrix np np ℝ) :
    poroR nu κ ν Kp = Matrix.fromBlocks 0 0 0 ((κ / ν) • Kp) := by rfl

/-- The artificially damped dissipation matrix `R_η = R + η I` of the linear poroelasticity model
(Section 4.2, line 1011). -/
def poroRDamped (nu : Type*) [DecidableEq nu] [DecidableEq np] (κ ν η : ℝ) (Kp : Matrix np np ℝ) :
    Matrix (PoroState nu np) (PoroState nu np) ℝ :=
  poroR nu κ ν Kp + η • (1 : Matrix (PoroState nu np) (PoroState nu np) ℝ)

theorem poroRDamped_def (nu : Type*) [DecidableEq nu] [DecidableEq np] (κ ν η : ℝ)
    (Kp : Matrix np np ℝ) :
    poroRDamped nu κ ν η Kp =
      poroR nu κ ν Kp + η • (1 : Matrix (PoroState nu np) (PoroState nu np) ℝ) := by rfl

/-- The input matrix `B` of the linear poroelasticity model (Section 4.2). -/
def poroB (Bf : Matrix nu mf ℝ) (Bg : Matrix np mg ℝ) :
    Matrix (PoroState nu np) (mf ⊕ mg) ℝ :=
  Matrix.fromBlocks (Matrix.fromRows Bf 0) 0 0 Bg

theorem poroB_def (Bf : Matrix nu mf ℝ) (Bg : Matrix np mg ℝ) :
    poroB Bf Bg = Matrix.fromBlocks (Matrix.fromRows Bf 0) 0 0 Bg := by rfl

private lemma fromBlocks_posDef_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hA.isHermitian.isSymm.eq, hD.isHermitian.isSymm.eq]
  · let x₁ : α → ℝ := x ∘ Sum.inl
    let x₂ : β → ℝ := x ∘ Sum.inr
    have hx_eq : x = Sum.elim x₁ x₂ := by ext (i | j) <;> rfl
    have hdot : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
        x₁ ⬝ᵥ (A *ᵥ x₁) + x₂ ⬝ᵥ (D *ᵥ x₂) := by
      rw [hx_eq, star_trivial, Matrix.fromBlocks_mulVec]
      simp [sumElim_dotProduct_sumElim]
    rw [hdot]
    have hnn₁ : 0 ≤ x₁ ⬝ᵥ (A *ᵥ x₁) := by simpa using hA.posSemidef.dotProduct_mulVec_nonneg x₁
    have hnn₂ : 0 ≤ x₂ ⬝ᵥ (D *ᵥ x₂) := by simpa using hD.posSemidef.dotProduct_mulVec_nonneg x₂
    by_cases h1 : x₁ = 0
    · have h2 : x₂ ≠ 0 := by
        intro h2; apply hx; rw [hx_eq, h1, h2]; ext (i | j) <;> rfl
      have hpos₂ : 0 < x₂ ⬝ᵥ (D *ᵥ x₂) := by simpa using hD.dotProduct_mulVec_pos h2
      linarith
    · have hpos₁ : 0 < x₁ ⬝ᵥ (A *ᵥ x₁) := by simpa using hA.dotProduct_mulVec_pos h1
      linarith

private lemma fromBlocks_posSemidef_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hA.isHermitian.isSymm.eq, hD.isHermitian.isSymm.eq]
  · let x₁ : α → ℝ := x ∘ Sum.inl
    let x₂ : β → ℝ := x ∘ Sum.inr
    have hx_eq : x = Sum.elim x₁ x₂ := by ext (i | j) <;> rfl
    rw [hx_eq, star_trivial, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim]
    exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg x₁)
      (by simpa using hD.dotProduct_mulVec_nonneg x₂)

/-- The mass / energy matrix `E` of the linear poroelasticity model is symmetric positive definite
whenever `ρ > 0`, `M > 0`, and `M_u, K_u, M_p` are symmetric positive definite. -/
theorem poroE_posDef [Finite nu] [Finite np] {ρ M : ℝ}
    {Mu Ku : Matrix nu nu ℝ} {Mp : Matrix np np ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hMu : Mu.PosDef) (hKu : Ku.PosDef) (hMp : Mp.PosDef) :
    (poroE ρ M Mu Ku Mp).PosDef := by
  rw [poroE_def]
  exact fromBlocks_posDef_diag (fromBlocks_posDef_diag (hMu.smul hρ) hKu)
    (hMp.smul (one_div_pos.mpr hM))

/-- The interconnection matrix `J` of the linear poroelasticity model is skew-symmetric whenever
`K_u` is symmetric. -/
theorem poroJ_skew {α : ℝ} {Ku : Matrix nu nu ℝ} (hKu : Ku.IsSymm) (Dcoup : Matrix np nu ℝ) :
    (poroJ α Ku Dcoup)ᵀ = -poroJ α Ku Dcoup := by
  rw [poroJ_def]
  ext ((i | i) | i) ((j | j) | j) <;> simp [hKu.apply]

/-- The undamped dissipation matrix `R` of the linear poroelasticity model is symmetric positive
semidefinite whenever `κ > 0`, `ν > 0`, and `K_p ≥ 0`. -/
theorem poroR_posSemidef (nu : Type*) [Finite nu] [Finite np] {κ ν : ℝ} {Kp : Matrix np np ℝ}
    (hκ : 0 < κ) (hν : 0 < ν) (hKp : Kp.PosSemidef) :
    (poroR nu κ ν Kp).PosSemidef := by
  rw [poroR_def]
  exact fromBlocks_posSemidef_diag Matrix.PosSemidef.zero (hKp.smul (div_pos hκ hν).le)

/-- The damped dissipation matrix `R + η I` is symmetric positive semidefinite for `η ≥ 0`. -/
theorem poroRDamped_posSemidef (nu : Type*) [Finite nu] [DecidableEq nu] [Finite np]
    [DecidableEq np] {κ ν η : ℝ} {Kp : Matrix np np ℝ}
    (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 ≤ η) (hKp : Kp.PosSemidef) :
    (poroRDamped nu κ ν η Kp).PosSemidef := by
  rw [poroRDamped_def]
  exact (poroR_posSemidef nu hκ hν hKp).add (Matrix.PosSemidef.one.smul hη)

/-- The damped dissipation matrix `R + η I` is symmetric positive definite for `η > 0`. -/
theorem poroRDamped_posDef (nu : Type*) [Finite nu] [DecidableEq nu] [Finite np] [DecidableEq np]
    {κ ν η : ℝ} {Kp : Matrix np np ℝ}
    (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 < η) (hKp : Kp.PosSemidef) :
    (poroRDamped nu κ ν η Kp).PosDef := by
  rw [poroRDamped_def]
  exact (Matrix.PosDef.one.smul hη).posSemidef_add (poroR_posSemidef nu hκ hν hKp)

/-- Under the coordinate transformation `z = E x` (`Q = E⁻¹`), the artificially damped linear
poroelasticity system `((J - (R + η I)) E⁻¹, B, Bᵀ E⁻¹, 0)` is a standard port-Hamiltonian
representation (Section 4.2, line 1026). -/
theorem poro_isPHRepresentation [Fintype nu] [DecidableEq nu] [Fintype np] [DecidableEq np]
    [Finite mf] [Finite mg]
    {ρ M κ ν α η : ℝ} {Mu Ku : Matrix nu nu ℝ} {Mp Kp : Matrix np np ℝ}
    {Dcoup : Matrix np nu ℝ} {Bf : Matrix nu mf ℝ} {Bg : Matrix np mg ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 ≤ η)
    (hMu : Mu.PosDef) (hKu : Ku.PosDef) (hMp : Mp.PosDef) (hKp : Kp.PosSemidef) :
    let E := poroE ρ M Mu Ku Mp
    let J := poroJ α Ku Dcoup
    let Rη := poroRDamped nu κ ν η Kp
    let B := poroB Bf Bg
    IsPHRepresentation ((J - Rη) * E⁻¹) B (Bᵀ * E⁻¹) 0 J Rη E⁻¹ B 0 0 0 := by
  intro E J Rη B
  have hE : E.PosDef := poroE_posDef hρ hM hMu hKu hMp
  have hJ : Jᵀ = -J := poroJ_skew hKu.isHermitian.isSymm Dcoup
  have hRη : Rη.PosSemidef := poroRDamped_posSemidef nu hκ hν hη hKp
  rw [isPHRepresentation_iff]
  refine ⟨hE.inv, rfl, (sub_zero B).symm, by simp, (add_zero 0).symm, ?_, ?_⟩
  · rw [Matrix.fromBlocks_transpose, Matrix.transpose_neg, Matrix.transpose_neg,
      Matrix.transpose_transpose, Matrix.transpose_zero, hJ]
    ext (i | j) (k | l) <;> simp
  · exact fromBlocks_posSemidef_diag hRη Matrix.PosSemidef.zero

/-- The coordinate-transformed linear poroelasticity model is port-Hamiltonian. -/
theorem poro_isPortHamiltonian [Fintype nu] [DecidableEq nu] [Fintype np] [DecidableEq np]
    [Finite mf] [Finite mg]
    {ρ M κ ν α η : ℝ} {Mu Ku : Matrix nu nu ℝ} {Mp Kp : Matrix np np ℝ}
    {Dcoup : Matrix np nu ℝ} {Bf : Matrix nu mf ℝ} {Bg : Matrix np mg ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 ≤ η)
    (hMu : Mu.PosDef) (hKu : Ku.PosDef) (hMp : Mp.PosDef) (hKp : Kp.PosSemidef) :
    let E := poroE ρ M Mu Ku Mp
    let J := poroJ α Ku Dcoup
    let Rη := poroRDamped nu κ ν η Kp
    let B := poroB Bf Bg
    IsPortHamiltonian ((J - Rη) * E⁻¹) B (Bᵀ * E⁻¹) 0 :=
  isPortHamiltonian_iff.mpr
    ⟨_, _, _, _, _, _, _, poro_isPHRepresentation hρ hM hκ hν hη hMu hKu hMp hKp⟩

/-- The coordinate-transformed linear poroelasticity model is passive with Hamiltonian storage
function `H(z) = (1/2) zᵀ E⁻¹ z`. -/
theorem poro_isPassive [Fintype nu] [DecidableEq nu] [Fintype np] [DecidableEq np]
    [Fintype mf] [Fintype mg]
    {ρ M κ ν α η : ℝ} {Mu Ku : Matrix nu nu ℝ} {Mp Kp : Matrix np np ℝ}
    {Dcoup : Matrix np nu ℝ} {Bf : Matrix nu mf ℝ} {Bg : Matrix np mg ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 ≤ η)
    (hMu : Mu.PosDef) (hKu : Ku.PosDef) (hMp : Mp.PosDef) (hKp : Kp.PosSemidef) :
    let E := poroE ρ M Mu Ku Mp
    let J := poroJ α Ku Dcoup
    let Rη := poroRDamped nu κ ν η Kp
    let B := poroB Bf Bg
    IsPassive ((J - Rη) * E⁻¹) B (Bᵀ * E⁻¹) 0 := by
  intro E J Rη B
  have hE : E.PosDef := poroE_posDef hρ hM hMu hKu hMp
  have hQ : E⁻¹.PosDef := hE.inv
  have hQ_symm : E⁻¹.IsSymm := hQ.isHermitian.isSymm
  have hJ : Jᵀ = -J := poroJ_skew hKu.isHermitian.isSymm Dcoup
  have hRη : Rη.PosSemidef := poroRDamped_posSemidef nu hκ hν hη hKp
  have hRη_symm : Rη.IsSymm := hRη.isHermitian.isSymm
  have hkyp : (kypMatrix ((J - Rη) * E⁻¹) B (Bᵀ * E⁻¹) 0 E⁻¹).PosSemidef := by
    have h11 : -((J - Rη) * E⁻¹)ᵀ * E⁻¹ - E⁻¹ * ((J - Rη) * E⁻¹) =
        (2 : ℝ) • (E⁻¹ * Rη * E⁻¹) := by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, hQ_symm.eq, hJ, hRη_symm.eq]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
        two_smul, Matrix.mul_assoc]
      abel
    have h12 : (Bᵀ * E⁻¹)ᵀ - E⁻¹ * B = 0 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm.eq, sub_self]
    have h21 : Bᵀ * E⁻¹ - Bᵀ * E⁻¹ = 0 := sub_self _
    have h22 : (0 : Matrix (mf ⊕ mg) (mf ⊕ mg) ℝ) + 0ᵀ = 0 := by simp
    rw [kypMatrix_def, h11, h12, h21, h22]
    have hcong : (E⁻¹ * Rη * E⁻¹).PosSemidef := by
      have := hRη.conjTranspose_mul_mul_same E⁻¹
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm.eq] at this
    exact fromBlocks_posSemidef_diag (hcong.smul (by norm_num)) Matrix.PosSemidef.zero
  rw [isPassive_iff]
  refine ⟨fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (E⁻¹ *ᵥ z)),
    fun z ↦ mul_nonneg (by norm_num) (by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg z),
    fun x u y htraj t₀ t₁ ht ↦ kyp_dissipation_inequality hQ_symm hkyp htraj ht⟩

/-- **Lyapunov stability criterion**: if `P` is symmetric positive definite and
`-(Aᵀ P + P A)` is symmetric positive definite, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_lyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hP : P.PosDef) (hL : (-(Aᵀ * P + P * A)).PosDef) :
    A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hAv
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  have hPc_herm : (P.map Complex.ofReal).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal
      (congrFun (congrFun hP_symm.eq i) j)
  have hAc_eq : A.map (algebraMap ℝ ℂ) = A.map Complex.ofReal := rfl
  rw [hAc_eq] at hAv
  have hre_pos : ∀ {M : Matrix ι ι ℝ}, M.PosDef →
      0 < (star v ⬝ᵥ (M.map Complex.ofReal *ᵥ v)).re := by
    intro M hM
    have hre_eq : (star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v)).re =
        (fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) +
          (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) := by
      simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_eq]
    have hnn₁ : 0 ≤ (fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
    have hnn₂ : 0 ≤ (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
    by_cases hre0 : (fun i ↦ (v i).re) = 0
    · have him0 : (fun i ↦ (v i).im) ≠ 0 := by
        intro him0; apply hv; funext i
        exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
      have hpos₂ : 0 < (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) := by
        simpa using hM.dotProduct_mulVec_pos him0
      linarith
    · have hpos₁ : 0 < (fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) := by
        simpa using hM.dotProduct_mulVec_pos hre0
      linarith
  have hPv_pos : 0 < (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v)).re := hre_pos hP
  have hPv_im : (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v)).im = 0 := by
    have hconj : star (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v)) =
        star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v) := by
      have hstar : star (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v)) =
          star v ⬝ᵥ ((P.map Complex.ofReal)ᴴ *ᵥ v) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
          star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hstar, hPc_herm.eq]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hLv_pos : 0 < (star v ⬝ᵥ ((-(Aᵀ * P + P * A)).map Complex.ofReal *ᵥ v)).re := hre_pos hL
  have hterm1 : star v ⬝ᵥ ((P.map Complex.ofReal * A.map Complex.ofReal) *ᵥ v) =
      z * (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hterm2 : star v ⬝ᵥ (((A.map Complex.ofReal)ᴴ * P.map Complex.ofReal) *ᵥ v) =
      star z * (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hAv,
      star_smul, smul_dotProduct, smul_eq_mul]
  have hmapL : (-(Aᵀ * P + P * A)).map Complex.ofReal =
      -((A.map Complex.ofReal)ᴴ * P.map Complex.ofReal +
        P.map Complex.ofReal * A.map Complex.ofReal) := by
    ext i j
    simp [Matrix.mul_apply]
  have hLval : star v ⬝ᵥ ((-(Aᵀ * P + P * A)).map Complex.ofReal *ᵥ v) =
      -((star z + z) * (star v ⬝ᵥ (P.map Complex.ofReal *ᵥ v))) := by
    rw [hmapL, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
      hterm2, hterm1, add_mul]
  rw [hLval, Complex.neg_re, Complex.mul_re, hPv_im, mul_zero, sub_zero] at hLv_pos
  have hzz : (star z + z).re = 2 * z.re := by simp [two_mul]
  rw [hzz] at hLv_pos
  nlinarith

/-- With strictly positive artificial damping `η > 0`, the coordinate-transformed linear
poroelasticity system matrix `(J - (R + η I)) E⁻¹` is Hurwitz stable (Section 4.2, line 1011). -/
theorem poro_isHurwitzStable [Fintype nu] [DecidableEq nu] [Fintype np] [DecidableEq np]
    {ρ M κ ν α η : ℝ} {Mu Ku : Matrix nu nu ℝ} {Mp Kp : Matrix np np ℝ}
    {Dcoup : Matrix np nu ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hκ : 0 < κ) (hν : 0 < ν) (hη : 0 < η)
    (hMu : Mu.PosDef) (hKu : Ku.PosDef) (hMp : Mp.PosDef) (hKp : Kp.PosSemidef) :
    let E := poroE ρ M Mu Ku Mp
    let J := poroJ α Ku Dcoup
    let Rη := poroRDamped nu κ ν η Kp
    ((J - Rη) * E⁻¹).IsHurwitzStable := by
  intro E J Rη
  have hE : E.PosDef := poroE_posDef hρ hM hMu hKu hMp
  have hQ : E⁻¹.PosDef := hE.inv
  have hQ_symm : E⁻¹.IsSymm := hQ.isHermitian.isSymm
  have hJ : Jᵀ = -J := poroJ_skew hKu.isHermitian.isSymm Dcoup
  have hRη : Rη.PosDef := poroRDamped_posDef nu hκ hν hη hKp
  have hRη_symm : Rη.IsSymm := hRη.isHermitian.isSymm
  refine isHurwitzStable_of_posDef_lyapunov hQ ?_
  have hlyap : -(((J - Rη) * E⁻¹)ᵀ * E⁻¹ + E⁻¹ * ((J - Rη) * E⁻¹)) =
      (2 : ℝ) • (E⁻¹ * Rη * E⁻¹) := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, hQ_symm.eq, hJ, hRη_symm.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
      two_smul, Matrix.mul_assoc]
    abel
  rw [hlyap]
  have hcong : (E⁻¹ * Rη * E⁻¹).PosDef := by
    have := hRη.conjTranspose_mul_mul_same hQ.mulVec_injective
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hQ_symm.eq] at this
  exact hcong.smul (by norm_num)

end LinearPoroelasticity

end Papers.arxiv_2103_13194
