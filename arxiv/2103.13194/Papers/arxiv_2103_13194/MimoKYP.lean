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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2103_13194.Defs

import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# MIMO Positive Real / Kalman–Yakubovich–Popov (KYP) Lemma

This module proves the multi-input multi-output (MIMO) Positive Real / Kalman–Yakubovich–Popov
(KYP) Lemma on canonical `Matrix` carriers for Tobias Breiten and Benjamin Unger, *Passivity
preserving model reduction via spectral factorization* (`arXiv:2103.13194v3`):

1. **Popov factorization and KYP dissipation**: factorization of `Φ(s) = G(s) + G(-s)ᵀ` through
   `W(X)`, imaginary-axis Hermitian congruence, `W(X) ≥ 0 → IsPositiveReal`, trajectory
   dissipation, and observability-driven strict positive definiteness.
2. **Strict MIMO KYP Lemma**: Hahn–Banach open-cone separation on symmetric `(n ⊕ m) × (n ⊕ m)`
   matrices, range-kernel skew-symmetric factorization, and Hermitian spectral decomposition
   yielding `X > 0` and `W(X) > 0` under Hurwitz stability and `Φ(iω) ≥ ε I_m`.
3. **Non-strict MIMO KYP Lemma**: `ε`-perturbation `D_k = D + (ε_k / 2) I_m`, finite-horizon
   controllability Gramian steering for a uniform quadratic bound on `X_k`, compactness extraction,
   and observability positivity yielding `X > 0` and `W(X) ≥ 0` for minimal Hurwitz positive real
   systems.

## Main declarations

* `kypMatrix_isSymm`, `dotProduct_kypMatrix_mulVec`, `isHurwitzPencil_of_isHurwitzStable`.
* `popovFun_eq_kyp_quad`, `popovFun_imag_eq_conjTranspose_kyp`,
  `isPositiveReal_of_kypMatrix_posSemidef`.
* `duhamelState_zero`, `duhamelState_isLTITrajectory`, `exists_isLTITrajectory`.
* `kyp_dissipation_inequality`, `kyp_dissipation_inequality_of_continuous`,
  `posDef_of_posSemidef_kypMatrix_of_isObservable`.
* `exists_posDef_kypMatrix_posDef_of_isStrictlyPositiveReal`,
  `exists_posDef_kypMatrix_posSemidef_of_isPositiveReal`.

## Source correspondence

Corresponds to `BreU21.tex` (`arXiv:2103.13194v3`), Section 2.1:
* `\label{eqn:KYPmatrix}`: `kypMatrix_isSymm`, `dotProduct_kypMatrix_mulVec`.
* `\label{eqn:PopovFactorization}`: `popovFun_eq_kyp_quad`, `popovFun_imag_eq_conjTranspose_kyp`,
  `isPositiveReal_of_kypMatrix_posSemidef`.
* `\label{thm:equivalence}` (positive real ↔ KYP inequality):
  `exists_posDef_kypMatrix_posDef_of_isStrictlyPositiveReal`,
  `exists_posDef_kypMatrix_posSemidef_of_isPositiveReal`,
  `posDef_of_posSemidef_kypMatrix_of_isObservable`, `duhamelState_zero`,
  `duhamelState_isLTITrajectory`, `exists_isLTITrajectory`, `kyp_dissipation_inequality`,
  `kyp_dissipation_inequality_of_continuous`.

## Formalization Notes

None.
-/

open Complex Filter Matrix MeasureTheory Set Topology
open scoped Matrix ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

/-! ### 1. KYP Symmetry, Quadratic Form, Hurwitz Pencil, and Popov Factorization -/

section PopovFactorization

variable {n m : Type*}

/-- Symmetry of the KYP block matrix `W(X)` when `X` is symmetric. -/
theorem kypMatrix_isSymm [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (kypMatrix A B C D X).IsSymm := by
  rw [kypMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose]
  congr 1
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, hX.eq, Matrix.mul_neg, Matrix.neg_mul]; abel
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq]
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hX.eq]
  · rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- Quadratic-form expansion of the KYP block matrix `W(X)` for symmetric `X`:
`[x; u]ᵀ W(X) [x; u] = 2 * ((C x + D u) ⬝ᵥ u - x ⬝ᵥ (X (A x + B u)))`. -/
theorem dotProduct_kypMatrix_mulVec [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm)
    (x : n → ℝ) (u : m → ℝ) :
    Sum.elim x u ⬝ᵥ (kypMatrix A B C D X *ᵥ Sum.elim x u) =
      2 * ((C *ᵥ x + D *ᵥ u) ⬝ᵥ u - x ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u))) := by
  have hblk : kypMatrix A B C D X *ᵥ Sum.elim x u =
      Sum.elim ((-Aᵀ * X - X * A) *ᵥ x + (Cᵀ - X * B) *ᵥ u)
        ((C - Bᵀ * X) *ᵥ x + (D + Dᵀ) *ᵥ u) := by
    rw [kypMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hblk, sumElim_dotProduct_sumElim]
  have h1 : x ⬝ᵥ (Aᵀ *ᵥ (X *ᵥ x)) = x ⬝ᵥ (X *ᵥ (A *ᵥ x)) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, ← mulVec_transpose, hX.eq,
      dotProduct_comm]
  have h2 : x ⬝ᵥ (Cᵀ *ᵥ u) = (C *ᵥ x) ⬝ᵥ u := by rw [dotProduct_mulVec, vecMul_transpose]
  have h3 : u ⬝ᵥ (C *ᵥ x) = (C *ᵥ x) ⬝ᵥ u := dotProduct_comm _ _
  have h4 : u ⬝ᵥ (Bᵀ *ᵥ (X *ᵥ x)) = x ⬝ᵥ (X *ᵥ (B *ᵥ u)) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, ← mulVec_transpose, hX.eq,
      dotProduct_comm]
  have h5 : u ⬝ᵥ (D *ᵥ u) = (D *ᵥ u) ⬝ᵥ u := dotProduct_comm _ _
  have h6 : u ⬝ᵥ (Dᵀ *ᵥ u) = (D *ᵥ u) ⬝ᵥ u := by rw [dotProduct_mulVec, vecMul_transpose]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mul, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, Matrix.mulVec_add,
    add_dotProduct, h1, h2, h3, h4, h5, h6]
  ring

/-- A Hurwitz-stable real matrix `A` defines a Hurwitz complex matrix pencil `(1, A_c)`. -/
theorem isHurwitzPencil_of_isHurwitzStable [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    Matrix.IsHurwitzPencil (1 : Matrix n n ℂ) (A.map Complex.ofReal) := by
  refine ⟨isUnit_one, fun s hs ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = s • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    simpa [Complex.coe_algebraMap] using hv_eq.symm
  linarith [(Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA s v hv_ne heig]

private lemma map_ofReal_mul {p q r : Type*} [Fintype q]
    (M : Matrix p q ℝ) (N : Matrix q r ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- **Popov factorization**: for any real `(A, B, C, D)`, any `X : Matrix n n ℝ`, and any `s : ℂ`
with both `s • 1 - A_c` and `(-s) • 1 - A_c` invertible, the Popov function factors through the
complexified KYP block matrix `W(X)`. -/
theorem popovFun_eq_kyp_quad [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (X : Matrix n n ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal))
    (hns : IsUnit ((-s) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)) :
    popovFun A B C D s =
      (Matrix.fromRows
          (((-s) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal)
          (1 : Matrix m m ℂ))ᵀ *
        (kypMatrix A B C D X).map Complex.ofReal *
        Matrix.fromRows
          ((s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ * B.map Complex.ofReal)
          (1 : Matrix m m ℂ) := by
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  set Cc := C.map Complex.ofReal; set Dc := D.map Complex.ofReal
  set Xc := X.map Complex.ofReal
  set Ms := s • (1 : Matrix n n ℂ) - Ac; set Mns := (-s) • (1 : Matrix n n ℂ) - Ac
  set Rp := Ms⁻¹ * Bc; set Rm := Mns⁻¹ * Bc
  have hMs_mul : Ms * Rp = Bc := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Ms ((Matrix.isUnit_iff_isUnit_det Ms).mp hs),
      Matrix.one_mul]
  have hMns_mul : Rmᵀ * Mnsᵀ = Bcᵀ := by
    rw [← Matrix.transpose_mul]; congr 1
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Mns ((Matrix.isUnit_iff_isUnit_det Mns).mp hns),
      Matrix.one_mul]
  have hmap_kyp : (kypMatrix A B C D X).map Complex.ofReal =
      Matrix.fromBlocks (-Acᵀ * Xc - Xc * Ac) (Ccᵀ - Xc * Bc) (Cc - Bcᵀ * Xc) (Dc + Dcᵀ) := by
    rw [kypMatrix_def]; ext (_ | _) (_ | _) <;> simp [Ac, Bc, Cc, Dc, Xc, Matrix.mul_apply]
  have htop : -Acᵀ * Xc - Xc * Ac = Mnsᵀ * Xc + Xc * Ms := by
    dsimp only [Ms, Mns]
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      neg_smul, Matrix.neg_mul]; abel
  have hquad : Rmᵀ * (-Acᵀ * Xc - Xc * Ac) * Rp = Bcᵀ * Xc * Rp + Rmᵀ * Xc * Bc := by
    rw [htop, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [← Matrix.mul_assoc Rmᵀ Mnsᵀ Xc, hMns_mul]
    · rw [Matrix.mul_assoc Rmᵀ (Xc * Ms) Rp, Matrix.mul_assoc Xc Ms Rp, hMs_mul, ← Matrix.mul_assoc]
  rw [hmap_kyp, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.add_mul, hquad, Matrix.mul_sub, Matrix.sub_mul]
  have hG : transferFun A B C D s = Cc * Rp + Dc := by
    rw [transferFun_eq]; simp only [Ac, Bc, Cc, Dc, Ms, Rp, Matrix.mul_assoc]
  have hGn : (transferFun A B C D (-s))ᵀ = Rmᵀ * Ccᵀ + Dcᵀ := by
    rw [transferFun_eq, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Ac, Bc, Cc, Dc, Mns, Rm, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [popovFun_def, hG, hGn, ← Matrix.mul_assoc Rmᵀ Xc Bc, Matrix.mul_assoc Bcᵀ Xc Rp]; abel

/-- Imaginary-axis Hermitian congruence form of the Popov factorization for Hurwitz-stable `A`:
`Φ(iω) = V(ω)ᴴ W(X)_c V(ω)` with `V(ω) = [(iω I - A_c)⁻¹ B_c; I_m]`. -/
theorem popovFun_imag_eq_conjTranspose_kyp [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) (ω : ℝ) :
    popovFun A B C D (I * (ω : ℂ)) =
      (Matrix.fromRows
          (((I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
            B.map Complex.ofReal)
          (1 : Matrix m m ℂ))ᴴ *
        (kypMatrix A B C D X).map Complex.ofReal *
        Matrix.fromRows
          (((I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
            B.map Complex.ofReal)
          (1 : Matrix m m ℂ) := by
  have hp := isHurwitzPencil_of_isHurwitzStable hA
  rw [popovFun_eq_kyp_quad A B C D X (hp.2 (I * (ω : ℂ)) (by simp))
    (hp.2 (-(I * (ω : ℂ))) (by simp))]
  congr 2
  rw [Matrix.transpose_fromRows, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.transpose_one, Matrix.conjTranspose_one]
  congr 1
  rw [Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.transpose_nonsing_inv,
    Matrix.conjTranspose_nonsing_inv, Matrix.transpose_sub, Matrix.conjTranspose_sub,
    Matrix.transpose_smul, Matrix.conjTranspose_smul, Matrix.transpose_one,
    Matrix.conjTranspose_one]
  have hstar_s : star (I * (ω : ℂ)) = -(I * (ω : ℂ)) := by simp [mul_comm]
  have hA_conj : (A.map Complex.ofReal)ᴴ = (A.map Complex.ofReal)ᵀ := by ext i j; simp
  have hB_conj : (B.map Complex.ofReal)ᴴ = (B.map Complex.ofReal)ᵀ := by ext i j; simp
  rw [hstar_s, hA_conj, hB_conj]

private lemma star_dotProduct_conjTranspose_mulVec {p : Type*} [Fintype p]
    (M : Matrix p p ℂ) (v : p → ℂ) :
    star v ⬝ᵥ (Mᴴ *ᵥ v) = star (star v ⬝ᵥ (M *ᵥ v)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_map_ofReal {p : Type*} [Finite p] {M : Matrix p p ℝ}
    (hM : M.PosSemidef) : (M.map Complex.ofReal).PosSemidef := by
  cases nonempty_fintype p
  have hh : (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal
      (congrFun (congrFun hM.isHermitian.eq i) j)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh, fun z ↦ Complex.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · have hre_eq : (star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z)).re =
        (fun i ↦ (z i).re) ⬝ᵥ (M *ᵥ fun i ↦ (z i).re) +
          (fun i ↦ (z i).im) ⬝ᵥ (M *ᵥ fun i ↦ (z i).im) := by
      simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hre_eq]
    exact add_nonneg (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).re))
      (by simpa using hM.dotProduct_mulVec_nonneg (fun i ↦ (z i).im))
  · have hconj : star (star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z)) =
        star z ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) := by
      rw [← star_dotProduct_conjTranspose_mulVec, hh]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h; linarith

/-- **KYP inequality implies positive realness**: if `A` is Hurwitz stable and `W(X) ≥ 0` for
some real matrix `X`, then `(A, B, C, D)` is positive real. -/
theorem isPositiveReal_of_kypMatrix_posSemidef [Fintype n] [DecidableEq n] [Finite m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) {X : Matrix n n ℝ} (hkyp : (kypMatrix A B C D X).PosSemidef) :
    IsPositiveReal A B C D := by
  classical
  cases nonempty_fintype m
  rw [isPositiveReal_iff]
  intro ω
  rw [popovFun_imag_eq_conjTranspose_kyp hA B C D X ω]
  exact (posSemidef_map_ofReal hkyp).conjTranspose_mul_mul_same _

private lemma continuous_exp_smul_real [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  open scoped Matrix.Norms.L2Operator in
  have hcont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).continuous.comp hcont

/-- The Duhamel trajectory `duhamelState A B x₀ u` satisfies the initial condition `x(0) = x₀`. -/
theorem duhamelState_zero [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℝ → m → ℝ) :
    duhamelState A B x₀ u 0 = x₀ := by
  rw [duhamelState_def, zero_smul, intervalIntegral.integral_same, add_zero]
  open scoped Matrix.Norms.L2Operator in
  rw [NormedSpace.exp_zero, Matrix.one_mulVec]

/-- Variation-of-constants trajectory existence: for any continuous input `u` and initial state
`x₀`, `duhamelState A B x₀ u` together with `y(t) = C x(t) + D u(t)` forms an LTI trajectory. -/
theorem duhamelState_isLTITrajectory [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : Continuous u) :
    IsLTITrajectory A B C D (duhamelState A B x₀ u) u
      (fun t ↦ C *ᵥ duhamelState A B x₀ u t + D *ᵥ u t) := by
  let g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)
  let G : ℝ → n → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let x : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ (x₀ + G t)
  have hx_eq : duhamelState A B x₀ u = x :=
    funext fun t ↦ duhamelState_def A B x₀ u t
  rw [hx_eq]
  have hg_cont : Continuous g :=
    ((continuous_exp_smul_real A).comp continuous_neg).matrix_mulVec
      (continuous_const.matrix_mulVec hu)
  have hG_deriv : ∀ t : ℝ, HasDerivAt (fun r ↦ x₀ + G r) (g t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt).const_add x₀
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := fun t ↦ by
    have hexp_ij : ∀ i j : n, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) i j)
        ((A * NormedSpace.exp (t • A)) i j) t := fun i j ↦ by
      open scoped Matrix.Norms.L2Operator in
      have h : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
          (A * NormedSpace.exp (t • A)) t := by
        let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
        exact hasDerivAt_exp_smul_const' A t
      open scoped Matrix.Norms.L2Operator in
      exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h
    have hx_i : ∀ i : n, HasDerivAt (fun r ↦ x r i)
        (((A * NormedSpace.exp (t • A)) *ᵥ (x₀ + G t) + NormedSpace.exp (t • A) *ᵥ g t) i)
        t := fun i ↦ by
      convert HasDerivAt.fun_sum (u := Finset.univ)
        (fun j _ ↦ (hexp_ij i j).mul (hasDerivAt_pi.mp (hG_deriv t) j)) using 1
      · rfl
      · simp [mulVec, dotProduct, Finset.sum_add_distrib]
    refine (hasDerivAt_pi.mpr hx_i).congr_deriv ?_
    have hexp_cancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    dsimp only [x, g]
    rw [← Matrix.mulVec_mulVec _ A, Matrix.mulVec_mulVec _ (NormedSpace.exp (t • A)),
      hexp_cancel, Matrix.one_mulVec]
  exact isLTITrajectory_iff.mpr ⟨hu, hx_deriv, fun _ ↦ rfl⟩

/-- Existence of an LTI trajectory `(x, u, y)` starting at `x(0) = x₀` for any continuous input
`u`. -/
theorem exists_isLTITrajectory [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (x₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : Continuous u) :
    ∃ (x : ℝ → n → ℝ) (y : ℝ → m → ℝ), x 0 = x₀ ∧ IsLTITrajectory A B C D x u y := by
  classical
  exact ⟨duhamelState A B x₀ u, fun t ↦ C *ᵥ duhamelState A B x₀ u t + D *ᵥ u t,
    duhamelState_zero A B x₀ u, duhamelState_isLTITrajectory A B C D x₀ hu⟩

/-- **Quadratic dissipation inequality from the KYP LMI**: if `X` is symmetric and `W(X) ≥ 0`, then
along every LTI trajectory `(x, u, y)` of `(A, B, C, D)` and every `t₀ ≤ t₁`,
`(1 / 2) * (x(t₁)ᵀ X x(t₁) - x(t₀)ᵀ X x(t₀)) ≤ ∫_{t₀}^{t₁} y(τ) ⬝ᵥ u(τ) dτ`. -/
theorem kyp_dissipation_inequality [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.IsSymm) (hkyp : (kypMatrix A B C D X).PosSemidef)
    {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} (htraj : IsLTITrajectory A B C D x u y)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (1 / 2 : ℝ) * (x t₁ ⬝ᵥ (X *ᵥ x t₁)) - (1 / 2 : ℝ) * (x t₀ ⬝ᵥ (X *ᵥ x t₀)) ≤
      ∫ τ in t₀..t₁, y τ ⬝ᵥ u τ := by
  rcases isLTITrajectory_iff.mp htraj with ⟨hu_cont, hx_deriv, hy_eq⟩
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hf'_cont : Continuous fun τ ↦ x τ ⬝ᵥ (X *ᵥ (A *ᵥ x τ + B *ᵥ u τ)) :=
    hx_cont.dotProduct (continuous_const.matrix_mulVec
      ((continuous_const.matrix_mulVec hx_cont).add (continuous_const.matrix_mulVec hu_cont)))
  have hyu_cont : Continuous fun τ ↦ y τ ⬝ᵥ u τ := by
    have heq : y = fun τ ↦ C *ᵥ x τ + D *ᵥ u τ := funext hy_eq
    rw [heq]
    exact ((continuous_const.matrix_mulVec hx_cont).add
      (continuous_const.matrix_mulVec hu_cont)).dotProduct hu_cont
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ Matrix.hasDerivAt_half_dotProduct_mulVec (Matrix.isHermitian_iff_isSymm.mpr hX)
      (hx_deriv τ)) (hf'_cont.intervalIntegrable t₀ t₁)]
  refine intervalIntegral.integral_mono_on ht (hf'_cont.intervalIntegrable t₀ t₁)
    (hyu_cont.intervalIntegrable t₀ t₁) fun τ _ ↦ ?_
  have hnn := hkyp.dotProduct_mulVec_nonneg (Sum.elim (x τ) (u τ))
  rw [star_trivial, dotProduct_kypMatrix_mulVec A B C D hX (x τ) (u τ), ← hy_eq τ] at hnn
  linarith

/-- **Quadratic dissipation inequality along the Duhamel trajectory**: if `X` is symmetric and
`W(X) ≥ 0`, then for every initial state `x₀`, continuous input `u`, and `t₀ ≤ t₁`, the Duhamel
trajectory `(x, u, y)` satisfies
`(1 / 2) * (x(t₁)ᵀ X x(t₁) - x(t₀)ᵀ X x(t₀)) ≤ ∫_{t₀}^{t₁} y(τ) ⬝ᵥ u(τ) dτ`. -/
theorem kyp_dissipation_inequality_of_continuous [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hX : X.IsSymm) (hkyp : (kypMatrix A B C D X).PosSemidef)
    (x₀ : n → ℝ) {u : ℝ → m → ℝ} (hu : Continuous u) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    let x := duhamelState A B x₀ u
    let y := fun τ ↦ C *ᵥ x τ + D *ᵥ u τ
    (1 / 2 : ℝ) * (x t₁ ⬝ᵥ (X *ᵥ x t₁)) - (1 / 2 : ℝ) * (x t₀ ⬝ᵥ (X *ᵥ x t₀)) ≤
      ∫ τ in t₀..t₁, y τ ⬝ᵥ u τ :=
  kyp_dissipation_inequality hX hkyp (duhamelState_isLTITrajectory A B C D x₀ hu) ht

/-- **Observability forces positive definiteness of KYP solutions**: if `(A, C)` is observable,
`X ≥ 0`, and `W(X) ≥ 0`, then `X > 0`. -/
theorem posDef_of_posSemidef_kypMatrix_of_isObservable [Fintype n] [DecidableEq n] [Finite m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} (hobs : A.IsObservable C) (hX : X.PosSemidef)
    (hkyp : (kypMatrix A B C D X).PosSemidef) : X.PosDef := by
  cases nonempty_fintype m
  have hX_symm : X.IsSymm := hX.isHermitian.isSymm
  rw [hX.posDef_iff_mulVec_injective]
  intro v₁ v₂ hv₁₂
  rw [← sub_eq_zero]
  set v : n → ℝ := v₁ - v₂
  have hv : X *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv₁₂, sub_self]
  have hstep : ∀ w : n → ℝ, X *ᵥ w = 0 → X *ᵥ (A *ᵥ w) = 0 ∧ C *ᵥ w = 0 := by
    intro w hw
    have hq : Sum.elim w (0 : m → ℝ) ⬝ᵥ
        (kypMatrix A B C D X *ᵥ Sum.elim w (0 : m → ℝ)) = 0 := by
      have hwX : w ⬝ᵥ ((X * A) *ᵥ w) = 0 := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hX_symm.eq, hw,
          zero_dotProduct]
      rw [dotProduct_kypMatrix_mulVec A B C D hX_symm w 0]
      simp [hwX]
    have hmul0 : kypMatrix A B C D X *ᵥ Sum.elim w (0 : m → ℝ) = 0 :=
      (hkyp.dotProduct_mulVec_zero_iff (x := Sum.elim w (0 : m → ℝ))).mp
        (by simpa [star_trivial] using hq)
    have htop : (-Aᵀ * X - X * A) *ᵥ w = 0 := by
      ext i; have hi := congrFun hmul0 (Sum.inl i)
      rw [kypMatrix_def, Matrix.fromBlocks_mulVec] at hi; simpa using hi
    have hbot : (C - Bᵀ * X) *ᵥ w = 0 := by
      ext j; have hj := congrFun hmul0 (Sum.inr j)
      rw [kypMatrix_def, Matrix.fromBlocks_mulVec] at hj; simpa using hj
    refine ⟨?_, ?_⟩
    · rw [Matrix.sub_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, neg_zero, zero_sub, neg_eq_zero] at htop
      exact htop
    · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero, sub_zero] at hbot
      exact hbot
  have hpow : ∀ k : ℕ, X *ᵥ (A ^ k *ᵥ v) = 0 := by
    intro k; induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact (hstep (A ^ k *ᵥ v) ih).1
  exact Matrix.isObservable_iff_forall_eq_zero.mp hobs v fun k ↦ by
    rw [← Matrix.mulVec_mulVec]; exact (hstep (A ^ k *ᵥ v) (hpow k)).2

end PopovFactorization

/-! ### 2. Strict MIMO KYP Lemma via Hahn–Banach Separation and Spectral Factorization -/

section StrictMimoKYP

open scoped Matrix.Norms.Elementwise

private def symmSubmodule (p : Type*) : Submodule ℝ (Matrix p p ℝ) where
  carrier := {Z | Z.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' _ _ h := h.smul _

private def posDefSet (p : Type*) : Set (symmSubmodule p) := {Z | Z.1.PosDef}

private lemma convex_posDefSet (p : Type*) : Convex ℝ (posDefSet p) := by
  intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb hab
  change Z₁.1.PosDef at hZ₁; change Z₂.1.PosDef at hZ₂
  change (a • Z₁.1 + b • Z₂.1).PosDef
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_smul, zero_add, show b = 1 by linarith, one_smul]; exact hZ₂
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [zero_smul, add_zero, show a = 1 by linarith, one_smul]; exact hZ₁
    · exact (hZ₁.smul ha_pos).add (hZ₂.smul hb_pos)

private lemma isOpen_posDefSet (p : Type*) [Finite p] : IsOpen (posDefSet p) := by
  classical
  cases nonempty_fintype p
  have hpos_iff : ∀ Z : symmSubmodule p,
      Z ∈ posDefSet p ↔ ∀ i : Fin (Fintype.card p),
        0 < (Matrix.isHermitian_iff_isSymm.mpr Z.2).eigenvalues₀ i := fun Z ↦ by
    set hZ := Matrix.isHermitian_iff_isSymm.mpr Z.2
    change Z.1.PosDef ↔ _
    rw [hZ.posDef_iff_eigenvalues_pos]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card p))
    refine ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
    · rw [← hZ.eigenvalues_apply_equivOfCardEq i]; exact h (e i)
    · have hi := h (e.symm j)
      rwa [← hZ.eigenvalues_apply_equivOfCardEq (e.symm j), Equiv.apply_symm_apply] at hi
  have heq : posDefSet p = ⋂ i : Fin (Fintype.card p),
      {Z : symmSubmodule p | 0 < (Matrix.isHermitian_iff_isSymm.mpr Z.2).eigenvalues₀ i} := by
    ext Z; simp [hpos_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  refine Metric.continuous_iff.mpr fun Z ε hε ↦ ?_
  refine ⟨ε / (Fintype.card p + 1 : ℝ), div_pos hε (by positivity), fun Z' hdist ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm] at hdist
  have hle := (Matrix.isHermitian_iff_isSymm.mpr Z'.2).abs_eigenvalues₀_sub_le_of_entry_le
    (Matrix.isHermitian_iff_isSymm.mpr Z.2)
    (fun a b ↦ (Matrix.norm_le_iff (norm_nonneg (Z'.1 - Z.1))).mp le_rfl a b) i
  have h1 : (Fintype.card p : ℝ) * ‖Z'.1 - Z.1‖ ≤
      (Fintype.card p + 1 : ℝ) * ‖Z'.1 - Z.1‖ := by nlinarith [norm_nonneg (Z'.1 - Z.1)]
  have h2 : (Fintype.card p + 1 : ℝ) * ‖Z'.1 - Z.1‖ < ε := by
    rwa [mul_comm, ← lt_div_iff₀ (by positivity)]
  rw [Real.dist_eq]; linarith

private def symElem {p : Type*} [DecidableEq p] (i j : p) : symmSubmodule p :=
  ⟨(1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1), by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul, and_comm]; ring⟩

private lemma dual_symmSubmodule_trace_repr {p : Type*} [Fintype p]
    (f : StrongDual ℝ (symmSubmodule p)) :
    ∃ W : Matrix p p ℝ, W.IsSymm ∧ ∀ Z : symmSubmodule p, f Z = -((W * Z.1).trace) := by
  classical
  refine ⟨Matrix.of fun i j ↦ -f (symElem i j), ?_, fun Z ↦ ?_⟩
  · ext i j
    have hsym : symElem j i = symElem i j := by
      ext a b
      simp only [symElem, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, smul_eq_mul,
        and_comm]; ring
    simp [Matrix.transpose_apply, hsym]
  · have hrepr : Z = ∑ i : p, ∑ j : p, Z.1 i j • symElem i j := by
      ext a b
      simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
        symElem, Matrix.add_apply, Matrix.single_apply, smul_eq_mul]
      have ha : (∑ i : p, ∑ j : p, Z.1 i j * (if i = a ∧ j = b then (1 : ℝ) else 0)) =
          Z.1 a b := by
        rw [Finset.sum_eq_single a (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_univ a) h),
          Finset.sum_eq_single b (fun _ _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ b) h)]; simp
      have hb : (∑ i : p, ∑ j : p, Z.1 i j * (if j = a ∧ i = b then (1 : ℝ) else 0)) =
          Z.1 b a := by
        rw [Finset.sum_eq_single b (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_univ b) h),
          Finset.sum_eq_single a (fun _ _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
      have hsp : ∀ i j : p, Z.1 i j * ((1 / 2 : ℝ) *
          ((if i = a ∧ j = b then (1 : ℝ) else 0) + (if j = a ∧ i = b then (1 : ℝ) else 0))) =
          (1 / 2 : ℝ) * (Z.1 i j * (if i = a ∧ j = b then 1 else 0) +
            Z.1 i j * (if j = a ∧ i = b then 1 else 0)) := fun _ _ ↦ by ring
      simp_rw [hsp, ← Finset.mul_sum, Finset.sum_add_distrib, ha, hb, Z.2.apply b a]; ring
    conv_lhs => rw [hrepr]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Z.2.apply i j, mul_comm]

private lemma trace_fromBlocks {p q : Type*} [Fintype p] [Fintype q]
    (M₁₁ : Matrix p p ℝ) (M₁₂ : Matrix p q ℝ) (M₂₁ : Matrix q p ℝ) (M₂₂ : Matrix q q ℝ) :
    (Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).trace = M₁₁.trace + M₂₂.trace := by
  simp [Matrix.trace, Matrix.diag_apply]

private lemma hahn_banach_mimo_kyp_dual {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (hno : ¬ ∃ X : Matrix n n ℝ, X.IsSymm ∧ (kypMatrix A B C D X).PosDef) :
    ∃ (W₁₁ : Matrix n n ℝ) (W₁₂ : Matrix n m ℝ) (W₂₂ : Matrix m m ℝ),
      (Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂).PosSemidef ∧
      Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂ ≠ 0 ∧
      2 * (C * W₁₂).trace + (W₂₂ * (D + Dᵀ)).trace ≤ 0 ∧
      A * W₁₁ + W₁₁ * Aᵀ + B * W₁₂ᵀ + W₁₂ * Bᵀ = 0 := by
  classical
  set k := n ⊕ m
  let L_sub : symmSubmodule n → symmSubmodule k := fun X ↦
    ⟨kypMatrix A B C D X.1, kypMatrix_isSymm A B C D X.2⟩
  let L_lin : symmSubmodule n →ₗ[ℝ] symmSubmodule k :=
    { toFun := fun X ↦
        ⟨Matrix.fromBlocks (-Aᵀ * X.1 - X.1 * A) (-X.1 * B) (-Bᵀ * X.1) 0, by
          change (Matrix.fromBlocks (-Aᵀ * X.1 - X.1 * A) (-X.1 * B) (-Bᵀ * X.1) 0).IsSymm
          have h := kypMatrix_isSymm A B 0 0 X.2
          simpa only [kypMatrix_def, Matrix.transpose_zero, zero_sub, add_zero,
            ← Matrix.neg_mul] using h⟩
      map_add' := fun X₁ X₂ ↦ by
        ext (i | i) (j | j)
        · simp [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]; ring
        · simp [Submodule.coe_add, Matrix.add_mul]; ring
        · simp [Submodule.coe_add, Matrix.mul_add]
        · simp
      map_smul' := fun r X ↦ by
        ext (i | i) (j | j)
        · simp [Matrix.mul_smul, Matrix.smul_mul]; ring
        · simp [Matrix.smul_mul]
        · simp [Matrix.mul_smul]
        · simp }
  have hL_eq : ∀ X : symmSubmodule n, L_sub X = L_lin X + L_sub 0 := fun X ↦ by
    ext (i | i) (j | j)
    · simp [L_sub, L_lin, kypMatrix_def]
    · simp [L_sub, L_lin, kypMatrix_def]; ring
    · simp [L_sub, L_lin, kypMatrix_def]; ring
    · simp [L_sub, L_lin, kypMatrix_def]
  have hrange_conv : Convex ℝ (Set.range L_sub) := by
    rintro _ ⟨X₁, rfl⟩ _ ⟨X₂, rfl⟩ a b ha hb hab
    refine ⟨a • X₁ + b • X₂, ?_⟩
    rw [hL_eq (a • X₁ + b • X₂), hL_eq X₁, hL_eq X₂, map_add, map_smul, map_smul,
      smul_add, smul_add]
    have h0 : a • L_sub 0 + b • L_sub 0 = L_sub 0 := by rw [← add_smul, hab, one_smul]
    calc a • L_lin X₁ + b • L_lin X₂ + L_sub 0
        = a • L_lin X₁ + b • L_lin X₂ + (a • L_sub 0 + b • L_sub 0) := by rw [h0]
      _ = (a • L_lin X₁ + a • L_sub 0) + (b • L_lin X₂ + b • L_sub 0) := by abel
  have hdisj : Disjoint (posDefSet k) (Set.range L_sub) := by
    rw [Set.disjoint_left]; rintro _ hZ ⟨X, rfl⟩; exact hno ⟨X.1, X.2, hZ⟩
  obtain ⟨f, u, hf_pos, hf_range⟩ := geometric_hahn_banach_open
    (convex_posDefSet k) (isOpen_posDefSet k) hrange_conv hdisj
  obtain ⟨W, hW_symm, hf_eq⟩ := dual_symmSubmodule_trace_repr f
  have hf_le_zero : ∀ Z : symmSubmodule k, Z.1.PosDef → f Z ≤ 0 := by
    intro Z hZ; by_contra hlt; push Not at hlt
    have ht_pos : 0 < (|u| + 1) / f Z := div_pos (by positivity) hlt
    have hlt_u := hf_pos (((|u| + 1) / f Z) • Z) (hZ.smul ht_pos)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hlt.ne'] at hlt_u
    linarith [le_abs_self u]
  let oneM : symmSubmodule k := ⟨(1 : Matrix k k ℝ), Matrix.isSymm_one⟩
  have hu_nn : 0 ≤ u := by
    by_contra hlt; push Not at hlt
    set t : ℝ := (-u) / (2 * (|f oneM| + 1))
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hlt) (by positivity)
    have hlt_u := hf_pos (t • oneM) (Matrix.PosDef.one.smul ht_pos)
    rw [map_smul, smul_eq_mul] at hlt_u
    have hne : (|f oneM| + 1 : ℝ) ≠ 0 := by positivity
    have h2 : t * (-(f oneM)) ≤ (-u) / 2 :=
      (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (lt_add_one _).le) ht_pos.le).trans_eq
        (by dsimp only [t]; field_simp [hne])
    linarith
  have hW_ne : W ≠ 0 := by
    intro h0
    have hlt := hf_pos oneM Matrix.PosDef.one
    have hle := hf_range (L_sub 0) ⟨0, rfl⟩
    rw [hf_eq, h0, Matrix.zero_mul, Matrix.trace_zero, neg_zero] at hlt hle; linarith
  have hW_psd : W.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hW_symm, fun v ↦ ?_⟩
    rw [star_trivial]
    have hquad_nn : ∀ δ : ℝ, 0 < δ → 0 ≤ v ⬝ᵥ (W *ᵥ v) + δ * W.trace := by
      intro δ hδ
      let M_sym : symmSubmodule k := ⟨Matrix.vecMulVec v v + δ • (1 : Matrix k k ℝ), by
        ext i j; simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]⟩
      have hM_pd : M_sym.1.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr M_sym.2, fun x hx ↦ ?_⟩
        rw [star_trivial]
        have hvv : x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
          simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        have hxx : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
        simp only [M_sym, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, hvv]
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hδ hxx)
      have hle := hf_le_zero M_sym hM_pd
      rw [hf_eq] at hle
      have htr : (W * M_sym.1).trace = v ⬝ᵥ (W *ᵥ v) + δ * W.trace := by
        simp only [M_sym, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hW_symm.apply j i]; ring
      linarith
    have hlim : Tendsto (fun δ : ℝ ↦ v ⬝ᵥ (W *ᵥ v) + δ * W.trace)
        (𝓝[>] 0) (𝓝 (v ⬝ᵥ (W *ᵥ v))) := by
      have h : ContinuousAt (fun δ : ℝ ↦ v ⬝ᵥ (W *ᵥ v) + δ * W.trace) 0 := by fun_prop
      simpa using h.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hquad_nn)
  have hf_lin_zero : ∀ X : symmSubmodule n, f (L_lin X) = 0 := by
    intro X; by_contra hne
    set t : ℝ := (u - f (L_sub 0) - 1) / f (L_lin X)
    have hle := hf_range (L_sub (t • X)) ⟨t • X, rfl⟩
    rw [hL_eq, map_add, map_smul, map_smul, smul_eq_mul,
      show t * f (L_lin X) = u - f (L_sub 0) - 1 by dsimp only [t]; field_simp [hne]] at hle
    linarith
  set W₁₁ : Matrix n n ℝ := Matrix.of fun i j ↦ W (Sum.inl i) (Sum.inl j)
  set W₁₂ : Matrix n m ℝ := Matrix.of fun i j ↦ W (Sum.inl i) (Sum.inr j)
  set W₂₂ : Matrix m m ℝ := Matrix.of fun i j ↦ W (Sum.inr i) (Sum.inr j)
  have hW₁₁_symm : W₁₁.IsSymm := by
    ext i j; simpa [W₁₁, Matrix.transpose_apply] using
      congrFun (congrFun hW_symm.eq (Sum.inl i)) (Sum.inl j)
  have hW_blocks : Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂ = W := by
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simpa [W₁₂, Matrix.transpose_apply] using
        congrFun (congrFun hW_symm.eq (Sum.inr i)) (Sum.inl j)
    · rfl
  refine ⟨W₁₁, W₁₂, W₂₂, hW_blocks.symm ▸ hW_psd, hW_blocks.symm ▸ hW_ne, ?_, ?_⟩
  · have hle : 0 ≤ f (L_sub 0) := hu_nn.trans (hf_range (L_sub 0) ⟨0, rfl⟩)
    rw [hf_eq] at hle
    have hL0 : (L_sub 0).1 = Matrix.fromBlocks (0 : Matrix n n ℝ) Cᵀ C (D + Dᵀ) := by
      ext (i | i) (j | j) <;> simp [L_sub]
    rw [hL0, ← hW_blocks, Matrix.fromBlocks_multiply, trace_fromBlocks, Matrix.mul_zero, zero_add,
      Matrix.trace_add, Matrix.trace_mul_comm W₁₂ C, ← Matrix.trace_transpose (W₁₂ᵀ * Cᵀ),
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose] at hle
    linarith
  · let S₀ : symmSubmodule n :=
      ⟨A * W₁₁ + W₁₁ * Aᵀ + B * W₁₂ᵀ + W₁₂ * Bᵀ, by
        change (A * W₁₁ + W₁₁ * Aᵀ + B * W₁₂ᵀ + W₁₂ * Bᵀ).IsSymm
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
          Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.transpose_transpose, hW₁₁_symm.eq]; abel⟩
    have h0 := hf_lin_zero S₀
    rw [hf_eq, neg_eq_zero, ← hW_blocks] at h0
    have htr_eq : (Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂ * (L_lin S₀).1).trace =
        -((S₀.1 * S₀.1).trace) := by
      change (Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂ *
        Matrix.fromBlocks (-Aᵀ * S₀.1 - S₀.1 * A) (-S₀.1 * B) (-Bᵀ * S₀.1) 0).trace = _
      rw [Matrix.fromBlocks_multiply, trace_fromBlocks, Matrix.mul_zero, add_zero]
      have h1 : (W₁₁ * (-Aᵀ * S₀.1 - S₀.1 * A)).trace = -((A * W₁₁ + W₁₁ * Aᵀ) * S₀.1).trace := by
        have hA1 : (W₁₁ * (Aᵀ * S₀.1)).trace = (W₁₁ * Aᵀ * S₀.1).trace := by rw [Matrix.mul_assoc]
        have hA2 : (W₁₁ * (S₀.1 * A)).trace = (A * W₁₁ * S₀.1).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
        rw [Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_sub, Matrix.trace_neg,
          hA1, hA2, Matrix.add_mul (A * W₁₁), Matrix.trace_add]; ring
      have h2 : (W₁₂ * (-Bᵀ * S₀.1)).trace = -(W₁₂ * Bᵀ * S₀.1).trace := by
        rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
      have h3 : (W₁₂ᵀ * (-S₀.1 * B)).trace = -(B * W₁₂ᵀ * S₀.1).trace := by
        rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm,
          Matrix.mul_assoc S₀.1 B W₁₂ᵀ, Matrix.trace_mul_comm S₀.1 (B * W₁₂ᵀ)]
      rw [Matrix.trace_add, h1, h2, h3]
      simp only [S₀, Matrix.add_mul, Matrix.trace_add]; ring
    rw [htr_eq, neg_eq_zero] at h0
    have hsq : (S₀.1 * S₀.1).trace = ∑ i : n, ∑ j : n, (S₀.1 i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [S₀.2.apply j i]
    rw [hsq] at h0
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (S₀.1 a b)).mp h0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      sq_nonneg (S₀.1 i b)).mp hi j (Finset.mem_univ j))

private lemma skew_factor_of_lyapunov_eq_mimo {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Z : Matrix n k ℝ) (U : Matrix m k ℝ)
    (hlyap : A * (Z * Zᵀ) + (Z * Zᵀ) * Aᵀ + B * (U * Zᵀ) + (Z * Uᵀ) * Bᵀ = 0) :
    ∃ (Ztilde : Matrix n k ℝ) (Uhat : Matrix m k ℝ) (Ω : Matrix k k ℝ),
      Ztilde * Uhatᵀ = Z * Uᵀ ∧ (U * Uᵀ - Uhat * Uhatᵀ).PosSemidef ∧
        Ωᵀ = -Ω ∧ Ztilde * Ω = A * Ztilde + B * Uhat := by
  classical
  have hG_psd : (Zᵀ * Z).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Z
  have hG_herm : (Zᵀ * Z).IsHermitian := hG_psd.isHermitian
  set Q : Matrix k k ℝ := (hG_herm.eigenvectorUnitary : Matrix k k ℝ)
  set μ : k → ℝ := hG_herm.eigenvalues
  have hQ_orth : Q * Qᵀ = 1 := by
    have h : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hG_herm.eigenvectorUnitary
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial Q] at h
  have hdiag : Qᵀ * (Zᵀ * Z) * Q = Matrix.diagonal μ := by
    have h : Qᴴ * (Zᵀ * Z) * Q = Matrix.diagonal μ :=
      hG_herm.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial Q] at h
  let Ztilde : Matrix n k ℝ := Z * Q
  let Utilde : Matrix m k ℝ := U * Q
  have hZtZ : Ztildeᵀ * Ztilde = Matrix.diagonal μ := by
    change (Z * Q)ᵀ * (Z * Q) = Matrix.diagonal μ
    rw [Matrix.transpose_mul, Matrix.mul_assoc Qᵀ Zᵀ (Z * Q), ← Matrix.mul_assoc Zᵀ Z Q,
      ← Matrix.mul_assoc Qᵀ (Zᵀ * Z) Q, hdiag]
  have hcol_zero : ∀ l : k, μ l = 0 → ∀ i : n, Ztilde i l = 0 := by
    intro l hl i
    have hsum : (∑ r : n, (Ztilde r l) ^ 2) = 0 := by
      have hll : (Ztildeᵀ * Ztilde) l l = 0 := by rw [hZtZ]; simp [hl]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hll
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp hsum i (Finset.mem_univ i))
  let Uhat : Matrix m k ℝ := Matrix.of fun j l ↦ if μ l = 0 then 0 else Utilde j l
  have hZU : Ztilde * Uhatᵀ = Z * Uᵀ := by
    have h1 : Ztilde * Uhatᵀ = Ztilde * Utildeᵀ := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [Uhat, Matrix.of_apply]
      split_ifs with hl
      · simp [hcol_zero l hl i]
      · rfl
    rw [h1]; change (Z * Q) * (U * Q)ᵀ = Z * Uᵀ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Uᵀ, hQ_orth, Matrix.one_mul]
  have hUU_psd : (U * Uᵀ - Uhat * Uhatᵀ).PosSemidef := by
    have hUU : Utilde * Utildeᵀ = U * Uᵀ := by
      change (U * Q) * (U * Q)ᵀ = U * Uᵀ
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Uᵀ, hQ_orth,
        Matrix.one_mul]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
    · rw [star_trivial, ← hUU, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
      have hq : ∀ M : Matrix m k ℝ, v ⬝ᵥ ((M * Mᵀ) *ᵥ v) = (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := fun M ↦ by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [hq Utilde, hq Uhat]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hl_eq : (Uhatᵀ *ᵥ v) l = if μ l = 0 then 0 else (Utildeᵀ *ᵥ v) l := by
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Uhat, Matrix.of_apply]
        split_ifs with hl
        · simp
        · rfl
      rw [hl_eq]
      split_ifs
      · simp [mul_self_nonneg]
      · exact le_rfl
  have hZZt : Ztilde * Ztildeᵀ = Z * Zᵀ := by
    change (Z * Q) * (Z * Q)ᵀ = Z * Zᵀ
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Zᵀ, hQ_orth, Matrix.one_mul]
  let Mhat : Matrix n k ℝ := A * Ztilde + B * Uhat
  have hlyap_hat : Mhat * Ztildeᵀ + Ztilde * Mhatᵀ = 0 := by
    have hUZ : Uhat * Ztildeᵀ = U * Zᵀ := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hZU
    have hMZ : Mhat * Ztildeᵀ = A * (Z * Zᵀ) + B * (U * Zᵀ) := by
      dsimp only [Mhat]; rw [Matrix.add_mul, Matrix.mul_assoc, hZZt, Matrix.mul_assoc, hUZ]
    have hZM : Ztilde * Mhatᵀ = (Z * Zᵀ) * Aᵀ + (Z * Uᵀ) * Bᵀ := by
      have hAZt : (A * Ztilde)ᵀ = Ztildeᵀ * Aᵀ := Matrix.transpose_mul A Ztilde
      have hBUt : (B * Uhat)ᵀ = Uhatᵀ * Bᵀ := Matrix.transpose_mul B Uhat
      dsimp only [Mhat]
      rw [Matrix.transpose_add, hAZt, hBUt, Matrix.mul_add, ← Matrix.mul_assoc, hZZt,
        ← Matrix.mul_assoc, hZU]
    rw [hMZ, hZM]; ext i j
    have h := congrFun (congrFun hlyap i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at h ⊢; linear_combination h
  have hcomm_entry : ∀ a b : k, (Ztildeᵀ * Mhat) a b * μ b + μ a * (Ztildeᵀ * Mhat) b a = 0 := by
    intro a b
    have hprod := congrArg (fun Y ↦ Ztildeᵀ * Y * Ztilde) hlyap_hat
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at hprod
    have hc := congrFun (congrFun hprod a) b
    rw [Matrix.add_apply, Matrix.zero_apply] at hc
    have h1 : (Ztildeᵀ * (Mhat * Ztildeᵀ) * Ztilde) a b = (Ztildeᵀ * Mhat) a b * μ b := by
      rw [show Ztildeᵀ * (Mhat * Ztildeᵀ) * Ztilde = (Ztildeᵀ * Mhat) * (Ztildeᵀ * Ztilde) by
        simp only [Matrix.mul_assoc], hZtZ]; simp [Matrix.mul_diagonal]
    have h2 : (Ztildeᵀ * (Ztilde * Mhatᵀ) * Ztilde) a b = μ a * (Ztildeᵀ * Mhat) b a := by
      rw [show Ztildeᵀ * (Ztilde * Mhatᵀ) * Ztilde = (Ztildeᵀ * Ztilde) * (Mhatᵀ * Ztilde) by
        simp only [Matrix.mul_assoc], hZtZ]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      rw [Finset.sum_eq_single a (fun _ _ hj ↦ by simp [hj.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp [mul_comm]
    rwa [h1, h2] at hc
  let Ω : Matrix k k ℝ := Matrix.of fun a b ↦
    if μ a = 0 ∨ μ b = 0 then 0 else (Ztildeᵀ * Mhat) a b / μ a
  refine ⟨Ztilde, Uhat, Ω, hZU, hUU_psd, ?_, ?_⟩
  · ext a b; rw [Matrix.transpose_apply, Matrix.neg_apply]; dsimp only [Ω, Matrix.of_apply]
    by_cases ha : μ a = 0
    · simp [ha]
    · by_cases hb : μ b = 0
      · simp [hb]
      · have hab : ¬ (μ a = 0 ∨ μ b = 0) := fun h ↦ h.elim ha hb
        have hba : ¬ (μ b = 0 ∨ μ a = 0) := fun h ↦ h.elim hb ha
        simp only [hba, hab, ↓reduceIte]
        have hnum : (Ztildeᵀ * Mhat) b a * μ a + μ b * (Ztildeᵀ * Mhat) a b = 0 := by
          linear_combination hcomm_entry a b
        rw [eq_neg_iff_add_eq_zero,
          div_add_div ((Ztildeᵀ * Mhat) b a) ((Ztildeᵀ * Mhat) a b) hb ha, hnum, zero_div]
  · ext i l
    by_cases hl : μ l = 0
    · change (Ztilde * Ω) i l = Mhat i l
      simp [Mhat, Matrix.mul_apply, hcol_zero l hl, Uhat, Ω, hl]
    · have hprod := congrArg (· * Ztilde) hlyap_hat
      rw [Matrix.zero_mul, Matrix.add_mul] at hprod
      have hprod_col := congrFun (congrFun hprod i) l
      rw [Matrix.add_apply, Matrix.zero_apply] at hprod_col
      have hterm1 : (Mhat * Ztildeᵀ * Ztilde) i l = Mhat i l * μ l := by
        rw [Matrix.mul_assoc, hZtZ]; simp [Matrix.mul_diagonal]
      have hterm2 : (Ztilde * Mhatᵀ * Ztilde) i l = -(Ztilde * Ω) i l * μ l := by
        rw [Matrix.mul_assoc Ztilde Mhatᵀ Ztilde, Matrix.mul_apply, Matrix.mul_apply,
          neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [Ω, Matrix.of_apply]
        split_ifs with hal
        · rcases hal with ha | hl'
          · simp [hcol_zero a ha i]
          · exact absurd hl' hl
        · push Not at hal
          have hMt : (Mhatᵀ * Ztilde) a l = (Ztildeᵀ * Mhat) l a := by
            rw [← Matrix.transpose_apply (Ztildeᵀ * Mhat), Matrix.transpose_mul,
              Matrix.transpose_transpose]
          have hdiv_eq : (Ztildeᵀ * Mhat) l a = -((Ztildeᵀ * Mhat) a l / μ a * μ l) := by
            field_simp [hal.1]; linear_combination hcomm_entry a l
          rw [hMt, hdiv_eq]; ring
      rw [hterm1, hterm2] at hprod_col
      have hsub_zero : (Mhat i l - (Ztilde * Ω) i l) * μ l = 0 := by linear_combination hprod_col
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub_zero).resolve_right hl)).symm

private lemma trace_mul_posSemidef_nonneg {p : Type*} [Fintype p] {P Q : Matrix p p ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  classical
  open scoped MatrixOrder in
  let R : Matrix p p ℝ := CFC.sqrt P
  open scoped MatrixOrder in
  have hRR : R * Rᵀ = P := hP.sqrt_mul_transpose_sqrt
  have hpsd : (Rᵀ * Q * R).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ.conjTranspose_mul_mul_same R
  rw [← hRR, Matrix.mul_assoc, Matrix.trace_mul_comm R (Rᵀ * Q)]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa [dotProduct, mulVec, Pi.single_apply, Matrix.diag_apply] using
      hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)

private lemma posSemidef_feedthrough_sub_smul_of_freq {n m : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) {ε : ℝ}
    (hfreq : ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ)) -
      (ε : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) :
    (D + Dᵀ - ε • (1 : Matrix m m ℝ)).PosSemidef := by
  cases nonempty_fintype m
  have hp := isHurwitzPencil_of_isHurwitzStable hA
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨K, _, hK⟩ := hp.exists_norm_inv_le
  have hden : Tendsto (fun ω : ℝ ↦ K / (1 + |ω|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop 1 (tendsto_abs_atTop_atTop.comp tendsto_id))
  have hinv_pm : ∀ c : ℂ, c.re = 0 → ‖c‖ = 1 →
      Tendsto (fun ω : ℝ ↦ ((c * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹)
        atTop (𝓝 0) := fun c hre hnorm ↦ by
    open scoped Matrix.Norms.Frobenius in
    refine squeeze_zero_norm' (Eventually.of_forall fun ω ↦ ?_) hden
    have hre' : 0 ≤ (c * (ω : ℂ)).re := by simp [hre]
    simpa [hnorm] using hK (c * (ω : ℂ)) hre'
  let Φ_lin : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
    { toFun := fun M ↦ C.map Complex.ofReal * M * B.map Complex.ofReal
      map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  have hG1 : Tendsto (fun ω : ℝ ↦ transferFun A B C D (I * (ω : ℂ))) atTop
      (𝓝 (D.map Complex.ofReal)) := by
    have h0 := (Φ_lin.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (hinv_pm I (by simp) (by simp))).add (tendsto_const_nhds (x := D.map Complex.ofReal))
    simp only [Φ_lin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul,
      zero_add] at h0
    exact h0.congr fun ω ↦ (transferFun_eq A B C D (I * (ω : ℂ))).symm
  have hG2 : Tendsto (fun ω : ℝ ↦ (transferFun A B C D (-(I * (ω : ℂ))))ᵀ) atTop
      (𝓝 ((D.map Complex.ofReal)ᵀ)) := by
    have htr : Continuous (fun M : Matrix m m ℂ ↦ Mᵀ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    have h0 := (Φ_lin.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (hinv_pm (-I) (by simp) (by simp))).add (tendsto_const_nhds (x := D.map Complex.ofReal))
    simp only [Φ_lin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_zero, Matrix.zero_mul,
      zero_add] at h0
    exact (htr.continuousAt.tendsto.comp h0).congr fun ω ↦ by
      simp [transferFun_eq, neg_mul]
  have hpopov_lim : Tendsto (fun ω : ℝ ↦ popovFun A B C D (I * (ω : ℂ))) atTop
      (𝓝 ((D + Dᵀ).map Complex.ofReal)) := by
    have hsum := hG1.add hG2
    have hD : D.map Complex.ofReal + (D.map Complex.ofReal)ᵀ = (D + Dᵀ).map Complex.ofReal := by
      ext i j; simp
    rw [hD] at hsum; exact hsum.congr fun ω ↦ (popovFun_def A B C D (I * (ω : ℂ))).symm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one, add_comm]
  · rw [star_trivial]
    set vc : m → ℂ := Complex.ofReal ∘ v
    have hcont : Continuous fun M : Matrix m m ℂ ↦
        (star vc ⬝ᵥ ((M - (ε : ℂ) • (1 : Matrix m m ℂ)) *ᵥ vc)).re :=
      Complex.continuous_re.comp (continuous_const.dotProduct
        ((continuous_id.sub continuous_const).matrix_mulVec continuous_const))
    have hlim := hcont.continuousAt.tendsto.comp hpopov_lim
    have hval : (star vc ⬝ᵥ ((((D + Dᵀ).map Complex.ofReal) -
        (ε : ℂ) • (1 : Matrix m m ℂ)) *ᵥ vc)).re =
        v ⬝ᵥ ((D + Dᵀ - ε • (1 : Matrix m m ℝ)) *ᵥ v) := by
      have hm : (D + Dᵀ).map Complex.ofReal - (ε : ℂ) • (1 : Matrix m m ℂ) =
          (D + Dᵀ - ε • (1 : Matrix m m ℝ)).map Complex.ofReal := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hm]
      simp only [vc, dotProduct, mulVec, Function.comp_apply, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, Matrix.map_apply, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by norm_cast
    rw [hval] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun ω ↦
      (Complex.nonneg_iff.mp ((hfreq ω).dotProduct_mulVec_nonneg vc)).1)

private lemma sum_star_mulVec_dotProduct_mulVec {m₁ m₂ k : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype k] [DecidableEq k]
    (U_H : Matrix k k ℂ) (hU : U_H * U_Hᴴ = 1)
    (P : Matrix m₁ k ℝ) (Q : Matrix m₂ k ℝ) (M : Matrix m₁ m₂ ℝ) :
    (∑ a : k, star ((P.map Complex.ofReal) *ᵥ fun p ↦ U_H p a) ⬝ᵥ
      ((M.map Complex.ofReal) *ᵥ ((Q.map Complex.ofReal) *ᵥ fun p ↦ U_H p a))).re =
      (M * (Q * Pᵀ)).trace := by
  set Pc := P.map Complex.ofReal; set Qc := Q.map Complex.ofReal; set Mc := M.map Complex.ofReal
  have htr : (∑ a : k, star (Pc *ᵥ fun p ↦ U_H p a) ⬝ᵥ (Mc *ᵥ (Qc *ᵥ fun p ↦ U_H p a))) =
      ((Pc * U_H)ᴴ * (Mc * (Qc * U_H))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, mulVec, Pi.star_apply]
  have hsimp : ((Pc * U_H)ᴴ * (Mc * (Qc * U_H))).trace = (Mc * (Qc * Pcᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc U_Hᴴ Pcᴴ, Matrix.trace_mul_comm U_Hᴴ,
      Matrix.mul_assoc Pcᴴ, Matrix.mul_assoc Mc, Matrix.mul_assoc Qc U_H U_Hᴴ, hU,
      Matrix.mul_one, Matrix.trace_mul_comm Pcᴴ, Matrix.mul_assoc]
  have hreal : (Mc * (Qc * Pcᴴ)).trace = ((M * (Q * Pᵀ)).trace : ℂ) := by
    have hPcH : Pcᴴ = Pᵀ.map Complex.ofReal := by ext i j; simp [Pc]
    rw [hPcH, ← map_ofReal_mul, ← map_ofReal_mul]; simp [Matrix.trace, Matrix.diag_apply]
  rw [htr, hsimp, hreal, Complex.ofReal_re]

private lemma mimo_kyp_dual_contradiction {n m : Type*} [Fintype n] [DecidableEq n]
    [Finite m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfreq : ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ)) -
      (ε : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) :
    ∃ X : Matrix n n ℝ, X.IsSymm ∧ (kypMatrix A B C D X).PosDef := by
  cases nonempty_fintype m
  by_contra hno
  obtain ⟨W₁₁, W₁₂, W₂₂, hW_psd, hW_ne, hconst_le, hlyap⟩ :=
    hahn_banach_mimo_kyp_dual A B C D hno
  set k := n ⊕ m
  let W : Matrix k k ℝ := Matrix.fromBlocks W₁₁ W₁₂ W₁₂ᵀ W₂₂
  open scoped MatrixOrder in
  let V : Matrix k k ℝ := CFC.sqrt W
  open scoped MatrixOrder in
  have hW_fac : W = V * Vᵀ := hW_psd.sqrt_mul_transpose_sqrt.symm
  let Z : Matrix n k ℝ := Matrix.of fun i b ↦ V (Sum.inl i) b
  let U : Matrix m k ℝ := Matrix.of fun j b ↦ V (Sum.inr j) b
  have hW₁₁_eq : W₁₁ = Z * Zᵀ := by
    ext i j; simpa [W, Z, Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hW_fac (Sum.inl i)) (Sum.inl j)
  have hW₁₂_eq : W₁₂ = Z * Uᵀ := by
    ext i j; simpa [W, Z, U, Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hW_fac (Sum.inl i)) (Sum.inr j)
  have hW₂₂_eq : W₂₂ = U * Uᵀ := by
    ext i j; simpa [W, U, Matrix.mul_apply, Matrix.transpose_apply] using
      congrFun (congrFun hW_fac (Sum.inr i)) (Sum.inr j)
  have htr_pos : 0 < W₂₂.trace := by
    have hnn : 0 ≤ W₂₂.trace := by
      rw [hW₂₂_eq]
      exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg (U r b)
    rcases hnn.eq_or_lt with htr0 | htrp
    · exfalso
      have hU0 : U = 0 := by
        rw [hW₂₂_eq] at htr0; ext r b
        have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (U i a)).mp htr0.symm r (Finset.mem_univ r)
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          mul_self_nonneg (U r a)).mp hr b (Finset.mem_univ b))
      have hW₁₂_0 : W₁₂ = 0 := by rw [hW₁₂_eq, hU0, Matrix.transpose_zero, Matrix.mul_zero]
      have hW₂₂_0 : W₂₂ = 0 := by rw [hW₂₂_eq, hU0, Matrix.zero_mul]
      rw [hW₁₂_0, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]
        at hlyap
      have hW₁₁_0 := hA.eq_zero_of_mul_add_mul_transpose_eq_zero hlyap
      apply hW_ne; rw [hW₁₁_0, hW₁₂_0, hW₂₂_0, Matrix.transpose_zero]
      ext (_ | _) (_ | _) <;> rfl
    · exact htrp
  have hlyap' : A * (Z * Zᵀ) + (Z * Zᵀ) * Aᵀ + B * (U * Zᵀ) + (Z * Uᵀ) * Bᵀ = 0 := by
    have hW₁₂t : W₁₂ᵀ = U * Zᵀ := by
      rw [hW₁₂_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
    rwa [hW₁₁_eq, hW₁₂t, hW₁₂_eq] at hlyap
  obtain ⟨Ztilde, Uhat, Ω, hZU, hUU_psd, hΩ_skew, hZΩ⟩ :=
    skew_factor_of_lyapunov_eq_mimo A B Z U hlyap'
  let H : Matrix k k ℂ := I • (Ω.map Complex.ofReal)
  have hH_herm : H.IsHermitian := by
    ext a b
    simp only [H, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    have hskew : Ω b a = -Ω a b := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ_skew a) b
    rw [hskew]; push_cast; ring
  set U_H : Matrix k k ℂ := (hH_herm.eigenvectorUnitary : Matrix k k ℂ)
  set lam : k → ℝ := hH_herm.eigenvalues
  have hUH_mul : U_H * U_Hᴴ = 1 := Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hUH_star_mul : U_Hᴴ * U_H = 1 := Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  have hH_eig : H * U_H = U_H * Matrix.diagonal (Complex.ofReal ∘ lam) := by
    have hspec : H = U_H * Matrix.diagonal (Complex.ofReal ∘ lam) * U_Hᴴ :=
      hH_herm.spectral_theorem
    calc H * U_H = U_H * Matrix.diagonal (Complex.ofReal ∘ lam) * (U_Hᴴ * U_H) := by
          rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U_H * Matrix.diagonal (Complex.ofReal ∘ lam) := by
          rw [hUH_star_mul, Matrix.mul_one]
  set Ac := A.map Complex.ofReal; set Bc := B.map Complex.ofReal
  set Cc := C.map Complex.ofReal; set Dc := D.map Complex.ofReal
  set Zc := Ztilde.map Complex.ofReal; set Uc := Uhat.map Complex.ofReal
  set Ωc := Ω.map Complex.ofReal
  have hZcΩc : Zc * Ωc = Ac * Zc + Bc * Uc := by
    have hmap := congrArg (Matrix.map · Complex.ofReal) hZΩ
    rw [map_ofReal_mul] at hmap; ext i l
    simpa [Zc, Ωc, Ac, Bc, Uc, Matrix.mul_apply, Matrix.add_apply] using
      congrFun (congrFun hmap i) l
  have hmode_bound : ∀ a : k,
      ε * (star (Uc *ᵥ fun p ↦ U_H p a) ⬝ᵥ (Uc *ᵥ fun p ↦ U_H p a)).re ≤
        2 * (star (Uc *ᵥ fun p ↦ U_H p a) ⬝ᵥ (Cc *ᵥ (Zc *ᵥ fun p ↦ U_H p a))).re +
        (star (Uc *ᵥ fun p ↦ U_H p a) ⬝ᵥ (((D + Dᵀ).map Complex.ofReal) *ᵥ
          (Uc *ᵥ fun p ↦ U_H p a))).re := by
    intro a
    set ba : k → ℂ := fun p ↦ U_H p a; set ωa : ℝ := -lam a
    set za : n → ℂ := Zc *ᵥ ba; set va : m → ℂ := Uc *ᵥ ba
    have hHba : H *ᵥ ba = (lam a : ℂ) • ba := by
      ext p; have hp := congrFun (congrFun hH_eig p) a
      rw [Matrix.mul_diagonal] at hp
      simpa [ba, mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hp
    have hΩba : Ωc *ᵥ ba = (I * (ωa : ℂ)) • ba := by
      have h1 := congrArg ((-I) • ·) hHba
      have h2 : (-I) • (H *ᵥ ba) = Ωc *ᵥ ba := by
        rw [← Matrix.smul_mulVec]; congr 1
        dsimp only [H, Ωc]; rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      rw [h2, smul_smul] at h1; rw [h1]; congr 1; dsimp only [ωa]; push_cast; ring
    set Ma : Matrix n n ℂ := (I * (ωa : ℂ)) • (1 : Matrix n n ℂ) - Ac
    have hlin : Ma *ᵥ za = Bc *ᵥ va := by
      have h1 : (I * (ωa : ℂ)) • za = Zc *ᵥ (Ωc *ᵥ ba) := by
        dsimp only [za]; rw [hΩba, Matrix.mulVec_smul]
      have h2 : Zc *ᵥ (Ωc *ᵥ ba) = Ac *ᵥ za + Bc *ᵥ va := by
        rw [Matrix.mulVec_mulVec, hZcΩc, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h1, h2, add_sub_cancel_left]
    have hza : za = Ma⁻¹ *ᵥ (Bc *ᵥ va) := by
      have hMa_unit := (isHurwitzPencil_of_isHurwitzStable hA).2 (I * (ωa : ℂ)) (by simp)
      have hinv := congrArg (Ma⁻¹ *ᵥ ·) hlin
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul Ma ((Matrix.isUnit_iff_isUnit_det Ma).mp hMa_unit),
        one_mulVec] at hinv
    have hGa : transferFun A B C D (I * (ωa : ℂ)) *ᵥ va = Cc *ᵥ za + Dc *ᵥ va := by
      rw [transferFun_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hza]
    have hpopov_eq : popovFun A B C D (I * (ωa : ℂ)) =
        transferFun A B C D (I * (ωa : ℂ)) + (transferFun A B C D (I * (ωa : ℂ)))ᴴ := by
      rw [popovFun_def]; congr 1
      rw [transferFun_eq, transferFun_eq, Matrix.transpose_add, Matrix.conjTranspose_add,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv,
        Matrix.transpose_sub, Matrix.conjTranspose_sub, Matrix.transpose_smul,
        Matrix.conjTranspose_smul, Matrix.transpose_one, Matrix.conjTranspose_one]
      have hstar_s : star (I * (ωa : ℂ)) = -(I * (ωa : ℂ)) := by simp
      have hAcH : Acᴴ = Acᵀ := by ext i j; simp [Ac]
      have hBcH : Bcᴴ = Bcᵀ := by ext i j; simp [Bc]
      have hCcH : Ccᴴ = Ccᵀ := by ext i j; simp [Cc]
      have hDcH : Dcᴴ = Dcᵀ := by ext i j; simp [Dc]
      simp only [hstar_s, hAcH, hBcH, hCcH, hDcH, Ac, Bc, Cc, Dc]
    have hre_popov : (star va ⬝ᵥ (popovFun A B C D (I * (ωa : ℂ)) *ᵥ va)).re =
        2 * (star va ⬝ᵥ (Cc *ᵥ za)).re +
          (star va ⬝ᵥ (((D + Dᵀ).map Complex.ofReal) *ᵥ va)).re := by
      have h1 : (star va ⬝ᵥ (popovFun A B C D (I * (ωa : ℂ)) *ᵥ va)).re =
          2 * (star va ⬝ᵥ (transferFun A B C D (I * (ωa : ℂ)) *ᵥ va)).re := by
        rw [hpopov_eq, Matrix.add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mulVec,
          Complex.add_re, Complex.star_def, Complex.conj_re]; ring
      have hD_re : 2 * (star va ⬝ᵥ (Dc *ᵥ va)).re =
          (star va ⬝ᵥ (((D + Dᵀ).map Complex.ofReal) *ᵥ va)).re := by
        have hDsum : (D + Dᵀ).map Complex.ofReal = Dc + Dcᴴ := by ext i j; simp [Dc]
        rw [hDsum, Matrix.add_mulVec, dotProduct_add, star_dotProduct_conjTranspose_mulVec,
          Complex.add_re, Complex.star_def, Complex.conj_re]; ring
      rw [h1, hGa, dotProduct_add, Complex.add_re, mul_add, hD_re]
    have hre_nn : 0 ≤ (star va ⬝ᵥ ((popovFun A B C D (I * (ωa : ℂ)) -
        (ε : ℂ) • (1 : Matrix m m ℂ)) *ᵥ va)).re :=
      (Complex.nonneg_iff.mp ((hfreq ωa).dotProduct_mulVec_nonneg va)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hre_popov] at hre_nn; linarith
  have hsum_modes := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hmode_bound a
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Complex.re_sum] at hsum_modes
  have hS1 := sum_star_mulVec_dotProduct_mulVec U_H hUH_mul Uhat Ztilde C
  have hS2 := sum_star_mulVec_dotProduct_mulVec U_H hUH_mul Uhat Uhat (D + Dᵀ)
  have hS3 : (∑ a : k, star (Uc *ᵥ fun p ↦ U_H p a) ⬝ᵥ (Uc *ᵥ fun p ↦ U_H p a)).re =
      (Uhat * Uhatᵀ).trace := by
    have h1 : (1 : Matrix m m ℝ).map Complex.ofReal = (1 : Matrix m m ℂ) := by
      ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
    have h := sum_star_mulVec_dotProduct_mulVec U_H hUH_mul Uhat Uhat (1 : Matrix m m ℝ)
    rw [h1] at h; simpa [Matrix.one_mulVec, Matrix.one_mul] using h
  rw [hZU, ← hW₁₂_eq] at hS1; rw [Matrix.trace_mul_comm (D + Dᵀ)] at hS2
  rw [hS1, hS2, hS3] at hsum_modes
  have hrem_nn := trace_mul_posSemidef_nonneg (hW₂₂_eq ▸ hUU_psd)
    (posSemidef_feedthrough_sub_smul_of_freq hA B C D hfreq)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul] at hrem_nn
  nlinarith

private lemma posDef_of_isHurwitzStable_of_lyapunov_neg_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A X : Matrix n n ℝ} (hA : A.IsHurwitzStable) (hX : X.IsSymm)
    (hM : (-(Aᵀ * X + X * A)).PosDef) : X.PosDef := by
  have hX_psd : X.PosSemidef := hA.posSemidef_of_lyapunov_nonpos hX hM.posSemidef
  set M : Matrix n n ℝ := -(Aᵀ * X + X * A)
  open scoped MatrixOrder in let S : Matrix n n ℝ := CFC.sqrt M
  open scoped MatrixOrder in
  have hS_symm : Sᵀ = S := by
    have hh := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq
  open scoped MatrixOrder in
  have hSS : Sᵀ * S = M := by
    rw [hS_symm]; simpa [S, hS_symm] using hM.posSemidef.sqrt_mul_transpose_sqrt
  have hlyap : (-(Aᵀ * X + X * A) - Sᵀ * S).PosSemidef := by
    change (M - Sᵀ * S).PosSemidef; rw [hSS, sub_self]; exact Matrix.PosSemidef.zero
  have hobs : A.IsObservable S := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hv0 : S *ᵥ v = 0 := by simpa using hv 0
    exact hM.mulVec_injective (by simp [← hSS, ← Matrix.mulVec_mulVec, hv0])
  exact Matrix.posDef_of_isHurwitzStable_of_posSemidef_lyapunov_of_isObservable
    hA hX_psd hlyap hobs

/-- **Strict MIMO Kalman–Yakubovich–Popov (Positive Real) Lemma**: if `A` is Hurwitz stable and
the Popov function satisfies the uniform lower bound `Φ(iω) - ε I_m ≥ 0` for all `ω : ℝ` with
some `ε > 0`, then there exists a symmetric positive definite `X : Matrix n n ℝ` such that the KYP
block matrix `W(X)` is positive definite. -/
theorem exists_posDef_kypMatrix_posDef_of_isStrictlyPositiveReal
    {n m : Type*} [Fintype n] [DecidableEq n] [Finite m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfreq : ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ)) -
      (ε : ℂ) • (1 : Matrix m m ℂ)).PosSemidef) :
    ∃ X : Matrix n n ℝ, X.IsSymm ∧ X.PosDef ∧ (kypMatrix A B C D X).PosDef := by
  cases nonempty_fintype m
  obtain ⟨X, hX_symm, hKYP⟩ := mimo_kyp_dual_contradiction hA B C D hε hfreq
  have hneg : (-(Aᵀ * X + X * A)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX_symm.eq,
        add_comm], fun x hx ↦ ?_⟩
    rw [star_trivial]
    have hpos := hKYP.dotProduct_mulVec_pos
      (fun h0 : Sum.elim x (0 : m → ℝ) = 0 ↦ hx (funext fun i ↦ congrFun h0 (Sum.inl i)))
    rw [star_trivial, dotProduct_kypMatrix_mulVec A B C D hX_symm x 0] at hpos
    have hsymX : x ⬝ᵥ (Aᵀ *ᵥ (X *ᵥ x)) = x ⬝ᵥ (X *ᵥ (A *ᵥ x)) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, ← mulVec_transpose,
        hX_symm.eq, dotProduct_comm]
    have hq : x ⬝ᵥ ((-(Aᵀ * X + X * A)) *ᵥ x) =
        2 * ((C *ᵥ x + D *ᵥ (0 : m → ℝ)) ⬝ᵥ (0 : m → ℝ) -
          x ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ (0 : m → ℝ)))) := by
      simp only [Matrix.neg_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg,
        dotProduct_add, Matrix.mulVec_zero, dotProduct_zero, add_zero, hsymX]; ring
    rwa [hq]
  exact ⟨X, hX_symm, posDef_of_isHurwitzStable_of_lyapunov_neg_posDef hA hX_symm hneg, hKYP⟩

end StrictMimoKYP

/-! ### 3. Non-Strict MIMO KYP Lemma via Controllability Steering and Compactness -/

section NonstrictMimoKYP

private lemma exists_steering_trajectory {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B) (x₀ : n → ℝ) :
    ∃ (x : ℝ → n → ℝ) (u : ℝ → m → ℝ),
      Continuous u ∧ (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
      x 0 = 0 ∧ x 1 = x₀ := by
  set Wc : Matrix n n ℝ := Matrix.continuousControllabilityGramian A B 1
  have hWc_det : IsUnit Wc.det :=
    isUnit_iff_ne_zero.mpr (hctrl.posDef_continuousControllabilityGramian zero_lt_one).det_pos.ne'
  set w₀ : n → ℝ := Wc⁻¹ *ᵥ x₀
  let u : ℝ → m → ℝ := fun s ↦ Bᵀ *ᵥ (NormedSpace.exp ((1 - s) • Aᵀ) *ᵥ w₀)
  let g : ℝ → n → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)
  let G : ℝ → n → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  let x : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • A) *ᵥ G t
  have hu_cont : Continuous u :=
    continuous_const.matrix_mulVec
      (((continuous_exp_smul_real Aᵀ).comp (continuous_const.sub continuous_id)).matrix_mulVec
        continuous_const)
  have hg_cont : Continuous g :=
    ((continuous_exp_smul_real A).comp continuous_neg).matrix_mulVec
      (continuous_const.matrix_mulVec hu_cont)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := fun t ↦ by
    have hexp_ij : ∀ i j : n, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) i j)
        ((A * NormedSpace.exp (t • A)) i j) t := fun i j ↦ by
      open scoped Matrix.Norms.L2Operator in
      have h : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
          (A * NormedSpace.exp (t • A)) t := by
        let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
        exact hasDerivAt_exp_smul_const' A t
      open scoped Matrix.Norms.L2Operator in
      exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h
    have hx_i : ∀ i : n, HasDerivAt (fun r : ℝ ↦ x r i)
        (((A * NormedSpace.exp (t • A)) *ᵥ G t + NormedSpace.exp (t • A) *ᵥ g t) i) t := fun i ↦ by
      convert HasDerivAt.fun_sum (u := Finset.univ)
        (fun j _ ↦ (hexp_ij i j).mul (hasDerivAt_pi.mp (hG_deriv t) j)) using 1
      · rfl
      · simp [mulVec, dotProduct, Finset.sum_add_distrib]
    refine (hasDerivAt_pi.mpr hx_i).congr_deriv ?_
    have hexp_cancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    dsimp only [x, g]
    rw [← Matrix.mulVec_mulVec _ A, Matrix.mulVec_mulVec _ (NormedSpace.exp (t • A)),
      hexp_cancel, Matrix.one_mulVec]
  have hx1 : x 1 = x₀ := by
    have hcomm : NormedSpace.exp ((1 : ℝ) • A) *ᵥ ∫ s in (0 : ℝ)..1, g s =
        ∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s :=
      ((NormedSpace.exp ((1 : ℝ) • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable 0 1)).symm
    have hexp_sub : ∀ s : ℝ,
        NormedSpace.exp ((1 : ℝ) • A) * NormedSpace.exp ((-s) • A) =
          NormedSpace.exp ((1 - s) • A) := fun s ↦ by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left 1).smul_right (-s)),
        ← add_smul, ← sub_eq_add_neg]
    have hint_eq : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s) =
        ∫ v in (0 : ℝ)..1,
          (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ w₀ := by
      have hcongr : (∫ s in (0 : ℝ)..1, NormedSpace.exp ((1 : ℝ) • A) *ᵥ g s) =
          ∫ s in (0 : ℝ)..1,
            (NormedSpace.exp ((1 - s) • A) * (B * Bᵀ) * NormedSpace.exp ((1 - s) • Aᵀ)) *ᵥ w₀ := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [g, u]
        rw [Matrix.mulVec_mulVec, hexp_sub s, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      rw [hcongr]
      simpa using intervalIntegral.integral_comp_sub_left
        (fun v : ℝ ↦ (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ w₀)
        (1 : ℝ) (a := 0) (b := 1)
    have hWc_mul : (∫ v in (0 : ℝ)..1,
        (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) *ᵥ w₀) = Wc *ᵥ w₀ := by
      open scoped Matrix.Norms.L2Operator in
      let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
        { toFun := fun M ↦ M *ᵥ w₀
          map_add' := fun M N ↦ Matrix.add_mulVec M N w₀
          map_smul' := fun c M ↦ Matrix.smul_mulVec c M w₀
          cont := continuous_id.matrix_mulVec continuous_const }
      open scoped Matrix.Norms.L2Operator in
      have hcont_mat : Continuous fun v : ℝ ↦
          NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) :=
        ((continuous_exp_smul_real A).mul continuous_const).mul (continuous_exp_smul_real Aᵀ)
      open scoped Matrix.Norms.L2Operator in
      simpa [Wc, Matrix.continuousControllabilityGramian_def, L] using
        L.intervalIntegral_comp_comm (hcont_mat.intervalIntegrable 0 1)
    dsimp only [x, G]; rw [hcomm, hint_eq, hWc_mul]
    dsimp only [w₀]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Wc hWc_det, Matrix.one_mulVec]
  exact ⟨x, u, hu_cont, hx_deriv, by simp [x, G], hx1⟩

private lemma abs_entry_le_of_posSemidef {n : Type*} [Finite n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (i j : n) : |P i j| ≤ (P i i + P j j) / 2 := by
  classical
  cases nonempty_fintype n
  have hsym : P j i = P i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hP.isHermitian.isSymm.eq i) j
  have hquad : ∀ a b : ℝ,
      (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ)) ⬝ᵥ
        (P *ᵥ (a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ))) =
      a ^ 2 * P i i + 2 * a * b * P i j + b ^ 2 * P j j := fun a b ↦ by
    have hsing : ∀ r s : n, Pi.single r (1 : ℝ) ⬝ᵥ (P *ᵥ Pi.single s (1 : ℝ)) = P r s :=
      fun _ _ ↦ by simp [dotProduct, mulVec, Pi.single_apply]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hsing, hsym]; ring
  have hp1 : 0 ≤ P i i + 2 * P i j + P j j := by
    have h := hP.dotProduct_mulVec_nonneg ((1 : ℝ) • Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
    rw [star_trivial, hquad 1 1] at h; linarith
  have hm1 : 0 ≤ P i i - 2 * P i j + P j j := by
    have h := hP.dotProduct_mulVec_nonneg ((1 : ℝ) • Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
    rw [star_trivial, hquad 1 (-1)] at h; linarith
  rw [abs_le]; constructor <;> linarith

/-- **Non-strict MIMO Kalman–Yakubovich–Popov (Positive Real) Lemma**: if `A` is Hurwitz stable,
`(A, B, C)` is minimal (controllable and observable), and `(A, B, C, D)` is positive real, then
there exists a symmetric positive definite `X : Matrix n n ℝ` satisfying the KYP inequality
`W(X) ≥ 0`. -/
theorem exists_posDef_kypMatrix_posSemidef_of_isPositiveReal
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} {C : Matrix m n ℝ}
    (hmin : IsMinimal A B C) (D : Matrix m m ℝ) (hpr : IsPositiveReal A B C D) :
    ∃ X : Matrix n n ℝ, X.PosDef ∧ (kypMatrix A B C D X).PosSemidef := by
  classical
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let Dk : ℕ → Matrix m m ℝ := fun k ↦ D + (ε k / 2) • (1 : Matrix m m ℝ)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hε_le_one : ∀ k : ℕ, ε k ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hex : ∀ k : ℕ, ∃ X : Matrix n n ℝ,
      X.IsSymm ∧ X.PosDef ∧ (kypMatrix A B C (Dk k) X).PosDef := fun k ↦ by
    refine exists_posDef_kypMatrix_posDef_of_isStrictlyPositiveReal hA B C (Dk k) (hε_pos k) ?_
    intro ω
    have hpop : popovFun A B C (Dk k) (I * (ω : ℂ)) - (ε k : ℂ) • (1 : Matrix m m ℂ) =
        popovFun A B C D (I * (ω : ℂ)) := by
      have hDk_map : (Dk k).map Complex.ofReal =
          D.map Complex.ofReal + ((ε k / 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [Dk, hij]
      have hhalf : ((ε k / 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) +
          ((ε k / 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ) = (ε k : ℂ) • (1 : Matrix m m ℂ) := by
        rw [← add_smul]; congr 1; push_cast; ring
      rw [popovFun_def, popovFun_def, transferFun_eq, transferFun_eq, transferFun_eq,
        transferFun_eq, hDk_map, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.transpose_one, ← hhalf]; abel
    rw [hpop]; exact (isPositiveReal_iff.mp hpr) ω
  choose Xk hXk_symm hXk_pd hXk_kyp using hex
  have hdiag_bound : ∀ i : n, ∃ M : ℝ, ∀ k : ℕ, Xk k i i ≤ M := fun i ↦ by
    obtain ⟨x, u, hu_cont, hx_deriv, hx0, hx1⟩ :=
      exists_steering_trajectory (isMinimal_iff.mp hmin).1 (Pi.single i (1 : ℝ))
    let y : ℝ → m → ℝ := fun t ↦ C *ᵥ x t + D *ᵥ u t
    refine ⟨2 * ∫ τ in (0 : ℝ)..1, (y τ ⬝ᵥ u τ + (1 / 2 : ℝ) * (u τ ⬝ᵥ u τ)), fun k ↦ ?_⟩
    let yk : ℝ → m → ℝ := fun t ↦ C *ᵥ x t + Dk k *ᵥ u t
    have hdiss := kyp_dissipation_inequality (hXk_symm k) (hXk_kyp k).posSemidef
      (isLTITrajectory_iff.mpr ⟨hu_cont, hx_deriv, fun _ ↦ rfl⟩) zero_le_one
    have hsing : Pi.single i (1 : ℝ) ⬝ᵥ (Xk k *ᵥ Pi.single i 1) = Xk k i i := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hx0, hx1, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero, hsing] at hdiss
    have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
    have hyk_cont : Continuous fun τ ↦ yk τ ⬝ᵥ u τ :=
      ((continuous_const.matrix_mulVec hx_cont).add
        (continuous_const.matrix_mulVec hu_cont)).dotProduct hu_cont
    have hrhs_cont : Continuous fun τ ↦ y τ ⬝ᵥ u τ + (1 / 2 : ℝ) * (u τ ⬝ᵥ u τ) :=
      (((continuous_const.matrix_mulVec hx_cont).add
        (continuous_const.matrix_mulVec hu_cont)).dotProduct hu_cont).add
        (continuous_const.mul (hu_cont.dotProduct hu_cont))
    have hint_le : (∫ τ in (0 : ℝ)..1, yk τ ⬝ᵥ u τ) ≤
        ∫ τ in (0 : ℝ)..1, (y τ ⬝ᵥ u τ + (1 / 2 : ℝ) * (u τ ⬝ᵥ u τ)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hyk_cont.intervalIntegrable 0 1) (hrhs_cont.intervalIntegrable 0 1) fun τ _ ↦ ?_
      have heq : yk τ ⬝ᵥ u τ = y τ ⬝ᵥ u τ + (ε k / 2) * (u τ ⬝ᵥ u τ) := by
        simp only [yk, y, Dk, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
      rw [heq]
      have huu : 0 ≤ u τ ⬝ᵥ u τ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have hε2 : ε k / 2 ≤ 1 / 2 := by linarith [hε_le_one k]
      nlinarith
    linarith
  choose M hM using hdiag_bound
  set R : ℝ := ∑ i : n, max (M i) 0
  have hM_le_R : ∀ i : n, M i ≤ R := fun i ↦
    (le_max_left (M i) 0).trans (Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0)
      (Finset.mem_univ i))
  let K₀ : Set (n → n → ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-R) R
  have hK₀_compact : IsCompact K₀ :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hXk_mem : ∀ k : ℕ, (fun i j ↦ Xk k i j) ∈ K₀ := fun k i _ j _ ↦ by
    rw [Set.mem_Icc, ← abs_le]
    have habs := abs_entry_le_of_posSemidef (hXk_pd k).posSemidef i j
    linarith [(hM i k).trans (hM_le_R i), (hM j k).trans (hM_le_R j)]
  obtain ⟨X₀, _, φ, hφ_mono, hφ_lim₀⟩ := hK₀_compact.tendsto_subseq hXk_mem
  let X : Matrix n n ℝ := Matrix.of X₀
  have hφ_lim : Tendsto (Xk ∘ φ) atTop (𝓝 X) := by
    have hcont_of : Continuous (Matrix.of : (n → n → ℝ) → Matrix n n ℝ) :=
      continuous_id.matrixOf
    exact hcont_of.continuousAt.tendsto.comp hφ_lim₀
  have hX_symm : X.IsSymm := by
    ext i j
    have h1 : Tendsto (fun k ↦ Xk (φ k) j i) atTop (𝓝 (X j i)) :=
      (continuous_id.matrix_elem j i).continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun k ↦ Xk (φ k) i j) atTop (𝓝 (X i j)) :=
      (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hφ_lim
    rw [show (fun k ↦ Xk (φ k) j i) = (fun k ↦ Xk (φ k) i j) from
      funext fun k ↦ (hXk_symm (φ k)).apply i j] at h1
    exact tendsto_nhds_unique h1 h2
  have hX_psd : X.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hX_symm, fun v ↦ ?_⟩
    rw [star_trivial]
    have hcont : Continuous fun M : Matrix n n ℝ ↦ v ⬝ᵥ (M *ᵥ v) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hφ_lim) (Eventually.of_forall fun k ↦ by
      simpa [star_trivial] using (hXk_pd (φ k)).posSemidef.dotProduct_mulVec_nonneg v)
  have hDk_lim : Tendsto (fun k ↦ Dk (φ k)) atTop (𝓝 D) := by
    have hε_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    have hhalf : Tendsto (fun k ↦ (ε (φ k) / 2) • (1 : Matrix m m ℝ)) atTop (𝓝 0) := by
      simpa using (hε_lim.div_const 2).smul (tendsto_const_nhds (x := (1 : Matrix m m ℝ)))
    simpa [Dk] using tendsto_const_nhds.add hhalf
  have hKYP_psd : (kypMatrix A B C D X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (kypMatrix_isSymm A B C D hX_symm), fun v ↦ ?_⟩
    rw [star_trivial]
    have hkyp_cont : Continuous fun p : Matrix m m ℝ × Matrix n n ℝ ↦ kypMatrix A B C p.1 p.2 := by
      refine continuous_matrix fun a b ↦ ?_
      rcases a with i | i <;> rcases b with j | j
      · simp only [kypMatrix_inl_inl]
        exact ((continuous_const.matrix_mul continuous_snd).sub
          (continuous_snd.matrix_mul continuous_const)).matrix_elem i j
      · simp only [kypMatrix_inl_inr]
        exact (continuous_const.sub (continuous_snd.matrix_mul continuous_const)).matrix_elem i j
      · simp only [kypMatrix_inr_inl]
        exact (continuous_const.sub (continuous_const.matrix_mul continuous_snd)).matrix_elem i j
      · simp only [kypMatrix_inr_inr]
        exact (continuous_fst.add continuous_fst.matrix_transpose).matrix_elem i j
    have hcont : Continuous fun p : Matrix m m ℝ × Matrix n n ℝ ↦
        v ⬝ᵥ (kypMatrix A B C p.1 p.2 *ᵥ v) :=
      continuous_const.dotProduct (hkyp_cont.matrix_mulVec continuous_const)
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp (hDk_lim.prodMk_nhds hφ_lim))
      (Eventually.of_forall fun k ↦ by
        simpa [star_trivial] using (hXk_kyp (φ k)).posSemidef.dotProduct_mulVec_nonneg v)
  exact ⟨X, posDef_of_posSemidef_kypMatrix_of_isObservable (isMinimal_iff.mp hmin).2
    hX_psd hKYP_psd, hKYP_psd⟩

end NonstrictMimoKYP

end Papers.arxiv_2103_13194
