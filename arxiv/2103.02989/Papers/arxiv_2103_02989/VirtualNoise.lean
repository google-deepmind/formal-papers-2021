module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Pázman, Markus Hainy, Werner G.
   Müller, "A convex approach to optimum design of experiments with correlated observations",
   arXiv:2103.02989, https://arxiv.org/abs/2103.02989. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Virtual Noise Design Polytopes and Perturbed Information Matrices

This module formalizes the foundational objects and structural theorems for convex experimental
design under correlated observations via virtual noise, following Pázman, Hainy, and Müller
(`arXiv:2103.02989v3`):

1. **Minimal eigenvalue and shifted covariance positivity**: defines `minEigenvalue` for a finite
   real symmetric covariance matrix `C` as a transparent abbreviation for
   `Matrix.IsHermitian.minEigenvalue` from `PaperLib.Analysis.Matrix.HermitianInverse`,
   identifies it with the last sorted eigenvalue `eigenvalues₀`, and characterizes
   `(C - κ • 1).PosDef ↔ κ < minEigenvalue C hC` together with positivity consequences for `C`
   and `minEigenvalue`.
2. **Exact and uncorrelated information matrices and Gauss–Markov optimality**: defines the
   submatrices `exactCovMatrix` and `exactDesignMatrix`, the exact design information matrix
   `exactInfoMatrix`, the best linear unbiased estimator weight matrix `blueWeightMatrix` with its
   unbiasedness, covariance identity, and Gauss–Markov Loewner optimality, and the uncorrelated
   information matrices `kieferInfoMatrix` and `uncorrInfoMatrix`.
3. **Restricted design polytopes and the hypersimplex convex-hull theorem**: defines
   `designSupport`, `designPolytope` (`Ξ`), `uniformDesign`, `exactDesignMeasure`, `posDesignSet`
   (`Ξ_+`), and `epsDesignPolytope` (`Ξ^ε`); characterizes nonemptiness and exact `k`-point design
   membership in `Ξ`; proves that `Ξ` equals the convex hull of all `n`-point exact designs; and
   establishes `⋃ ε > 0, Ξ^ε = Ξ_+` and `closure Ξ_+ = Ξ`.
4. **Virtual noise variance, perturbed information matrices, and the quadratic form `γ_u`**:
   defines `virtualNoiseVar`, `virtualNoiseDiag` (`W(ξ)`), `auxHMatrix` (`H(ξ)`), `infoMatrix`
   (`M(ξ)`), and `gammaForm` (`γ_u(ξ)`); proves full-support formulas, symmetry, positive
   semidefiniteness, full-rank positive definiteness, exact-design specialization `M(ξ_T) = M_T`,
   uncorrelated specialization `M(ξ) = (n / σ^2) M^Kiefer_ξ`, and the quadratic form identity
   `t ⬝ᵥ (M(ξ) *ᵥ t) = γ_{F *ᵥ t}(ξ)`.

## Main declarations

- `Papers.«arxiv-2103.02989».minEigenvalue`,
  `Papers.«arxiv-2103.02989».minEigenvalue_eq_eigenvalues₀_last`,
  `Papers.«arxiv-2103.02989».posDef_sub_smul_one_iff_lt_minEigenvalue`.
- `Papers.«arxiv-2103.02989».exactCovMatrix`, `Papers.«arxiv-2103.02989».exactDesignMatrix`,
  `Papers.«arxiv-2103.02989».exactInfoMatrix`, `Papers.«arxiv-2103.02989».blueWeightMatrix`,
  `Papers.«arxiv-2103.02989».posSemidef_cov_sub_inv_exactInfoMatrix`,
  `Papers.«arxiv-2103.02989».kieferInfoMatrix`, `Papers.«arxiv-2103.02989».uncorrInfoMatrix`.
- `Papers.«arxiv-2103.02989».designSupport`, `Papers.«arxiv-2103.02989».designPolytope`,
  `Papers.«arxiv-2103.02989».uniformDesign`, `Papers.«arxiv-2103.02989».exactDesignMeasure`,
  `Papers.«arxiv-2103.02989».exactDesignMeasure_mem_designPolytope_iff`,
  `Papers.«arxiv-2103.02989».convexHull_exactDesignMeasure_eq_designPolytope`,
  `Papers.«arxiv-2103.02989».posDesignSet`, `Papers.«arxiv-2103.02989».epsDesignPolytope`,
  `Papers.«arxiv-2103.02989».iUnion_epsDesignPolytope_eq_posDesignSet`,
  `Papers.«arxiv-2103.02989».closure_posDesignSet_eq_designPolytope`.
- `Papers.«arxiv-2103.02989».virtualNoiseVar`, `Papers.«arxiv-2103.02989».virtualNoiseDiag`,
  `Papers.«arxiv-2103.02989».auxHMatrix`, `Papers.«arxiv-2103.02989».infoMatrix`,
  `Papers.«arxiv-2103.02989».infoMatrix_exactDesignMeasure`,
  `Papers.«arxiv-2103.02989».infoMatrix_smul_one`,
  `Papers.«arxiv-2103.02989».exists_infoMatrix_smul_one_ne_kieferInfoMatrix`,
  `Papers.«arxiv-2103.02989».gammaForm`,
  `Papers.«arxiv-2103.02989».dotProduct_infoMatrix_mulVec_eq_gammaForm`.

## Source correspondence

Corresponds to `phm.tex` (`arXiv:2103.02989v3`):
- `\label{subsec:setup}`, `\label{setup}`, `\label{FIMuncorr}` (Section 2.1, lines 130–185) and
  Appendix A.3 (line 958): `exactCovMatrix`, `exactDesignMatrix`, `exactInfoMatrix`,
  `blueWeightMatrix`, `kieferInfoMatrix`, `uncorrInfoMatrix`.
- Section 2.3 (`\label{perturbed}`, `\label{FIMvirtual}`, `\label{FIMvirtual2}`, lines 228–293),
  Section 2.4 (`\label{H}`, lines 320–380), and Section 3 (line 556): `minEigenvalue`,
  `designPolytope`, `exactDesignMeasure`, `posDesignSet`, `epsDesignPolytope`, `virtualNoiseVar`,
  `virtualNoiseDiag`, `auxHMatrix`, `infoMatrix`, `infoMatrix_exactDesignMeasure`,
  `convexHull_exactDesignMeasure_eq_designPolytope` (also Appendix A.2, lines 933–936).
- Appendix A.1 (lines 766–776, 860): `gammaForm`, `dotProduct_infoMatrix_mulVec_eq_gammaForm`.

## Formalization notes

In Section 2.3 (`phm.tex`, line 286, `arXiv:2103.02989v3`), the prose states that for uncorrelated
observations with constant variance `C = σ^2 I` and `κ = σ^2` one obtains `M(ξ) = M_ξ`, the
information matrix from Kiefer's design theory. Direct evaluation gives
`C + W(ξ) = (σ^2 / n) diag(ξ⁻¹)` on `Ξ_+`, so
`M(ξ) = (n / σ^2) ∑_x ξ(x) f(x) f(x)ᵀ = (n / σ^2) M^Kiefer_ξ = n M^uncorr_ξ`, differing by a
constant factor `n / σ^2` from Equation `\label{FIMuncorr}` (line 170) and by `n` from the
variance-normalized matrix in Appendix A.3 (line 958). Because `n` and `σ^2` are positive constants
independent of `ξ`, design rankings under scale-covariant optimality criteria are unaffected, while
exact matrix equality fails for `n ≥ 2`; see `infoMatrix_smul_one` and
`exists_infoMatrix_smul_one_ne_kieferInfoMatrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_02989

open Filter Set Topology
open scoped Matrix

/-! ### 1. Minimal Eigenvalue and Shifted Covariance Positivity -/

section MinEigenvalue

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The minimal eigenvalue `λ_min(C)` of a finite real symmetric (`IsHermitian`) matrix `C` on a
nonempty design space `X`, defined via `Matrix.IsHermitian.minEigenvalue`. -/
abbrev minEigenvalue [Nonempty X] (C : Matrix X X ℝ) (hC : C.IsHermitian) : ℝ :=
  hC.minEigenvalue

theorem minEigenvalue_def [Nonempty X] (C : Matrix X X ℝ) (hC : C.IsHermitian) :
    minEigenvalue C hC = Finset.univ.inf' Finset.univ_nonempty hC.eigenvalues := by
  apply le_antisymm
  · exact Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ hC.minEigenvalue_le_eigenvalues x
  · obtain ⟨x, hx⟩ := hC.isLeast_range_eigenvalues_minEigenvalue.1
    exact (Finset.inf'_le hC.eigenvalues (Finset.mem_univ x)).trans_eq hx

/-- Every `X`-indexed eigenvalue of `C` is bounded below by `minEigenvalue C hC`. -/
theorem minEigenvalue_le_eigenvalues [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (x : X) : minEigenvalue C hC ≤ hC.eigenvalues x :=
  hC.minEigenvalue_le_eigenvalues x

@[simp, grind =]
theorem le_minEigenvalue_iff [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian) {c : ℝ} :
    c ≤ minEigenvalue C hC ↔ ∀ x : X, c ≤ hC.eigenvalues x := by
  simp [minEigenvalue_def]

@[simp, grind =]
theorem lt_minEigenvalue_iff [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian) {c : ℝ} :
    c < minEigenvalue C hC ↔ ∀ x : X, c < hC.eigenvalues x := by
  simp [minEigenvalue_def]

/-- `minEigenvalue C hC` coincides with the last entry of the decreasingly sorted eigenvalue tuple
`hC.eigenvalues₀`. -/
theorem minEigenvalue_eq_eigenvalues₀_last [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian) :
    minEigenvalue C hC =
      hC.eigenvalues₀ ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
  hC.minEigenvalue_eq_eigenvalues₀_last

/-- For a real symmetric matrix `C` on a nonempty finite space `X`, the shifted matrix
`C - κ • 1` is positive definite if and only if `κ < minEigenvalue C hC`. -/
theorem posDef_sub_smul_one_iff_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ}
    (hC : C.IsHermitian) {κ : ℝ} :
    (C - κ • (1 : Matrix X X ℝ)).PosDef ↔ κ < minEigenvalue C hC := by
  let U := hC.eigenvectorUnitary
  have hunit : IsUnit (U : Matrix X X ℝ) := Unitary.isUnit_coe
  have hspec : C - κ • (1 : Matrix X X ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U
        (Matrix.diagonal fun x ↦ hC.eigenvalues x - κ) := by
    conv_lhs => rw [hC.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix X X ℝ) U), ← map_smul, ← map_sub]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hspec, Unitary.conjStarAlgAut_apply, Matrix.IsUnit.posDef_star_right_conjugate_iff hunit,
    Matrix.posDef_diagonal_iff, lt_minEigenvalue_iff]
  exact forall_congr' fun _ ↦ sub_pos

/-- A real symmetric matrix `C` on a nonempty finite space `X` is positive definite if and only if
`0 < minEigenvalue C hC`. -/
theorem posDef_iff_minEigenvalue_pos [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian) :
    C.PosDef ↔ 0 < minEigenvalue C hC :=
  hC.posDef_iff_minEigenvalue_pos

/-- If `C` is Hermitian and `0 ≤ κ < minEigenvalue C hC`, then `C` is positive definite. -/
theorem posDef_of_nonneg_lt_minEigenvalue [Nonempty X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    {κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ : κ < minEigenvalue C hC) : C.PosDef :=
  (posDef_iff_minEigenvalue_pos hC).mpr (lt_of_le_of_lt hκ₀ hκ)

/-- If `C` is positive definite on a nonempty finite space `X`, its minimal eigenvalue is strictly
positive. -/
theorem minEigenvalue_pos_of_posDef [Nonempty X] {C : Matrix X X ℝ} (hC : C.PosDef) :
    0 < minEigenvalue C hC.isHermitian :=
  hC.minEigenvalue_pos

end MinEigenvalue

/-! ### 2. Exact & Uncorrelated Information Matrices and Gauss–Markov BLUE -/

section ExactAndUncorrInfo

variable {X P : Type*}

/-- Principal submatrix `C(T)` of the covariance matrix `C` restricted to `T : Finset X`. -/
def exactCovMatrix (C : Matrix X X ℝ) (T : Finset X) : Matrix T T ℝ :=
  C.submatrix Subtype.val Subtype.val

theorem exactCovMatrix_def (C : Matrix X X ℝ) (T : Finset X) :
    exactCovMatrix C T = C.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem exactCovMatrix_apply (C : Matrix X X ℝ) (T : Finset X) (x y : T) :
    exactCovMatrix C T x y = C x.1 y.1 := by rfl

/-- Row-restricted design matrix `F(T)` corresponding to observations at `T : Finset X`. -/
def exactDesignMatrix (F : Matrix X P ℝ) (T : Finset X) : Matrix T P ℝ :=
  F.submatrix Subtype.val id

theorem exactDesignMatrix_def (F : Matrix X P ℝ) (T : Finset X) :
    exactDesignMatrix F T = F.submatrix Subtype.val id := by rfl

@[simp, grind =]
theorem exactDesignMatrix_apply (F : Matrix X P ℝ) (T : Finset X) (x : T) (j : P) :
    exactDesignMatrix F T x j = F x.1 j := by rfl

/-- Fisher information matrix `M_T = F(T)ᵀ C(T)⁻¹ F(T)` of an exact unreplicated design `T`. -/
def exactInfoMatrix [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (T : Finset X) :
    Matrix P P ℝ :=
  (exactDesignMatrix F T)ᵀ * (exactCovMatrix C T)⁻¹ * exactDesignMatrix F T

theorem exactInfoMatrix_def [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (T : Finset X) :
    exactInfoMatrix C F T =
      (exactDesignMatrix F T)ᵀ * (exactCovMatrix C T)⁻¹ * exactDesignMatrix F T := by rfl

/-- `exactCovMatrix C T` is symmetric (`IsHermitian`) whenever `C` is. -/
theorem isHermitian_exactCovMatrix {C : Matrix X X ℝ} (hC : C.IsHermitian) (T : Finset X) :
    (exactCovMatrix C T).IsHermitian :=
  hC.submatrix Subtype.val

/-- `exactCovMatrix C T` is positive semidefinite whenever `C` is. -/
theorem posSemidef_exactCovMatrix {C : Matrix X X ℝ} (hC : C.PosSemidef) (T : Finset X) :
    (exactCovMatrix C T).PosSemidef :=
  hC.submatrix Subtype.val

/-- `exactCovMatrix C T` is positive definite whenever `C` is positive definite. -/
theorem posDef_exactCovMatrix {C : Matrix X X ℝ} (hC : C.PosDef) (T : Finset X) :
    (exactCovMatrix C T).PosDef :=
  hC.submatrix Subtype.val_injective

private lemma isHermitian_nonsing_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : A⁻¹.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hA ⊢
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hA.eq]

/-- `exactInfoMatrix C F T` is symmetric (`IsHermitian`) whenever `C` is symmetric. -/
theorem isHermitian_exactInfoMatrix [DecidableEq X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (F : Matrix X P ℝ) (T : Finset X) : (exactInfoMatrix C F T).IsHermitian := by
  simpa only [exactInfoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul (exactDesignMatrix F T)
      (isHermitian_nonsing_inv (isHermitian_exactCovMatrix hC T))

/-- `exactInfoMatrix C F T` is positive semidefinite whenever `C` is positive definite. -/
theorem posSemidef_exactInfoMatrix [DecidableEq X] [Finite P] {C : Matrix X X ℝ} (hC : C.PosDef)
    (F : Matrix X P ℝ) (T : Finset X) : (exactInfoMatrix C F T).PosSemidef := by
  simpa only [exactInfoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_exactCovMatrix hC T).inv.posSemidef.conjTranspose_mul_mul_same (exactDesignMatrix F T)

/-- `exactInfoMatrix C F T` is positive definite when `C` is positive definite and `F(T)` has
injective `mulVec` (full column rank). -/
theorem posDef_exactInfoMatrix [DecidableEq X] [Fintype P] {C : Matrix X X ℝ} (hC : C.PosDef)
    {F : Matrix X P ℝ} {T : Finset X} (hFT : Function.Injective (exactDesignMatrix F T).mulVec) :
    (exactInfoMatrix C F T).PosDef := by
  simpa only [exactInfoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_exactCovMatrix hC T).inv.conjTranspose_mul_mul_same hFT

/-- `exactInfoMatrix C F T` is invertible (`IsUnit`) when `C` is positive definite and `F(T)` has
injective `mulVec`. -/
theorem isUnit_exactInfoMatrix [DecidableEq X] [Fintype P] [DecidableEq P] {C : Matrix X X ℝ}
    (hC : C.PosDef) {F : Matrix X P ℝ} {T : Finset X}
    (hFT : Function.Injective (exactDesignMatrix F T).mulVec) :
    IsUnit (exactInfoMatrix C F T) :=
  (posDef_exactInfoMatrix hC hFT).isUnit

/-- Weight matrix `M_T⁻¹ F(T)ᵀ C(T)⁻¹` of the Gauss–Markov best linear unbiased estimator (BLUE)
`θ̂ = blueWeightMatrix C F T *ᵥ y_T` for an exact design `T`. -/
def blueWeightMatrix [DecidableEq X] [Fintype P] [DecidableEq P] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (T : Finset X) : Matrix P T ℝ :=
  (exactInfoMatrix C F T)⁻¹ * (exactDesignMatrix F T)ᵀ * (exactCovMatrix C T)⁻¹

theorem blueWeightMatrix_def [DecidableEq X] [Fintype P] [DecidableEq P] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (T : Finset X) :
    blueWeightMatrix C F T =
      (exactInfoMatrix C F T)⁻¹ * (exactDesignMatrix F T)ᵀ * (exactCovMatrix C T)⁻¹ := by rfl

/-- Unbiasedness of the Gauss–Markov BLUE: `blueWeightMatrix C F T * exactDesignMatrix F T = 1`
whenever `C` is positive definite and `F(T)` has full column rank. -/
theorem blueWeightMatrix_mul_exactDesignMatrix [DecidableEq X] [Fintype P] [DecidableEq P]
    {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ} {T : Finset X}
    (hFT : Function.Injective (exactDesignMatrix F T).mulVec) :
    blueWeightMatrix C F T * exactDesignMatrix F T = 1 := by
  have hunit : IsUnit (exactInfoMatrix C F T).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_exactInfoMatrix hC hFT)
  calc blueWeightMatrix C F T * exactDesignMatrix F T
      = (exactInfoMatrix C F T)⁻¹ * exactInfoMatrix C F T := by
          simp only [blueWeightMatrix_def, exactInfoMatrix_def, Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ hunit

/-- Variance-covariance identity for the Gauss–Markov BLUE: the covariance matrix
`B C(T) Bᵀ` equals `(exactInfoMatrix C F T)⁻¹`. -/
theorem blueWeightMatrix_cov_eq_inv_exactInfoMatrix [DecidableEq X] [Fintype P] [DecidableEq P]
    {C : Matrix X X ℝ} (hC : C.PosDef) (F : Matrix X P ℝ) (T : Finset X) :
    blueWeightMatrix C F T * exactCovMatrix C T * (blueWeightMatrix C F T)ᵀ =
      (exactInfoMatrix C F T)⁻¹ := by
  let CT := exactCovMatrix C T
  let FT := exactDesignMatrix F T
  let M := exactInfoMatrix C F T
  have hCT_unit : IsUnit CT.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_exactCovMatrix hC T).isUnit
  have hCT_inv_sym : (CT⁻¹)ᵀ = CT⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp (isHermitian_nonsing_inv (posDef_exactCovMatrix hC T).1)).eq
  have hM_inv_sym : (M⁻¹)ᵀ = M⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp
      (isHermitian_nonsing_inv (isHermitian_exactInfoMatrix hC.1 F T))).eq
  have hB_def : blueWeightMatrix C F T = M⁻¹ * FTᵀ * CT⁻¹ := by rfl
  have hB_tr : (blueWeightMatrix C F T)ᵀ = CT⁻¹ * FT * M⁻¹ := by
    rw [hB_def]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCT_inv_sym, hM_inv_sym,
      Matrix.mul_assoc]
  rw [hB_tr, hB_def]
  calc M⁻¹ * FTᵀ * CT⁻¹ * CT * (CT⁻¹ * FT * M⁻¹)
      = M⁻¹ * FTᵀ * (CT⁻¹ * CT) * (CT⁻¹ * FT * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = M⁻¹ * (FTᵀ * CT⁻¹ * FT) * M⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ hCT_unit, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = M⁻¹ * M * M⁻¹ := by rfl
    _ = M⁻¹ := by
        by_cases hM : IsUnit M.det
        · rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
        · simp [Matrix.nonsing_inv_apply_not_isUnit _ hM]

/-- **Gauss–Markov Loewner optimality**: for any linear unbiased estimator weight matrix
`L : Matrix P T ℝ` satisfying `L * exactDesignMatrix F T = 1`, the covariance difference
`L * exactCovMatrix C T * Lᵀ - (exactInfoMatrix C F T)⁻¹` is positive semidefinite. -/
theorem posSemidef_cov_sub_inv_exactInfoMatrix [DecidableEq X] [Fintype P] [DecidableEq P]
    {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ} {T : Finset X}
    {L : Matrix P T ℝ} (hL : L * exactDesignMatrix F T = 1) :
    (L * exactCovMatrix C T * Lᵀ - (exactInfoMatrix C F T)⁻¹).PosSemidef := by
  let CT := exactCovMatrix C T
  let FT := exactDesignMatrix F T
  let M := exactInfoMatrix C F T
  let B := blueWeightMatrix C F T
  have hFT : Function.Injective FT.mulVec := fun u v huv ↦ by
    calc u = (L * FT) *ᵥ u := by rw [hL, Matrix.one_mulVec]
      _ = L *ᵥ (FT *ᵥ u) := (Matrix.mulVec_mulVec u L FT).symm
      _ = L *ᵥ (FT *ᵥ v) := by rw [huv]
      _ = (L * FT) *ᵥ v := Matrix.mulVec_mulVec v L FT
      _ = v := by rw [hL, Matrix.one_mulVec]
  have hBF : B * FT = 1 := blueWeightMatrix_mul_exactDesignMatrix hC hFT
  have hBcov : B * CT * Bᵀ = M⁻¹ := blueWeightMatrix_cov_eq_inv_exactInfoMatrix hC F T
  have hCT_unit : IsUnit CT.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_exactCovMatrix hC T).isUnit
  have hCT_sym : CTᵀ = CT :=
    (Matrix.isHermitian_iff_isSymm.mp (posDef_exactCovMatrix hC T).1).eq
  have hCT_inv_sym : (CT⁻¹)ᵀ = CT⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp (isHermitian_nonsing_inv (posDef_exactCovMatrix hC T).1)).eq
  have hM_inv_sym : (M⁻¹)ᵀ = M⁻¹ :=
    (Matrix.isHermitian_iff_isSymm.mp
      (isHermitian_nonsing_inv (isHermitian_exactInfoMatrix hC.1 F T))).eq
  have hB_def : B = M⁻¹ * FTᵀ * CT⁻¹ := by rfl
  have hcross : (L - B) * CT * Bᵀ = 0 := by
    have hB_tr : Bᵀ = CT⁻¹ * FT * M⁻¹ := by
      rw [hB_def]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCT_inv_sym, hM_inv_sym,
        Matrix.mul_assoc]
    calc (L - B) * CT * Bᵀ
        = (L - B) * (CT * CT⁻¹) * FT * M⁻¹ := by rw [hB_tr]; simp only [Matrix.mul_assoc]
      _ = (L * FT - B * FT) * M⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hCT_unit, Matrix.mul_one, Matrix.sub_mul]
      _ = 0 := by rw [hL, hBF, sub_self, Matrix.zero_mul]
  have hcross' : B * CT * (L - B)ᵀ = 0 := by
    calc B * CT * (L - B)ᵀ = ((L - B) * CT * Bᵀ)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hCT_sym, Matrix.mul_assoc]
      _ = 0 := by rw [hcross, Matrix.transpose_zero]
  have hdiff : L * CT * Lᵀ - M⁻¹ = (L - B) * CT * (L - B)ᵀ := by
    have hL_eq : L = B + (L - B) := (add_sub_cancel B L).symm
    conv_lhs => rw [hL_eq]
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hBcov, hcross, hcross',
      add_zero, zero_add, add_sub_cancel_left]
  rw [hdiff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_exactCovMatrix hC T).posSemidef.mul_mul_conjTranspose_same (L - B)

/-- Kiefer approximate-design information matrix `M_ξ = ∑ x, ξ(x) f(x) f(x)ᵀ`. -/
def kieferInfoMatrix [Fintype X] (F : Matrix X P ℝ) (ξ : X → ℝ) : Matrix P P ℝ :=
  ∑ x : X, ξ x • Matrix.vecMulVec (F x) (F x)

theorem kieferInfoMatrix_def [Fintype X] (F : Matrix X P ℝ) (ξ : X → ℝ) :
    kieferInfoMatrix F ξ = ∑ x : X, ξ x • Matrix.vecMulVec (F x) (F x) := by rfl

@[simp, grind =]
theorem kieferInfoMatrix_apply [Fintype X] (F : Matrix X P ℝ) (ξ : X → ℝ) (i j : P) :
    kieferInfoMatrix F ξ i j = ∑ x : X, ξ x * (F x i * F x j) := by
  simp [kieferInfoMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem kieferInfoMatrix_zero [Fintype X] (F : Matrix X P ℝ) : kieferInfoMatrix F 0 = 0 := by
  simp [kieferInfoMatrix_def]

@[simp, grind =]
theorem kieferInfoMatrix_add [Fintype X] (F : Matrix X P ℝ) (ξ μ : X → ℝ) :
    kieferInfoMatrix F (ξ + μ) = kieferInfoMatrix F ξ + kieferInfoMatrix F μ := by
  simp [kieferInfoMatrix_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem kieferInfoMatrix_smul [Fintype X] (F : Matrix X P ℝ) (c : ℝ) (ξ : X → ℝ) :
    kieferInfoMatrix F (c • ξ) = c • kieferInfoMatrix F ξ := by
  simp [kieferInfoMatrix_def, mul_smul, Finset.smul_sum]

/-- Matrix factorization `kieferInfoMatrix F ξ = Fᵀ * diagonal ξ * F`. -/
theorem kieferInfoMatrix_eq_transpose_mul_diagonal_mul [Fintype X] [DecidableEq X]
    (F : Matrix X P ℝ) (ξ : X → ℝ) :
    kieferInfoMatrix F ξ = Fᵀ * Matrix.diagonal ξ * F := by
  ext i j
  rw [kieferInfoMatrix_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- `kieferInfoMatrix F ξ` is symmetric (`IsHermitian`) for every weight function `ξ`. -/
theorem isHermitian_kieferInfoMatrix [Fintype X] (F : Matrix X P ℝ) (ξ : X → ℝ) :
    (kieferInfoMatrix F ξ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, kieferInfoMatrix_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- `kieferInfoMatrix F ξ` is positive semidefinite whenever `0 ≤ ξ x` for all `x : X`. -/
theorem posSemidef_kieferInfoMatrix [Fintype X] [Finite P] (F : Matrix X P ℝ) {ξ : X → ℝ}
    (hξ : ∀ x : X, 0 ≤ ξ x) : (kieferInfoMatrix F ξ).PosSemidef := by
  rw [kieferInfoMatrix_def]
  refine Matrix.posSemidef_sum Finset.univ fun x _ ↦ ?_
  simpa only [star_trivial] using (Matrix.posSemidef_vecMulVec_self_star (F x)).smul (hξ x)

/-- Variance-scaled uncorrelated information matrix `σSq⁻¹ • kieferInfoMatrix F ξ`. -/
def uncorrInfoMatrix [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) (ξ : X → ℝ) : Matrix P P ℝ :=
  σSq⁻¹ • kieferInfoMatrix F ξ

theorem uncorrInfoMatrix_def [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) (ξ : X → ℝ) :
    uncorrInfoMatrix F σSq ξ = σSq⁻¹ • kieferInfoMatrix F ξ := by rfl

@[simp, grind =]
theorem uncorrInfoMatrix_apply [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) (ξ : X → ℝ) (i j : P) :
    uncorrInfoMatrix F σSq ξ i j = σSq⁻¹ * ∑ x : X, ξ x * (F x i * F x j) := by
  simp [uncorrInfoMatrix_def]

@[simp, grind =]
theorem uncorrInfoMatrix_zero [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) :
    uncorrInfoMatrix F σSq 0 = 0 := by
  simp [uncorrInfoMatrix_def]

@[simp, grind =]
theorem uncorrInfoMatrix_add [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) (ξ μ : X → ℝ) :
    uncorrInfoMatrix F σSq (ξ + μ) = uncorrInfoMatrix F σSq ξ + uncorrInfoMatrix F σSq μ := by
  simp [uncorrInfoMatrix_def, smul_add]

@[simp, grind =]
theorem uncorrInfoMatrix_smul [Fintype X] (F : Matrix X P ℝ) (σSq c : ℝ) (ξ : X → ℝ) :
    uncorrInfoMatrix F σSq (c • ξ) = c • uncorrInfoMatrix F σSq ξ := by
  rw [uncorrInfoMatrix_def, uncorrInfoMatrix_def, kieferInfoMatrix_smul, smul_comm]

/-- `uncorrInfoMatrix F σSq ξ` is symmetric (`IsHermitian`) for all `σSq` and `ξ`. -/
theorem isHermitian_uncorrInfoMatrix [Fintype X] (F : Matrix X P ℝ) (σSq : ℝ) (ξ : X → ℝ) :
    (uncorrInfoMatrix F σSq ξ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, uncorrInfoMatrix_apply]
  exact congrArg (σSq⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ by ring)

/-- `uncorrInfoMatrix F σSq ξ` is positive semidefinite when `0 ≤ σSq` and `∀ x, 0 ≤ ξ x`. -/
theorem posSemidef_uncorrInfoMatrix [Fintype X] [Finite P] (F : Matrix X P ℝ) {σSq : ℝ}
    (hσ : 0 ≤ σSq) {ξ : X → ℝ} (hξ : ∀ x : X, 0 ≤ ξ x) :
    (uncorrInfoMatrix F σSq ξ).PosSemidef :=
  (posSemidef_kieferInfoMatrix F hξ).smul (inv_nonneg.mpr hσ)

end ExactAndUncorrInfo

/-! ### 3. Design Polytopes `Ξ`, `Ξ_+`, `Ξ^ε` and Exact `k`-Point Designs -/

section ExactDesignMeasureBasic

variable {X : Type*} [DecidableEq X]

/-- Exact `k`-point design weight function assigning `(n : ℝ)⁻¹` on `S : Finset X` and `0` outside
`S`. -/
def exactDesignMeasure (n : ℕ) (S : Finset X) : X → ℝ :=
  fun x ↦ if x ∈ S then (n : ℝ)⁻¹ else 0

theorem exactDesignMeasure_def (n : ℕ) (S : Finset X) :
    exactDesignMeasure n S = fun x ↦ if x ∈ S then (n : ℝ)⁻¹ else 0 := by rfl

@[simp, grind =]
theorem exactDesignMeasure_apply (n : ℕ) (S : Finset X) (x : X) :
    exactDesignMeasure n S x = if x ∈ S then (n : ℝ)⁻¹ else 0 := by rfl

/-- Value of `exactDesignMeasure n S` at a member `x ∈ S`. -/
@[grind =]
theorem exactDesignMeasure_of_mem (n : ℕ) {S : Finset X} {x : X} (hx : x ∈ S) :
    exactDesignMeasure n S x = (n : ℝ)⁻¹ := by
  simp [hx]

/-- Value of `exactDesignMeasure n S` outside `S`. -/
@[grind =]
theorem exactDesignMeasure_of_notMem (n : ℕ) {S : Finset X} {x : X} (hx : x ∉ S) :
    exactDesignMeasure n S x = 0 := by
  simp [hx]

end ExactDesignMeasureBasic

section DesignPolytopes

variable {X : Type*} [Fintype X]

/-- Finite support `supp(ξ) = {x ∈ X | ξ x ≠ 0}` of a design weight function `ξ : X → ℝ`. -/
def designSupport (ξ : X → ℝ) : Finset X :=
  Finset.univ.filter fun x ↦ ξ x ≠ 0

theorem designSupport_def (ξ : X → ℝ) :
    designSupport ξ = Finset.univ.filter fun x ↦ ξ x ≠ 0 := by rfl

@[simp, grind =]
theorem mem_designSupport_iff {ξ : X → ℝ} {x : X} :
    x ∈ designSupport ξ ↔ ξ x ≠ 0 := by
  simp [designSupport_def]

@[simp, grind =]
theorem designSupport_zero : designSupport (0 : X → ℝ) = ∅ := by
  ext x; simp

end DesignPolytopes

/-- Restricted design polytope `Ξ = {ξ : X → ℝ | ∑ x, ξ x = 1 ∧ ∀ x, 0 ≤ ξ x ∧ ξ x ≤ n⁻¹}`. -/
def designPolytope (X : Type*) [Fintype X] (n : ℕ) : Set (X → ℝ) :=
  {ξ | (∑ x : X, ξ x = 1) ∧ ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹}

theorem designPolytope_def (X : Type*) [Fintype X] (n : ℕ) :
    designPolytope X n = {ξ | (∑ x : X, ξ x = 1) ∧ ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹} := by rfl

section DesignPolytopeMem

variable {X : Type*} [Fintype X]

@[simp, grind =]
theorem mem_designPolytope_iff {n : ℕ} {ξ : X → ℝ} :
    ξ ∈ designPolytope X n ↔ (∑ x : X, ξ x = 1) ∧ ∀ x : X, 0 ≤ ξ x ∧ ξ x ≤ (n : ℝ)⁻¹ := by rfl

/-- Every `ξ ∈ designPolytope X n` sums to `1` over `X`. -/
theorem sum_eq_one_of_mem_designPolytope {n : ℕ} {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) :
    ∑ x : X, ξ x = 1 := hξ.1

/-- Every `ξ ∈ designPolytope X n` is pointwise nonnegative. -/
theorem nonneg_of_mem_designPolytope {n : ℕ} {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) (x : X) :
    0 ≤ ξ x := (hξ.2 x).1

/-- Every `ξ ∈ designPolytope X n` is pointwise bounded above by `(n : ℝ)⁻¹`. -/
theorem le_inv_of_mem_designPolytope {n : ℕ} {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) (x : X) :
    ξ x ≤ (n : ℝ)⁻¹ := (hξ.2 x).2

/-- For `ξ ∈ designPolytope X n` and `x ∈ designSupport ξ`, `0 < ξ x`. -/
theorem pos_of_mem_designPolytope_of_mem_designSupport {n : ℕ} {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) {x : X} (hx : x ∈ designSupport ξ) : 0 < ξ x :=
  lt_of_le_of_ne (nonneg_of_mem_designPolytope hξ x) (mem_designSupport_iff.mp hx).symm

end DesignPolytopeMem

/-- The restricted design polytope `designPolytope X n` is convex. -/
theorem convex_designPolytope (X : Type*) [Fintype X] (n : ℕ) : Convex ℝ (designPolytope X n) := by
  intro ξ hξ μ hμ a b ha hb hab
  refine ⟨?_, fun x ↦ ⟨add_nonneg (mul_nonneg ha (hξ.2 x).1) (mul_nonneg hb (hμ.2 x).1), ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hξ.1, hμ.1, mul_one, hab]
  · calc a * ξ x + b * μ x
        ≤ a * (n : ℝ)⁻¹ + b * (n : ℝ)⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left (hξ.2 x).2 ha)
            (mul_le_mul_of_nonneg_left (hμ.2 x).2 hb)
      _ = (n : ℝ)⁻¹ := by rw [← add_mul, hab, one_mul]

/-- The restricted design polytope `designPolytope X n` is closed in `X → ℝ`. -/
theorem isClosed_designPolytope (X : Type*) [Fintype X] (n : ℕ) :
    IsClosed (designPolytope X n) := by
  have heq : designPolytope X n =
      {ξ : X → ℝ | ∑ x : X, ξ x = 1} ∩
        ⋂ x : X, ({ξ : X → ℝ | 0 ≤ ξ x} ∩ {ξ : X → ℝ | ξ x ≤ (n : ℝ)⁻¹}) := by
    ext ξ; simp [designPolytope_def]
  rw [heq]
  refine IsClosed.inter
    (isClosed_eq (by fun_prop : Continuous fun ξ : X → ℝ ↦ ∑ x : X, ξ x) continuous_const)
    (isClosed_iInter fun x ↦ IsClosed.inter ?_ ?_)
  · exact isClosed_le continuous_const (continuous_apply x)
  · exact isClosed_le (continuous_apply x) continuous_const

/-- The restricted design polytope `designPolytope X n` is compact in `X → ℝ`. -/
theorem isCompact_designPolytope (X : Type*) [Fintype X] (n : ℕ) :
    IsCompact (designPolytope X n) :=
  (isCompact_univ_pi fun _ : X ↦ isCompact_Icc (a := (0 : ℝ)) (b := (n : ℝ)⁻¹)).of_isClosed_subset
    (isClosed_designPolytope X n) fun _ hξ x _ ↦ hξ.2 x

/-- Uniform design measure assigning weight `(Fintype.card X)⁻¹` to every point of `X`. -/
def uniformDesign (X : Type*) [Fintype X] : X → ℝ :=
  fun _ ↦ (Fintype.card X : ℝ)⁻¹

theorem uniformDesign_def (X : Type*) [Fintype X] :
    uniformDesign X = fun _ ↦ (Fintype.card X : ℝ)⁻¹ := by rfl

section Hypersimplex

variable {X : Type*} [Fintype X]

@[simp, grind =]
theorem uniformDesign_apply (x : X) : uniformDesign X x = (Fintype.card X : ℝ)⁻¹ := by rfl

/-- When `1 ≤ n` and `n ≤ Fintype.card X`, `uniformDesign X ∈ designPolytope X n`. -/
theorem uniformDesign_mem_designPolytope {n : ℕ} (hn : 1 ≤ n) (hcard : n ≤ Fintype.card X) :
    uniformDesign X ∈ designPolytope X n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX_pos : (0 : ℝ) < Fintype.card X := lt_of_lt_of_le hn_pos (Nat.cast_le.mpr hcard)
  refine ⟨by simp [hX_pos.ne'],
    fun _ ↦ ⟨inv_nonneg.mpr hX_pos.le, inv_anti₀ hn_pos (Nat.cast_le.mpr hcard)⟩⟩

/-- Every design `ξ ∈ designPolytope X n` with `1 ≤ n` has support of cardinality at least `n`. -/
theorem card_designSupport_ge_of_mem_designPolytope {n : ℕ} (hn : 1 ≤ n) {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) : n ≤ (designSupport ξ).card := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ x ∈ designSupport ξ, ξ x = 1 := by
    rw [← hξ.1]
    exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by simpa using hx
  have hle : (1 : ℝ) ≤ ((designSupport ξ).card : ℝ) * (n : ℝ)⁻¹ := by
    calc (1 : ℝ) = ∑ x ∈ designSupport ξ, ξ x := hsum.symm
      _ ≤ ∑ _ ∈ designSupport ξ, (n : ℝ)⁻¹ := Finset.sum_le_sum fun x _ ↦ (hξ.2 x).2
      _ = ((designSupport ξ).card : ℝ) * (n : ℝ)⁻¹ := by simp
  have hn_le : (n : ℝ) ≤ ((designSupport ξ).card : ℝ) := by
    calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ (((designSupport ξ).card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hle hn_pos.le
      _ = ((designSupport ξ).card : ℝ) := by rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
  exact Nat.cast_le.mp hn_le

/-- For `1 ≤ n`, `designPolytope X n` is nonempty if and only if `n ≤ Fintype.card X`. -/
theorem nonempty_designPolytope_iff {n : ℕ} (hn : 1 ≤ n) :
    (designPolytope X n).Nonempty ↔ n ≤ Fintype.card X :=
  ⟨fun ⟨_, hξ⟩ ↦ (card_designSupport_ge_of_mem_designPolytope hn hξ).trans (Finset.card_le_univ _),
    fun hcard ↦ ⟨uniformDesign X, uniformDesign_mem_designPolytope hn hcard⟩⟩

/-- Total mass of `exactDesignMeasure n S` over `X`. -/
@[grind =]
theorem sum_exactDesignMeasure [DecidableEq X] (n : ℕ) (S : Finset X) :
    ∑ x : X, exactDesignMeasure n S x = (S.card : ℝ) * (n : ℝ)⁻¹ := by
  simp

@[simp, grind =]
theorem designSupport_exactDesignMeasure [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) (S : Finset X) :
    designSupport (exactDesignMeasure n S) = S := by
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  ext x; by_cases hx : x ∈ S <;> simp [hx, hn_ne]

/-- **Exact `k`-point design characterization**: for `1 ≤ n` and `S : Finset X`,
`exactDesignMeasure n S ∈ designPolytope X n` if and only if `S.card = n`. -/
theorem exactDesignMeasure_mem_designPolytope_iff [DecidableEq X] {n : ℕ} (hn : 1 ≤ n)
    (S : Finset X) : exactDesignMeasure n S ∈ designPolytope X n ↔ S.card = n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mem_designPolytope_iff, sum_exactDesignMeasure]
  refine ⟨fun ⟨hsum, _⟩ ↦ ?_, fun hcard ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · refine (Nat.cast_inj (R := ℝ)).mp ?_
    calc (S.card : ℝ) = ((S.card : ℝ) * (n : ℝ)⁻¹) * (n : ℝ) := by
          rw [mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
      _ = (n : ℝ) := by rw [hsum, one_mul]
  · rw [hcard, mul_inv_cancel₀ hn_pos.ne']
  · by_cases hx : x ∈ S <;> simp [hx, inv_nonneg.mpr hn_pos.le]

/-- For `1 ≤ n`, no exact `k`-point design with `k ≠ n` belongs to `designPolytope X n`. -/
theorem not_exactDesignMeasure_mem_designPolytope_of_card_ne [DecidableEq X] {n : ℕ} (hn : 1 ≤ n)
    {S : Finset X} (hS : S.card ≠ n) : exactDesignMeasure n S ∉ designPolytope X n :=
  mt (exactDesignMeasure_mem_designPolytope_iff hn S).mp hS

private def fracSupport (n : ℕ) (ξ : X → ℝ) : Finset X :=
  Finset.univ.filter fun x ↦ 0 < ξ x ∧ ξ x < (n : ℝ)⁻¹

private lemma exists_other_mem_fracSupport {n : ℕ} (hn : 1 ≤ n) {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) {x₁ : X} (hx₁ : x₁ ∈ fracSupport n ξ) :
    ∃ x₂ ∈ fracSupport n ξ, x₂ ≠ x₁ := by
  classical
  by_contra! honly
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx₁_bounds : 0 < ξ x₁ ∧ ξ x₁ < (n : ℝ)⁻¹ := (Finset.mem_filter.mp hx₁).2
  let S : Finset X := (Finset.univ.erase x₁).filter fun x ↦ ξ x = (n : ℝ)⁻¹
  have hrest : ∑ x ∈ Finset.univ.erase x₁, (n : ℝ) * ξ x = (S.card : ℝ) := by
    calc ∑ x ∈ Finset.univ.erase x₁, (n : ℝ) * ξ x
        = ∑ x ∈ S, (n : ℝ) * ξ x := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnotS ↦ ?_).symm
          have hne : x ≠ x₁ := (Finset.mem_erase.mp hx).1
          have hnot_frac : x ∉ fracSupport n ξ := fun hf ↦ hne (honly x hf)
          have hne_inv : ξ x ≠ (n : ℝ)⁻¹ := fun heq ↦ hnotS (Finset.mem_filter.mpr ⟨hx, heq⟩)
          have hlt_inv : ξ x < (n : ℝ)⁻¹ := lt_of_le_of_ne (hξ.2 x).2 hne_inv
          have hle_zero : ξ x ≤ 0 := by
            by_contra! hpos
            exact hnot_frac (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, hlt_inv⟩)
          rw [le_antisymm hle_zero (hξ.2 x).1, mul_zero]
      _ = ∑ _ ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
          rw [(Finset.mem_filter.mp hx).2, mul_inv_cancel₀ hn_pos.ne']
      _ = (S.card : ℝ) := by simp
  have htotal : (n : ℝ) * ξ x₁ + (S.card : ℝ) = (n : ℝ) := by
    rw [← hrest, ← Finset.mul_sum, ← mul_add,
      Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ x₁), hξ.1, mul_one]
  have hprod_pos : 0 < (n : ℝ) * ξ x₁ := mul_pos hn_pos hx₁_bounds.1
  have hprod_lt : (n : ℝ) * ξ x₁ < 1 :=
    (mul_lt_mul_of_pos_left hx₁_bounds.2 hn_pos).trans_eq (mul_inv_cancel₀ hn_pos.ne')
  have hnat1 : S.card < n := (Nat.cast_lt (α := ℝ)).mp (by linarith)
  have hnat2 : n < S.card + 1 := (Nat.cast_lt (α := ℝ)).mp (by push_cast; linarith)
  omega

private lemma perturb_mem_and_fracSupport_lt [DecidableEq X] {n : ℕ} {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) {x₁ x₂ : X} (hx₁ : x₁ ∈ fracSupport n ξ)
    (hx₂ : x₂ ∈ fracSupport n ξ) (hne : x₁ ≠ x₂) :
    let δ : ℝ := min ((n : ℝ)⁻¹ - ξ x₁) (ξ x₂)
    let ξ' : X → ℝ := fun x ↦ ξ x + δ * (if x = x₁ then 1 else if x = x₂ then -1 else 0)
    ξ' ∈ designPolytope X n ∧ (fracSupport n ξ').card < (fracSupport n ξ).card := by
  intro δ ξ'
  have hx₁_b : 0 < ξ x₁ ∧ ξ x₁ < (n : ℝ)⁻¹ := (Finset.mem_filter.mp hx₁).2
  have hx₂_b : 0 < ξ x₂ ∧ ξ x₂ < (n : ℝ)⁻¹ := (Finset.mem_filter.mp hx₂).2
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hx₁_b.2) hx₂_b.1
  have hδ_le₁ : δ ≤ (n : ℝ)⁻¹ - ξ x₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ ξ x₂ := min_le_right _ _
  have hmem : ξ' ∈ designPolytope X n := by
    refine ⟨?_, fun x ↦ ?_⟩
    · have hsum_pert : ∑ x : X, (if x = x₁ then (1 : ℝ) else if x = x₂ then -1 else 0) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁)]
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase (Finset.univ.erase x₁) _
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ x₂⟩)]
        simp only [hne.symm, ↓reduceIte]
        have hzero : ∑ x ∈ (Finset.univ.erase x₁).erase x₂,
            (if x = x₁ then (1 : ℝ) else if x = x₂ then -1 else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx_ne₂ : x ≠ x₂ := (Finset.mem_erase.mp hx).1
            have hx_ne₁ : x ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hx_ne₁, hx_ne₂]
        rw [hzero]; ring
      simp only [ξ', Finset.sum_add_distrib, ← Finset.mul_sum, hsum_pert, mul_zero, add_zero, hξ.1]
    · by_cases hx1 : x = x₁
      · subst hx1; simp only [ξ', ↓reduceIte, mul_one]; exact ⟨by linarith, by linarith⟩
      · by_cases hx2 : x = x₂
        · subst hx2; simp only [ξ', hx1, ↓reduceIte, mul_neg, mul_one]
          exact ⟨by linarith, by linarith⟩
        · simp only [ξ', hx1, hx2, ↓reduceIte, mul_zero, add_zero]; exact hξ.2 x
  refine ⟨hmem, Finset.card_lt_card ⟨fun x hx ↦ ?_, ?_⟩⟩
  · by_cases hx1 : x = x₁
    · exact hx1 ▸ hx₁
    · by_cases hx2 : x = x₂
      · exact hx2 ▸ hx₂
      · have hsame : ξ' x = ξ x := by simp [ξ', hx1, hx2]
        simpa [fracSupport, hsame] using hx
  · rcases min_choice ((n : ℝ)⁻¹ - ξ x₁) (ξ x₂) with hmin | hmin
    · intro hsub
      have hval : ξ' x₁ = (n : ℝ)⁻¹ := by simp [ξ', δ, hmin]
      exact (lt_irrefl (n : ℝ)⁻¹) (hval ▸ (Finset.mem_filter.mp (hsub hx₁)).2.2)
    · intro hsub
      have hval : ξ' x₂ = 0 := by simp [ξ', hne.symm, δ, hmin]
      exact (lt_irrefl (0 : ℝ)) (hval ▸ (Finset.mem_filter.mp (hsub hx₂)).2.1)

/-- **Hypersimplex convex-hull theorem**: for `1 ≤ n`, the convex hull of all exact `n`-point
design measures equals `designPolytope X n`. -/
theorem convexHull_exactDesignMeasure_eq_designPolytope [DecidableEq X] {n : ℕ} (hn : 1 ≤ n) :
    convexHull ℝ {ξ : X → ℝ | ∃ T : Finset X, T.card = n ∧ ξ = exactDesignMeasure n T} =
      designPolytope X n := by
  set E : Set (X → ℝ) := {ξ : X → ℝ | ∃ T : Finset X, T.card = n ∧ ξ = exactDesignMeasure n T}
  apply Subset.antisymm
  · refine convexHull_min ?_ (convex_designPolytope X n)
    rintro _ ⟨T, hT, rfl⟩
    exact (exactDesignMeasure_mem_designPolytope_iff hn T).mpr hT
  · suffices h : ∀ m : ℕ, ∀ ξ ∈ designPolytope X n, (fracSupport n ξ).card = m →
        ξ ∈ convexHull ℝ E from fun ξ hξ ↦ h (fracSupport n ξ).card ξ hξ rfl
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ξ hξ hm
      by_cases hne_emp : (fracSupport n ξ).Nonempty
      · obtain ⟨x₁, hx₁⟩ := hne_emp
        obtain ⟨x₂, hx₂, hx₂_ne⟩ := exists_other_mem_fracSupport hn hξ hx₁
        have hne : x₁ ≠ x₂ := hx₂_ne.symm
        let δp : ℝ := min ((n : ℝ)⁻¹ - ξ x₁) (ξ x₂)
        let δm : ℝ := min ((n : ℝ)⁻¹ - ξ x₂) (ξ x₁)
        let d : X → ℝ := fun x ↦ if x = x₁ then 1 else if x = x₂ then -1 else 0
        let ξp : X → ℝ := fun x ↦ ξ x + δp * d x
        let ξm : X → ℝ := fun x ↦ ξ x + δm * (if x = x₂ then 1 else if x = x₁ then -1 else 0)
        obtain ⟨hξp_mem, hξp_lt⟩ := perturb_mem_and_fracSupport_lt hξ hx₁ hx₂ hne
        obtain ⟨hξm_mem, hξm_lt⟩ := perturb_mem_and_fracSupport_lt hξ hx₂ hx₁ hx₂_ne
        have hξp_hull : ξp ∈ convexHull ℝ E := ih _ (hm ▸ hξp_lt) ξp hξp_mem rfl
        have hξm_hull : ξm ∈ convexHull ℝ E := ih _ (hm ▸ hξm_lt) ξm hξm_mem rfl
        have hδp_pos : 0 < δp :=
          lt_min (sub_pos.mpr (Finset.mem_filter.mp hx₁).2.2) (Finset.mem_filter.mp hx₂).2.1
        have hδm_pos : 0 < δm :=
          lt_min (sub_pos.mpr (Finset.mem_filter.mp hx₂).2.2) (Finset.mem_filter.mp hx₁).2.1
        have hsum_pos : 0 < δp + δm := add_pos hδp_pos hδm_pos
        let a : ℝ := δm / (δp + δm)
        let b : ℝ := δp / (δp + δm)
        have ha : 0 ≤ a := div_nonneg hδm_pos.le hsum_pos.le
        have hb : 0 ≤ b := div_nonneg hδp_pos.le hsum_pos.le
        have hab : a + b = 1 := by
          dsimp [a, b]; rw [← add_div, add_comm δm δp, div_self hsum_pos.ne']
        have hcomb : a • ξp + b • ξm = ξ := by
          ext x
          have hd_opp : (if x = x₂ then (1 : ℝ) else if x = x₁ then -1 else 0) = -d x := by
            by_cases hx1 : x = x₁
            · subst hx1; simp [d, hne]
            · by_cases hx2 : x = x₂ <;> simp [d, hx1, hx2, hx₂_ne]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ξp, ξm, hd_opp]
          have hcancel : a * δp - b * δm = 0 := by
            dsimp [a, b]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm δm δp, sub_self]
          calc a * (ξ x + δp * d x) + b * (ξ x + δm * -d x)
              = (a + b) * ξ x + (a * δp - b * δm) * d x := by ring
            _ = ξ x := by rw [hab, one_mul, hcancel, zero_mul, add_zero]
        rw [← hcomb]
        exact (convex_convexHull ℝ E) hξp_hull hξm_hull ha hb hab
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_emp
        let T : Finset X := Finset.univ.filter fun x ↦ ξ x = (n : ℝ)⁻¹
        have hξ_eq : ξ = exactDesignMeasure n T := by
          ext x
          by_cases hxT : x ∈ T
          · rw [exactDesignMeasure_of_mem n hxT]; exact (Finset.mem_filter.mp hxT).2
          · rw [exactDesignMeasure_of_notMem n hxT]
            have hne_inv : ξ x ≠ (n : ℝ)⁻¹ := fun heq ↦
              hxT (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩)
            have hlt_inv : ξ x < (n : ℝ)⁻¹ := lt_of_le_of_ne (hξ.2 x).2 hne_inv
            have hnot_frac : x ∉ fracSupport n ξ := by simp [hne_emp]
            have hle_zero : ξ x ≤ 0 := by
              by_contra! hpos
              exact hnot_frac (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, hlt_inv⟩)
            exact le_antisymm hle_zero (hξ.2 x).1
        exact subset_convexHull ℝ E
          ⟨T, (exactDesignMeasure_mem_designPolytope_iff hn T).mp (hξ_eq ▸ hξ), hξ_eq⟩

/-- **Smallest convex extension property**: for `1 ≤ n`, any convex set `K` containing all exact
`n`-point design measures contains `designPolytope X n`. -/
theorem designPolytope_subset_of_convex_of_exactDesignMeasure_mem [DecidableEq X] {n : ℕ}
    (hn : 1 ≤ n) {K : Set (X → ℝ)} (hK : Convex ℝ K)
    (hmem : ∀ T : Finset X, T.card = n → exactDesignMeasure n T ∈ K) :
    designPolytope X n ⊆ K := by
  rw [← convexHull_exactDesignMeasure_eq_designPolytope hn]
  refine convexHull_min ?_ hK
  rintro _ ⟨T, hT, rfl⟩; exact hmem T hT

end Hypersimplex

/-- Strictly positive design set `Ξ_+ = {ξ ∈ designPolytope X n | ∀ x, 0 < ξ x}`. -/
def posDesignSet (X : Type*) [Fintype X] (n : ℕ) : Set (X → ℝ) :=
  {ξ ∈ designPolytope X n | ∀ x : X, 0 < ξ x}

theorem posDesignSet_def (X : Type*) [Fintype X] (n : ℕ) :
    posDesignSet X n = {ξ ∈ designPolytope X n | ∀ x : X, 0 < ξ x} := by rfl

/-- Inclusion `posDesignSet X n ⊆ designPolytope X n`. -/
theorem posDesignSet_subset_designPolytope (X : Type*) [Fintype X] (n : ℕ) :
    posDesignSet X n ⊆ designPolytope X n := fun _ h ↦ h.1

/-- The full-support design set `posDesignSet X n` is convex. -/
theorem convex_posDesignSet (X : Type*) [Fintype X] (n : ℕ) : Convex ℝ (posDesignSet X n) := by
  rw [convex_iff_forall_pos]
  intro ξ hξ μ hμ a b ha hb hab
  exact ⟨convex_designPolytope X n hξ.1 hμ.1 ha.le hb.le hab,
    fun x ↦ add_pos (mul_pos ha (hξ.2 x)) (mul_pos hb (hμ.2 x))⟩

/-- Lower-bounded design polytope `Ξ^ε = {ξ ∈ designPolytope X n | ∀ x, ε ≤ ξ x}`. -/
def epsDesignPolytope (X : Type*) [Fintype X] (n : ℕ) (ε : ℝ) : Set (X → ℝ) :=
  {ξ ∈ designPolytope X n | ∀ x : X, ε ≤ ξ x}

theorem epsDesignPolytope_def (X : Type*) [Fintype X] (n : ℕ) (ε : ℝ) :
    epsDesignPolytope X n ε = {ξ ∈ designPolytope X n | ∀ x : X, ε ≤ ξ x} := by rfl

/-- `epsDesignPolytope X n ε` is convex for every `ε : ℝ`. -/
theorem convex_epsDesignPolytope (X : Type*) [Fintype X] (n : ℕ) (ε : ℝ) :
    Convex ℝ (epsDesignPolytope X n ε) := by
  intro ξ hξ μ hμ a b ha hb hab
  refine ⟨convex_designPolytope X n hξ.1 hμ.1 ha hb hab, fun x ↦ ?_⟩
  calc ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
    _ ≤ a * ξ x + b * μ x :=
        add_le_add (mul_le_mul_of_nonneg_left (hξ.2 x) ha) (mul_le_mul_of_nonneg_left (hμ.2 x) hb)

/-- `epsDesignPolytope X n ε` is closed in `X → ℝ`. -/
theorem isClosed_epsDesignPolytope (X : Type*) [Fintype X] (n : ℕ) (ε : ℝ) :
    IsClosed (epsDesignPolytope X n ε) := by
  have heq : epsDesignPolytope X n ε =
      designPolytope X n ∩ ⋂ x : X, {ξ : X → ℝ | ε ≤ ξ x} := by
    ext ξ; simp [epsDesignPolytope_def]
  rw [heq]
  exact (isClosed_designPolytope X n).inter
    (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x))

/-- `epsDesignPolytope X n ε` is compact in `X → ℝ`. -/
theorem isCompact_epsDesignPolytope (X : Type*) [Fintype X] (n : ℕ) (ε : ℝ) :
    IsCompact (epsDesignPolytope X n ε) :=
  (isCompact_designPolytope X n).of_isClosed_subset
    (isClosed_epsDesignPolytope X n ε) fun _ h ↦ h.1

section PosAndEpsDesignPolytope

variable {X : Type*} [Fintype X]

@[simp, grind =]
theorem mem_posDesignSet_iff {n : ℕ} {ξ : X → ℝ} :
    ξ ∈ posDesignSet X n ↔ ξ ∈ designPolytope X n ∧ ∀ x : X, 0 < ξ x := by rfl

/-- Characterization `Ξ_+ = {ξ ∈ Ξ | supp(ξ) = X}` matching the full-support description. -/
theorem mem_posDesignSet_iff_support_eq_univ {n : ℕ} {ξ : X → ℝ} :
    ξ ∈ posDesignSet X n ↔ ξ ∈ designPolytope X n ∧ designSupport ξ = Finset.univ := by
  rw [mem_posDesignSet_iff, Finset.eq_univ_iff_forall]
  refine and_congr_right fun hξ ↦ forall_congr' fun x ↦ ?_
  rw [mem_designSupport_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hξ.2 x).1 hne.symm⟩

/-- Every `ξ ∈ posDesignSet X n` has full support `Finset.univ`. -/
theorem designSupport_eq_univ_of_mem_posDesignSet {n : ℕ} {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) :
    designSupport ξ = Finset.univ :=
  (mem_posDesignSet_iff_support_eq_univ.mp hξ).2

/-- When `1 ≤ n` and `n ≤ Fintype.card X`, `uniformDesign X ∈ posDesignSet X n`. -/
theorem uniformDesign_mem_posDesignSet {n : ℕ} (hn : 1 ≤ n) (hcard : n ≤ Fintype.card X) :
    uniformDesign X ∈ posDesignSet X n :=
  ⟨uniformDesign_mem_designPolytope hn hcard,
    fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le hn hcard))⟩

@[simp, grind =]
theorem mem_epsDesignPolytope_iff {n : ℕ} {ε : ℝ} {ξ : X → ℝ} :
    ξ ∈ epsDesignPolytope X n ε ↔ ξ ∈ designPolytope X n ∧ ∀ x : X, ε ≤ ξ x := by rfl

/-- For `0 < ε`, `epsDesignPolytope X n ε ⊆ posDesignSet X n`. -/
theorem epsDesignPolytope_subset_posDesignSet {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    epsDesignPolytope X n ε ⊆ posDesignSet X n :=
  fun _ h ↦ ⟨h.1, fun x ↦ lt_of_lt_of_le hε (h.2 x)⟩

end PosAndEpsDesignPolytope

/-- Exhaustion identity `⋃ ε > 0, Ξ^ε = Ξ_+`. -/
theorem iUnion_epsDesignPolytope_eq_posDesignSet (X : Type*) [Fintype X] (n : ℕ) :
    (⋃ ε > (0 : ℝ), epsDesignPolytope X n ε) = posDesignSet X n := by
  ext ξ
  simp only [mem_iUnion, mem_epsDesignPolytope_iff, mem_posDesignSet_iff]
  refine ⟨fun ⟨ε, hε, hξ, hle⟩ ↦ ⟨hξ, fun x ↦ lt_of_lt_of_le hε (hle x)⟩, fun ⟨hξ, hpos⟩ ↦ ?_⟩
  by_cases hX : Nonempty X
  · let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty ξ
    exact ⟨ε, (Finset.lt_inf'_iff _).mpr fun x _ ↦ hpos x, hξ,
      fun x ↦ Finset.inf'_le ξ (Finset.mem_univ x)⟩
  · rw [not_nonempty_iff] at hX
    exact ⟨1, zero_lt_one, hξ, fun x ↦ (IsEmpty.false x).elim⟩

/-- Density identity `closure (posDesignSet X n) = designPolytope X n` for `1 ≤ n`. -/
theorem closure_posDesignSet_eq_designPolytope {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n) :
    closure (posDesignSet X n) = designPolytope X n := by
  apply Subset.antisymm
  · exact closure_minimal (posDesignSet_subset_designPolytope X n) (isClosed_designPolytope X n)
  · by_cases hcard : n ≤ Fintype.card X
    · intro ξ hξ
      have hu : uniformDesign X ∈ posDesignSet X n := uniformDesign_mem_posDesignSet hn hcard
      let seq : ℕ → (X → ℝ) := fun k ↦
        (1 - ((k : ℝ) + 1)⁻¹) • ξ + ((k : ℝ) + 1)⁻¹ • uniformDesign X
      have hseq_mem : ∀ k : ℕ, seq k ∈ posDesignSet X n := fun k ↦ by
        have ht_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have ht_le : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact ⟨convex_designPolytope X n hξ hu.1 (sub_nonneg.mpr ht_le) ht_pos.le
          (sub_add_cancel 1 _), fun x ↦ add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr ht_le) (hξ.2 x).1) (mul_pos ht_pos (hu.2 x))⟩
      have htend_inv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
      have htend : Tendsto seq atTop (𝓝 ξ) := by
        rw [tendsto_pi_nhds]
        intro x
        have hlim : (1 - (0 : ℝ)) * ξ x + (0 : ℝ) * uniformDesign X x = ξ x := by ring
        rw [← hlim]
        exact (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_inv).mul tendsto_const_nhds).add
          (htend_inv.mul tendsto_const_nhds)
      exact mem_closure_of_tendsto htend (Eventually.of_forall hseq_mem)
    · have hemp : designPolytope X n = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ξ hξ ↦
          hcard ((nonempty_designPolytope_iff hn).mp ⟨ξ, hξ⟩)
      rw [hemp]; exact empty_subset _

/-! ### 4. Virtual Noise Variance, `W(ξ)`, `H(ξ)`, Information Matrix `M(ξ)`, and `γ_u(ξ)` -/

section VirtualNoiseAndInfoMatrix

variable {X P : Type*}

/-- Pointwise virtual noise variance `σ²_ξ(x) = κ * ((n⁻¹ - ξ(x)) / ξ(x))`. -/
def virtualNoiseVar (κ : ℝ) (n : ℕ) (ξ : X → ℝ) (x : X) : ℝ :=
  κ * (((n : ℝ)⁻¹ - ξ x) / ξ x)

theorem virtualNoiseVar_def (κ : ℝ) (n : ℕ) (ξ : X → ℝ) (x : X) :
    virtualNoiseVar κ n ξ x = κ * (((n : ℝ)⁻¹ - ξ x) / ξ x) := by rfl

/-- When `ξ x ≠ 0`, `virtualNoiseVar κ n ξ x = (κ / n) * (ξ x)⁻¹ - κ`. -/
theorem virtualNoiseVar_eq_div_mul_inv_sub (κ : ℝ) (n : ℕ) {ξ : X → ℝ} {x : X} (hx : ξ x ≠ 0) :
    virtualNoiseVar κ n ξ x = (κ / (n : ℝ)) * (ξ x)⁻¹ - κ := by
  rw [virtualNoiseVar_def, sub_div, div_self hx, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- For `0 ≤ κ` and `ξ ∈ designPolytope X n`, `0 ≤ virtualNoiseVar κ n ξ x`. -/
theorem virtualNoiseVar_nonneg [Fintype X] {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) (x : X) : 0 ≤ virtualNoiseVar κ n ξ x :=
  mul_nonneg hκ (div_nonneg (sub_nonneg.mpr (hξ.2 x).2) (hξ.2 x).1)

/-- For `0 < κ` and `0 < ξ x`, `virtualNoiseVar κ n ξ x = 0 ↔ ξ x = (n : ℝ)⁻¹`. -/
theorem virtualNoiseVar_eq_zero_iff {κ : ℝ} (hκ : 0 < κ) {n : ℕ} {ξ : X → ℝ} {x : X}
    (hx : 0 < ξ x) : virtualNoiseVar κ n ξ x = 0 ↔ ξ x = (n : ℝ)⁻¹ := by
  rw [virtualNoiseVar_def, mul_eq_zero, div_eq_zero_iff]
  simp [hκ.ne', hx.ne', sub_eq_zero, eq_comm]

@[simp, grind =]
theorem virtualNoiseVar_of_eq_inv (κ : ℝ) (n : ℕ) {ξ : X → ℝ} {x : X} (hx : ξ x = (n : ℝ)⁻¹) :
    virtualNoiseVar κ n ξ x = 0 := by
  simp [virtualNoiseVar_def, hx]

/-- As `t → 0⁺`, `virtualNoiseVar κ n (fun _ ↦ t) x → +∞` (`atTop`) whenever `0 < κ` and `1 ≤ n`.
-/
theorem tendsto_virtualNoiseVar_atTop {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    Tendsto (fun t : ℝ ↦ virtualNoiseVar κ n (fun _ ↦ t) x) (𝓝[>] 0) atTop := by
  have hcoef : 0 < κ / (n : ℝ) := div_pos hκ (Nat.cast_pos.mpr hn)
  have htend := (tendsto_atTop_add_const_right atTop (-κ) tendsto_id).comp
    (Tendsto.const_mul_atTop hcoef tendsto_inv_nhdsGT_zero)
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_def, id_eq]
  rw [virtualNoiseVar_eq_div_mul_inv_sub κ n (Set.mem_Ioi.mp ht).ne', sub_eq_add_neg]

/-- Diagonal virtual noise covariance matrix `W(ξ) = diagonal (virtualNoiseVar κ n ξ)`. -/
def virtualNoiseDiag [DecidableEq X] (κ : ℝ) (n : ℕ) (ξ : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (virtualNoiseVar κ n ξ)

theorem virtualNoiseDiag_def [DecidableEq X] (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    virtualNoiseDiag κ n ξ = Matrix.diagonal (virtualNoiseVar κ n ξ) := by rfl

@[simp, grind =]
theorem virtualNoiseDiag_apply_same [DecidableEq X] (κ : ℝ) (n : ℕ) (ξ : X → ℝ) (x : X) :
    virtualNoiseDiag κ n ξ x x = virtualNoiseVar κ n ξ x := by
  simp [virtualNoiseDiag_def]

@[simp, grind =]
theorem virtualNoiseDiag_apply_of_ne [DecidableEq X] (κ : ℝ) (n : ℕ) (ξ : X → ℝ) {x y : X}
    (hxy : x ≠ y) : virtualNoiseDiag κ n ξ x y = 0 := by
  simp [virtualNoiseDiag_def, hxy]

/-- `virtualNoiseDiag κ n ξ` is symmetric (`IsHermitian`). -/
theorem isHermitian_virtualNoiseDiag [DecidableEq X] (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    (virtualNoiseDiag κ n ξ).IsHermitian :=
  Matrix.isHermitian_diagonal _

/-- For `0 ≤ κ` and `ξ ∈ designPolytope X n`, `virtualNoiseDiag κ n ξ` is positive semidefinite. -/
theorem posSemidef_virtualNoiseDiag [Fintype X] [DecidableEq X] {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ}
    {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) : (virtualNoiseDiag κ n ξ).PosSemidef :=
  Matrix.PosSemidef.diagonal (virtualNoiseVar_nonneg hκ hξ)

/-- Auxiliary shifted-diagonal matrix `H(ξ) = (C - κ • 1) + (κ / n) • diagonal (ξ⁻¹)`. -/
def auxHMatrix [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) : Matrix X X ℝ :=
  (C - κ • (1 : Matrix X X ℝ)) + (κ / (n : ℝ)) • Matrix.diagonal (fun x ↦ (ξ x)⁻¹)

theorem auxHMatrix_def [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    auxHMatrix C κ n ξ =
      (C - κ • (1 : Matrix X X ℝ)) + (κ / (n : ℝ)) • Matrix.diagonal (fun x ↦ (ξ x)⁻¹) := by rfl

@[simp, grind =]
theorem auxHMatrix_apply_same [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ)
    (x : X) : auxHMatrix C κ n ξ x x = C x x - κ + (κ / (n : ℝ)) * (ξ x)⁻¹ := by
  simp [auxHMatrix_def]

@[simp, grind =]
theorem auxHMatrix_apply_of_ne [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ)
    {x y : X} (hxy : x ≠ y) : auxHMatrix C κ n ξ x y = C x y := by
  simp [auxHMatrix_def, hxy]

/-- Whenever `∀ x, ξ x ≠ 0`, `auxHMatrix C κ n ξ = C + virtualNoiseDiag κ n ξ`. -/
theorem auxHMatrix_eq_add_virtualNoiseDiag [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    {ξ : X → ℝ} (hξ : ∀ x : X, ξ x ≠ 0) :
    auxHMatrix C κ n ξ = C + virtualNoiseDiag κ n ξ := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [auxHMatrix_apply_same, Matrix.add_apply, virtualNoiseDiag_apply_same,
      virtualNoiseVar_eq_div_mul_inv_sub κ n (hξ x)]
    ring
  · simp [hxy]

/-- On `designSupport ξ`, `exactCovMatrix C (designSupport ξ) + W'(ξ)` equals the principal
submatrix of `auxHMatrix C κ n ξ`. -/
theorem exactCovMatrix_add_virtualNoiseDiag_submatrix_eq_auxHMatrix [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    exactCovMatrix C (designSupport ξ) +
        (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val =
      (auxHMatrix C κ n ξ).submatrix Subtype.val Subtype.val := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, exactCovMatrix_apply, Matrix.submatrix_apply,
      virtualNoiseDiag_apply_same, auxHMatrix_apply_same,
      virtualNoiseVar_eq_div_mul_inv_sub κ n (mem_designSupport_iff.mp i.2)]
    ring
  · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    simp [hval]

/-- `auxHMatrix C κ n ξ` is symmetric (`IsHermitian`) whenever `C` is symmetric. -/
theorem isHermitian_auxHMatrix [DecidableEq X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (κ : ℝ) (n : ℕ) (ξ : X → ℝ) : (auxHMatrix C κ n ξ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hC ⊢
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, Matrix.IsSymm.ext_iff.mp hC y x]

/-- When `(C - κ • 1).PosDef`, `0 < κ`, `1 ≤ n`, and `∀ x, 0 < ξ x`, `auxHMatrix C κ n ξ` is
positive definite. -/
theorem posDef_auxHMatrix [DecidableEq X] {C : Matrix X X ℝ} {κ : ℝ}
    (hCκ : (C - κ • (1 : Matrix X X ℝ)).PosDef) (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n)
    {ξ : X → ℝ} (hξ : ∀ x : X, 0 < ξ x) : (auxHMatrix C κ n ξ).PosDef :=
  hCκ.add ((Matrix.PosDef.diagonal fun x ↦ inv_pos.mpr (hξ x)).smul
    (div_pos hκ (Nat.cast_pos.mpr hn)))

/-- When `C.PosDef`, `0 ≤ κ`, and `ξ ∈ posDesignSet X n`, `(C + virtualNoiseDiag κ n ξ).PosDef`. -/
theorem posDef_add_virtualNoiseDiag [Fintype X] [DecidableEq X] {C : Matrix X X ℝ} (hC : C.PosDef)
    {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) :
    (C + virtualNoiseDiag κ n ξ).PosDef :=
  hC.add_posSemidef (posSemidef_virtualNoiseDiag hκ hξ.1)

/-- Virtual-noise Fisher information matrix
`M(ξ) = F(supp ξ)ᵀ (C(supp ξ) + W(supp ξ))⁻¹ F(supp ξ)`. -/
def infoMatrix [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ)
    (ξ : X → ℝ) : Matrix P P ℝ :=
  (exactDesignMatrix F (designSupport ξ))ᵀ *
    (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)⁻¹ *
    exactDesignMatrix F (designSupport ξ)

theorem infoMatrix_def [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ)
    (n : ℕ) (ξ : X → ℝ) :
    infoMatrix C F κ n ξ =
      (exactDesignMatrix F (designSupport ξ))ᵀ *
        (exactCovMatrix C (designSupport ξ) +
          (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)⁻¹ *
        exactDesignMatrix F (designSupport ξ) := by rfl

private lemma submatrix_equiv_inv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℝ) (e : ι ≃ κ) :
    (A.submatrix e e)⁻¹ = A⁻¹.submatrix e e := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hA, Matrix.submatrix_one_equiv]
  · have hsub : ¬ IsUnit (A.submatrix e e).det := by rwa [Matrix.det_submatrix_equiv_self e A]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hsub, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      Matrix.submatrix_zero]
    rfl

/-- Full-support formula: if `∀ x, ξ x ≠ 0`, then `infoMatrix C F κ n ξ = Fᵀ * (C + W(ξ))⁻¹ * F`. -/
theorem infoMatrix_of_forall_ne_zero [Fintype X] [DecidableEq X] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {ξ : X → ℝ} (hξ : ∀ x : X, ξ x ≠ 0) :
    infoMatrix C F κ n ξ = Fᵀ * (C + virtualNoiseDiag κ n ξ)⁻¹ * F := by
  have hS : designSupport ξ = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ mem_designSupport_iff.mpr (hξ x)
  let e : designSupport ξ ≃ X :=
    ⟨Subtype.val, fun x ↦ ⟨x, hS ▸ Finset.mem_univ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let B := C + virtualNoiseDiag κ n ξ
  have hmat : exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val = B.submatrix e e := by rfl
  have hF : exactDesignMatrix F (designSupport ξ) = F.submatrix e id := by rfl
  rw [infoMatrix_def, hmat, hF, submatrix_equiv_inv B e, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

/-- On `Ξ_+`, `infoMatrix C F κ n ξ = Fᵀ * (C + virtualNoiseDiag κ n ξ)⁻¹ * F`. -/
theorem infoMatrix_of_mem_posDesignSet [Fintype X] [DecidableEq X] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) :
    infoMatrix C F κ n ξ = Fᵀ * (C + virtualNoiseDiag κ n ξ)⁻¹ * F :=
  infoMatrix_of_forall_ne_zero C F κ n fun x ↦ (hξ.2 x).ne'

/-- Full-support `H(ξ)` representation: if `∀ x, ξ x ≠ 0`, then
`infoMatrix C F κ n ξ = Fᵀ * (auxHMatrix C κ n ξ)⁻¹ * F`. -/
theorem infoMatrix_eq_auxHMatrix_inv [Fintype X] [DecidableEq X] (C : Matrix X X ℝ)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {ξ : X → ℝ} (hξ : ∀ x : X, ξ x ≠ 0) :
    infoMatrix C F κ n ξ = Fᵀ * (auxHMatrix C κ n ξ)⁻¹ * F := by
  rw [infoMatrix_of_forall_ne_zero C F κ n hξ, auxHMatrix_eq_add_virtualNoiseDiag C κ n hξ]

/-- On `Ξ_+`, `infoMatrix C F κ n ξ = Fᵀ * (auxHMatrix C κ n ξ)⁻¹ * F`. -/
theorem infoMatrix_eq_auxHMatrix_inv_of_mem_posDesignSet [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) {ξ : X → ℝ}
    (hξ : ξ ∈ posDesignSet X n) :
    infoMatrix C F κ n ξ = Fᵀ * (auxHMatrix C κ n ξ)⁻¹ * F :=
  infoMatrix_eq_auxHMatrix_inv C F κ n fun x ↦ (hξ.2 x).ne'

/-- `infoMatrix C F κ n ξ` is symmetric (`IsHermitian`) whenever `C` is symmetric. -/
theorem isHermitian_infoMatrix [Fintype X] [DecidableEq X] {C : Matrix X X ℝ} (hC : C.IsHermitian)
    (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) : (infoMatrix C F κ n ξ).IsHermitian := by
  have hsum : (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val).IsHermitian :=
    (isHermitian_exactCovMatrix hC _).add ((isHermitian_virtualNoiseDiag κ n ξ).submatrix _)
  simpa only [infoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_mul (exactDesignMatrix F (designSupport ξ))
      (isHermitian_nonsing_inv hsum)

/-- For `C.PosDef`, `0 ≤ κ`, and `ξ ∈ designPolytope X n`, `infoMatrix C F κ n ξ` is positive
semidefinite. -/
theorem posSemidef_infoMatrix [Fintype X] [DecidableEq X] [Finite P] {C : Matrix X X ℝ}
    (hC : C.PosDef) (F : Matrix X P ℝ) {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) : (infoMatrix C F κ n ξ).PosSemidef := by
  have hpd : (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val).PosDef :=
    (posDef_exactCovMatrix hC _).add_posSemidef
      ((posSemidef_virtualNoiseDiag hκ hξ).submatrix Subtype.val)
  simpa only [infoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpd.inv.posSemidef.conjTranspose_mul_mul_same (exactDesignMatrix F (designSupport ξ))

/-- When `C.PosDef`, `0 ≤ κ`, `ξ ∈ designPolytope X n`, and `F(supp ξ)` has injective `mulVec`,
`infoMatrix C F κ n ξ` is positive definite. -/
theorem posDef_infoMatrix_of_injective_on_support [Fintype X] [DecidableEq X] [Fintype P]
    {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ}
    {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n)
    (hF : Function.Injective (exactDesignMatrix F (designSupport ξ)).mulVec) :
    (infoMatrix C F κ n ξ).PosDef := by
  have hpd : (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val).PosDef :=
    (posDef_exactCovMatrix hC _).add_posSemidef
      ((posSemidef_virtualNoiseDiag hκ hξ).submatrix Subtype.val)
  simpa only [infoMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpd.inv.conjTranspose_mul_mul_same hF

/-- When `C.PosDef`, `0 ≤ κ`, `ξ ∈ posDesignSet X n`, and `F` has full column rank,
`infoMatrix C F κ n ξ` is positive definite. -/
theorem posDef_infoMatrix_of_mem_posDesignSet [Fintype X] [DecidableEq X] [Fintype P]
    {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ}
    {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) (hF : Function.Injective F.mulVec) :
    (infoMatrix C F κ n ξ).PosDef := by
  rw [infoMatrix_of_mem_posDesignSet C F κ n hξ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_add_virtualNoiseDiag hC hκ hξ).inv.conjTranspose_mul_mul_same hF

/-- When `C.PosDef`, `0 ≤ κ`, `ξ ∈ posDesignSet X n`, and `F` has full column rank,
`infoMatrix C F κ n ξ` is nonsingular (`IsUnit`). -/
theorem isUnit_infoMatrix_of_mem_posDesignSet [Fintype X] [DecidableEq X] [Fintype P]
    [DecidableEq P] {C : Matrix X X ℝ} (hC : C.PosDef) {F : Matrix X P ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    {n : ℕ} {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) (hF : Function.Injective F.mulVec) :
    IsUnit (infoMatrix C F κ n ξ) :=
  (posDef_infoMatrix_of_mem_posDesignSet hC hκ hξ hF).isUnit

/-- **Exact-design specialization**: for `1 ≤ n` and `T : Finset X`,
`infoMatrix C F κ n (exactDesignMeasure n T) = exactInfoMatrix C F T`. -/
@[simp, grind =]
theorem infoMatrix_exactDesignMeasure [Fintype X] [DecidableEq X] {n : ℕ} (hn : 1 ≤ n)
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (T : Finset X) :
    infoMatrix C F κ n (exactDesignMeasure n T) = exactInfoMatrix C F T := by
  rw [infoMatrix_def, designSupport_exactDesignMeasure hn T, exactInfoMatrix_def]
  have hzero : (virtualNoiseDiag κ n (exactDesignMeasure n T)).submatrix Subtype.val Subtype.val =
      (0 : Matrix T T ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hval]
  rw [hzero, add_zero]

/-- **Uncorrelated constant-variance specialization**: when `C = σ ^ 2 • 1` with `σ ≠ 0`,
`κ = σ ^ 2`, `1 ≤ n`, and `ξ ∈ designPolytope X n`,
`infoMatrix (σ ^ 2 • 1) F (σ ^ 2) n ξ = (n / σ ^ 2) • kieferInfoMatrix F ξ`. -/
theorem infoMatrix_smul_one [Fintype X] [DecidableEq X] {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (F : Matrix X P ℝ) {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) :
    infoMatrix ((σ ^ 2) • (1 : Matrix X X ℝ)) F (σ ^ 2) n ξ =
      ((n : ℝ) / σ ^ 2) • kieferInfoMatrix F ξ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  let S := designSupport ξ
  let d : S → ℝ := fun i ↦ (σ ^ 2 / (n : ℝ)) * (ξ i.1)⁻¹
  let dInv : S → ℝ := ((n : ℝ) / σ ^ 2) • fun i : S ↦ ξ i.1
  have hsub : exactCovMatrix ((σ ^ 2) • (1 : Matrix X X ℝ)) S +
        (virtualNoiseDiag (σ ^ 2) n ξ).submatrix Subtype.val Subtype.val =
      Matrix.diagonal d := by
    rw [exactCovMatrix_add_virtualNoiseDiag_submatrix_eq_auxHMatrix]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [auxHMatrix_def, d]
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [auxHMatrix_def, hij, hval]
  have hmul : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    have hxi_ne : ξ i.1 ≠ 0 := (pos_of_mem_designPolytope_of_mem_designSupport hξ i.2).ne'
    dsimp [d, dInv]
    field_simp [hσ_pos.ne', hn_pos.ne', hxi_ne]
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal dInv := Matrix.inv_eq_right_inv hmul
  rw [infoMatrix_def, hsub, hinv, ← kieferInfoMatrix_eq_transpose_mul_diagonal_mul,
    kieferInfoMatrix_smul]
  congr 1
  ext p q
  simp only [kieferInfoMatrix_apply, exactDesignMatrix_apply]
  exact (Finset.sum_coe_sort S fun x ↦ ξ x * (F x p * F x q)).trans
    (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by
      have hx0 : ξ x = 0 := not_not.mp (mt mem_designSupport_iff.mpr hx)
      rw [hx0, zero_mul])

/-- Equivalent form of `infoMatrix_smul_one` in terms of `uncorrInfoMatrix`:
`infoMatrix (σ ^ 2 • 1) F (σ ^ 2) n ξ = n • uncorrInfoMatrix F (σ ^ 2) ξ`. -/
theorem infoMatrix_smul_one_eq_smul_uncorrInfoMatrix [Fintype X] [DecidableEq X] {σ : ℝ}
    (hσ : σ ≠ 0) {n : ℕ} (hn : 1 ≤ n) (F : Matrix X P ℝ) {ξ : X → ℝ}
    (hξ : ξ ∈ designPolytope X n) :
    infoMatrix ((σ ^ 2) • (1 : Matrix X X ℝ)) F (σ ^ 2) n ξ =
      (n : ℝ) • uncorrInfoMatrix F (σ ^ 2) ξ := by
  rw [infoMatrix_smul_one hσ hn F hξ, uncorrInfoMatrix_def, smul_smul, div_eq_mul_inv]

/-- Non-degenerate witness on `X = Fin 3`, `P = Fin 2`, `n = 2`, and `σ = 1` (`C = 1`, `κ = 1`)
with full-column-rank `F` and `ξ ∈ posDesignSet (Fin 3) 2` demonstrating
`infoMatrix 1 F 1 2 ξ ≠ kieferInfoMatrix F ξ` and `infoMatrix 1 F 1 2 ξ ≠ uncorrInfoMatrix F 1 ξ`.
-/
theorem exists_infoMatrix_smul_one_ne_kieferInfoMatrix :
    ∃ (F : Matrix (Fin 3) (Fin 2) ℝ) (ξ : Fin 3 → ℝ),
      Function.Injective F.mulVec ∧
      ξ ∈ posDesignSet (Fin 3) 2 ∧
      infoMatrix 1 F 1 2 ξ ≠ kieferInfoMatrix F ξ ∧
      infoMatrix 1 F 1 2 ξ ≠ uncorrInfoMatrix F 1 ξ := by
  let F : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if i.val = j.val then 1 else 0
  let ξ : Fin 3 → ℝ := uniformDesign (Fin 3)
  have hF_inj : Function.Injective F.mulVec := by
    intro u v huv; ext j; fin_cases j
    · simpa [F, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun huv 0
    · simpa [F, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun huv 1
  have hξ : ξ ∈ posDesignSet (Fin 3) 2 := uniformDesign_mem_posDesignSet (by decide) (by decide)
  have hinfo : infoMatrix 1 F 1 2 ξ = (2 : ℝ) • kieferInfoMatrix F ξ := by
    simpa using infoMatrix_smul_one (σ := 1) one_ne_zero (by decide : 1 ≤ 2) F hξ.1
  have hentry : kieferInfoMatrix F ξ 0 0 = (3 : ℝ)⁻¹ := by simp [ξ, F]
  have hne_kiefer : infoMatrix 1 F 1 2 ξ ≠ kieferInfoMatrix F ξ := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    rw [hinfo, Matrix.smul_apply, smul_eq_mul, hentry] at h00
    norm_num at h00
  have hne_uncorr : infoMatrix 1 F 1 2 ξ ≠ uncorrInfoMatrix F 1 ξ := by
    have huncorr : uncorrInfoMatrix F 1 ξ = kieferInfoMatrix F ξ := by simp [uncorrInfoMatrix_def]
    rwa [huncorr]
  exact ⟨F, ξ, hF_inj, hξ, hne_kiefer, hne_uncorr⟩

/-- Scalar quadratic form `γ_u(ξ) = u(supp ξ)ᵀ (C(supp ξ) + W(supp ξ))⁻¹ u(supp ξ)`. -/
def gammaForm [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u : X → ℝ)
    (ξ : X → ℝ) : ℝ :=
  (fun i : designSupport ξ ↦ u i.1) ⬝ᵥ
    ((exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
        (fun i : designSupport ξ ↦ u i.1))

theorem gammaForm_def [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u : X → ℝ)
    (ξ : X → ℝ) :
    gammaForm C κ n u ξ =
      (fun i : designSupport ξ ↦ u i.1) ⬝ᵥ
        ((exactCovMatrix C (designSupport ξ) +
          (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
            (fun i : designSupport ξ ↦ u i.1)) := by rfl

@[simp, grind =]
theorem gammaForm_zero [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) :
    gammaForm C κ n 0 ξ = 0 := by
  simp [gammaForm_def]

/-- Full-support formula: if `∀ x, ξ x ≠ 0`, then
`gammaForm C κ n u ξ = u ⬝ᵥ ((C + virtualNoiseDiag κ n ξ)⁻¹ *ᵥ u)`. -/
theorem gammaForm_of_forall_ne_zero [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    (u : X → ℝ) {ξ : X → ℝ} (hξ : ∀ x : X, ξ x ≠ 0) :
    gammaForm C κ n u ξ = u ⬝ᵥ ((C + virtualNoiseDiag κ n ξ)⁻¹ *ᵥ u) := by
  have hS : designSupport ξ = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x ↦ mem_designSupport_iff.mpr (hξ x)
  let e : designSupport ξ ≃ X :=
    ⟨Subtype.val, fun x ↦ ⟨x, hS ▸ Finset.mem_univ x⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let B := C + virtualNoiseDiag κ n ξ
  have hmat : exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val = B.submatrix e e := by rfl
  rw [gammaForm_def, hmat, submatrix_equiv_inv B e]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  calc ∑ i : designSupport ξ, u (e i) * ∑ j : designSupport ξ, B⁻¹ (e i) (e j) * u (e j)
      = ∑ i : designSupport ξ, u (e i) * ∑ j : X, B⁻¹ (e i) j * u j :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (u (e i) * ·)
          (e.sum_comp fun j ↦ B⁻¹ (e i) j * u j)
    _ = ∑ i : X, u i * ∑ j : X, B⁻¹ i j * u j :=
        e.sum_comp fun i ↦ u i * ∑ j : X, B⁻¹ i j * u j

/-- On `Ξ_+`, `gammaForm C κ n u ξ = u ⬝ᵥ ((C + virtualNoiseDiag κ n ξ)⁻¹ *ᵥ u)`. -/
theorem gammaForm_of_mem_posDesignSet [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ)
    (n : ℕ) (u : X → ℝ) {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) :
    gammaForm C κ n u ξ = u ⬝ᵥ ((C + virtualNoiseDiag κ n ξ)⁻¹ *ᵥ u) :=
  gammaForm_of_forall_ne_zero C κ n u fun x ↦ (hξ.2 x).ne'

/-- Full-support `H(ξ)` formula: if `∀ x, ξ x ≠ 0`, then
`gammaForm C κ n u ξ = u ⬝ᵥ ((auxHMatrix C κ n ξ)⁻¹ *ᵥ u)`. -/
theorem gammaForm_eq_auxHMatrix_inv [Fintype X] [DecidableEq X] (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ)
    (u : X → ℝ) {ξ : X → ℝ} (hξ : ∀ x : X, ξ x ≠ 0) :
    gammaForm C κ n u ξ = u ⬝ᵥ ((auxHMatrix C κ n ξ)⁻¹ *ᵥ u) := by
  rw [gammaForm_of_forall_ne_zero C κ n u hξ, auxHMatrix_eq_add_virtualNoiseDiag C κ n hξ]

/-- On `Ξ_+`, `gammaForm C κ n u ξ = u ⬝ᵥ ((auxHMatrix C κ n ξ)⁻¹ *ᵥ u)`. -/
theorem gammaForm_eq_auxHMatrix_inv_of_mem_posDesignSet [Fintype X] [DecidableEq X]
    (C : Matrix X X ℝ) (κ : ℝ) (n : ℕ) (u : X → ℝ) {ξ : X → ℝ} (hξ : ξ ∈ posDesignSet X n) :
    gammaForm C κ n u ξ = u ⬝ᵥ ((auxHMatrix C κ n ξ)⁻¹ *ᵥ u) :=
  gammaForm_eq_auxHMatrix_inv C κ n u fun x ↦ (hξ.2 x).ne'

/-- For `C.PosDef`, `0 ≤ κ`, and `ξ ∈ designPolytope X n`, `0 ≤ gammaForm C κ n u ξ`. -/
theorem gammaForm_nonneg [Fintype X] [DecidableEq X] {C : Matrix X X ℝ} (hC : C.PosDef) {κ : ℝ}
    (hκ : 0 ≤ κ) {n : ℕ} (u : X → ℝ) {ξ : X → ℝ} (hξ : ξ ∈ designPolytope X n) :
    0 ≤ gammaForm C κ n u ξ := by
  have hpd : (exactCovMatrix C (designSupport ξ) +
      (virtualNoiseDiag κ n ξ).submatrix Subtype.val Subtype.val).PosDef :=
    (posDef_exactCovMatrix hC _).add_posSemidef
      ((posSemidef_virtualNoiseDiag hκ hξ).submatrix Subtype.val)
  simpa only [gammaForm_def, star_trivial] using
    hpd.inv.posSemidef.dotProduct_mulVec_nonneg (fun i : designSupport ξ ↦ u i.1)

/-- **Quadratic form bridge (`tᵀ M(ξ) t = γ_{F t}(ξ)`)**: for every direction `t : P → ℝ`,
`t ⬝ᵥ (infoMatrix C F κ n ξ *ᵥ t) = gammaForm C κ n (F *ᵥ t) ξ`. -/
theorem dotProduct_infoMatrix_mulVec_eq_gammaForm [Fintype X] [DecidableEq X] [Fintype P]
    (C : Matrix X X ℝ) (F : Matrix X P ℝ) (κ : ℝ) (n : ℕ) (ξ : X → ℝ) (t : P → ℝ) :
    t ⬝ᵥ (infoMatrix C F κ n ξ *ᵥ t) = gammaForm C κ n (F *ᵥ t) ξ := by
  have hsub_mulVec : exactDesignMatrix F (designSupport ξ) *ᵥ t =
      fun i : designSupport ξ ↦ (F *ᵥ t) i.1 := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [infoMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, hsub_mulVec, gammaForm_def]

end VirtualNoiseAndInfoMatrix

end Papers.arxiv_2103_02989
