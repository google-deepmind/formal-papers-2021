module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, R. B. Bapat, Shivani Goel,
   "Generalized Euclidean distance matrices", arXiv:2103.03603,
   https://arxiv.org/abs/2103.03603. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2103_03603.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Generalized Euclidean Distance Matrices: Spectrum and Fractional Powers

This module formalizes Sections 2.1 and 2.2 of R. Balaji, R. B. Bapat, and Shivani Goel,
*Generalized Euclidean distance matrices* (`arXiv:2103.03603v2`), under standard Lean axioms.

## Main declarations

* **Orthogonal Laplacian eigenbasis and symmetric similarity model (Section 2.1)**:
  `gedmOrthogonal`, `gedmOrthogonalUnits`, `gedmLaplacianEigenvalues`, `gedmDiagProjVec`,
  `gedmScale`, `gedmScaleUnits`, `gedmSymmModel`, `gedmSimUnits`, `gedmBorderedUnits`,
  `IsGEDM.exists_isSymm_conj`, `IsGEDM.hasRealSpectrum`, `IsGEDM.isDiagonalizable`,
  `IsGEDM.posEigenvalueCount_eq_one`, `IsGEDM.hasRealSpectrum_borderedMatrix`,
  `IsGEDM.posEigenvalueCount_borderedMatrix_eq_one`.
* **Sign pattern of `(ρ(D) I - D)^r` and numerical example (Section 2.2)**:
  `gedmShiftedRpow`, `shiftedRpow`, `IsGEDM.perronRoot_pos`,
  `IsGEDM.abs_charpoly_root_le_perronRoot`, `IsEntrywiseNonneg.perronRoot_smul_one_sub_isMMatrix`,
  `isMMatrix_gedmShiftedRpow_of_isGEDM`, `IsGEDM.isMMatrix_shiftedRpow`,
  `exampleGEDM_shiftedRpow_half_isMMatrix`, `example24Laplacian`, `example24GEDM`,
  `example24GEDM_eq`, `example24GEDM_charpoly`, `perronRoot_example24GEDM_eq`,
  `perronRoot_example24GEDM_bounds`, `example24GEDM_shiftedRpow_half_isMMatrix`,
  `example24GEDM_shiftedRpow_half_eq`.

## Source correspondence

* Section 2.1 (`\label{ww}`, `\label{pdp}`, `\label{m4}`, Corollary `\label{bordered}`):
  `gedmOrthogonal`, `gedmLaplacianEigenvalues`, `gedmSymmModel`, `gedmBorderedUnits`,
  `IsGEDM.exists_isSymm_conj`, `IsGEDM.hasRealSpectrum`, `IsGEDM.isDiagonalizable`,
  `IsGEDM.posEigenvalueCount_eq_one`, `IsGEDM.hasRealSpectrum_borderedMatrix`,
  `IsGEDM.posEigenvalueCount_borderedMatrix_eq_one`.
* Section 2.2 (Corollary 2.3 and Example 2.4):
  `gedmShiftedRpow`, `shiftedRpow`, `isMMatrix_gedmShiftedRpow_of_isGEDM`,
  `IsGEDM.isMMatrix_shiftedRpow`, `exampleGEDM_shiftedRpow_half_isMMatrix`,
  `example24GEDM_charpoly`, `perronRoot_example24GEDM_eq`,
  `example24GEDM_shiftedRpow_half_isMMatrix`, `example24GEDM_shiftedRpow_half_eq`.

## Formalization notes

* In the proof of Corollary `\label{bordered}`, `1ᵀ U W` equals `(n / δ) e₁ᵀ` (not `(1 / δ) e₁ᵀ`),
  so the diagonal rescaling producing a symmetric bordered matrix is `Diag(I, b / a)` rather than
  `Diag(I, 1 / δ)`, yielding `borderedMatrix (gedmSymmModel a b L) (√n e₁)` (`gedmBorderedUnits`).
-/

public section

open Polynomial
open scoped BigOperators Finset InnerProductSpace Matrix Topology

namespace Papers.arxiv_2103_03603

/-! ### 1. Orthogonal Laplacian eigenbasis and symmetric similarity model -/

section SpectralModel

private noncomputable def unitOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt n)⁻¹ • WithLp.toLp 2 (onesVec n)

private lemma norm_unitOnesVec {n : ℕ} [NeZero n] : ‖unitOnesVec n‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (onesVec n)‖ ^ 2 = (n : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [onesVec_apply]
  have hnorm : ‖WithLp.toLp 2 (onesVec n)‖ = Real.sqrt n := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hn : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  rw [unitOnesVec, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), hnorm,
    inv_mul_cancel₀ hn.ne']

private noncomputable def onesPerpSubmodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℝ {unitOnesVec n})ᗮ

private lemma finrank_onesPerpSubmodule {n : ℕ} [NeZero n] :
    Module.finrank ℝ (onesPerpSubmodule n) = n - 1 := by
  have hne : unitOnesVec n ≠ 0 := fun h ↦ by
    have hn := norm_unitOnesVec (n := n); rw [h, norm_zero] at hn; linarith
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {unitOnesVec n})
  rw [show Module.finrank ℝ (Submodule.span ℝ {unitOnesVec n}) = 1 from finrank_span_singleton hne,
    finrank_euclideanSpace_fin] at hsum
  change 1 + Module.finrank ℝ (onesPerpSubmodule n) = n at hsum; omega

private noncomputable def symmPerpEnd {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ (onesPerpSubmodule n) where
  toFun x := (onesPerpSubmodule n).orthogonalProjectionOnto
    (((2 : ℝ)⁻¹ • (L + Lᵀ)).toEuclideanLin x)
  map_add' x y := by simp; abel
  map_smul' r x := by simp

private lemma isSymmetric_symmPerpEnd {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (symmPerpEnd L).IsSymmetric := by
  let S : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (L + Lᵀ)
  have hS : S.IsSymm := by ext i j; simp [S, add_comm]
  have hS_symm := Matrix.isSymmetric_toEuclideanLin_iff.mpr (S.isHermitian_iff_isSymm.mpr hS)
  intro x y
  change ⟪(onesPerpSubmodule n).starProjection (S.toEuclideanLin x),
      (y : EuclideanSpace ℝ (Fin n))⟫_ℝ =
    ⟪(x : EuclideanSpace ℝ (Fin n)),
      (onesPerpSubmodule n).starProjection (S.toEuclideanLin y)⟫_ℝ
  have h1 :=
    Submodule.starProjection_inner_eq_zero (S.toEuclideanLin x) (y : EuclideanSpace ℝ (Fin n)) y.2
  have h2 :=
    Submodule.starProjection_inner_eq_zero (S.toEuclideanLin y) (x : EuclideanSpace ℝ (Fin n)) x.2
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  calc ⟪(onesPerpSubmodule n).starProjection (S.toEuclideanLin x),
        (y : EuclideanSpace ℝ (Fin n))⟫_ℝ
      = ⟪S.toEuclideanLin x, (y : EuclideanSpace ℝ (Fin n))⟫_ℝ := h1.symm
    _ = ⟪(x : EuclideanSpace ℝ (Fin n)), S.toEuclideanLin y⟫_ℝ := hS_symm x y
    _ = ⟪(x : EuclideanSpace ℝ (Fin n)),
          (onesPerpSubmodule n).starProjection (S.toEuclideanLin y)⟫_ℝ := by
        have h3 : ⟪(x : EuclideanSpace ℝ (Fin n)), S.toEuclideanLin y⟫_ℝ =
            ⟪S.toEuclideanLin y, (x : EuclideanSpace ℝ (Fin n))⟫_ℝ := real_inner_comm _ _
        have h4 : ⟪(onesPerpSubmodule n).starProjection (S.toEuclideanLin y),
              (x : EuclideanSpace ℝ (Fin n))⟫_ℝ =
            ⟪(x : EuclideanSpace ℝ (Fin n)),
              (onesPerpSubmodule n).starProjection (S.toEuclideanLin y)⟫_ℝ :=
          real_inner_comm _ _
        exact h3.trans (h2.trans h4)

private noncomputable def gedmBasisVec {n : ℕ} [NeZero n] (L : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  if _ : i.val = 0 then unitOnesVec n
  else ((isSymmetric_symmPerpEnd L).eigenvectorBasis (finrank_onesPerpSubmodule (n := n))
    (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n - 1)).rev : EuclideanSpace ℝ (Fin n))

private noncomputable def gedmEigenvalueFun {n : ℕ} [NeZero n] (L : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  if _ : i.val = 0 then 0
  else (isSymmetric_symmPerpEnd L).eigenvalues (finrank_onesPerpSubmodule (n := n))
    (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n - 1)).rev

private lemma inner_gedmBasisVec {n : ℕ} [NeZero n] (L : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ⟪gedmBasisVec L i, gedmBasisVec L j⟫_ℝ = if i = j then 1 else 0 := by
  let bH := (isSymmetric_symmPerpEnd L).eigenvectorBasis (finrank_onesPerpSubmodule (n := n))
  have hmem_K : unitOnesVec n ∈ Submodule.span ℝ {unitOnesVec n} :=
    Submodule.subset_span (Set.mem_singleton _)
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have hij : i = j := Fin.ext (by omega)
    simp only [gedmBasisVec, hj, ↓reduceDIte, hij, ↓reduceIte, real_inner_self_eq_norm_sq,
      norm_unitOnesVec, one_pow]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp only [gedmBasisVec, hi, hj, ↓reduceDIte, hij, ↓reduceIte]; rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp
      (bH (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n - 1)).rev).2 _ hmem_K
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp only [gedmBasisVec, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
    exact (Submodule.mem_orthogonal' _ _).mp
      (bH (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n - 1)).rev).2 _ hmem_K
  · simp only [gedmBasisVec, hi, hj, ↓reduceDIte]
    let ki : Fin (n - 1) := (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin (n - 1)).rev
    let kj : Fin (n - 1) := (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n - 1)).rev
    have hki_kj : ki = kj ↔ i = j := ⟨fun h ↦ Fin.ext (by
      have hrev := congrArg Fin.val (Fin.rev_inj.mp h); dsimp at hrev; omega),
      fun h ↦ by subst h; rfl⟩
    change ⟪bH ki, bH kj⟫_ℝ = if i = j then 1 else 0
    simp only [orthonormal_iff_ite.mp bH.orthonormal ki kj, hki_kj]

private lemma orthonormal_gedmBasisVec {n : ℕ} [NeZero n] (L : Matrix (Fin n) (Fin n) ℝ) :
    Orthonormal ℝ (gedmBasisVec L) := orthonormal_iff_ite.mpr (inner_gedmBasisVec L)

private noncomputable def gedmOrthonormalBasis {n : ℕ} [NeZero n]
    (L : Matrix (Fin n) (Fin n) ℝ) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_gedmBasisVec L) <| Eq.ge <| Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card (orthonormal_gedmBasisVec L).linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]

/-- Orthogonal matrix `U` associated to `L : Matrix (Fin n) (Fin n) ℝ`, whose first column (for
`n ≠ 0`) is `(Real.sqrt n)⁻¹ • onesVec n` and which diagonalizes any generalized Laplacian `L`
with nondecreasing eigenvalues `0 = α₀ ≤ α₁ ≤ ⋯ ≤ α_{n-1}`. -/
noncomputable def gedmOrthogonal {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hn : n = 0 then 1
  else let _ : NeZero n := ⟨hn⟩
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (gedmOrthonormalBasis L).toBasis

/-- `gedmOrthogonal L` belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem gedmOrthogonal_mem_orthogonalGroup {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    gedmOrthogonal L ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [gedmOrthogonal]; split_ifs with hn
  · exact one_mem _
  · let _ : NeZero n := ⟨hn⟩
    exact OrthonormalBasis.toMatrix_orthonormalBasis_mem_orthogonal
      (EuclideanSpace.basisFun (Fin n) ℝ) (gedmOrthonormalBasis L)

/-- `(gedmOrthogonal L)ᵀ * gedmOrthogonal L = 1`. -/
@[simp] theorem transpose_mul_gedmOrthogonal {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmOrthogonal L)ᵀ * gedmOrthogonal L = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (gedmOrthogonal_mem_orthogonalGroup L)

/-- `gedmOrthogonal L * (gedmOrthogonal L)ᵀ = 1`. -/
@[simp] theorem gedmOrthogonal_mul_transpose {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    gedmOrthogonal L * (gedmOrthogonal L)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (gedmOrthogonal_mem_orthogonalGroup L)

/-- `gedmOrthogonal L` bundled as a matrix unit with inverse `(gedmOrthogonal L)ᵀ`. -/
noncomputable def gedmOrthogonalUnits {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  ⟨gedmOrthogonal L, (gedmOrthogonal L)ᵀ, gedmOrthogonal_mul_transpose L,
    transpose_mul_gedmOrthogonal L⟩

@[simp] theorem coe_gedmOrthogonalUnits {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmOrthogonalUnits L : Matrix (Fin n) (Fin n) ℝ) = gedmOrthogonal L := by rfl

theorem coe_gedmOrthogonalUnits_inv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmOrthogonalUnits L : Matrix (Fin n) (Fin n) ℝ)⁻¹ = (gedmOrthogonal L)ᵀ := by
  rw [← Matrix.coe_units_inv, gedmOrthogonalUnits]; rfl

private lemma gedmOrthogonal_apply_eq {n : ℕ} [NeZero n] (L : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : gedmOrthogonal L i j = (gedmBasisVec L j).ofLp i := by
  rw [gedmOrthogonal]; split_ifs with hn
  · exact absurd hn (NeZero.ne n)
  · simp [Module.Basis.toMatrix_apply, gedmOrthonormalBasis, OrthonormalBasis.coe_mk]

/-- The first column of `gedmOrthogonal L` equals `(Real.sqrt n)⁻¹ • onesVec n`. -/
@[simp] theorem gedmOrthogonal_apply_zero {n : ℕ} [NeZero n] (L : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : gedmOrthogonal L i 0 = (Real.sqrt n)⁻¹ := by
  rw [gedmOrthogonal_apply_eq, gedmBasisVec]; split_ifs with h
  · simp [unitOnesVec, onesVec_apply]
  · exact absurd rfl h

/-- Multiplying `(gedmOrthogonal L)ᵀ` on `onesVec n` yields `Real.sqrt n • Pi.single 0 1`. -/
@[simp] theorem transpose_gedmOrthogonal_mulVec_onesVec {n : ℕ} [NeZero n]
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmOrthogonal L)ᵀ *ᵥ onesVec n = Real.sqrt n • Pi.single 0 1 := by
  have hcol0 : gedmOrthogonal L *ᵥ Pi.single 0 (1 : ℝ) = (Real.sqrt n)⁻¹ • onesVec n := by
    ext i; simp [gedmOrthogonal_apply_zero, onesVec_apply]
  have h1 : (gedmOrthogonal L)ᵀ *ᵥ (gedmOrthogonal L *ᵥ Pi.single 0 (1 : ℝ)) =
      Pi.single 0 (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec, transpose_mul_gedmOrthogonal, Matrix.one_mulVec]
  rw [hcol0, Matrix.mulVec_smul] at h1
  have hn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  calc (gedmOrthogonal L)ᵀ *ᵥ onesVec n
      = Real.sqrt n • ((Real.sqrt n)⁻¹ • ((gedmOrthogonal L)ᵀ *ᵥ onesVec n)) := by
          rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    _ = Real.sqrt n • Pi.single 0 1 := by rw [h1]

/-- Eigenvalue tuple `0 = α₀ ≤ α₁ ≤ ⋯ ≤ α_{n-1}` associated to `gedmOrthogonal L`. -/
noncomputable def gedmLaplacianEigenvalues {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  if hn : n = 0 then 0 else let _ : NeZero n := ⟨hn⟩; gedmEigenvalueFun L

/-- The zeroth eigenvalue in `gedmLaplacianEigenvalues L` is `0`. -/
@[simp] theorem gedmLaplacianEigenvalues_zero {n : ℕ} [NeZero n]
    (L : Matrix (Fin n) (Fin n) ℝ) : gedmLaplacianEigenvalues L 0 = 0 := by
  rw [gedmLaplacianEigenvalues]; split_ifs with hn
  · exact absurd hn (NeZero.ne n)
  · simp [gedmEigenvalueFun]

/-- For a generalized Laplacian `L`, the columns of `gedmOrthogonal L` are eigenvectors of `L`
with eigenvalues `gedmLaplacianEigenvalues L`. -/
theorem IsGenLaplacian.mulVec_col_gedmOrthogonal {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (j : Fin n) :
    L *ᵥ (gedmOrthogonal L).col j = gedmLaplacianEigenvalues L j • (gedmOrthogonal L).col j := by
  have _ : NeZero n := ⟨(Fin.pos j).ne'⟩
  have hcol : (gedmOrthogonal L).col j = (gedmBasisVec L j).ofLp := by
    ext i; simp [Matrix.col_apply, gedmOrthogonal_apply_eq]
  have heig : gedmLaplacianEigenvalues L j = gedmEigenvalueFun L j := by
    rw [gedmLaplacianEigenvalues]; split_ifs with hn
    · exact absurd hn (NeZero.ne n)
    · rfl
  rw [hcol, heig]
  by_cases hj : j.val = 0
  · simp only [gedmBasisVec, gedmEigenvalueFun, hj, ↓reduceDIte, unitOnesVec, zero_smul,
      WithLp.ofLp_smul]
    rw [Matrix.mulVec_smul, hL.mulVec_onesVec, smul_zero]
  · simp only [gedmBasisVec, gedmEigenvalueFun, hj, ↓reduceDIte]
    let bH := (isSymmetric_symmPerpEnd L).eigenvectorBasis (finrank_onesPerpSubmodule (n := n))
    let k : Fin (n - 1) := (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (n - 1)).rev
    have hspec := (isSymmetric_symmPerpEnd L).apply_eigenvectorBasis
      (finrank_onesPerpSubmodule (n := n)) k
    have hS : (2 : ℝ)⁻¹ • (L + Lᵀ) = L := by
      rw [hL.isSymm.eq, ← two_smul ℝ L, smul_smul]; norm_num
    have hmem : L.toEuclideanLin (bH k : EuclideanSpace ℝ (Fin n)) ∈ onesPerpSubmodule n := by
      change L.toEuclideanLin (bH k : EuclideanSpace ℝ (Fin n)) ∈
        (Submodule.span ℝ {unitOnesVec n})ᗮ
      rw [Submodule.mem_orthogonal']
      rintro u hu; rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      simp only [unitOnesVec, inner_smul_right]
      have hdot : ⟪L.toEuclideanLin (bH k), WithLp.toLp 2 (onesVec n)⟫_ℝ = 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
        calc ∑ i, onesVec n i * (L *ᵥ (bH k : EuclideanSpace ℝ (Fin n)).ofLp) i
            = onesVec n ⬝ᵥ (L *ᵥ (bH k : EuclideanSpace ℝ (Fin n)).ofLp) := rfl
          _ = (onesVec n ᵥ* L) ⬝ᵥ (bH k : EuclideanSpace ℝ (Fin n)).ofLp :=
                Matrix.dotProduct_mulVec _ _ _
          _ = 0 := by rw [hL.vecMul_onesVec, zero_dotProduct]
      rw [hdot, mul_zero, mul_zero]
    have hproj : (symmPerpEnd L (bH k) : EuclideanSpace ℝ (Fin n)) = L.toEuclideanLin (bH k) := by
      change ((onesPerpSubmodule n).orthogonalProjectionOnto
        (((2 : ℝ)⁻¹ • (L + Lᵀ)).toEuclideanLin (bH k)) : EuclideanSpace ℝ (Fin n)) = _
      rw [hS, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr hmem]
    have hval := congrArg (fun v : onesPerpSubmodule n ↦ (v : EuclideanSpace ℝ (Fin n)).ofLp) hspec
    change (symmPerpEnd L (bH k) : EuclideanSpace ℝ (Fin n)).ofLp =
      ((isSymmetric_symmPerpEnd L).eigenvalues (finrank_onesPerpSubmodule (n := n)) k •
        (bH k : EuclideanSpace ℝ (Fin n))).ofLp at hval
    rw [hproj, Matrix.toLpLin_apply, WithLp.ofLp_smul] at hval; exact hval

/-- For a generalized Laplacian `L`, `(gedmOrthogonal L)ᵀ * L * gedmOrthogonal L` is diagonal with
entries `gedmLaplacianEigenvalues L`. -/
theorem IsGenLaplacian.transpose_gedmOrthogonal_mul_mul {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedmOrthogonal L)ᵀ * L * gedmOrthogonal L =
      Matrix.diagonal (gedmLaplacianEigenvalues L) := by
  have hLU : L * gedmOrthogonal L =
      gedmOrthogonal L * Matrix.diagonal (gedmLaplacianEigenvalues L) := by
    ext i j
    have hmul := congrFun (hL.mulVec_col_gedmOrthogonal j) i
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hmul
  rw [Matrix.mul_assoc, hLU, ← Matrix.mul_assoc, transpose_mul_gedmOrthogonal, Matrix.one_mul]

/-- Every entry of `gedmLaplacianEigenvalues L` is nonnegative for a generalized Laplacian `L`. -/
theorem IsGenLaplacian.gedmLaplacianEigenvalues_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (i : Fin n) : 0 ≤ gedmLaplacianEigenvalues L i := by
  have hD : (Matrix.diagonal (gedmLaplacianEigenvalues L)).PosSemidef := by
    rw [← hL.transpose_gedmOrthogonal_mul_mul]
    have hP : (gedmOrthogonal L)ᴴ = (gedmOrthogonal L)ᵀ := rfl
    simpa [hP, Matrix.mul_assoc] using hL.posSemidef.conjTranspose_mul_mul_same (gedmOrthogonal L)
  simpa using hD.diag_nonneg (i := i)

/-- For a generalized Laplacian `L`, `gedmLaplacianEigenvalues L` is nondecreasing. -/
theorem IsGenLaplacian.monotone_gedmLaplacianEigenvalues {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : Monotone (gedmLaplacianEigenvalues L) := by
  intro i j hij; have _ : NeZero n := ⟨(Fin.pos i).ne'⟩
  by_cases hi : i.val = 0
  · rw [show i = 0 from Fin.ext hi, gedmLaplacianEigenvalues_zero]
    exact hL.gedmLaplacianEigenvalues_nonneg j
  · have hj : j.val ≠ 0 := by have : i.val ≤ j.val := hij; omega
    rw [gedmLaplacianEigenvalues]; split_ifs with hn
    · exact absurd hn (NeZero.ne n)
    · simp only [gedmEigenvalueFun, hi, hj, ↓reduceDIte]
      refine (isSymmetric_symmPerpEnd L).eigenvalues_antitone
        (finrank_onesPerpSubmodule (n := n)) ?_
      rw [Fin.rev_le_rev, Fin.le_def]
      have := i.isLt; have := j.isLt; have : i.val ≤ j.val := hij; dsimp; omega

/-- Sum of `gedmLaplacianEigenvalues L` equals `L.trace` for a generalized Laplacian `L`. -/
theorem IsGenLaplacian.sum_gedmLaplacianEigenvalues {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : ∑ i : Fin n, gedmLaplacianEigenvalues L i = L.trace := by
  have htr : ((gedmOrthogonal L)ᵀ * L * gedmOrthogonal L).trace = L.trace := by
    rw [Matrix.trace_mul_cycle, gedmOrthogonal_mul_transpose, Matrix.one_mul]
  rw [← htr, hL.transpose_gedmOrthogonal_mul_mul, Matrix.trace_diagonal]

/-- `TauCeti.incSort (sortedEigenvalues L)` equals `gedmLaplacianEigenvalues L`. -/
theorem IsGenLaplacian.incSort_sortedEigenvalues_eq_gedmLaplacianEigenvalues {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    TauCeti.incSort (sortedEigenvalues L) = gedmLaplacianEigenvalues L := by
  have hconj : (gedmOrthogonalUnits L : Matrix (Fin n) (Fin n) ℝ)⁻¹ * L *
      gedmOrthogonalUnits L = Matrix.diagonal (gedmLaplacianEigenvalues L) := by
    rw [coe_gedmOrthogonalUnits_inv, coe_gedmOrthogonalUnits]
    exact hL.transpose_gedmOrthogonal_mul_mul
  have hsort_eq : sortedEigenvalues L =
      sortedEigenvalues (Matrix.diagonal (gedmLaplacianEigenvalues L)) := by
    rw [← hconj, sortedEigenvalues_conj_units]
  have hdiag_symm : (Matrix.diagonal (gedmLaplacianEigenvalues L)).IsSymm :=
    Matrix.isSymm_diagonal _
  have hmset : Multiset.map (sortedEigenvalues L) Finset.univ.val =
      Multiset.map (gedmLaplacianEigenvalues L) Finset.univ.val := by
    rw [hsort_eq, multiset_map_sortedEigenvalues_eq_roots (IsSymm.hasRealSpectrum hdiag_symm),
      Matrix.charpoly_diagonal]
    have hmap : (∏ a : Fin n, (X - C (gedmLaplacianEigenvalues L a))).roots =
        (Multiset.map (fun x ↦ X - C x)
          (Multiset.map (gedmLaplacianEigenvalues L) Finset.univ.val)).prod.roots := by
      rw [Multiset.map_map]; rfl
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort (sortedEigenvalues L)
  have hp1 : List.Perm (List.ofFn (TauCeti.incSort (sortedEigenvalues L)))
      (List.ofFn (sortedEigenvalues L)) := by
    rw [hσ]; exact σ.ofFn_comp_perm (sortedEigenvalues L)
  have hp2 : List.Perm (List.ofFn (sortedEigenvalues L))
      (List.ofFn (gedmLaplacianEigenvalues L)) := by
    rw [← Multiset.coe_eq_coe]
    simpa [Fin.univ_def, List.ofFn_eq_map] using hmset
  exact List.ofFn_injective ((hp1.trans hp2).eq_of_pairwise'
    (TauCeti.incSort_monotone _).sortedLE_ofFn.pairwise
    hL.monotone_gedmLaplacianEigenvalues.sortedLE_ofFn.pairwise)

/-- The projection vector `s := Real.sqrt n • (gedmOrthogonal L)ᵀ *ᵥ L.diag`. -/
noncomputable def gedmDiagProjVec {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  Real.sqrt n • ((gedmOrthogonal L)ᵀ *ᵥ L.diag)

/-- The zeroth entry of `gedmDiagProjVec L` equals `L.trace` when `n ≠ 0`. -/
@[simp] theorem gedmDiagProjVec_apply_zero {n : ℕ} [NeZero n]
    (L : Matrix (Fin n) (Fin n) ℝ) : gedmDiagProjVec L 0 = L.trace := by
  have hn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  simp only [gedmDiagProjVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, gedmOrthogonal_apply_zero]
  rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]; rfl

private lemma transpose_gedmOrthogonal_mul_diagonal_mul_allOnes_mul {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmOrthogonal L)ᵀ * Matrix.diagonal L.diag * allOnesMatrix n * gedmOrthogonal L =
      Matrix.of fun i j ↦ if j.val = 0 then gedmDiagProjVec L i else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have _ : NeZero n := ⟨hn.ne'⟩
    have hJU : allOnesMatrix n * gedmOrthogonal L =
        Matrix.of fun (_ : Fin n) (j : Fin n) ↦ if j.val = 0 then Real.sqrt n else 0 := by
      ext i j
      have hcol := congrFun (transpose_gedmOrthogonal_mulVec_onesVec L) j
      have hsum : ∑ k : Fin n, gedmOrthogonal L k j = ((gedmOrthogonal L)ᵀ *ᵥ onesVec n) j := by
        simp [Matrix.mulVec, dotProduct, onesVec_apply]
      rw [Matrix.mul_apply]; simp only [allOnesMatrix_apply, one_mul, hsum, hcol, Pi.smul_apply,
        smul_eq_mul, Matrix.of_apply]
      by_cases hj : j.val = 0
      · simp [show j = 0 from Fin.ext hj]
      · simp [hj, show j ≠ 0 from fun h ↦ hj (congrArg Fin.val h)]
    rw [Matrix.mul_assoc _ (allOnesMatrix n), hJU]; ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, gedmDiagProjVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [hj]

private lemma transpose_gedmOrthogonal_mul_allOnes_mul_diagonal_mul {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmOrthogonal L)ᵀ * allOnesMatrix n * Matrix.diagonal L.diag * gedmOrthogonal L =
      Matrix.of fun i j ↦ if i.val = 0 then gedmDiagProjVec L j else 0 := by
  have htr := congrArg Matrix.transpose (transpose_gedmOrthogonal_mul_diagonal_mul_allOnes_mul L)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_allOnesMatrix,
    Matrix.diagonal_transpose, Matrix.mul_assoc] at htr
  ext i j; simpa [Matrix.mul_assoc] using congrFun₂ htr i j

/-- Equation `(pdp)`: orthogonal congruence of `gedm a b L` by `gedmOrthogonal L`. -/
theorem gedmOrthogonal_conj_gedm_apply {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (a b : ℝ) (i j : Fin n) :
    ((gedmOrthogonal L)ᵀ * gedm a b L * gedmOrthogonal L) i j =
      (if j.val = 0 then a ^ 2 * gedmDiagProjVec L i else 0) +
      (if i.val = 0 then b ^ 2 * gedmDiagProjVec L j else 0) -
      (if i = j then 2 * a * b * gedmLaplacianEigenvalues L i else 0) := by
  have h1 := transpose_gedmOrthogonal_mul_diagonal_mul_allOnes_mul L
  have h2 := transpose_gedmOrthogonal_mul_allOnes_mul_diagonal_mul L
  have h3 := hL.transpose_gedmOrthogonal_mul_mul
  rw [gedm_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [← Matrix.mul_assoc] at h1 h2 h3 ⊢; rw [h1, h2, h3]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.diagonal_apply]
  split_ifs <;> ring

/-- Diagonal scaling matrix `W = Diag(b / a, 1, …, 1)`. -/
noncomputable def gedmScale {n : ℕ} (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val = 0 then b / a else 1

/-- Bundled unit `gedmScale a b` when `a ≠ 0` and `b ≠ 0`. -/
noncomputable def gedmScaleUnits {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ where
  val := gedmScale a b
  inv := gedmScale b a
  val_inv := by
    ext i j; simp only [gedmScale, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]; split_ifs with hij hi0 <;> simp_all [mul_comm]
  inv_val := by
    ext i j; simp only [gedmScale, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]; split_ifs with hij hi0 <;> simp_all

@[simp] theorem coe_gedmScaleUnits {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (gedmScaleUnits (n := n) ha hb : Matrix (Fin n) (Fin n) ℝ) = gedmScale a b := by rfl

theorem coe_gedmScaleUnits_inv {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (gedmScaleUnits (n := n) ha hb : Matrix (Fin n) (Fin n) ℝ)⁻¹ = gedmScale b a := by
  rw [← Matrix.coe_units_inv, gedmScaleUnits]; rfl

/-- Explicit symmetric matrix `F = W⁻¹ Uᵀ D U W` from equation `(m4)`. -/
noncomputable def gedmSymmModel {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then (a ^ 2 + b ^ 2) * L.trace
    else if i.val = 0 then a * b * gedmDiagProjVec L j
    else if j.val = 0 then a * b * gedmDiagProjVec L i
    else if i = j then -(2 * a * b) * gedmLaplacianEigenvalues L i
    else 0

@[simp, grind =] theorem gedmSymmModel_apply {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    gedmSymmModel a b L i j =
      if i.val = 0 ∧ j.val = 0 then (a ^ 2 + b ^ 2) * L.trace
      else if i.val = 0 then a * b * gedmDiagProjVec L j
      else if j.val = 0 then a * b * gedmDiagProjVec L i
      else if i = j then -(2 * a * b) * gedmLaplacianEigenvalues L i
      else 0 := by rfl

/-- `gedmSymmModel a b L` is always symmetric. -/
theorem isSymm_gedmSymmModel {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmSymmModel a b L).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gedmSymmModel_apply]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hij : i = j
  · subst hij; simp [hi]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · subst hij; simp [hi]
  · have hji : j ≠ i := Ne.symm hij; simp [hi, hj, hij, hji]

/-- Combined similarity unit `U * W` taking `gedm a b L` to `gedmSymmModel a b L`. -/
noncomputable def gedmSimUnits {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Matrix (Fin n) (Fin n) ℝ) : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  gedmOrthogonalUnits L * gedmScaleUnits ha hb

@[simp] theorem coe_gedmSimUnits {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) = gedmOrthogonal L * gedmScale a b := by
  rfl

theorem coe_gedmSimUnits_inv {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ =
      gedmScale b a * (gedmOrthogonal L)ᵀ := by
  rw [← Matrix.coe_units_inv, gedmSimUnits, mul_inv_rev, Units.val_mul, Matrix.coe_units_inv,
    Matrix.coe_units_inv, coe_gedmScaleUnits_inv, coe_gedmOrthogonalUnits_inv]

/-- Equation `(m4)`: conjugating `gedm a b L` by `gedmSimUnits ha hb L` equals
`gedmSymmModel a b L`. -/
theorem gedmSimUnits_conj_gedm {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ * gedm a b L *
      (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) = gedmSymmModel a b L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have _ : NeZero n := ⟨hn.ne'⟩
    rw [coe_gedmSimUnits_inv, coe_gedmSimUnits]
    have hassoc : gedmScale b a * (gedmOrthogonal L)ᵀ * gedm a b L *
          (gedmOrthogonal L * gedmScale a b) =
        gedmScale b a * ((gedmOrthogonal L)ᵀ * gedm a b L * gedmOrthogonal L) * gedmScale a b := by
      simp [Matrix.mul_assoc]
    rw [hassoc]; ext i j
    simp only [gedmScale, Matrix.diagonal_mul, Matrix.mul_diagonal,
      gedmOrthogonal_conj_gedm_apply hL, gedmSymmModel_apply]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp only [and_self, ↓reduceIte, show i = 0 from Fin.ext hi,
        show j = 0 from Fin.ext hj, gedmDiagProjVec_apply_zero, gedmLaplacianEigenvalues_zero,
        Fin.val_zero]
      field_simp; ring
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hi, hj, hij, ↓reduceIte, and_false]; field_simp; ring
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hi, hj, hij, ↓reduceIte, false_and]; field_simp; ring
    · simp only [hi, hj, ↓reduceIte, and_false]
      by_cases hij : i = j <;> simp [hij]

/-- Every `gedm a b L` with `a ≠ 0`, `b ≠ 0`, and `IsGenLaplacian L` has real spectrum. -/
theorem gedm_hasRealSpectrum {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    HasRealSpectrum (gedm a b L) := by
  rw [← hasRealSpectrum_conj_units (gedm a b L) (gedmSimUnits ha hb L),
    gedmSimUnits_conj_gedm ha hb hL]
  exact IsSymm.hasRealSpectrum (isSymm_gedmSymmModel a b L)

/-- Every `gedm a b L` with `a ≠ 0`, `b ≠ 0`, and `IsGenLaplacian L` is diagonalizable over `ℝ`. -/
theorem gedm_isDiagonalizable {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedm a b L).IsDiagonalizable := by
  let F := gedmSymmModel a b L
  have hF : F.IsHermitian := F.isHermitian_iff_isSymm.mpr (isSymm_gedmSymmModel a b L)
  let U : Matrix (Fin n) (Fin n) ℝ := hF.eigenvectorUnitary
  let Q : GL (Fin n) ℝ := ⟨U, star U, by simp [U], by simp [U]⟩
  have hQ_diag : ((Q⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * F *
      (Q : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal hF.eigenvalues := by
    have hsp : F = U * Matrix.diagonal hF.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hF.spectral_theorem
    change star U * F * U = Matrix.diagonal hF.eigenvalues
    conv_lhs => rw [hsp]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show star U * U = (1 : Matrix (Fin n) (Fin n) ℝ) by simp [U], Matrix.one_mul,
      Matrix.mul_assoc, show star U * U = (1 : Matrix (Fin n) (Fin n) ℝ) by simp [U],
      Matrix.mul_one]
  rw [← Matrix.isDiagonalizable_conj_iff (gedmSimUnits ha hb L), gedmSimUnits_conj_gedm ha hb hL]
  exact ⟨Q, hF.eigenvalues, hQ_diag⟩

/-- Every GEDM is similar to a real symmetric matrix. -/
theorem IsGEDM.exists_isSymm_conj {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (F : Matrix (Fin n) (Fin n) ℝ),
      F.IsSymm ∧ ((P : Matrix (Fin n) (Fin n) ℝ)⁻¹ * D * (P : Matrix (Fin n) (Fin n) ℝ)) = F := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  exact ⟨gedmSimUnits ha.ne' hb.ne' L, gedmSymmModel a b L, isSymm_gedmSymmModel a b L,
    gedmSimUnits_conj_gedm ha.ne' hb.ne' hL⟩

/-- Every GEDM has real spectrum. -/
theorem IsGEDM.hasRealSpectrum {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    HasRealSpectrum D := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  exact gedm_hasRealSpectrum ha.ne' hb.ne' hL

/-- Every GEDM is diagonalizable over `ℝ`. -/
theorem IsGEDM.isDiagonalizable {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    D.IsDiagonalizable := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  exact gedm_isDiagonalizable ha.ne' hb.ne' hL

private lemma codim_ker_eval {ι : Type*} [Fintype ι] (i₀ : ι) :
    Fintype.card ι ≤ Module.finrank ℝ (LinearMap.ker (LinearMap.proj (R := ℝ)
      (φ := fun _ : ι ↦ ℝ) i₀)) + 1 := by
  classical
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i₀)
  have hsurj : Function.Surjective (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i₀) :=
    fun r ↦ ⟨Pi.single i₀ r, by simp⟩
  have hrange : Module.finrank ℝ (LinearMap.range
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i₀)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  rw [Module.finrank_pi ℝ, hrange, add_comm] at hrk; omega

private lemma dotProduct_gedmSymmModel_mulVec_of_zero {n : ℕ} [NeZero n] {a b : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hx0 : x 0 = 0) :
    x ⬝ᵥ (gedmSymmModel a b L *ᵥ x) =
      -(2 * a * b) * ∑ i : Fin n, gedmLaplacianEigenvalues L i * x i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, gedmSymmModel_apply]
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n,
        (if i.val = 0 ∧ j.val = 0 then (a ^ 2 + b ^ 2) * L.trace
         else if i.val = 0 then a * b * gedmDiagProjVec L j
         else if j.val = 0 then a * b * gedmDiagProjVec L i
         else if i = j then -(2 * a * b) * gedmLaplacianEigenvalues L i else 0) * x j) =
      if i.val = 0 then ∑ j : Fin n, a * b * gedmDiagProjVec L j * x j
      else -(2 * a * b) * gedmLaplacianEigenvalues L i * x i := fun i ↦ by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj
        rw [hj0, hx0]; simp
      · simp [hj]
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        by_cases hj : j.val = 0
        · have hj0 : j = 0 := Fin.ext hj
          rw [hj0, hx0]; simp [hi]
        · simp [hi, hj, hji.symm]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
  simp_rw [hrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    rw [hi0, hx0]; simp [gedmLaplacianEigenvalues_zero]
  · simp only [hi, ↓reduceIte]; ring

private lemma dotProduct_gedmSymmModel_single_zero {n : ℕ} [NeZero n] {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {L : Matrix (Fin n) (Fin n) ℝ} (htr : 0 < L.trace) :
    0 < (Pi.single (0 : Fin n) 1) ⬝ᵥ (gedmSymmModel a b L *ᵥ Pi.single 0 1) := by
  have hv : gedmSymmModel a b L *ᵥ Pi.single 0 (1 : ℝ) = fun i ↦ gedmSymmModel a b L i 0 := by
    ext i; simp
  rw [hv, dotProduct, Finset.sum_eq_single (0 : Fin n)]
  · simp only [Pi.single_eq_same, one_mul, gedmSymmModel_apply, Fin.val_zero, and_self, ↓reduceIte]
    exact mul_pos (by positivity) htr
  · intro i _ hi0; simp [hi0]
  · intro hmem; exact absurd (Finset.mem_univ (0 : Fin n)) hmem

private lemma gedmSymmModel_posEigenvalueCount_eq_one {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hL0 : L ≠ 0) :
    posEigenvalueCount (gedmSymmModel a b L) = 1 := by
  have htr : 0 < L.trace := hL.trace_pos_iff_ne_zero.mpr hL0
  have _ : NeZero n := ⟨fun hn0 ↦ hL0 (by subst hn0; ext i; exact i.elim0)⟩
  let H := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) 0)
  have hnonpos : ∀ x ∈ H, x ⬝ᵥ (gedmSymmModel a b L *ᵥ x) ≤ 0 := fun x hx ↦ by
    rw [dotProduct_gedmSymmModel_mulVec_of_zero hx]
    have hs : 0 ≤ ∑ i : Fin n, gedmLaplacianEigenvalues L i * x i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL.gedmLaplacianEigenvalues_nonneg i) (sq_nonneg _)
    nlinarith [mul_pos (mul_pos zero_lt_two ha) hb]
  exact posEigenvalueCount_eq_one_of_nonpos_on_hyperplane (isSymm_gedmSymmModel a b L) H
    (codim_ker_eval 0) hnonpos ⟨Pi.single 0 1, dotProduct_gedmSymmModel_single_zero ha hb htr⟩

/-- **Theorem 2.1**: every nonzero generalized Euclidean distance matrix has exactly one positive
eigenvalue. -/
theorem IsGEDM.posEigenvalueCount_eq_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) : posEigenvalueCount D = 1 := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  have hL0 : L ≠ 0 := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0).2.1
  rw [← posEigenvalueCount_conj_units (gedm a b L) (gedmSimUnits ha.ne' hb.ne' L),
    gedmSimUnits_conj_gedm ha.ne' hb.ne' hL]
  exact gedmSymmModel_posEigenvalueCount_eq_one ha hb hL hL0

/-- Similarity unit `K * G = Diag(U * W, b / a)` on `Fin n ⊕ Unit` taking
`borderedMatrix (gedm a b L) (onesVec n)` to the symmetric bordered matrix
`borderedMatrix (gedmSymmModel a b L) (Real.sqrt n • Pi.single 0 1)`. -/
noncomputable def gedmBorderedUnits {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Matrix (Fin n) (Fin n) ℝ) : (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)ˣ where
  val := Matrix.fromBlocks (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) 0 0
    (Matrix.of fun _ _ : Unit ↦ b / a)
  inv := Matrix.fromBlocks (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ 0 0
    (Matrix.of fun _ _ : Unit ↦ a / b)
  val_inv := by
    rw [Matrix.fromBlocks_multiply]
    have h1 : (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) *
        (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ = 1 := by
      rw [← Matrix.coe_units_inv]; exact Units.mul_inv _
    have h2 : (Matrix.of fun _ _ : Unit ↦ b / a) * (Matrix.of fun _ _ : Unit ↦ a / b) = 1 := by
      ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]; field_simp
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
    rw [h1, h2]; exact Matrix.fromBlocks_one
  inv_val := by
    rw [Matrix.fromBlocks_multiply]
    have h1 : (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
        (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Matrix.coe_units_inv]; exact Units.inv_mul _
    have h2 : (Matrix.of fun _ _ : Unit ↦ a / b) * (Matrix.of fun _ _ : Unit ↦ b / a) = 1 := by
      ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply]; field_simp
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
    rw [h1, h2]; exact Matrix.fromBlocks_one

@[simp] theorem coe_gedmBorderedUnits {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmBorderedUnits ha hb L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) =
      Matrix.fromBlocks (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) 0 0
        (Matrix.of fun _ _ : Unit ↦ b / a) := by rfl

theorem coe_gedmBorderedUnits_inv {n : ℕ} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedmBorderedUnits ha hb L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)⁻¹ =
      Matrix.fromBlocks (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ 0 0
        (Matrix.of fun _ _ : Unit ↦ a / b) := by
  rw [← Matrix.coe_units_inv, gedmBorderedUnits]; rfl

/-- Bordered similarity identity: conjugating `borderedMatrix (gedm a b L) (onesVec n)` by
`gedmBorderedUnits ha hb L` yields the symmetric matrix
`borderedMatrix (gedmSymmModel a b L) (Real.sqrt n • Pi.single 0 1)`. -/
theorem gedmBorderedUnits_conj_borderedMatrix {n : ℕ} [NeZero n] {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    (gedmBorderedUnits ha hb L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)⁻¹ *
      borderedMatrix (gedm a b L) (onesVec n) *
      (gedmBorderedUnits ha hb L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) =
      borderedMatrix (gedmSymmModel a b L) (Real.sqrt n • Pi.single 0 1) := by
  have hbord : borderedMatrix (gedm a b L) (onesVec n) =
      Matrix.fromBlocks (gedm a b L) (Matrix.replicateCol Unit (onesVec n))
        (Matrix.replicateRow Unit (onesVec n)) 0 := by ext (i | ⟨⟩) (j | ⟨⟩) <;> simp
  rw [coe_gedmBorderedUnits_inv, coe_gedmBorderedUnits, hbord,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have h11 : ((gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ * gedm a b L) *
      (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) = gedmSymmModel a b L :=
    gedmSimUnits_conj_gedm ha hb hL
  have hUcol : (gedmOrthogonal L)ᵀ * Matrix.replicateCol Unit (onesVec n) =
      Matrix.replicateCol Unit (Real.sqrt n • Pi.single 0 1) := by
    ext i ⟨⟩; rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct] using congrFun (transpose_gedmOrthogonal_mulVec_onesVec L) i
  have hcol : ((gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ)⁻¹ *
      Matrix.replicateCol Unit (onesVec n)) * (Matrix.of fun _ _ : Unit ↦ b / a) =
      Matrix.replicateCol Unit (Real.sqrt n • Pi.single 0 1) := by
    rw [coe_gedmSimUnits_inv, Matrix.mul_assoc (gedmScale b a), hUcol]
    ext i ⟨⟩
    simp only [gedmScale, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.replicateCol_apply,
      Matrix.of_apply, Fintype.sum_unique, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    by_cases hi : i.val = 0
    · rw [show i = 0 from Fin.ext hi]; simp; field_simp
    · simp [hi, show i ≠ 0 from fun h ↦ hi (congrArg Fin.val h)]
  have hUrow : Matrix.replicateRow Unit (onesVec n) * gedmOrthogonal L =
      Matrix.replicateRow Unit (Real.sqrt n • Pi.single 0 1) := by
    ext ⟨⟩ j; rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using
      congrFun (transpose_gedmOrthogonal_mulVec_onesVec L) j
  have hrow : ((Matrix.of fun _ _ : Unit ↦ a / b) * Matrix.replicateRow Unit (onesVec n)) *
      (gedmSimUnits ha hb L : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.replicateRow Unit (Real.sqrt n • Pi.single 0 1) := by
    rw [coe_gedmSimUnits, Matrix.mul_assoc _ (Matrix.replicateRow Unit (onesVec n)),
      ← Matrix.mul_assoc (Matrix.replicateRow Unit (onesVec n)), hUrow]
    ext ⟨⟩ j
    simp only [gedmScale, Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.of_apply,
      Matrix.diagonal_apply, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hj : j.val = 0
    · rw [show j = 0 from Fin.ext hj]; simp; field_simp
    · simp [hj, show j ≠ 0 from fun h ↦ hj (congrArg Fin.val h)]
  rw [show borderedMatrix (gedmSymmModel a b L) (Real.sqrt n • Pi.single 0 1) =
    Matrix.fromBlocks (gedmSymmModel a b L) (Matrix.replicateCol Unit (Real.sqrt n • Pi.single 0 1))
      (Matrix.replicateRow Unit (Real.sqrt n • Pi.single 0 1)) 0 by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp]
  congr 1
  · rw [Matrix.zero_mul, add_zero, Matrix.mul_zero, add_zero]; exact h11
  · rw [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero]; exact hcol
  · rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]; exact hrow
  · ext ⟨⟩ ⟨⟩; simp

/-- **Corollary 2.2 (part 1)**: the bordered matrix `borderedMatrix D (onesVec n)` of any GEDM
has real spectrum. -/
theorem IsGEDM.hasRealSpectrum_borderedMatrix {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) : HasRealSpectrum (borderedMatrix D (onesVec n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsymm : (borderedMatrix D (onesVec 0)).IsSymm := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> [exact i.elim0; exact i.elim0; exact j.elim0; rfl]
    exact IsSymm.hasRealSpectrum hsymm
  · have _ : NeZero n := ⟨hn.ne'⟩
    obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
    rw [← hasRealSpectrum_conj_units _ (gedmBorderedUnits ha.ne' hb.ne' L),
      gedmBorderedUnits_conj_borderedMatrix ha.ne' hb.ne' hL]
    exact IsSymm.hasRealSpectrum ((isSymm_borderedMatrix_iff _ _).mpr (isSymm_gedmSymmModel a b L))

/-- **Corollary 2.2 (part 2)**: for any nonzero GEDM `D`, `borderedMatrix D (onesVec n)` has
exactly one positive eigenvalue. -/
theorem IsGEDM.posEigenvalueCount_borderedMatrix_eq_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) :
    posEigenvalueCount (borderedMatrix D (onesVec n)) = 1 := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := (isGEDM_def D).mp hD
  obtain ⟨hn2, _, htr⟩ := two_le_and_trace_pos_of_gedm_ne_zero ha hb hL hD0
  have _ : NeZero n := ⟨by omega⟩
  rw [← posEigenvalueCount_conj_units _ (gedmBorderedUnits ha.ne' hb.ne' L),
    gedmBorderedUnits_conj_borderedMatrix ha.ne' hb.ne' hL]
  let F := gedmSymmModel a b L
  let p : Fin n → ℝ := Real.sqrt n • Pi.single 0 1
  let M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := borderedMatrix F p
  have hM : M.IsSymm := (isSymm_borderedMatrix_iff F p).mpr (isSymm_gedmSymmModel a b L)
  let H := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Unit ↦ ℝ) (Sum.inl 0))
  have hnonpos : ∀ w ∈ H, w ⬝ᵥ (M *ᵥ w) ≤ 0 := fun w hw ↦ by
    have hw0 : w (Sum.inl 0) = 0 := hw
    have hw_elim : w = Sum.elim (w ∘ Sum.inl) (fun _ ↦ w (Sum.inr ())) := by
      ext (i | ⟨⟩) <;> rfl
    rw [hw_elim, show M = borderedMatrix F p from rfl, dotProduct_borderedMatrix_mulVec]
    have hp0 : p ⬝ᵥ (w ∘ Sum.inl) = 0 := by
      rw [dotProduct, Finset.sum_eq_single (0 : Fin n)]
      · simp [p, hw0]
      · intro i _ hi0; simp [p, hi0]
      · intro hmem; exact absurd (Finset.mem_univ (0 : Fin n)) hmem
    rw [hp0, mul_zero, add_zero, dotProduct_gedmSymmModel_mulVec_of_zero hw0]
    have hs : 0 ≤ ∑ i : Fin n, gedmLaplacianEigenvalues L i * (w ∘ Sum.inl) i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL.gedmLaplacianEigenvalues_nonneg i) (sq_nonneg _)
    nlinarith [mul_pos (mul_pos zero_lt_two ha) hb]
  have hu : ∃ u : Fin n ⊕ Unit → ℝ, 0 < u ⬝ᵥ (M *ᵥ u) := by
    refine ⟨Sum.elim (Pi.single 0 1) 0, ?_⟩
    rw [show M = borderedMatrix F p from rfl,
      show Sum.elim (Pi.single (0 : Fin n) (1 : ℝ)) (0 : Unit → ℝ) =
        (Pi.single 0 1 ⊕ᵥ fun _ ↦ 0) from rfl, dotProduct_borderedMatrix_mulVec]
    simpa [F] using dotProduct_gedmSymmModel_single_zero ha hb htr
  exact posEigenvalueCount_eq_one_of_nonpos_on_hyperplane hM H (codim_ker_eval (Sum.inl 0))
    hnonpos hu

end SpectralModel

/-! ### 2. Sign pattern of `(ρ(D) I - D)^r` and Example 2.4 -/

section ShiftedFractionalPower

private lemma ofReal_mem_spectrum_of_isRoot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {μ : ℝ}
    (hμ : A.charpoly.IsRoot μ) : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have hsc : (μ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) (μ : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
  rw [hsc, hmap, ← Matrix.eval_charpoly, Matrix.charpoly_map A (algebraMap ℝ ℂ),
    Polynomial.eval_map, show (μ : ℂ) = algebraMap ℝ ℂ μ from rfl,
    Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hμ, map_zero]

private lemma exists_root_of_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) {z : ℂ} (hz : z ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ∃ μ : ℝ, μ ∈ A.charpoly.roots ∧ z = μ := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hz
  have hsc : z • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) z := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
  rw [hsc, hmap, ← Matrix.eval_charpoly, Matrix.charpoly_map A (algebraMap ℝ ℂ)] at hz
  have hprod : A.charpoly = (A.charpoly.roots.map (X - C ·)).prod :=
    ((hasRealSpectrum_def A).mp hA).eq_prod_roots_of_monic A.charpoly_monic
  rw [hprod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.prod_eq_zero_iff] at hz
  simp only [Multiset.mem_map] at hz
  rcases hz with ⟨q, ⟨p, ⟨μ, hμ, rfl⟩, rfl⟩, hzero⟩
  refine ⟨μ, hμ, ?_⟩
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
  exact hzero

private lemma abs_root_le_perronRoot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (hμ : μ ∈ A.charpoly.roots) : |μ| ≤ Matrix.perronRoot A := by
  have hmem : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    ofReal_mem_spectrum_of_isRoot A (Polynomial.isRoot_of_mem_roots hμ)
  have hle : (‖(μ : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]; exact le_iSup₂_of_le (μ : ℂ) hmem le_rfl
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hle

/-- For an entrywise nonnegative real matrix `A` on `Fin n` (`n ≠ 0`) with real spectrum,
`Matrix.perronRoot A` equals `sortedEigenvalues A 0`. -/
theorem HasRealSpectrum.perronRoot_eq_sortedEigenvalues_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hnn : A.IsEntrywiseNonneg) (hA : HasRealSpectrum A) :
    Matrix.perronRoot A = sortedEigenvalues A 0 := by
  obtain ⟨r, hr0, hspec, v, _, hvne, hAv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hnn.apply i j)
  have hρ_eq_r : Matrix.perronRoot A = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hr_root : r ∈ A.charpoly.roots := by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot.def]
    by_contra hne
    have hsc : r • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.scalar (Fin n) r := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hdet : (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det ≠ 0 := by
      rw [hsc, ← Matrix.eval_charpoly]; exact hne
    have hv0 : (r • (1 : Matrix (Fin n) (Fin n) ℝ) - A) *ᵥ v = 0 := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv]
    exact hvne (Matrix.eq_zero_of_mulVec_eq_zero hdet hv0)
  have h0_root : sortedEigenvalues A 0 ∈ A.charpoly.roots := by
    rw [← multiset_map_sortedEigenvalues_eq_roots hA]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin n))
  have hr_le : r ≤ sortedEigenvalues A 0 := by
    rw [← multiset_map_sortedEigenvalues_eq_roots hA] at hr_root
    rcases Multiset.mem_map.mp hr_root with ⟨i, _, hi⟩
    rw [← hi]; exact sortedEigenvalues_antitone hA (Fin.zero_le i)
  have h0_le : sortedEigenvalues A 0 ≤ r := by
    rw [← hρ_eq_r]; exact (le_abs_self _).trans (abs_root_le_perronRoot h0_root)
  exact hρ_eq_r.trans (le_antisymm hr_le h0_le)

/-- Every characteristic root of a matrix `D` satisfies `|μ| ≤ Matrix.perronRoot D`. -/
theorem IsGEDM.abs_charpoly_root_le_perronRoot {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (_ : IsGEDM D) {μ : ℝ} (hμ : μ ∈ D.charpoly.roots) : |μ| ≤ Matrix.perronRoot D :=
  abs_root_le_perronRoot hμ

/-- Every nonzero GEDM `D` has strictly positive Perron root `0 < Matrix.perronRoot D`. -/
theorem IsGEDM.perronRoot_pos {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D)
    (hD0 : D ≠ 0) : 0 < Matrix.perronRoot D := by
  obtain ⟨a, ha, b, hb, L, hL, hEq⟩ := (isGEDM_def D).mp hD
  have hn2 : 2 ≤ n := (two_le_and_trace_pos_of_gedm_ne_zero ha hb hL (hEq ▸ hD0)).1
  have _ : NeZero n := ⟨by omega⟩
  rw [hD.hasRealSpectrum.perronRoot_eq_sortedEigenvalues_zero hD.isEntrywiseNonneg]
  have hpos := hD.posEigenvalueCount_eq_one hD0
  rw [posEigenvalueCount_eq_card_sortedEigenvalues_pos hD.hasRealSpectrum] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < #{j : Fin n | 0 < sortedEigenvalues D j})
  rw [Finset.mem_filter] at hi
  exact lt_of_lt_of_le hi.2 (sortedEigenvalues_antitone hD.hasRealSpectrum (Fin.zero_le i))

/-- Matrix power `A * diagonal (fun i ↦ (ρ - δ i) ^ r) * A⁻¹` associated to a diagonalization
`A⁻¹ * D * A = diagonal δ`. -/
noncomputable def gedmShiftedRpow {n : ℕ} (u : GL (Fin n) ℝ) (δ : Fin n → ℝ) (ρ r : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (u : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ (ρ - δ i) ^ r) *
    ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)

@[simp, grind =] theorem gedmShiftedRpow_apply {n : ℕ} (u : GL (Fin n) ℝ) (δ : Fin n → ℝ)
    (ρ r : ℝ) (i j : Fin n) :
    gedmShiftedRpow u δ ρ r i j =
      ∑ k : Fin n, (u : Matrix (Fin n) (Fin n) ℝ) i k * (ρ - δ k) ^ r *
        ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) k j := by
  rw [gedmShiftedRpow, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]

private lemma aeval_eq_conj_diagonal {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {u : GL (Fin n) ℝ}
    {δ : Fin n → ℝ} (hu : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ) (p : ℝ[X]) :
    Polynomial.aeval D p = (u : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i ↦ p.eval (δ i)) *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  let φ : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun M ↦ ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * M *
        (u : Matrix (Fin n) (Fin n) ℝ)
      map_one' := by simp
      map_mul' := fun M N ↦ by
        calc ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (M * N) *
              (u : Matrix (Fin n) (Fin n) ℝ)
            = ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * M *
                ((u : Matrix (Fin n) (Fin n) ℝ) *
                  ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) * N *
                (u : Matrix (Fin n) (Fin n) ℝ) := by simp [Matrix.mul_assoc]
          _ = _ := by simp [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun M N ↦ by simp [mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one,
          Units.inv_mul] }
  have hφ : φ (Polynomial.aeval D p) = Matrix.diagonal (fun i ↦ p.eval (δ i)) := by
    rw [← Polynomial.aeval_algHom_apply φ D p, show φ D = Matrix.diagonal δ from hu]
    induction p using Polynomial.induction_on with
    | C a => ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add, hp₁, hp₂]; ext i j; by_cases hij : i = j <;> simp [hij]
    | monomial k a ih =>
      rw [show C a * X ^ (k + 1) = (C a * X ^ k) * X by ring, map_mul, aeval_X, ih,
        Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, eval_mul]
  have hmul := congrArg (fun M ↦ (u : Matrix (Fin n) (Fin n) ℝ) * M *
    ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) hφ
  dsimp [φ] at hmul
  rw [← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) ℝ),
    ← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) ℝ), Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc (Polynomial.aeval D p), Units.mul_inv, Matrix.mul_one] at hmul
  exact hmul

private lemma diag_mem_roots_charpoly {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {u : GL (Fin n) ℝ}
    {δ : Fin n → ℝ} (hu : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ) (i : Fin n) :
    δ i ∈ D.charpoly.roots := by
  have hcp : (Matrix.diagonal δ).charpoly = D.charpoly := by
    rw [← hu, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  rw [← hcp, Matrix.charpoly_diagonal]
  have hmap : (∏ a : Fin n, (X - C (δ a))).roots =
      (Multiset.map (fun x ↦ X - C x) (Multiset.map δ Finset.univ.val)).prod.roots := by
    rw [Multiset.map_map]; rfl
  rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

/-- Independence of `gedmShiftedRpow` from the choice of diagonalizing basis `(u, δ)`. -/
theorem gedmShiftedRpow_eq_of_conj {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {u₁ u₂ : GL (Fin n) ℝ} {δ₁ δ₂ : Fin n → ℝ}
    (hu₁ : ((u₁⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u₁ : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ₁)
    (hu₂ : ((u₂⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u₂ : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ₂) (ρ r : ℝ) :
    gedmShiftedRpow u₁ δ₁ ρ r = gedmShiftedRpow u₂ δ₂ ρ r := by
  classical
  let s : Finset ℝ := D.charpoly.roots.toFinset
  let p : ℝ[X] := Lagrange.interpolate s id (fun x ↦ (ρ - x) ^ r)
  have hp : ∀ x ∈ s, p.eval x = (ρ - x) ^ r := fun x hx ↦
    Lagrange.eval_interpolate_at_node (r := fun y ↦ (ρ - y) ^ r) (Set.injOn_id _) hx
  have h1 : Polynomial.aeval D p = gedmShiftedRpow u₁ δ₁ ρ r := by
    rw [aeval_eq_conj_diagonal hu₁ p, gedmShiftedRpow]; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [hp (δ₁ i) (Multiset.mem_toFinset.mpr (diag_mem_roots_charpoly hu₁ i))]
    · simp [hij]
  have h2 : Polynomial.aeval D p = gedmShiftedRpow u₂ δ₂ ρ r := by
    rw [aeval_eq_conj_diagonal hu₂ p, gedmShiftedRpow]; congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [hp (δ₂ i) (Multiset.mem_toFinset.mpr (diag_mem_roots_charpoly hu₂ i))]
    · simp [hij]
  exact h1.symm.trans h2

/-- At exponent `r = 1`, `gedmShiftedRpow u δ ρ 1` recovers `ρ • 1 - D`. -/
theorem gedmShiftedRpow_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {u : GL (Fin n) ℝ}
    {δ : Fin n → ℝ} (hu : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ) (ρ : ℝ) :
    gedmShiftedRpow u δ ρ 1 = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - D := by
  have hD : D = (u : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal δ *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    calc D = (u : Matrix (Fin n) (Fin n) ℝ) * (((u⁻¹ : GL (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) * D * (u : Matrix (Fin n) (Fin n) ℝ)) *
          ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
          simp [Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) ℝ)]
      _ = _ := by rw [hu]
  rw [gedmShiftedRpow]
  have hdiag : Matrix.diagonal (fun i ↦ (ρ - δ i) ^ (1 : ℝ)) =
      ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal δ := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Units.mul_inv, hD]

/-- Canonical fractional power `(perronRoot D • 1 - D) ^ r` for any diagonalizable matrix `D`
(and `0` if `D` is not diagonalizable). -/
noncomputable def shiftedRpow {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if h : D.IsDiagonalizable then
    gedmShiftedRpow h.choose h.choose_spec.choose (Matrix.perronRoot D) r
  else 0

/-- Evaluation of `shiftedRpow D r` against any diagonalization `u⁻¹ * D * u = diagonal δ`. -/
theorem shiftedRpow_eq_gedmShiftedRpow {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {u : GL (Fin n) ℝ}
    {δ : Fin n → ℝ} (hu : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ) (r : ℝ) :
    shiftedRpow D r = gedmShiftedRpow u δ (Matrix.perronRoot D) r := by
  classical
  have hdiag : D.IsDiagonalizable := ⟨u, δ, hu⟩
  rw [shiftedRpow]; split_ifs
  exact gedmShiftedRpow_eq_of_conj hdiag.choose_spec.choose_spec hu (Matrix.perronRoot D) r

/-- At exponent `r = 1`, `shiftedRpow D 1` equals `perronRoot D • 1 - D` for diagonalizable
`D`. -/
@[simp] theorem shiftedRpow_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsDiagonalizable) :
    shiftedRpow D 1 = Matrix.perronRoot D • (1 : Matrix (Fin n) (Fin n) ℝ) - D := by
  obtain ⟨u, δ, hu⟩ := hD
  rw [shiftedRpow_eq_gedmShiftedRpow hu, gedmShiftedRpow_one hu]

/-- For every entrywise nonnegative matrix `D`, `S := perronRoot D • 1 - D` is an M-matrix. -/
theorem IsEntrywiseNonneg.perronRoot_smul_one_sub_isMMatrix {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsEntrywiseNonneg) :
    (Matrix.perronRoot D • (1 : Matrix (Fin n) (Fin n) ℝ) - D).IsMMatrix :=
  ⟨Matrix.perronRoot D, D, Matrix.perronRoot_nonneg D, hD, le_rfl, rfl⟩

private noncomputable def binomCoeffNeg (r : ℝ) (k : ℕ) : ℝ := -Ring.choose r k * (-1 : ℝ) ^ k

private lemma binomCoeffNeg_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ k : ℕ, 0 < binomCoeffNeg r (k + 1) := by
  intro k; induction k with
  | zero => simp [binomCoeffNeg, hr0]
  | succ k ih =>
    have hrec : Ring.choose r (k + 2) =
        Ring.choose r (k + 1) * (r - ((k + 1 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, smul_eq_mul, smul_eq_mul,
        descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]
      have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]; push_cast; field_simp
    have hstep : binomCoeffNeg r (k + 2) =
        binomCoeffNeg r (k + 1) * (((k + 1 : ℕ) : ℝ) - r) / ((k + 2 : ℕ) : ℝ) := by
      simp only [binomCoeffNeg, hrec, pow_succ]; ring
    have hnum : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - r := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    rw [hstep]; positivity

private lemma hasSum_binomCoeffNeg_of_abs_lt_one {r u : ℝ} (hu : |u| < 1) :
    HasSum (fun k : ℕ ↦ binomCoeffNeg r (k + 1) * u ^ (k + 1)) (1 - (1 - u) ^ r) := by
  have hball : (-u) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; exact hu
  have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r)).hasSum hball
  have hterm : ∀ k : ℕ, binomialSeries ℝ r k (fun _ ↦ (-u)) =
      Ring.choose r k * (-1 : ℝ) ^ k * u ^ k := fun k ↦ by
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, neg_pow]
    ring
  simp_rw [hterm] at hs; rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one] at hs
  have hconv : (fun k : ℕ ↦ -(Ring.choose r (k + 1) * (-1 : ℝ) ^ (k + 1) * u ^ (k + 1))) =
      fun k : ℕ ↦ binomCoeffNeg r (k + 1) * u ^ (k + 1) := by
    ext k; simp [binomCoeffNeg]
  have hneg := hs.neg; rw [hconv] at hneg
  have hgoal : -((1 + (0 + -u)) ^ r - 1) = 1 - (1 - u) ^ r := by
    rw [zero_add, ← sub_eq_add_neg]; ring
  rwa [hgoal] at hneg

private lemma summable_binomCoeffNeg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ binomCoeffNeg r (k + 1)) := by
  refine summable_of_sum_range_le (fun k ↦ (binomCoeffNeg_pos hr0 hr1 k).le) (c := 1) fun N ↦ ?_
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ Finset.range N, binomCoeffNeg r (k + 1) * t ^ (k + 1)) ≤ 1 := fun t ht ↦ by
    have hsum := hasSum_binomCoeffNeg_of_abs_lt_one (r := r) (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hle := sum_le_hasSum (Finset.range N) (fun k _ ↦
      mul_nonneg (binomCoeffNeg_pos hr0 hr1 k).le (pow_nonneg ht.1.le _)) hsum
    linarith [Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) r]
  have hcont : Continuous fun t : ℝ ↦
      ∑ k ∈ Finset.range N, binomCoeffNeg r (k + 1) * t ^ (k + 1) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow (k + 1))
  have hlim := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      (∑ k ∈ Finset.range N, binomCoeffNeg r (k + 1) * t ^ (k + 1)) ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht; exact hbound t ht
  simpa using le_of_tendsto hlim hev

private lemma summable_binomCoeffNeg_mul_pow {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu : |u| ≤ 1) : Summable (fun k : ℕ ↦ binomCoeffNeg r (k + 1) * u ^ (k + 1)) := by
  refine (summable_binomCoeffNeg hr0 hr1).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (binomCoeffNeg_pos hr0 hr1 k), abs_pow]
  exact mul_le_of_le_one_right (binomCoeffNeg_pos hr0 hr1 k).le (pow_le_one₀ (abs_nonneg u) hu)

private lemma tsum_binomCoeffNeg_mul_pow {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : |u| ≤ 1) :
    (1 - u) ^ r = 1 - ∑' k : ℕ, binomCoeffNeg r (k + 1) * u ^ (k + 1) := by
  let g : ℝ → ℝ := fun t ↦ 1 - ∑' k : ℕ, binomCoeffNeg r (k + 1) * t ^ (k + 1)
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) := by
    refine continuousOn_const.sub (continuousOn_tsum (u := fun k ↦ binomCoeffNeg r (k + 1))
      (fun k ↦ (continuous_const.mul (continuous_pow (k + 1))).continuousOn)
      (summable_binomCoeffNeg hr0 hr1) fun k t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (binomCoeffNeg_pos hr0 hr1 k), abs_pow]
    exact mul_le_of_le_one_right (binomCoeffNeg_pos hr0 hr1 k).le
      (pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht))
  have hf_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ r) (Set.Icc (-1) 1) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hr0.le).continuousOn
  have heqOn : Set.EqOn (fun t : ℝ ↦ (1 - t) ^ r) g (Set.Ioo (-1) 1) := fun t ht ↦ by
    have hts := (hasSum_binomCoeffNeg_of_abs_lt_one (r := r) (abs_lt.mpr ht)).tsum_eq
    change (1 - t) ^ r = 1 - ∑' k : ℕ, binomCoeffNeg r (k + 1) * t ^ (k + 1); linarith
  exact (heqOn.of_subset_closure hf_cont hg_cont Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])) (abs_le.mp hu)

private lemma tsum_binom_scaled {ρ δ r c : ℝ} (hρ : 0 < ρ) (hδ : |δ| ≤ ρ) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∑' k : ℕ, c * (ρ ^ r * binomCoeffNeg r (k + 1) * (δ / ρ) ^ (k + 1)) =
      c * (ρ ^ r - (ρ - δ) ^ r) := by
  have hle1 : |δ / ρ| ≤ 1 := by rw [abs_div, abs_of_pos hρ]; exact (div_le_one hρ).mpr hδ
  have hs : Summable fun k : ℕ ↦ binomCoeffNeg r (k + 1) * (δ / ρ) ^ (k + 1) :=
    summable_binomCoeffNeg_mul_pow hr0 hr1 hle1
  have hts : ∑' k : ℕ, binomCoeffNeg r (k + 1) * (δ / ρ) ^ (k + 1) =
      1 - (1 - δ / ρ) ^ r := by linarith [tsum_binomCoeffNeg_mul_pow hr0 hr1 hle1]
  have hpow : ρ ^ r * (1 - δ / ρ) ^ r = (ρ - δ) ^ r := by
    rw [← Real.mul_rpow hρ.le (sub_nonneg.mpr ((div_le_one hρ).mpr (le_of_abs_le hδ)))]
    congr 1; field_simp
  have hconv : (fun k : ℕ ↦ c * (ρ ^ r * binomCoeffNeg r (k + 1) * (δ / ρ) ^ (k + 1))) =
      fun k : ℕ ↦ (c * ρ ^ r) * (binomCoeffNeg r (k + 1) * (δ / ρ) ^ (k + 1)) := by
    ext k; ring
  rw [hconv, tsum_mul_left, hts]
  calc (c * ρ ^ r) * (1 - (1 - δ / ρ) ^ r) = c * (ρ ^ r - ρ ^ r * (1 - δ / ρ) ^ r) := by ring
    _ = c * (ρ ^ r - (ρ - δ) ^ r) := by rw [hpow]

private lemma isMMatrix_gedmShiftedRpow_of_pos_perronRoot {n : ℕ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hDnn : D.IsEntrywiseNonneg)
    {u : GL (Fin n) ℝ} {δ : Fin n → ℝ}
    (hu : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ)
    (hρ : 0 < Matrix.perronRoot D) (hδ : ∀ i, |δ i| ≤ Matrix.perronRoot D)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (gedmShiftedRpow u δ (Matrix.perronRoot D) r).IsMMatrix := by
  set ρ : ℝ := Matrix.perronRoot D
  let M : Matrix (Fin n) (Fin n) ℝ := ρ⁻¹ • D
  have hMnn : M.IsEntrywiseNonneg := hDnn.smul (inv_pos.mpr hρ).le
  have hM_diag : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * M *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ δ i / ρ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hu]
    ext i j; by_cases hij : i = j <;> simp [hij, div_eq_inv_mul]
  have hM_pow : ∀ k : ℕ, M ^ k = (u : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i ↦ (δ i / ρ) ^ k) *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := fun k ↦ by
    simpa [Polynomial.eval_pow, Polynomial.eval_X] using aeval_eq_conj_diagonal hM_diag (X ^ k)
  have hMnn_pow : ∀ k : ℕ, (M ^ k).IsEntrywiseNonneg := fun k ↦ by
    induction k with
    | zero => simpa using Matrix.isEntrywiseNonneg_one
    | succ k ih => rw [pow_succ]; exact ih.mul hMnn
  let term : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    (ρ ^ r * binomCoeffNeg r (k + 1)) • M ^ (k + 1)
  let N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∑' k : ℕ, term k i j
  have hN_nonneg : N.IsEntrywiseNonneg := by
    rw [Matrix.isEntrywiseNonneg_iff]; intro i j
    exact tsum_nonneg fun k ↦ mul_nonneg
      (mul_nonneg (Real.rpow_pos_of_pos hρ r).le (binomCoeffNeg_pos hr0 hr1 k).le)
      ((hMnn_pow (k + 1)).apply i j)
  have hN_eq : N = (u : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun l ↦ ρ ^ r - (ρ - δ l) ^ r) *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; simp only [N, Matrix.of_apply]
    let c : Fin n → ℝ := fun l ↦ (u : Matrix (Fin n) (Fin n) ℝ) i l *
      ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) l j
    have hterm : ∀ k : ℕ, term k i j =
        ∑ l : Fin n, c l * (ρ ^ r * binomCoeffNeg r (k + 1) * (δ l / ρ) ^ (k + 1)) := fun k ↦ by
      simp only [term, Matrix.smul_apply, smul_eq_mul, hM_pow (k + 1)]
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_diagonal]; dsimp [c]; ring
    simp_rw [hterm]
    have hs : ∀ l ∈ (Finset.univ : Finset (Fin n)), Summable fun k : ℕ ↦
        c l * (ρ ^ r * binomCoeffNeg r (k + 1) * (δ l / ρ) ^ (k + 1)) := fun l _ ↦ by
      have hle1 : |δ l / ρ| ≤ 1 := by rw [abs_div, abs_of_pos hρ]; exact (div_le_one hρ).mpr (hδ l)
      have hconv : (fun k : ℕ ↦ c l * (ρ ^ r * binomCoeffNeg r (k + 1) * (δ l / ρ) ^ (k + 1))) =
          fun k : ℕ ↦ (c l * ρ ^ r) * (binomCoeffNeg r (k + 1) * (δ l / ρ) ^ (k + 1)) := by
        ext k; ring
      rw [hconv]; exact (summable_binomCoeffNeg_mul_pow hr0 hr1 hle1).mul_left (c l * ρ ^ r)
    rw [Summable.tsum_finsetSum hs, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tsum_binom_scaled hρ (hδ l) hr0 hr1, Matrix.mul_diagonal]; dsimp [c]; ring
  have hS_eq : gedmShiftedRpow u δ ρ r = ρ ^ r • (1 : Matrix (Fin n) (Fin n) ℝ) - N := by
    rw [gedmShiftedRpow, hN_eq]
    have h1 : ρ ^ r • (1 : Matrix (Fin n) (Fin n) ℝ) = (u : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun _ ↦ ρ ^ r) * ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      have hdiag1 : ρ ^ r • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ ρ ^ r) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Units.mul_inv]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hcp_N : N.charpoly = (Matrix.diagonal (fun l ↦ ρ ^ r - (ρ - δ l) ^ r)).charpoly := by
    rw [hN_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hperron_N : Matrix.perronRoot N ≤ ρ ^ r := by
    rw [Matrix.perronRoot_def]
    have hle : spectralRadius ℂ (N.map Complex.ofReal) ≤ ENNReal.ofReal (ρ ^ r) := by
      rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun z hz ↦ ?_
      have hN_spec : HasRealSpectrum N := by
        rw [hasRealSpectrum_def, hcp_N, Matrix.charpoly_diagonal]
        exact Polynomial.Splits.prod fun l _ ↦ Polynomial.Splits.X_sub_C _
      obtain ⟨μ, hμ, rfl⟩ := exists_root_of_mem_spectrum hN_spec hz
      rw [hcp_N, Matrix.charpoly_diagonal] at hμ
      have hmap : (∏ l : Fin n, (X - C (ρ ^ r - (ρ - δ l) ^ r))).roots =
          (Multiset.map (fun x ↦ X - C x) (Multiset.map (fun l ↦ ρ ^ r - (ρ - δ l) ^ r)
            Finset.univ.val)).prod.roots := by rw [Multiset.map_map]; rfl
      rw [hmap, Polynomial.roots_multiset_prod_X_sub_C] at hμ
      rcases Multiset.mem_map.mp hμ with ⟨l, _, rfl⟩
      have h0 : 0 ≤ ρ - δ l := sub_nonneg.mpr (le_of_abs_le (hδ l))
      have h2 : ρ - δ l ≤ 2 * ρ := by linarith [(abs_le.mp (hδ l)).1]
      have h2r : (2 : ℝ) ^ r ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr1.le
      have hle_2 : (ρ - δ l) ^ r ≤ 2 * ρ ^ r := by
        calc (ρ - δ l) ^ r ≤ (2 * ρ) ^ r := Real.rpow_le_rpow h0 h2 hr0.le
          _ = (2 : ℝ) ^ r * ρ ^ r := Real.mul_rpow zero_le_two hρ.le
          _ ≤ 2 * ρ ^ r := mul_le_mul_of_nonneg_right h2r (Real.rpow_pos_of_pos hρ r).le
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith [Real.rpow_nonneg h0 r]⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hρ r).le)
  exact ⟨ρ ^ r, N, (Real.rpow_pos_of_pos hρ r).le, hN_nonneg, hperron_N, hS_eq⟩

/-- **Corollary 2.3**: for any nonzero GEDM `D`, any diagonalization `u⁻¹ * D * u = diagonal δ`,
and any `0 < r < 1`, `(ρ(D) I - D) ^ r = gedmShiftedRpow u δ (perronRoot D) r` is an M-matrix. -/
theorem isMMatrix_gedmShiftedRpow_of_isGEDM {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsGEDM D) (hD0 : D ≠ 0) {u : GL (Fin n) ℝ} {δ : Fin n → ℝ}
    (hu : ((u⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * D *
      (u : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal δ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (gedmShiftedRpow u δ (Matrix.perronRoot D) r).IsMMatrix :=
  isMMatrix_gedmShiftedRpow_of_pos_perronRoot hD.isEntrywiseNonneg hu (hD.perronRoot_pos hD0)
    (fun i ↦ hD.abs_charpoly_root_le_perronRoot (diag_mem_roots_charpoly hu i)) hr0 hr1

/-- **Corollary 2.3 (canonical form)**: for any nonzero GEDM `D` and `0 < r < 1`,
`shiftedRpow D r` is an M-matrix. -/
theorem IsGEDM.isMMatrix_shiftedRpow {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D)
    (hD0 : D ≠ 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : (shiftedRpow D r).IsMMatrix := by
  obtain ⟨u, δ, hu⟩ := hD.isDiagonalizable
  rw [shiftedRpow_eq_gedmShiftedRpow hu]
  exact isMMatrix_gedmShiftedRpow_of_isGEDM hD hD0 hu hr0 hr1

/-- **Example 2.4 (`exampleGEDM`)**: `(perronRoot exampleGEDM • 1 - exampleGEDM)^(1/2)` is an
M-matrix. -/
theorem exampleGEDM_shiftedRpow_half_isMMatrix :
    (shiftedRpow exampleGEDM (1 / 2)).IsMMatrix :=
  isGEDM_exampleGEDM.isMMatrix_shiftedRpow exampleGEDM_ne_zero (by norm_num) (by norm_num)

/-- Concrete `3 × 3` generalized Laplacian `[[3, -1, -2], [-1, 3, -2], [-2, -2, 4]]` of
Example 2.4. -/
def example24Laplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3, -1, -2], ![-1, 3, -2], ![-2, -2, 4]]

/-- Explicit `3 × 3` GEDM `gedm 1 3 example24Laplacian` of Example 2.4. -/
noncomputable def example24GEDM : Matrix (Fin 3) (Fin 3) ℝ := gedm 1 3 example24Laplacian

theorem isGEDM_example24GEDM : IsGEDM example24GEDM := by
  have hsymm : example24Laplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [example24Laplacian]
  have hL : IsGenLaplacian example24Laplacian := (isGenLaplacian_def example24Laplacian).mpr
    ⟨hsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (example24Laplacian.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ by
        have hq : star x ⬝ᵥ (example24Laplacian *ᵥ x) =
            (x 0 - x 1) ^ 2 + 2 * (x 0 - x 2) ^ 2 + 2 * (x 1 - x 2) ^ 2 := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
            example24Laplacian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; ring
        rw [hq]; positivity,
      by ext i; fin_cases i <;>
        norm_num [example24Laplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩
  exact (isGEDM_def example24GEDM).mpr ⟨1, zero_lt_one, 3, by norm_num, example24Laplacian, hL, rfl⟩

/-- Explicit entries of `example24GEDM` (Example 1.4 / Example 2.4). -/
theorem example24GEDM_eq :
    example24GEDM = Matrix.of ![![(12 : ℝ), 36, 51], ![36, 12, 51], ![43, 43, 16]] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [example24GEDM, gedm_apply, example24Laplacian]

theorem example24GEDM_ne_zero : example24GEDM ≠ 0 := by
  intro h; have h00 : example24GEDM 0 0 = 0 := congrFun₂ h 0 0
  rw [example24GEDM_eq] at h00; norm_num at h00

/-- Exact characteristic polynomial of `example24GEDM`. -/
theorem example24GEDM_charpoly :
    example24GEDM.charpoly = (X + C 24) * (X ^ 2 - C 64 * X - C 3618) := by
  rw [example24GEDM_eq, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.reduceEq,
    map_ofNat]
  ring

/-- Exact Perron root `32 + √4642` of `example24GEDM` (Example 2.4). -/
theorem perronRoot_example24GEDM_eq :
    Matrix.perronRoot example24GEDM = 32 + Real.sqrt 4642 := by
  have hsq : (Real.sqrt 4642) ^ 2 = 4642 := Real.sq_sqrt (by norm_num)
  have hroot : example24GEDM.charpoly.IsRoot (32 + Real.sqrt 4642) := by
    rw [example24GEDM_charpoly, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    nlinarith [hsq]
  have hmem := (Polynomial.mem_roots example24GEDM.charpoly_monic.ne_zero).mpr hroot
  have hle := (le_abs_self _).trans (isGEDM_example24GEDM.abs_charpoly_root_le_perronRoot hmem)
  have hge : Matrix.perronRoot example24GEDM ≤ 32 + Real.sqrt 4642 := by
    rw [isGEDM_example24GEDM.hasRealSpectrum.perronRoot_eq_sortedEigenvalues_zero
      isGEDM_example24GEDM.isEntrywiseNonneg]
    have hmem0 : sortedEigenvalues example24GEDM 0 ∈ example24GEDM.charpoly.roots := by
      rw [← multiset_map_sortedEigenvalues_eq_roots isGEDM_example24GEDM.hasRealSpectrum]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin 3))
    have hr0 := Polynomial.isRoot_of_mem_roots hmem0
    rw [example24GEDM_charpoly] at hr0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero] at hr0
    rcases hr0 with h24 | hquad
    · linarith [Real.sqrt_nonneg 4642]
    · have hfac : (sortedEigenvalues example24GEDM 0 - (32 + Real.sqrt 4642)) *
          (sortedEigenvalues example24GEDM 0 - (32 - Real.sqrt 4642)) = 0 := by nlinarith [hsq]
      rcases mul_eq_zero.mp hfac with hp | hm <;> linarith [Real.sqrt_nonneg 4642]
  exact le_antisymm hge hle

/-- Numerical bounds `100.132 < perronRoot example24GEDM < 100.133` confirming Example 2.4. -/
theorem perronRoot_example24GEDM_bounds :
    (100.132 : ℝ) < Matrix.perronRoot example24GEDM ∧
      Matrix.perronRoot example24GEDM < 100.133 := by
  rw [perronRoot_example24GEDM_eq]
  have h1 : (68.132 : ℝ) < Real.sqrt 4642 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 4642 < (68.133 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- **Example 2.4 (M-matrix property)**: `(perronRoot example24GEDM • 1 - example24GEDM)^(1/2)`
is an M-matrix. -/
theorem example24GEDM_shiftedRpow_half_isMMatrix :
    (shiftedRpow example24GEDM (1 / 2)).IsMMatrix :=
  isGEDM_example24GEDM.isMMatrix_shiftedRpow example24GEDM_ne_zero (by norm_num) (by norm_num)

private noncomputable def example24P (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 51, 51], ![-1, 51, 51], ![0, γ - 16, -(γ + 16)]]

private noncomputable def example24Pinv (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 / 2, -1 / 2, 0],
      ![(γ + 16) / (204 * γ), (γ + 16) / (204 * γ), 1 / (2 * γ)],
      ![(γ - 16) / (204 * γ), (γ - 16) / (204 * γ), -1 / (2 * γ)]]

private lemma example24_conj_diag_aux {γ : ℝ} (hγ_ne : γ ≠ 0) (hγ_sq : γ ^ 2 = 4642) :
    example24P γ * example24Pinv γ = 1 ∧ example24Pinv γ * example24P γ = 1 ∧
      example24Pinv γ * example24GEDM * example24P γ = Matrix.diagonal ![-24, 32 + γ, 32 - γ] := by
  have h1 : example24P γ * example24Pinv γ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [example24P, example24Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three]; norm_num; field_simp; ring1)
  have h2 : example24Pinv γ * example24P γ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [example24P, example24Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three]; norm_num) <;>
      (field_simp; ring1)
  have hDP : example24GEDM * example24P γ =
      example24P γ * Matrix.diagonal ![-24, 32 + γ, 32 - γ] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [example24GEDM_eq, example24P, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]; norm_num) <;>
      first | ring1 | linear_combination -hγ_sq
  refine ⟨h1, h2, ?_⟩
  rw [Matrix.mul_assoc, hDP, ← Matrix.mul_assoc, h2, Matrix.one_mul]

private lemma example24_half_mul_aux {α β γ : ℝ} (hγ_ne : γ ≠ 0) (hγ_sq : γ ^ 2 = 4642)
    (hβ_ne : β ≠ 0) (hβ_sq : β ^ 2 = 2 * γ) :
    example24P γ * Matrix.diagonal ![α, 0, β] * example24Pinv γ = Matrix.of
      ![![(α + (γ - 16) / β) / 2, (-α + (γ - 16) / β) / 2, -51 / β],
        ![(-α + (γ - 16) / β) / 2, (α + (γ - 16) / β) / 2, -51 / β],
        ![-43 / β, -43 / β, (γ + 16) / β]] := by
  have hβ2 : 51 * (γ - 16) * β / (102 * γ) = (γ - 16) / β := by
    rw [div_eq_div_iff (by positivity) hβ_ne]; linear_combination 51 * (γ - 16) * hβ_sq
  have hβ51 : 51 * β / (2 * γ) = 51 / β := by
    rw [div_eq_div_iff (by positivity) hβ_ne]; linear_combination 51 * hβ_sq
  have hβ43 : -(γ + 16) * (γ - 16) * β / (204 * γ) = -43 / β := by
    rw [div_eq_div_iff (by positivity) hβ_ne]
    linear_combination (-(γ ^ 2) + 256) * hβ_sq + (-2 * γ) * hγ_sq
  have hβ33 : (γ + 16) * β / (2 * γ) = (γ + 16) / β := by
    rw [div_eq_div_iff (by positivity) hβ_ne]; linear_combination (γ + 16) * hβ_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [example24P, example24Pinv, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three];
     norm_num) <;>
    first
      | (ring_nf; linear_combination hβ2 / 2)
      | (ring_nf; linear_combination -hβ51)
      | (ring_nf; linear_combination hβ43)
      | (ring_nf; linear_combination hβ33)

/-- **Example 2.4 (closed-form formula)**: explicit symbolic entries of
`(perronRoot example24GEDM • 1 - example24GEDM)^(1/2)`. -/
theorem example24GEDM_shiftedRpow_half_eq :
    let α : ℝ := Real.sqrt (56 + Real.sqrt 4642)
    let β : ℝ := Real.sqrt (2 * Real.sqrt 4642)
    let γ : ℝ := Real.sqrt 4642
    shiftedRpow example24GEDM (1 / 2) = Matrix.of
      ![![(α + (γ - 16) / β) / 2, (-α + (γ - 16) / β) / 2, -51 / β],
        ![(-α + (γ - 16) / β) / 2, (α + (γ - 16) / β) / 2, -51 / β],
        ![-43 / β, -43 / β, (γ + 16) / β]] := by
  intro α β γ
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by norm_num)
  have hγ_sq : γ ^ 2 = 4642 := Real.sq_sqrt (by norm_num)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hβ_sq : β ^ 2 = 2 * γ := Real.sq_sqrt (by positivity)
  obtain ⟨h1, h2, h3⟩ := example24_conj_diag_aux hγ_pos.ne' hγ_sq
  let u : GL (Fin 3) ℝ := ⟨example24P γ, example24Pinv γ, h1, h2⟩
  let δ : Fin 3 → ℝ := ![-24, 32 + γ, 32 - γ]
  have hconj : ((u⁻¹ : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * example24GEDM *
      (u : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal δ := h3
  rw [shiftedRpow_eq_gedmShiftedRpow hconj, perronRoot_example24GEDM_eq, gedmShiftedRpow]
  have h0 : (32 + γ - δ 0) ^ (1 / 2 : ℝ) = α := by
    dsimp [δ]; rw [sub_neg_eq_add, add_right_comm, show (32 : ℝ) + 24 = 56 by norm_num,
      ← Real.sqrt_eq_rpow]
  have h1' : (32 + γ - δ 1) ^ (1 / 2 : ℝ) = 0 := by dsimp [δ]; norm_num
  have h2' : (32 + γ - δ 2) ^ (1 / 2 : ℝ) = β := by
    dsimp [δ]; rw [show 32 + γ - (32 - γ) = 2 * γ by ring, ← Real.sqrt_eq_rpow]
  have hdiag : Matrix.diagonal (fun i : Fin 3 ↦ (32 + γ - δ i) ^ (1 / 2 : ℝ)) =
      Matrix.diagonal ![α, 0, β] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.diagonal_apply] <;>
      first | rfl | exact h0 | exact h1' | exact h2'
  change example24P γ * Matrix.diagonal (fun i : Fin 3 ↦ (32 + γ - δ i) ^ (1 / 2 : ℝ)) *
      example24Pinv γ = _
  rw [hdiag]
  exact example24_half_mul_aux hγ_pos.ne' hγ_sq hβ_pos.ne' hβ_sq

end ShiftedFractionalPower

end Papers.arxiv_2103_03603
