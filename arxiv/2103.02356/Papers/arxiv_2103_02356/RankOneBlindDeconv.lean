module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Eisenmann, Felix Krahmer, Max
   Pfeffer, André Uschmajew, "Riemannian thresholding methods for row-sparse and low-rank matrix
   recovery", arXiv:2103.02356, https://arxiv.org/abs/2103.02356. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Rank-One Measurement Operators, Factored Tangent Projections, and Blind Deconvolution

Formalizes the factored tangent-space projection of rank-one measurements (Section 3.2) and
circular-convolution blind deconvolution (Section 4.2) of Eisenmann, Krahmer, Pfeffer, and
Uschmajew, *"Riemannian thresholding methods for row-sparse and low-rank matrix recovery"*
(`arXiv:2103.02356v2`).

## Main declarations

- Factored tangent projections: `rank_vecMulVec_le`, `rank_vecMulVec_eq_one`,
  `frobenius_inner_vecMulVec`, `frobenius_inner_vecMulVec_mul_mul_transpose`,
  `transpose_mulVec_eq_sum_of_row_support`, `transpose_mul_vecMulVec`, `vecMulVec_mul_right`,
  `transpose_mul_vecMulVec_mul`, `frobeniusMatrixEquiv`, `rankOneMeasurementOp`,
  `rankOneMeasurementAdjoint`, `adjoint_rankOneMeasurementOp`,
  `colProj_eq_mul_transpose_of_isOrthonormalCols`, `rowProj_eq_mul_transpose_of_isOrthonormalCols`,
  `lowRankTangentProj_rankOneMeasurementAdjoint*`.
- Blind deconvolution: `circConv`, `circConv_comm`, `circConv_assoc`, `dftMatrix_mul_dftMatrix`,
  `dftMatrix_mulVec_circConv`, `blindDeconvKhatriRao`, `blindDeconvOp`, `blindDeconvMeasMatrix`,
  `blindDeconvAdjoint`, `blindDeconvEuclideanOp`, `blindDeconvOp_apply_eq_frobenius_inner`,
  `dftMatrix_mulVec_circConv_subspace_eq_blindDeconvOp`, `dftMatrix_quartic_sum_eq_ite`,
  `conjTranspose_mul_blindDeconvKhatriRao_apply`,
  `im_conjTranspose_mul_blindDeconvKhatriRao_eq_zero`, `blindDeconvNormalReal`,
  `blindDeconvAdjoint_blindDeconvOp_ofReal`, `im_blindDeconvAdjoint_residual_eq_zero`.

## Source correspondence (`main.tex`)

- `\label{sec: complexity}` (`\label{eq: efficient implementation}`, lines 529–583):
  `frobenius_inner_vecMulVec`, `frobenius_inner_vecMulVec_mul_mul_transpose`,
  `lowRankTangentProj_rankOneMeasurementAdjoint*`.
- `\label{sec: blind deconvolution}` (lines 724–772): `1`-indexed `{1, ..., m}` (`j ↦ j - 1`)
  maps to `0`-indexed `Fin m`, sending `((k + ℓ - 2) mod m) + 1` to `(k + ℓ) % m` and `j - ℓ` to
  `(j + m - ℓ) % m`; covers `circConv`, `dftMatrix_mulVec_circConv*`,
  `blindDeconvOp_apply_eq_frobenius_inner`, `blindDeconvKhatriRao`, `dftMatrix_mul_dftMatrix`,
  `dftMatrix_quartic_sum_eq_ite`, `conjTranspose_mul_blindDeconvKhatriRao_apply`,
  `blindDeconvNormalReal`, `blindDeconvAdjoint_blindDeconvOp_ofReal`, and
  `im_blindDeconvAdjoint_residual_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_02356

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Rank-One Measurements & Factored Tangent Projection -/

section RankOneMeasurements

private lemma rank_smul_le_self {M N 𝕜 : Type*} [Fintype N] [Field 𝕜]
    (c : 𝕜) (A : Matrix M N 𝕜) : (c • A).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank]; refine Submodule.finrank_mono ?_; rintro y ⟨x, rfl⟩
  refine ⟨c • x, ?_⟩; ext i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
    Pi.smul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every real outer product `Matrix.vecMulVec a b` has rank at most `1`. -/
theorem rank_vecMulVec_le {M N : Type*} [Fintype N] (a : M → ℝ) (b : N → ℝ) :
    (Matrix.vecMulVec a b).rank ≤ 1 := Matrix.rank_vecMulVec_le a b

/-- The rank of `Matrix.vecMulVec a b` equals `1` whenever both vectors `a` and `b` are nonzero. -/
theorem rank_vecMulVec_eq_one {M N : Type*} [Fintype N]
    {a : M → ℝ} {b : N → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (Matrix.vecMulVec a b).rank = 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha; obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  simp only [Pi.zero_apply] at hi hj
  have hv : (Matrix.vecMulVec a b).mulVecLin (Pi.single j 1) ≠ 0 := fun h ↦ by
    have h0 : (Matrix.vecMulVec a b *ᵥ Pi.single j 1) i = 0 := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact mul_ne_zero hi hj h0
  have hpos : 0 < (Matrix.vecMulVec a b).rank := by
    rw [Matrix.rank, Module.finrank_pos_iff]
    exact ⟨⟨⟨_, ⟨Pi.single j 1, rfl⟩⟩, 0, fun h ↦ hv (congrArg Subtype.val h)⟩⟩
  exact le_antisymm (rank_vecMulVec_le a b) hpos

/-- Fundamental rank-one Frobenius pairing: `⟪Matrix.vecMulVec a b, X⟫_ℝ = a ⬝ᵥ (X *ᵥ b)`. -/
theorem frobenius_inner_vecMulVec {M N : Type*} [Fintype M] [Fintype N]
    (a : M → ℝ) (b : N → ℝ) (X : Matrix M N ℝ) : ⟪Matrix.vecMulVec a b, X⟫_ℝ = a ⬝ᵥ (X *ᵥ b) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]; simp only [Matrix.vecMulVec_apply, dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Factored evaluation: `⟪vecMulVec a b, U * S * Vᵀ⟫_ℝ = (Uᵀ *ᵥ a) ⬝ᵥ (S *ᵥ (Vᵀ *ᵥ b))`. -/
theorem frobenius_inner_vecMulVec_mul_mul_transpose
    {M N K L : Type*} [Fintype M] [Fintype N] [Fintype K] [Fintype L]
    (a : M → ℝ) (b : N → ℝ) (U : Matrix M K ℝ) (S : Matrix K L ℝ) (V : Matrix N L ℝ) :
    ⟪Matrix.vecMulVec a b, U * S * Vᵀ⟫_ℝ = (Uᵀ *ᵥ a) ⬝ᵥ (S *ᵥ (Vᵀ *ᵥ b)) := by
  rw [frobenius_inner_vecMulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.mulVec_transpose]

/-- When `U` has row support `S`, forming `Uᵀ *ᵥ a` restricts to summing over `S`. -/
theorem transpose_mulVec_eq_sum_of_row_support {M K : Type*} [Fintype M]
    (U : Matrix M K ℝ) (a : M → ℝ) {S : Finset M} (hS : ∀ i ∉ S, U.row i = 0) (k : K) :
    (Uᵀ *ᵥ a) k = ∑ i ∈ S, U i k * a i := by
  rw [Matrix.mulVec, dotProduct]
  refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
  simp [show U i k = 0 by simpa using congrFun (hS i hi) k]

/-- Linear isometry equivalence between `Matrix M N 𝕜` and `EuclideanSpace 𝕜 (M × N)`. -/
def frobeniusMatrixEquiv (𝕜 M N : Type*) [RCLike 𝕜] :
    Matrix M N 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 (M × N) where
  toFun X := WithLp.toLp 2 (Function.uncurry X)
  invFun v := Matrix.of (Function.curry v.ofLp)
  left_inv X := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' X Y := by ext ⟨i, j⟩; rfl
  map_smul' c X := by ext ⟨i, j⟩; rfl

/-- Coordinate evaluation of `frobeniusMatrixEquiv`. -/
@[simp, grind =]
theorem frobeniusMatrixEquiv_apply {𝕜 M N : Type*} [RCLike 𝕜]
    (X : Matrix M N 𝕜) (i : M) (j : N) : frobeniusMatrixEquiv 𝕜 M N X (i, j) = X i j := rfl

/-- Entry evaluation of `(frobeniusMatrixEquiv 𝕜 M N).symm`. -/
@[simp, grind =]
theorem frobeniusMatrixEquiv_symm_apply {𝕜 M N : Type*} [RCLike 𝕜]
    (v : EuclideanSpace 𝕜 (M × N)) (i : M) (j : N) :
    (frobeniusMatrixEquiv 𝕜 M N).symm v i j = v (i, j) := rfl

/-- `frobeniusMatrixEquiv` preserves the Frobenius inner product. -/
theorem inner_frobeniusMatrixEquiv {𝕜 M N : Type*} [RCLike 𝕜] [Fintype M] [Fintype N]
    (X Y : Matrix M N 𝕜) :
    ⟪frobeniusMatrixEquiv 𝕜 M N X, frobeniusMatrixEquiv 𝕜 M N Y⟫_𝕜 = ⟪X, Y⟫_𝕜 := by
  rw [PiLp.inner_apply, Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change inner 𝕜 (X i j) (Y i j) = starRingEnd 𝕜 (X i j) * Y i j; rw [RCLike.inner_apply']

/-- Linear measurement operator `X ↦ (⟪a_p b_pᵀ, X⟫_ℝ)_p` into `EuclideanSpace ℝ P`. -/
def rankOneMeasurementOp {M N P : Type*} [Fintype M] [Fintype N]
    (a : P → M → ℝ) (b : P → N → ℝ) : Matrix M N ℝ →ₗ[ℝ] EuclideanSpace ℝ P where
  toFun X := WithLp.toLp 2 fun p ↦ ⟪Matrix.vecMulVec (a p) (b p), X⟫_ℝ
  map_add' X Y := by ext p; rw [PiLp.add_apply]; exact inner_add_right _ X Y
  map_smul' c X := by
    ext p; simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-- Definitional expansion of `rankOneMeasurementOp`. -/
theorem rankOneMeasurementOp_def {M N P : Type*} [Fintype M] [Fintype N]
    (a : P → M → ℝ) (b : P → N → ℝ) (X : Matrix M N ℝ) :
    rankOneMeasurementOp a b X = WithLp.toLp 2 fun p ↦ ⟪Matrix.vecMulVec (a p) (b p), X⟫_ℝ := rfl

/-- Coordinate evaluation of `rankOneMeasurementOp a b X` at index `p`. -/
@[simp, grind =]
theorem rankOneMeasurementOp_apply {M N P : Type*} [Fintype M] [Fintype N]
    (a : P → M → ℝ) (b : P → N → ℝ) (X : Matrix M N ℝ) (p : P) :
    rankOneMeasurementOp a b X p = ⟪Matrix.vecMulVec (a p) (b p), X⟫_ℝ := rfl

/-- Coordinate evaluation of `rankOneMeasurementOp` as `a_p ⬝ᵥ (X *ᵥ b_p)`. -/
theorem rankOneMeasurementOp_apply_eq_dotProduct {M N P : Type*} [Fintype M] [Fintype N]
    (a : P → M → ℝ) (b : P → N → ℝ) (X : Matrix M N ℝ) (p : P) :
    rankOneMeasurementOp a b X p = a p ⬝ᵥ (X *ᵥ b p) := frobenius_inner_vecMulVec (a p) (b p) X

/-- Explicit Frobenius adjoint operator `z ↦ ∑ p, z_p • a_p b_pᵀ` of `rankOneMeasurementOp a b`. -/
def rankOneMeasurementAdjoint {M N P : Type*} [Fintype P]
    (a : P → M → ℝ) (b : P → N → ℝ) : EuclideanSpace ℝ P →ₗ[ℝ] Matrix M N ℝ where
  toFun z := ∑ p : P, z.ofLp p • Matrix.vecMulVec (a p) (b p)
  map_add' z₁ z₂ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Definitional expansion of `rankOneMeasurementAdjoint`. -/
theorem rankOneMeasurementAdjoint_def {M N P : Type*} [Fintype P]
    (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) :
    rankOneMeasurementAdjoint a b z = ∑ p : P, z.ofLp p • Matrix.vecMulVec (a p) (b p) := rfl

/-- Entry evaluation of `rankOneMeasurementAdjoint`. -/
@[simp, grind =]
theorem rankOneMeasurementAdjoint_apply {M N P : Type*} [Fintype P]
    (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) (i : M) (j : N) :
    rankOneMeasurementAdjoint a b z i j = ∑ p : P, z.ofLp p * (a p i * b p j) := by
  simp [rankOneMeasurementAdjoint, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]

/-- Frobenius adjoint identity:
`⟪rankOneMeasurementAdjoint a b z, X⟫_ℝ = ⟪z, rankOneMeasurementOp a b X⟫_ℝ`. -/
theorem frobenius_inner_rankOneMeasurementAdjoint_left {M N P : Type*}
    [Fintype M] [Fintype N] [Fintype P]
    (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) (X : Matrix M N ℝ) :
    ⟪rankOneMeasurementAdjoint a b z, X⟫_ℝ = ⟪z, rankOneMeasurementOp a b X⟫_ℝ := by
  change ⟪∑ p : P, z.ofLp p • Matrix.vecMulVec (a p) (b p), X⟫_ℝ = ⟪z, rankOneMeasurementOp a b X⟫_ℝ
  rw [sum_inner, PiLp.inner_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.frobenius_inner_smul_left, conj_trivial, RCLike.inner_apply', conj_trivial]; rfl

/-- `LinearMap.adjoint` bridge via `frobeniusMatrixEquiv`. -/
theorem adjoint_rankOneMeasurementOp {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) :
    (frobeniusMatrixEquiv ℝ M N).symm (LinearMap.adjoint
      ((rankOneMeasurementOp a b).comp (frobeniusMatrixEquiv ℝ M N).symm.toLinearMap) z) =
      ∑ p : P, z.ofLp p • Matrix.vecMulVec (a p) (b p) := by
  apply ext_inner_right ℝ; intro X
  rw [← inner_frobeniusMatrixEquiv, LinearEquiv.apply_symm_apply, LinearMap.adjoint_inner_left,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact (frobenius_inner_rankOneMeasurementAdjoint_left a b z X).symm

/-- Column-space projector of a matrix `U` with orthonormal columns is `U * Uᵀ`. -/
theorem colProj_eq_mul_transpose_of_isOrthonormalCols_self {M K : Type*}
    [Fintype M] [Fintype K] [DecidableEq M] [DecidableEq K]
    {U : Matrix M K ℝ} (hU : U.IsOrthonormalCols) : Matrix.colProj U = U * Uᵀ := by
  have hUgram : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU
  have hPU : (U * Uᵀ) * U = U := by rw [Matrix.mul_assoc, hUgram, Matrix.mul_one]
  have hrange : LinearMap.range (U * Uᵀ).toEuclideanLin = LinearMap.range U.toEuclideanLin := by
    refine le_antisymm ?_ ?_
    · rintro y ⟨x, rfl⟩
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U Uᵀ,
        LinearMap.comp_apply]; exact ⟨_, rfl⟩
    · rintro y ⟨x, rfl⟩; refine ⟨U.toEuclideanLin x, ?_⟩
      change (Matrix.toLpLin 2 2 (U * Uᵀ)) ((Matrix.toLpLin 2 2 U) x) = (Matrix.toLpLin 2 2 U) x
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (U * Uᵀ) U, hPU]
  apply Matrix.toEuclideanLin.injective; rw [Matrix.toEuclideanLin_colProj]; ext y : 1
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hrange ▸ LinearMap.mem_range_self _ y) ?_
  rintro _ ⟨v, rfl⟩
  have horth : (1 - U * Uᵀ)ᵀ * U = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUgram,
      Matrix.mul_one, sub_self]
  rw [show y - (U * Uᵀ).toEuclideanLin y = (1 - U * Uᵀ).toEuclideanLin y by
      rw [map_sub, LinearMap.sub_apply]; congr 1; ext i; simp,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← LinearMap.comp_apply, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (1 - U * Uᵀ)ᵀ U, horth, map_zero,
    LinearMap.zero_apply, inner_zero_right]

/-- For `X = U * S * Vᵀ` with `U.IsOrthonormalCols` and `X.rank = Fintype.card K`,
`Matrix.colProj X = U * Uᵀ`. -/
theorem colProj_eq_mul_transpose_of_isOrthonormalCols {M N K L : Type*}
    [Fintype M] [Fintype N] [Fintype K] [Fintype L] [DecidableEq M] [DecidableEq N] [DecidableEq K]
    {X : Matrix M N ℝ} {U : Matrix M K ℝ} {S : Matrix K L ℝ} {V : Matrix N L ℝ}
    (hX : X = U * S * Vᵀ) (hU : U.IsOrthonormalCols) (hrank : X.rank = Fintype.card K) :
    Matrix.colProj X = U * Uᵀ := by
  have hle : LinearMap.range X.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
    rintro y ⟨x, rfl⟩
    rw [show X = U * (S * Vᵀ) by rw [hX, Matrix.mul_assoc], Matrix.toEuclideanLin,
      Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) U (S * Vᵀ), LinearMap.comp_apply]
    exact ⟨_, rfl⟩
  have hmem : ∀ v, v ∈ LinearMap.range X.toEuclideanLin ↔ v ∈ LinearMap.range U.toEuclideanLin := by
    rw [Submodule.eq_of_le_of_finrank_eq hle (by
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank, hU.rank_eq_card])]; intro v; rfl
  apply Matrix.toEuclideanLin.injective; rw [Matrix.toEuclideanLin_colProj]; ext y : 1; symm
  rw [← colProj_eq_mul_transpose_of_isOrthonormalCols_self hU, Matrix.toEuclideanLin_colProj]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((hmem _).mp (Submodule.starProjection_apply_mem _ y)) fun v hv ↦
      Submodule.starProjection_inner_eq_zero y v ((hmem v).mpr hv)

/-- For `X = U * S * Vᵀ` with `V.IsOrthonormalCols` and `X.rank = Fintype.card L`,
`Matrix.rowProj X = V * Vᵀ`. -/
theorem rowProj_eq_mul_transpose_of_isOrthonormalCols {M N K L : Type*}
    [Fintype M] [Fintype N] [Fintype K] [Fintype L] [DecidableEq M] [DecidableEq N] [DecidableEq L]
    {X : Matrix M N ℝ} {U : Matrix M K ℝ} {S : Matrix K L ℝ} {V : Matrix N L ℝ}
    (hX : X = U * S * Vᵀ) (hV : V.IsOrthonormalCols) (hrank : X.rank = Fintype.card L) :
    Matrix.rowProj X = V * Vᵀ := by
  rw [Matrix.rowProj_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hXt : Xᵀ = V * Sᵀ * Uᵀ := by
    rw [hX, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  exact colProj_eq_mul_transpose_of_isOrthonormalCols hXt hV (by rw [Matrix.rank_transpose, hrank])

/-- When `U` and `V` have orthonormal columns and `S` is invertible, `U * S * Vᵀ` has rank
`Fintype.card K`. -/
theorem rank_mul_mul_transpose_eq_card {M N K : Type*}
    [Fintype M] [Fintype N] [Fintype K] [DecidableEq K]
    {U : Matrix M K ℝ} {S : Matrix K K ℝ} {V : Matrix N K ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) :
    (U * S * Vᵀ).rank = Fintype.card K := by
  have hrec : Uᵀ * (U * S * Vᵀ) * V = S := by
    calc Uᵀ * (U * S * Vᵀ) * V = (Uᵀ * U) * S * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.isOrthonormalCols_iff.mp hV,
            Matrix.one_mul, Matrix.mul_one]
  have hle₁ : (U * S * Vᵀ).rank ≤ S.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle₂ : S.rank ≤ (U * S * Vᵀ).rank := by
    conv_lhs => rw [← hrec]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  rw [le_antisymm hle₁ hle₂, Matrix.rank_of_isUnit S hS]

/-- Diagonal-factor version of `rank_mul_mul_transpose_eq_card` when all `σ k ≠ 0`. -/
theorem rank_mul_diagonal_mul_transpose_eq_card {M N K : Type*}
    [Fintype M] [Fintype N] [Fintype K] [DecidableEq K]
    {U : Matrix M K ℝ} {σ : K → ℝ} {V : Matrix N K ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hσ : ∀ k, σ k ≠ 0) :
    (U * Matrix.diagonal σ * Vᵀ).rank = Fintype.card K :=
  rank_mul_mul_transpose_eq_card hU hV <| (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [Matrix.det_diagonal]; exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hσ k)

/-- Left small-matrix contraction: `Uᵀ * vecMulVec a b = vecMulVec (Uᵀ *ᵥ a) b`. -/
theorem transpose_mul_vecMulVec {M N K : Type*} [Fintype M]
    (U : Matrix M K ℝ) (a : M → ℝ) (b : N → ℝ) :
    Uᵀ * Matrix.vecMulVec a b = Matrix.vecMulVec (Uᵀ *ᵥ a) b := Matrix.mul_vecMulVec Uᵀ a b

/-- Right small-matrix contraction: `vecMulVec a b * V = vecMulVec a (Vᵀ *ᵥ b)`. -/
theorem vecMulVec_mul_right {M N K : Type*} [Fintype N]
    (a : M → ℝ) (b : N → ℝ) (V : Matrix N K ℝ) :
    Matrix.vecMulVec a b * V = Matrix.vecMulVec a (Vᵀ *ᵥ b) := by
  rw [Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

/-- Two-sided contraction: `Uᵀ * vecMulVec a b * V = vecMulVec (Uᵀ *ᵥ a) (Vᵀ *ᵥ b)`. -/
theorem transpose_mul_vecMulVec_mul {M N K : Type*} [Fintype M] [Fintype N]
    (U : Matrix M K ℝ) (a : M → ℝ) (b : N → ℝ) (V : Matrix N K ℝ) :
    Uᵀ * Matrix.vecMulVec a b * V = Matrix.vecMulVec (Uᵀ *ᵥ a) (Vᵀ *ᵥ b) := by
  rw [transpose_mul_vecMulVec, vecMulVec_mul_right]

/-- Factored tangent-space projection of the rank-one measurement adjoint onto `U * S * Vᵀ`. -/
theorem lowRankTangentProj_rankOneMeasurementAdjoint
    {M N K P : Type*} [Fintype M] [Fintype N] [Fintype K] [Fintype P]
    [DecidableEq M] [DecidableEq N] [DecidableEq K]
    {X : Matrix M N ℝ} {U : Matrix M K ℝ} {S : Matrix K K ℝ} {V : Matrix N K ℝ}
    (hX : X = U * S * Vᵀ) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hrank : X.rank = Fintype.card K) (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) :
    Matrix.lowRankTangentProj X (rankOneMeasurementAdjoint a b z) =
      U * (∑ p : P, z.ofLp p • (Uᵀ * Matrix.vecMulVec (a p) (b p))) +
      (∑ p : P, z.ofLp p • (Matrix.vecMulVec (a p) (b p) * V)) * Vᵀ -
      U * (∑ p : P, z.ofLp p • (Uᵀ * Matrix.vecMulVec (a p) (b p) * V)) * Vᵀ := by
  rw [Matrix.lowRankTangentProj_def, colProj_eq_mul_transpose_of_isOrthonormalCols hX hU hrank,
    rowProj_eq_mul_transpose_of_isOrthonormalCols hX hV hrank, rankOneMeasurementAdjoint_def]
  simp only [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Outer-product factored form of the tangent-projected rank-one measurement adjoint. -/
theorem lowRankTangentProj_rankOneMeasurementAdjoint_vecMulVec
    {M N K P : Type*} [Fintype M] [Fintype N] [Fintype K] [Fintype P]
    [DecidableEq M] [DecidableEq N] [DecidableEq K]
    {X : Matrix M N ℝ} {U : Matrix M K ℝ} {S : Matrix K K ℝ} {V : Matrix N K ℝ}
    (hX : X = U * S * Vᵀ) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hrank : X.rank = Fintype.card K) (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) :
    Matrix.lowRankTangentProj X (rankOneMeasurementAdjoint a b z) =
      U * (∑ p : P, z.ofLp p • Matrix.vecMulVec (Uᵀ *ᵥ a p) (b p)) +
      (∑ p : P, z.ofLp p • Matrix.vecMulVec (a p) (Vᵀ *ᵥ b p)) * Vᵀ -
      U * (∑ p : P, z.ofLp p • Matrix.vecMulVec (Uᵀ *ᵥ a p) (Vᵀ *ᵥ b p)) * Vᵀ := by
  rw [lowRankTangentProj_rankOneMeasurementAdjoint hX hU hV hrank]
  simp only [transpose_mul_vecMulVec, vecMulVec_mul_right]

/-- `LinearMap.adjoint` version of the factored tangent-space projection identity. -/
theorem lowRankTangentProj_adjoint_rankOneMeasurementOp
    {M N K P : Type*} [Fintype M] [Fintype N] [Fintype K] [Fintype P]
    [DecidableEq M] [DecidableEq N] [DecidableEq K]
    {X : Matrix M N ℝ} {U : Matrix M K ℝ} {S : Matrix K K ℝ} {V : Matrix N K ℝ}
    (hX : X = U * S * Vᵀ) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hrank : X.rank = Fintype.card K) (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) :
    Matrix.lowRankTangentProj X ((frobeniusMatrixEquiv ℝ M N).symm (LinearMap.adjoint
      ((rankOneMeasurementOp a b).comp (frobeniusMatrixEquiv ℝ M N).symm.toLinearMap) z)) =
      U * (∑ p : P, z.ofLp p • (Uᵀ * Matrix.vecMulVec (a p) (b p))) +
      (∑ p : P, z.ofLp p • (Matrix.vecMulVec (a p) (b p) * V)) * Vᵀ -
      U * (∑ p : P, z.ofLp p • (Uᵀ * Matrix.vecMulVec (a p) (b p) * V)) * Vᵀ := by
  rw [adjoint_rankOneMeasurementOp]
  exact lowRankTangentProj_rankOneMeasurementAdjoint hX hU hV hrank a b z

/-- Nonsingular-`S` corollary of `lowRankTangentProj_rankOneMeasurementAdjoint`. -/
theorem lowRankTangentProj_rankOneMeasurementAdjoint_of_isUnit
    {M N K P : Type*} [Fintype M] [Fintype N] [Fintype K] [Fintype P]
    [DecidableEq M] [DecidableEq N] [DecidableEq K]
    {X : Matrix M N ℝ} {U : Matrix M K ℝ} {S : Matrix K K ℝ} {V : Matrix N K ℝ}
    (hX : X = U * S * Vᵀ) (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols)
    (hS : IsUnit S) (a : P → M → ℝ) (b : P → N → ℝ) (z : EuclideanSpace ℝ P) :
    Matrix.lowRankTangentProj X (rankOneMeasurementAdjoint a b z) =
      U * (∑ p : P, z.ofLp p • (Uᵀ * Matrix.vecMulVec (a p) (b p))) +
      (∑ p : P, z.ofLp p • (Matrix.vecMulVec (a p) (b p) * V)) * Vᵀ -
      U * (∑ p : P, z.ofLp p • (Uᵀ * Matrix.vecMulVec (a p) (b p) * V)) * Vᵀ :=
  lowRankTangentProj_rankOneMeasurementAdjoint hX hU hV
    (hX ▸ rank_mul_mul_transpose_eq_card hU hV hS) a b z

end RankOneMeasurements

/-! ### 2. Circular Convolution, Unitary DFT, and Blind Deconvolution -/

section BlindDeconvolution

private def modAdd {m : ℕ} [NeZero m] (k ℓ : Fin m) : Fin m :=
  ⟨((k : ℕ) + (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩

private def modSub {m : ℕ} [NeZero m] (j ℓ : Fin m) : Fin m :=
  ⟨((j : ℕ) + m - (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩

private lemma modAdd_eq_add {m : ℕ} [NeZero m] (a b : Fin m) : modAdd a b = a + b := by
  ext; exact (Fin.val_add a b).symm

private lemma modSub_eq_sub {m : ℕ} [NeZero m] (j ℓ : Fin m) : modSub j ℓ = j - ℓ := by
  ext; simp only [modSub, Fin.val_sub]; congr 1; omega

private lemma modAdd_modSub {m : ℕ} [NeZero m] (j ℓ : Fin m) : modAdd ℓ (modSub j ℓ) = j := by
  rw [modAdd_eq_add, modSub_eq_sub]; abel

private lemma modAdd_eq_iff_right {m : ℕ} [NeZero m] (j ℓ k : Fin m) :
    ((ℓ : ℕ) + (k : ℕ)) % m = (j : ℕ) ↔ k = modSub j ℓ := by
  rw [← Fin.val_add, Fin.val_eq_val, modSub_eq_sub, eq_sub_iff_add_eq', add_comm, eq_comm]

private lemma modSub_modAdd_left {m : ℕ} [NeZero m] (a b : Fin m) : modSub (modAdd a b) a = b := by
  rw [modSub_eq_sub, modAdd_eq_add]; abel

private lemma modSub_modAdd {m : ℕ} [NeZero m] (j a b : Fin m) :
    modSub j (modAdd a b) = modSub (modSub j a) b := by
  simp only [modSub_eq_sub, modAdd_eq_add, sub_add_eq_sub_sub]

/-- Circular convolution `(w * z)_j = ∑ ℓ, w ℓ * z ((j + m - ℓ) mod m)`. -/
def circConv {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜] (w z : Fin m → 𝕜) : Fin m → 𝕜 :=
  fun j : Fin m ↦ ∑ ℓ : Fin m, w ℓ * z ⟨((j : ℕ) + m - (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Definitional expansion of `circConv`. -/
theorem circConv_def {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜] (w z : Fin m → 𝕜) :
    circConv w z = fun j : Fin m ↦
      ∑ ℓ : Fin m, w ℓ * z ⟨((j : ℕ) + m - (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := rfl

/-- Coordinate evaluation of `circConv w z` at index `j`. -/
@[simp, grind =]
theorem circConv_apply {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜]
    (w z : Fin m → 𝕜) (j : Fin m) : circConv w z j =
      ∑ ℓ : Fin m, w ℓ * z ⟨((j : ℕ) + m - (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := rfl

/-- Equivalent `Fin m` subtraction formula `∑ ℓ, w ℓ * z (j - ℓ)` for `circConv`. -/
theorem circConv_eq_sum_sub {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜]
    (w z : Fin m → 𝕜) (j : Fin m) : circConv w z j = ∑ ℓ : Fin m, w ℓ * z (j - ℓ) :=
  Finset.sum_congr rfl fun ℓ _ ↦ by rw [← modSub_eq_sub j ℓ]; rfl

/-- Modular-addition indicator form of circular convolution. -/
theorem circConv_eq_sum_ite {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜]
    (w z : Fin m → 𝕜) (j : Fin m) : circConv w z j = ∑ ℓ : Fin m, ∑ k : Fin m,
      if ((ℓ : ℕ) + (k : ℕ)) % m = (j : ℕ) then w ℓ * z k else 0 := by
  rw [circConv_apply]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; symm
  rw [Finset.sum_eq_single (modSub j ℓ)]
  · split_ifs with h
    · rfl
    · exact absurd (congrArg Fin.val (modAdd_modSub j ℓ)) h
  · exact fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd ((modAdd_eq_iff_right j ℓ k).mp h) hk
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Commutativity of circular convolution: `circConv w z = circConv z w`. -/
theorem circConv_comm {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜] (w z : Fin m → 𝕜) :
    circConv w z = circConv z w := by
  ext j; rw [circConv_eq_sum_ite, circConv_eq_sum_ite, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [add_comm (k : ℕ) (ℓ : ℕ), mul_comm]

/-- Associativity of circular convolution. -/
theorem circConv_assoc {m : ℕ} [NeZero m] {𝕜 : Type*} [CommSemiring 𝕜] (u w z : Fin m → 𝕜) :
    circConv (circConv u w) z = circConv u (circConv w z) := by
  ext j; simp only [circConv_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let e : Fin m ≃ Fin m :=
    ⟨fun ℓ ↦ modSub ℓ a, fun b ↦ modAdd a b, fun ℓ ↦ modAdd_modSub ℓ a, modSub_modAdd_left a⟩
  refine Fintype.sum_equiv e (fun ℓ ↦ u a * w (modSub ℓ a) * z (modSub j ℓ))
    (fun b ↦ u a * (w b * z (modSub (modSub j a) b))) fun ℓ ↦ ?_
  change u a * w (modSub ℓ a) * z (modSub j ℓ) =
    u a * (w (modSub ℓ a) * z (modSub (modSub j a) (modSub ℓ a)))
  rw [← modSub_modAdd j a (modSub ℓ a), modAdd_modSub, mul_assoc]

/-- Scalar embedding `ℝ → ℂ` commutes with circular convolution. -/
theorem circConv_map_ofReal {m : ℕ} [NeZero m] (w z : Fin m → ℝ) :
    (fun j ↦ (circConv (𝕜 := ℝ) w z j : ℂ)) =
      circConv (fun j ↦ (w j : ℂ)) (fun j ↦ (z j : ℂ)) := by ext j; simp [circConv_apply]

/-- Normalized DFT entry product: `F_{p, k} * F_{p, ℓ} = (√m)⁻¹ * F_{p, (k + ℓ) mod m}`. -/
theorem dftMatrix_mul_dftMatrix {m : ℕ} [NeZero m] (p k ℓ : Fin m) :
    Matrix.dftMatrix m p k * Matrix.dftMatrix m p ℓ = ((Real.sqrt m : ℂ)⁻¹) *
      Matrix.dftMatrix m p ⟨((k : ℕ) + (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [Matrix.dftMatrix_apply]
  let q : ℕ := ((k : ℕ) + (ℓ : ℕ)) / m; let r : ℕ := ((k : ℕ) + (ℓ : ℕ)) % m
  have hcast : ((k : ℂ) + (ℓ : ℂ)) = (m : ℂ) * (q : ℂ) + (r : ℂ) := by
    exact_mod_cast (Nat.div_add_mod ((k : ℕ) + (ℓ : ℕ)) m).symm
  have harg : -2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) / (m : ℂ) +
        -2 * Real.pi * Complex.I * (p : ℂ) * (ℓ : ℂ) / (m : ℂ) =
      -2 * Real.pi * Complex.I * (p : ℂ) * (r : ℂ) / (m : ℂ) +
        (((-((p : ℤ) * (q : ℤ)) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    rw [show -2 * Real.pi * Complex.I * (p : ℂ) * (k : ℂ) / (m : ℂ) +
        -2 * Real.pi * Complex.I * (p : ℂ) * (ℓ : ℂ) / (m : ℂ) =
        -2 * Real.pi * Complex.I * (p : ℂ) * ((k : ℂ) + (ℓ : ℂ)) / (m : ℂ) by ring, hcast]
    push_cast; field_simp [hm_ne]; ring
  rw [mul_mul_mul_comm, ← Complex.exp_add, harg, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_assoc]

/-- Conjugate version of the normalized DFT entry product identity. -/
theorem star_dftMatrix_mul_star_dftMatrix {m : ℕ} [NeZero m] (p k ℓ : Fin m) :
    star (Matrix.dftMatrix m p k) * star (Matrix.dftMatrix m p ℓ) = ((Real.sqrt m : ℂ)⁻¹) *
      star (Matrix.dftMatrix m p ⟨((k : ℕ) + (ℓ : ℕ)) % m, Nat.mod_lt _ (NeZero.pos m)⟩) := by
  simpa [mul_comm] using congrArg star (dftMatrix_mul_dftMatrix p k ℓ)

/-- Unitary DFT diagonalization of circular convolution:
`F *ᵥ (w * z) = √m • diag(F *ᵥ w) *ᵥ (F *ᵥ z)`. -/
theorem dftMatrix_mulVec_circConv {m : ℕ} [NeZero m] (w z : Fin m → ℂ) :
    Matrix.dftMatrix m *ᵥ circConv w z = (Real.sqrt m : ℂ) •
      (Matrix.diagonal (Matrix.dftMatrix m *ᵥ w) *ᵥ (Matrix.dftMatrix m *ᵥ z)) := by
  have hsqrt_ne : (Real.sqrt m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos m)))
  ext p; rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, circConv_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm (ℓ : Fin m) : (∑ j : Fin m, Matrix.dftMatrix m p j * (w ℓ * z (modSub j ℓ))) =
      (Real.sqrt m : ℂ) * (Matrix.dftMatrix m p ℓ * w ℓ) *
        ∑ k : Fin m, Matrix.dftMatrix m p k * z k := by
    let e : Fin m ≃ Fin m :=
      ⟨fun j ↦ modSub j ℓ, fun k ↦ modAdd ℓ k, fun j ↦ modAdd_modSub j ℓ, modSub_modAdd_left ℓ⟩
    rw [Fintype.sum_equiv e (fun j ↦ Matrix.dftMatrix m p j * (w ℓ * z (modSub j ℓ)))
      (fun k ↦ Matrix.dftMatrix m p (modAdd ℓ k) * (w ℓ * z k)) fun j ↦ by
        change Matrix.dftMatrix m p j * (w ℓ * z (modSub j ℓ)) =
          Matrix.dftMatrix m p (modAdd ℓ (modSub j ℓ)) * (w ℓ * z (modSub j ℓ))
        rw [modAdd_modSub], Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Matrix.dftMatrix m p (modAdd ℓ k) =
        (Real.sqrt m : ℂ) * (Matrix.dftMatrix m p ℓ * Matrix.dftMatrix m p k) by
      rw [dftMatrix_mul_dftMatrix, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]; rfl]; ring
  change (∑ ℓ : Fin m, ∑ j : Fin m, Matrix.dftMatrix m p j * (w ℓ * z (modSub j ℓ))) = _
  rw [Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ]; simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Row-wise Khatri–Rao matrix `A_{p, (i, j)} = √m * (F * B)_{p, i} * (F * C)_{p, j}`. -/
def blindDeconvKhatriRao {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) : Matrix (Fin m) (M × N) ℂ :=
  Matrix.of fun p ij ↦ (Real.sqrt m : ℂ) * ((Matrix.dftMatrix m * B.map Complex.ofReal) p ij.1) *
    ((Matrix.dftMatrix m * C.map Complex.ofReal) p ij.2)

/-- Definitional expansion of `blindDeconvKhatriRao`. -/
theorem blindDeconvKhatriRao_def {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) :
    blindDeconvKhatriRao B C = Matrix.of fun p ij ↦ (Real.sqrt m : ℂ) *
      ((Matrix.dftMatrix m * B.map Complex.ofReal) p ij.1) *
      ((Matrix.dftMatrix m * C.map Complex.ofReal) p ij.2) := rfl

/-- Entry evaluation of `blindDeconvKhatriRao`. -/
@[simp, grind =]
theorem blindDeconvKhatriRao_apply {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (p : Fin m) (ij : M × N) :
    blindDeconvKhatriRao B C p ij = (Real.sqrt m : ℂ) *
      ((Matrix.dftMatrix m * B.map Complex.ofReal) p ij.1) *
      ((Matrix.dftMatrix m * C.map Complex.ofReal) p ij.2) := rfl

/-- Complex linear lifted blind-deconvolution measurement operator `A : ℂ^{M × N} → ℂ^m`. -/
def blindDeconvOp {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) : Matrix M N ℂ →ₗ[ℂ] (Fin m → ℂ) where
  toFun X p := ∑ i : M, ∑ j : N, blindDeconvKhatriRao B C p (i, j) * X i j
  map_add' X Y := by ext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.smul_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Definitional expansion of `blindDeconvOp`. -/
theorem blindDeconvOp_def {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℂ) :
    blindDeconvOp B C X =
      fun p ↦ ∑ i : M, ∑ j : N, blindDeconvKhatriRao B C p (i, j) * X i j := rfl

/-- Coordinate evaluation of `blindDeconvOp`. -/
@[simp, grind =]
theorem blindDeconvOp_apply {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℂ) (p : Fin m) :
    blindDeconvOp B C X p = ∑ i : M, ∑ j : N, blindDeconvKhatriRao B C p (i, j) * X i j := rfl

/-- The `p`-th complex rank-one measurement matrix `A_p` representing `blindDeconvOp B C X p`. -/
def blindDeconvMeasMatrix {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (p : Fin m) : Matrix M N ℂ :=
  Matrix.of fun i j ↦ star (blindDeconvKhatriRao B C p (i, j))

/-- Entry evaluation of `blindDeconvMeasMatrix`. -/
@[simp, grind =]
theorem blindDeconvMeasMatrix_apply {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (p : Fin m) (i : M) (j : N) :
    blindDeconvMeasMatrix B C p i j = star (blindDeconvKhatriRao B C p (i, j)) := rfl

/-- `blindDeconvMeasMatrix B C p` is `√m • vecMulVec (conj ((FB)_{p,:})) (conj ((FC)_{p,:}))`. -/
theorem blindDeconvMeasMatrix_eq_smul_vecMulVec {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (p : Fin m) :
    blindDeconvMeasMatrix B C p = (Real.sqrt m : ℂ) • Matrix.vecMulVec
      (fun i ↦ star ((Matrix.dftMatrix m * B.map Complex.ofReal) p i))
      (fun j ↦ star ((Matrix.dftMatrix m * C.map Complex.ofReal) p j)) := by
  ext i j
  simp [blindDeconvMeasMatrix, Matrix.vecMulVec_apply, star_mul', Complex.conj_ofReal]; ring

/-- Each measurement matrix `blindDeconvMeasMatrix B C p` has rank at most `1`. -/
theorem rank_blindDeconvMeasMatrix_le {m : ℕ} {M N : Type*} [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (p : Fin m) :
    (blindDeconvMeasMatrix B C p).rank ≤ 1 :=
  (blindDeconvMeasMatrix_eq_smul_vecMulVec B C p) ▸
    (rank_smul_le_self _ _).trans (Matrix.rank_vecMulVec_le _ _)

/-- Rank-one Frobenius inner-product representation: `blindDeconvOp B C X p = ⟪A_p, X⟫_ℂ`. -/
theorem blindDeconvOp_apply_eq_frobenius_inner {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℂ) (p : Fin m) :
    blindDeconvOp B C X p = ⟪blindDeconvMeasMatrix B C p, X⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, blindDeconvOp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [blindDeconvMeasMatrix, RCLike.star_def]

/-- Exact lifting of subspace blind deconvolution:
`F *ᵥ ((B *ᵥ u) * (C *ᵥ v)) = blindDeconvOp B C ((u vᵀ).map Complex.ofReal)`. -/
theorem dftMatrix_mulVec_circConv_subspace_eq_blindDeconvOp
    {m : ℕ} [NeZero m] {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (u : M → ℝ) (v : N → ℝ) :
    Matrix.dftMatrix m *ᵥ circConv (fun j ↦ ((B *ᵥ u) j : ℂ))
        (fun j ↦ ((C *ᵥ v) j : ℂ)) =
      blindDeconvOp B C ((Matrix.vecMulVec u v).map Complex.ofReal) := by
  rw [dftMatrix_mulVec_circConv,
    show (fun j ↦ ((B *ᵥ u) j : ℂ)) = B.map Complex.ofReal *ᵥ (fun i ↦ (u i : ℂ)) by
      ext j; simp [Matrix.mulVec, dotProduct],
    show (fun j ↦ ((C *ᵥ v) j : ℂ)) = C.map Complex.ofReal *ᵥ (fun j ↦ (v j : ℂ)) by
      ext k; simp [Matrix.mulVec, dotProduct]]
  ext p; rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [blindDeconvOp_apply, blindDeconvKhatriRao_apply, Matrix.map_apply,
    Matrix.vecMulVec_apply, Complex.ofReal_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Complex adjoint linear map `A^* : ℂ^m → ℂ^{M × N}` of `blindDeconvOp B C`. -/
def blindDeconvAdjoint {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) : (Fin m → ℂ) →ₗ[ℂ] Matrix M N ℂ where
  toFun z := Matrix.of fun i j ↦ ∑ p : Fin m, star (blindDeconvKhatriRao B C p (i, j)) * z p
  map_add' z₁ z₂ := by ext i j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    ext i j; simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Matrix.smul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Definitional expansion of `blindDeconvAdjoint`. -/
theorem blindDeconvAdjoint_def {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (z : Fin m → ℂ) :
    blindDeconvAdjoint B C z =
      Matrix.of fun i j ↦ ∑ p : Fin m, star (blindDeconvKhatriRao B C p (i, j)) * z p := rfl

/-- Entry evaluation of `blindDeconvAdjoint`. -/
@[simp, grind =]
theorem blindDeconvAdjoint_apply {m : ℕ} {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (z : Fin m → ℂ) (i : M) (j : N) :
    blindDeconvAdjoint B C z i j =
      ∑ p : Fin m, star (blindDeconvKhatriRao B C p (i, j)) * z p := rfl

/-- Euclidean-space wrapper for `blindDeconvOp B C`. -/
def blindDeconvEuclideanOp {m : ℕ} {M N : Type*} [Fintype M] [Fintype N] (B : Matrix (Fin m) M ℝ)
    (C : Matrix (Fin m) N ℝ) : Matrix M N ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun X := WithLp.toLp 2 (blindDeconvOp B C X)
  map_add' X Y := by ext p; simp only [PiLp.add_apply, map_add, Pi.add_apply]
  map_smul' c X := by
    ext p; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, Pi.smul_apply]

/-- Definitional expansion of `blindDeconvEuclideanOp`. -/
theorem blindDeconvEuclideanOp_def {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℂ) :
    blindDeconvEuclideanOp B C X = WithLp.toLp 2 (blindDeconvOp B C X) := rfl

/-- Coordinate evaluation of `blindDeconvEuclideanOp`. -/
@[simp, grind =]
theorem blindDeconvEuclideanOp_apply {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℂ) (p : Fin m) :
    blindDeconvEuclideanOp B C X p = blindDeconvOp B C X p := rfl

/-- Complex Frobenius adjoint identity:
`⟪blindDeconvAdjoint B C z.ofLp, X⟫_ℂ = ⟪z, blindDeconvEuclideanOp B C X⟫_ℂ`. -/
theorem frobenius_inner_blindDeconvAdjoint_left {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ)
    (z : EuclideanSpace ℂ (Fin m)) (X : Matrix M N ℂ) :
    ⟪blindDeconvAdjoint B C z.ofLp, X⟫_ℂ = ⟪z, blindDeconvEuclideanOp B C X⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, PiLp.inner_apply]
  simp only [blindDeconvAdjoint_apply, RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply,
    Finset.sum_mul, blindDeconvEuclideanOp_apply, blindDeconvOp_apply, RCLike.inner_apply',
    Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `LinearMap.adjoint` bridge for `blindDeconvEuclideanOp` via `frobeniusMatrixEquiv`. -/
theorem adjoint_blindDeconvEuclideanOp {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (z : EuclideanSpace ℂ (Fin m)) :
    (frobeniusMatrixEquiv ℂ M N).symm (LinearMap.adjoint
      ((blindDeconvEuclideanOp B C).comp (frobeniusMatrixEquiv ℂ M N).symm.toLinearMap) z) =
      blindDeconvAdjoint B C z.ofLp := by
  apply ext_inner_right ℂ; intro X
  rw [← inner_frobeniusMatrixEquiv, LinearEquiv.apply_symm_apply, LinearMap.adjoint_inner_left,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact (frobenius_inner_blindDeconvAdjoint_left B C z X).symm

/-- Quartic DFT sum identity from `dftMatrix_mul_dftMatrix` and `(Fᴴ * F) = 1`. -/
theorem dftMatrix_quartic_sum_eq_ite {m : ℕ} [NeZero m] (k₁ ℓ₁ k₂ ℓ₂ : Fin m) :
    (∑ p : Fin m, star (Matrix.dftMatrix m p k₁) * star (Matrix.dftMatrix m p ℓ₁) *
        Matrix.dftMatrix m p k₂ * Matrix.dftMatrix m p ℓ₂) =
      if ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = ((k₂ : ℕ) + (ℓ₂ : ℕ)) % m then ((m : ℂ)⁻¹) else 0 := by
  have hinv_sq : ((Real.sqrt m : ℂ)⁻¹) * ((Real.sqrt m : ℂ)⁻¹) = ((m : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m),
      Complex.ofReal_natCast]
  have hterm (p : Fin m) : star (Matrix.dftMatrix m p k₁) * star (Matrix.dftMatrix m p ℓ₁) *
      Matrix.dftMatrix m p k₂ * Matrix.dftMatrix m p ℓ₂ = ((m : ℂ)⁻¹) *
      ((Matrix.dftMatrix m)ᴴ (modAdd k₁ ℓ₁) p * Matrix.dftMatrix m p (modAdd k₂ ℓ₂)) := by
    rw [show star (Matrix.dftMatrix m p k₁) * star (Matrix.dftMatrix m p ℓ₁) *
          Matrix.dftMatrix m p k₂ * Matrix.dftMatrix m p ℓ₂ =
        (star (Matrix.dftMatrix m p k₁) * star (Matrix.dftMatrix m p ℓ₁)) *
          (Matrix.dftMatrix m p k₂ * Matrix.dftMatrix m p ℓ₂) by ring,
      star_dftMatrix_mul_star_dftMatrix, dftMatrix_mul_dftMatrix, ← hinv_sq,
      Matrix.conjTranspose_apply]
    simp only [modAdd]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hunit := congrFun (congrFun (Matrix.dftMatrix_conjTranspose_mul_self m) (modAdd k₁ ℓ₁))
    (modAdd k₂ ℓ₂)
  rw [Matrix.mul_apply, Matrix.one_apply] at hunit; rw [hunit]; simp [modAdd, Fin.ext_iff]

/-- Explicit circular-correlation formula for `(Aᴴ * A)_{(i₁, j₁), (i₂, j₂)}`. -/
theorem conjTranspose_mul_blindDeconvKhatriRao_apply {m : ℕ} [NeZero m]
    {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (ij₁ ij₂ : M × N) :
    ((blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C) ij₁ ij₂ =
      ((∑ k₁ : Fin m, ∑ ℓ₁ : Fin m, ∑ k₂ : Fin m, ∑ ℓ₂ : Fin m,
        if ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = ((k₂ : ℕ) + (ℓ₂ : ℕ)) % m then
          B k₁ ij₁.1 * C ℓ₁ ij₁.2 * B k₂ ij₂.1 * C ℓ₂ ij₂.2 else 0 : ℝ) : ℂ) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [Matrix.mul_apply]
  have hexpand (p : Fin m) : (blindDeconvKhatriRao B C)ᴴ ij₁ p * blindDeconvKhatriRao B C p ij₂ =
      (m : ℂ) * ∑ k₁ : Fin m, ∑ ℓ₁ : Fin m, ∑ k₂ : Fin m, ∑ ℓ₂ : Fin m,
        ((B k₁ ij₁.1 * C ℓ₁ ij₁.2 * B k₂ ij₂.1 * C ℓ₂ ij₂.2 : ℝ) : ℂ) *
          (star (Matrix.dftMatrix m p k₁) * star (Matrix.dftMatrix m p ℓ₁) *
            Matrix.dftMatrix m p k₂ * Matrix.dftMatrix m p ℓ₂) := by
    have hsqrt : (Real.sqrt m : ℂ) * (Real.sqrt m : ℂ) = (m : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.ofReal_natCast]
    rw [show (blindDeconvKhatriRao B C)ᴴ ij₁ p * blindDeconvKhatriRao B C p ij₂ =
        (m : ℂ) * ((∑ k₁ : Fin m, star (Matrix.dftMatrix m p k₁) * (B k₁ ij₁.1 : ℂ)) *
          ((∑ ℓ₁ : Fin m, star (Matrix.dftMatrix m p ℓ₁) * (C ℓ₁ ij₁.2 : ℂ)) *
            ((∑ k₂ : Fin m, Matrix.dftMatrix m p k₂ * (B k₂ ij₂.1 : ℂ)) *
              (∑ ℓ₂ : Fin m, Matrix.dftMatrix m p ℓ₂ * (C ℓ₂ ij₂.2 : ℂ))))) by
      simp only [Matrix.conjTranspose_apply, blindDeconvKhatriRao_apply, Complex.conj_ofReal,
        Matrix.mul_apply, Matrix.map_apply, RCLike.star_def, map_sum, map_mul]; rw [← hsqrt]; ring]
    congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦
      Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
    simp only [Complex.ofReal_mul]; ring
  simp_rw [hexpand, ← Finset.mul_sum]; rw [Finset.sum_comm]
  conv_lhs => enter [2, 2, k₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, 2, k₁, 2, ℓ₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, 2, k₁, 2, ℓ₁, 2, k₂]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, dftMatrix_quartic_sum_eq_ite, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦
    Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  split_ifs <;> [simp only [Complex.ofReal_mul]; simp]; field_simp [hm_ne]

/-- Scaled `m * (1 / m)` form of `conjTranspose_mul_blindDeconvKhatriRao_apply`. -/
theorem conjTranspose_mul_blindDeconvKhatriRao_apply_eq_mul_inv {m : ℕ} [NeZero m]
    {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (ij₁ ij₂ : M × N) :
    ((blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C) ij₁ ij₂ =
      ((m : ℝ) * ∑ k₁ : Fin m, ∑ ℓ₁ : Fin m, ∑ k₂ : Fin m, ∑ ℓ₂ : Fin m,
        B k₁ ij₁.1 * C ℓ₁ ij₁.2 * B k₂ ij₂.1 * C ℓ₂ ij₂.2 *
          (if ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = ((k₂ : ℕ) + (ℓ₂ : ℕ)) % m then
            1 / (m : ℝ) else 0) : ℂ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [conjTranspose_mul_blindDeconvKhatriRao_apply, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦
    Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  split_ifs <;> [field_simp [hm_ne]; simp]

/-- Every entry of `(blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C` is real (`im = 0`). -/
theorem im_conjTranspose_mul_blindDeconvKhatriRao_eq_zero {m : ℕ} [NeZero m]
    {M N : Type*}
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (ij₁ ij₂ : M × N) :
    (((blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C) ij₁ ij₂).im = 0 := by
  rw [conjTranspose_mul_blindDeconvKhatriRao_apply, Complex.ofReal_im]

/-- Real linear normal operator `A^* A : ℝ^{M × N} → ℝ^{M × N}` for blind deconvolution. -/
def blindDeconvNormalReal {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) : Matrix M N ℝ →ₗ[ℝ] Matrix M N ℝ where
  toFun X := Matrix.of fun i₁ j₁ ↦ ∑ i₂ : M, ∑ j₂ : N,
    (∑ k₁ : Fin m, ∑ ℓ₁ : Fin m, ∑ k₂ : Fin m, ∑ ℓ₂ : Fin m,
      if ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = ((k₂ : ℕ) + (ℓ₂ : ℕ)) % m then
        B k₁ i₁ * C ℓ₁ j₁ * B k₂ i₂ * C ℓ₂ j₂ else 0) * X i₂ j₂
  map_add' X Y := by ext i₁ j₁; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i₁ j₁; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- Definitional expansion of `blindDeconvNormalReal`. -/
theorem blindDeconvNormalReal_def {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℝ) :
    blindDeconvNormalReal B C X = Matrix.of fun i₁ j₁ ↦ ∑ i₂ : M, ∑ j₂ : N,
      (∑ k₁ : Fin m, ∑ ℓ₁ : Fin m, ∑ k₂ : Fin m, ∑ ℓ₂ : Fin m,
        if ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = ((k₂ : ℕ) + (ℓ₂ : ℕ)) % m then
          B k₁ i₁ * C ℓ₁ j₁ * B k₂ i₂ * C ℓ₂ j₂ else 0) * X i₂ j₂ := rfl

/-- Entry evaluation of `blindDeconvNormalReal`. -/
@[simp, grind =]
theorem blindDeconvNormalReal_apply {m : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℝ) (i₁ : M) (j₁ : N) :
    blindDeconvNormalReal B C X i₁ j₁ = ∑ i₂ : M, ∑ j₂ : N,
      (∑ k₁ : Fin m, ∑ ℓ₁ : Fin m, ∑ k₂ : Fin m, ∑ ℓ₂ : Fin m,
        if ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = ((k₂ : ℕ) + (ℓ₂ : ℕ)) % m then
          B k₁ i₁ * C ℓ₁ j₁ * B k₂ i₂ * C ℓ₂ j₂ else 0) * X i₂ j₂ := rfl

/-- Circular-convolution inner-product representation of `blindDeconvNormalReal`. -/
theorem blindDeconvNormalReal_apply_eq_circConv {m : ℕ} [NeZero m]
    {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℝ) (i₁ : M) (j₁ : N) :
    blindDeconvNormalReal B C X i₁ j₁ = ∑ i₂ : M, ∑ j₂ : N,
      (∑ r : Fin m, circConv (B.col i₁) (C.col j₁) r *
        circConv (B.col i₂) (C.col j₂) r) * X i₂ j₂ := by
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ congrArg (· * X i₂ j₂) ?_
  symm; simp_rw [circConv_eq_sum_ite, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k₁, 2, ℓ₁]; rw [Finset.sum_comm]
  conv_lhs => enter [2, k₁, 2, ℓ₁, 2, k₂]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦
    Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  rw [Finset.sum_eq_single (modAdd k₁ ℓ₁)]
  · simp only [show ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m = (modAdd k₁ ℓ₁ : ℕ) from rfl, ↓reduceIte,
      Matrix.col_apply, eq_comm]; split_ifs <;> ring
  · exact fun r _ hr ↦ by
      simp [show ((k₁ : ℕ) + (ℓ₁ : ℕ)) % m ≠ (r : ℕ) from fun h ↦ hr (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For real `X`, `A^*(A(X))` agrees with `blindDeconvNormalReal B C X` in `Matrix M N ℂ`. -/
theorem blindDeconvAdjoint_blindDeconvOp_ofReal {m : ℕ} [NeZero m]
    {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℝ) :
    blindDeconvAdjoint B C (blindDeconvOp B C (X.map Complex.ofReal)) =
      (blindDeconvNormalReal B C X).map Complex.ofReal := by
  ext i₁ j₁; simp only [blindDeconvAdjoint_apply, blindDeconvOp_apply, Matrix.map_apply,
    blindDeconvNormalReal_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; conv_lhs => enter [2, i₂]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [show (∑ p : Fin m, star (blindDeconvKhatriRao B C p (i₁, j₁)) *
        (blindDeconvKhatriRao B C p (i₂, j₂) * (X i₂ j₂ : ℂ))) =
      ((blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C) (i₁, j₁) (i₂, j₂) *
        (X i₂ j₂ : ℂ) by
    rw [show ((blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C) (i₁, j₁) (i₂, j₂) =
      ∑ p : Fin m, star (blindDeconvKhatriRao B C p (i₁, j₁)) *
        blindDeconvKhatriRao B C p (i₂, j₂) from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by ring,
    conjTranspose_mul_blindDeconvKhatriRao_apply]; push_cast; rfl

/-- Every entry of `blindDeconvAdjoint B C (blindDeconvOp B C (X.map Complex.ofReal))` has
imaginary part `0`. -/
theorem im_blindDeconvAdjoint_blindDeconvOp_ofReal_eq_zero {m : ℕ} [NeZero m]
    {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ) (X : Matrix M N ℝ) (i : M) (j : N) :
    (blindDeconvAdjoint B C (blindDeconvOp B C (X.map Complex.ofReal)) i j).im = 0 := by
  rw [blindDeconvAdjoint_blindDeconvOp_ofReal, Matrix.map_apply, Complex.ofReal_im]

/-- For lifted measurements `y = F *ᵥ (B u^* * C v^*) = A(u^* (v^*)ᵀ)` and real `X`,
`A^*(A(X) - y)` equals `blindDeconvNormalReal B C (X - u^* (v^*)ᵀ)`. -/
theorem blindDeconvAdjoint_residual_of_lifted {m : ℕ} [NeZero m]
    {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ)
    (uStar : M → ℝ) (vStar : N → ℝ) (X : Matrix M N ℝ) :
    blindDeconvAdjoint B C (blindDeconvOp B C (X.map Complex.ofReal) -
      Matrix.dftMatrix m *ᵥ circConv (fun j ↦ ((B *ᵥ uStar) j : ℂ))
        (fun j ↦ ((C *ᵥ vStar) j : ℂ))) =
      (blindDeconvNormalReal B C (X - Matrix.vecMulVec uStar vStar)).map Complex.ofReal := by
  rw [dftMatrix_mulVec_circConv_subspace_eq_blindDeconvOp, ← map_sub,
    ← blindDeconvAdjoint_blindDeconvOp_ofReal]; congr 2; ext i j; simp

/-- Every entry of `A^*(A(X) - y)` is purely real whenever `X` is real and
`y = F *ᵥ ((B *ᵥ u^*) * (C *ᵥ v^*))`. -/
theorem im_blindDeconvAdjoint_residual_eq_zero {m : ℕ} [NeZero m]
    {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix (Fin m) M ℝ) (C : Matrix (Fin m) N ℝ)
    (uStar : M → ℝ) (vStar : N → ℝ) (X : Matrix M N ℝ) (i : M) (j : N) :
    (blindDeconvAdjoint B C (blindDeconvOp B C (X.map Complex.ofReal) -
      Matrix.dftMatrix m *ᵥ circConv (fun j ↦ ((B *ᵥ uStar) j : ℂ))
        (fun j ↦ ((C *ᵥ vStar) j : ℂ))) i j).im = 0 := by
  rw [blindDeconvAdjoint_residual_of_lifted, Matrix.map_apply, Complex.ofReal_im]

end BlindDeconvolution

/-! ### 3. Concrete Non-Vacuity & Non-Real Measurement / Real Operator Witnesses -/

section Witnesses

/-- Non-vacuity witness for factored rank-one tangent projection on `3 × 2` rank-`1` matrices. -/
theorem exists_factored_lowRankTangentProj_witness :
    ∃ (U : Matrix (Fin 3) (Fin 1) ℝ) (σ : Fin 1 → ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ)
      (a : Fin 1 → Fin 3 → ℝ) (b : Fin 1 → Fin 2 → ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ (U * Matrix.diagonal σ * Vᵀ).rank = 1 ∧
      Matrix.lowRankTangentProj (U * Matrix.diagonal σ * Vᵀ)
        (rankOneMeasurementAdjoint a b z) ≠ 0 := by
  let U : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let σ : Fin 1 → ℝ := ![2]; let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let a : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 1, 0]; let b : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hU : U.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : V.IsOrthonormalCols := (Matrix.isOrthonormalCols_iff).mpr <| by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (U * Matrix.diagonal σ * Vᵀ).rank = 1 :=
    rank_mul_diagonal_mul_transpose_eq_card hU hV fun k ↦ by fin_cases k; simp [σ]
  refine ⟨U, σ, V, a, b, z, hU, hV, hrank, fun h0 ↦ ?_⟩
  rw [lowRankTangentProj_rankOneMeasurementAdjoint_vecMulVec rfl hU hV hrank] at h0
  have h00 := congrFun (congrFun h0 0) 0
  simp only [U, V, a, b, z, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at h00
  norm_num at h00

/-- Non-vacuity witness for blind deconvolution (`m = 3`): `y = F(B u^* * C v^*)` has a non-real
entry `(y 1).im ≠ 0`, yet `Aᴴ * A` and every residual `A^*(A(X) - y)` for real `X` are real. -/
theorem exists_complex_y_real_normal_eq_blindDeconv_witness :
    ∃ (B : Matrix (Fin 3) (Fin 1) ℝ) (C : Matrix (Fin 3) (Fin 1) ℝ)
      (uStar vStar : Fin 1 → ℝ),
      ((Matrix.dftMatrix 3 *ᵥ
        circConv (fun j ↦ ((B *ᵥ uStar) j : ℂ)) (fun j ↦ ((C *ᵥ vStar) j : ℂ))) 1).im ≠ 0 ∧
      (∀ ij₁ ij₂, (((blindDeconvKhatriRao B C)ᴴ * blindDeconvKhatriRao B C) ij₁ ij₂).im = 0) ∧
      (∀ (X : Matrix (Fin 1) (Fin 1) ℝ) (i j : Fin 1),
        (blindDeconvAdjoint B C (blindDeconvOp B C (X.map Complex.ofReal) -
          Matrix.dftMatrix 3 *ᵥ circConv (fun j ↦ ((B *ᵥ uStar) j : ℂ))
            (fun j ↦ ((C *ᵥ vStar) j : ℂ))) i j).im = 0) := by
  let B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![1], ![0]]
  let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let uStar : Fin 1 → ℝ := ![1]; let vStar : Fin 1 → ℝ := ![1]
  refine ⟨B, C, uStar, vStar, ?_, im_conjTranspose_mul_blindDeconvKhatriRao_eq_zero B C,
    im_blindDeconvAdjoint_residual_eq_zero B C uStar vStar⟩
  rw [show circConv (fun j ↦ ((B *ᵥ uStar) j : ℂ)) (fun j ↦ ((C *ᵥ vStar) j : ℂ)) =
      ![0, 1, 0] by ext j; fin_cases j <;>
        simp [circConv_apply, Matrix.mulVec, dotProduct, B, C, uStar, vStar, Fin.sum_univ_three],
    show (Matrix.dftMatrix 3 *ᵥ (![0, 1, 0] : Fin 3 → ℂ)) 1 =
      ((Real.sqrt 3 : ℂ)⁻¹) * Complex.exp (-2 * Real.pi * Complex.I / 3) by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.dftMatrix_apply,
        Fin.isValue, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, mul_one, zero_add,
        Matrix.cons_val, add_zero, Fin.val_one, Nat.cast_one]; congr 2,
    show Complex.exp (-2 * Real.pi * Complex.I / 3) =
      ↑(Real.cos (2 * Real.pi / 3)) - ↑(Real.sin (2 * Real.pi / 3)) * Complex.I by
      rw [show -2 * Real.pi * Complex.I / 3 = ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring,
    show (((Real.sqrt 3 : ℂ)⁻¹) * (↑(Real.cos (2 * Real.pi / 3)) -
        ↑(Real.sin (2 * Real.pi / 3)) * Complex.I)).im =
      -(Real.sqrt 3)⁻¹ * Real.sin (2 * Real.pi / 3) by
      rw [← Complex.ofReal_inv]; simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, Complex.I_re, Complex.I_im]; ring]
  nlinarith [@Real.sin_pos_of_pos_of_lt_pi (2 * Real.pi / 3)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]

end Witnesses

end Papers.arxiv_2103_02356

end
