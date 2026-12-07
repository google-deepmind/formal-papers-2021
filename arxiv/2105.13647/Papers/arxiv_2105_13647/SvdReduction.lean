module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Hyuck Hong, Jaeyong Park, Sung-Jin
   Kim, Junil Choi, "Hybrid Beamforming for Intelligent Reflecting Surface Aided Millimeter Wave
   MIMO Systems", arXiv:2105.13647 (v5), https://arxiv.org/abs/2105.13647, DOI:
   https://doi.org/10.1109/TWC.2022.3157880. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13647.Defs
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# SVD Matrix Factorizations, Semi-Unitary Reductions, and Frobenius Perturbation

This module develops the finite-dimensional matrix SVD factorization, truncated semi-unitary
analog/baseband beamformers, exact SVD spectral efficiency and power identities (Section III.A,
Eqs. (6)–(7)), semi-unitary hybrid beamforming reductions, and Frobenius-norm singular value
perturbation bounds for `arXiv:2105.13647v5`.

## Main declarations

- `exists_matrix_svd`, `svdTruncCols`, `isSemiUnitary_svdTruncCols`,
  `isSemiUnitary_submatrix_castLE`, `optBasebandCombiner`, `optBasebandPrecoder`: complex
  rectangular matrix SVD, column truncation, and optimal SVD baseband combiner/precoder (Eq. (6)).
- `frobeniusNormSq_svd_precoder`, `effectiveChannel_svd_trunc`,
  `spectralEfficiency_svd_eq_waterfillingRate`, `frobeniusNormSq_mul_of_isSemiUnitary`,
  `posDef_conjTranspose_mul_of_isSemiUnitary`, `hybridSpectralEfficiency_eq_of_semiUnitary`:
  precoder power identity, truncated SVD effective channel, exact SVD spectral efficiency, and
  semi-unitary hybrid reductions.
- `toEuclideanLin_mul`, `norm_toEuclideanLin_conjTranspose_le`,
  `sum_sq_singularValueOf_eq_frobeniusNormSq`, `det_one_add_inv_smul_mul_conjTranspose`:
  Euclidean linear map composition, contraction of semi-unitary adjoints, Frobenius identity, and
  Gram determinant factorization.
- `norm_toEuclideanLin_mulVec_le_sqrt_frobeniusNormSq`,
  `abs_singularValueOf_sub_le_sqrt_frobeniusNormSq`,
  `abs_singularValueOf_sq_sub_le_of_frobeniusNormSq`: Frobenius-norm operator and singular value
  perturbation bounds.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2105_13647

/-! ### Part 1: Complex Rectangular SVD on Matrices and Optimal Baseband Beamformers -/

/-- Auxiliary lemma: `LinearMap.toMatrix` of a linear isometry equivalence between two orthonormal
bases has conjugate transpose equal to `LinearMap.toMatrix` of its inverse. -/
private theorem conjTranspose_toMatrix_linearIsometryEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b₁ : OrthonormalBasis ι ℂ E) (b₂ : OrthonormalBasis κ ℂ E) (U : E ≃ₗᵢ[ℂ] E) :
    (LinearMap.toMatrix b₁.toBasis b₂.toBasis (U : E →ₗ[ℂ] E))ᴴ =
      LinearMap.toMatrix b₂.toBasis b₁.toBasis (U.symm : E →ₗ[ℂ] E) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  change conj ⟪b₂ j, U (b₁ i)⟫_ℂ = ⟪b₁ i, U.symm (b₂ j)⟫_ℂ
  rw [inner_conj_symm, ← U.inner_map_map (b₁ i) (U.symm (b₂ j)), U.apply_symm_apply]

/-- Auxiliary lemma: `Matrix.toEuclideanLin H` equals `Matrix.toLin` in standard `EuclideanSpace`
bases. -/
private theorem toEuclideanLin_eq_toLin_basisFun {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (H : Matrix m n ℂ) :
    Matrix.toEuclideanLin H =
      Matrix.toLin (EuclideanSpace.basisFun n ℂ).toBasis
        (EuclideanSpace.basisFun m ℂ).toBasis H := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Complex rectangular singular value decomposition on `Matrix m n ℂ` (Section III.A):
for any `H : Matrix m n ℂ`, there exist unitary matrices `U : Matrix m (Fin (card m)) ℂ` and
`V : Matrix n (Fin (card n)) ℂ` such that `H = U * S * Vᴴ` where `S` has the descending singular
values `singularValueOf H i` along its main diagonal. -/
theorem exists_matrix_svd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (H : Matrix m n ℂ) :
    ∃ (U : Matrix m (Fin (Fintype.card m)) ℂ) (V : Matrix n (Fin (Fintype.card n)) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      H = U * Matrix.of (fun (i : Fin (Fintype.card m)) (j : Fin (Fintype.card n)) ↦
        if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) * Vᴴ := by
  let bM := EuclideanSpace.basisFun m ℂ
  let bN := EuclideanSpace.basisFun n ℂ
  let f : OrthonormalBasis (Fin (Fintype.card m)) ℂ (EuclideanSpace ℂ m) :=
    bM.reindex (Fintype.equivFin m)
  let e : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
    bN.reindex (Fintype.equivFin n)
  obtain ⟨Uop, Vop, hfac⟩ :=
    (Matrix.toEuclideanLin H).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let U : Matrix m (Fin (Fintype.card m)) ℂ :=
    LinearMap.toMatrix f.toBasis bM.toBasis (Uop : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m)
  let V : Matrix n (Fin (Fintype.card n)) ℂ :=
    LinearMap.toMatrix e.toBasis bN.toBasis
      (Vop.symm : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n)
  have hU_conj : Uᴴ = LinearMap.toMatrix bM.toBasis f.toBasis
      (Uop.symm : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) :=
    conjTranspose_toMatrix_linearIsometryEquiv f bM Uop
  have hV_conj : Vᴴ = LinearMap.toMatrix bN.toBasis e.toBasis
      (Vop : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) := by
    ext i j
    simp only [V, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    change conj ⟪bN j, Vop.symm (e i)⟫_ℂ = ⟪e i, Vop (bN j)⟫_ℂ
    rw [inner_conj_symm, ← Vop.inner_map_map (Vop.symm (e i)) (bN j), Vop.apply_symm_apply]
  have hU1 : Uᴴ * U = 1 := by
    rw [hU_conj, ← LinearMap.toMatrix_comp f.toBasis bM.toBasis f.toBasis]
    have hid : (Uop.symm : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) ∘ₗ
        (Uop : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) = LinearMap.id := by
      ext x; simp
    rw [hid, LinearMap.toMatrix_id]
  have hU2 : U * Uᴴ = 1 := by
    rw [hU_conj, ← LinearMap.toMatrix_comp bM.toBasis f.toBasis bM.toBasis]
    have hid : (Uop : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) ∘ₗ
        (Uop.symm : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) = LinearMap.id := by
      ext x; simp
    rw [hid, LinearMap.toMatrix_id]
  have hV1 : Vᴴ * V = 1 := by
    rw [hV_conj, ← LinearMap.toMatrix_comp e.toBasis bN.toBasis e.toBasis]
    have hid : (Vop : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) ∘ₗ
        (Vop.symm : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) = LinearMap.id := by
      ext x; simp
    rw [hid, LinearMap.toMatrix_id]
  have hV2 : V * Vᴴ = 1 := by
    rw [hV_conj, ← LinearMap.toMatrix_comp bN.toBasis e.toBasis bN.toBasis]
    have hid : (Vop.symm : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) ∘ₗ
        (Vop : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) = LinearMap.id := by
      ext x; simp
    rw [hid, LinearMap.toMatrix_id]
  let S : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0
  have hfac' : Matrix.toEuclideanLin H =
      (Uop : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) ∘ₗ
        Matrix.toLin e.toBasis f.toBasis S ∘ₗ
        (Vop : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) := by
    rw [hfac]
    refine congrArg (LinearMap.comp (Uop : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m))
      (congrArg (fun g ↦ g ∘ₗ (Vop : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n))
        (congrArg (Matrix.toLin e.toBasis f.toBasis) ?_))
    ext j i
    simp only [S, Matrix.of_apply, singularValueOf_def]
    split_ifs with h
    · rw [h]; rfl
    · rfl
  refine ⟨U, V, hU1, hU2, hV1, hV2, ?_⟩
  have hmat := congrArg (LinearMap.toMatrix bN.toBasis bM.toBasis) hfac'
  have hLHS : LinearMap.toMatrix bN.toBasis bM.toBasis (Matrix.toEuclideanLin H) = H := by
    rw [toEuclideanLin_eq_toLin_basisFun H, LinearMap.toMatrix_toLin]
  rw [hLHS, LinearMap.toMatrix_comp bN.toBasis f.toBasis bM.toBasis,
    LinearMap.toMatrix_comp bN.toBasis e.toBasis f.toBasis, LinearMap.toMatrix_toLin,
    ← hV_conj] at hmat
  calc H = U * (S * Vᴴ) := hmat
    _ = U * S * Vᴴ := (Matrix.mul_assoc U S Vᴴ).symm

/-- Column truncation `[U]_{:, emb}` selecting a subset of columns of `U` via an embedding `emb`. -/
def svdTruncCols {m r k : Type*} (U : Matrix m r ℂ) (emb : k ↪ r) : Matrix m k ℂ :=
  U.submatrix id emb

theorem svdTruncCols_def {m r k : Type*} (U : Matrix m r ℂ) (emb : k ↪ r) :
    svdTruncCols U emb = U.submatrix id emb := by rfl

@[simp]
theorem svdTruncCols_apply {m r k : Type*} (U : Matrix m r ℂ) (emb : k ↪ r) (i : m) (j : k) :
    svdTruncCols U emb i j = U i (emb j) := by rfl

/-- Selecting columns from a matrix with orthonormal columns (`Uᴴ * U = 1`) via an embedding yields
a semi-unitary matrix. -/
theorem isSemiUnitary_svdTruncCols {m r k : Type*} [Fintype m] [DecidableEq r] [DecidableEq k]
    {U : Matrix m r ℂ} (hU : Uᴴ * U = 1) (emb : k ↪ r) :
    IsSemiUnitary (svdTruncCols U emb) := by
  rw [isSemiUnitary_iff, svdTruncCols_def]
  have hsub : (U.submatrix id emb)ᴴ * U.submatrix id emb = (Uᴴ * U).submatrix emb emb := by
    ext a b
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rw [hsub, hU]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, emb.injective.eq_iff]

/-- Truncating the first `k` columns of a matrix with orthonormal columns (`Uᴴ * U = 1`) yields a
semi-unitary matrix. -/
theorem isSemiUnitary_submatrix_castLE {m : Type*} [Fintype m] {r k : ℕ}
    {U : Matrix m (Fin r) ℂ} (hU : Uᴴ * U = 1) (hk : k ≤ r) :
    IsSemiUnitary (U.submatrix id (Fin.castLE hk)) :=
  isSemiUnitary_svdTruncCols hU (Fin.castLEEmb hk)

/-- Optimal SVD baseband combiner `W_hat_BB = [U]_{:, 1:Ns}` from Eq. (6). -/
def optBasebandCombiner {m : Type*} [Fintype m] {Ns : ℕ}
    (U : Matrix m (Fin (Fintype.card m)) ℂ) (hm : Ns ≤ Fintype.card m) : Matrix m (Fin Ns) ℂ :=
  svdTruncCols U (Fin.castLEEmb hm)

theorem optBasebandCombiner_def {m : Type*} [Fintype m] {Ns : ℕ}
    (U : Matrix m (Fin (Fintype.card m)) ℂ) (hm : Ns ≤ Fintype.card m) :
    optBasebandCombiner U hm = svdTruncCols U (Fin.castLEEmb hm) := by rfl

/-- Optimal SVD baseband precoder `F_hat_BB = [V]_{:, 1:Ns} * diag(√P_ℓ)` from Eq. (6). -/
def optBasebandPrecoder {n : Type*} [Fintype n] {Ns : ℕ}
    (V : Matrix n (Fin (Fintype.card n)) ℂ) (hn : Ns ≤ Fintype.card n) (p : Fin Ns → ℝ) :
    Matrix n (Fin Ns) ℂ :=
  svdTruncCols V (Fin.castLEEmb hn) * Matrix.diagonal (fun ℓ ↦ (Real.sqrt (p ℓ) : ℂ))

theorem optBasebandPrecoder_def {n : Type*} [Fintype n] {Ns : ℕ}
    (V : Matrix n (Fin (Fintype.card n)) ℂ) (hn : Ns ≤ Fintype.card n) (p : Fin Ns → ℝ) :
    optBasebandPrecoder V hn p =
      svdTruncCols V (Fin.castLEEmb hn) * Matrix.diagonal (fun ℓ ↦ (Real.sqrt (p ℓ) : ℂ)) := by
  rfl

/-! ### Part 2: Exact SVD Spectral Efficiency, Power Identity, and Semi-Unitary Reductions -/

/-- Squared Frobenius norm of an SVD precoder `V_s * diag(√p_ℓ)` with semi-unitary `V_s` equals
the total allocated power `∑ ℓ, p ℓ`. -/
theorem frobeniusNormSq_svd_precoder {n : Type*} [Fintype n] {Ns : ℕ}
    {V_s : Matrix n (Fin Ns) ℂ} (hV : IsSemiUnitary V_s) {p : Fin Ns → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) :
    frobeniusNormSq (V_s * Matrix.diagonal (fun ℓ ↦ (Real.sqrt (p ℓ) : ℂ))) = ∑ ℓ, p ℓ := by
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace_conjTranspose_mul]
  let D : Matrix (Fin Ns) (Fin Ns) ℂ := Matrix.diagonal (fun ℓ ↦ (Real.sqrt (p ℓ) : ℂ))
  have h1 : (V_s * D)ᴴ * (V_s * D) = Dᴴ * D := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V_sᴴ V_s,
      (isSemiUnitary_iff V_s).mp hV, Matrix.one_mul]
  rw [h1, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp ℓ)]

/-- Truncating an SVD factorization `H = U * S * Vᴴ` on the left to `rRF` columns and on the right
to `tRF` columns yields the rectangular diagonal matrix of the first `min rRF tRF` singular values
of `H`. -/
theorem effectiveChannel_svd_trunc {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {rRF tRF : ℕ} {H : Matrix m n ℂ} {U : Matrix m (Fin (Fintype.card m)) ℂ}
    {V : Matrix n (Fin (Fintype.card n)) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hH : H = U * Matrix.of (fun (i : Fin (Fintype.card m)) (j : Fin (Fintype.card n)) ↦
      if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) * Vᴴ)
    (hrRF : rRF ≤ Fintype.card m) (htRF : tRF ≤ Fintype.card n) :
    effectiveChannel (svdTruncCols U (Fin.castLEEmb hrRF)) H
        (svdTruncCols V (Fin.castLEEmb htRF)) =
      Matrix.of (fun (i : Fin rRF) (j : Fin tRF) ↦
        if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) := by
  let S : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0
  have hWU : (svdTruncCols U (Fin.castLEEmb hrRF))ᴴ * U =
      (1 : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ).submatrix
        (Fin.castLE hrRF) id := by
    ext i k
    have hmul : ((svdTruncCols U (Fin.castLEEmb hrRF))ᴴ * U) i k =
        (Uᴴ * U) (Fin.castLE hrRF i) k := by
      simp [svdTruncCols_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hmul, hU]; rfl
  have hVV : Vᴴ * svdTruncCols V (Fin.castLEEmb htRF) =
      (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ).submatrix
        id (Fin.castLE htRF) := by
    ext k j
    have hmul : (Vᴴ * svdTruncCols V (Fin.castLEEmb htRF)) k j =
        (Vᴴ * V) k (Fin.castLE htRF j) := by
      simp [svdTruncCols_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [hmul, hV]; rfl
  conv_lhs => rw [effectiveChannel_def, hH]
  calc (svdTruncCols U (Fin.castLEEmb hrRF))ᴴ * (U * S * Vᴴ) *
        svdTruncCols V (Fin.castLEEmb htRF)
      = ((svdTruncCols U (Fin.castLEEmb hrRF))ᴴ * U) * S *
        (Vᴴ * svdTruncCols V (Fin.castLEEmb htRF)) := by
          simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ).submatrix
          (Fin.castLE hrRF) id) * S *
        ((1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ).submatrix
          id (Fin.castLE htRF)) := by
          rw [hWU, hVV]
    _ = Matrix.of (fun (i : Fin rRF) (j : Fin tRF) ↦
          if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
            ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, S, Matrix.of_apply]
          rw [Finset.sum_eq_single (Fin.castLE hrRF i)]
          · simp only [↓reduceIte, Fin.val_castLE]
          · intro x _ hx
            simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact spectral efficiency of the SVD combiner and precoder (Eqs. (6)–(7)):
`W_hat = [U]_{:, 1:Ns}` satisfies `W_hatᴴ W_hat = I` (hence is positive definite) and achieves
`spectralEfficiency σSq H W_hat F_hat = waterfillingRate σSq Ns H p`. -/
theorem spectralEfficiency_svd_eq_waterfillingRate {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Ns : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (hm : Ns ≤ Fintype.card m) (hn : Ns ≤ Fintype.card n)
    {H : Matrix m n ℂ} {U : Matrix m (Fin (Fintype.card m)) ℂ}
    {V : Matrix n (Fin (Fintype.card n)) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hH : H = U * Matrix.of (fun (i : Fin (Fintype.card m)) (j : Fin (Fintype.card n)) ↦
      if (i : ℕ) = (j : ℕ) then (singularValueOf H i : ℂ) else 0) * Vᴴ)
    {p : Fin Ns → ℝ} (hp : ∀ ℓ, 0 ≤ p ℓ) :
    ((optBasebandCombiner U hm)ᴴ * optBasebandCombiner U hm).PosDef ∧
    spectralEfficiency σSq H (optBasebandCombiner U hm) (optBasebandPrecoder V hn p) =
      waterfillingRate σSq Ns H p := by
  have hW_unit : (optBasebandCombiner U hm)ᴴ * optBasebandCombiner U hm = 1 :=
    (isSemiUnitary_iff _).mp (isSemiUnitary_svdTruncCols hU (Fin.castLEEmb hm))
  refine ⟨hW_unit.symm ▸ Matrix.PosDef.one, ?_⟩
  rw [spectralEfficiency_def, hW_unit]
  have hWHV : (optBasebandCombiner U hm)ᴴ * H * svdTruncCols V (Fin.castLEEmb hn) =
      Matrix.diagonal (fun ℓ : Fin Ns ↦ (singularValueOf H ℓ : ℂ)) := by
    have heff := effectiveChannel_svd_trunc hU hV hH hm hn
    rw [optBasebandCombiner_def, ← effectiveChannel_def, heff]
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, hval]
  have hWHF : (optBasebandCombiner U hm)ᴴ * H * optBasebandPrecoder V hn p =
      Matrix.diagonal (fun ℓ : Fin Ns ↦ ((singularValueOf H ℓ * Real.sqrt (p ℓ) : ℝ) : ℂ)) := by
    rw [optBasebandPrecoder_def, ← Matrix.mul_assoc, hWHV, Matrix.diagonal_mul_diagonal]
    congr 1; ext ℓ; push_cast; rfl
  have hgram : ((optBasebandCombiner U hm)ᴴ * H * optBasebandPrecoder V hn p) *
      ((optBasebandCombiner U hm)ᴴ * H * optBasebandPrecoder V hn p)ᴴ =
      Matrix.diagonal (fun ℓ : Fin Ns ↦ ((p ℓ * (singularValueOf H ℓ) ^ 2 : ℝ) : ℂ)) := by
    rw [hWHF, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext ℓ
    simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul]
    congr 1
    calc singularValueOf H ℓ * Real.sqrt (p ℓ) * (singularValueOf H ℓ * Real.sqrt (p ℓ))
        = (Real.sqrt (p ℓ) * Real.sqrt (p ℓ)) * (singularValueOf H ℓ) ^ 2 := by ring
      _ = p ℓ * (singularValueOf H ℓ) ^ 2 := by rw [Real.mul_self_sqrt (hp ℓ)]
  have hinv : ((σSq : ℂ) • (1 : Matrix (Fin Ns) (Fin Ns) ℂ))⁻¹ =
      Matrix.diagonal (fun _ : Fin Ns ↦ ((σSq : ℂ)⁻¹)) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.one_mul, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    ext i j
    simp only [Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne')
    · rfl
  have hmat : (1 : Matrix (Fin Ns) (Fin Ns) ℂ) +
      ((σSq : ℂ) • (1 : Matrix (Fin Ns) (Fin Ns) ℂ))⁻¹ *
        ((optBasebandCombiner U hm)ᴴ * H * optBasebandPrecoder V hn p *
          ((optBasebandCombiner U hm)ᴴ * H * optBasebandPrecoder V hn p)ᴴ) =
      Matrix.diagonal (fun ℓ : Fin Ns ↦
        ((1 + p ℓ / σSq * (singularValueOf H ℓ) ^ 2 : ℝ) : ℂ)) := by
    rw [hinv, hgram, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_add]
    congr 1; ext ℓ
    push_cast
    ring
  rw [hmat, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [Real.logb, Real.log_prod (fun ℓ _ ↦ by
    have hterm : 0 ≤ p ℓ / σSq * (singularValueOf H ℓ) ^ 2 :=
      mul_nonneg (div_nonneg (hp ℓ) hσ.le) (sq_nonneg _)
    linarith)]
  rw [Finset.sum_div, waterfillingRate_def]
  rfl

/-- Right-multiplying a semi-unitary matrix preserves squared Frobenius norm:
`‖F_RF F_BB‖_F^2 = ‖F_BB‖_F^2` when `F_RFᴴ F_RF = I`. -/
theorem frobeniusNormSq_mul_of_isSemiUnitary {t tRF s : Type*} [Fintype t] [Fintype tRF]
    [Fintype s] [DecidableEq tRF] {F_RF : Matrix t tRF ℂ} (hF : IsSemiUnitary F_RF)
    (F_BB : Matrix tRF s ℂ) :
    frobeniusNormSq (F_RF * F_BB) = frobeniusNormSq F_BB := by
  apply Complex.ofReal_injective
  rw [frobeniusNormSq_eq_trace_conjTranspose_mul, frobeniusNormSq_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F_RFᴴ F_RF,
    (isSemiUnitary_iff F_RF).mp hF, Matrix.one_mul]

/-- Left-multiplying by a semi-unitary analog combiner preserves positive definiteness of the
combiner Gram matrix: `((W_RF W_BB)ᴴ (W_RF W_BB)).PosDef ↔ (W_BBᴴ W_BB).PosDef`. -/
theorem posDef_conjTranspose_mul_of_isSemiUnitary {r rRF s : Type*} [Fintype r] [Fintype rRF]
    [DecidableEq rRF] {W_RF : Matrix r rRF ℂ} (hW : IsSemiUnitary W_RF)
    (W_BB : Matrix rRF s ℂ) :
    ((W_RF * W_BB)ᴴ * (W_RF * W_BB)).PosDef ↔ (W_BBᴴ * W_BB).PosDef := by
  have hgram : (W_RF * W_BB)ᴴ * (W_RF * W_BB) = W_BBᴴ * W_BB := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W_RFᴴ W_RF,
      (isSemiUnitary_iff W_RF).mp hW, Matrix.one_mul]
  rw [hgram]

/-- When the analog combiner `W_RF` is semi-unitary (`W_RFᴴ W_RF = I`), the hybrid spectral
efficiency equals the baseband spectral efficiency over `effectiveChannel W_RF H_tot F_RF`. -/
theorem hybridSpectralEfficiency_eq_of_semiUnitary {r t rRF tRF s : Type*}
    [Fintype r] [Fintype t] [Fintype rRF] [Fintype tRF] [Fintype s] [DecidableEq rRF]
    [DecidableEq s] (σSq : ℝ) (H_tot : Matrix r t ℂ)
    {W_RF : Matrix r rRF ℂ} (hW : IsSemiUnitary W_RF) (W_BB : Matrix rRF s ℂ)
    (F_RF : Matrix t tRF ℂ) (F_BB : Matrix tRF s ℂ) :
    hybridSpectralEfficiency σSq H_tot W_RF W_BB F_RF F_BB =
      spectralEfficiency σSq (effectiveChannel W_RF H_tot F_RF) W_BB F_BB := by
  rw [hybridSpectralEfficiency_def, spectralEfficiency_def, spectralEfficiency_def,
    effectiveChannel_def]
  have hWgram : (W_RF * W_BB)ᴴ * (W_RF * W_BB) = W_BBᴴ * W_BB := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W_RFᴴ W_RF,
      (isSemiUnitary_iff W_RF).mp hW, Matrix.one_mul]
  have hchan : (W_RF * W_BB)ᴴ * H_tot * (F_RF * F_BB) =
      W_BBᴴ * (W_RFᴴ * H_tot * F_RF) * F_BB := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hWgram, hchan]

/-! ### Part 3: Euclidean Linear Map Helpers, Frobenius Identity, and Perturbation Bounds -/

/-- `Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B`. -/
theorem toEuclideanLin_mul {m k n : Type*} [Fintype k] [Fintype n]
    [DecidableEq k] [DecidableEq n] (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    Matrix.toEuclideanLin (A * B) =
      Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B :=
  Matrix.toLpLin_mul 2 2 2 A B

/-- `Gᴴ.toEuclideanLin` is a contraction whenever `Gᴴ * G = 1`. -/
theorem norm_toEuclideanLin_conjTranspose_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {G : Matrix m n ℂ} (hG : Gᴴ * G = 1)
    (y : EuclideanSpace ℂ m) :
    ‖Matrix.toEuclideanLin Gᴴ y‖ ≤ 1 * ‖y‖ := by
  have hiso : ∀ z : EuclideanSpace ℂ n, ‖Matrix.toEuclideanLin G z‖ = ‖z‖ := by
    intro z
    have hsq : ‖Matrix.toEuclideanLin G z‖ ^ 2 = ‖z‖ ^ 2 := by
      have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin G (1 : Matrix m m ℂ) z
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        Matrix.mul_one, hG] at hinner
      have hre := congrArg Complex.re hinner
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    nlinarith [norm_nonneg (Matrix.toEuclideanLin G z), norm_nonneg z]
  have hsq : ‖Matrix.toEuclideanLin Gᴴ y‖ ^ 2 ≤ ‖y‖ * ‖Matrix.toEuclideanLin Gᴴ y‖ := by
    have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin Gᴴ (1 : Matrix n n ℂ) y
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.mul_one, Matrix.conjTranspose_conjTranspose] at hinner
    have hmul : Matrix.toEuclideanLin (G * Gᴴ) y =
        Matrix.toEuclideanLin G (Matrix.toEuclideanLin Gᴴ y) := by
      rw [toEuclideanLin_mul]; rfl
    rw [hmul] at hinner
    have hnorm : ‖⟪Matrix.toEuclideanLin Gᴴ y, Matrix.toEuclideanLin Gᴴ y⟫_ℂ‖ =
        ‖Matrix.toEuclideanLin Gᴴ y‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K]
    calc ‖Matrix.toEuclideanLin Gᴴ y‖ ^ 2
        = ‖⟪Matrix.toEuclideanLin Gᴴ y, Matrix.toEuclideanLin Gᴴ y⟫_ℂ‖ := hnorm.symm
      _ = ‖⟪y, Matrix.toEuclideanLin G (Matrix.toEuclideanLin Gᴴ y)⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖y‖ * ‖Matrix.toEuclideanLin G (Matrix.toEuclideanLin Gᴴ y)‖ := norm_inner_le_norm _ _
      _ = ‖y‖ * ‖Matrix.toEuclideanLin Gᴴ y‖ := by rw [hiso]
  rw [one_mul]
  rcases eq_or_lt_of_le (norm_nonneg (Matrix.toEuclideanLin Gᴴ y)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg y
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos

/-- Sum of squared singular values of `F : Matrix n (Fin Ns) ℂ` over `Fin Ns` equals
`frobeniusNormSq F`. -/
theorem sum_sq_singularValueOf_eq_frobeniusNormSq {n : Type*} [Fintype n]
    {Ns : ℕ} (F : Matrix n (Fin Ns) ℂ) :
    ∑ ℓ : Fin Ns, (singularValueOf F ℓ) ^ 2 = frobeniusNormSq F := by
  classical
  obtain ⟨U, V, hU1, _, hV1, _, hF⟩ := exists_matrix_svd F
  let S : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card (Fin Ns))) ℂ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (singularValueOf F i : ℂ) else 0
  apply Complex.ofReal_injective
  conv_rhs => rw [frobeniusNormSq_eq_trace_conjTranspose_mul, hF]
  have htr : ((U * S * Vᴴ)ᴴ * (U * S * Vᴴ)).trace = (Sᴴ * S).trace := by
    calc ((U * S * Vᴴ)ᴴ * (U * S * Vᴴ)).trace
        = (V * Sᴴ * Uᴴ * U * S * Vᴴ).trace := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = (V * (Sᴴ * (Uᴴ * U) * S) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (V * (Sᴴ * S) * Vᴴ).trace := by rw [hU1, Matrix.mul_one]
      _ = (Vᴴ * V * (Sᴴ * S)).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Sᴴ * S).trace := by rw [hV1, Matrix.one_mul]
  rw [htr, Matrix.trace, Complex.ofReal_sum]
  have hdiag : ∀ j : Fin (Fintype.card (Fin Ns)),
      (Sᴴ * S) j j = ((singularValueOf F j ^ 2 : ℝ) : ℂ) := by
    intro j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S, Matrix.of_apply,
      RCLike.star_def]
    by_cases hj : (j : ℕ) < Fintype.card n
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp only [↓reduceIte, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
      · intro i _ hi
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : singularValueOf F j = 0 := by
        rw [singularValueOf_def]
        refine LinearMap.singularValues_of_finrank_le_right _ ?_
        rw [finrank_euclideanSpace]
        exact not_lt.mp hj
      rw [hzero, zero_pow two_ne_zero, Complex.ofReal_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : (i : ℕ) ≠ (j : ℕ) := by omega
      simp [hne]
  simp only [Matrix.diag, hdiag]
  refine (Fintype.sum_equiv (finCongr (Fintype.card_fin Ns))
    (fun j : Fin (Fintype.card (Fin Ns)) ↦ ((singularValueOf F (j : ℕ) ^ 2 : ℝ) : ℂ))
    (fun ℓ : Fin Ns ↦ ((singularValueOf F (ℓ : ℕ) ^ 2 : ℝ) : ℂ))
    fun j ↦ by simp).symm

/-- `det(1 + σSq⁻¹ • (M * Mᴴ))` expressed via the singular values of square matrix
`M : Matrix (Fin Ns) (Fin Ns) ℂ`. -/
theorem det_one_add_inv_smul_mul_conjTranspose {Ns : ℕ} {σSq : ℝ}
    (M : Matrix (Fin Ns) (Fin Ns) ℂ) :
    (1 + ((σSq : ℂ)⁻¹) • (M * Mᴴ)).det =
      ((∏ ℓ : Fin Ns, (1 + (singularValueOf M ℓ) ^ 2 / σSq) : ℝ) : ℂ) := by
  obtain ⟨U, V, hU1, _, hV1, _, hM⟩ := exists_matrix_svd M
  let e : Fin Ns ≃ Fin (Fintype.card (Fin Ns)) := finCongr (Fintype.card_fin Ns).symm
  let U' : Matrix (Fin Ns) (Fin Ns) ℂ := U.submatrix id e
  let V' : Matrix (Fin Ns) (Fin Ns) ℂ := V.submatrix id e
  let D : Matrix (Fin Ns) (Fin Ns) ℂ :=
    Matrix.diagonal (fun ℓ : Fin Ns ↦ (singularValueOf M ℓ : ℂ))
  have hU'_mem : U' ∈ Matrix.unitaryGroup (Fin Ns) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    change (U'ᴴ * U') i j = (1 : Matrix (Fin Ns) (Fin Ns) ℂ) i j
    have : (U'ᴴ * U') i j = (Uᴴ * U) (e i) (e j) := by
      simp [U', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [this, hU1, Matrix.one_apply, Matrix.one_apply]
    simp [e.injective.eq_iff]
  have hU'2 : U' * U'ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU'_mem
  have hV'1 : V'ᴴ * V' = 1 := by
    ext i j
    have : (V'ᴴ * V') i j = (Vᴴ * V) (e i) (e j) := by
      simp [V', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    rw [this, hV1, Matrix.one_apply, Matrix.one_apply]
    simp [e.injective.eq_iff]
  have hM' : M = U' * D * V'ᴴ := by
    ext i j
    rw [hM]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U', V', D,
      Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Equiv.sum_comp e]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hek : ((e k : Fin (Fintype.card (Fin Ns))) : ℕ) = (k : ℕ) := by simp [e]
    have hel : ((e l : Fin (Fintype.card (Fin Ns))) : ℕ) = (l : ℕ) := by simp [e]
    rw [hek, hel]
    by_cases hkl : l = k
    · subst hkl; simp
    · have hne : (l : ℕ) ≠ (k : ℕ) := fun h ↦ hkl (Fin.ext h)
      simp [hkl, hne]
  have hMM : M * Mᴴ =
      U' * Matrix.diagonal (fun ℓ : Fin Ns ↦ (((singularValueOf M ℓ) ^ 2 : ℝ) : ℂ)) * U'ᴴ := by
    calc M * Mᴴ = U' * D * (V'ᴴ * V') * Dᴴ * U'ᴴ := by
            rw [hM', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = U' * (D * Dᴴ) * U'ᴴ := by rw [hV'1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U' * Matrix.diagonal (fun ℓ : Fin Ns ↦ (((singularValueOf M ℓ) ^ 2 : ℝ) : ℂ)) * U'ᴴ := by
            congr 2
            rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
            congr 1; ext ℓ
            simp only [Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
            push_cast; ring
  have h1 : (1 : Matrix (Fin Ns) (Fin Ns) ℂ) + ((σSq : ℂ)⁻¹) • (M * Mᴴ) =
      U' * Matrix.diagonal
        (fun ℓ : Fin Ns ↦ ((1 + (singularValueOf M ℓ) ^ 2 / σSq : ℝ) : ℂ)) * U'ᴴ := by
    rw [hMM]
    let D₂ : Matrix (Fin Ns) (Fin Ns) ℂ :=
      Matrix.diagonal (fun ℓ : Fin Ns ↦ (((singularValueOf M ℓ) ^ 2 : ℝ) : ℂ))
    calc (1 : Matrix (Fin Ns) (Fin Ns) ℂ) + ((σSq : ℂ)⁻¹) • (U' * D₂ * U'ᴴ)
        = U' * (1 : Matrix (Fin Ns) (Fin Ns) ℂ) * U'ᴴ +
          U' * (((σSq : ℂ)⁻¹) • D₂) * U'ᴴ := by
            rw [Matrix.mul_one, hU'2, Matrix.mul_smul, Matrix.smul_mul]
      _ = (U' * ((1 : Matrix (Fin Ns) (Fin Ns) ℂ) + ((σSq : ℂ)⁻¹) • D₂)) * U'ᴴ := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U' * Matrix.diagonal
            (fun ℓ : Fin Ns ↦ ((1 + (singularValueOf M ℓ) ^ 2 / σSq : ℝ) : ℂ)) * U'ᴴ := by
            congr 2
            rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
            congr 1; ext ℓ; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,
    ← Matrix.det_mul, hU'2, Matrix.det_one, one_mul, ← Complex.ofReal_prod]

/-- Euclidean operator norm bound by the Frobenius norm:
`‖Matrix.toEuclideanLin A x‖ ≤ √(‖A‖_F^2) * ‖x‖`. -/
theorem norm_toEuclideanLin_mulVec_le_sqrt_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin A x‖ ≤ Real.sqrt (frobeniusNormSq A) * ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤
      (Real.sqrt (frobeniusNormSq A) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg A), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, frobeniusNormSq_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (Matrix.toEuclideanLin A x).ofLp i = ∑ j : n, A i j * x.ofLp j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hrow]
    calc ‖∑ j : n, A i j * x.ofLp j‖ ^ 2
        ≤ (∑ j : n, ‖A i j * x.ofLp j‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
      _ = (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
            simp only [norm_mul]
      _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Weyl-type Frobenius perturbation bound for singular values:
`|σ_ℓ(A) - σ_ℓ(B)| ≤ √(‖A - B‖_F^2)`. -/
theorem abs_singularValueOf_sub_le_sqrt_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℂ) (ℓ : ℕ) :
    |singularValueOf A ℓ - singularValueOf B ℓ| ≤ Real.sqrt (frobeniusNormSq (A - B)) := by
  rw [singularValueOf_def, singularValueOf_def]
  refine (LinearMap.abs_singularValues_sub_singularValues_le
    (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) ℓ).trans ?_
  rw [← map_sub]
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    (norm_toEuclideanLin_mulVec_le_sqrt_frobeniusNormSq (A - B))

/-- Frobenius perturbation bound for squared singular values:
`|σ_ℓ(A)^2 - σ_ℓ(B)^2| ≤ (σ_ℓ(A) + σ_ℓ(B)) * √(‖A - B‖_F^2)`. -/
theorem abs_singularValueOf_sq_sub_le_of_frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℂ) (ℓ : ℕ) :
    |(singularValueOf A ℓ) ^ 2 - (singularValueOf B ℓ) ^ 2| ≤
      (singularValueOf A ℓ + singularValueOf B ℓ) * Real.sqrt (frobeniusNormSq (A - B)) := by
  rw [sq_sub_sq, abs_mul,
    abs_of_nonneg (add_nonneg (singularValueOf_nonneg A ℓ) (singularValueOf_nonneg B ℓ))]
  exact mul_le_mul_of_nonneg_left (abs_singularValueOf_sub_le_sqrt_frobeniusNormSq A B ℓ)
    (add_nonneg (singularValueOf_nonneg A ℓ) (singularValueOf_nonneg B ℓ))

end Papers.arxiv_2105_13647

end
