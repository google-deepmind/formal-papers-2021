module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogMajorization
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Papers.arxiv_2109_10880.TProdNorms
public import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords
public import TauCeti.LinearAlgebra.ExteriorPower.Coordinates

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Antisymmetric Kronecker Product and Compound Identities for T-Product Tensors

Formalization of `tCompound` for third-order T-product tensors in `arXiv:2109.10880v2`:
* Exterior-power bridge (`\label{sec:Antisymmetric ...}`, L651–677): `tCompound`,
  `tCompoundIdxEquiv`, `tCompound_eq_exteriorPowerCoords`, `tCompound_exteriorPower_ιMulti`,
  `tCompound_clm_eq_exteriorPowerCoords`, `exteriorPower_inner_piEquiv`.
* Properties (`\label{lma:antisymmetric tensor product properties}`, L681–695): items 1–7.
* Multivariate identities (`\label{eq:111-1}`–`\label{eq:111-2}`, L1456–1464) and `ℓ²` norms.

## Formalization Notes
* Line 691 writes `z \in \mathbb{E}` for `z \in \mathbb{C}` (confirmed by Line 717).
* Line 699 writes `\mathfrak{H}^k` for `\mathfrak{H}^{\wedge k}`.
-/

public section
noncomputable section

open Complex Finset Filter Function Matrix Module Topology
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_10880

section Helpers
private def reindexStarAlgEquiv (𝕜 : Type*) [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) : Matrix ι ι 𝕜 ≃⋆ₐ[𝕜] Matrix κ κ 𝕜 where
  toFun := Matrix.reindex e e
  invFun := Matrix.reindex e.symm e.symm
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' M N := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  map_star' _ := by ext; simp

private lemma reindex_exp {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι 𝕜) :
    Matrix.reindex e e (NormedSpace.exp M) = NormedSpace.exp (Matrix.reindex e e M) := by
  let _ : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix κ κ 𝕜) := Matrix.l2OpNormedAlgebraReal
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (reindexStarAlgEquiv 𝕜 e).toRingEquiv.toRingHom
    (continuous_matrix fun i j ↦ continuous_apply_apply (e.symm i) (e.symm j)) M
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι 𝕜)).symm ▸ edist_lt_top _ _)

private lemma reindex_cfc {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (f : ℝ → ℝ) {M : Matrix ι ι 𝕜}
    (hM : M.IsHermitian) : Matrix.reindex e e (cfc f M) = cfc f (Matrix.reindex e e M) := by
  let φ : Matrix ι ι 𝕜 →⋆ₐ[ℝ] Matrix κ κ 𝕜 :=
    (reindexStarAlgEquiv 𝕜 e).toStarAlgHom.restrictScalars ℝ
  have hM' : (Matrix.reindex e e M).IsHermitian := by
    ext i j; simpa using congr_fun (congr_fun hM.eq (e.symm i)) (e.symm j)
  exact StarAlgHom.map_cfc (R := ℝ) (S := ℝ) φ f M
    ((hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn f)
    (continuous_matrix fun i j ↦ continuous_apply_apply (e.symm i) (e.symm j))
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hM) (Matrix.isHermitian_iff_isSelfAdjoint.mp hM')

private lemma cfc_unitary_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : Type*}
    [RCLike 𝕜] (f : ℝ → ℝ) (d : ι → ℝ) {U : Matrix ι ι 𝕜} (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    cfc f (U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) =
      U * Matrix.diagonal (fun i ↦ (f (d i) : 𝕜)) * Uᴴ := by
  have hD : (Matrix.diagonal fun i ↦ (d i : 𝕜)).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [h, Ne.symm]
  have hdiag : ∀ (g : ι → 𝕜) (j : ι), (Matrix.diagonal g).toEuclideanLin
      ((EuclideanSpace.basisFun ι 𝕜).toBasis j) = g j • (EuclideanSpace.basisFun ι 𝕜).toBasis j :=
    fun g j ↦ by
      apply WithLp.ofLp_injective 2; ext i
      rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, WithLp.ofLp_smul,
        Pi.smul_apply, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul]
      by_cases h : i = j <;> simp [h]
  have hcfcD : cfc f (Matrix.diagonal fun i ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i ↦ (f (d i) : 𝕜) := Matrix.toEuclideanLin.injective <|
    (EuclideanSpace.basisFun ι 𝕜).toBasis.ext fun j ↦ by
      rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hdiag _ j), hdiag]
  let φ := (Unitary.conjStarAlgAut ℝ (Matrix ι ι 𝕜) ⟨U, hU⟩).toStarAlgHom
  have hUh : (U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
  change cfc f (φ (Matrix.diagonal fun i ↦ (d i : 𝕜))) = _
  rw [← StarAlgHom.map_cfc (R := ℝ) (S := ℝ) φ f _
    ((hD.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn f)
    ((continuous_const.mul continuous_id).mul continuous_const)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hD) (Matrix.isHermitian_iff_isSelfAdjoint.mp hUh),
    hcfcD]; rfl

private lemma compoundMatrix_unitary_conj_diagonal {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (k : ℕ)
    [DecidableEq (Fin k ↪o Fin N)] (U : Matrix (Fin N) (Fin N) 𝕜) (d : Fin N → 𝕜) :
    Matrix.compoundMatrix k (U * Matrix.diagonal d * Uᴴ) = Matrix.compoundMatrix k U *
      Matrix.diagonal (fun I : Fin k ↪o Fin N ↦ ∏ i : Fin k, d (I i)) *
      (Matrix.compoundMatrix k U)ᴴ := by
  rw [Matrix.compoundMatrix_mul, Matrix.compoundMatrix_mul, ← Matrix.compoundMatrix_conjTranspose,
    Matrix.compoundMatrix_diagonal]

private lemma compoundMatrix_rpow_of_posSemidef {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} (k : ℕ)
    [DecidableEq (Fin k ↪o Fin N)] {M : Matrix (Fin N) (Fin N) 𝕜} (hM : M.PosSemidef) (q : ℝ) :
    Matrix.compoundMatrix k (M ^ q) = (Matrix.compoundMatrix k M) ^ q := by
  let U : Matrix (Fin N) (Fin N) 𝕜 := hM.isHermitian.eigenvectorUnitary
  have hU := hM.isHermitian.eigenvectorUnitary.2; let d := hM.isHermitian.eigenvalues
  have hspec : M = U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    have h0 := hM.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
  rw [CFC.rpow_eq_cfc_real hM.nonneg, CFC.rpow_eq_cfc_real (hM.compoundMatrix_posSemidef k).nonneg]
  conv_lhs => rw [hspec, cfc_unitary_conj_diagonal _ _ hU, compoundMatrix_unitary_conj_diagonal,
    show (fun I : Fin k ↪o Fin N ↦ ∏ i : Fin k, ((d (I i) ^ q : ℝ) : 𝕜)) =
      fun I ↦ (((∏ i : Fin k, d (I i)) ^ q : ℝ) : 𝕜) from funext fun I ↦ by
        rw [← RCLike.ofReal_prod, Real.finsetProd_rpow _ _ (fun i _ ↦ hM.eigenvalues_nonneg _) q]]
  conv_rhs => rw [hspec, compoundMatrix_unitary_conj_diagonal,
    show (fun I : Fin k ↪o Fin N ↦ ∏ i : Fin k, (d (I i) : 𝕜)) =
      fun I ↦ ((∏ i : Fin k, d (I i) : ℝ) : 𝕜) from
        funext fun I ↦ (RCLike.ofReal_prod Finset.univ fun i ↦ d (I i)).symm,
    cfc_unitary_conj_diagonal _ _ (Matrix.compoundMatrix_mem_unitaryGroup k hU)]

private lemma exp_smul_cfc_log_unitary_conj_diagonal {N : Type*} [Fintype N] [DecidableEq N]
    (z : ℂ) (d : N → ℝ) {U : Matrix N N ℂ} (hU : U ∈ Matrix.unitaryGroup N ℂ) :
    NormedSpace.exp (z • cfc Real.log (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ)) =
      U * Matrix.diagonal (fun i ↦ NormedSpace.exp (z * (Real.log (d i) : ℂ))) * Uᴴ := by
  let Uu : Matrix.unitaryGroup N ℂ := ⟨U, hU⟩
  have hU_inv : U⁻¹ = Uᴴ := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self Uu)
  have hcfc : cfc Real.log (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i ↦ (Real.log (d i) : ℂ)) * Uᴴ := by
    simpa using cfc_unitary_conj_diagonal (𝕜 := ℂ) Real.log d hU
  rw [show z • cfc Real.log (U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i ↦ z * (Real.log (d i) : ℂ)) * U⁻¹ from by
        rw [hcfc, hU_inv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl,
    Matrix.exp_conj _ _ (Unitary.isUnit_coe (U := Uu)), Matrix.exp_diagonal, hU_inv,
    show NormedSpace.exp (fun i ↦ z * (Real.log (d i) : ℂ)) =
      fun i ↦ NormedSpace.exp (z * (Real.log (d i) : ℂ)) from funext (Pi.coe_exp _)]

private lemma compoundMatrix_exp_smul_cfc_log {N : ℕ} (k : ℕ) [DecidableEq (Fin k ↪o Fin N)]
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosDef) (z : ℂ) :
    Matrix.compoundMatrix k (NormedSpace.exp (z • cfc Real.log M)) =
      NormedSpace.exp (z • cfc Real.log (Matrix.compoundMatrix k M)) := by
  let U : Matrix (Fin N) (Fin N) ℂ := hM.isHermitian.eigenvectorUnitary
  have hU := hM.isHermitian.eigenvectorUnitary.2; let d := hM.isHermitian.eigenvalues
  have hspec : M = U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Uᴴ := by
    have h0 := hM.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
  conv_lhs => rw [hspec, exp_smul_cfc_log_unitary_conj_diagonal z d hU,
    compoundMatrix_unitary_conj_diagonal,
    show (fun I : Fin k ↪o Fin N ↦
        ∏ i : Fin k, NormedSpace.exp (z * (Real.log (d (I i)) : ℂ))) =
      fun I ↦ NormedSpace.exp (z * (Real.log (∏ i : Fin k, d (I i)) : ℂ)) from funext fun I ↦ by
        rw [← NormedSpace.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
          ← Real.log_prod fun i _ ↦ (hM.eigenvalues_pos (I i)).ne']]
  conv_rhs => rw [hspec, compoundMatrix_unitary_conj_diagonal,
    show (fun I : Fin k ↪o Fin N ↦ ∏ i : Fin k, (d (I i) : ℂ)) =
      fun I ↦ ((∏ i : Fin k, d (I i) : ℝ) : ℂ) from
        funext fun I ↦ (Complex.ofReal_prod Finset.univ fun i ↦ d (I i)).symm,
    exp_smul_cfc_log_unitary_conj_diagonal z _ (Matrix.compoundMatrix_mem_unitaryGroup k hU)]

private lemma continuous_compoundMatrix {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {N : ℕ} (k : ℕ) : Continuous (Matrix.compoundMatrix k :
      Matrix (Fin N) (Fin N) R → Matrix (Fin k ↪o Fin N) (Fin k ↪o Fin N) R) := by
  refine continuous_matrix fun I J ↦ ?_
  simp only [Matrix.compoundMatrix_apply]
  exact Continuous.matrix_det (continuous_matrix fun a b ↦ continuous_apply_apply (I a) (J b))

private lemma l2_opNorm_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Subsingleton.elim M 0]
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self,
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self]
    have hmap : (M.map Complex.ofReal)ᴴ * M.map Complex.ofReal = (Mᴴ * M).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hG := Matrix.isHermitian_conjTranspose_mul_self M
    have hch := (Matrix.isHermitian_conjTranspose_mul_self
      (M.map Complex.ofReal)).eigenvalues₀_eq_of_charpoly_eq
        (hG.map_algebraMap_real (𝕜 := ℂ)) (by rw [hmap]; rfl)
    exact (congr_fun hch _).trans (congr_fun (hG.eigenvalues₀_map_algebraMap_real (𝕜 := ℂ)) _)
end Helpers

/-! ### 1. Antisymmetric Tensor Product (`tCompound`) and Exterior-Power Coordinates -/

section TCompoundCore
variable {p m : ℕ}

/-- The `k`-th antisymmetric Kronecker / compound matrix `tCompound k A`. -/
def tCompound {R : Type*} [CommRing R] (k : ℕ) (A : Tensor3D (Fin m) (Fin m) p R) :
    Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) R :=
  Matrix.compoundMatrix k (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A))

/-- Definitional unfolding of `tCompound`. -/
theorem tCompound_def {R : Type*} [CommRing R] (k : ℕ) (A : Tensor3D (Fin m) (Fin m) p R) :
    tCompound k A = Matrix.compoundMatrix k
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A)) := by rw [tCompound]

/-- Entrywise minor formula for `tCompound`. -/
@[simp] theorem tCompound_apply {R : Type*} [CommRing R] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p R) (I J : Fin k ↪o Fin (p * m)) :
    tCompound k A I J =
      ((Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A)).submatrix I J).det := by
  rw [tCompound_def, Matrix.compoundMatrix_apply]

/-- The `k`-th compound of `tIdentity` is `1`. -/
@[simp] theorem tCompound_one [NeZero p] {R : Type*} [CommRing R] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] :
    tCompound k (tIdentity (α := Fin m) (p := p) (R := R)) = 1 := by
  rw [tCompound_def, bcirc_tIdentity, show Matrix.reindex finProdFinEquiv finProdFinEquiv
      (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) R) = 1 from by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      finProdFinEquiv.symm.apply_eq_iff_eq], Matrix.compoundMatrix_one]

/-- Entrywise real-to-complex embedding `toComplex` commutes with `tCompound`. -/
@[simp] theorem tCompound_toComplex (k : ℕ) (A : Tensor3D (Fin m) (Fin m) p ℝ) :
    (tCompound k A).map Complex.ofReal = tCompound k (toComplex A) := by
  ext I J; rw [Matrix.map_apply, tCompound_apply, tCompound_apply, bcirc_toComplex]
  change Complex.ofRealHom _ = _; rw [RingHom.map_det]; rfl

/-- Canonical bijection `(Fin k ↪o Fin (p * m)) ≃ Fin ((p * m).choose k)`. -/
def tCompoundIdxEquiv (p m k : ℕ) : (Fin k ↪o Fin (p * m)) ≃ Fin ((p * m).choose k) :=
  Set.powersetCard.ofFinEmbEquiv.trans (Set.powersetCard.finChooseEquiv (p * m) k)

/-- Matrix equivalence between `tCompound k A` and `LinearMap.exteriorPowerCoords k`. -/
theorem tCompound_eq_exteriorPowerCoords {R : Type*} [CommRing R] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p R) :
    Matrix.reindex (tCompoundIdxEquiv p m k) (tCompoundIdxEquiv p m k) (tCompound k A) =
      LinearMap.toMatrix' ((Matrix.toLin'
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A))).exteriorPowerCoords k) := by
  ext s t
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, tCompound_apply, LinearMap.toMatrix'_apply,
    LinearMap.exteriorPowerCoords_single_apply, ← Matrix.det_transpose]
  congr 1; ext i l
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.toLin'_apply, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, tCompoundIdxEquiv,
    Equiv.symm_trans_apply]

/-- Operator equivalence between `tCompound k A` and `LinearMap.exteriorPowerCoords k`. -/
theorem toLin'_tCompound_eq_exteriorPowerCoords {R : Type*} [CommRing R] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p R) : Matrix.toLin'
      (Matrix.reindex (tCompoundIdxEquiv p m k) (tCompoundIdxEquiv p m k) (tCompound k A)) =
    (Matrix.toLin'
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A))).exteriorPowerCoords k := by
  rw [tCompound_eq_exteriorPowerCoords, Matrix.toLin'_toMatrix']

/-- On decomposable exterior vectors `X₁ ∧ ⋯ ∧ Xₖ`, `tCompound k A` acts factorwise. -/
theorem tCompound_exteriorPower_ιMulti {R : Type*} [CommRing R] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p R) (X : Fin k → Fin (p * m) → R) :
    Matrix.toLin' (Matrix.reindex (tCompoundIdxEquiv p m k) (tCompoundIdxEquiv p m k)
        (tCompound k A)) (exteriorPower.piEquiv R (p * m) k (exteriorPower.ιMulti R k X)) =
      exteriorPower.piEquiv R (p * m) k (exteriorPower.ιMulti R k fun i ↦
        (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A)) *ᵥ X i) := by
  rw [toLin'_tCompound_eq_exteriorPowerCoords, LinearMap.exteriorPowerCoords_piEquiv]
  exact congrArg (exteriorPower.piEquiv R (p * m) k) (DFunLike.congr_fun
    (exteriorPower.map_comp_ιMulti
      (Matrix.toLin' (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A)))) X)

/-- Continuous-linear-operator correspondence with `ContinuousLinearMap.exteriorPowerCoords k`. -/
theorem tCompound_clm_eq_exteriorPowerCoords {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p 𝕜) :
    let g := (Matrix.toLin'
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A))).toContinuousLinearMap
    (Matrix.toLin' (Matrix.reindex (tCompoundIdxEquiv p m k) (tCompoundIdxEquiv p m k)
        (tCompound k A))).toContinuousLinearMap = g.exteriorPowerCoords k := by
  dsimp only; apply ContinuousLinearMap.coe_injective
  rw [ContinuousLinearMap.coe_exteriorPowerCoords]
  exact toLin'_tCompound_eq_exteriorPowerCoords k A

/-- Gram inner-product compatibility on `⋀[ℝ]^k (EuclideanSpace ℝ (Fin (p * m)))`. -/
theorem exteriorPower_inner_piEquiv (k : ℕ) (x y : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin (p * m)))) :
    @inner ℝ _ _ x y = ∑ s : Fin ((p * m).choose k),
      exteriorPower.piEquiv ℝ (p * m) k
        (exteriorPower.map k (EuclideanSpace.equiv (Fin (p * m)) ℝ).toLinearMap x) s *
      exteriorPower.piEquiv ℝ (p * m) k
        (exteriorPower.map k (EuclideanSpace.equiv (Fin (p * m)) ℝ).toLinearMap y) s := by
  let b := (EuclideanSpace.basisFun (Fin (p * m)) ℝ).exteriorPower k
  let e := (EuclideanSpace.equiv (Fin (p * m)) ℝ).toLinearMap
  have hcoord : ∀ (t : Set.powersetCard (Fin (p * m)) k)
      (z : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin (p * m)))),
      ((Pi.basisFun ℝ (Fin (p * m))).exteriorPower k).repr (exteriorPower.map k e z) t =
        b.toBasis.repr z t := fun t z ↦ DFunLike.congr_fun (by
    refine b.toBasis.ext fun u ↦ ?_
    rw [LinearMap.comp_apply, Basis.coord_apply, Basis.coord_apply, Basis.repr_self,
      OrthonormalBasis.toBasis_exteriorPower, exteriorPower.basis_apply]
    change ((Pi.basisFun ℝ (Fin (p * m))).exteriorPower k).repr (exteriorPower.map k e
      (exteriorPower.ιMulti_family ℝ k (EuclideanSpace.basisFun (Fin (p * m)) ℝ).toBasis u)) t =
      Finsupp.single u 1 t
    rw [← Function.comp_apply (f := ⇑(exteriorPower.map k e)), exteriorPower.map_comp_ιMulti_family,
      show e ∘ (EuclideanSpace.basisFun (Fin (p * m)) ℝ).toBasis = Pi.basisFun ℝ (Fin (p * m))
        from by ext i j; simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm],
      ← exteriorPower.basis_apply, Basis.repr_self] :
      (((Pi.basisFun ℝ (Fin (p * m))).exteriorPower k).coord t).comp (exteriorPower.map k e) =
        b.toBasis.coord t) z
  have hrepr : ∀ (z : ⋀[ℝ]^k (EuclideanSpace ℝ (Fin (p * m)))) (s : Fin ((p * m).choose k)),
      exteriorPower.piEquiv ℝ (p * m) k (exteriorPower.map k e z) s =
        b.repr z ((Set.powersetCard.finChooseEquiv (p * m) k).symm s) := fun z s ↦ by
    rw [exteriorPower.piEquiv_apply, hcoord, OrthonormalBasis.coe_toBasis_repr_apply]
  dsimp only [e] at hrepr; simp_rw [hrepr]
  rw [← b.repr.inner_map_map x y, PiLp.inner_apply,
    Equiv.sum_comp (Set.powersetCard.finChooseEquiv (p * m) k).symm
      (fun t ↦ (b.repr x).ofLp t * (b.repr y).ofLp t)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]
end TCompoundCore

/-! ### 2. Properties of Antisymmetric Tensor Products -/

section TCompoundProperties
variable {p m : ℕ}

/-- Item 1 (Hermitian adjoint): `(tCompound k A)ᴴ = tCompound k (tConjTranspose A)`. -/
@[simp] theorem tCompound_conjTranspose {R : Type*} [CommRing R] [StarRing R] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p R) : (tCompound k A)ᴴ = tCompound k (tConjTranspose A) := by
  rw [tCompound_def, tCompound_def, Matrix.compoundMatrix_conjTranspose, bcirc_tConjTranspose]; rfl

/-- Item 1 (transpose): `(tCompound k A)ᵀ = tCompound k (tTranspose A)`. -/
@[simp] theorem tCompound_transpose {R : Type*} [CommRing R] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p R) : (tCompound k A)ᵀ = tCompound k (tTranspose A) := by
  ext I J; rw [Matrix.transpose_apply, tCompound_apply, tCompound_apply, bcirc_tTranspose,
    ← Matrix.det_transpose]; congr 1

/-- Item 2 (multiplicativity): `tCompound k (tProd A B) = tCompound k A * tCompound k B`. -/
@[simp] theorem tCompound_mul {R : Type*} [CommRing R] (k : ℕ)
    (A B : Tensor3D (Fin m) (Fin m) p R) :
    tCompound k (tProd A B) = tCompound k A * tCompound k B := by
  rw [tCompound_def, tCompound_def, tCompound_def, bcirc_tProd, ← Matrix.compoundMatrix_mul]
  congr 1; ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl).symm

/-- Item 3 (continuity): `A ↦ tCompound k A` is continuous on `Tensor3D (Fin m) (Fin m) p R`. -/
theorem continuous_tCompound {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (k : ℕ) : Continuous (tCompound k : Tensor3D (Fin m) (Fin m) p R →
      Matrix (Fin k ↪o Fin (p * m)) (Fin k ↪o Fin (p * m)) R) :=
  (continuous_compoundMatrix (N := p * m) k).comp <|
    (continuous_matrix fun i j ↦
      continuous_apply_apply (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)).comp <|
    continuous_matrix fun ⟨i, a⟩ ⟨j, b⟩ ↦ by
      simp only [bcirc_apply]; exact (continuous_apply_apply a b).comp (continuous_apply (i - j))

/-- Item 3 (norm convergence): `‖bcirc (A i - B)‖ → 0` implies
`‖tCompound k (A i) - tCompound k B‖ → 0`. -/
theorem tendsto_tCompound {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {F : Filter ι} (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))]
    {A : ι → Tensor3D (Fin m) (Fin m) p 𝕜} {B : Tensor3D (Fin m) (Fin m) p 𝕜}
    (h : Tendsto (fun i ↦ ‖bcirc (A i - B)‖) F (𝓝 0)) :
    Tendsto (fun i ↦ ‖tCompound k (A i) - tCompound k B‖) F (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp <|
    ((continuous_compoundMatrix (N := p * m) k).comp (continuous_matrix fun i j ↦
      continuous_apply_apply _ _ :
      Continuous (reindexStarAlgEquiv 𝕜
        (finProdFinEquiv (m := p) (n := m))))).continuousAt.tendsto.comp
    (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [bcirc_sub] using h))

/-- Item 4 (positivity): if `C` is TPSD, then `tCompound k C` is positive semidefinite. -/
theorem posSemidef_tCompound [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) : (tCompound k C).PosSemidef := by
  rw [tCompound_def]
  exact ((isTPSD_iff_bcirc_posSemidef.mp hC).submatrix
    finProdFinEquiv.symm).compoundMatrix_posSemidef k

/-- Item 4 (strict positivity): if `C` is TPD, then `tCompound k C` is positive definite. -/
theorem posDef_tCompound [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C) : (tCompound k C).PosDef := by
  rw [tCompound_def]
  exact ((isTPD_iff_bcirc_posDef.mp hC).submatrix
    finProdFinEquiv.symm.injective).compoundMatrix_posDef k

/-- Item 4 (real powers): for TPSD `C` and `q : ℝ`,
`tCompound k (tRpow C q) = (tCompound k C) ^ q`. -/
theorem tCompound_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C)
    (q : ℝ) : tCompound k (tRpow C q) = (tCompound k C) ^ q := by
  have hM := isTPSD_iff_bcirc_posSemidef.mp hC
  have hMe : (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc C)).PosSemidef :=
    hM.submatrix finProdFinEquiv.symm
  rw [tCompound_def, tCompound_def, bcirc_tRpow hC q, show Matrix.reindex finProdFinEquiv
      finProdFinEquiv ((bcirc C) ^ q) =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc C)) ^ q from by
    rw [CFC.rpow_eq_cfc_real hM.nonneg, CFC.rpow_eq_cfc_real hMe.nonneg]
    exact reindex_cfc finProdFinEquiv (fun x : ℝ ↦ x ^ q) hM.isHermitian,
    compoundMatrix_rpow_of_posSemidef k hMe q]

/-- Continuous dependence of `q ↦ tCompound k (tRpow C q)` for TPD tensors `C`. -/
theorem continuous_tCompound_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPD C) :
    Continuous fun q : ℝ ↦ tCompound k (tRpow C q) := by
  classical
  simp_rw [tCompound_tRpow k hC.isTPSD]
  exact (posDef_tCompound k hC).continuous_const_rpow

section AbsTCompound
attribute [local instance] Classical.decEq

/-- Item 5 (modulus): `CFC.abs (tCompound k A) = tCompound k (tAbs A)`. -/
@[simp] theorem abs_tCompound [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (A : Tensor3D (Fin m) (Fin m) p 𝕜) :
    CFC.abs (tCompound k A) = tCompound k (tAbs A) := by
  have hgram : IsTPSD (tProd (tConjTranspose A) A) := by
    rw [isTPSD_iff_bcirc_posSemidef, bcirc_tProd, bcirc_tConjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self (bcirc A)
  have hsq : CFC.sqrt ((tCompound k A)ᴴ * tCompound k A) = CFC.abs (tCompound k A) :=
    (CFC.sqrt_eq_iff ((tCompound k A)ᴴ * tCompound k A) (CFC.abs (tCompound k A))
      (Matrix.posSemidef_conjTranspose_mul_self (tCompound k A)).nonneg
      (CFC.abs_nonneg (tCompound k A))).mpr (Matrix.abs_mul_self (tCompound k A))
  rw [← hsq, CFC.sqrt_eq_rpow, tCompound_conjTranspose, ← tCompound_mul,
    ← tCompound_tRpow k hgram (1 / 2 : ℝ), ← tAbs_eq_tRpow_half]

end AbsTCompound

/-- Item 6 (complex powers): for complex TPD `E` and `z : ℂ`,
`tCompound k (tCpow E z) = NormedSpace.exp (z • cfc Real.log (tCompound k E))`. -/
theorem tCompound_tCpow [NeZero p] (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))]
    {E : Tensor3D (Fin m) (Fin m) p ℂ} (hE : IsTPD E) (z : ℂ) :
    tCompound k (tCpow E z) = NormedSpace.exp (z • cfc Real.log (tCompound k E)) := by
  have hM := isTPD_iff_bcirc_posDef.mp hE
  have hMe : (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc E)).PosDef :=
    hM.submatrix finProdFinEquiv.symm.injective
  rw [tCompound_def, tCompound_def, bcirc_tCpow ((isTPD_def E).mp hE).1 z,
    reindex_exp finProdFinEquiv, show Matrix.reindex finProdFinEquiv finProdFinEquiv
      (z • cfc Real.log (bcirc E)) = z • cfc Real.log (Matrix.reindex finProdFinEquiv
        finProdFinEquiv (bcirc E)) from by
      rw [← reindex_cfc finProdFinEquiv Real.log hM.isHermitian]; ext i j; simp,
    compoundMatrix_exp_smul_cfc_log k hMe z]

/-- Item 6 for real TPD tensors `E`. -/
theorem tCompound_tCpowReal [NeZero p] (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))]
    {E : Tensor3D (Fin m) (Fin m) p ℝ} (hE : IsTPD E) (z : ℂ) : tCompound k (tCpowReal E z) =
    NormedSpace.exp (z • cfc Real.log (tCompound k (toComplex E))) := by
  rw [tCpowReal_def, tCompound_tCpow k (isTPD_toComplex_iff.mpr hE) z]

/-- Item 7 (spectral norm): for `k ≤ p * m`, `‖tCompound k E‖` equals the product of the `k`
largest singular values of `E`. -/
theorem l2_opNorm_tCompound [NeZero p] {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : k ≤ p * m) [DecidableEq (Fin k ↪o Fin (p * m))]
    (E : Tensor3D (Fin m) (Fin m) p 𝕜) :
    ‖tCompound k E‖ = ∏ j : Fin k, (isHermitian_tAbs E).tEigVec (Fin.castLE hk j) := by
  have hM : (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc (tAbs E))).PosSemidef :=
    (isTPSD_iff_bcirc_posSemidef.mp (isTPSD_tAbs E)).submatrix finProdFinEquiv.symm
  rw [← Matrix.norm_abs, abs_tCompound, tCompound_def, hM.l2_opNorm_compoundMatrix hk]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have heq := tHermitianEigenvalues₀Reindex (isHermitian_tAbs E).bcirc_isHermitian finProdFinEquiv
    (Fin.castLE (by rw [Fintype.card_fin]; exact hk) j)
  rw [IsHermitian.tEigVec_def]; exact heq.trans (congrArg _ (Fin.ext rfl))
end TCompoundProperties

/-! ### 3. Multivariate Compound Identities -/

section MultivariateCompound
variable {p m n : ℕ}

private lemma tEigVec_tAbs_of_isTPSD [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A) (j : Fin (p * m)) :
    (isHermitian_tAbs A).tEigVec j = ((isTPSD_def A).mp hA).1.tEigVec j := by
  have hch := (isHermitian_tAbs A).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    ((isTPSD_def A).mp hA).1.bcirc_isHermitian (by rw [tAbs_of_isTPSD hA])
  simpa [IsHermitian.tEigVec_def] using congr_fun hch _

/-- `tCompound k` sends `foldl tProd tIdentity` to `List.prod`. -/
theorem tCompound_foldl_tProd [NeZero p] {R : Type*} [CommRing R] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] (l : List (Tensor3D (Fin m) (Fin m) p R)) :
    tCompound k (l.foldl tProd tIdentity) = (l.map (tCompound k)).prod := by
  have haux : ∀ (xs : List (Tensor3D (Fin m) (Fin m) p R)) (acc : Tensor3D (Fin m) (Fin m) p R),
      tCompound k (xs.foldl tProd acc) = tCompound k acc * (xs.map (tCompound k)).prod := fun xs ↦
    xs.recOn (fun acc ↦ by simp) fun a l ih acc ↦ by simp [List.foldl_cons, ih, mul_assoc]
  simpa using haux l tIdentity

/-- Multivariate compound identity (`\label{eq:111-1}`, TPSD real-power form). -/
theorem tCompound_tRpow_tAbs_prod_tRpow [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] (C : Fin n → Tensor3D (Fin m) (Fin m) p 𝕜)
    (hC : ∀ i, IsTPSD (C i)) (θ q : ℝ) :
    tCompound k (tRpow (tAbs ((List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity))
        q) = (CFC.abs ((List.ofFn fun i : Fin n ↦ (tCompound k (C i)) ^ θ).prod)) ^ q := by
  rw [tCompound_tRpow k (isTPSD_tAbs _) q, ← abs_tCompound, tCompound_foldl_tProd, List.map_ofFn]
  exact congrArg (fun xs ↦ (CFC.abs xs) ^ q)
    (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ tCompound_tRpow k (hC i) θ)))

/-- Multivariate compound identity (`\label{eq:111-2}`, general complex exponents). -/
theorem tCompound_tAbs_prod_tCpow [NeZero p] (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℂ) (hC : ∀ i, IsTPD (C i)) (z : Fin n → ℂ) :
    tCompound k (tAbs ((List.ofFn fun i : Fin n ↦ tCpow (C i) (z i)).foldl tProd tIdentity)) =
      CFC.abs ((List.ofFn fun i : Fin n ↦
        NormedSpace.exp (z i • cfc Real.log (tCompound k (C i)))).prod) := by
  rw [← abs_tCompound, tCompound_foldl_tProd, List.map_ofFn]
  exact congrArg CFC.abs (congrArg List.prod (congrArg List.ofFn
    (funext fun i ↦ tCompound_tCpow k (hC i) (z i))))

/-- Multivariate compound identity (`\label{eq:111-1}`, complexified Hirschman-strip form). -/
theorem tCompound_tRpow_tAbs_prod_tRpow_complex [NeZero p] (k : ℕ)
    [DecidableEq (Fin k ↪o Fin (p * m))] (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ)
    (hC : ∀ i, IsTPD (C i)) (θ q : ℝ) :
    tCompound k (toComplex (tRpow (tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) q)) =
      (CFC.abs ((List.ofFn fun i : Fin n ↦
        NormedSpace.exp ((θ : ℂ) • cfc Real.log (tCompound k (toComplex (C i))))).prod)) ^ q := by
  have hfold : ∀ (xs : List (Tensor3D (Fin m) (Fin m) p ℝ)) (acc : Tensor3D (Fin m) (Fin m) p ℝ),
      toComplex (xs.foldl tProd acc) = (xs.map toComplex).foldl tProd (toComplex acc) := fun xs ↦
    xs.recOn (fun _ ↦ rfl) fun a l ih acc ↦ by simp [List.foldl_cons, ih, toComplex_tProd]
  rw [toComplex_tRpow (isTPSD_tAbs _) q, toComplex_tAbs, tCompound_tRpow k (isTPSD_tAbs _) q,
    hfold, toComplex_tIdentity, List.map_ofFn,
    show List.ofFn (toComplex ∘ fun i : Fin n ↦ tRpow (C i) θ) =
      List.ofFn fun i : Fin n ↦ tCpow (toComplex (C i)) (θ : ℂ) from
        congrArg List.ofFn (funext fun i ↦ (tCpow_ofReal (hC i) θ).symm),
    tCompound_tAbs_prod_tCpow k (fun i ↦ toComplex (C i))
      (fun i ↦ isTPD_toComplex_iff.mpr (hC i)) (fun _ ↦ (θ : ℂ))]

/-- Spectral norm of `∏ exp ((1 + i t) • log (tCompound k (toComplex C_i)))`. -/
theorem l2_opNorm_prod_exp_one_add_mul_I [NeZero p] {k : ℕ}
    (hk : k ≤ p * m) [DecidableEq (Fin k ↪o Fin (p * m))]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ) (hC : ∀ i, IsTPD (C i)) (t : ℝ) :
    ‖(List.ofFn fun i : Fin n ↦ NormedSpace.exp ((1 + (t : ℂ) * Complex.I) •
          cfc Real.log (tCompound k (toComplex (C i))))).prod‖ =
      ∏ j : Fin k, (isHermitian_tAbs ((List.ofFn fun i : Fin n ↦
        tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity)).tEigVec
          (Fin.castLE hk j) := by
  let P := (List.ofFn fun i : Fin n ↦
    tCpow (toComplex (C i)) (1 + (t : ℂ) * Complex.I)).foldl tProd tIdentity
  rw [← Matrix.norm_abs, ← tCompound_tAbs_prod_tCpow k (fun i ↦ toComplex (C i))
    (fun i ↦ isTPD_toComplex_iff.mpr (hC i)) (fun _ ↦ 1 + (t : ℂ) * Complex.I),
    l2_opNorm_tCompound (𝕜 := ℂ) hk (tAbs P)]
  exact Finset.prod_congr rfl fun j _ ↦ tEigVec_tAbs_of_isTPSD (isTPSD_tAbs P) _

/-- Spectral norm identity at `z = θ > 0` linking `‖H(θ)‖ ^ (1 / θ)` to `|∏ C_i^θ|^{1/θ}`
(`\label{eq:111-1}` + Item 7). -/
theorem l2_opNorm_prod_exp_real_rpow [NeZero p] {k : ℕ}
    (hk : k ≤ p * m) [DecidableEq (Fin k ↪o Fin (p * m))]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ) (hC : ∀ i, IsTPD (C i))
    {θ : ℝ} (hθ : 0 < θ) :
    ‖(List.ofFn fun i : Fin n ↦ NormedSpace.exp ((θ : ℂ) •
        cfc Real.log (tCompound k (toComplex (C i))))).prod‖ ^ (1 / θ) =
      ∏ j : Fin k, (isHermitian_tRpow (isTPSD_tAbs ((List.ofFn fun i : Fin n ↦
        tRpow (C i) θ).foldl tProd tIdentity)) (1 / θ)).tEigVec (Fin.castLE hk j) := by
  let P := (List.ofFn fun i : Fin n ↦ tRpow (C i) θ).foldl tProd tIdentity
  let Hθ := (List.ofFn fun i : Fin n ↦
    NormedSpace.exp ((θ : ℂ) • cfc Real.log (tCompound k (toComplex (C i))))).prod
  change ‖Hθ‖ ^ (1 / θ) = _
  rw [← Matrix.norm_abs Hθ, ← Matrix.norm_rpow_of_pos (Matrix.posSemidef_abs Hθ)
    (one_div_pos.mpr hθ), ← tCompound_tRpow_tAbs_prod_tRpow_complex k C hC θ (1 / θ),
    ← tCompound_toComplex, l2_opNorm_map_ofReal, l2_opNorm_tCompound hk (tRpow (tAbs P) (1 / θ))]
  exact Finset.prod_congr rfl fun j _ ↦ tEigVec_tAbs_of_isTPSD (isTPSD_tRpow (isTPSD_tAbs P) _) _

/-- On the imaginary axis `z = i t`, the strip product of `tCompound` exponentials has `ℓ²`
operator norm at most `1`. -/
theorem l2_opNorm_prod_exp_imag_le_one (k : ℕ) [DecidableEq (Fin k ↪o Fin (p * m))]
    (C : Fin n → Tensor3D (Fin m) (Fin m) p ℝ) (t : ℝ) :
    ‖(List.ofFn fun i : Fin n ↦ NormedSpace.exp (((t : ℂ) * Complex.I) •
        cfc Real.log (tCompound k (toComplex (C i))))).prod‖ ≤ 1 := by
  have hmem : (List.ofFn fun i : Fin n ↦ NormedSpace.exp (((t : ℂ) * Complex.I) •
      cfc Real.log (tCompound k (toComplex (C i))))).prod ∈
      Matrix.unitaryGroup (Fin k ↪o Fin (p * m)) ℂ := by
    refine list_prod_mem fun X hX ↦ ?_
    rcases List.mem_ofFn.mp hX with ⟨i, rfl⟩
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hL : (cfc Real.log (tCompound k (toComplex (C i)))).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.cfc
    have hconj : (((t : ℂ) * Complex.I) • cfc Real.log (tCompound k (toComplex (C i))))ᴴ =
        -(((t : ℂ) * Complex.I) • cfc Real.log (tCompound k (toComplex (C i)))) := by
      rw [Matrix.conjTranspose_smul, hL.eq, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_smul]
    rw [← Matrix.exp_conjTranspose, hconj]; simp
  rw [← mul_one (List.ofFn _).prod, CStarRing.norm_coe_unitary_mul ⟨_, hmem⟩]
  exact Matrix.l2_opNorm_one_le
end MultivariateCompound

end Papers.arxiv_2109_10880
