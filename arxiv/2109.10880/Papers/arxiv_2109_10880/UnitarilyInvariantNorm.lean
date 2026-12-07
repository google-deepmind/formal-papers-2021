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

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2109_10880.TProdNorms
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# T-Singular Values and Unitarily Invariant T-Product Tensor Norms

T-singular values, unitarily invariant T-product tensor norms via symmetric gauge functions, Ky Fan
`k`-norms, the tensor operator norm, and Schatten `q`-norms (`1 ≤ q`) over `ℝ` and `ℂ`.

## Main declarations
* `tSingVec`, `tSingMax`: sorted T-singular values `λ(tAbs C)` and `‖bcirc C‖`, Fourier block
  characterization, unitary invariance, Weyl bounds, and Loewner monotonicity.
* `tUINorm`: unitarily invariant norm `ρ (tSingVec C)` with unitary invariance, triangle inequality,
  Fan dominance, functional calculus evaluation, continuity, and Loewner monotonicity.
* `kyFanGaugeSeminorm`, `tKyFanNorm`, `tOpNorm`, `schattenGaugeSeminorm`, `tSchattenNorm`: Ky Fan
  `k`-norms, tensor operator norm, and Schatten `q`-norms (`1 ≤ q`).

## Source correspondence (`arXiv:2109.10880v2`, §2.2, lines 583–608)
* `\label{eq:def gauge func and general unitarily invariant norm}`: `tSingVec`, `tSingMax`,
  `tUINorm`, `tUINorm_tAbs`, `tUINorm_tProd_unitary_left`, `tUINorm_tProd_unitary_right`.
* `\label{eq: Ky Fan k norm for tensors}`: `kyFanGaugeSeminorm`, `tKyFanNorm`,
  `tKyFanNorm_eq_sum_tSingVec`, `tOpNorm`, `tOpNorm_eq_tKyFanNorm_one`.
* `\label{eq: Schatten p norm for tensors}`: `schattenGaugeSeminorm`, `tSchattenNorm`,
  `tSchattenNorm_eq_matrix_schattenNorm`, `tSchattenNorm_eq_re_trace_rpow`,
  `tSchattenNorm_one_eq_tKyFanNorm`, `tSchattenNorm_one_eq_spectralTrace_of_isTPSD`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Complex Finset Function Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2109_10880

/-! ### 1. T-Singular Values (`tSingVec`, `tSingMax`) -/

section TSingularValues
variable {p m : ℕ}

/-- Weyl perturbation Lipschitz bound `|λ_i(A) - λ_i(B)| ≤ ‖bcirc (A - B)‖`. -/
theorem abs_tEigVec_sub_le_l2OpNorm {𝕜 : Type*} [RCLike 𝕜] {A B : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hA : IsHermitian A) (hB : IsHermitian B) (i : Fin (p * m)) :
    |hA.tEigVec i - hB.tEigVec i| ≤ ‖bcirc (A - B)‖ := by
  simp only [IsHermitian.tEigVec_def]
  exact (hA.bcirc_isHermitian.abs_eigenvalues₀_sub_le_norm hB.bcirc_isHermitian _).trans_eq
    (by rw [← bcirc_sub])

private lemma blockDiagRect_unitary {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] {𝕜 : Type*} [RCLike 𝕜] (U : ι → Matrix.unitaryGroup α 𝕜) :
    Matrix.blockDiagRect (fun k ↦ (U k : Matrix α α 𝕜)) ∈ Matrix.unitaryGroup (ι × α) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagRect_conjTranspose,
    Matrix.blockDiagRect_mul]
  have hmul : (fun k ↦ (U k : Matrix α α 𝕜) * (U k : Matrix α α 𝕜)ᴴ) = fun _ ↦ 1 := by
    ext k a b; have hk := Matrix.mem_unitaryGroup_iff.mp (U k).property
    rw [Matrix.star_eq_conjTranspose] at hk; rw [hk]
  rw [hmul, Matrix.blockDiagRect_one]

section WithNeZero
variable [NeZero p] {𝕜 : Type*} [RCLike 𝕜]

/-- Decreasing T-singular value vector `Fin (p * m) → ℝ` of `C`, defined as `λ(tAbs C)`. -/
def tSingVec (C : Tensor3D (Fin m) (Fin m) p 𝕜) : Fin (p * m) → ℝ :=
  (isHermitian_tAbs C).tEigVec
theorem tSingVec_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingVec C = (isHermitian_tAbs C).tEigVec := by rw [tSingVec]
/-- `tSingVec C` is antitone (nonincreasing). -/
theorem tSingVec_antitone (C : Tensor3D (Fin m) (Fin m) p 𝕜) : Antitone (tSingVec C) :=
  (isHermitian_tAbs C).tEigVec_antitone
/-- Every T-singular value is nonnegative. -/
theorem tSingVec_nonneg (C : Tensor3D (Fin m) (Fin m) p 𝕜) (i : Fin (p * m)) :
    0 ≤ tSingVec C i := (isHermitian_tAbs C).isTPSD_iff_tEigVec_nonneg.mp (isTPSD_tAbs C) i

/-- `tSingVec C` coincides with the singular values of `(bcirc C).toEuclideanLin`. -/
theorem tSingVec_eq_singularValues_bcirc (C : Tensor3D (Fin m) (Fin m) p 𝕜) (i : Fin (p * m)) :
    tSingVec C i = (bcirc C).toEuclideanLin.singularValues i := by
  let k : Fin (Fintype.card (Fin p × Fin m)) := Fin.cast (by simp [Fintype.card_prod]) i
  have hcongr := congrFun (tHermitianEigenvalues₀Congr (bcirc_tAbs C)
    (isHermitian_tAbs C).bcirc_isHermitian (Matrix.isHermitian_abs (bcirc C))) k
  rw [tSingVec_def, IsHermitian.tEigVec_def]
  change (isHermitian_tAbs C).bcirc_isHermitian.eigenvalues₀ k =
    (bcirc C).toEuclideanLin.singularValues k
  rw [hcongr, ← Matrix.singularValues_toEuclideanLin_eq_eigenvalues₀_abs]

private lemma tSingVec_eq_tEigVec_of_tAbs_eq {C D : Tensor3D (Fin m) (Fin m) p 𝕜}
    (h : tAbs C = D) (hD : IsHermitian D) : tSingVec C = hD.tEigVec := by
  ext i; simp only [tSingVec_def, IsHermitian.tEigVec_def]
  exact congrFun (tHermitianEigenvalues₀Congr (congrArg bcirc h)
    (isHermitian_tAbs C).bcirc_isHermitian hD.bcirc_isHermitian) _

@[simp] theorem tSingVec_zero : tSingVec (0 : Tensor3D (Fin m) (Fin m) p 𝕜) = 0 := by
  ext i; simp [tSingVec_eq_singularValues_bcirc]
theorem tSingVec_smul (c : 𝕜) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingVec (c • C) = ‖c‖ • tSingVec C := by
  ext i; simp [tSingVec_eq_singularValues_bcirc, LinearMap.singularValues_smul]
@[simp] theorem tSingVec_neg (C : Tensor3D (Fin m) (Fin m) p 𝕜) : tSingVec (-C) = tSingVec C := by
  simpa using tSingVec_smul (-1 : 𝕜) C
@[simp] theorem tSingVec_toComplex (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tSingVec (toComplex C) = tSingVec C := by
  have hM := (isHermitian_tAbs C).bcirc_isHermitian
  have hch := (isHermitian_tAbs (toComplex C)).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (hM.map_algebraMap_real (𝕜 := ℂ)) (by rw [← toComplex_tAbs, bcirc_toComplex]; rfl)
  ext i; simp only [tSingVec_def, IsHermitian.tEigVec_def]
  exact congrFun (hch.trans (hM.eigenvalues₀_map_algebraMap_real (𝕜 := ℂ))) _
@[simp] theorem tSingVec_tAbs (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingVec (tAbs C) = tSingVec C :=
  tSingVec_eq_tEigVec_of_tAbs_eq (tAbs_of_isTPSD (isTPSD_tAbs C)) (isHermitian_tAbs C)
/-- For a TPSD tensor `C`, `tSingVec C` equals its T-eigenvalue vector. -/
theorem tSingVec_of_isTPSD {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) :
    tSingVec C = ((isTPSD_def C).mp hC).1.tEigVec :=
  tSingVec_eq_tEigVec_of_tAbs_eq (tAbs_of_isTPSD hC) ((isTPSD_def C).mp hC).1
/-- T-singular values of `tRpow C q` for TPSD `C` and `0 ≤ q`. -/
theorem tSingVec_tRpow {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) {q : ℝ} (hq : 0 ≤ q) :
    tSingVec (tRpow C q) = fun i ↦ (tSingVec C i) ^ q := by
  rw [tSingVec_of_isTPSD (isTPSD_tRpow hC q), tSingVec_of_isTPSD hC, tEigVec_tRpow_nonneg hC hq]

/-- For a Hermitian tensor `C`, `tAbs C = tCfc abs C`. -/
theorem tAbs_eq_tCfc_abs {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tAbs C = tCfc abs C := by
  refine bcirc_injective ?_; rw [bcirc_tAbs, bcirc_tCfc abs hC]
  have hM := hC.bcirc_isHermitian
  have hsq : cfc (abs : ℝ → ℝ) (bcirc C) * cfc (abs : ℝ → ℝ) (bcirc C) = (bcirc C)ᴴ * bcirc C := by
    rw [← cfc_mul (abs : ℝ → ℝ) abs (bcirc C) continuous_abs.continuousOn
      continuous_abs.continuousOn,
      cfc_congr (f := fun x : ℝ ↦ |x| * |x|) (g := fun x ↦ x * x) fun x _ ↦ abs_mul_abs_self x,
      cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) (bcirc C) continuous_id.continuousOn
        continuous_id.continuousOn,
      cfc_id' ℝ (bcirc C) (Matrix.isHermitian_iff_isSelfAdjoint.mp hM), hM.eq]
  exact ((CFC.sqrt_eq_iff _ (CFC.abs (bcirc C))
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg (CFC.abs_nonneg _)).mpr
    (Matrix.abs_mul_self _)).symm.trans ((CFC.sqrt_eq_iff _ (cfc abs (bcirc C))
    (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
    (Matrix.posSemidef_cfc_of_nonneg fun x _ ↦ abs_nonneg x).nonneg).mpr hsq)

/-- For a Hermitian tensor `C`, `tSingVec C = TauCeti.decSort (abs ∘ hC.tEigVec)`. -/
theorem tSingVec_of_isHermitian {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tSingVec C = TauCeti.decSort (abs ∘ hC.tEigVec) :=
  (tSingVec_eq_tEigVec_of_tAbs_eq (tAbs_eq_tCfc_abs hC) (isHermitian_tCfc abs hC)).trans
    (tEigVec_tCfc_eq_decSort_comp abs hC)

/-- T-singular values of a complex tensor equal `TauCeti.decSort` of all `p * m` singular values
of its Fourier frequency blocks `Matrix.blockCirculantFreq C k`. -/
theorem tSingVec_complex_eq_decSort_blockSing (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    tSingVec C = TauCeti.decSort (fun idx : Fin (p * m) ↦
      (Matrix.blockCirculantFreq C (finProdFinEquiv.symm idx).1).toEuclideanLin.singularValues
        (finProdFinEquiv.symm idx).2) := by
  let B := Matrix.blockCirculantFreq C
  let raw : Fin (p * m) → ℝ := fun idx ↦
    (B (finProdFinEquiv.symm idx).1).toEuclideanLin.singularValues (finProdFinEquiv.symm idx).2
  choose U V hUV using fun k : Fin p ↦ Matrix.exists_unitary_mul_diagonal_mul_unitary (B k)
  let Ubd : Matrix.unitaryGroup (Fin p × Fin m) ℂ := ⟨_, blockDiagRect_unitary U⟩
  let Vbd : Matrix.unitaryGroup (Fin p × Fin m) ℂ := ⟨_, blockDiagRect_unitary V⟩
  let K : Matrix.unitaryGroup (Fin p × Fin m) ℂ := ⟨kronDFT p m, kronDFT_mem_unitaryGroup⟩
  let D : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    Matrix.diagonal fun kj ↦ ((B kj.1).toEuclideanLin.singularValues kj.2 : ℂ)
  have hdiag : Matrix.blockDiagRect B = (Ubd : Matrix _ _ ℂ) * D * (Vbd : Matrix _ _ ℂ) := by
    have hD : D = Matrix.blockDiagRect (fun k ↦ Matrix.diagonal fun j : Fin m ↦
        ((B k).toEuclideanLin.singularValues j : ℂ)) := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩; by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂ <;>
        simp [D, Matrix.blockDiagRect_apply, hk, hj]
    change Matrix.blockDiagRect B = Matrix.blockDiagRect (fun k ↦ (U k : Matrix _ _ ℂ)) * D *
      Matrix.blockDiagRect (fun k ↦ (V k : Matrix _ _ ℂ))
    rw [hD, Matrix.blockDiagRect_mul, Matrix.blockDiagRect_mul]; congr 1; funext k; exact hUV k
  have hK : (K : Matrix _ _ ℂ) * bcirc C * ((star K : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) =
      Matrix.blockDiagRect B := by
    simpa [K, Matrix.star_eq_conjTranspose, B] using kronDFT_mul_bcirc_mul_conjTranspose C
  have hsing_eq : (bcirc C).toEuclideanLin.singularValues = D.toEuclideanLin.singularValues := by
    rw [← Matrix.singularValues_toEuclideanLin_unitary_mul _ K,
      ← Matrix.singularValues_toEuclideanLin_mul_unitary _ (star K), hK, hdiag,
      Matrix.singularValues_toEuclideanLin_mul_unitary,
      Matrix.singularValues_toEuclideanLin_unitary_mul]
  let π : Fin (p * m) ≃ Fin p × Fin m := (Tuple.sortDesc raw).trans finProdFinEquiv.symm
  have hanti : Antitone fun k : Fin (p * m) ↦
      ‖((B (π k).1).toEuclideanLin.singularValues (π k).2 : ℂ)‖ := by
    have hnorm : (fun k : Fin (p * m) ↦
        ‖((B (π k).1).toEuclideanLin.singularValues (π k).2 : ℂ)‖) = TauCeti.decSort raw := by
      ext k; rw [Complex.norm_real, Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _),
        TauCeti.decSort_eq_comp_sortDesc]; simp [raw, π]
    rw [hnorm]; exact TauCeti.decSort_antitone raw
  ext i; rw [tSingVec_eq_singularValues_bcirc, hsing_eq, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin p × Fin m) ℂ) _ π hanti i,
    Complex.norm_real, Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _),
    TauCeti.decSort_eq_comp_sortDesc]; simp [B, raw, π]

/-- For real `C`, `tSingVec C` equals `TauCeti.decSort` of all `p * m` singular values of the
Fourier frequency blocks `bcircFreqReal C k`. -/
theorem tSingVec_eq_decSort_blockSing (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tSingVec C = TauCeti.decSort (fun idx : Fin (p * m) ↦
      (bcircFreqReal C (finProdFinEquiv.symm idx).1).toEuclideanLin.singularValues
        (finProdFinEquiv.symm idx).2) := by
  rw [← tSingVec_toComplex C, tSingVec_complex_eq_decSort_blockSing]; simp_rw [bcircFreqReal_def]

/-- Left multiplication by a unitary tensor preserves `tSingVec`. -/
theorem tSingVec_tProd_unitary_left {U C : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tSingVec (tProd U C) = tSingVec C := by
  ext i; simp only [tSingVec_eq_singularValues_bcirc, bcirc_tProd]
  exact congrArg (fun f : ℕ →₀ ℝ ↦ f i) (Matrix.singularValues_toEuclideanLin_unitary_mul
    (bcirc C) ⟨bcirc U, isUnitary_iff_bcirc_mem_unitaryGroup.mp hU⟩)
/-- Right multiplication by a unitary tensor preserves `tSingVec`. -/
theorem tSingVec_tProd_unitary_right {C U : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tSingVec (tProd C U) = tSingVec C := by
  ext i; simp only [tSingVec_eq_singularValues_bcirc, bcirc_tProd]
  exact congrArg (fun f : ℕ →₀ ℝ ↦ f i) (Matrix.singularValues_toEuclideanLin_mul_unitary
    (bcirc C) ⟨bcirc U, isUnitary_iff_bcirc_mem_unitaryGroup.mp hU⟩)
@[simp] theorem tSingVec_tConjTranspose (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingVec (tConjTranspose C) = tSingVec C := by
  ext i; rw [tSingVec_eq_singularValues_bcirc, tSingVec_eq_singularValues_bcirc,
    bcirc_tConjTranspose, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]
@[simp] theorem tSingVec_tTranspose (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tSingVec (tTranspose C) = tSingVec C := by
  rw [← tSingVec_toComplex, toComplex_tTranspose, tSingVec_tConjTranspose, tSingVec_toComplex]

/-- Weyl perturbation Lipschitz bound `|σ_i(A) - σ_i(B)| ≤ ‖bcirc (A - B)‖`. -/
theorem abs_tSingVec_sub_le_l2OpNorm (A B : Tensor3D (Fin m) (Fin m) p 𝕜) (i : Fin (p * m)) :
    |tSingVec A i - tSingVec B i| ≤ ‖bcirc (A - B)‖ := by
  rw [tSingVec_eq_singularValues_bcirc, tSingVec_eq_singularValues_bcirc, Matrix.l2_opNorm_def,
    LinearEquiv.trans_apply, bcirc_sub, map_sub]
  exact LinearMap.abs_singularValues_sub_singularValues_le _ _ i

/-- Continuity of `tSingVec : Tensor3D (Fin m) (Fin m) p 𝕜 → Fin (p * m) → ℝ`. -/
theorem continuous_tSingVec : Continuous (tSingVec (p := p) (m := m) (𝕜 := 𝕜)) := by
  have hb : Continuous (bcirc (α := Fin m) (β := Fin m) (p := p) (R := 𝕜)) :=
    continuous_pi fun ⟨i, a⟩ ↦ continuous_pi fun ⟨j, b⟩ ↦ by
      simp only [bcirc_apply]
      exact (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply (i - j)))
  have hclm := (Matrix.continuous_toEuclideanCLM (ι := Fin p × Fin m) (𝕜 := 𝕜)).comp hb
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun A ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousAt_iff.mp hclm.continuousAt) ε hε
  refine ⟨δ, hδpos, fun {B} hB ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]; refine (abs_tSingVec_sub_le_l2OpNorm A B i).trans_lt ?_
  have hdist : ‖bcirc (A - B)‖ = dist (Matrix.toEuclideanCLM (𝕜 := 𝕜) (bcirc B))
      (Matrix.toEuclideanCLM (𝕜 := 𝕜) (bcirc A)) := by
    rw [dist_comm, dist_eq_norm, ← map_sub, ← bcirc_sub, Matrix.l2_opNorm_def]; rfl
  exact hdist ▸ hδ hB

/-- Monotonicity of T-eigenvalues under the tensor Loewner order `tLe A B`. -/
theorem tEigVec_mono_of_tLe {A B : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsHermitian A)
    (hB : IsHermitian B) (hle : tLe A B) (i : Fin (p * m)) : hA.tEigVec i ≤ hB.tEigVec i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 (Fin.cast (mul_zero p) i)
  · have hn : 0 < Fintype.card (Fin p × Fin m) := by simp [NeZero.pos p, hm]
    let k : Fin (Fintype.card (Fin p × Fin m)) := Fin.cast (by simp [Fintype.card_prod]) i
    let last : Fin (Fintype.card (Fin p × Fin m)) := ⟨_, Nat.sub_lt hn Nat.one_pos⟩
    have hBA : (bcirc (B - A)).PosSemidef := isTPSD_iff_bcirc_posSemidef.mp ((tLe_def A B).mp hle)
    have hadd := hA.bcirc_isHermitian.le_eigenvalues₀_add hBA.isHermitian
      (i := k) (j := last) (k := k) (by dsimp [last]; omega)
    have hcongr := congrFun (tHermitianEigenvalues₀Congr
      (by rw [← bcirc_add, add_sub_cancel])
      (hA.bcirc_isHermitian.add hBA.isHermitian) hB.bcirc_isHermitian) k
    rw [hcongr] at hadd; simp only [IsHermitian.tEigVec_def]
    exact (le_add_of_nonneg_right (hBA.eigenvalues₀_nonneg last)).trans hadd

/-- Monotonicity of T-singular values under `tLe A B` when `A` is TPSD. -/
theorem tSingVec_mono_of_tLe {A B : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A)
    (hle : tLe A B) (i : Fin (p * m)) : tSingVec A i ≤ tSingVec B i := by
  have hB : IsTPSD B := isTPSD_iff_bcirc_posSemidef.mpr (by
    simpa [← bcirc_add] using (isTPSD_iff_bcirc_posSemidef.mp hA).add
      (isTPSD_iff_bcirc_posSemidef.mp ((tLe_def A B).mp hle)))
  rw [tSingVec_of_isTPSD hA, tSingVec_of_isTPSD hB]
  exact tEigVec_mono_of_tLe ((isTPSD_def A).mp hA).1 ((isTPSD_def B).mp hB).1 hle i

/-- Largest T-singular value `σ_max(C) = tSingVec C 0` for `p, m ≠ 0`. -/
def tSingMax [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) : ℝ :=
  tSingVec C ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
theorem tSingMax_def [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingMax C = tSingVec C ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ := by rw [tSingMax]
theorem tSingMax_nonneg [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) : 0 ≤ tSingMax C :=
  tSingVec_nonneg C _
theorem tSingVec_le_tSingMax [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) (i : Fin (p * m)) :
    tSingVec C i ≤ tSingMax C := tSingVec_antitone C (Fin.le_def.mpr (Nat.zero_le _))
/-- `tSingMax C` equals the Euclidean operator norm `‖bcirc C‖`. -/
theorem tSingMax_eq_l2OpNorm [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingMax C = ‖bcirc C‖ := by
  rw [tSingMax_def, tSingVec_eq_singularValues_bcirc, Matrix.l2_opNorm_def,
    LinearEquiv.trans_apply, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
/-- For Hermitian `C`, `tSingMax C` equals `sup_i |hC.tEigVec i|`. -/
theorem tSingMax_of_isHermitian_eq_sup'_abs_tEigVec [NeZero m]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tSingMax C = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hC.tEigVec i|) := by
  rw [tSingMax_def, tSingVec_of_isHermitian hC]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact Finset.le_sup' (fun i ↦ |hC.tEigVec i|) (Finset.mem_univ _)
  · exact TauCeti.le_decSort_zero (abs ∘ hC.tEigVec) (Nat.mul_pos (NeZero.pos p) (NeZero.pos m)) i

end WithNeZero
end TSingularValues

/-! ### 2. Unitarily Invariant Tensor Norms -/

section UnitarilyInvariantNorm
variable {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]

section ExplicitGauge
variable (ρ : Seminorm ℝ (Fin (p * m) → ℝ))

/-- Unitarily invariant tensor norm `‖C‖_ρ = ρ (tSingVec C)`. -/
def tUINorm (C : Tensor3D (Fin m) (Fin m) p 𝕜) : ℝ := ρ (tSingVec C)
theorem tUINorm_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tUINorm ρ C = ρ (tSingVec C) := by rw [tUINorm]
theorem tUINorm_nonneg (C : Tensor3D (Fin m) (Fin m) p 𝕜) : 0 ≤ tUINorm ρ C := apply_nonneg ρ _
@[simp] theorem tUINorm_zero : tUINorm ρ (0 : Tensor3D (Fin m) (Fin m) p 𝕜) = 0 := by
  simp [tUINorm_def]
theorem tUINorm_smul (c : 𝕜) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tUINorm ρ (c • C) = ‖c‖ * tUINorm ρ C := by
  rw [tUINorm_def, tSingVec_smul, map_smul_eq_mul, Real.norm_of_nonneg (norm_nonneg c), tUINorm_def]
@[simp] theorem tUINorm_neg (C : Tensor3D (Fin m) (Fin m) p 𝕜) : tUINorm ρ (-C) = tUINorm ρ C := by
  simp [tUINorm_def]
@[simp] theorem tUINorm_tAbs (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tUINorm ρ (tAbs C) = tUINorm ρ C := by simp [tUINorm_def]
@[simp] theorem tUINorm_toComplex (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tUINorm ρ (toComplex C) = tUINorm ρ C := by simp [tUINorm_def]
@[simp] theorem tUINorm_tConjTranspose (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tUINorm ρ (tConjTranspose C) = tUINorm ρ C := by simp [tUINorm_def]
/-- Left unitary invariance of `tUINorm`. -/
theorem tUINorm_tProd_unitary_left {U C : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tUINorm ρ (tProd U C) = tUINorm ρ C := by
  rw [tUINorm_def, tSingVec_tProd_unitary_left hU, ← tUINorm_def]
/-- Right unitary invariance of `tUINorm`. -/
theorem tUINorm_tProd_unitary_right {C U : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tUINorm ρ (tProd C U) = tUINorm ρ C := by
  rw [tUINorm_def, tSingVec_tProd_unitary_right hU, ← tUINorm_def]
/-- Continuity of `tUINorm ρ` for any seminorm `ρ : Seminorm ℝ (Fin (p * m) → ℝ)`. -/
theorem continuous_tUINorm : Continuous (tUINorm (p := p) (m := m) (𝕜 := 𝕜) ρ) :=
  (continuous_seminorm_fin ρ).comp continuous_tSingVec
/-- Evaluation of `tUINorm ρ` on `tCfc f C` of a Hermitian tensor. -/
theorem tUINorm_tCfc_eq_rho_decSort (f : ℝ → ℝ) {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsHermitian C) :
    tUINorm ρ (tCfc f C) = ρ (TauCeti.decSort (fun i ↦ |f (hC.tEigVec i)|)) := by
  rw [tUINorm_def, tSingVec_of_isHermitian (isHermitian_tCfc f hC),
    tEigVec_tCfc_eq_decSort_comp f hC]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (f ∘ hC.tEigVec)
  have hcomp : abs ∘ TauCeti.decSort (f ∘ hC.tEigVec) = (fun i ↦ |f (hC.tEigVec i)|) ∘ σ := by
    ext i; simp [hσ]
  rw [hcomp, TauCeti.decSort_comp_perm]
/-- Evaluation of `tUINorm ρ (tCfc f C)` when `C` is TPSD and `f ≥ 0` on `[0, ∞)`. -/
theorem tUINorm_tCfc_of_isTPSD_nonneg (f : ℝ → ℝ) {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsTPSD C) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    tUINorm ρ (tCfc f C) = ρ (TauCeti.decSort (f ∘ tSingVec C)) := by
  have hCherm : IsHermitian C := ((isTPSD_def C).mp hC).1
  rw [tUINorm_tCfc_eq_rho_decSort ρ f hCherm, tSingVec_of_isTPSD hC]
  congr 2; ext i; exact abs_of_nonneg (hf _ (hCherm.isTPSD_iff_tEigVec_nonneg.mp hC i))

end ExplicitGauge

/-- Identification of `tUINorm ρ C` with `TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge`. -/
theorem tUINorm_eq_ofIsSymmetricGauge {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tUINorm ρ C = TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge (𝕜 := 𝕜)
      (E := EuclideanSpace 𝕜 (Fin p × Fin m)) (F := EuclideanSpace 𝕜 (Fin p × Fin m))
      ρ hρ (bcirc C).toEuclideanLin := by
  rw [TauCeti.UnitarilyInvariantSeminorm.ofIsSymmetricGauge_apply, tUINorm_def]
  congr 1; ext i; exact tSingVec_eq_singularValues_bcirc C i
/-- Triangle inequality for `tUINorm ρ` when `ρ` is a symmetric gauge seminorm. -/
theorem tUINorm_add_le {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    (A B : Tensor3D (Fin m) (Fin m) p 𝕜) : tUINorm ρ (A + B) ≤ tUINorm ρ A + tUINorm ρ B := by
  rw [tUINorm_eq_ofIsSymmetricGauge hρ, tUINorm_eq_ofIsSymmetricGauge hρ,
    tUINorm_eq_ofIsSymmetricGauge hρ, bcirc_add, map_add]; exact map_add_le_add _ _ _
/-- **Fan dominance**: weak submajorization `tSingVec A ≺_w tSingVec B` implies
`tUINorm ρ A ≤ tUINorm ρ B`. -/
theorem tUINorm_le_of_weaklySubmajorizedBy {ρ : Seminorm ℝ (Fin (p * m) → ℝ)}
    (hρ : ρ.IsSymmetricGauge) {A B : Tensor3D (Fin m) (Fin m) p 𝕜}
    (h : TauCeti.WeaklySubmajorizedBy (tSingVec A) (tSingVec B)) : tUINorm ρ A ≤ tUINorm ρ B :=
  symmetricGauge_le_of_weaklySubmajorizedBy hρ (tSingVec_nonneg A) h
/-- For symmetric gauge `ρ` and Hermitian `C`, `tUINorm ρ (tCfc f C) = ρ (f ∘ hC.tEigVec)`. -/
theorem tUINorm_tCfc_of_isSymmetricGauge {ρ : Seminorm ℝ (Fin (p * m) → ℝ)}
    (hρ : ρ.IsSymmetricGauge) (f : ℝ → ℝ) {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tUINorm ρ (tCfc f C) = ρ (f ∘ hC.tEigVec) := by
  rw [tUINorm_tCfc_eq_rho_decSort ρ f hC, TauCeti.decSort_eq_comp_sortDesc, hρ.map_comp_perm]
  exact hρ.map_abs (f ∘ hC.tEigVec)
/-- Reverse triangle inequality for `tUINorm ρ` when `ρ` is a symmetric gauge. -/
theorem tUINorm_abs_sub_le {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    (A B : Tensor3D (Fin m) (Fin m) p 𝕜) : |tUINorm ρ A - tUINorm ρ B| ≤ tUINorm ρ (A - B) := by
  have h1 := tUINorm_add_le hρ (A - B) B; rw [sub_add_cancel] at h1
  have h2 := tUINorm_add_le hρ (B - A) A; rw [sub_add_cancel, ← neg_sub A B, tUINorm_neg] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
/-- Monotonicity of `tUINorm ρ` under `tLe A B` when `A` is TPSD. -/
theorem tUINorm_mono_of_tLe {ρ : Seminorm ℝ (Fin (p * m) → ℝ)} (hρ : ρ.IsSymmetricGauge)
    {A B : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A) (hle : tLe A B) :
    tUINorm ρ A ≤ tUINorm ρ B :=
  hρ.apply_le_of_abs_le fun i ↦ by
    simpa [abs_of_nonneg (tSingVec_nonneg A i), abs_of_nonneg (tSingVec_nonneg B i)] using
      tSingVec_mono_of_tLe hA hle i

end UnitarilyInvariantNorm

/-! ### 3. Ky Fan `k`-Norm, Operator Norm, and Schatten `q`-Norm -/

section KyFanAndSchatten

private lemma min_finrank_euclideanSpace (r : ℕ) :
    min (Module.finrank ℝ (EuclideanSpace ℝ (Fin r)))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin r))) = r :=
  (min_self _).trans finrank_euclideanSpace_fin

/-- Symmetric gauge seminorm for the Ky Fan `k`-norm on `Fin r → ℝ`. -/
def kyFanGaugeSeminorm (r k : ℕ) : Seminorm ℝ (Fin r → ℝ) :=
  (TauCeti.UnitarilyInvariantSeminorm.kyFan ℝ (EuclideanSpace ℝ (Fin r))
    (EuclideanSpace ℝ (Fin r)) k).gauge.comp
    (LinearMap.funLeft ℝ ℝ (finCongr (min_finrank_euclideanSpace r)))
/-- `kyFanGaugeSeminorm r k` is a symmetric gauge seminorm. -/
theorem isSymmetricGauge_kyFanGaugeSeminorm (r k : ℕ) :
    (kyFanGaugeSeminorm r k).IsSymmetricGauge :=
  (TauCeti.UnitarilyInvariantSeminorm.isSymmetricGauge_gauge _).comp_funLeft _
/-- Explicit prefix-sum evaluation of `kyFanGaugeSeminorm r k x`. -/
theorem kyFanGaugeSeminorm_apply (r k : ℕ) (x : Fin r → ℝ) :
    kyFanGaugeSeminorm r k x = ∑ i : Fin r with i.val < k, TauCeti.decSort (fun j ↦ |x j|) i := by
  let y : Fin r → ℝ := TauCeti.decSort (fun j ↦ |x j|)
  have hy_nn : ∀ i : Fin r, 0 ≤ y i := fun i ↦ by
    change 0 ≤ TauCeti.decSort (fun j ↦ |x j|) i
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact abs_nonneg _
  have hsymm : kyFanGaugeSeminorm r k x = kyFanGaugeSeminorm r k y := by
    have hperm : y = |x| ∘ Tuple.sortDesc |x| := TauCeti.decSort_eq_comp_sortDesc |x|
    rw [← (isSymmetricGauge_kyFanGaugeSeminorm r k).map_abs x, hperm,
      (isSymmetricGauge_kyFanGaugeSeminorm r k).map_comp_perm]
  let N := TauCeti.UnitarilyInvariantSeminorm.kyFan ℝ (EuclideanSpace ℝ (Fin r))
    (EuclideanSpace ℝ (Fin r)) k
  let A : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (Matrix.diagonal y).toEuclideanLin
  have hsing : ∀ j : Fin r, A.singularValues j = y j := fun j ↦ by
    have hanti' : Antitone fun i : Fin r ↦ ‖y ((Equiv.refl (Fin r)) i)‖ := fun i₁ i₂ h ↦ by
      simp only [Equiv.refl_apply, Real.norm_of_nonneg (hy_nn _)]
      exact TauCeti.decSort_antitone _ h
    have hd := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin r) ℝ) y
      (Equiv.refl _) hanti' j
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hd
    simpa [A, Real.norm_of_nonneg (hy_nn j)] using hd
  have heval : kyFanGaugeSeminorm r k y = N A := by
    change N.gauge (y ∘ finCongr (min_finrank_euclideanSpace r)) = N A
    rw [N.map_eq_gauge_singularValues A]
    congr 1; ext i; exact (hsing (finCongr (min_finrank_euclideanSpace r) i)).symm
  rw [hsymm, heval, TauCeti.UnitarilyInvariantSeminorm.kyFan_apply, LinearMap.kyFanSum_def]
  have hzero : ∀ i ∈ Finset.range k, i ∉ Finset.range (min k r) → A.singularValues i = 0 := by
    intro i hi hni; simp only [Finset.mem_range, lt_min_iff, not_and, not_lt] at hi hni
    exact A.singularValues_of_finrank_le (by rw [finrank_euclideanSpace_fin]; exact hni hi)
  have hfilt : (Finset.univ.filter fun i : Fin r ↦ i.val < k) =
      (Finset.univ : Finset (Fin (min k r))).map (Fin.castLEEmb (min_le_right k r)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, lt_min hi i.isLt⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ ↦ by subst hj; exact (lt_min_iff.mp j.isLt).1⟩
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left k r)) hzero,
    ← Fin.sum_univ_eq_sum_range, hfilt, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ hsing (Fin.castLE (min_le_right k r) i)

/-- Symmetric gauge seminorm `‖x‖_q` on `Fin r → ℝ` for `1 ≤ q`. -/
def schattenGaugeSeminorm (r : ℕ) (q : ℝ) (hq : 1 ≤ q) : Seminorm ℝ (Fin r → ℝ) :=
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  (normSeminorm ℝ (PiLp (ENNReal.ofReal q) fun _ : Fin r ↦ ℝ)).comp
    (WithLp.linearEquiv (ENNReal.ofReal q) ℝ (Fin r → ℝ)).symm.toLinearMap
/-- `schattenGaugeSeminorm r q hq` is a symmetric gauge seminorm. -/
theorem isSymmetricGauge_schattenGaugeSeminorm (r : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    (schattenGaugeSeminorm r q hq).IsSymmetricGauge := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  exact Seminorm.isSymmetricGauge_piLp (ι := Fin r) (ENNReal.ofReal q)
/-- Coordinatewise `ℓ^q` formula for `schattenGaugeSeminorm`. -/
theorem schattenGaugeSeminorm_apply (r : ℕ) {q : ℝ} (hq : 1 ≤ q) (x : Fin r → ℝ) :
    schattenGaugeSeminorm r q hq x = (∑ i : Fin r, |x i| ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hqp : 0 < (ENNReal.ofReal q).toReal := by rwa [ENNReal.toReal_ofReal hq0.le]
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  change ‖WithLp.toLp (ENNReal.ofReal q) x‖ = (∑ i : Fin r, |x i| ^ q) ^ (1 / q)
  rw [PiLp.norm_eq_sum hqp, ENNReal.toReal_ofReal hq0.le]; simp only [Real.norm_eq_abs]

section TensorNorms
variable {p m : ℕ} {𝕜 : Type*} [RCLike 𝕜]

section KyFanNorm
variable [NeZero p] (k : ℕ)

/-- Ky Fan `k`-norm of a third-order tensor. -/
def tKyFanNorm (C : Tensor3D (Fin m) (Fin m) p 𝕜) : ℝ :=
  tUINorm (kyFanGaugeSeminorm (p * m) k) C
theorem tKyFanNorm_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k C = tUINorm (kyFanGaugeSeminorm (p * m) k) C := by rw [tKyFanNorm]
/-- Expansion `tKyFanNorm k C = ∑_{i < k} tSingVec C i`. -/
theorem tKyFanNorm_eq_sum_tSingVec (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k C = ∑ i : Fin (p * m) with i.val < k, tSingVec C i := by
  rw [tKyFanNorm_def, tUINorm_def, kyFanGaugeSeminorm_apply]
  have habs : (fun j ↦ |tSingVec C j|) = tSingVec C := funext fun j ↦
    abs_of_nonneg (tSingVec_nonneg C j)
  rw [habs, TauCeti.decSort_eq_self_of_antitone (tSingVec_antitone C)]
@[simp] theorem tKyFanNorm_zero : tKyFanNorm k (0 : Tensor3D (Fin m) (Fin m) p 𝕜) = 0 :=
  tUINorm_zero _
theorem tKyFanNorm_nonneg (C : Tensor3D (Fin m) (Fin m) p 𝕜) : 0 ≤ tKyFanNorm k C :=
  tUINorm_nonneg _ C
/-- Upper bound `tKyFanNorm k C ≤ k * tSingMax C`. -/
theorem tKyFanNorm_le_mul_tSingMax [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k C ≤ (k : ℝ) * tSingMax C := by
  rw [tKyFanNorm_eq_sum_tSingVec]
  have hle : ∑ i : Fin (p * m) with i.val < k, tSingVec C i ≤
      ((Finset.univ.filter fun i : Fin (p * m) ↦ i.val < k).card : ℝ) * tSingMax C := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ _) ↦ tSingVec_le_tSingMax C i
  have hcard : (Finset.univ.filter fun i : Fin (p * m) ↦ i.val < k).card ≤ k := by
    simpa using Finset.card_le_card_of_injOn Fin.val
      (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2) (fun _ _ _ _ h ↦ Fin.ext h)
  exact hle.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (tSingMax_nonneg C))
theorem tKyFanNorm_add_le (A B : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k (A + B) ≤ tKyFanNorm k A + tKyFanNorm k B :=
  tUINorm_add_le (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) A B
theorem tKyFanNorm_smul (c : 𝕜) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k (c • C) = ‖c‖ * tKyFanNorm k C := tUINorm_smul _ c C
theorem tKyFanNorm_of_tLe {A B : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A)
    (hle : tLe A B) : tKyFanNorm k A ≤ tKyFanNorm k B :=
  tUINorm_mono_of_tLe (isSymmetricGauge_kyFanGaugeSeminorm (p * m) k) hA hle
theorem tKyFanNorm_tProd_unitary_left {U C : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tKyFanNorm k (tProd U C) = tKyFanNorm k C := tUINorm_tProd_unitary_left _ hU
theorem tKyFanNorm_tProd_unitary_right {C U : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tKyFanNorm k (tProd C U) = tKyFanNorm k C := tUINorm_tProd_unitary_right _ hU
@[simp] theorem tKyFanNorm_tAbs (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k (tAbs C) = tKyFanNorm k C := tUINorm_tAbs _ C
@[simp] theorem tKyFanNorm_toComplex (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tKyFanNorm k (toComplex C) = tKyFanNorm k C := tUINorm_toComplex _ C
@[simp] theorem tKyFanNorm_tConjTranspose (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k (tConjTranspose C) = tKyFanNorm k C := tUINorm_tConjTranspose _ C

end KyFanNorm

@[simp] theorem tKyFanNorm_zero_left [NeZero p] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm 0 C = 0 := by simp [tKyFanNorm_eq_sum_tSingVec]
/-- `tKyFanNorm 1 C = tSingMax C` when `p, m ≠ 0`. -/
theorem tKyFanNorm_one_eq_tSingMax [NeZero p] [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm 1 C = tSingMax C := by
  rw [tKyFanNorm_eq_sum_tSingVec, tSingMax_def]
  have hfilt : (Finset.univ.filter fun i : Fin (p * m) ↦ i.val < 1) =
      {⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_singleton]
/-- Monotonicity of `tKyFanNorm k C` with respect to `k`. -/
theorem tKyFanNorm_mono_k [NeZero p] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) : tKyFanNorm k₁ C ≤ tKyFanNorm k₂ C := by
  rw [tKyFanNorm_eq_sum_tSingVec, tKyFanNorm_eq_sum_tSingVec]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hk⟩)
    fun i _ _ ↦ tSingVec_nonneg C i

/-- Tensor operator norm `‖C‖ = ‖bcirc C‖` (with `Matrix.Norms.L2Operator`). -/
def tOpNorm (C : Tensor3D (Fin m) (Fin m) p 𝕜) : ℝ := ‖bcirc C‖
theorem tOpNorm_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) : tOpNorm C = ‖bcirc C‖ := by rw [tOpNorm]
/-- The tensor operator norm equals `tSingMax C` when `p, m ≠ 0`. -/
theorem tOpNorm_eq_tSingMax [NeZero p] [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tOpNorm C = tSingMax C := by rw [tOpNorm_def, tSingMax_eq_l2OpNorm]
/-- The tensor operator norm coincides with `tKyFanNorm 1 C`. -/
theorem tOpNorm_eq_tKyFanNorm_one [NeZero p] [NeZero m] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tOpNorm C = tKyFanNorm 1 C := by rw [tOpNorm_eq_tSingMax, tKyFanNorm_one_eq_tSingMax]
theorem tOpNorm_nonneg (C : Tensor3D (Fin m) (Fin m) p 𝕜) : 0 ≤ tOpNorm C :=
  norm_nonneg _
@[simp] theorem tOpNorm_zero : tOpNorm (0 : Tensor3D (Fin m) (Fin m) p 𝕜) = 0 := by
  simp [tOpNorm_def]
theorem tOpNorm_add_le (A B : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tOpNorm (A + B) ≤ tOpNorm A + tOpNorm B := by
  rw [tOpNorm_def, tOpNorm_def, tOpNorm_def, bcirc_add]; exact norm_add_le _ _
theorem tOpNorm_smul (c : 𝕜) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tOpNorm (c • C) = ‖c‖ * tOpNorm C := by rw [tOpNorm_def, tOpNorm_def, bcirc_smul, norm_smul]
/-- Submultiplicativity of `tOpNorm` under T-product. -/
theorem tOpNorm_tProd_le (A B : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tOpNorm (tProd A B) ≤ tOpNorm A * tOpNorm B := by
  rw [tOpNorm_def, tOpNorm_def, tOpNorm_def, bcirc_tProd]; exact Matrix.l2_opNorm_mul _ _

section SchattenNorm
variable [NeZero p] (q : ℝ) (hq : 1 ≤ q)

/-- Schatten `q`-norm of a third-order tensor (`1 ≤ q`). -/
def tSchattenNorm (C : Tensor3D (Fin m) (Fin m) p 𝕜) : ℝ :=
  tUINorm (schattenGaugeSeminorm (p * m) q hq) C
theorem tSchattenNorm_def (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq C = tUINorm (schattenGaugeSeminorm (p * m) q hq) C := by rw [tSchattenNorm]
/-- `tSchattenNorm q hq C` agrees with `Matrix.schattenNorm q (bcirc C)`. -/
theorem tSchattenNorm_eq_matrix_schattenNorm (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq C = Matrix.schattenNorm q (bcirc C) := by
  rw [tSchattenNorm_def, tUINorm_def, schattenGaugeSeminorm_apply, Matrix.schattenNorm_def]
  congr 1; refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i ↦ ?_
  rw [abs_of_nonneg (tSingVec_nonneg C i), tSingVec_eq_singularValues_bcirc]; rfl
/-- Trace-power formula for tensor Schatten norms. -/
theorem tSchattenNorm_eq_re_trace_rpow (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq C = (RCLike.re (spectralTrace (tRpow (tAbs C) q))) ^ (1 / q) := by
  rw [tSchattenNorm_eq_matrix_schattenNorm, Matrix.schattenNorm_eq_re_trace_rpow,
    spectralTrace_def, bcirc_tRpow (isTPSD_tAbs C), bcirc_tAbs]
theorem tSchattenNorm_nonneg (C : Tensor3D (Fin m) (Fin m) p 𝕜) : 0 ≤ tSchattenNorm q hq C :=
  tUINorm_nonneg _ C
@[simp] theorem tSchattenNorm_zero :
    tSchattenNorm q hq (0 : Tensor3D (Fin m) (Fin m) p 𝕜) = 0 := tUINorm_zero _
theorem tSchattenNorm_add_le (A B : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq (A + B) ≤ tSchattenNorm q hq A + tSchattenNorm q hq B :=
  tUINorm_add_le (isSymmetricGauge_schattenGaugeSeminorm (p * m) q hq) A B
theorem tSchattenNorm_smul (c : 𝕜) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq (c • C) = ‖c‖ * tSchattenNorm q hq C := tUINorm_smul _ c C
theorem tSchattenNorm_of_tLe {A B : Tensor3D (Fin m) (Fin m) p 𝕜} (hA : IsTPSD A)
    (hle : tLe A B) : tSchattenNorm q hq A ≤ tSchattenNorm q hq B :=
  tUINorm_mono_of_tLe (isSymmetricGauge_schattenGaugeSeminorm (p * m) q hq) hA hle
theorem tSchattenNorm_tProd_unitary_left {U C : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tSchattenNorm q hq (tProd U C) = tSchattenNorm q hq C := tUINorm_tProd_unitary_left _ hU
theorem tSchattenNorm_tProd_unitary_right {C U : Tensor3D (Fin m) (Fin m) p 𝕜} (hU : IsUnitary U) :
    tSchattenNorm q hq (tProd C U) = tSchattenNorm q hq C := tUINorm_tProd_unitary_right _ hU
@[simp] theorem tSchattenNorm_tAbs (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq (tAbs C) = tSchattenNorm q hq C := tUINorm_tAbs _ C
@[simp] theorem tSchattenNorm_toComplex (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tSchattenNorm q hq (toComplex C) = tSchattenNorm q hq C := tUINorm_toComplex _ C
@[simp] theorem tSchattenNorm_tConjTranspose (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq (tConjTranspose C) = tSchattenNorm q hq C := tUINorm_tConjTranspose _ C

end SchattenNorm

/-- The Schatten `1`-norm equals the full Ky Fan `(p * m)`-norm. -/
theorem tSchattenNorm_one_eq_tKyFanNorm [NeZero p] (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm 1 le_rfl C = tKyFanNorm (p * m) C := by
  rw [tSchattenNorm_def, tUINorm_def, schattenGaugeSeminorm_apply, tKyFanNorm_eq_sum_tSingVec]
  have hfilt : (Finset.univ.filter fun i : Fin (p * m) ↦ i.val < p * m) = Finset.univ := by
    ext i; simp
  rw [hfilt]; simp only [one_div, inv_one, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (tSingVec_nonneg C i)

/-- For TPSD `C`, the Schatten `1`-norm equals `RCLike.re (spectralTrace C)`. -/
theorem tSchattenNorm_one_eq_spectralTrace_of_isTPSD [NeZero p] {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsTPSD C) : tSchattenNorm 1 le_rfl C = RCLike.re (spectralTrace C) := by
  have hrpow1 : tRpow C 1 = C := bcirc_injective (by
    rw [bcirc_tRpow hC 1, CFC.rpow_eq_cfc_real (isTPSD_iff_bcirc_posSemidef.mp hC).nonneg,
      cfc_congr (f := fun x : ℝ ↦ x ^ (1 : ℝ)) (g := id) fun x _ ↦ Real.rpow_one x,
      cfc_id ℝ (bcirc C) (Matrix.isHermitian_iff_isSelfAdjoint.mp
        ((isTPSD_def C).mp hC).1.bcirc_isHermitian)])
  rw [tSchattenNorm_eq_re_trace_rpow 1 le_rfl C, tAbs_of_isTPSD hC, hrpow1]; simp

theorem tSchattenNorm_eq_zero_iff [NeZero p] {q : ℝ} (hq : 1 ≤ q)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} : tSchattenNorm q hq C = 0 ↔ C = 0 := by
  rw [tSchattenNorm_eq_matrix_schattenNorm,
    Matrix.schattenNorm_eq_zero_iff (zero_lt_one.trans_le hq)]
  exact ⟨fun h ↦ bcirc_injective (h.trans bcirc_zero.symm), fun h ↦ by subst h; simp⟩

end TensorNorms
end KyFanAndSchatten

end Papers.arxiv_2109_10880
