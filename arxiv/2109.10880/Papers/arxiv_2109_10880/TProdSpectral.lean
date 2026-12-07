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

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Matrix.LogMajorization
public import Papers.arxiv_2109_10880.TProdCore

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# T-Product Traces, T-Eigenvalues, T-Determinant, and T-Eigenvalue Decomposition

Spectral theory of symmetric and Hermitian third-order T-product tensors on
`Tensor3D (Fin m) (Fin m) p` via Kronecker DFT block-diagonalization:
1. **T-product traces (`sliceTrace`, `spectralTrace`)**: frontal-slice and spectral traces,
   linearity, transpose invariance, cyclic commutativity, and Fourier block-trace sum.
2. **T-eigenvalues and T-determinant (`tBlockEigVec`, `tEigVec`, `tEigMax`, `tEigMin`, `tDet`)**:
   per-frequency and global sorted T-eigenvalues (`TauCeti.decSort`), extreme T-eigenvalues,
   T-determinant, and determinant/trace eigenvalue expansions.
3. **T-eigenvalue decompositions (`tEigenDecomp_complex`, `tEigenDecomp_real`)**: Fourier algebra
   homomorphisms, conjugate symmetry, real inverse DFT, unitary/orthogonal F-diagonal
   factorizations, and TPD/TPSD eigenvalue characterizations.

## Source correspondence & errata (`arXiv:2109.10880v2`)
* `\label{eq:trace def}`, `\label{lma:T product trace properties}`: `sliceTrace`, `spectralTrace`.
  Note `\label{eq:trace def}` sums frontal slices (`k = 0` Fourier block), whereas
  `\label{eq:trace is eigen sum}` sums all `p * m` T-eigenvalues (`spectralTrace C =
  (bcirc C).trace = p • (C 0).trace`). Both are formalized and linked.
* `\label{eq:def T prod tensor determinant}`, `\label{eq:trace is eigen sum}`: `tBlockEigVec`,
  `tEigVec`, `tEigMax`, `tEigMin`, `tDet`, `tDet_eq_prod_tEigVec`, `spectralTrace_eq_sum_tEigVec`.
* `\label{thm:T eigenvalue decomp}`: `tEigenDecomp_complex`, `tEigenDecomp_real`,
  `isTPD_iff_tEigVec_pos`, `isTPSD_iff_tEigVec_nonneg`.
-/

public section
noncomputable section

open Complex Finset Function Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2109_10880

/-! ### 1. T-Product Traces -/

section Traces
variable {α R : Type*} {m p : ℕ}

/-- Frontal-slice sum trace `∑ k : Fin p, (C k).trace`. -/
def sliceTrace [Fintype α] [AddCommMonoid R] (C : Tensor3D α α p R) : R := ∑ k : Fin p, (C k).trace
theorem sliceTrace_def [Fintype α] [AddCommMonoid R] (C : Tensor3D α α p R) :
    sliceTrace C = ∑ k : Fin p, (C k).trace := by rfl

/-- Spectral trace `(bcirc C).trace`. -/
def spectralTrace [Fintype α] [AddCommMonoid R] (C : Tensor3D α α p R) : R := (bcirc C).trace
theorem spectralTrace_def [Fintype α] [AddCommMonoid R] (C : Tensor3D α α p R) :
    spectralTrace C = (bcirc C).trace := by rfl

theorem spectralTrace_eq_nsmul_trace_zero [NeZero p] [Fintype α] [AddCommMonoid R]
    (C : Tensor3D α α p R) : spectralTrace C = p • (C 0).trace := by
  simp [spectralTrace_def, Matrix.trace, Fintype.sum_prod_type]

@[simp] theorem sliceTrace_zero [Fintype α] [AddCommMonoid R] :
    sliceTrace (0 : Tensor3D α α p R) = 0 := by simp [sliceTrace_def]
@[simp] theorem spectralTrace_zero [Fintype α] [AddCommMonoid R] :
    spectralTrace (0 : Tensor3D α α p R) = 0 := by simp [spectralTrace_def]
theorem sliceTrace_add [Fintype α] [AddCommMonoid R] (C D : Tensor3D α α p R) :
    sliceTrace (C + D) = sliceTrace C + sliceTrace D := by
  simp [sliceTrace_def, Finset.sum_add_distrib]
theorem spectralTrace_add [Fintype α] [AddCommMonoid R] (C D : Tensor3D α α p R) :
    spectralTrace (C + D) = spectralTrace C + spectralTrace D := by simp [spectralTrace_def]
theorem sliceTrace_smul {S : Type*} [Fintype α] [AddCommMonoid R] [DistribSMul S R]
    (c : S) (C : Tensor3D α α p R) : sliceTrace (c • C) = c • sliceTrace C := by
  simp [sliceTrace_def, Finset.smul_sum]
theorem spectralTrace_smul {S : Type*} [Fintype α] [AddCommMonoid R] [DistribSMul S R]
    (c : S) (C : Tensor3D α α p R) : spectralTrace (c • C) = c • spectralTrace C := by
  simp [spectralTrace_def]

/-- Linearity of `sliceTrace`. -/
theorem sliceTrace_linear_comb [Fintype α] [Semiring R] (c d : R) (C D : Tensor3D α α p R) :
    sliceTrace (c • C + d • D) = c * sliceTrace C + d * sliceTrace D := by
  rw [sliceTrace_add, sliceTrace_smul, sliceTrace_smul, smul_eq_mul, smul_eq_mul]

/-- Linearity of `spectralTrace`. -/
theorem spectralTrace_linear_comb [Fintype α] [Semiring R] (c d : R) (C D : Tensor3D α α p R) :
    spectralTrace (c • C + d • D) = c * spectralTrace C + d * spectralTrace D := by
  rw [spectralTrace_add, spectralTrace_smul, spectralTrace_smul, smul_eq_mul, smul_eq_mul]

/-- Transpose invariance of `sliceTrace`. -/
@[simp] theorem sliceTrace_tTranspose [Fintype α] [AddCommMonoid R] (C : Tensor3D α α p R) :
    sliceTrace (tTranspose C) = sliceTrace C := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [sliceTrace_def]
  · have : NeZero p := ⟨hp.ne'⟩; simp only [sliceTrace_def, tTranspose_def, Matrix.trace_transpose]
    exact Equiv.sum_comp (Equiv.neg (Fin p)) fun k ↦ (C k).trace

/-- Transpose invariance of `spectralTrace`. -/
@[simp] theorem spectralTrace_tTranspose [Fintype α] [AddCommMonoid R] (C : Tensor3D α α p R) :
    spectralTrace (tTranspose C) = spectralTrace C := by
  rw [spectralTrace_def, bcirc_tTranspose, Matrix.trace_transpose, ← spectralTrace_def]

theorem trace_tProd_slice_comm [Fintype α] [CommSemiring R]
    (C D : Tensor3D α α p R) (k : Fin p) : (tProd C D k).trace = (tProd D C k).trace := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact k.elim0
  · have : NeZero p := ⟨hp.ne'⟩
    rw [tProd_slice, tProd_slice, Matrix.trace_sum, Matrix.trace_sum]
    refine (Equiv.sum_comp (Equiv.subLeft k) fun d ↦ (C (k - d) * D d).trace).symm.trans
      (Finset.sum_congr rfl fun d _ ↦ ?_)
    simp only [Equiv.subLeft_apply]; rw [sub_sub_self, Matrix.trace_mul_comm]

/-- Cyclic commutativity of `sliceTrace`. -/
theorem sliceTrace_tProd_comm [Fintype α] [CommSemiring R] (C D : Tensor3D α α p R) :
    sliceTrace (tProd C D) = sliceTrace (tProd D C) :=
  Finset.sum_congr rfl fun k _ ↦ trace_tProd_slice_comm C D k

/-- Cyclic commutativity of `spectralTrace`. -/
theorem spectralTrace_tProd_comm [Fintype α] [CommSemiring R] (C D : Tensor3D α α p R) :
    spectralTrace (tProd C D) = spectralTrace (tProd D C) := by
  rw [spectralTrace_def, spectralTrace_def, bcirc_tProd, bcirc_tProd, Matrix.trace_mul_comm]

/-- Fourier frequency-block trace expansion of `spectralTrace C`. -/
theorem spectralTrace_complex_eq_sum_freq_trace [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℂ) :
    spectralTrace C = ∑ k : Fin p, (Matrix.blockCirculantFreq C k).trace := by
  have htr : (Matrix.blockDiagRect (Matrix.blockCirculantFreq C)).trace =
      ∑ k : Fin p, (Matrix.blockCirculantFreq C k).trace := by
    simp [Matrix.trace, Fintype.sum_prod_type]
  have hU : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
    Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
  rw [← htr, ← kronDFT_mul_bcirc_mul_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hU, Matrix.one_mul, spectralTrace_def]

@[simp] theorem spectralTrace_toComplex [Fintype α] (C : Tensor3D α α p ℝ) :
    spectralTrace (toComplex C) = ((spectralTrace C : ℝ) : ℂ) := by
  simp [spectralTrace_def, bcirc_toComplex, Matrix.trace]

theorem spectralTrace_toComplex_eq_sum_freq_trace [NeZero p] (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    spectralTrace (toComplex C) = ∑ k : Fin p, (bcircFreqReal C k).trace := by
  simp_rw [bcircFreqReal_def]; exact spectralTrace_complex_eq_sum_freq_trace (toComplex C)

end Traces

/-! ### 2. T-Eigenvalues, T-Determinant, and T-Eigenvalue Decompositions -/

section TEigenvaluesAndDecomp
variable {m p : ℕ}

theorem IsSymmetric.neg {α R : Type*} [Neg R] {C : Tensor3D α α p R} (hC : IsSymmetric C) :
    IsSymmetric (-C) := by
  rw [isSymmetric_def] at hC ⊢; ext k a b
  simpa [tTranspose_apply] using congrArg Neg.neg (congr_fun (congr_fun (congr_fun hC k) a) b)

theorem IsSymmetric.add {α R : Type*} [Add R] {C D : Tensor3D α α p R}
    (hC : IsSymmetric C) (hD : IsSymmetric D) : IsSymmetric (C + D) := by
  rw [isSymmetric_def] at hC hD ⊢; ext k a b
  have h1 := congr_fun (congr_fun (congr_fun hC k) a) b
  have h2 := congr_fun (congr_fun (congr_fun hD k) a) b
  simp only [tTranspose_apply] at h1 h2; simp [tTranspose_apply, h1, h2]

theorem IsSymmetric.smul {α R S : Type*} [SMul S R] {C : Tensor3D α α p R}
    (hC : IsSymmetric C) (s : S) : IsSymmetric (s • C) := by
  rw [isSymmetric_def] at hC ⊢; ext k a b
  have h1 := congr_fun (congr_fun (congr_fun hC k) a) b
  simp only [tTranspose_apply] at h1; simp [tTranspose_apply, h1]

theorem IsHermitian.neg {α R : Type*} [AddGroup R] [StarAddMonoid R] {C : Tensor3D α α p R}
    (hC : IsHermitian C) : IsHermitian (-C) := by
  rw [isHermitian_def] at hC ⊢; ext k a b
  have h1 := congr_fun (congr_fun (congr_fun hC k) a) b
  simp only [tConjTranspose_apply] at h1; simp [tConjTranspose_apply, h1]

theorem IsHermitian.add {α R : Type*} [AddMonoid R] [StarAddMonoid R] {C D : Tensor3D α α p R}
    (hC : IsHermitian C) (hD : IsHermitian D) : IsHermitian (C + D) := by
  rw [isHermitian_def] at hC hD ⊢; ext k a b
  have h1 := congr_fun (congr_fun (congr_fun hC k) a) b
  have h2 := congr_fun (congr_fun (congr_fun hD k) a) b
  simp only [tConjTranspose_apply] at h1 h2; simp [tConjTranspose_apply, h1, h2]

theorem IsHermitian.bcirc_isHermitian {α R : Type*} [Star R] {C : Tensor3D α α p R}
    (hC : IsHermitian C) : (bcirc C).IsHermitian := by
  change (bcirc C)ᴴ = bcirc C; rw [← bcirc_tConjTranspose, (isHermitian_def C).mp hC]

theorem isHermitian_bcirc_of_isSymmetric {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : (bcirc C).IsHermitian :=
  (isHermitian_iff_isSymmetric.mpr hC).bcirc_isHermitian

theorem IsHermitian.isHermitian_blockCirculantFreq {C : Tensor3D (Fin m) (Fin m) p ℂ}
    (hC : IsHermitian C) (k : Fin p) : (Matrix.blockCirculantFreq C k).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.blockCirculantFreq_conjTranspose_neg, ← tConjTranspose_def,
    (isHermitian_def C).mp hC]

theorem isHermitian_bcircFreqReal {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (k : Fin p) : (bcircFreqReal C k).IsHermitian := by
  rw [bcircFreqReal_def]; exact (isHermitian_toComplex_iff.mpr hC).isHermitian_blockCirculantFreq k

private lemma card_fin_prod (p m : ℕ) : Fintype.card (Fin p × Fin m) = p * m := by simp

/-- Decreasing sorted T-eigenvalue tuple `Fin (p * m) → ℝ` of a Hermitian tensor over `𝕜`. -/
def IsHermitian.tEigVec {𝕜 : Type*} [RCLike 𝕜] {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsHermitian C) : Fin (p * m) → ℝ :=
  fun idx ↦ hC.bcirc_isHermitian.eigenvalues₀
    (Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) idx)
theorem IsHermitian.tEigVec_def {𝕜 : Type*} [RCLike 𝕜] {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsHermitian C) : hC.tEigVec = fun idx ↦ hC.bcirc_isHermitian.eigenvalues₀
      (Fin.cast (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) idx) := by rfl
theorem IsHermitian.tEigVec_antitone {𝕜 : Type*} [RCLike 𝕜] {C : Tensor3D (Fin m) (Fin m) p 𝕜}
    (hC : IsHermitian C) : Antitone hC.tEigVec :=
  fun _ _ hij ↦ hC.bcirc_isHermitian.eigenvalues₀_antitone (by simpa using hij)

/-- Decreasing sorted T-eigenvalue tuple of a complex Hermitian tensor. -/
def tEigVecComplex {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) : Fin (p * m) → ℝ :=
  hC.tEigVec
theorem tEigVecComplex_def {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    tEigVecComplex hC = hC.tEigVec := by rfl

/-- Sorted eigenvalues `Fin m → ℝ` of the `k`-th Fourier block `bcircFreqReal C k`. -/
def tBlockEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) (k : Fin p) : Fin m → ℝ :=
  fun j ↦ (isHermitian_bcircFreqReal hC k).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
theorem tBlockEigVec_def {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) (k : Fin p) :
    tBlockEigVec hC k = fun j ↦ (isHermitian_bcircFreqReal hC k).eigenvalues₀
      (Fin.cast (Fintype.card_fin m).symm j) := by rfl
theorem tBlockEigVec_antitone {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) (k : Fin p) :
    Antitone (tBlockEigVec hC k) :=
  fun _ _ hij ↦ (isHermitian_bcircFreqReal hC k).eigenvalues₀_antitone (by simpa using hij)

/-- Global decreasing T-eigenvalue vector `Fin (p * m) → ℝ` of a real symmetric tensor `C`. -/
def tEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) : Fin (p * m) → ℝ :=
  (isHermitian_iff_isSymmetric.mpr hC).tEigVec
theorem tEigVec_def {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    tEigVec hC = (isHermitian_iff_isSymmetric.mpr hC).tEigVec := by rfl
theorem tEigVec_antitone {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    Antitone (tEigVec hC) := (isHermitian_iff_isSymmetric.mpr hC).tEigVec_antitone

private def eigIdxEquiv (p m : ℕ) : Fin (p * m) ≃ Fin p × Fin m :=
  (Fin.castOrderIso (card_fin_prod p m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p × Fin m))))

private lemma sorted_unitary_diag_fin {𝕜 : Type*} [RCLike 𝕜] {H : Matrix (Fin m) (Fin m) 𝕜}
    (hH : H.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) 𝕜, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * Matrix.diagonal (fun j ↦
        (hH.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) : 𝕜)) * U = H := by
  let σ : Fin m ≃ Fin m := (Fin.castOrderIso (Fintype.card_fin m).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m))))
  let V : Matrix (Fin m) (Fin m) 𝕜 := hH.eigenvectorUnitary
  have hVV1 : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hVV2 : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let U : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun j b ↦ star (V b (σ j))
  refine ⟨U, ?_, ?_, ?_⟩
  · ext a b; have h := congr_fun (congr_fun hVV2 a) b
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star] at h ⊢
    rw [← h]; exact Equiv.sum_comp σ fun r ↦ V a r * star (V b r)
  · ext i j; have h := congr_fun (congr_fun hVV1 (σ i)) (σ j)
    simpa [U, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using h
  · have hspec : H = V * Matrix.diagonal (fun r ↦ (hH.eigenvalues r : 𝕜)) * Vᴴ := by
      have h0 := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
    ext a b; conv_rhs => rw [hspec]
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_star,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [σ, hH.eigenvalues_apply_equivOfCardEq]).trans
      (Equiv.sum_comp σ fun r ↦ V a r * (hH.eigenvalues r : 𝕜) * star (V b r))

theorem tHermitianEigenvalues₀Congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A B : Matrix ι ι 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst h; rfl

theorem tHermitianEigenvalues₀Neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card ι)) : hA.neg.eigenvalues₀ i = -hA.eigenvalues₀ i.rev := by
  rw [← hA.neg.eigenvaluesInc_rev_eq_eigenvalues₀, hA.eigenvaluesInc_neg i.rev,
    hA.eigenvaluesInc_def, Fin.rev_rev]

theorem tHermitianEigenvalues₀Reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι₁ ι₁ 𝕜}
    (hA : A.IsHermitian) (e : ι₁ ≃ ι₂) (i : Fin (Fintype.card ι₂)) :
    (hA.reindex e).eigenvalues₀ i = hA.eigenvalues₀ (Fin.cast (Fintype.card_congr e).symm i) := by
  have hcard := Fintype.card_congr e
  rw [← (hA.reindex e).eigenvaluesInc_rev_eq_eigenvalues₀, hA.eigenvaluesInc_reindex e i.rev,
    show Fin.cast hcard.symm i.rev = (Fin.cast hcard.symm i).rev from
      Fin.ext (by simp [Fin.val_rev, hcard]), hA.eigenvaluesInc_rev_eq_eigenvalues₀]

theorem tDiagonalOfRealIsHermitian {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal fun i ↦ (d i : 𝕜)).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ RCLike.conj_ofReal (d i))

theorem tHermitianEigenvalues₀DiagonalOfAntitone {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {d : Fin n → ℝ} (hd : Antitone d) (i : Fin (Fintype.card (Fin n))) :
    (tDiagonalOfRealIsHermitian (𝕜 := 𝕜) d).eigenvalues₀ i =
      d (Fin.cast (Fintype.card_fin n) i) := by
  set D : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal fun r ↦ (d r : 𝕜)
  set w := (EuclideanSpace.basisFun (Fin n) 𝕜).reindex (finCongr (Fintype.card_fin n)).symm
  set μ : Fin (Fintype.card (Fin n)) → ℝ := fun r ↦ d (Fin.cast (Fintype.card_fin n) r)
  have hw : ∀ r, D.toEuclideanLin (w r) = (μ r : 𝕜) • w r := fun r ↦ by
    have hs : w r = EuclideanSpace.single (Fin.cast (Fintype.card_fin n) r) (1 : 𝕜) := by
      simp [w, EuclideanSpace.basisFun_apply]
    rw [hs, EuclideanSpace.single]; ext a
    simp only [Matrix.toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply,
      smul_eq_mul, D, Matrix.diagonal_mulVec_single, mul_one, Pi.single_apply, μ]
    split_ifs <;> simp
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (tDiagonalOfRealIsHermitian (𝕜 := 𝕜) d))
    finrank_euclideanSpace w
    (fun _ _ hrs ↦ hd (by simpa only [Fin.le_def, Fin.val_cast] using hrs)) hw) i

@[simp] theorem tEigVecComplex_toComplex {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    tEigVecComplex (isHermitian_toComplex_iff.mpr hC) = tEigVec hC := by
  ext idx; simp only [tEigVecComplex_def, tEigVec_def, IsHermitian.tEigVec_def]
  have hM := isHermitian_bcirc_of_isSymmetric hC
  have hch := (isHermitian_toComplex_iff.mpr hC).bcirc_isHermitian.eigenvalues₀_eq_of_charpoly_eq
    (hM.map_algebraMap_real (𝕜 := ℂ)) (by rw [bcirc_toComplex]; rfl)
  exact congr_fun (hch.trans (hM.eigenvalues₀_map_algebraMap_real (𝕜 := ℂ))) _

/-- Largest T-eigenvalue `λ_max(C)` of a real symmetric tensor (`p, m ≠ 0`). -/
def tEigMax [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) : ℝ :=
  tEigVec hC ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
theorem tEigMax_def [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) :
    tEigMax hC = tEigVec hC ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ := by rfl

/-- Smallest T-eigenvalue `λ_min(C)` of a real symmetric tensor (`p, m ≠ 0`). -/
def tEigMin [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) : ℝ :=
  tEigVec hC ⟨p * m - 1, Nat.sub_lt (Nat.mul_pos (NeZero.pos p) (NeZero.pos m)) Nat.one_pos⟩
theorem tEigMin_def [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : tEigMin hC =
      tEigVec hC ⟨p * m - 1, Nat.sub_lt (Nat.mul_pos (NeZero.pos p) (NeZero.pos m)) Nat.one_pos⟩ :=
  by rfl

theorem tEigVec_le_tEigMax [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (idx : Fin (p * m)) : tEigVec hC idx ≤ tEigMax hC :=
  tEigVec_antitone hC (Fin.le_def.mpr (Nat.zero_le _))

theorem tEigMin_le_tEigVec [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) (idx : Fin (p * m)) : tEigMin hC ≤ tEigVec hC idx :=
  tEigVec_antitone hC (Fin.le_def.mpr (Nat.le_sub_one_of_lt idx.isLt))

/-- Negating a symmetric tensor reverses and negates its sorted T-eigenvalue vector. -/
theorem tEigVec_neg {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    tEigVec hC.neg = fun idx ↦ -tEigVec hC (Fin.rev idx) := by
  have hM := isHermitian_bcirc_of_isSymmetric hC
  have hch := (isHermitian_bcirc_of_isSymmetric hC.neg).eigenvalues₀_eq_of_charpoly_eq hM.neg
    (by rw [bcirc_neg])
  ext idx; simp only [tEigVec_def, IsHermitian.tEigVec_def]
  rw [congr_fun hch _, tHermitianEigenvalues₀Neg hM]; congr 2; ext; simp [Fin.rev]

@[simp] theorem tEigMin_neg [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : tEigMin hC.neg = -tEigMax hC := by
  rw [tEigMin_def, tEigVec_neg hC, tEigMax_def]
  exact congrArg Neg.neg (congrArg (tEigVec hC) (by ext; simp [Fin.rev]; omega))

@[simp] theorem tEigMax_neg [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : tEigMax hC.neg = -tEigMin hC := by
  rw [tEigMax_def, tEigVec_neg hC, tEigMin_def]
  exact congrArg Neg.neg (congrArg (tEigVec hC) (by ext; simp [Fin.rev]))

/-- T-product tensor determinant `(bcirc C).det`. -/
def tDet {R : Type*} [CommRing R] (C : Tensor3D (Fin m) (Fin m) p R) : R := (bcirc C).det
theorem tDet_def {R : Type*} [CommRing R] (C : Tensor3D (Fin m) (Fin m) p R) :
    tDet C = (bcirc C).det := by rfl

@[simp] theorem tDet_tProd {R : Type*} [CommRing R] (C D : Tensor3D (Fin m) (Fin m) p R) :
    tDet (tProd C D) = tDet C * tDet D := by
  rw [tDet_def, bcirc_tProd, Matrix.det_mul, ← tDet_def, ← tDet_def]
@[simp] theorem tDet_tIdentity [NeZero p] {R : Type*} [CommRing R] :
    tDet (tIdentity (α := Fin m) (p := p) (R := R)) = 1 := by
  rw [tDet_def, bcirc_tIdentity, Matrix.det_one]
@[simp] theorem tDet_tTranspose {R : Type*} [CommRing R] (C : Tensor3D (Fin m) (Fin m) p R) :
    tDet (tTranspose C) = tDet C := by rw [tDet_def, bcirc_tTranspose, Matrix.det_transpose]; rfl
@[simp] theorem tDet_toComplex (C : Tensor3D (Fin m) (Fin m) p ℝ) :
    tDet (toComplex C) = ((tDet C : ℝ) : ℂ) := by
  rw [tDet_def, bcirc_toComplex]; exact (RingHom.map_det Complex.ofRealHom (bcirc C)).symm

/-- `tDet C` of a real symmetric tensor equals `∏ idx, tEigVec hC idx`. -/
theorem tDet_eq_prod_tEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    tDet C = ∏ idx : Fin (p * m), tEigVec hC idx := by
  have hM := isHermitian_bcirc_of_isSymmetric hC
  rw [tDet_def, hM.det_eq_prod_eigenvalues]
  exact (Equiv.prod_comp (eigIdxEquiv p m) fun ij ↦ (hM.eigenvalues ij : ℝ)).symm.trans
    (Finset.prod_congr rfl fun idx _ ↦ by
      simp [eigIdxEquiv, tEigVec_def, IsHermitian.tEigVec_def,
        hM.eigenvalues_apply_equivOfCardEq])

/-- Trace-eigenvalue sum identity `spectralTrace C = ∑ idx, tEigVec hC idx`. -/
theorem spectralTrace_eq_sum_tEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    spectralTrace C = ∑ idx : Fin (p * m), tEigVec hC idx := by
  have hM := isHermitian_bcirc_of_isSymmetric hC
  rw [spectralTrace_def, hM.trace_eq_sum_eigenvalues]
  exact (Equiv.sum_comp (eigIdxEquiv p m) fun ij ↦ (hM.eigenvalues ij : ℝ)).symm.trans
    (Finset.sum_congr rfl fun idx _ ↦ by
      simp [eigIdxEquiv, tEigVec_def, IsHermitian.tEigVec_def,
        hM.eigenvalues_apply_equivOfCardEq])

/-! ### 3. Symmetric and Hermitian T-Eigenvalue Decompositions -/

/-- `Matrix.blockCirculantFreq` sends `tProd` to pointwise matrix multiplication. -/
@[simp] theorem blockCirculantFreq_tProd [NeZero p]
    (C D : Tensor3D (Fin m) (Fin m) p ℂ) (k : Fin p) :
    Matrix.blockCirculantFreq (tProd C D) k =
      Matrix.blockCirculantFreq C k * Matrix.blockCirculantFreq D k := by
  have hU : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
    Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
  have hdiag : Matrix.blockDiagRect (Matrix.blockCirculantFreq (tProd C D)) =
      Matrix.blockDiagRect (fun i ↦
        Matrix.blockCirculantFreq C i * Matrix.blockCirculantFreq D i) := by
    rw [← Matrix.blockDiagRect_mul, ← kronDFT_mul_bcirc_mul_conjTranspose,
      ← kronDFT_mul_bcirc_mul_conjTranspose, ← kronDFT_mul_bcirc_mul_conjTranspose, bcirc_tProd]
    calc kronDFT p m * (bcirc C * bcirc D) * (kronDFT p m)ᴴ
        = kronDFT p m * bcirc C * ((kronDFT p m)ᴴ * kronDFT p m) * bcirc D * (kronDFT p m)ᴴ := by
            rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (kronDFT p m * bcirc C * (kronDFT p m)ᴴ) *
            (kronDFT p m * bcirc D * (kronDFT p m)ᴴ) := by simp only [Matrix.mul_assoc]
  ext a b; simpa [Matrix.blockDiagRect_apply] using congr_fun (congr_fun hdiag (k, a)) (k, b)

@[simp] theorem blockCirculantFreq_tConjTranspose (C : Tensor3D (Fin m) (Fin m) p ℂ) (k : Fin p) :
    Matrix.blockCirculantFreq (tConjTranspose C) k = (Matrix.blockCirculantFreq C k)ᴴ := by
  rw [tConjTranspose_def, Matrix.blockCirculantFreq_conjTranspose_neg]

@[simp] theorem blockCirculantFreq_tIdentity [NeZero p] (k : Fin p) :
    Matrix.blockCirculantFreq (tIdentity (α := Fin m) (p := p) (R := ℂ)) k = 1 := by
  have hU : kronDFT p m * (kronDFT p m)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp kronDFT_mem_unitaryGroup
  have hdiag : Matrix.blockDiagRect
      (Matrix.blockCirculantFreq (tIdentity (α := Fin m) (p := p) (R := ℂ))) =
      Matrix.blockDiagRect (fun _ : Fin p ↦ (1 : Matrix (Fin m) (Fin m) ℂ)) := by
    rw [← kronDFT_mul_bcirc_mul_conjTranspose, bcirc_tIdentity, Matrix.mul_one, hU,
      Matrix.blockDiagRect_one]
  ext a b; simpa [Matrix.blockDiagRect_apply] using congr_fun (congr_fun hdiag (k, a)) (k, b)

@[simp] theorem bcircFreqReal_tProd [NeZero p] (C D : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p) :
    bcircFreqReal (tProd C D) k = bcircFreqReal C k * bcircFreqReal D k := by
  rw [bcircFreqReal_def, toComplex_tProd, blockCirculantFreq_tProd, ← bcircFreqReal_def,
    ← bcircFreqReal_def]

@[simp] theorem bcircFreqReal_tTranspose (C : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p) :
    bcircFreqReal (tTranspose C) k = (bcircFreqReal C k)ᴴ := by
  rw [bcircFreqReal_def, toComplex_tTranspose, blockCirculantFreq_tConjTranspose,
    ← bcircFreqReal_def]

@[simp] theorem bcircFreqReal_tIdentity [NeZero p] (k : Fin p) :
    bcircFreqReal (tIdentity (α := Fin m) (p := p) (R := ℝ)) k = 1 := by
  rw [bcircFreqReal_def, toComplex_tIdentity, blockCirculantFreq_tIdentity]

private lemma blockCirculantFreq_injective [NeZero p] :
    Function.Injective (Matrix.blockCirculantFreq (N := p) (α := Fin m) (β := Fin m)) := by
  intro C D h; apply bcirc_injective
  rw [bcirc_eq_conjTranspose_kronDFT_mul_blockDiagRect,
    bcirc_eq_conjTranspose_kronDFT_mul_blockDiagRect, h]

private lemma bcircFreqReal_injective [NeZero p] :
    Function.Injective (bcircFreqReal (m := m) (p := p)) := by
  intro C D h
  have hc : toComplex C = toComplex D := blockCirculantFreq_injective
    (funext fun k ↦ by simpa only [bcircFreqReal_def] using congr_fun h k)
  ext d a b
  simpa [toComplex_apply] using congrArg Complex.re (congr_fun (congr_fun (congr_fun hc d) a) b)

/-- Conjugate symmetry of Fourier slices of a real tensor:
`bcircFreqReal C (-k) = (bcircFreqReal C k).map star`. -/
theorem bcircFreqReal_neg (C : Tensor3D (Fin m) (Fin m) p ℝ) (k : Fin p) :
    bcircFreqReal C (-k) = (bcircFreqReal C k).map star := by
  have : NeZero p := ⟨(Fin.pos k).ne'⟩
  ext a b
  simp only [bcircFreqReal_def, Matrix.blockCirculantFreq_apply_eq_sqrt_mul_posDFTMatrix_mulVec,
    toComplex_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, star_mul', star_sum]
  rw [show star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) from Complex.conj_ofReal _]; congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Matrix.star_posDFTMatrix_apply p k d,
    show star (C d a b : ℂ) = (C d a b : ℂ) from Complex.conj_ofReal _]

private def invFreqComplex (B : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    Tensor3D (Fin m) (Fin m) p ℂ :=
  fun d ↦ Matrix.of fun a b ↦
    (Real.sqrt p : ℂ)⁻¹ * ((Matrix.posDFTMatrix p)ᴴ *ᵥ fun k ↦ B k a b) d

private lemma blockCirculantFreq_invFreqComplex [NeZero p]
    (B : Fin p → Matrix (Fin m) (Fin m) ℂ) :
    Matrix.blockCirculantFreq (invFreqComplex B) = B := by
  have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos p)))
  ext k a b; rw [Matrix.blockCirculantFreq_apply_eq_sqrt_mul_posDFTMatrix_mulVec]
  have hv : (fun d ↦ invFreqComplex B d a b) =
      (Real.sqrt p : ℂ)⁻¹ • ((Matrix.posDFTMatrix p)ᴴ *ᵥ fun r ↦ B r a b) := rfl
  rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.posDFTMatrix_mul_conjTranspose_self,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hsqrt_ne]

/-- Converse Fourier characterization of real third-order tensors via conjugate symmetry. -/
theorem exists_real_tensor_of_conjSymm_freq [NeZero p]
    {B : Fin p → Matrix (Fin m) (Fin m) ℂ} (hB : ∀ k : Fin p, B (-k) = (B k).map star) :
    (∃! T : Tensor3D (Fin m) (Fin m) p ℝ, bcircFreqReal T = B) ∧
      ((∀ (k : Fin p) (a b : Fin m), a ≠ b → B k a b = 0) →
        ∀ T : Tensor3D (Fin m) (Fin m) p ℝ, bcircFreqReal T = B → IsFDiagonal T) := by
  let Tc := invFreqComplex B
  let T : Tensor3D (Fin m) (Fin m) p ℝ := fun d ↦ Matrix.of fun a b ↦ (Tc d a b).re
  have hTc_real : toComplex T = Tc := by
    ext d a b; rw [toComplex_apply]; simp only [T, Matrix.of_apply]
    refine Complex.ext (Complex.ofReal_re _) ?_; rw [Complex.ofReal_im]
    suffices hconj : star (Tc d a b) = Tc d a b from
      (Complex.conj_eq_iff_im.mp hconj).symm
    simp only [Tc, invFreqComplex, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_mul', star_inv₀, star_sum, star_star]
    rw [show star (Real.sqrt p : ℂ) = (Real.sqrt p : ℂ) from Complex.conj_ofReal _]; congr 1
    conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (Fin p))
      fun k ↦ star (Matrix.posDFTMatrix p k d) * B k a b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hBk : B (-k) a b = star (B k a b) := by
      simpa [Matrix.map_apply] using congr_fun (congr_fun (hB k) a) b
    simp only [Equiv.neg_apply, hBk, ← Matrix.star_posDFTMatrix_apply p k d, star_star]
  have hBT : bcircFreqReal T = B := funext fun k ↦ by
    rw [bcircFreqReal_def, hTc_real, blockCirculantFreq_invFreqComplex]
  refine ⟨⟨T, hBT, fun T' hT' ↦ bcircFreqReal_injective (hT'.trans hBT.symm)⟩,
    fun hdiag T' hT' ↦ (isFDiagonal_def T').mpr fun d a b hab ↦ ?_⟩
  have hTeq : T' = T := bcircFreqReal_injective (hT'.trans hBT.symm); subst hTeq
  simp [T, Tc, invFreqComplex, Matrix.mulVec, dotProduct, hdiag _ a b hab]

/-- Complex Hermitian T-eigenvalue decomposition. -/
theorem tEigenDecomp_complex [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℂ} (hC : IsHermitian C) :
    ∃ U D : Tensor3D (Fin m) (Fin m) p ℂ,
      IsUnitary U ∧ IsFDiagonal D ∧ IsHermitian D ∧
        C = tProd (tConjTranspose U) (tProd D U) ∧
        ∀ k : Fin p, Matrix.blockCirculantFreq D k = Matrix.diagonal (fun j ↦
          ((hC.isHermitian_blockCirculantFreq k).eigenvalues₀
            (Fin.cast (Fintype.card_fin m).symm j) : ℂ)) := by
  choose Uf hUf1 hUf2 hUfC using fun k ↦
    sorted_unitary_diag_fin (hC.isHermitian_blockCirculantFreq k)
  let Df : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦ Matrix.diagonal fun j ↦
    ((hC.isHermitian_blockCirculantFreq k).eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) : ℂ)
  have hUfreq : ∀ k, Matrix.blockCirculantFreq (invFreqComplex Uf) k = Uf k :=
    congr_fun (blockCirculantFreq_invFreqComplex Uf)
  have hDfreq : ∀ k, Matrix.blockCirculantFreq (invFreqComplex Df) k = Df k :=
    congr_fun (blockCirculantFreq_invFreqComplex Df)
  refine ⟨invFreqComplex Uf, invFreqComplex Df, ?_,
    (isFDiagonal_def _).mpr fun d a b hab ↦ ?_, (isHermitian_def _).mpr ?_, ?_, hDfreq⟩
  · rw [isUnitary_def]
    exact ⟨blockCirculantFreq_injective (funext fun k ↦ by simp [hUfreq, hUf1]),
      blockCirculantFreq_injective (funext fun k ↦ by simp [hUfreq, hUf2])⟩
  · simp [Df, invFreqComplex, Matrix.mulVec, dotProduct, Matrix.diagonal_apply_ne _ hab]
  · refine blockCirculantFreq_injective (funext fun k ↦ ?_)
    rw [blockCirculantFreq_tConjTranspose, hDfreq]
    ext a b; by_cases hab : a = b <;> simp [Df, hab, Ne.symm]
  · refine blockCirculantFreq_injective (funext fun k ↦ ?_)
    rw [blockCirculantFreq_tProd, blockCirculantFreq_tProd, blockCirculantFreq_tConjTranspose,
      hUfreq, hDfreq, ← Matrix.mul_assoc]; exact (hUfC k).symm

private lemma map_star_mul (A B : Matrix (Fin m) (Fin m) ℂ) :
    (A * B).map star = A.map star * B.map star := by ext i j; simp [Matrix.mul_apply]
private lemma conjTranspose_map_star (A : Matrix (Fin m) (Fin m) ℂ) :
    (A.map star)ᴴ = Aᴴ.map star := by ext i j; simp
private lemma map_star_one : (1 : Matrix (Fin m) (Fin m) ℂ).map star = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
private lemma map_ofReal_mul (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
private lemma conjTranspose_map_ofReal (A : Matrix (Fin m) (Fin m) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᴴ.map Complex.ofReal := by ext i j; simp
private lemma map_ofReal_one : (1 : Matrix (Fin m) (Fin m) ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Real symmetric T-eigenvalue decomposition. -/
theorem tEigenDecomp_real [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    ∃ U D : Tensor3D (Fin m) (Fin m) p ℝ,
      IsOrthogonal U ∧ IsFDiagonal D ∧ IsSymmetric D ∧
        C = tProd (tTranspose U) (tProd D U) ∧
        ∀ k : Fin p, bcircFreqReal D k = Matrix.diagonal (fun j ↦ (tBlockEigVec hC k j : ℂ)) := by
  have heig_neg : ∀ k : Fin p, tBlockEigVec hC (-k) = tBlockEigVec hC k := fun k ↦ by
    have htr : bcircFreqReal C (-k) = (bcircFreqReal C k)ᵀ := by
      rw [bcircFreqReal_neg]; ext a b
      simpa [Matrix.map_apply, Matrix.transpose_apply] using
        congr_fun (congr_fun (isHermitian_bcircFreqReal hC k).eq b) a
    ext j; exact congr_fun ((isHermitian_bcircFreqReal hC (-k)).eigenvalues₀_eq_of_charpoly_eq
      (isHermitian_bcircFreqReal hC k) (by rw [htr, Matrix.charpoly_transpose])) _
  let Df : Fin p → Matrix (Fin m) (Fin m) ℂ :=
    fun k ↦ Matrix.diagonal fun j ↦ (tBlockEigVec hC k j : ℂ)
  have hDf_conj : ∀ k : Fin p, Df (-k) = (Df k).map star := fun k ↦ by
    ext a b; by_cases hab : a = b <;> simp [Df, hab, heig_neg k]
  obtain ⟨⟨D, hDfreq, _⟩, hDfdiag⟩ := exists_real_tensor_of_conjSymm_freq hDf_conj
  have hD_fdiag : IsFDiagonal D := hDfdiag (fun k a b hab ↦ Matrix.diagonal_apply_ne _ hab) D hDfreq
  have hD_symm : IsSymmetric D := (isSymmetric_def D).mpr (bcircFreqReal_injective
    (funext fun k ↦ by
      rw [bcircFreqReal_tTranspose, hDfreq]; ext a b; by_cases hab : a = b <;>
        simp [Df, hab, Ne.symm]))
  choose Wc hWc1 hWc2 hWcC using fun k ↦ sorted_unitary_diag_fin (isHermitian_bcircFreqReal hC k)
  have hself : ∀ k : Fin p, -k = k →
      ∃ Ur : Matrix (Fin m) (Fin m) ℂ, Ur.map star = Ur ∧ Urᴴ * Ur = 1 ∧ Ur * Urᴴ = 1 ∧
        Urᴴ * Df k * Ur = bcircFreqReal C k := fun k hk ↦ by
    let Hr : Matrix (Fin m) (Fin m) ℝ := (bcircFreqReal C k).map Complex.re
    have hHr_map : Hr.map Complex.ofReal = bcircFreqReal C k := by
      have hconj := hk ▸ bcircFreqReal_neg C k
      ext a b; have hab := congr_fun (congr_fun hconj a) b
      simp only [Matrix.map_apply, RCLike.star_def] at hab; simp only [Hr, Matrix.map_apply]
      exact Complex.ext (Complex.ofReal_re _)
        (by rw [Complex.ofReal_im]; exact (Complex.conj_eq_iff_im.mp hab.symm).symm)
    have hHr : Hr.IsHermitian := by
      ext a b; have hab := congr_fun (congr_fun (hHr_map ▸ isHermitian_bcircFreqReal hC k).eq a) b
      simpa [Matrix.conjTranspose_apply] using congrArg Complex.re hab
    obtain ⟨U₀, hU₀1, hU₀2, hU₀H⟩ := sorted_unitary_diag_fin hHr
    have heig_r : hHr.eigenvalues₀ = (isHermitian_bcircFreqReal hC k).eigenvalues₀ := by
      exact (hHr.eigenvalues₀_map_algebraMap_real (𝕜 := ℂ)).symm.trans
        ((hHr.map_algebraMap_real (𝕜 := ℂ)).eigenvalues₀_eq_of_charpoly_eq
          (isHermitian_bcircFreqReal hC k) (by rw [← hHr_map]; rfl))
    have hDf_eq : (Matrix.diagonal fun j ↦
        (hHr.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j) : ℝ)).map Complex.ofReal = Df k :=
      by ext a b; by_cases hab : a = b <;> simp [Df, tBlockEigVec_def, ← heig_r, hab]
    refine ⟨U₀.map Complex.ofReal, by ext a b; simp,
      by rw [conjTranspose_map_ofReal, ← map_ofReal_mul, hU₀1, map_ofReal_one],
      by rw [conjTranspose_map_ofReal, ← map_ofReal_mul, hU₀2, map_ofReal_one], ?_⟩
    rw [conjTranspose_map_ofReal, ← hDf_eq, ← map_ofReal_mul, ← map_ofReal_mul]
    exact (congrArg (Matrix.map · Complex.ofReal) hU₀H).trans hHr_map
  classical
  let Uf : Fin p → Matrix (Fin m) (Fin m) ℂ := fun k ↦
    if hk : -k = k then (hself k hk).choose else if k < -k then Wc k else (Wc (-k)).map star
  have hUf_conj : ∀ k : Fin p, Uf (-k) = (Uf k).map star := fun k ↦ by
    by_cases hk : -k = k
    · simp only [Uf, hk, ↓reduceDIte]; exact (hself k hk).choose_spec.1.symm
    · have hnk : k ≠ -k := Ne.symm hk
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · have hnlt : ¬ -k < k := not_lt.mpr hlt.le
        simp only [Uf, hk, hnk, hlt, hnlt, neg_neg, ↓reduceDIte, ↓reduceIte]
      · have hnlt : ¬ k < -k := not_lt.mpr hgt.le
        simp only [Uf, hk, hnk, hgt, hnlt, neg_neg, ↓reduceDIte, ↓reduceIte]; ext a b; simp
  have hUf_spec : ∀ k : Fin p,
      (Uf k)ᴴ * Uf k = 1 ∧ Uf k * (Uf k)ᴴ = 1 ∧ (Uf k)ᴴ * Df k * Uf k = bcircFreqReal C k := by
    intro k; by_cases hk : -k = k
    · simp only [Uf, hk, ↓reduceDIte]; exact (hself k hk).choose_spec.2
    · by_cases hlt : k < -k
      · simp only [Uf, hk, hlt, ↓reduceDIte, ↓reduceIte]; exact ⟨hWc1 k, hWc2 k, hWcC k⟩
      · simp only [Uf, hk, hlt, ↓reduceDIte, ↓reduceIte]
        have hDk : (Df (-k)).map star = Df k := by rw [hDf_conj]; ext a b; simp
        have hCk : (bcircFreqReal C (-k)).map star = bcircFreqReal C k := by
          rw [bcircFreqReal_neg]; ext a b; simp
        have hDf_neg : Df (-k) = Matrix.diagonal fun j ↦
            ((isHermitian_bcircFreqReal hC (-k)).eigenvalues₀
              (Fin.cast (Fintype.card_fin m).symm j) : ℂ) := by simp [Df, tBlockEigVec_def]
        refine ⟨by rw [conjTranspose_map_star, ← map_star_mul, hWc1 (-k), map_star_one],
          by rw [conjTranspose_map_star, ← map_star_mul, hWc2 (-k), map_star_one], ?_⟩
        rw [conjTranspose_map_star, ← hDk, ← map_star_mul, ← map_star_mul, hDf_neg]
        exact (congrArg (Matrix.map · star) (hWcC (-k))).trans hCk
  obtain ⟨⟨U, hUfreq, _⟩, _⟩ := exists_real_tensor_of_conjSymm_freq hUf_conj
  have hUfreq' : ∀ k, bcircFreqReal U k = Uf k := congr_fun hUfreq
  refine ⟨U, D, ?_, hD_fdiag, hD_symm, ?_, congr_fun hDfreq⟩
  · rw [isOrthogonal_def]
    exact ⟨bcircFreqReal_injective (funext fun k ↦ by simp [hUfreq', (hUf_spec k).1]),
      bcircFreqReal_injective (funext fun k ↦ by simp [hUfreq', (hUf_spec k).2.1])⟩
  · refine bcircFreqReal_injective (funext fun k ↦ ?_)
    rw [bcircFreqReal_tProd, bcircFreqReal_tProd, bcircFreqReal_tTranspose, hUfreq', hDfreq,
      ← Matrix.mul_assoc, (hUf_spec k).2.2]

/-- `tEigVec hC` equals `TauCeti.decSort` of all `p * m` block eigenvalues `tBlockEigVec hC k j`. -/
theorem tEigVec_eq_decSort_tBlockEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    tEigVec hC = TauCeti.decSort (fun idx : Fin (p * m) ↦
      tBlockEigVec hC (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext idx; exact Fin.elim0 (Fin.cast (Nat.zero_mul m) idx)
  · have : NeZero p := ⟨hp.ne'⟩; rw [← tEigVecComplex_toComplex hC]
    obtain ⟨U, D, hU, _, _, hCUD, hDfreq⟩ := tEigenDecomp_real hC
    set raw : Fin (p * m) → ℝ := fun idx ↦
      tBlockEigVec hC (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
    have hUU : bcirc (toComplex U) * (bcirc (toComplex U))ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp
        (isUnitary_iff_bcirc_mem_unitaryGroup.mp hU.toComplex_isUnitary)
    have hCD : (bcirc (toComplex C)).charpoly = (bcirc (toComplex D)).charpoly := by
      conv_lhs => rw [hCUD, toComplex_tProd, toComplex_tProd, toComplex_tTranspose,
        bcirc_tProd, bcirc_tProd, bcirc_tConjTranspose]
      rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have hKron : (bcirc (toComplex D)).charpoly =
        (Matrix.blockDiagRect (bcircFreqReal D)).charpoly := by
      have hK : (kronDFT p m)ᴴ * kronDFT p m = 1 :=
        Unitary.star_mul_self_of_mem kronDFT_mem_unitaryGroup
      rw [funext (bcircFreqReal_def D), ← kronDFT_mul_bcirc_mul_conjTranspose (toComplex D),
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hK, Matrix.one_mul]
    have hDdiag : Matrix.blockDiagRect (bcircFreqReal D) = Matrix.diagonal (fun kj : Fin p × Fin m ↦
        ((raw (finProdFinEquiv kj) : ℝ) : ℂ)) := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩; by_cases hk : k₁ = k₂
      · subst hk; by_cases hj : j₁ = j₂
        · subst hj; have hr : raw (finProdFinEquiv (k₁, j₁)) = tBlockEigVec hC k₁ j₁ := by
            dsimp only [raw]; rw [Equiv.symm_apply_apply]
          simp [hDfreq, hr]
        · simp [hDfreq, hj]
      · simp [hk]
    let d := TauCeti.decSort raw
    have hchar : (bcirc (toComplex C)).charpoly =
        (Matrix.diagonal fun i : Fin (p * m) ↦ (d i : ℂ)).charpoly := by
      rw [hCD, hKron, hDdiag, Matrix.charpoly_diagonal, Matrix.charpoly_diagonal,
        ← Equiv.prod_comp finProdFinEquiv.symm (fun kj : Fin p × Fin m ↦
          Polynomial.X - Polynomial.C ((raw (finProdFinEquiv kj) : ℝ) : ℂ))]
      simp only [Equiv.apply_symm_apply]
      rw [← Equiv.prod_comp (Tuple.sortDesc raw)
        (fun idx : Fin (p * m) ↦ Polynomial.X - Polynomial.C ((raw idx : ℝ) : ℂ))]
      exact Finset.prod_congr rfl fun idx _ ↦ by
        rw [← Function.comp_apply (f := raw) (g := Tuple.sortDesc raw),
          ← TauCeti.decSort_eq_comp_sortDesc]
    have hDherm := tDiagonalOfRealIsHermitian (𝕜 := ℂ) d
    ext idx; simp only [tEigVecComplex_def, IsHermitian.tEigVec_def]
    have heq := tHermitianEigenvalues₀Reindex
      (isHermitian_toComplex_iff.mpr hC).bcirc_isHermitian
      finProdFinEquiv (Fin.cast (Fintype.card_fin (p * m)).symm idx)
    have hch := ((isHermitian_toComplex_iff.mpr hC).bcirc_isHermitian.reindex
      finProdFinEquiv).eigenvalues₀_eq_of_charpoly_eq hDherm
      (by rw [Matrix.charpoly_reindex, hchar]; rfl)
    have hd := tHermitianEigenvalues₀DiagonalOfAntitone (𝕜 := ℂ)
      (TauCeti.decSort_antitone raw) (Fin.cast (Fintype.card_fin (p * m)).symm idx)
    calc (isHermitian_toComplex_iff.mpr hC).bcirc_isHermitian.eigenvalues₀ _
        = ((isHermitian_toComplex_iff.mpr hC).bcirc_isHermitian.reindex
            finProdFinEquiv).eigenvalues₀ (Fin.cast (Fintype.card_fin (p * m)).symm idx) := by
            rw [heq]; congr 1
      _ = d idx := by
          rw [congr_fun hch _]
          simpa using hd

/-- `tEigMax hC` equals the maximum of top block eigenvalues `tBlockEigVec hC k 0`. -/
theorem tEigMax_eq_sup'_tBlockEigVec [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : tEigMax hC = Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin p ↦ tBlockEigVec hC k ⟨0, NeZero.pos m⟩) := by
  set raw : Fin (p * m) → ℝ := fun idx ↦
    tBlockEigVec hC (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  rw [tEigMax_def, tEigVec_eq_decSort_tBlockEigVec]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun k _ ↦ ?_)
  · set idx₀ := Tuple.sortDesc raw ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply]
    exact (tBlockEigVec_antitone hC (finProdFinEquiv.symm idx₀).1
      (Fin.le_def.mpr (Nat.zero_le _))).trans
      (Finset.le_sup' (fun k : Fin p ↦ tBlockEigVec hC k ⟨0, NeZero.pos m⟩)
        (Finset.mem_univ (finProdFinEquiv.symm idx₀).1))
  · have hraw : tBlockEigVec hC k ⟨0, NeZero.pos m⟩ =
        raw (finProdFinEquiv (k, ⟨0, NeZero.pos m⟩)) := by
      dsimp only [raw]; rw [Equiv.symm_apply_apply]
    rw [hraw]; exact TauCeti.le_decSort_zero raw _ _

/-- `tEigMin hC` equals the minimum of bottom block eigenvalues `tBlockEigVec hC k (m - 1)`. -/
theorem tEigMin_eq_inf'_tBlockEigVec [NeZero p] [NeZero m] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : tEigMin hC = Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin p ↦ tBlockEigVec hC k ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) := by
  set raw : Fin (p * m) → ℝ := fun idx ↦
    tBlockEigVec hC (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  have hlast : TauCeti.decSort raw
      ⟨p * m - 1, Nat.sub_lt (Nat.mul_pos (NeZero.pos p) (NeZero.pos m)) Nat.one_pos⟩ =
      TauCeti.incSort raw ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩ := by
    rw [TauCeti.decSort_def, Function.comp_apply]; congr 1; ext; simp [Fin.rev]; omega
  rw [tEigMin_def, tEigVec_eq_decSort_tBlockEigVec, hlast]
  refine le_antisymm (Finset.le_inf' _ _ fun k _ ↦ ?_) ?_
  · have hraw : tBlockEigVec hC k ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ =
        raw (finProdFinEquiv (k, ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)) := by
      dsimp only [raw]; rw [Equiv.symm_apply_apply]
    rw [hraw]; exact TauCeti.incSort_zero_le raw _ _
  · set idx₀ := Tuple.sort raw ⟨0, Nat.mul_pos (NeZero.pos p) (NeZero.pos m)⟩
    rw [TauCeti.incSort_def, Function.comp_apply]
    exact (Finset.inf'_le (fun k : Fin p ↦
        tBlockEigVec hC k ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩)
      (Finset.mem_univ (finProdFinEquiv.symm idx₀).1)).trans
      (tBlockEigVec_antitone hC _ (Fin.le_def.mpr (Nat.le_sub_one_of_lt
        (finProdFinEquiv.symm idx₀).2.isLt)))

/-- `tDet C` equals the double product of block T-eigenvalues. -/
theorem tDet_eq_prod_tBlockEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    tDet C = ∏ k : Fin p, ∏ j : Fin m, tBlockEigVec hC k j := by
  set raw : Fin (p * m) → ℝ := fun idx ↦
    tBlockEigVec hC (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  rw [tDet_eq_prod_tEigVec hC, tEigVec_eq_decSort_tBlockEigVec hC]
  have h1 : (∏ idx : Fin (p * m), TauCeti.decSort raw idx) = ∏ idx : Fin (p * m), raw idx := by
    rw [TauCeti.decSort_eq_comp_sortDesc]; exact Equiv.prod_comp (Tuple.sortDesc raw) raw
  rw [h1, ← Equiv.prod_comp finProdFinEquiv raw, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [raw]; rw [Equiv.symm_apply_apply]

theorem spectralTrace_eq_sum_tBlockEigVec {C : Tensor3D (Fin m) (Fin m) p ℝ} (hC : IsSymmetric C) :
    spectralTrace C = ∑ k : Fin p, ∑ j : Fin m, tBlockEigVec hC k j := by
  rw [spectralTrace_eq_sum_tEigVec hC, tEigVec_eq_decSort_tBlockEigVec hC, TauCeti.sum_decSort,
    ← Equiv.sum_comp finProdFinEquiv
      (fun idx ↦ tBlockEigVec hC (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Equiv.symm_apply_apply]

/-- For `p ≠ 0`, a Hermitian tensor `C` over `𝕜` is TPSD iff all `hC.tEigVec` are nonnegative. -/
theorem IsHermitian.isTPSD_iff_tEigVec_nonneg [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    IsTPSD C ↔ ∀ idx : Fin (p * m), 0 ≤ hC.tEigVec idx := by
  rw [isTPSD_iff_bcirc_posSemidef, hC.bcirc_isHermitian.posSemidef_iff_eigenvalues_nonneg]
  refine ⟨fun h idx ↦ ?_, fun h ij ↦ ?_⟩
  · simpa [eigIdxEquiv, IsHermitian.tEigVec_def,
      hC.bcirc_isHermitian.eigenvalues_apply_equivOfCardEq] using h (eigIdxEquiv p m idx)
  · obtain ⟨idx, rfl⟩ := (eigIdxEquiv p m).surjective ij
    simpa [eigIdxEquiv, IsHermitian.tEigVec_def,
      hC.bcirc_isHermitian.eigenvalues_apply_equivOfCardEq] using h idx

/-- For `p ≠ 0`, a Hermitian tensor `C` over `𝕜` is TPD iff all `hC.tEigVec` are positive. -/
theorem IsHermitian.isTPD_iff_tEigVec_pos [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    IsTPD C ↔ ∀ idx : Fin (p * m), 0 < hC.tEigVec idx := by
  rw [isTPD_iff_bcirc_posDef, hC.bcirc_isHermitian.posDef_iff_eigenvalues_pos]
  refine ⟨fun h idx ↦ ?_, fun h ij ↦ ?_⟩
  · simpa [eigIdxEquiv, IsHermitian.tEigVec_def,
      hC.bcirc_isHermitian.eigenvalues_apply_equivOfCardEq] using h (eigIdxEquiv p m idx)
  · obtain ⟨idx, rfl⟩ := (eigIdxEquiv p m).surjective ij
    simpa [eigIdxEquiv, IsHermitian.tEigVec_def,
      hC.bcirc_isHermitian.eigenvalues_apply_equivOfCardEq] using h idx

theorem isTPSD_iff_tEigVec_nonneg [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : IsTPSD C ↔ ∀ idx : Fin (p * m), 0 ≤ tEigVec hC idx :=
  (isHermitian_iff_isSymmetric.mpr hC).isTPSD_iff_tEigVec_nonneg

theorem isTPD_iff_tEigVec_pos [NeZero p] {C : Tensor3D (Fin m) (Fin m) p ℝ}
    (hC : IsSymmetric C) : IsTPD C ↔ ∀ idx : Fin (p * m), 0 < tEigVec hC idx :=
  (isHermitian_iff_isSymmetric.mpr hC).isTPD_iff_tEigVec_pos

end TEigenvaluesAndDecomp

end Papers.arxiv_2109_10880
