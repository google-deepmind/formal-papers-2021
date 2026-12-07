module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuebin Zheng, Bingxin Zhou, Junbin Gao, Yu
   Guang Wang, Pietro Lio, Ming Li, Guido Montufar, "How Framelets Enhance Graph Neural
   Networks", arXiv:2102.06986 (v3), https://arxiv.org/abs/2102.06986. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06986.ConvolutionPooling
public import Papers.arxiv_2102_06986.FrameletTransforms
public import Papers.arxiv_2102_06986.TightnessEquivalence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2102.06986v3`

Genuine-carrier counterexamples for five compiled-TeX statement discrepancies in Xuebin Zheng,
Bingxin Zhou, Junbin Gao, Yu Guang Wang, Pietro Liò, Ming Li, and Guido Montúfar, *How Framelets
Enhance Graph Neural Networks* (`arXiv:2102.06986v3`), contrasted with the repaired formulations
in `FrameletTransforms.lean` and `ConvolutionPooling.lean`.

## Main declarations

* `errataK3Network`, `errataK3Network_connected`, `k3Eigenvalues`, `k3RealEigenbasis`,
  `k3ComplexEigenbasis`: connected 3-vertex complete graph with real and complex eigenbases.
* `errata_prop2_scale_shift_counterexample`, `errata_prop2_conjugation_counterexample`:
  scale (`Λ / 2` vs. `Λ` at `j = 0`) and conjugation (`Uᵀ` vs. `Uᴴ`, `α̂` vs. `conj ∘ α̂`)
  discrepancies in the matrix coefficient formula.
* `literalWflatHighPass2`, `literalPolyHighPass2`, `errata_wflat_exponent_sign_counterexample`,
  `errata_polyHighPass_exponent_sign_counterexample`: multi-scale exponent `2^{K+j-1}` vs.
  `2^{-K+j-1}` discrepancy at scale `j = 2`.
* `errata_decomp_scale_index_shift_counterexample`, `errata_decomp_missing_hnorm_counterexample`,
  `errata_decomp_complex_mask_conjugation_counterexample`: scale-index shift (`v_0, w_j^r` vs.
  `v_{K-J}, w_{K-j}^r`), omitted normalization `hnorm`, and omitted real-mask conjugation
  `ha`/`hb` in Theorems 3 and 4.
* `errata_spectralPoolSpectrum_l2_norm_lt`, `errata_ufgPoolSpectrum_l2_norm_lt`: Euclidean `ℓ₂`
  norm strict contraction vs. energy-sum conservation for `UFGPool-Spectrum`.
* `literalLassoLinearObj`, `errata_lasso_linear_unbounded_below`,
  `errata_lasso_linear_fixed_intercept_not_softThreshold`: unboundedness and non-optimality of
  soft thresholding for the unsquared constrained LASSO display.

## Source correspondence & errata

* `camera_ready.tex:685, 697-698` (``, ``).
* `camera_ready.tex:210, 709-731, 746-776` (``, ``,
  ``, ``).
* `camera_ready.tex:335` (`UFGPool-Spectrum` norm identity) and `camera_ready.tex:813`
  (``).
* Source discrepancies: all five compiled-TeX discrepancies documented in
  `README.md#formalization-notes`
  are witnessed here.
-/

public section

namespace Papers.arxiv_2102_06986

open MeasureTheory Matrix Finset
open scoped FourierTransform InnerProductSpace BigOperators ComplexConjugate

/-! ### 1. Connected 3-Vertex Complete Graph and Explicit Orthonormal Eigenbases -/

/-- Connected 3-vertex weighted graph from `SimpleGraph.completeGraph (Fin 3)` with unit edge
resistance. -/
noncomputable def errataK3Network : ElectricalNetwork.ResistorNetwork (Fin 3) :=
  (SimpleGraph.completeGraph (Fin 3)).resistorNetwork 1

theorem errataK3Network_def :
    errataK3Network = (SimpleGraph.completeGraph (Fin 3)).resistorNetwork 1 := by rfl

/-- `errataK3Network` has connected support graph. -/
theorem errataK3Network_connected : errataK3Network.Connected := by
  rw [errataK3Network_def, SimpleGraph.resistorNetwork_connected_iff_of_pos _ one_pos]
  exact SimpleGraph.Connected.mk fun u v ↦
    if huv : u = v then huv ▸ SimpleGraph.Reachable.rfl else SimpleGraph.Adj.reachable huv

/-- Laplacian eigenvalues `(0, 3, 3)` of `errataK3Network`. -/
def k3Eigenvalues : Fin 3 → ℝ := ![0, 3, 3]

theorem k3Eigenvalues_def : k3Eigenvalues = ![0, 3, 3] := by rfl
@[simp] theorem k3Eigenvalues_zero : k3Eigenvalues 0 = 0 := by rfl
@[simp] theorem k3Eigenvalues_one : k3Eigenvalues 1 = 3 := by rfl
@[simp] theorem k3Eigenvalues_two : k3Eigenvalues 2 = 3 := by rfl

/-- Every Laplacian eigenvalue of `errataK3Network` lies in `[0, 2^1 * π]`. -/
theorem k3Eigenvalues_mem_Icc_two_pow_one_pi (ℓ : Fin 3) :
    0 ≤ k3Eigenvalues ℓ ∧ k3Eigenvalues ℓ ≤ (2 : ℝ) ^ (1 : ℤ) * Real.pi := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  fin_cases ℓ <;> simp <;> linarith

private lemma laplacianMatrix_errataK3Network_apply (u v : Fin 3) :
    errataK3Network.laplacianMatrix u v = if u = v then 2 else -1 := by
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag,
      errataK3Network_def, Fin.sum_univ_three]
    fin_cases u <;> simp <;> norm_num
  · simp only [huv, ↓reduceIte,
      ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ huv, errataK3Network_def]
    rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos huv]; norm_num

private noncomputable def orthonormalBasisFin3
    (v : Fin 3 → EuclideanSpace ℂ (Fin 3)) (hv : Orthonormal ℂ v) :
    OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  (basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent (by simp)).toOrthonormalBasis
    (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])

private lemma coe_orthonormalBasisFin3
    (v : Fin 3 → EuclideanSpace ℂ (Fin 3)) (hv : Orthonormal ℂ v) :
    ⇑(orthonormalBasisFin3 v hv) = v := by
  rw [orthonormalBasisFin3, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank]

private noncomputable def k3RealEntry (ℓ v : Fin 3) : ℝ :=
  match ℓ, v with
  | 0, _ => 1 / Real.sqrt 3
  | 1, 0 => 1 / Real.sqrt 2
  | 1, 1 => -1 / Real.sqrt 2
  | 2, 0 => 1 / Real.sqrt 6
  | 2, 1 => 1 / Real.sqrt 6
  | 2, 2 => -2 / Real.sqrt 6
  | _, _ => 0

private noncomputable def k3RealVec (ℓ : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun v ↦ (k3RealEntry ℓ v : ℂ)

private lemma orthonormal_k3RealVec : Orthonormal ℂ k3RealVec := by
  rw [orthonormal_iff_ite]; intro i j
  have hinner : ⟪k3RealVec i, k3RealVec j⟫_ℂ =
      ((∑ v : Fin 3, k3RealEntry j v * k3RealEntry i v : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]; push_cast
    exact Finset.sum_congr rfl fun v _ ↦ by simp [k3RealVec, RCLike.inner_apply]
  rw [hinner]
  fin_cases i <;> fin_cases j <;> dsimp <;> norm_cast <;>
    simp [k3RealEntry, Fin.sum_univ_three] <;>
    field_simp [show Real.sqrt 2 ≠ 0 by positivity, show Real.sqrt 3 ≠ 0 by positivity,
      show Real.sqrt 6 ≠ 0 by positivity] <;>
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

/-- Explicit real-valued orthonormal eigenbasis of `errataK3Network` with eigenvalues
`k3Eigenvalues = ![0, 3, 3]`. -/
noncomputable def k3RealEigenbasis : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  orthonormalBasisFin3 k3RealVec orthonormal_k3RealVec

private lemma k3RealEigenbasis_eq_vec (ℓ : Fin 3) : k3RealEigenbasis ℓ = k3RealVec ℓ :=
  congrFun (coe_orthonormalBasisFin3 k3RealVec orthonormal_k3RealVec) ℓ

/-- Every coordinate of `k3RealEigenbasis` is invariant under complex conjugation. -/
theorem conj_k3RealEigenbasis_apply (ℓ v : Fin 3) :
    conj (k3RealEigenbasis ℓ v) = k3RealEigenbasis ℓ v := by
  rw [k3RealEigenbasis_eq_vec]; exact Complex.conj_ofReal (k3RealEntry ℓ v)

private lemma transpose_eigenvectorMatrix_k3Real :
    (eigenvectorMatrix k3RealEigenbasis)ᵀ = (eigenvectorMatrix k3RealEigenbasis)ᴴ := by
  ext ℓ v; simp [Matrix.conjTranspose_apply, conj_k3RealEigenbasis_apply]

/-- Spectral decomposition of `errataK3Network.laplacianMatrix` in `k3RealEigenbasis`. -/
theorem complexLaplacianMatrix_errataK3Network_eq_real :
    errataK3Network.laplacianMatrix.map Complex.ofReal =
      eigenvectorMatrix k3RealEigenbasis *
        Matrix.diagonal (fun ℓ ↦ (k3Eigenvalues ℓ : ℂ)) *
        (eigenvectorMatrix k3RealEigenbasis)ᴴ := by
  have hmul : errataK3Network.laplacianMatrix.map Complex.ofReal *
      eigenvectorMatrix k3RealEigenbasis =
      eigenvectorMatrix k3RealEigenbasis * Matrix.diagonal (fun ℓ ↦ (k3Eigenvalues ℓ : ℂ)) := by
    ext v ℓ; rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal]
    simp_rw [Matrix.map_apply, laplacianMatrix_errataK3Network_apply,
      eigenvectorMatrix_apply, k3RealEigenbasis_eq_vec]
    fin_cases v <;> fin_cases ℓ <;> simp [k3RealVec, k3RealEntry] <;> ring
  rw [← Matrix.mul_one (errataK3Network.laplacianMatrix.map Complex.ofReal),
    ← eigenvectorMatrix_mul_conjTranspose_self k3RealEigenbasis, ← Matrix.mul_assoc, hmul]

private noncomputable def k3ComplexVec (ℓ : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  if ℓ = 1 then Complex.I • k3RealVec 1 else k3RealVec ℓ

private lemma orthonormal_k3ComplexVec : Orthonormal ℂ k3ComplexVec := by
  rw [orthonormal_iff_ite]; intro i j
  have horth := orthonormal_iff_ite.mp orthonormal_k3RealVec i j
  fin_cases i <;> fin_cases j <;> dsimp [k3ComplexVec] at horth ⊢ <;>
    simp only [inner_smul_left, inner_smul_right, horth, Complex.conj_I, mul_zero, mul_one,
      mul_neg, Complex.I_mul_I, neg_neg]

/-- Complex orthonormal eigenbasis of `errataK3Network` obtained by multiplying the second
eigenvector of `k3RealEigenbasis` by `Complex.I`. -/
noncomputable def k3ComplexEigenbasis : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  orthonormalBasisFin3 k3ComplexVec orthonormal_k3ComplexVec

private lemma k3ComplexEigenbasis_eq_vec (ℓ : Fin 3) : k3ComplexEigenbasis ℓ = k3ComplexVec ℓ :=
  congrFun (coe_orthonormalBasisFin3 k3ComplexVec orthonormal_k3ComplexVec) ℓ

/-- `k3ComplexEigenbasis` diagonalizes `errataK3Network.laplacianMatrix` with eigenvalues
`k3Eigenvalues = ![0, 3, 3]`. -/
theorem complexLaplacianMatrix_errataK3Network_eq_complex :
    errataK3Network.laplacianMatrix.map Complex.ofReal =
      eigenvectorMatrix k3ComplexEigenbasis *
        Matrix.diagonal (fun ℓ ↦ (k3Eigenvalues ℓ : ℂ)) *
        (eigenvectorMatrix k3ComplexEigenbasis)ᴴ := by
  rw [complexLaplacianMatrix_errataK3Network_eq_real]; ext v w
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    eigenvectorMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.sum_univ_three, k3RealEigenbasis_eq_vec, k3ComplexEigenbasis_eq_vec, k3ComplexVec,
    Fin.isValue, Fin.reduceEq, PiLp.smul_apply, smul_eq_mul, RCLike.star_def, map_mul,
    Complex.conj_I]
  linear_combination (k3RealVec 1).ofLp v * (k3Eigenvalues 1 : ℂ) *
    conj ((k3RealVec 1).ofLp w) * Complex.I_sq

private lemma spectral_mulVec_basis_one
    (u : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) (d : Fin 3 → ℂ) :
    (eigenvectorMatrix u * Matrix.diagonal d * (eigenvectorMatrix u)ᴴ) *ᵥ (fun v ↦ u 1 v) =
      fun v ↦ d 1 * u 1 v := by
  have hcol : (eigenvectorMatrix u)ᴴ *ᵥ (fun v ↦ u 1 v) = ![0, 1, 0] := by
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M *ᵥ ![0, 1, 0])
      (conjTranspose_eigenvectorMatrix_mul_self u)
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hmul
    convert hmul using 2; ext v; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ext v; rw [← Matrix.mulVec_mulVec, hcol, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, eigenvectorMatrix_apply]
  ring

private lemma k3RealEigenbasis_one_zero_ne_zero : k3RealEigenbasis 1 0 ≠ 0 := by
  rw [k3RealEigenbasis_eq_vec]
  simp only [k3RealVec, WithLp.ofLp_toLp, k3RealEntry, ne_eq, Complex.ofReal_eq_zero]; positivity

private lemma basis_vec_ne_zero (u : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)))
    (ℓ : Fin 3) : u ℓ ≠ 0 :=
  fun h0 ↦ by simpa [h0] using u.norm_eq_one ℓ

/-! ### 2. Scale Shift and Missing Conjugation in Matrix Framelet Coefficients -/

private noncomputable def haarSincSymbol (ξ : ℝ) : ℂ :=
  if ξ = 0 then 1 else ((Real.sin (ξ / 2) / (ξ / 2) : ℝ) : ℂ)

private lemma conj_haarSincSymbol (ξ : ℝ) : conj (haarSincSymbol ξ) = haarSincSymbol ξ := by
  by_cases hξ : ξ = 0 <;> simp only [haarSincSymbol, hξ, ↓reduceIte, map_one, Complex.conj_ofReal]

private lemma haarSincSymbol_two_mul (ξ : ℝ) :
    haarSincSymbol (2 * ξ) = (haarLowFilterSymbol ξ : ℂ) * haarSincSymbol ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [haarSincSymbol]
  · simp only [haarSincSymbol, hξ, mul_ne_zero two_ne_zero hξ, ↓reduceIte,
      haarLowFilterSymbol_def]
    norm_cast; rw [show 2 * ξ / 2 = 2 * (ξ / 2) by ring, Real.sin_two_mul]
    field_simp [div_ne_zero hξ two_ne_zero]

private lemma haarSincSymbol_ne_zero_of_mem {c : ℝ} (hc0 : 0 < c) (hcpi : c < 2 * Real.pi) :
    haarSincSymbol c ≠ 0 := by
  have hsin : 0 < Real.sin (c / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  simp only [haarSincSymbol, hc0.ne', ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
  exact div_ne_zero hsin.ne' (by linarith)

private noncomputable def haarNormLow (c ξ : ℝ) : ℂ :=
  if ξ = 0 then 1 else haarSincSymbol ξ / haarSincSymbol c

private noncomputable def haarNormHigh (c : ℝ) : Fin 1 → ℝ → ℂ :=
  fun _ ξ ↦ (haarHighFilterSymbol (ξ / 2) : ℂ) * haarNormLow c (ξ / 2)

private lemma satisfiesRefinement_haarNorm (c : ℝ) :
    SatisfiesRefinement (haarNormLow c) (haarNormHigh c)
      (fun x ↦ (haarLowFilterSymbol x : ℂ)) (fun _ x ↦ (haarHighFilterSymbol x : ℂ)) := by
  rw [satisfiesRefinement_iff]; refine ⟨fun ξ ↦ ?_, fun _ ξ ↦ ?_⟩
  · by_cases hξ : ξ = 0
    · subst hξ; simp [haarNormLow]
    · simp only [haarNormLow, hξ, mul_ne_zero (two_ne_zero' ℝ) hξ, ↓reduceIte,
        haarSincSymbol_two_mul, mul_div_assoc]
  · simp [haarNormHigh, mul_div_cancel_left₀ ξ (two_ne_zero' ℝ)]

private lemma haarNormLow_self {c : ℝ} (hc0 : 0 < c) (hcpi : c < 2 * Real.pi) :
    haarNormLow c c = 1 := by
  simp [haarNormLow, hc0.ne', div_self (haarSincSymbol_ne_zero_of_mem hc0 hcpi)]

private lemma conj_haarNormLow (c ξ : ℝ) : conj (haarNormLow c ξ) = haarNormLow c ξ := by
  by_cases hξ : ξ = 0 <;> simp [haarNormLow, hξ, conj_haarSincSymbol]

/-- Even when both `k3RealEigenbasis` and the refinement scaling symbol are purely real-valued on
`errataK3Network`, the scale-`0` low-pass vector `lowPassCoeffVec ... 0 f` disagrees with the
printed `U α̂(Λ / 2) Uᵀ f` formula. -/
theorem errata_prop2_scale_shift_counterexample :
    ∃ (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ) (f : EuclideanSpace ℂ (Fin 3)),
      SatisfiesRefinement αHat βHat
        (fun x ↦ (haarLowFilterSymbol x : ℂ)) (fun _ x ↦ (haarHighFilterSymbol x : ℂ)) ∧
      (∀ ξ : ℝ, conj (αHat ξ) = αHat ξ) ∧ f ≠ 0 ∧
      lowPassCoeffVec k3RealEigenbasis k3Eigenvalues αHat 0 f ≠
        (eigenvectorMatrix k3RealEigenbasis *
          Matrix.diagonal (fun ℓ ↦ αHat (k3Eigenvalues ℓ / 2)) *
          (eigenvectorMatrix k3RealEigenbasis)ᵀ) *ᵥ fun v ↦ f v := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨haarNormLow (3 / 2), haarNormHigh (3 / 2), k3RealEigenbasis 1,
    satisfiesRefinement_haarNorm (3 / 2), conj_haarNormLow (3 / 2),
    basis_vec_ne_zero k3RealEigenbasis 1, ?_⟩
  rw [lowPassCoeffVec_eq_mulVec, transpose_eigenvectorMatrix_k3Real, spectral_mulVec_basis_one,
    spectral_mulVec_basis_one]
  intro heq
  have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
  have hnorm32 : haarNormLow (3 / 2) (3 / 2) = 1 := haarNormLow_self (by norm_num) (by linarith)
  have hnorm3 : haarNormLow (3 / 2) 3 = (haarLowFilterSymbol (3 / 2) : ℂ) := by
    have h2 := (satisfiesRefinement_iff.mp (satisfiesRefinement_haarNorm (3 / 2))).1 (3 / 2)
    rwa [show (2 : ℝ) * (3 / 2) = 3 by norm_num, hnorm32, mul_one] at h2
  rw [zpow_zero, div_one, k3Eigenvalues_one, hnorm32, hnorm3, Complex.conj_ofReal] at h0
  have hcosR : Real.cos (3 / 4) = 1 := by
    simpa [haarLowFilterSymbol_def, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using
      Complex.ofReal_injective h0
  have hlt : Real.cos (3 / 4) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
  rw [Real.cos_zero, hcosR] at hlt; exact lt_irrefl 1 hlt

private noncomputable def haarBoxScaling : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) 1

private lemma fourier_haarBoxScaling_three_half :
    𝓕 haarBoxScaling (3 / 2) = -2 * Complex.I / (3 * Real.pi) := by
  let c : ℂ := -2 * Real.pi * Complex.I * ((3 / 2 : ℝ) : ℂ)
  have hc : c ≠ 0 := by simp [c, ne_eq, Complex.ofReal_eq_zero, Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Real.fourier_real_eq_integral_exp_smul, haarBoxScaling]
  have hind : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * (3 / 2)) * Complex.I) •
      (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) v) =
      ∫ v : ℝ, (Set.Ico (0 : ℝ) 1).indicator (fun w : ℝ ↦ Complex.exp (c * w)) v :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      by_cases hv : v ∈ Set.Ico (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hv, Pi.one_apply, smul_eq_mul, mul_one, c]
        congr 1; push_cast; ring
      · simp [Set.indicator_of_notMem hv])
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_exp_mul_complex hc]
  have hexp : Complex.exp (c * (1 : ℝ)) = -1 := by
    rw [show c * (1 : ℝ) = ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
      simp only [c]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  rw [hexp, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [c]; push_cast; field_simp [hpi, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- At scale `j = 1` (where `Λ / 2^1 = Λ / 2`), the unconjugated formula `U α̂(Λ / 2) Uᵀ f` fails on
`errataK3Network` both (1) for `k3ComplexEigenbasis` with a purely real refinement scaling symbol,
and (2) for real `k3RealEigenbasis` with an integrable scaling function `α ∈ L¹(ℝ)`. -/
theorem errata_prop2_conjugation_counterexample :
    (∃ (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ) (f : EuclideanSpace ℂ (Fin 3)),
      SatisfiesRefinement αHat βHat
        (fun x ↦ (haarLowFilterSymbol x : ℂ)) (fun _ x ↦ (haarHighFilterSymbol x : ℂ)) ∧
      (∀ ξ : ℝ, conj (αHat ξ) = αHat ξ) ∧ f ≠ 0 ∧
      lowPassCoeffVec k3ComplexEigenbasis k3Eigenvalues αHat 1 f ≠
        (eigenvectorMatrix k3ComplexEigenbasis *
          Matrix.diagonal (fun ℓ ↦ αHat (k3Eigenvalues ℓ / 2)) *
          (eigenvectorMatrix k3ComplexEigenbasis)ᵀ) *ᵥ fun v ↦ f v) ∧
    (∃ (α : ℝ → ℂ) (g : EuclideanSpace ℂ (Fin 3)),
      Integrable α volume ∧ g ≠ 0 ∧
      lowPassCoeffVec k3RealEigenbasis k3Eigenvalues (𝓕 α) 1 g ≠
        (eigenvectorMatrix k3RealEigenbasis *
          Matrix.diagonal (fun ℓ ↦ 𝓕 α (k3Eigenvalues ℓ / 2)) *
          (eigenvectorMatrix k3RealEigenbasis)ᵀ) *ᵥ fun v ↦ g v) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨⟨haarNormLow (3 / 2), haarNormHigh (3 / 2), k3ComplexEigenbasis 1,
    satisfiesRefinement_haarNorm (3 / 2), conj_haarNormLow (3 / 2),
    basis_vec_ne_zero k3ComplexEigenbasis 1, ?_⟩,
    ⟨haarBoxScaling, k3RealEigenbasis 1,
      (integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (C := (1 : ℂ)) (hs := by simp)),
      basis_vec_ne_zero k3RealEigenbasis 1, ?_⟩⟩
  · rw [lowPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one]
    have hcolT : (eigenvectorMatrix k3ComplexEigenbasis)ᵀ *ᵥ (fun v ↦ k3ComplexEigenbasis 1 v) =
        ![0, -1, 0] := by
      have hs2C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have h2neC : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      ext ℓ; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp_rw [Matrix.transpose_apply, eigenvectorMatrix_apply, k3ComplexEigenbasis_eq_vec]
      fin_cases ℓ <;> dsimp [k3ComplexVec, k3RealVec, k3RealEntry] <;> push_cast
      · ring
      · field_simp [h2neC]; rw [Complex.I_sq, hs2C]; ring
      · ring
    intro heq; have h0 := congrFun heq 0
    rw [← Matrix.mulVec_mulVec, hcolT, ← Matrix.mulVec_mulVec] at h0
    have hnorm32 : haarNormLow (3 / 2) (3 / 2) = 1 := haarNormLow_self (by norm_num) (by linarith)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zpow_one, k3Eigenvalues_one, hnorm32, map_one, eigenvectorMatrix_apply,
      k3ComplexEigenbasis_eq_vec, k3ComplexVec, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      PiLp.smul_apply, smul_eq_mul, ← k3RealEigenbasis_eq_vec] at h0
    exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (mul_ne_zero Complex.I_ne_zero k3RealEigenbasis_one_zero_ne_zero) (by linear_combination h0)
  · rw [lowPassCoeffVec_eq_mulVec, transpose_eigenvectorMatrix_k3Real, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq
    have hval := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    rw [zpow_one, k3Eigenvalues_one, fourier_haarBoxScaling_three_half] at hval
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_I, Complex.conj_ofReal] at hval
    have hpiC : (3 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hsub := sub_eq_zero.mpr hval
    field_simp [hpiC] at hsub
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero (by linear_combination hsub)

/-! ### 3. Multi-Scale Exponent Sign `2^{K+j-1}` vs. `2^{-K+j-1}` at Scale `j = 2` -/

/-- Literal printed spectral high-pass operator at scale `j = 2` using exponent `2^{K+1}`. -/
noncomputable def literalWflatHighPass2 {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
    {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ) (r : Fin n) : Matrix V V ℂ :=
  eigenvectorMatrix u *
    Matrix.diagonal (fun ℓ ↦ bHat r ((2 : ℝ) ^ (K + 1) * lam ℓ) * aHat ((2 : ℝ) ^ (-K) * lam ℓ)) *
    (eigenvectorMatrix u)ᴴ

theorem literalWflatHighPass2_def {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ)
    {n : ℕ} (aHat : ℝ → ℂ) (bHat : Fin n → ℝ → ℂ) (K : ℤ) (r : Fin n) :
    literalWflatHighPass2 u lam aHat bHat K r = eigenvectorMatrix u *
      Matrix.diagonal (fun ℓ ↦ bHat r ((2 : ℝ) ^ (K + 1) * lam ℓ) *
        aHat ((2 : ℝ) ^ (-K) * lam ℓ)) * (eigenvectorMatrix u)ᴴ := by rfl

/-- Literal printed spatial polynomial high-pass operator at scale `j = 2` using `2^{K+1}`. -/
noncomputable def literalPolyHighPass2 {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ)
    (K : ℤ) (r : Fin n) : Matrix V V ℝ :=
  Polynomial.aeval ((2 : ℝ) ^ (K + 1) • L) (T r) * Polynomial.aeval ((2 : ℝ) ^ (-K) • L) T₀

theorem literalPolyHighPass2_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ)
    (K : ℤ) (r : Fin n) :
    literalPolyHighPass2 L T₀ T K r =
      Polynomial.aeval ((2 : ℝ) ^ (K + 1) • L) (T r) *
        Polynomial.aeval ((2 : ℝ) ^ (-K) • L) T₀ := by rfl

private lemma sin_six_sq_lt_sin_three_half_sq :
    Real.sin 6 ^ 2 < Real.sin (3 / 2) ^ 2 ∧ Real.sin 6 ≠ Real.sin (3 / 2) ∧
      0 < Real.cos (3 / 4) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi315 : Real.pi < 3.15 := Real.pi_lt_d2
  have hsin_eq : Real.sin (2 * Real.pi - 6) = -Real.sin 6 := by
    rw [show 2 * Real.pi - 6 = -6 + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
  have hpos1 : 0 < Real.sin (2 * Real.pi - 6) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlt : Real.sin (2 * Real.pi - 6) < Real.sin (3 / 2) :=
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨?_, by linarith, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  calc Real.sin 6 ^ 2 = Real.sin (2 * Real.pi - 6) ^ 2 := by rw [hsin_eq]; ring
    _ < Real.sin (3 / 2) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hpos1, abs_of_pos (hpos1.trans hlt)]; exact hlt)

/-- On `errataK3Network` at `K = 1` (`λ_max = 3 ≤ 2^1 π`) and `J = 2` with the Haar filter bank,
`literalWflatHighPass2` disagrees with `filterBankHighPassOp` at scale `j = 2` (`m = 1`), disagrees
with `highPassCoeffVec` for a normalized `SatisfiesRefinement` scaling pair, and breaks exact
multi-scale synthesis `f_J = f`. -/
theorem errata_wflat_exponent_sign_counterexample :
    let aHat : ℝ → ℂ := fun x ↦ (haarLowFilterSymbol x : ℂ)
    let bHat : Fin 1 → ℝ → ℂ := fun _ x ↦ (haarHighFilterSymbol x : ℂ)
    let f : Fin 3 → ℂ := fun v ↦ k3RealEigenbasis 1 v
    let lowOp := filterBankLowPassOp k3RealEigenbasis k3Eigenvalues aHat 1 2
    let highOp0 := filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 1 0 (0 : Fin 2)
    let litOp := literalWflatHighPass2 k3RealEigenbasis k3Eigenvalues aHat bHat 1 0
    (∀ ℓ : Fin 3, k3Eigenvalues ℓ ≤ (2 : ℝ) ^ (1 : ℤ) * Real.pi) ∧
      litOp *ᵥ f ≠
        filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 1 0 (1 : Fin 2) *ᵥ f ∧
      (∃ (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ),
        SatisfiesRefinement αHat βHat aHat bHat ∧
        (∀ ℓ : Fin 3, αHat ((2 : ℝ) ^ (-(1 : ℤ)) * k3Eigenvalues ℓ) = 1) ∧
        litOp *ᵥ f ≠
          highPassCoeffVec k3RealEigenbasis k3Eigenvalues βHat 0 ((1 : ℤ) - 1 - 1)
            (k3RealEigenbasis 1)) ∧
      (lowOpᴴ *ᵥ (lowOp *ᵥ f) + (highOp0ᴴ *ᵥ (highOp0 *ᵥ f) + litOpᴴ *ᵥ (litOp *ᵥ f)) ≠ f) := by
  intro aHat bHat f lowOp highOp0 litOp
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  obtain ⟨hsin_sq, hsin_ne, hcos_pos⟩ := sin_six_sq_lt_sin_three_half_sq
  have hlhs_val : bHat 0 ((2 : ℝ) ^ ((1 : ℤ) + 1) * k3Eigenvalues 1) *
      aHat ((2 : ℝ) ^ (-(1 : ℤ)) * k3Eigenvalues 1) =
      ((Real.sin 6 * Real.cos (3 / 4) : ℝ) : ℂ) := by
    dsimp only [aHat, bHat]
    rw [k3Eigenvalues_one, ← Complex.ofReal_mul, haarHighFilterSymbol_def, haarLowFilterSymbol_def]
    congr 1; norm_num
  have hrhs_val : highPassScaleSymbol aHat bHat 1 0 1 (k3Eigenvalues 1) =
      ((Real.sin (3 / 2) * Real.cos (3 / 4) : ℝ) : ℂ) := by
    rw [highPassScaleSymbol_def, lowPassScaleProd_succ, lowPassScaleProd_zero, mul_one,
      k3Eigenvalues_one]
    dsimp only [aHat, bHat]
    rw [← Complex.ofReal_mul, haarHighFilterSymbol_def, haarLowFilterSymbol_def]; congr 1; norm_num
  have hdiff : litOp *ᵥ f ≠
      filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 1 0 (1 : Fin 2) *ᵥ f := by
    dsimp only [litOp]; rw [literalWflatHighPass2_def, filterBankHighPassOp_def,
      spectral_mulVec_basis_one, spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    rw [Fin.val_one, hlhs_val, hrhs_val] at h0
    exact hsin_ne (mul_right_cancel₀ hcos_pos.ne' (Complex.ofReal_injective h0))
  refine ⟨fun ℓ ↦ (k3Eigenvalues_mem_Icc_two_pow_one_pi ℓ).2, hdiff, ?_, ?_⟩
  · have hnorm32 : haarNormLow (3 / 2) (3 / 2) = 1 := haarNormLow_self (by norm_num) (by linarith)
    have hnorm : ∀ ℓ : Fin 3, haarNormLow (3 / 2) ((2 : ℝ) ^ (-(1 : ℤ)) * k3Eigenvalues ℓ) = 1 := by
      intro ℓ; fin_cases ℓ <;> dsimp
      · simp [haarNormLow]
      · rw [k3Eigenvalues_one, show (2 : ℝ) ^ (-(1 : ℤ)) * 3 = 3 / 2 by norm_num]; exact hnorm32
      · rw [k3Eigenvalues_two, show (2 : ℝ) ^ (-(1 : ℤ)) * 3 = 3 / 2 by norm_num]; exact hnorm32
    have hcoeff := filterBankHighPassOp_mulVec_eq_highPassCoeffVec k3RealEigenbasis k3Eigenvalues
      (0 : Fin 1) (1 : Fin 2) (k3RealEigenbasis 1) (satisfiesRefinement_haarNorm (3 / 2)) hnorm
      (fun _ _ _ ↦ Complex.conj_ofReal _) (fun _ ↦ Complex.conj_ofReal _)
    exact ⟨haarNormLow (3 / 2), haarNormHigh (3 / 2), satisfiesRefinement_haarNorm (3 / 2), hnorm,
      by simpa [Fin.val_one] using hcoeff ▸ hdiff⟩
  · have hrt : ∀ d : Fin 3 → ℂ, (((eigenvectorMatrix k3RealEigenbasis * Matrix.diagonal d *
        (eigenvectorMatrix k3RealEigenbasis)ᴴ)ᴴ *ᵥ ((eigenvectorMatrix k3RealEigenbasis *
          Matrix.diagonal d * (eigenvectorMatrix k3RealEigenbasis)ᴴ) *ᵥ f)) 0) =
        (conj (d 1) * d 1) * f 0 := fun d ↦ by
      have hct : (eigenvectorMatrix k3RealEigenbasis * Matrix.diagonal d *
          (eigenvectorMatrix k3RealEigenbasis)ᴴ)ᴴ = eigenvectorMatrix k3RealEigenbasis *
            Matrix.diagonal (fun ℓ ↦ conj (d ℓ)) * (eigenvectorMatrix k3RealEigenbasis)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.mul_assoc]; rfl
      rw [hct, spectral_mulVec_basis_one]
      change ((eigenvectorMatrix k3RealEigenbasis * Matrix.diagonal (fun ℓ ↦ conj (d ℓ)) *
        (eigenvectorMatrix k3RealEigenbasis)ᴴ) *ᵥ (d 1 • f)) 0 = _
      rw [Matrix.mulVec_smul, spectral_mulVec_basis_one]; simp [Pi.smul_apply, smul_eq_mul]; ring
    intro hrec_lit
    have hexact := haarFilterBankReconstruct_decomp_eq_self k3RealEigenbasis k3Eigenvalues 1 2 f
    rw [filterBankReconstruct_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one] at hexact
    have h0 := congrFun (add_left_cancel (add_left_cancel (hrec_lit.trans hexact.symm))) 0
    dsimp only [litOp] at h0
    rw [literalWflatHighPass2_def, filterBankHighPassOp_def, hrt, hrt] at h0
    have hcanc := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero h0
    rw [Fin.val_one, hlhs_val, hrhs_val, Complex.conj_ofReal, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hcanc
    have hsq_eq : Real.sin 6 ^ 2 = Real.sin (3 / 2) ^ 2 := mul_right_cancel₀
      (pow_ne_zero 2 hcos_pos.ne') (by linear_combination Complex.ofReal_injective hcanc)
    linarith

/-- On `errataK3Network` at `K = 1` and `J = 2` with linear filter polynomials `T₀ = 1 - X / 4` and
`T 0 = X / 4`, `literalPolyHighPass2` disagrees with `polyHighPassOp` at scale `j = 2` (`m = 1`). -/
theorem errata_polyHighPass_exponent_sign_counterexample :
    let L := errataK3Network.laplacianMatrix
    let T₀ : Polynomial ℝ := 1 - Polynomial.C (1 / 4) * Polynomial.X
    let T : Fin 1 → Polynomial ℝ := fun _ ↦ Polynomial.C (1 / 4) * Polynomial.X
    ∃ f : Fin 3 → ℝ, f ≠ 0 ∧
      literalPolyHighPass2 L T₀ T 1 0 *ᵥ f ≠ polyHighPassOp L T₀ T 1 0 (1 : Fin 2) *ᵥ f := by
  intro L T₀ T
  refine ⟨![1, -1, 0], fun h0 ↦ by have := congrFun h0 0; norm_num at this, ?_⟩
  have hLf : L *ᵥ ![1, -1, 0] = (3 : ℝ) • ![1, -1, 0] := by
    ext v; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp_rw [L, laplacianMatrix_errataK3Network_apply]; fin_cases v <;> simp <;> norm_num
  have haeval0 : ∀ c : ℝ,
      Polynomial.aeval (c • L) T₀ *ᵥ ![1, -1, 0] = (1 - 3 / 4 * c) • ![1, -1, 0] := fun c ↦ by
    simp only [T₀, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hLf, smul_smul]
    ext v; fin_cases v <;> simp <;> ring
  have haeval1 : ∀ c d : ℝ, Polynomial.aeval (c • L) (T 0) *ᵥ (d • ![1, -1, 0]) =
      (3 / 4 * c * d) • ![1, -1, 0] := fun c d ↦ by
    simp only [T, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mulVec_smul, Matrix.smul_mulVec, hLf, smul_smul]
    ext v; fin_cases v <;> simp <;> ring
  intro heq; have h0 := congrFun heq 0
  rw [literalPolyHighPass2_def, polyHighPassOp_def, Fin.val_one, polyLowPassChain_succ,
    polyLowPassChain_zero, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    haeval0, haeval1, haeval0, haeval1] at h0
  norm_num at h0

/-! ### 3b. Theorem 3 and 4 Scale-Index Shift, Missing `hnorm`, and Complex-Mask Conjugation -/

/-- Even after correcting `2^{K+j-1}` to `2^{-K+m}` and satisfying `λ_max ≤ 2^K π`,
`SatisfiesRefinement`, `hnorm : ∀ ℓ, α̂(2^{-K} λ_ℓ) = 1`, real eigenvectors, real symbols, and exact
polynomial evaluation (`0` Chebyshev error), the literal `` equations
`v_0 = W_{0,J}^\flat f` and `w_j^r = W_{r,j}^\flat f` (and their polynomial Theorem 4 counterparts)
fail on `errataK3Network` at `(K, J) = (3, 1)` where `K - J = 2 ≠ 0` and `K - 1 = 2 ≠ 1`. -/
theorem errata_decomp_scale_index_shift_counterexample :
    ∃ (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ),
      let aHat : ℝ → ℂ := fun x ↦ (haarLowFilterSymbol x : ℂ)
      let bHat : Fin 1 → ℝ → ℂ := fun _ x ↦ (haarHighFilterSymbol x : ℂ)
      let f := k3RealEigenbasis 1
      let L := errataK3Network.laplacianMatrix
      let T₀ : Polynomial ℝ :=
        1 + Polynomial.C ((Real.cos (3 / 16) - 1) / (3 / 8)) * Polynomial.X
      let T : Fin 1 → Polynomial ℝ :=
        fun _ ↦ Polynomial.C (Real.sin (3 / 16) / (3 / 8)) * Polynomial.X
      (∀ ℓ : Fin 3, k3Eigenvalues ℓ ≤ (2 : ℝ) ^ (3 : ℤ) * Real.pi) ∧
        SatisfiesRefinement αHat βHat aHat bHat ∧
        (∀ ℓ : Fin 3, αHat ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) = 1) ∧
        (∀ ξ : ℝ, conj (αHat ξ) = αHat ξ) ∧
        (filterBankLowPassOp k3RealEigenbasis k3Eigenvalues aHat 3 1 *ᵥ (fun v ↦ f v) ≠
          lowPassCoeffVec k3RealEigenbasis k3Eigenvalues αHat 0 f) ∧
        (filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 3 0 (0 : Fin 1) *ᵥ
            (fun v ↦ f v) ≠
          highPassCoeffVec k3RealEigenbasis k3Eigenvalues βHat 0 (1 : ℤ) f) ∧
        (∀ ℓ : Fin 3,
          ((T₀.eval ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) : ℝ) : ℂ) =
            aHat ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) ∧
          (((T 0).eval ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) : ℝ) : ℂ) =
            bHat 0 ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ)) ∧
        ((polyLowPassOp L T₀ 3 1).map Complex.ofReal *ᵥ (fun v ↦ f v) ≠
          lowPassCoeffVec k3RealEigenbasis k3Eigenvalues αHat 0 f) ∧
        ((polyHighPassOp L T₀ T 3 (0 : Fin 1) (0 : Fin 1)).map Complex.ofReal *ᵥ (fun v ↦ f v) ≠
          highPassCoeffVec k3RealEigenbasis k3Eigenvalues βHat 0 (1 : ℤ) f) := by
  let aHat : ℝ → ℂ := fun x ↦ (haarLowFilterSymbol x : ℂ)
  let bHat : Fin 1 → ℝ → ℂ := fun _ x ↦ (haarHighFilterSymbol x : ℂ)
  let αHat : ℝ → ℂ := haarNormLow (3 / 8)
  let βHat : Fin 1 → ℝ → ℂ := haarNormHigh (3 / 8)
  let f := k3RealEigenbasis 1
  let L := errataK3Network.laplacianMatrix
  let T₀ : Polynomial ℝ :=
    1 + Polynomial.C ((Real.cos (3 / 16) - 1) / (3 / 8)) * Polynomial.X
  let T : Fin 1 → Polynomial ℝ :=
    fun _ ↦ Polynomial.C (Real.sin (3 / 16) / (3 / 8)) * Polynomial.X
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hnorm38 : haarNormLow (3 / 8) (3 / 8) = 1 := haarNormLow_self (by norm_num) (by linarith)
  have hnorm : ∀ ℓ : Fin 3, αHat ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) = 1 := fun ℓ ↦ by
    fin_cases ℓ
    · simp [αHat, haarNormLow]
    · change αHat ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues 1) = 1
      rw [k3Eigenvalues_one, show (2 : ℝ) ^ (-(3 : ℤ)) * 3 = 3 / 8 by norm_num]; exact hnorm38
    · change αHat ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues 2) = 1
      rw [k3Eigenvalues_two, show (2 : ℝ) ^ (-(3 : ℤ)) * 3 = 3 / 8 by norm_num]; exact hnorm38
  have href := satisfiesRefinement_haarNorm (3 / 8)
  have href' := satisfiesRefinement_iff.mp href
  have hcos16_pos : 0 < Real.cos (3 / 16) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos4_pos : 0 < Real.cos (3 / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin16_pos : 0 < Real.sin (3 / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hlow_ne : filterBankLowPassOp k3RealEigenbasis k3Eigenvalues aHat 3 1 *ᵥ (fun v ↦ f v) ≠
      lowPassCoeffVec k3RealEigenbasis k3Eigenvalues αHat 0 f := by
    rw [filterBankLowPassOp_def, lowPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    have hα3 : αHat 3 =
        ((Real.cos (3 / 4) * Real.cos (3 / 8) * Real.cos (3 / 16) : ℝ) : ℂ) := by
      have ha38 : αHat (3 / 4) = aHat (3 / 8) := by
        have h := href'.1 (3 / 8)
        dsimp only [αHat, aHat]
        rw [show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num, hnorm38, mul_one] at h; exact h
      have ha34 : αHat (3 / 2) = aHat (3 / 4) * aHat (3 / 8) := by
        have h := href'.1 (3 / 4)
        dsimp only [αHat, aHat] at ha38 ⊢
        rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num, ha38] at h; exact h
      have ha32 : αHat 3 = aHat (3 / 2) * (aHat (3 / 4) * aHat (3 / 8)) := by
        have h := href'.1 (3 / 2)
        dsimp only [αHat, aHat] at ha34 ⊢
        rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num, ha34] at h; exact h
      rw [ha32]; dsimp only [aHat]
      simp only [haarLowFilterSymbol_def, ← Complex.ofReal_mul]
      congr 1; norm_num; ring
    rw [lowPassScaleProd_succ, lowPassScaleProd_zero, mul_one, Nat.cast_zero, add_zero,
      k3Eigenvalues_one, zpow_zero, div_one, hα3, Complex.conj_ofReal] at h0
    dsimp only [aHat] at h0; rw [haarLowFilterSymbol_def] at h0
    have h0' : Real.cos (3 / 4) * Real.cos (3 / 8) * Real.cos (3 / 16) = 1 * Real.cos (3 / 16) := by
      rw [one_mul]
      simpa only [show (2 : ℝ) ^ (-(3 : ℤ)) * 3 / 2 = 3 / 16 by norm_num] using
        (Complex.ofReal_injective h0).symm
    have hR : Real.cos (3 / 4) * Real.cos (3 / 8) = 1 := mul_right_cancel₀ hcos16_pos.ne' h0'
    have hcos4_lt : Real.cos (3 / 4) < 1 := Real.cos_zero ▸
      Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨by norm_num, by linarith⟩ (by norm_num)
    have hmul_le : Real.cos (3 / 4) * Real.cos (3 / 8) ≤ Real.cos (3 / 4) :=
      mul_le_of_le_one_right hcos4_pos.le (Real.cos_le_one _)
    linarith
  have hhigh_ne : filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 3 0 (0 : Fin 1) *ᵥ
      (fun v ↦ f v) ≠ highPassCoeffVec k3RealEigenbasis k3Eigenvalues βHat 0 (1 : ℤ) f := by
    rw [filterBankHighPassOp_def, highPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    have hβ32 : βHat 0 (3 / 2) = ((Real.sin (3 / 8) * Real.cos (3 / 16) : ℝ) : ℂ) := by
      have ha38 : αHat (3 / 4) = aHat (3 / 8) := by
        have h := href'.1 (3 / 8)
        dsimp only [αHat, aHat]
        rw [show (2 : ℝ) * (3 / 8) = 3 / 4 by norm_num, hnorm38, mul_one] at h; exact h
      have hb34 : βHat 0 (3 / 2) = bHat 0 (3 / 4) * aHat (3 / 8) := by
        have h := href'.2 0 (3 / 4)
        dsimp only [αHat, βHat, aHat, bHat] at ha38 ⊢
        rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num, ha38] at h; exact h
      rw [hb34]; dsimp only [aHat, bHat]
      simp only [haarHighFilterSymbol_def, haarLowFilterSymbol_def, ← Complex.ofReal_mul]
      congr 1; norm_num
    rw [Fin.val_zero, highPassScaleSymbol_zero,
      show k3Eigenvalues 1 / (2 : ℝ) ^ (1 : ℤ) = 3 / 2 by rw [k3Eigenvalues_one]; norm_num,
      k3Eigenvalues_one, hβ32, Complex.conj_ofReal] at h0
    dsimp only [bHat] at h0; rw [haarHighFilterSymbol_def] at h0
    have hR := Complex.ofReal_injective h0
    rw [show (2 : ℝ) ^ (-(3 : ℤ)) * 3 / 2 = 3 / 16 by norm_num,
      show (3 / 8 : ℝ) = 2 * (3 / 16) by norm_num, Real.sin_two_mul] at hR
    have hsq : 2 * Real.cos (3 / 16) ^ 2 = 1 := mul_right_cancel₀ hsin16_pos.ne'
      (by linear_combination -hR)
    have h2mul : Real.cos (3 / 8) = 2 * Real.cos (3 / 16) ^ 2 - 1 := by
      rw [show (3 / 8 : ℝ) = 2 * (3 / 16) by norm_num, Real.cos_two_mul]
    have hcos8_pos : 0 < Real.cos (3 / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  have hexact : ∀ ℓ : Fin 3,
      ((T₀.eval ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) : ℝ) : ℂ) =
        aHat ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) ∧
      (((T 0).eval ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) : ℝ) : ℂ) =
        bHat 0 ((2 : ℝ) ^ (-(3 : ℤ)) * k3Eigenvalues ℓ) := fun ℓ ↦ by
    fin_cases ℓ <;> dsimp [T₀, T, aHat, bHat] <;>
      simp only [haarLowFilterSymbol_def, haarHighFilterSymbol_def, k3Eigenvalues] <;>
      norm_cast <;> norm_num
  have hpoly_low : (polyLowPassOp L T₀ 3 1).map Complex.ofReal =
      filterBankLowPassOp k3RealEigenbasis k3Eigenvalues aHat 3 1 := by
    rw [map_ofReal_polyLowPassOp k3RealEigenbasis k3Eigenvalues L
      complexLaplacianMatrix_errataK3Network_eq_real, filterBankLowPassOp_def]
    rw [show (fun ℓ ↦ ((lowPassPolySymbol T₀ 3 1 (k3Eigenvalues ℓ) : ℝ) : ℂ)) =
        fun ℓ ↦ lowPassScaleProd aHat 3 1 (k3Eigenvalues ℓ) from funext fun ℓ ↦ by
      rw [lowPassPolySymbol_succ, lowPassPolySymbol_zero, mul_one, lowPassScaleProd_succ,
        lowPassScaleProd_zero, mul_one, Nat.cast_zero, add_zero]
      exact (hexact ℓ).1]
  have hpoly_high : (polyHighPassOp L T₀ T 3 (0 : Fin 1) (0 : Fin 1)).map Complex.ofReal =
      filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 3 0 (0 : Fin 1) := by
    rw [map_ofReal_polyHighPassOp k3RealEigenbasis k3Eigenvalues L
      complexLaplacianMatrix_errataK3Network_eq_real, filterBankHighPassOp_def]
    rw [show (fun ℓ ↦ ((highPassPolySymbol T₀ T 3 0 (0 : Fin 1).1 (k3Eigenvalues ℓ) : ℝ) : ℂ)) =
        fun ℓ ↦ highPassScaleSymbol aHat bHat 3 0 (0 : Fin 1).1 (k3Eigenvalues ℓ) from
        funext fun ℓ ↦ by
          rw [Fin.val_zero, highPassPolySymbol_zero, highPassScaleSymbol_zero]
          exact (hexact ℓ).2]
  refine ⟨αHat, βHat, fun ℓ ↦ by fin_cases ℓ <;> simp <;> linarith, href, hnorm,
    conj_haarNormLow (3 / 8), hlow_ne, hhigh_ne, hexact, hpoly_low ▸ hlow_ne,
    hpoly_high ▸ hhigh_ne⟩

/-- On `errataK3Network` at `K = 1, J = 1` (`λ_max = 3 ≤ 2^1 π`), real Haar filter masks `(a, b)`,
and real scaling functions `(αHat, βHat)` satisfying `SatisfiesRefinement` and `α̂(0) = 1`
(omitting `hnorm : ∀ ℓ, α̂(2^{-K} λ_ℓ) = 1`), the decomposition equations fail even at the shifted
scale `K - J = 0`. -/
theorem errata_decomp_missing_hnorm_counterexample :
    ∃ (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ),
      let aHat : ℝ → ℂ := fun x ↦ (haarLowFilterSymbol x : ℂ)
      let bHat : Fin 1 → ℝ → ℂ := fun _ x ↦ (haarHighFilterSymbol x : ℂ)
      let f := k3RealEigenbasis 1
      (∀ ℓ : Fin 3, k3Eigenvalues ℓ ≤ (2 : ℝ) ^ (1 : ℤ) * Real.pi) ∧
        SatisfiesRefinement αHat βHat aHat bHat ∧ αHat 0 = 1 ∧
        (∀ ξ : ℝ, conj (αHat ξ) = αHat ξ) ∧ (∀ r ξ, conj (βHat r ξ) = βHat r ξ) ∧
        (filterBankLowPassOp k3RealEigenbasis k3Eigenvalues aHat 1 1 *ᵥ (fun v ↦ f v) ≠
          lowPassCoeffVec k3RealEigenbasis k3Eigenvalues αHat ((1 : ℤ) - 1) f) ∧
        (filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 1 0 (0 : Fin 1) *ᵥ
            (fun v ↦ f v) ≠
          highPassCoeffVec k3RealEigenbasis k3Eigenvalues βHat 0 ((1 : ℤ) - 0 - 1) f) := by
  let aHat : ℝ → ℂ := fun x ↦ (haarLowFilterSymbol x : ℂ)
  let bHat : Fin 1 → ℝ → ℂ := fun _ x ↦ (haarHighFilterSymbol x : ℂ)
  let αHat : ℝ → ℂ := haarSincSymbol
  let βHat : Fin 1 → ℝ → ℂ :=
    fun _ ξ ↦ (haarHighFilterSymbol (ξ / 2) : ℂ) * haarSincSymbol (ξ / 2)
  let f := k3RealEigenbasis 1
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have href : SatisfiesRefinement αHat βHat aHat bHat := by
    rw [satisfiesRefinement_iff]; refine ⟨fun ξ ↦ ?_, fun _ ξ ↦ ?_⟩
    · exact haarSincSymbol_two_mul ξ
    · simp [βHat, αHat, bHat, mul_div_cancel_left₀ ξ (two_ne_zero' ℝ)]
  have hsinc_lt : Real.sin (3 / 4) / (3 / 4) < 1 :=
    (div_lt_one (by norm_num : (0 : ℝ) < 3 / 4)).mpr (Real.sin_lt (by norm_num))
  have hcos_pos : 0 < Real.cos (3 / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin (3 / 4) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hsinc_val : haarSincSymbol (3 / 2) = ((Real.sin (3 / 4) / (3 / 4) : ℝ) : ℂ) := by
    simp [haarSincSymbol]; norm_num
  refine ⟨αHat, βHat, fun ℓ ↦ (k3Eigenvalues_mem_Icc_two_pow_one_pi ℓ).2, href,
    by simp [αHat, haarSincSymbol], conj_haarSincSymbol, fun _ ξ ↦ ?_, ?_, ?_⟩
  · simp [βHat, conj_haarSincSymbol]
  · rw [filterBankLowPassOp_def, lowPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    have hα3 : αHat 3 = ((Real.cos (3 / 4) * (Real.sin (3 / 4) / (3 / 4)) : ℝ) : ℂ) := by
      have h2 := haarSincSymbol_two_mul (3 / 2)
      rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num, hsinc_val] at h2
      dsimp only [αHat]; rw [h2, haarLowFilterSymbol_def, ← Complex.ofReal_mul]; norm_num
    rw [lowPassScaleProd_succ, lowPassScaleProd_zero, mul_one, Nat.cast_zero, add_zero,
      show k3Eigenvalues 1 / (2 : ℝ) ^ ((1 : ℤ) - 1) = 3 by rw [k3Eigenvalues_one]; norm_num,
      k3Eigenvalues_one, hα3, Complex.conj_ofReal] at h0
    dsimp only [aHat] at h0; rw [haarLowFilterSymbol_def] at h0
    have hR := Complex.ofReal_injective h0
    rw [show (2 : ℝ) ^ (-(1 : ℤ)) * 3 / 2 = 3 / 4 by norm_num] at hR
    have hlt : Real.cos (3 / 4) * (Real.sin (3 / 4) / (3 / 4)) < Real.cos (3 / 4) := by nlinarith
    linarith
  · rw [filterBankHighPassOp_def, highPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    have hβ3 : βHat 0 3 = ((Real.sin (3 / 4) * (Real.sin (3 / 4) / (3 / 4)) : ℝ) : ℂ) := by
      simp only [βHat, hsinc_val, haarHighFilterSymbol_def,
        show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num, ← Complex.ofReal_mul]
    rw [Fin.val_zero, highPassScaleSymbol_zero,
      show k3Eigenvalues 1 / (2 : ℝ) ^ ((1 : ℤ) - 0 - 1) = 3 by rw [k3Eigenvalues_one]; norm_num,
      k3Eigenvalues_one, hβ3, Complex.conj_ofReal] at h0
    dsimp only [bHat] at h0; rw [haarHighFilterSymbol_def] at h0
    have hR := Complex.ofReal_injective h0
    rw [show (2 : ℝ) ^ (-(1 : ℤ)) * 3 / 2 = 3 / 4 by norm_num] at hR
    have hlt : Real.sin (3 / 4) * (Real.sin (3 / 4) / (3 / 4)) < Real.sin (3 / 4) := by nlinarith
    linarith

private noncomputable def complexHaarLowMask : ℤ → ℂ :=
  fun k ↦ if k = 0 ∨ k = 1 then (1 / 2 : ℂ) else 0

private noncomputable def complexHaarHighMask : Fin 1 → ℤ → ℂ :=
  fun _ k ↦ if k = 0 then (1 / 2 : ℂ) else if k = 1 then (-1 / 2 : ℂ) else 0

private lemma maskFourierSeries_complexHaarLowMask (ξ : ℝ) :
    maskFourierSeries complexHaarLowMask ξ =
      (1 + Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) / 2 := by
  rw [maskFourierSeries_eq_sum ({0, 1} : Finset ℤ) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [complexHaarLowMask, hk.1, hk.2],
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp [complexHaarLowMask]; ring

private lemma maskFourierSeries_complexHaarHighMask (r : Fin 1) (ξ : ℝ) :
    maskFourierSeries (complexHaarHighMask r) ξ =
      (1 - Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ))) / 2 := by
  rw [maskFourierSeries_eq_sum ({0, 1} : Finset ℤ) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [complexHaarHighMask, hk.1, hk.2],
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  simp [complexHaarHighMask]; ring

private lemma fourier_haarBoxScaling_eq (ξ : ℝ) :
    𝓕 haarBoxScaling ξ =
      if ξ = 0 then 1
      else (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ)) - 1) /
        (-2 * Real.pi * Complex.I * (ξ : ℂ)) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp only [↓reduceIte, Real.fourier_real_eq_integral_exp_smul, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, haarBoxScaling,
      MeasureTheory.integral_indicator measurableSet_Ico, Pi.one_apply, setIntegral_const,
      Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one]
  · simp only [hξ, ↓reduceIte, Real.fourier_real_eq_integral_exp_smul, haarBoxScaling]
    let c : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ)
    have hc : c ≠ 0 := by simp [c, hξ, Real.pi_ne_zero, Complex.I_ne_zero]
    have hind : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
        (Set.Ico (0 : ℝ) 1).indicator (1 : ℝ → ℂ) v) =
        ∫ v : ℝ, (Set.Ico (0 : ℝ) 1).indicator (fun w : ℝ ↦ Complex.exp (c * w)) v :=
      integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
        by_cases hv : v ∈ Set.Ico (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hv, Pi.one_apply, smul_eq_mul, mul_one, c]
          congr 1; push_cast; ring
        · simp [Set.indicator_of_notMem hv])
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_exp_mul_complex hc,
      Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]

private lemma exp_neg_two_pi_I_three_quarter :
    Complex.exp (-2 * Real.pi * Complex.I * ((3 / 4 : ℝ) : ℂ)) = Complex.I := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * ((3 / 4 : ℝ) : ℂ) =
      ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private noncomputable def complexBoxScale (ξ : ℝ) : ℂ :=
  if ξ = 0 then 1 else 𝓕 haarBoxScaling ξ / 𝓕 haarBoxScaling (3 / 4)

private noncomputable def complexBoxWave : Fin 1 → ℝ → ℂ :=
  fun _ ξ ↦ maskFourierSeries (complexHaarHighMask 0) (ξ / 2) * complexBoxScale (ξ / 2)

/-- Even when `λ_max ≤ 2^K π`, `SatisfiesRefinement`, `hnorm : ∀ ℓ, α̂(2^{-K} λ_ℓ) = 1`, global
filter-bank partition of unity, and real orthonormal eigenvectors all hold, omitting `ha`/`hb`
(real-mask conjugation) causes `filterBankLowPassOp` and `filterBankHighPassOp` on finitely
supported filter-mask Fourier series `maskFourierSeries a, maskFourierSeries b` to disagree with
`lowPassCoeffVec` and `highPassCoeffVec` even at the shifted scales `K - J` and `K - j`. -/
theorem errata_decomp_complex_mask_conjugation_counterexample :
    ∃ (a : ℤ → ℂ) (b : Fin 1 → ℤ → ℂ) (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ),
      let aHat : ℝ → ℂ := maskFourierSeries a
      let bHat : Fin 1 → ℝ → ℂ := fun r ↦ maskFourierSeries (b r)
      let f := k3RealEigenbasis 1
      (∀ k : ℤ, k ≠ 0 → k ≠ 1 → a k = 0 ∧ ∀ r : Fin 1, b r k = 0) ∧
        (∀ ℓ : Fin 3, k3Eigenvalues ℓ ≤ (2 : ℝ) ^ (2 : ℤ) * Real.pi) ∧
        (∀ x : ℝ, ‖aHat x‖ ^ 2 + ∑ r : Fin 1, ‖bHat r x‖ ^ 2 = 1) ∧
        SatisfiesRefinement αHat βHat aHat bHat ∧
        (∀ ℓ : Fin 3, αHat ((2 : ℝ) ^ (-(2 : ℤ)) * k3Eigenvalues ℓ) = 1) ∧
        (filterBankLowPassOp k3RealEigenbasis k3Eigenvalues aHat 2 1 *ᵥ (fun v ↦ f v) ≠
          lowPassCoeffVec k3RealEigenbasis k3Eigenvalues αHat ((2 : ℤ) - 1) f) ∧
        (filterBankHighPassOp k3RealEigenbasis k3Eigenvalues aHat bHat 2 0 (0 : Fin 1) *ᵥ
            (fun v ↦ f v) ≠
          highPassCoeffVec k3RealEigenbasis k3Eigenvalues βHat 0 ((2 : ℤ) - 0 - 1) f) := by
  let aHat : ℝ → ℂ := maskFourierSeries complexHaarLowMask
  let bHat : Fin 1 → ℝ → ℂ := fun r ↦ maskFourierSeries (complexHaarHighMask r)
  let f := k3RealEigenbasis 1
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hF34_ne : 𝓕 haarBoxScaling (3 / 4) ≠ 0 := by
    rw [fourier_haarBoxScaling_eq]
    simp only [show (3 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte, exp_neg_two_pi_I_three_quarter]
    refine div_ne_zero ?_ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    intro h0; have := congrArg Complex.im h0; norm_num at this
  have hnorm : ∀ ℓ : Fin 3, complexBoxScale ((2 : ℝ) ^ (-(2 : ℤ)) * k3Eigenvalues ℓ) = 1 := by
    intro ℓ; fin_cases ℓ <;> dsimp [complexBoxScale]
    · simp
    · rw [k3Eigenvalues_one, show (2 : ℝ) ^ (-(2 : ℤ)) * 3 = 3 / 4 by norm_num]
      simp only [show (3 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte, div_self hF34_ne]
    · rw [k3Eigenvalues_two, show (2 : ℝ) ^ (-(2 : ℤ)) * 3 = 3 / 4 by norm_num]
      simp only [show (3 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte, div_self hF34_ne]
  have hbox_ref : ∀ ξ : ℝ, 𝓕 haarBoxScaling (2 * ξ) = aHat ξ * 𝓕 haarBoxScaling ξ := fun ξ ↦ by
    dsimp only [aHat]; rw [maskFourierSeries_complexHaarLowMask]
    by_cases hξ : ξ = 0
    · subst hξ; simp [fourier_haarBoxScaling_eq]
    · rw [fourier_haarBoxScaling_eq, fourier_haarBoxScaling_eq]
      simp only [mul_ne_zero two_ne_zero hξ, hξ, ↓reduceIte]
      set c : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ)
      have hc : c ≠ 0 := by simp [c, hξ, Real.pi_ne_zero, Complex.I_ne_zero]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * ((2 * ξ : ℝ) : ℂ) = c + c by
        simp only [c]; push_cast; ring, Complex.exp_add]
      field_simp [hc]; ring
  have href : SatisfiesRefinement complexBoxScale complexBoxWave aHat bHat := by
    rw [satisfiesRefinement_iff]; refine ⟨fun ξ ↦ ?_, fun r ξ ↦ ?_⟩
    · by_cases hξ : ξ = 0
      · subst hξ; dsimp only [complexBoxScale, aHat]
        simp only [mul_zero, ↓reduceIte, maskFourierSeries_complexHaarLowMask, Complex.ofReal_zero,
          Complex.exp_zero]
        norm_num
      · dsimp only [complexBoxScale]
        simp only [mul_ne_zero two_ne_zero hξ, hξ, ↓reduceIte]
        rw [hbox_ref ξ, mul_div_assoc]
    · rw [Subsingleton.elim r 0]; dsimp only [complexBoxWave, bHat]
      rw [mul_div_cancel_left₀ ξ (two_ne_zero' ℝ)]
  have hpou : ∀ x : ℝ, ‖aHat x‖ ^ 2 + ∑ r : Fin 1, ‖bHat r x‖ ^ 2 = 1 := fun x ↦ by
    rw [Fin.sum_univ_one]
    dsimp only [aHat, bHat]
    rw [maskFourierSeries_complexHaarLowMask, maskFourierSeries_complexHaarHighMask]
    set z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
        ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
      Complex.normSq_div, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_one,
      Complex.normSq_eq_norm_sq, hz_norm]
    norm_num [Complex.normSq_ofReal]; ring
  have ha34 : aHat (3 / 4) = (1 + Complex.I) / 2 := by
    dsimp only [aHat]; rw [maskFourierSeries_complexHaarLowMask, exp_neg_two_pi_I_three_quarter]
  have hb34 : bHat 0 (3 / 4) = (1 - Complex.I) / 2 := by
    dsimp only [bHat]; rw [maskFourierSeries_complexHaarHighMask, exp_neg_two_pi_I_three_quarter]
  have hI_ne : (1 + Complex.I) / 2 ≠ (1 - Complex.I) / 2 := by
    intro h; have := congrArg Complex.im h; norm_num at this
  have hsupp : ∀ k : ℤ, k ≠ 0 → k ≠ 1 →
      complexHaarLowMask k = 0 ∧ ∀ r : Fin 1, complexHaarHighMask r k = 0 := fun k hk0 hk1 ↦ by
    simp [complexHaarLowMask, complexHaarHighMask, hk0, hk1]
  refine ⟨complexHaarLowMask, complexHaarHighMask, complexBoxScale, complexBoxWave, hsupp,
    fun ℓ ↦ by fin_cases ℓ <;> simp <;> linarith, hpou, href, hnorm, ?_, ?_⟩
  · rw [filterBankLowPassOp_def, lowPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    have hα32 : complexBoxScale (3 / 2) = (1 + Complex.I) / 2 := by
      have h2 := (satisfiesRefinement_iff.mp href).1 (3 / 4)
      have h34_eq : complexBoxScale (3 / 4) = 1 := by
        rw [show (3 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) * k3Eigenvalues 1 by
          rw [k3Eigenvalues_one]; norm_num]
        exact hnorm 1
      rwa [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num, h34_eq, mul_one, ha34] at h2
    rw [lowPassScaleProd_succ, lowPassScaleProd_zero, mul_one, Nat.cast_zero, add_zero,
      show (2 : ℝ) ^ (-(2 : ℤ)) * k3Eigenvalues 1 = 3 / 4 by rw [k3Eigenvalues_one]; norm_num,
      show k3Eigenvalues 1 / (2 : ℝ) ^ ((2 : ℤ) - 1) = 3 / 2 by rw [k3Eigenvalues_one]; norm_num,
      show maskFourierSeries complexHaarLowMask (3 / 4) = aHat (3 / 4) from rfl, ha34, hα32] at h0
    simp only [map_div₀, map_add, map_one, Complex.conj_I, map_ofNat] at h0
    exact hI_ne h0
  · rw [filterBankHighPassOp_def, highPassCoeffVec_eq_mulVec, spectral_mulVec_basis_one,
      spectral_mulVec_basis_one]
    intro heq; have h0 := mul_right_cancel₀ k3RealEigenbasis_one_zero_ne_zero (congrFun heq 0)
    have hβ32 : complexBoxWave 0 (3 / 2) = (1 - Complex.I) / 2 := by
      have h2 := (satisfiesRefinement_iff.mp href).2 0 (3 / 4)
      have h34_eq : complexBoxScale (3 / 4) = 1 := by
        rw [show (3 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) * k3Eigenvalues 1 by
          rw [k3Eigenvalues_one]; norm_num]
        exact hnorm 1
      rwa [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num, h34_eq, mul_one, hb34] at h2
    rw [Fin.val_zero, highPassScaleSymbol_zero,
      show (2 : ℝ) ^ (-(2 : ℤ)) * k3Eigenvalues 1 = 3 / 4 by rw [k3Eigenvalues_one]; norm_num,
      show k3Eigenvalues 1 / (2 : ℝ) ^ ((2 : ℤ) - 0 - 1) = 3 / 2 by
        rw [k3Eigenvalues_one]; norm_num,
      show maskFourierSeries (complexHaarHighMask 0) (3 / 4) = bHat 0 (3 / 4) from rfl,
      hb34, hβ32] at h0
    simp only [map_div₀, map_sub, map_one, Complex.conj_I, map_ofNat, sub_neg_eq_add] at h0
    exact hI_ne.symm h0

/-! ### 4. Power-Spectrum Pooling `ℓ₂` Norm Inequality vs. Energy Sum Conservation -/

private lemma sqrt_sum_sq_lt_one {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs0 : ∀ i, 0 ≤ s i) (hsum : ∑ i, s i = 1) {i₀ : ι} (hpos : 0 < s i₀) (hlt : s i₀ < 1) :
    Real.sqrt (∑ i, (s i) ^ 2) < 1 := by
  have hle : ∀ i, s i ≤ 1 := fun i ↦
    hsum ▸ Finset.single_le_sum (fun j _ ↦ hs0 j) (Finset.mem_univ i)
  have hsq : (∑ i, (s i) ^ 2) < 1 := hsum ▸
    Finset.sum_lt_sum (fun i _ ↦ by nlinarith [hs0 i, hle i]) ⟨i₀, Finset.mem_univ i₀, by nlinarith⟩
  exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq).trans_eq Real.sqrt_one

/-- On `errataK3Network` at two scales (`J₁ = 1`, `J = 2`, `n = 1`), there exist a refinement pair
`(αHat, βHat)` forming a tight Parseval framelet system and a unit-norm feature matrix `X` whose
`spectralPoolSpectrum` entries sum to `1` while having Euclidean `ℓ₂` norm strictly below `1`. -/
theorem errata_spectralPoolSpectrum_l2_norm_lt :
    ∃ (αHat : ℝ → ℂ) (βHat : Fin 1 → ℝ → ℂ) (X : Matrix (Fin 3) (Fin 1) ℂ),
      SatisfiesRefinement αHat βHat
        (fun x ↦ (haarLowFilterSymbol x : ℂ)) (fun _ x ↦ (haarHighFilterSymbol x : ℂ)) ∧
      FiniteFrame.IsParseval ℂ
        (undecimatedFrameletSystem k3RealEigenbasis k3Eigenvalues αHat βHat 1 2) ∧
      (∑ i : Fin 1, ‖featureCol X i‖ ^ 2) = 1 ∧
      (∑ ch : SpectralPoolChannel 1 2 1, ∑ i : Fin 1,
        spectralPoolSpectrum k3RealEigenbasis k3Eigenvalues αHat βHat 1 2 X ch i) = 1 ∧
      Real.sqrt (∑ ch : SpectralPoolChannel 1 2 1, ∑ i : Fin 1,
        (spectralPoolSpectrum k3RealEigenbasis k3Eigenvalues αHat βHat 1 2 X ch i) ^ 2) <
        Real.sqrt (∑ i : Fin 1, ‖featureCol X i‖ ^ 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let αHat := haarNormLow (3 / 8)
  let βHat := haarNormHigh (3 / 8)
  let X : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun v _ ↦ k3RealEigenbasis 1 v
  have hα38 : αHat (3 / 8) = 1 := haarNormLow_self (by norm_num) (by linarith)
  have hnorm8 : ∀ ℓ : Fin 3, ‖αHat (k3Eigenvalues ℓ / (2 : ℝ) ^ ((2 : ℕ) + 1 : ℤ))‖ = 1 := by
    intro ℓ; fin_cases ℓ <;> dsimp
    · simp [αHat, haarNormLow]
    · rw [k3Eigenvalues_one, show (3 : ℝ) / (2 : ℝ) ^ (3 : ℤ) = 3 / 8 by norm_num, hα38, norm_one]
    · rw [k3Eigenvalues_two, show (3 : ℝ) / (2 : ℝ) ^ (3 : ℤ) = 3 / 8 by norm_num, hα38, norm_one]
  have hpou : ∀ x : ℝ, ‖(haarLowFilterSymbol x : ℂ)‖ ^ 2 +
      ∑ _r : Fin 1, ‖(haarHighFilterSymbol x : ℂ)‖ ^ 2 = 1 := fun x ↦ by
    rw [Fin.sum_univ_one]; simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact haarFilterSymbol_partition_of_unity x
  have hP : FiniteFrame.IsParseval ℂ
      (undecimatedFrameletSystem k3RealEigenbasis k3Eigenvalues αHat βHat 1 2) :=
    ufsTightAllScales_iff.mp (ufsTightAllScales_of_global_partition_of_unity k3RealEigenbasis
      k3Eigenvalues (by decide : 1 ≤ 2) (satisfiesRefinement_haarNorm (3 / 8)) hpou hnorm8).1 1
      (by decide)
  have hXcol : featureCol X 0 = k3RealEigenbasis 1 := by ext v; simp [X]
  have hXnorm : (∑ i : Fin 1, ‖featureCol X i‖ ^ 2) = 1 := by
    rw [Fin.sum_univ_one, hXcol, k3RealEigenbasis.norm_eq_one]; norm_num
  have hsum1 : (∑ ch : SpectralPoolChannel 1 2 1, ∑ i : Fin 1,
      spectralPoolSpectrum k3RealEigenbasis k3Eigenvalues αHat βHat 1 2 X ch i) = 1 := by
    rw [sum_spectralPoolSpectrum_eq_frobenius_sq _ _ _ _ _ _ hP X, hXnorm]
  refine ⟨αHat, βHat, X, satisfiesRefinement_haarNorm (3 / 8), hP, hXnorm, hsum1, ?_⟩
  let ch₀ : SpectralPoolChannel 1 2 1 := Sum.inr (⟨2, by decide⟩, 0)
  let s : SpectralPoolChannel 1 2 1 → ℝ :=
    fun ch ↦ spectralPoolSpectrum k3RealEigenbasis k3Eigenvalues αHat βHat 1 2 X ch 0
  have hs0 : ∀ ch, 0 ≤ s ch := by
    rintro (⟨⟩ | ⟨j, r⟩) <;> dsimp only [s]
    · rw [spectralPoolSpectrum_inl]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · rw [spectralPoolSpectrum_inr]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_ch₀ : s ch₀ = Real.sin (3 / 16) ^ 2 := by
    dsimp only [s, ch₀]
    rw [spectralPoolSpectrum_inr, hXcol, sum_norm_graphInner_highPassFramelet_sq,
      highPassProj_eq_sum_fourier]
    have hfc : ∀ ℓ : Fin 3, graphFourierCoeff k3RealEigenbasis (k3RealEigenbasis 1) ℓ =
        if ℓ = 1 then 1 else 0 := fun ℓ ↦ by
      rw [graphFourierCoeff_eq_inner, k3RealEigenbasis.inner_eq_ite]
    have hβ : βHat 0 (k3Eigenvalues 1 / (2 : ℝ) ^ (2 : ℤ)) = (Real.sin (3 / 16) : ℂ) := by
      dsimp only [βHat, haarNormHigh]
      rw [k3Eigenvalues_one, show (3 : ℝ) / (2 : ℝ) ^ (2 : ℤ) = 3 / 4 by norm_num,
        show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num, show haarNormLow (3 / 8) (3 / 8) = 1 from hα38,
        mul_one, haarHighFilterSymbol_def, show (3 / 8 : ℝ) / 2 = 3 / 16 by norm_num]
    simp_rw [hfc, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, inner_smul_left, k3RealEigenbasis.inner_eq_one,
      mul_one, hβ, Complex.norm_real, Real.norm_eq_abs]
    rw [← Complex.ofReal_pow, sq_abs, Complex.conj_ofReal]; exact RCLike.ofReal_re _
  have hsin_pos : 0 < Real.sin (3 / 16) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hsin_lt : Real.sin (3 / 16) < 1 := Real.sin_pi_div_two ▸
    Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  rw [hXnorm, Real.sqrt_one, show (∑ ch : SpectralPoolChannel 1 2 1, ∑ i : Fin 1,
    (spectralPoolSpectrum k3RealEigenbasis k3Eigenvalues αHat βHat 1 2 X ch i) ^ 2) =
    ∑ ch, (s ch) ^ 2 from Finset.sum_congr rfl fun ch _ ↦ Fin.sum_univ_one _]
  exact sqrt_sum_sq_lt_one (s := s) (i₀ := ch₀) hs0
    (by rw [← hsum1]; exact Finset.sum_congr rfl fun ch _ ↦ (Fin.sum_univ_one _).symm)
    (by rw [hs_ch₀]; positivity) (by rw [hs_ch₀]; nlinarith)

/-- On `errataK3Network` at two scales (`K = 1`, `J = 2`, `n = 1`), there exist spatial filter
polynomials `(T₀, T)` with `(𝒲^\natural)ᵀ * 𝒲^\natural = 1` and a unit-norm feature matrix `X`
whose `ufgPoolSpectrum` sum is `1` and `ufgPoolRms` preserves Frobenius norm, whereas the Euclidean
`ℓ₂` norm of `ufgPoolSpectrum` is strictly less than `1`. -/
theorem errata_ufgPoolSpectrum_l2_norm_lt :
    let L := errataK3Network.laplacianMatrix
    ∃ (T₀ : Polynomial ℝ) (T : Fin 1 → Polynomial ℝ) (X : Matrix (Fin 3) (Fin 1) ℝ),
      (stackedAnalysisMatrix L T₀ T 1 2)ᵀ * stackedAnalysisMatrix L T₀ T 1 2 = 1 ∧
      (∑ v : Fin 3, ∑ i : Fin 1, (X v i) ^ 2) = 1 ∧
      (∑ ch : FrameletChannel 2 1, ∑ i : Fin 1, ufgPoolSpectrum L T₀ T 1 2 X ch i) = 1 ∧
      Real.sqrt (∑ ch : FrameletChannel 2 1, ∑ i : Fin 1,
        (ufgPoolRms L T₀ T 1 2 X ch i) ^ 2) =
        Real.sqrt (∑ v : Fin 3, ∑ i : Fin 1, (X v i) ^ 2) ∧
      Real.sqrt (∑ ch : FrameletChannel 2 1, ∑ i : Fin 1,
        (ufgPoolSpectrum L T₀ T 1 2 X ch i) ^ 2) <
        Real.sqrt (∑ v : Fin 3, ∑ i : Fin 1, (X v i) ^ 2) := by
  intro L
  let q : Polynomial ℝ :=
    Polynomial.C (2 / 9) * Polynomial.X * (Polynomial.C (9 / 2) - Polynomial.X)
  let T₀ : Polynomial ℝ := 1 - Polynomial.C (2 / 5) * q
  let T : Fin 1 → Polynomial ℝ := fun _ ↦ Polynomial.C (4 / 5) * q
  let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun v _ ↦ k3RealEntry 1 v
  have hpou : ∀ (m : ℕ), m < 2 → ∀ ℓ : Fin 3,
      T₀.eval ((2 : ℝ) ^ (-(1 : ℤ) + (m : ℤ)) * k3Eigenvalues ℓ) ^ 2 +
        ∑ r : Fin 1, (T r).eval ((2 : ℝ) ^ (-(1 : ℤ) + (m : ℤ)) * k3Eigenvalues ℓ) ^ 2 = 1 := by
    intro m hm ℓ; rw [Fin.sum_univ_one]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> fin_cases ℓ <;>
      simp [T₀, T, q] <;> norm_num
  have hrec : (stackedAnalysisMatrix L T₀ T 1 2)ᵀ * stackedAnalysisMatrix L T₀ T 1 2 = 1 := by
    ext u v
    have hcol := norm_polyReconstruct_decomp_sub_self_le k3RealEigenbasis k3Eigenvalues L
      complexLaplacianMatrix_errataK3Network_eq_real
      (fun x ↦ T₀.eval x) (fun r x ↦ (T r).eval x) T₀ T 1 2 le_rfl hpou
      (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (EuclideanSpace.single v (1 : ℝ))
    simp only [add_zero, one_pow, sub_self, mul_zero, zero_mul, norm_le_zero_iff,
      sub_eq_zero] at hcol
    have hv : polyReconstruct L T₀ T 1 2
        (polyLowPassOp L T₀ 1 2 *ᵥ fun w ↦ (EuclideanSpace.single v (1 : ℝ)) w)
        (fun m r ↦ polyHighPassOp L T₀ T 1 r m *ᵥ fun w ↦ (EuclideanSpace.single v (1 : ℝ)) w) u =
        (EuclideanSpace.single v (1 : ℝ)) u :=
      congrArg (fun g : EuclideanSpace ℝ (Fin 3) ↦ g u) hcol
    have hstk := congrFun (transpose_stackedAnalysisMatrix_mulVec_mulVec L T₀ T 1 2
      (fun w ↦ (EuclideanSpace.single v (1 : ℝ)) w)) u
    rw [Matrix.mulVec_mulVec] at hstk; rw [← hstk] at hv
    have hsingle : (fun w ↦ (EuclideanSpace.single v (1 : ℝ)) w) = Pi.single v 1 := by
      ext w; simp [EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
    rw [hsingle, Matrix.mulVec_single_one] at hv
    exact hv.trans (by simp [EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply])
  have hXnorm : (∑ v : Fin 3, ∑ i : Fin 1, (X v i) ^ 2) = 1 := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, X, Matrix.of_apply, k3RealEntry]
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum1 : (∑ ch : FrameletChannel 2 1, ∑ i : Fin 1, ufgPoolSpectrum L T₀ T 1 2 X ch i) = 1 :=
    (sum_ufgPoolSpectrum_eq_frobenius_sq L T₀ T 1 2 hrec X).trans hXnorm
  refine ⟨T₀, T, X, hrec, hXnorm, hsum1, sqrt_sum_ufgPoolRms_sq_eq_frobenius L T₀ T 1 2 hrec X, ?_⟩
  let ch₀ : FrameletChannel 2 1 := Sum.inr (0, 0)
  let s : FrameletChannel 2 1 → ℝ := fun ch ↦ ufgPoolSpectrum L T₀ T 1 2 X ch 0
  have hs_ch₀ : s ch₀ = 16 / 25 := by
    have hXC : (fun v : Fin 3 ↦ (X v 0 : ℂ)) = fun v ↦ k3RealEigenbasis 1 v := by
      ext v; rw [k3RealEigenbasis_eq_vec]; rfl
    have hentry : ∀ p : Fin 3,
        (polyChannelOp L T₀ T 1 2 ch₀ * X) p 0 = (4 / 5 : ℝ) * X p 0 := fun p ↦ by
      apply Complex.ofReal_injective
      have hm : (((polyHighPassOp L T₀ T 1 0 (0 : Fin 2) * X) p 0 : ℝ) : ℂ) =
          (((polyHighPassOp L T₀ T 1 0 (0 : Fin 2)).map Complex.ofReal) *ᵥ
            fun v ↦ (X v 0 : ℂ)) p := by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [polyChannelOp_inr, hm, map_ofReal_polyHighPassOp k3RealEigenbasis k3Eigenvalues L
        complexLaplacianMatrix_errataK3Network_eq_real T₀ T 1 0 (0 : Fin 2), hXC,
        spectral_mulVec_basis_one]
      dsimp only; rw [← congrFun hXC p, Complex.ofReal_mul]; congr 1; norm_cast
      simp [highPassPolySymbol_def, T, q]; norm_num
    simp only [s, ufgPoolSpectrum_def, hentry, mul_pow, ← Finset.mul_sum]
    rw [show (∑ p : Fin 3, (X p 0) ^ 2) = 1 by simpa [Fin.sum_univ_one] using hXnorm]; norm_num
  rw [hXnorm, Real.sqrt_one, show (∑ ch : FrameletChannel 2 1, ∑ i : Fin 1,
    (ufgPoolSpectrum L T₀ T 1 2 X ch i) ^ 2) = ∑ ch, (s ch) ^ 2 from
    Finset.sum_congr rfl fun ch _ ↦ Fin.sum_univ_one _]
  exact sqrt_sum_sq_lt_one (s := s) (i₀ := ch₀)
    (fun ch ↦ by dsimp only [s]; rw [ufgPoolSpectrum_def]; positivity)
    (by rw [← hsum1]; exact Finset.sum_congr rfl fun ch _ ↦ (Fin.sum_univ_one _).symm)
    (by rw [hs_ch₀]; norm_num) (by rw [hs_ch₀]; norm_num)

/-! ### 5. Unsquared Constrained LASSO Objective vs. Squared-Residual Soft Thresholding -/

/-- Literal printed constrained LASSO objective `∑ i, (y_i - α - (A *ᵥ β)_i)`. -/
def literalLassoLinearObj {Obs Pred : Type*} [Fintype Obs] [Fintype Pred]
    (A : Matrix Obs Pred ℝ) (y : Obs → ℝ) (α : ℝ) (β : Pred → ℝ) : ℝ :=
  ∑ i : Obs, (y i - α - (A *ᵥ β) i)

theorem literalLassoLinearObj_def {Obs Pred : Type*} [Fintype Obs] [Fintype Pred]
    (A : Matrix Obs Pred ℝ) (y : Obs → ℝ) (α : ℝ) (β : Pred → ℝ) :
    literalLassoLinearObj A y α β = ∑ i : Obs, (y i - α - (A *ᵥ β) i) := by rfl

/-- Over any nonempty observation set and nonnegative `ℓ₁` radius `0 ≤ t`, `literalLassoLinearObj`
is unbounded below in `α`, so no global minimizer exists. -/
theorem errata_lasso_linear_unbounded_below {Obs Pred : Type*} [Fintype Obs] [Nonempty Obs]
    [Fintype Pred] (A : Matrix Obs Pred ℝ) (y : Obs → ℝ) {t : ℝ} (ht : 0 ≤ t) (B : ℝ) :
    ∃ (α : ℝ) (β : Pred → ℝ),
      (∑ j : Pred, |β j| ≤ t) ∧ literalLassoLinearObj A y α β < B := by
  have hN : (0 : ℝ) < (Fintype.card Obs : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let α : ℝ := ((∑ i : Obs, y i) - B) / (Fintype.card Obs : ℝ) + 1
  refine ⟨α, 0, by simp [ht], ?_⟩
  rw [literalLassoLinearObj_def, Matrix.mulVec_zero]
  simp only [Pi.zero_apply, sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hmul : (Fintype.card Obs : ℝ) * α = ((∑ i : Obs, y i) - B) + (Fintype.card Obs : ℝ) := by
    dsimp [α]; field_simp [hN.ne']
  linarith

/-- Even with fixed intercept `α = 0`, an orthonormal design matrix `Aᵀ * A = 1`, and `0 ≤ lam`,
`βHat := Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)` fails to minimize
`literalLassoLinearObj A y 0` over `{β | ∑ j, |β j| ≤ ∑ j, |βHat j|}`, whereas
`orthonormal_lasso_constrained_residual_le_iff_eq` gives strict squared-residual optimality on the
identical instance. -/
theorem errata_lasso_linear_fixed_intercept_not_softThreshold :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (y : Fin 3 → ℝ) (lam : ℝ) (β' : Fin 2 → ℝ),
      Aᵀ * A = 1 ∧ 0 ≤ lam ∧
      (∑ j : Fin 2, |β' j|) ≤
        ∑ j : Fin 2, |Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y) j| ∧
      literalLassoLinearObj A y 0 β' <
        literalLassoLinearObj A y 0 (Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)) ∧
      (∑ i : Fin 3,
          (y i - (A *ᵥ Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)) i) ^ 2) <
        ∑ i : Fin 3, (y i - (A *ᵥ β') i) ^ 2 := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 3 / 5 else if i = 2 ∧ j = 1 then 4 / 5 else 0
  let y : Fin 3 → ℝ := ![2, 6 / 5, 8 / 5]
  let β' : Fin 2 → ℝ := ![0, 2]
  have hA : Aᵀ * A = 1 := by
    ext j k; rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> fin_cases k <;> simp [A]; norm_num
  have hATy : Aᵀ *ᵥ y = ![2, 2] := by
    ext j; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; fin_cases j <;> simp [A, y]; norm_num
  have hβHat : Optimization.vecSoftThreshold (fun _ ↦ 1) (Aᵀ *ᵥ y) = ![1, 1] := by
    ext j; rw [Optimization.vecSoftThreshold_apply, hATy]
    have hst : Real.softThreshold 1 2 = 1 := by
      rw [Real.softThreshold_of_ge (zero_le_one' ℝ) (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
    fin_cases j <;> simp [hst]
  have hball : PaperLib.Matrix.vecL1Norm β' ≤
      PaperLib.Matrix.vecL1Norm (Optimization.vecSoftThreshold (fun _ ↦ 1) (Aᵀ *ᵥ y)) := by
    rw [PaperLib.Matrix.vecL1Norm_def, PaperLib.Matrix.vecL1Norm_def, hβHat,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [β']; norm_num
  have hne : β' ≠ Optimization.vecSoftThreshold (fun _ ↦ 1) (Aᵀ *ᵥ y) := by
    rw [hβHat]; intro h; have := congrFun h 0; norm_num [β'] at this
  have hopt := orthonormal_lasso_constrained_residual_le_iff_eq hA (zero_le_one' ℝ) y hball
  refine ⟨A, y, 1, β', hA, zero_le_one,
    by simpa [PaperLib.Matrix.vecL1Norm_def] using hball, ?_, ?_⟩
  · rw [hβHat, literalLassoLinearObj_def, literalLassoLinearObj_def, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [A, y, β', Matrix.mulVec, dotProduct]; norm_num
  · simpa only [PaperLib.Matrix.vecL2NormSq_def, Pi.sub_apply] using
      lt_of_le_of_ne hopt.1 fun heq ↦ hne (hopt.2.mp heq.symm.le)

end Papers.arxiv_2102_06986
