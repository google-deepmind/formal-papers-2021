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

public import PaperLib.Optimization.Sparse.LassoScreening
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2102_06986.Defs

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Framelet Graph Convolution, Shrinkage Denoising, Spectral GNNs, and Framelet Pooling

This module formalizes Sections 4, 5, 6, and 7 together with Appendices D and E of Xuebin Zheng,
Bingxin Zhou, Junbin Gao, Yu Guang Wang, Pietro Liò, Ming Li, and Guido Montúfar,
*How Framelets Enhance Graph Neural Networks* (`arXiv:2102.06986v3`).

## Main declarations

* `Papers.arxiv_2102_06986.stackedSynthesisMatrix`, `Papers.arxiv_2102_06986.ufgConvRelu`,
  `Papers.arxiv_2102_06986.channelShrinkage`, `Papers.arxiv_2102_06986.frameletShrinkage`,
  `Papers.arxiv_2102_06986.ufgConvShrinkage`,
  `Papers.arxiv_2102_06986.ufgConvShrinkage_zero_unit_eq`.
* `Papers.arxiv_2102_06986.softThreshold_eq_sign_mul_posPart`,
  `Papers.arxiv_2102_06986.universalThreshold`, `Papers.arxiv_2102_06986.nonzeroCount`,
  `Papers.arxiv_2102_06986.compressionRatio`, `Papers.arxiv_2102_06986.noisySignal`,
  `Papers.arxiv_2102_06986.polyHighPassOp_laplacianMatrix_const_noisy_eq_zero`,
  `Papers.arxiv_2102_06986.orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold`,
  `Papers.arxiv_2102_06986.orthonormal_lasso_constrained_residual_le_iff_eq`,
  `Papers.arxiv_2102_06986.orthonormal_centered_lasso_intercept_residual_le_iff_eq`,
  `Papers.arxiv_2102_06986.orthonormal_centered_lasso_intercept_of_l1_bound`.
* `Papers.arxiv_2102_06986.spectralCNNConv`, `Papers.arxiv_2102_06986.chebyshevGNNConv`,
  `Papers.arxiv_2102_06986.graphWaveletConv`, `Papers.arxiv_2102_06986.orthogonalWaveletConv`,
  `Papers.arxiv_2102_06986.chebyshevGNNConv_eq_spectralCNNConv`.
* `Papers.arxiv_2102_06986.ufgPoolSum`, `Papers.arxiv_2102_06986.ufgPoolSpectrum`,
  `Papers.arxiv_2102_06986.ufgPoolRms`, `Papers.arxiv_2102_06986.spectralPoolSpectrum`,
  `Papers.arxiv_2102_06986.sum_spectralPoolSpectrum_eq_frobenius_sq`,
  `Papers.arxiv_2102_06986.sum_ufgPoolSpectrum_eq_frobenius_sq`,
  `Papers.arxiv_2102_06986.laplacianMatrix_map`,
  `Papers.arxiv_2102_06986.ufgPoolSum_laplacianMatrix_map`,
  `Papers.arxiv_2102_06986.ufgPoolSpectrum_laplacianMatrix_map`.

## Source correspondence

* `camera_ready.tex:247-260, 277, 1047` (``,
  ``, ``): `UFGConv-R` and `UFGConv-S`.
* `camera_ready.tex:262-313, 797-819` (``,
  ``, ``, ``):
  soft thresholding, universal threshold, compression ratio, perturbation denoising, and LASSO.
* `camera_ready.tex:820-843` (``): spectral-based GNN comparison.
* `camera_ready.tex:315-337` (``): `UFGPool-SUM` and `UFGPool-Spectrum`.

## Formalization Notes

* In `camera_ready.tex:335`, `UFGPool-Spectrum` sums squared framelet coefficients per channel and
  writes `‖X^{pooled}‖ = ‖X^{in}‖`; the sum of `UFGPool-Spectrum` entries equals `‖X^{in}‖_F²`
  (`sum_spectralPoolSpectrum_eq_frobenius_sq`, `sum_ufgPoolSpectrum_eq_frobenius_sq`), while the
  Euclidean norm equality holds for `ufgPoolRms`.
* In `camera_ready.tex:813` (``), the displayed LASSO objective omits the
  exponent `2` on `(y_i - α - ∑_j β_j x_{i,j})²`;
  `orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold`,
  `orthonormal_lasso_constrained_residual_le_iff_eq`, and
  `orthonormal_centered_lasso_intercept_residual_le_iff_eq` formalize squared-residual LASSO
  optimality via canonical `Optimization.weightedLassoObj`, `Optimization.IsWeightedLassoMin`,
  `Optimization.vecSoftThreshold`, `Matrix.vecL2NormSq`, and `Matrix.vecL1Norm`, contrasted with the
  literal printed expressions in `Papers/arxiv_2102_06986/Errata.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_06986

open PaperLib Matrix Finset
open scoped InnerProductSpace BigOperators

/-! ### 1. Framelet Graph Convolution (`UFGConv-R` and `UFGConv-S`) -/

section ShrinkageOperators

variable {J n : ℕ} {V Feat : Type*}

/-- Channel-wise soft-thresholding operator applying threshold `τ ch` to channel `ch`. -/
noncomputable def channelShrinkage (τ : FrameletChannel J n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) : Matrix (FrameletChannel J n × V) Feat ℝ :=
  Matrix.of fun ⟨ch, v⟩ j ↦ Real.softThreshold (τ ch) (Y (ch, v) j)
theorem channelShrinkage_def (τ : FrameletChannel J n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    channelShrinkage τ Y =
      Matrix.of fun ⟨ch, v⟩ j ↦ Real.softThreshold (τ ch) (Y (ch, v) j) := by rfl
@[simp] theorem channelShrinkage_apply (τ : FrameletChannel J n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) (ch : FrameletChannel J n) (v : V) (j : Feat) :
    channelShrinkage τ Y (ch, v) j = Real.softThreshold (τ ch) (Y (ch, v) j) := by rfl

/-- Threshold schedule assigning `0` to `Sum.inl ()` and `lam m r` to `Sum.inr (m, r)`. -/
def frameletThreshold (lam : Fin J → Fin n → ℝ) : FrameletChannel J n → ℝ
  | Sum.inl () => 0
  | Sum.inr (m, r) => lam m r
@[simp] theorem frameletThreshold_inl (lam : Fin J → Fin n → ℝ) :
    frameletThreshold lam (Sum.inl ()) = 0 := by rfl
@[simp] theorem frameletThreshold_inr (lam : Fin J → Fin n → ℝ) (m : Fin J) (r : Fin n) :
    frameletThreshold lam (Sum.inr (m, r)) = lam m r := by rfl

/-- Nonnegativity of `frameletThreshold lam` whenever all high-pass thresholds are nonnegative. -/
theorem frameletThreshold_nonneg {lam : Fin J → Fin n → ℝ} (hlam : ∀ m r, 0 ≤ lam m r)
    (ch : FrameletChannel J n) : 0 ≤ frameletThreshold lam ch := by
  cases ch with
  | inl u => cases u; rw [frameletThreshold_inl]
  | inr mr => rw [frameletThreshold_inr]; exact hlam mr.1 mr.2

/-- High-pass framelet shrinkage keeping coarse low-pass entries unthresholded and applying
`Real.softThreshold (lam m r)` to each high-pass band `Sum.inr (m, r)`. -/
noncomputable def frameletShrinkage (lam : Fin J → Fin n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) : Matrix (FrameletChannel J n × V) Feat ℝ :=
  channelShrinkage (frameletThreshold lam) Y

/-- `frameletShrinkage lam` is `channelShrinkage` with threshold schedule `frameletThreshold`. -/
theorem frameletShrinkage_eq_channelShrinkage (lam : Fin J → Fin n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    frameletShrinkage lam Y = channelShrinkage (frameletThreshold lam) Y := by rfl
@[simp] theorem frameletShrinkage_inl (lam : Fin J → Fin n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) (v : V) (j : Feat) :
    frameletShrinkage lam Y (Sum.inl (), v) j = Y (Sum.inl (), v) j := by
  rw [frameletShrinkage_eq_channelShrinkage, channelShrinkage_apply, frameletThreshold_inl,
    Real.softThreshold_zero_left]
@[simp] theorem frameletShrinkage_inr (lam : Fin J → Fin n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) (m : Fin J) (r : Fin n) (v : V) (j : Feat) :
    frameletShrinkage lam Y (Sum.inr (m, r), v) j =
      Real.softThreshold (lam m r) (Y (Sum.inr (m, r), v) j) := by
  rw [frameletShrinkage_eq_channelShrinkage, channelShrinkage_apply, frameletThreshold_inr]
@[simp] theorem frameletShrinkage_zero (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    frameletShrinkage 0 Y = Y := by
  ext ⟨ch, v⟩ j; cases ch with
  | inl u => cases u; exact frameletShrinkage_inl 0 Y v j
  | inr mr => rw [frameletShrinkage_inr, Pi.zero_apply, Pi.zero_apply, Real.softThreshold_zero_left]

end ShrinkageOperators

section FrameletConvolution

variable {V FeatIn FeatOut : Type*} [Fintype V] [DecidableEq V] [Fintype FeatIn]
  (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ)

/-- Horizontally stacked `|V| × (n * J + 1) * |V|` framelet synthesis matrix `(𝒲^\natural)ᵀ`. -/
noncomputable def stackedSynthesisMatrix : Matrix V (FrameletChannel J n × V) ℝ :=
  (stackedAnalysisMatrix L T₀ T K J)ᵀ
theorem stackedSynthesisMatrix_def :
    stackedSynthesisMatrix L T₀ T K J = (stackedAnalysisMatrix L T₀ T K J)ᵀ := by rfl
@[simp] theorem stackedSynthesisMatrix_apply (v : V) (ch : FrameletChannel J n) (p : V) :
    stackedSynthesisMatrix L T₀ T K J v (ch, p) = polyChannelOp L T₀ T K J ch p v := by
  rw [stackedSynthesisMatrix_def, Matrix.transpose_apply, stackedAnalysisMatrix_apply]

/-- Undecimated framelet graph convolution with spatial ReLU activation (`UFGConv-R`). -/
noncomputable def ufgConvRelu (θ : FrameletChannel J n × V → ℝ) (X : Matrix V FeatIn ℝ)
    (W : Matrix FeatIn FeatOut ℝ) : Matrix V FeatOut ℝ :=
  (stackedSynthesisMatrix L T₀ T K J *
    (Matrix.diagonal θ * (stackedAnalysisMatrix L T₀ T K J * (X * W)))).map NeuralNetwork.relu
theorem ufgConvRelu_def (θ : FrameletChannel J n × V → ℝ) (X : Matrix V FeatIn ℝ)
    (W : Matrix FeatIn FeatOut ℝ) :
    ufgConvRelu L T₀ T K J θ X W = (stackedSynthesisMatrix L T₀ T K J *
      (Matrix.diagonal θ * (stackedAnalysisMatrix L T₀ T K J * (X * W)))).map
        NeuralNetwork.relu := by rfl
@[simp] theorem ufgConvRelu_apply (θ : FrameletChannel J n × V → ℝ) (X : Matrix V FeatIn ℝ)
    (W : Matrix FeatIn FeatOut ℝ) (v : V) (j : FeatOut) :
    ufgConvRelu L T₀ T K J θ X W v j = NeuralNetwork.relu ((stackedSynthesisMatrix L T₀ T K J *
      (Matrix.diagonal θ * (stackedAnalysisMatrix L T₀ T K J * (X * W)))) v j) := by rfl

/-- Every output entry of `ufgConvRelu` is nonnegative. -/
theorem ufgConvRelu_entry_nonneg (θ : FrameletChannel J n × V → ℝ) (X : Matrix V FeatIn ℝ)
    (W : Matrix FeatIn FeatOut ℝ) (v : V) (j : FeatOut) :
    0 ≤ ufgConvRelu L T₀ T K J θ X W v j := NeuralNetwork.relu_nonneg _

/-- Undecimated framelet graph convolution with framelet-domain shrinkage (`UFGConv-S`). -/
noncomputable def ufgConvShrinkage (lam : Fin J → Fin n → ℝ) (θ : FrameletChannel J n × V → ℝ)
    (X : Matrix V FeatIn ℝ) (W : Matrix FeatIn FeatOut ℝ) : Matrix V FeatOut ℝ :=
  stackedSynthesisMatrix L T₀ T K J *
    frameletShrinkage lam (Matrix.diagonal θ * (stackedAnalysisMatrix L T₀ T K J * (X * W)))
theorem ufgConvShrinkage_def (lam : Fin J → Fin n → ℝ) (θ : FrameletChannel J n × V → ℝ)
    (X : Matrix V FeatIn ℝ) (W : Matrix FeatIn FeatOut ℝ) :
    ufgConvShrinkage L T₀ T K J lam θ X W = stackedSynthesisMatrix L T₀ T K J *
      frameletShrinkage lam
        (Matrix.diagonal θ * (stackedAnalysisMatrix L T₀ T K J * (X * W))) := by rfl

/-- Exact signal reconstruction in `ufgConvShrinkage` when `lam = 0`, `θ = 1`, `W = 1`, and
`(𝒲^\natural)ᵀ * 𝒲^\natural = 1`. -/
theorem ufgConvShrinkage_zero_unit_eq [DecidableEq FeatIn]
    (hrec : (stackedAnalysisMatrix L T₀ T K J)ᵀ * stackedAnalysisMatrix L T₀ T K J = 1)
    (X : Matrix V FeatIn ℝ) : ufgConvShrinkage L T₀ T K J 0 1 X 1 = X := by
  have hdiag : Matrix.diagonal (1 : FrameletChannel J n × V → ℝ) = 1 := Matrix.diagonal_one
  rw [ufgConvShrinkage_def, Matrix.mul_one, hdiag, Matrix.one_mul, frameletShrinkage_zero,
    stackedSynthesisMatrix_def, ← Matrix.mul_assoc, hrec, Matrix.one_mul]

end FrameletConvolution

/-! ### 2. Soft-Thresholding, Compression Ratio, Perturbation Stability, and LASSO -/

section ShrinkageCompression

/-- For `0 ≤ lam`, scalar soft thresholding equals `sgn(x) * max (|x| - lam) 0`. -/
theorem softThreshold_eq_sign_mul_posPart {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    Real.softThreshold lam x = Real.sign x * max (|x| - lam) 0 := by
  rcases le_or_gt |x| lam with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, max_eq_right (by linarith), mul_zero]
  · rcases lt_abs.mp habs with hx | hx
    · have hxpos : 0 < x := by linarith
      rw [Real.softThreshold_of_ge hlam hx.le, Real.sign_of_pos hxpos, one_mul,
        abs_of_pos hxpos, max_eq_left (by linarith)]
    · have hxneg : x < 0 := by linarith
      rw [Real.softThreshold_of_le_neg hlam (by linarith), Real.sign_of_neg hxneg,
        abs_of_neg hxneg, max_eq_left (by linarith)]; ring

/-- Donoho–Johnstone universal threshold `σ * √(2 log N) / √N`. -/
noncomputable def universalThreshold (σ : ℝ) (N : ℕ) : ℝ :=
  σ * Real.sqrt (2 * Real.log N) / Real.sqrt N
theorem universalThreshold_def (σ : ℝ) (N : ℕ) :
    universalThreshold σ N = σ * Real.sqrt (2 * Real.log N) / Real.sqrt N := by rfl

/-- Nonnegativity of `universalThreshold σ N` for `0 ≤ σ`. -/
theorem universalThreshold_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) : 0 ≤ universalThreshold σ N :=
  div_nonneg (mul_nonneg hσ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

@[simp] theorem universalThreshold_one (σ : ℝ) : universalThreshold σ 1 = 0 := by
  simp [universalThreshold_def]

/-- Strict positivity of `universalThreshold σ N` for `0 < σ` and `2 ≤ N`. -/
theorem universalThreshold_pos {σ : ℝ} {N : ℕ} (hσ : 0 < σ) (hN : 2 ≤ N) :
    0 < universalThreshold σ N := by
  rw [universalThreshold_def]
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact div_pos (mul_pos hσ (Real.sqrt_pos.mpr (by linarith))) (Real.sqrt_pos.mpr hNpos)

section ArrayCompression

variable {Idx : Type*} [Fintype Idx]

/-- Number of nonzero entries in a finite real array `Y : Idx → ℝ`. -/
noncomputable def nonzeroCount (Y : Idx → ℝ) : ℕ :=
  ∑ i : Idx, @ite ℕ (Y i ≠ 0) (Classical.propDecidable _) 1 0
theorem nonzeroCount_def (Y : Idx → ℝ) :
    nonzeroCount Y = ∑ i : Idx, @ite ℕ (Y i ≠ 0) (Classical.propDecidable _) 1 0 := by rfl

/-- Filter-cardinality characterization of `nonzeroCount`. -/
theorem nonzeroCount_eq_card_filter (Y : Idx → ℝ) [DecidablePred fun i ↦ Y i ≠ 0] :
    nonzeroCount Y = (Finset.univ.filter (fun i ↦ Y i ≠ 0)).card := by
  rw [nonzeroCount_def, Finset.card_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by congr

/-- `nonzeroCount Y = 0` if and only if `Y` vanishes identically. -/
@[simp] theorem nonzeroCount_eq_zero_iff (Y : Idx → ℝ) : nonzeroCount Y = 0 ↔ Y = 0 := by
  classical
  rw [nonzeroCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]
  simp

/-- Ratio of nonzero coefficient counts after and before shrinkage. -/
noncomputable def compressionRatio (Y Y_shrunk : Idx → ℝ) : ℝ :=
  (nonzeroCount Y_shrunk : ℝ) / (nonzeroCount Y : ℝ)
theorem compressionRatio_def (Y Y_shrunk : Idx → ℝ) :
    compressionRatio Y Y_shrunk = (nonzeroCount Y_shrunk : ℝ) / (nonzeroCount Y : ℝ) := by rfl

/-- On any nonzero array `Y ≠ 0`, `compressionRatio Y Y = 1`. -/
theorem compressionRatio_self {Y : Idx → ℝ} (hY : Y ≠ 0) : compressionRatio Y Y = 1 :=
  div_self (by exact_mod_cast mt (nonzeroCount_eq_zero_iff Y).mp hY)

private lemma nonzeroCount_mono_of_support_subset {Y₁ Y₂ : Idx → ℝ}
    (hsub : {i : Idx | Y₁ i ≠ 0} ⊆ {i : Idx | Y₂ i ≠ 0}) : nonzeroCount Y₁ ≤ nonzeroCount Y₂ := by
  classical
  rw [nonzeroCount_eq_card_filter, nonzeroCount_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hsub hi

end ArrayCompression

/-- Flattened entry map of `M : Matrix R C ℝ` on `R × C`. -/
def matrixEntries {R C : Type*} (M : Matrix R C ℝ) (p : R × C) : ℝ := M p.1 p.2
@[simp] theorem matrixEntries_apply {R C : Type*} (M : Matrix R C ℝ) (r : R) (c : C) :
    matrixEntries M (r, c) = M r c := by rfl

/-- Support inclusion for `frameletShrinkage` under nonnegative high-pass thresholds. -/
theorem support_frameletShrinkage_subset {J n : ℕ} {V Feat : Type*} {lam : Fin J → Fin n → ℝ}
    (hlam : ∀ m r, 0 ≤ lam m r) (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    {idx : (FrameletChannel J n × V) × Feat |
        matrixEntries (frameletShrinkage lam Y) idx ≠ 0} ⊆
      {idx : (FrameletChannel J n × V) × Feat | matrixEntries Y idx ≠ 0} := by
  rintro ⟨⟨ch, v⟩, j⟩ hne hzero; apply hne
  simp only [matrixEntries_apply] at hzero ⊢
  rw [frameletShrinkage_eq_channelShrinkage, channelShrinkage_apply, hzero,
    Real.softThreshold_zero_right_of_nonneg (frameletThreshold_nonneg hlam ch)]

section FiniteShrinkageBounds

variable {J n : ℕ} {V Feat : Type*} [Fintype V] [Fintype Feat]

/-- `frameletShrinkage` with nonnegative thresholds never increases `nonzeroCount`. -/
theorem nonzeroCount_frameletShrinkage_le {lam : Fin J → Fin n → ℝ} (hlam : ∀ m r, 0 ≤ lam m r)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    nonzeroCount (matrixEntries (frameletShrinkage lam Y)) ≤ nonzeroCount (matrixEntries Y) :=
  nonzeroCount_mono_of_support_subset (support_frameletShrinkage_subset hlam Y)

/-- Nonnegativity of `compressionRatio` for `frameletShrinkage`. -/
theorem compressionRatio_frameletShrinkage_nonneg (lam : Fin J → Fin n → ℝ)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    0 ≤ compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam Y)) := by
  rw [compressionRatio_def]; positivity

/-- Upper bound `compressionRatio ≤ 1` for `frameletShrinkage` under nonnegative thresholds. -/
theorem compressionRatio_frameletShrinkage_le_one {lam : Fin J → Fin n → ℝ}
    (hlam : ∀ m r, 0 ≤ lam m r) (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam Y)) ≤ 1 := by
  rw [compressionRatio_def]
  by_cases h0 : nonzeroCount (matrixEntries Y) = 0
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)]
    exact_mod_cast nonzeroCount_frameletShrinkage_le hlam Y

/-- Antitone threshold monotonicity of `compressionRatio` under `0 ≤ lam₁ m r ≤ lam₂ m r`. -/
theorem compressionRatio_frameletShrinkage_anti {lam₁ lam₂ : Fin J → Fin n → ℝ}
    (hlam₁ : ∀ m r, 0 ≤ lam₁ m r) (hle : ∀ m r, lam₁ m r ≤ lam₂ m r)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam₂ Y)) ≤
      compressionRatio (matrixEntries Y) (matrixEntries (frameletShrinkage lam₁ Y)) := by
  rw [compressionRatio_def, compressionRatio_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast nonzeroCount_mono_of_support_subset
    (fun (p : (FrameletChannel J n × V) × Feat) hne₂ hzero₁ ↦ by
      rcases p with ⟨⟨ch, v⟩, j⟩; cases ch with
      | inl u =>
        cases u; simp only [Set.mem_ofPred_eq, matrixEntries_apply, frameletShrinkage_inl]
          at hne₂ hzero₁; exact hne₂ hzero₁
      | inr mr =>
        rcases mr with ⟨m, r⟩
        simp only [Set.mem_ofPred_eq, matrixEntries_apply, frameletShrinkage_inr] at hne₂ hzero₁
        exact hne₂ ((Real.softThreshold_eq_zero_iff ((hlam₁ m r).trans (hle m r))).mpr
          (((Real.softThreshold_eq_zero_iff (hlam₁ m r)).mp hzero₁).trans (hle m r))))

/-- Frobenius energy contraction of `frameletShrinkage` under nonnegative thresholds. -/
theorem sum_frameletShrinkage_sq_le {lam : Fin J → Fin n → ℝ} (hlam : ∀ m r, 0 ≤ lam m r)
    (Y : Matrix (FrameletChannel J n × V) Feat ℝ) :
    (∑ idx : FrameletChannel J n × V, ∑ j : Feat, (frameletShrinkage lam Y idx j) ^ 2) ≤
      ∑ idx : FrameletChannel J n × V, ∑ j : Feat, (Y idx j) ^ 2 := by
  refine Finset.sum_le_sum fun ⟨ch, v⟩ _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [frameletShrinkage_eq_channelShrinkage, channelShrinkage_apply, sq_le_sq]
  exact (Real.abs_softThreshold_le_abs (frameletThreshold_nonneg hlam ch) _).trans le_rfl

/-- Frobenius `1`-Lipschitz perturbation stability of `frameletShrinkage`. -/
theorem sum_frameletShrinkage_sub_sq_le {lam : Fin J → Fin n → ℝ} (hlam : ∀ m r, 0 ≤ lam m r)
    (Y₁ Y₂ : Matrix (FrameletChannel J n × V) Feat ℝ) :
    (∑ idx : FrameletChannel J n × V, ∑ j : Feat,
        (frameletShrinkage lam Y₁ idx j - frameletShrinkage lam Y₂ idx j) ^ 2) ≤
      ∑ idx : FrameletChannel J n × V, ∑ j : Feat, (Y₁ idx j - Y₂ idx j) ^ 2 := by
  refine Finset.sum_le_sum fun ⟨ch, v⟩ _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [frameletShrinkage_eq_channelShrinkage, frameletShrinkage_eq_channelShrinkage,
    channelShrinkage_apply, channelShrinkage_apply, sq_le_sq]
  exact Real.abs_softThreshold_sub_softThreshold_le
    (frameletThreshold_nonneg hlam ch) (Y₁ (ch, v) j) (Y₂ (ch, v) j)

end FiniteShrinkageBounds

end ShrinkageCompression

section PerturbationModel

variable {V : Type*} [Fintype V]

/-- Perturbed graph feature model `y = P *ᵥ x + ε` with linear distortion `P` and noise `ε`. -/
def noisySignal (P : Matrix V V ℝ) (x ε : V → ℝ) : V → ℝ := P *ᵥ x + ε
theorem noisySignal_def (P : Matrix V V ℝ) (x ε : V → ℝ) : noisySignal P x ε = P *ᵥ x + ε := by rfl
@[simp] theorem noisySignal_apply (P : Matrix V V ℝ) (x ε : V → ℝ) (v : V) :
    noisySignal P x ε v = (P *ᵥ x) v + ε v := by rfl
@[simp] theorem noisySignal_one [DecidableEq V] (x ε : V → ℝ) :
    noisySignal (1 : Matrix V V ℝ) x ε = x + ε := by rw [noisySignal_def, Matrix.one_mulVec]

/-- Exact bounded-noise elimination in a high-pass band when `W_op *ᵥ (P *ᵥ x) = 0` and
`|(W_op *ᵥ ε) p| ≤ τ`. -/
theorem softThreshold_highPass_noisySignal_eq_zero (W_op P : Matrix V V ℝ) {x ε : V → ℝ} {τ : ℝ}
    (hker : W_op *ᵥ (P *ᵥ x) = 0) (hnoise : ∀ p : V, |(W_op *ᵥ ε) p| ≤ τ) (p : V) :
    Real.softThreshold τ ((W_op *ᵥ noisySignal P x ε) p) = 0 := by
  rw [noisySignal_def, Matrix.mulVec_add, hker, zero_add]
  exact Real.softThreshold_of_abs_le (hnoise p)

variable [DecidableEq V]

private lemma aeval_mulVec_of_mulVec_eq_zero {M : Matrix V V ℝ} {v : V → ℝ} (hv : M *ᵥ v = 0)
    (p : Polynomial ℝ) : Polynomial.aeval M p *ᵥ v = Polynomial.eval 0 p • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    cases k with
    | zero =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, pow_zero, pow_zero, mul_one,
        mul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    | succ k =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, zero_pow (Nat.succ_ne_zero k),
        mul_zero, zero_smul, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]

private lemma polyLowPassChain_mulVec_of_mulVec_eq_zero {L : Matrix V V ℝ} {v : V → ℝ}
    (hv : L *ᵥ v = 0) (T₀ : Polynomial ℝ) (K : ℤ) :
    ∀ m : ℕ, polyLowPassChain L T₀ K m *ᵥ v = (Polynomial.eval 0 T₀) ^ m • v
  | 0 => by simp
  | m + 1 => by
    have hsmul : ((2 : ℝ) ^ (-K + (m : ℤ)) • L) *ᵥ v = 0 := by
      rw [Matrix.smul_mulVec, hv, smul_zero]
    rw [polyLowPassChain_succ, ← Matrix.mulVec_mulVec,
      polyLowPassChain_mulVec_of_mulVec_eq_zero hv T₀ K m, Matrix.mulVec_smul,
      aeval_mulVec_of_mulVec_eq_zero hsmul T₀, smul_smul, ← pow_succ]

/-- On any weighted graph `G`, a high-pass filter with `T_r(0) = 0` annihilates constant signals
`fun _ ↦ c`, so soft thresholding with `|W_{r, m+1} ε|_∞ ≤ lam m r` removes 100% of noise. -/
theorem polyHighPassOp_laplacianMatrix_const_noisy_eq_zero
    (G : ElectricalNetwork.ResistorNetwork V) (T₀ : Polynomial ℝ) {n : ℕ}
    (T : Fin n → Polynomial ℝ) (K : ℤ) {J : ℕ} (r : Fin n) (m : Fin J)
    (hTr0 : Polynomial.eval 0 (T r) = 0) (c : ℝ) {ε : V → ℝ} {lam : Fin J → Fin n → ℝ}
    (hnoise : ∀ p : V,
      |(polyHighPassOp G.laplacianMatrix T₀ T K r m *ᵥ ε) p| ≤ lam m r) (p : V) :
    Real.softThreshold (lam m r)
      ((polyHighPassOp G.laplacianMatrix T₀ T K r m *ᵥ
        noisySignal 1 (fun _ : V ↦ c) ε) p) = 0 := by
  refine softThreshold_highPass_noisySignal_eq_zero _ 1 ?_ hnoise p
  rw [Matrix.one_mulVec, polyHighPassOp_def, ← Matrix.mulVec_mulVec]
  have hL : G.laplacianMatrix *ᵥ (fun _ : V ↦ c) = 0 := G.laplacianMatrix_mulVec_const c
  have hsmul : ((2 : ℝ) ^ (-K + (m.1 : ℤ)) • G.laplacianMatrix) *ᵥ (fun _ : V ↦ c) = 0 := by
    rw [Matrix.smul_mulVec, hL, smul_zero]
  rw [polyLowPassChain_mulVec_of_mulVec_eq_zero hL T₀ K m.1, Matrix.mulVec_smul,
    aeval_mulVec_of_mulVec_eq_zero hsmul (T r), hTr0, zero_smul, smul_zero]

end PerturbationModel

section LassoOptimality

variable {Obs Pred : Type*} [Fintype Obs] [Fintype Pred] [DecidableEq Pred]

/-- Unique global optimality of coordinatewise soft thresholding `Optimization.vecSoftThreshold`
for `Optimization.weightedLassoObj` when `Aᵀ * A = 1` and `0 ≤ lam`. -/
theorem orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold {A : Matrix Obs Pred ℝ}
    (hA : Aᵀ * A = 1) {lam : ℝ} (hlam : 0 ≤ lam) (y : Obs → ℝ) (β : Pred → ℝ) :
    Optimization.IsWeightedLassoMin A y (fun _ ↦ lam) β ↔
      β = Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y) := by
  have hdiag : Optimization.diagonalGramSoftThreshold A (fun _ ↦ 1) y (fun _ ↦ lam) =
      Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y) := by
    ext j; simp [Optimization.diagonalGramSoftThreshold_apply, Optimization.vecSoftThreshold_apply]
  rw [← hdiag]
  exact Optimization.isWeightedLassoMin_iff_eq_diagonalGramSoftThreshold
    (hG := by rwa [Matrix.diagonal_one]) (hd := fun _ ↦ one_pos) (hw := fun _ ↦ hlam)

/-- Constrained `ℓ₁`-ball optimality of `Optimization.vecSoftThreshold`: when `Aᵀ * A = 1` and
`0 ≤ lam`, `βHat := Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)` uniquely minimizes
`Matrix.vecL2NormSq (y - A *ᵥ β)` over `{β | Matrix.vecL1Norm β ≤ Matrix.vecL1Norm βHat}`. -/
theorem orthonormal_lasso_constrained_residual_le_iff_eq {A : Matrix Obs Pred ℝ} (hA : Aᵀ * A = 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : Obs → ℝ) {β : Pred → ℝ}
    (hball : Matrix.vecL1Norm β ≤
      Matrix.vecL1Norm (Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y))) :
    Matrix.vecL2NormSq (y - A *ᵥ Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)) ≤
        Matrix.vecL2NormSq (y - A *ᵥ β) ∧
      (Matrix.vecL2NormSq (y - A *ᵥ β) ≤
          Matrix.vecL2NormSq (y - A *ᵥ Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)) ↔
        β = Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)) := by
  set βHat := Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)
  have hmin := (orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold hA hlam y βHat).mpr rfl β
  rw [Optimization.weightedLassoObj_def, Optimization.weightedLassoObj_def] at hmin
  simp_rw [← Finset.mul_sum, ← Matrix.vecL1Norm_def] at hmin
  have hpen : lam * Matrix.vecL1Norm β ≤ lam * Matrix.vecL1Norm βHat :=
    mul_le_mul_of_nonneg_left hball hlam
  have hres : Matrix.vecL2NormSq (y - A *ᵥ βHat) ≤ Matrix.vecL2NormSq (y - A *ᵥ β) := by linarith
  refine ⟨hres, ⟨fun hle ↦ (orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold hA hlam y β).mp
    fun β' ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  refine (show Optimization.weightedLassoObj A y (fun _ ↦ lam) β ≤
      Optimization.weightedLassoObj A y (fun _ ↦ lam) βHat by
    rw [Optimization.weightedLassoObj_def, Optimization.weightedLassoObj_def]
    simp_rw [← Finset.mul_sum, ← Matrix.vecL1Norm_def]; linarith).trans
    ((orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold hA hlam y βHat).mpr rfl β')

omit [DecidableEq Pred] in
private lemma vecL2NormSq_sub_const_sub_mulVec_of_colSum_zero [Nonempty Obs]
    {A : Matrix Obs Pred ℝ} (hcenter : Aᵀ *ᵥ (fun _ : Obs ↦ (1 : ℝ)) = 0)
    (y : Obs → ℝ) (α : ℝ) (β : Pred → ℝ) :
    Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) =
      Matrix.vecL2NormSq ((fun i ↦ y i - (∑ j : Obs, y j) / (Fintype.card Obs : ℝ)) - A *ᵥ β) +
        (Fintype.card Obs : ℝ) * ((∑ j : Obs, y j) / (Fintype.card Obs : ℝ) - α) ^ 2 := by
  set yMean : ℝ := (∑ j : Obs, y j) / (Fintype.card Obs : ℝ)
  have hN : (Fintype.card Obs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_yc : (∑ i : Obs, (y i - yMean)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ hN, sub_self]
  have hsum_Aβ : (∑ i : Obs, (A *ᵥ β) i) = 0 := by
    have hdot : (fun _ : Obs ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ β) = (Aᵀ *ᵥ (fun _ : Obs ↦ (1 : ℝ))) ⬝ᵥ β := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa [dotProduct, hcenter] using hdot
  have hcross : (∑ i : Obs, 2 * (yMean - α) * ((y i - yMean) - (A *ᵥ β) i)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_yc, hsum_Aβ, sub_self, mul_zero]
  simp only [Matrix.vecL2NormSq_def, Pi.sub_apply]
  have hsq : ∀ i : Obs, (y i - α - (A *ᵥ β) i) ^ 2 =
      ((y i - yMean) - (A *ᵥ β) i) ^ 2 + 2 * (yMean - α) * ((y i - yMean) - (A *ᵥ β) i) +
        (yMean - α) ^ 2 := fun i ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, hcross, add_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- Full intercept-included (`α, β`) constrained `ℓ₁`-ball LASSO optimality
(``) when `A` has orthonormal centered columns
(`Aᵀ * A = 1`, `Aᵀ *ᵥ 1 = 0`). -/
theorem orthonormal_centered_lasso_intercept_residual_le_iff_eq [Nonempty Obs]
    {A : Matrix Obs Pred ℝ} (hA : Aᵀ * A = 1)
    (hcenter : Aᵀ *ᵥ (fun _ : Obs ↦ (1 : ℝ)) = 0) {lam : ℝ} (hlam : 0 ≤ lam) (y : Obs → ℝ)
    (α : ℝ) {β : Pred → ℝ}
    (hball : Matrix.vecL1Norm β ≤
      Matrix.vecL1Norm (Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y))) :
    let yMean : ℝ := (∑ i : Obs, y i) / (Fintype.card Obs : ℝ)
    let βHat := Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)
    Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) ≤
        Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) ∧
      (Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) ≤
          Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) ↔
        α = yMean ∧ β = βHat) := by
  intro yMean βHat
  let yC : Obs → ℝ := fun i ↦ y i - yMean
  have hATyc : Aᵀ *ᵥ yC = Aᵀ *ᵥ y := by
    rw [show yC = y - yMean • (fun _ : Obs ↦ (1 : ℝ)) from by ext i; simp [yC],
      Matrix.mulVec_sub, Matrix.mulVec_smul, hcenter, smul_zero, sub_zero]
  have hball' : Matrix.vecL1Norm β ≤
      Matrix.vecL1Norm (Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ yC)) := by
    simpa [hATyc] using hball
  obtain ⟨hres, heq⟩ := orthonormal_lasso_constrained_residual_le_iff_eq hA hlam yC hball'
  have hβHat : Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ yC) = βHat := by
    simp [βHat, hATyc]
  rw [hβHat] at hres heq
  have hNpos : (0 : ℝ) < (Fintype.card Obs : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hopt_id : Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) =
      Matrix.vecL2NormSq (yC - A *ᵥ βHat) := by
    rw [vecL2NormSq_sub_const_sub_mulVec_of_colSum_zero hcenter y yMean βHat]
    change Matrix.vecL2NormSq (yC - A *ᵥ βHat) + (Fintype.card Obs : ℝ) * (yMean - yMean) ^ 2 = _
    simp
  have hgen_id : Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) =
      Matrix.vecL2NormSq (yC - A *ᵥ β) + (Fintype.card Obs : ℝ) * (yMean - α) ^ 2 :=
    vecL2NormSq_sub_const_sub_mulVec_of_colSum_zero hcenter y α β
  rw [hopt_id, hgen_id]
  refine ⟨by linarith [mul_nonneg hNpos.le (sq_nonneg (yMean - α))], ⟨fun hle ↦ ?_, ?_⟩⟩
  · have hα_sq : (Fintype.card Obs : ℝ) * (yMean - α) ^ 2 ≤ 0 := by linarith
    have hα : α = yMean :=
      (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
        (nonpos_of_mul_nonpos_right hα_sq hNpos) (sq_nonneg _)))).symm
    refine ⟨hα, heq.mp (by subst hα; simpa using hle)⟩
  · rintro ⟨rfl, rfl⟩; simp

omit [DecidableEq Pred] in
private lemma vecL1Norm_vecSoftThreshold_zero (v : Pred → ℝ) :
    Matrix.vecL1Norm (Optimization.vecSoftThreshold (fun _ ↦ (0 : ℝ)) v) =
      Matrix.vecL1Norm v := by
  simp only [Matrix.vecL1Norm_def, Optimization.vecSoftThreshold_apply,
    Real.softThreshold_zero_left]

/-- Arbitrary-radius (`0 ≤ t`) intercept-included LASSO optimality (``)
for orthonormal centered columns (`Aᵀ * A = 1`, `Aᵀ *ᵥ 1 = 0`): for any `0 ≤ t`, there exists
a threshold `0 ≤ lam` whose soft-thresholded vector `βHat` and sample mean `yMean` uniquely
minimize the centered squared residual over `{β | Matrix.vecL1Norm β ≤ t}`. -/
theorem orthonormal_centered_lasso_intercept_of_l1_bound [Nonempty Obs]
    {A : Matrix Obs Pred ℝ} (hA : Aᵀ * A = 1)
    (hcenter : Aᵀ *ᵥ (fun _ : Obs ↦ (1 : ℝ)) = 0) (y : Obs → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      let yMean : ℝ := (∑ i : Obs, y i) / (Fintype.card Obs : ℝ)
      let βHat := Optimization.vecSoftThreshold (fun _ ↦ lam) (Aᵀ *ᵥ y)
      Matrix.vecL1Norm βHat ≤ t ∧
        ∀ (α : ℝ) (β : Pred → ℝ), Matrix.vecL1Norm β ≤ t →
          Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) ≤
              Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) ∧
            (Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) ≤
                Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) ↔
              α = yMean ∧ β = βHat) := by
  rcases le_or_gt (Matrix.vecL1Norm (Aᵀ *ᵥ y)) t with hle | hlt
  · refine ⟨0, le_rfl, ?_, fun α β _ ↦ ?_⟩
    · simpa [vecL1Norm_vecSoftThreshold_zero] using hle
    · let yMean : ℝ := (∑ i : Obs, y i) / (Fintype.card Obs : ℝ)
      let yC : Obs → ℝ := fun i ↦ y i - yMean
      let βHat := Optimization.vecSoftThreshold (fun _ ↦ (0 : ℝ)) (Aᵀ *ᵥ y)
      have hATyc : Aᵀ *ᵥ yC = Aᵀ *ᵥ y := by
        rw [show yC = y - yMean • (fun _ : Obs ↦ (1 : ℝ)) from by ext i; simp [yC],
          Matrix.mulVec_sub, Matrix.mulVec_smul, hcenter, smul_zero, sub_zero]
      have hmin := (orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold hA le_rfl yC βHat).mpr
        (by simp [βHat, hATyc]) β
      rw [Optimization.weightedLassoObj_def, Optimization.weightedLassoObj_def] at hmin
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at hmin
      have hNpos : (0 : ℝ) < (Fintype.card Obs : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hopt_id : Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) =
          Matrix.vecL2NormSq (yC - A *ᵥ βHat) := by
        rw [vecL2NormSq_sub_const_sub_mulVec_of_colSum_zero hcenter y yMean βHat]
        change Matrix.vecL2NormSq (yC - A *ᵥ βHat) +
          (Fintype.card Obs : ℝ) * (yMean - yMean) ^ 2 = _
        simp
      have hgen_id : Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) =
          Matrix.vecL2NormSq (yC - A *ᵥ β) + (Fintype.card Obs : ℝ) * (yMean - α) ^ 2 :=
        vecL2NormSq_sub_const_sub_mulVec_of_colSum_zero hcenter y α β
      change Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) ≤
          Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) ∧
        (Matrix.vecL2NormSq (fun i ↦ y i - α - (A *ᵥ β) i) ≤
            Matrix.vecL2NormSq (fun i ↦ y i - yMean - (A *ᵥ βHat) i) ↔
          α = yMean ∧ β = βHat)
      rw [hopt_id, hgen_id]
      refine ⟨by linarith [mul_nonneg hNpos.le (sq_nonneg (yMean - α))], ⟨fun hle' ↦ ?_, ?_⟩⟩
      · have hα_sq : (Fintype.card Obs : ℝ) * (yMean - α) ^ 2 ≤ 0 := by linarith
        have hα : α = yMean := (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
          (nonpos_of_mul_nonpos_right hα_sq hNpos) (sq_nonneg _)))).symm
        have hminβ : Optimization.IsWeightedLassoMin A yC (fun _ ↦ 0) β := by
          intro β'
          have hβ' := (orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold hA le_rfl yC βHat).mpr
            (by simp [βHat, hATyc]) β'
          rw [Optimization.weightedLassoObj_def, Optimization.weightedLassoObj_def] at hβ' ⊢
          simp only [zero_mul, Finset.sum_const_zero, add_zero] at hβ' ⊢
          subst hα; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, add_zero] at hle'; linarith
        exact ⟨hα, by
          simpa [βHat, hATyc] using
            (orthonormal_isWeightedLassoMin_iff_eq_vecSoftThreshold hA le_rfl yC β).mp hminβ⟩
      · rintro ⟨rfl, rfl⟩; simp
  · let M : ℝ := Matrix.vecL1Norm (Aᵀ *ᵥ y)
    let g : ℝ → ℝ := fun τ ↦ Matrix.vecL1Norm (Optimization.vecSoftThreshold (fun _ ↦ τ) (Aᵀ *ᵥ y))
    have hg_cont : Continuous g := by
      have hg_eq : g = fun τ ↦ ∑ j : Pred,
          |max ((Aᵀ *ᵥ y) j - τ) 0 - max (-((Aᵀ *ᵥ y) j) - τ) 0| := by
        ext τ; simp only [g, Matrix.vecL1Norm_def, Optimization.vecSoftThreshold_apply,
          Real.softThreshold_def]
      rw [hg_eq]; fun_prop
    have hg0 : g 0 = M := vecL1Norm_vecSoftThreshold_zero (Aᵀ *ᵥ y)
    have hgM : g M = 0 := by
      simp only [g, Matrix.vecL1Norm_def, Optimization.vecSoftThreshold_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Real.softThreshold_of_abs_le, abs_zero]
      dsimp only [M]; rw [Matrix.vecL1Norm_def]
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun k ↦ |(Aᵀ *ᵥ y) k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
    have hM0 : 0 ≤ M := Matrix.vecL1Norm_nonneg _
    obtain ⟨lam, hlam, hglam⟩ := intermediate_value_Icc' hM0 hg_cont.continuousOn
      ⟨hgM.symm ▸ ht, hlt.le.trans_eq hg0.symm⟩
    refine ⟨lam, hlam.1, hglam.le, fun α β hβ ↦ ?_⟩
    exact orthonormal_centered_lasso_intercept_residual_le_iff_eq hA hcenter hlam.1 y α
      (hβ.trans hglam.symm.le)

end LassoOptimality

/-! ### 3. Comparison of Spectral-Based Graph Neural Networks -/

section SpectralGNNComparison

variable {V ι Feat : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]

/-- Spectral CNN graph convolution `U * diag(θ) * Uᵀ * X`. -/
def spectralCNNConv (U : Matrix V ι ℝ) (θ : ι → ℝ) (X : Matrix V Feat ℝ) : Matrix V Feat ℝ :=
  U * Matrix.diagonal θ * Uᵀ * X
theorem spectralCNNConv_def (U : Matrix V ι ℝ) (θ : ι → ℝ) (X : Matrix V Feat ℝ) :
    spectralCNNConv U θ X = U * Matrix.diagonal θ * Uᵀ * X := by rfl

/-- Polynomial Laplacian (`ChebyNet`) spectral graph convolution `(∑_{k < K} α_k L^k) * X`. -/
def chebyshevGNNConv [DecidableEq V] (L : Matrix V V ℝ) {K : ℕ} (α : Fin K → ℝ)
    (X : Matrix V Feat ℝ) : Matrix V Feat ℝ := (∑ k : Fin K, α k • L ^ k.1) * X
theorem chebyshevGNNConv_def [DecidableEq V] (L : Matrix V V ℝ) {K : ℕ} (α : Fin K → ℝ)
    (X : Matrix V Feat ℝ) : chebyshevGNNConv L α X = (∑ k : Fin K, α k • L ^ k.1) * X := by rfl

/-- Graph Wavelet Neural Network (`GWNN`) convolution `Ψ_s * diag(θ) * Ψ_s⁻¹ * X`. -/
def graphWaveletConv (Ψ : Matrix V ι ℝ) (ΨInv : Matrix ι V ℝ) (θ : ι → ℝ)
    (X : Matrix V Feat ℝ) : Matrix V Feat ℝ := Ψ * Matrix.diagonal θ * ΨInv * X
theorem graphWaveletConv_def (Ψ : Matrix V ι ℝ) (ΨInv : Matrix ι V ℝ) (θ : ι → ℝ)
    (X : Matrix V Feat ℝ) : graphWaveletConv Ψ ΨInv θ X = Ψ * Matrix.diagonal θ * ΨInv * X := by rfl

/-- Orthogonal Haar-wavelet graph convolution (`HaNet`) `Φ * diag(θ) * Φᵀ * X`. -/
def orthogonalWaveletConv (Φ : Matrix V ι ℝ) (θ : ι → ℝ) (X : Matrix V Feat ℝ) : Matrix V Feat ℝ :=
  Φ * Matrix.diagonal θ * Φᵀ * X
theorem orthogonalWaveletConv_def (Φ : Matrix V ι ℝ) (θ : ι → ℝ) (X : Matrix V Feat ℝ) :
    orthogonalWaveletConv Φ θ X = Φ * Matrix.diagonal θ * Φᵀ * X := by rfl

private lemma spectral_pow_eq [DecidableEq V] {L : Matrix V V ℝ} {U : Matrix V ι ℝ} {lam : ι → ℝ}
    (hL : L = U * Matrix.diagonal lam * Uᵀ) (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) :
    ∀ m : ℕ, L ^ m = U * Matrix.diagonal (fun ℓ ↦ (lam ℓ) ^ m) * Uᵀ
  | 0 => by
    have hdiag : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    simp [hdiag, hUUt]
  | m + 1 => by
    rw [pow_succ, spectral_pow_eq hL hUUt hUtU m, hL]
    have hassoc : (U * Matrix.diagonal (fun ℓ ↦ lam ℓ ^ m) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ) =
        U * (Matrix.diagonal (fun ℓ ↦ lam ℓ ^ m) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]; simp only [pow_succ]

/-- Spectral equivalence of polynomial Laplacian GNNs: when `L = U * diag(lam) * Uᵀ` with
`U * Uᵀ = 1` and `Uᵀ * U = 1`, `chebyshevGNNConv L α X` equals `spectralCNNConv` with spectral
filter `ℓ ↦ ∑_{k < K} α_k lam_ℓ^k`. -/
theorem chebyshevGNNConv_eq_spectralCNNConv [DecidableEq V] {L : Matrix V V ℝ} {U : Matrix V ι ℝ}
    {lam : ι → ℝ} (hL : L = U * Matrix.diagonal lam * Uᵀ) (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1)
    {K : ℕ} (α : Fin K → ℝ) (X : Matrix V Feat ℝ) :
    chebyshevGNNConv L α X = spectralCNNConv U (fun ℓ ↦ ∑ k : Fin K, α k * (lam ℓ) ^ k.1) X := by
  rw [chebyshevGNNConv_def, spectralCNNConv_def]; congr 1; refine Matrix.ext fun v w ↦ ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spectral_pow_eq hL hUUt hUtU,
    Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end SpectralGNNComparison

/-! ### 4. Framelet Pooling, Energy Conservation, and Vertex-Relabeling Invariance -/

section FrameletPooling

/-- Channel index `Unit ⊕ (↑(Finset.Icc J₁ J) × Fin n)` for spectral framelet pooling. -/
abbrev SpectralPoolChannel (J₁ J : ℤ) (n : ℕ) := Unit ⊕ (↑(Finset.Icc J₁ J) × Fin n)

/-- Embedding the `i`-th feature column of `X : Matrix V Feat ℂ` into `EuclideanSpace ℂ V`. -/
noncomputable def featureCol {V Feat : Type*} (X : Matrix V Feat ℂ) (i : Feat) :
    EuclideanSpace ℂ V := WithLp.toLp 2 fun v ↦ X v i
@[simp] theorem featureCol_apply {V Feat : Type*} (X : Matrix V Feat ℂ) (i : Feat) (v : V) :
    featureCol X i v = X v i := by rfl

section SpectralPooling

variable {V ι Feat : Type*} [Fintype V] [Fintype ι]
  (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ V)) (lam : ι → ℝ) {n : ℕ}
  (αHat : ℝ → ℂ) (βHat : Fin n → ℝ → ℂ) (J₁ J : ℤ)

/-- Complex spectral-framelet power-spectrum pooling summing `‖⟨X_col i, φ_{ch, p}⟩‖²` over `V`. -/
noncomputable def spectralPoolSpectrum (X : Matrix V Feat ℂ) :
    SpectralPoolChannel J₁ J n → Feat → ℝ
  | Sum.inl (), i => ∑ p : V, ‖graphInner (featureCol X i) (lowPassFramelet u lam αHat J₁ p)‖ ^ 2
  | Sum.inr (j, r), i =>
    ∑ p : V, ‖graphInner (featureCol X i) (highPassFramelet u lam βHat r j.1 p)‖ ^ 2
@[simp] theorem spectralPoolSpectrum_inl (X : Matrix V Feat ℂ) (i : Feat) :
    spectralPoolSpectrum u lam αHat βHat J₁ J X (Sum.inl ()) i =
      ∑ p : V, ‖graphInner (featureCol X i) (lowPassFramelet u lam αHat J₁ p)‖ ^ 2 := by rfl
@[simp] theorem spectralPoolSpectrum_inr (X : Matrix V Feat ℂ) (j : ↑(Finset.Icc J₁ J)) (r : Fin n)
    (i : Feat) :
    spectralPoolSpectrum u lam αHat βHat J₁ J X (Sum.inr (j, r)) i =
      ∑ p : V, ‖graphInner (featureCol X i) (highPassFramelet u lam βHat r j.1 p)‖ ^ 2 := by rfl

/-- Spectral framelet pooling energy conservation under `FiniteFrame.IsParseval ℂ`. -/
theorem sum_spectralPoolSpectrum_eq_frobenius_sq [Fintype Feat]
    (hP : FiniteFrame.IsParseval ℂ (undecimatedFrameletSystem u lam αHat βHat J₁ J))
    (X : Matrix V Feat ℂ) :
    (∑ ch : SpectralPoolChannel J₁ J n, ∑ i : Feat,
        spectralPoolSpectrum u lam αHat βHat J₁ J X ch i) = ∑ i : Feat, ‖featureCol X i‖ ^ 2 := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← FiniteFrame.isParseval_iff.mp hP (featureCol X i),
    sum_undecimatedFrameletSystem_norm_sq, Fintype.sum_sum_type, Fintype.sum_unique,
    spectralPoolSpectrum_inl]
  congr 1; rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort (Finset.Icc J₁ J)]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
    spectralPoolSpectrum_inr u lam αHat βHat J₁ J X j r i

end SpectralPooling

section PolynomialPooling

variable {V Feat : Type*} [Fintype V] [DecidableEq V]
  (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ)

/-- Multi-scale sum pooling (`UFGPool-SUM`) summing each channel's `𝒲_ch X` across `p ∈ V`. -/
noncomputable def ufgPoolSum (X : Matrix V Feat ℝ) (ch : FrameletChannel J n) (i : Feat) : ℝ :=
  ∑ p : V, (polyChannelOp L T₀ T K J ch * X) p i
theorem ufgPoolSum_def (X : Matrix V Feat ℝ) (ch : FrameletChannel J n) (i : Feat) :
    ufgPoolSum L T₀ T K J X ch i = ∑ p : V, (polyChannelOp L T₀ T K J ch * X) p i := by rfl

/-- Multi-scale power-spectrum pooling (`UFGPool-Spectrum`) summing squared entries of `𝒲_ch X`. -/
noncomputable def ufgPoolSpectrum (X : Matrix V Feat ℝ) (ch : FrameletChannel J n) (i : Feat) : ℝ :=
  ∑ p : V, ((polyChannelOp L T₀ T K J ch * X) p i) ^ 2
theorem ufgPoolSpectrum_def (X : Matrix V Feat ℝ) (ch : FrameletChannel J n) (i : Feat) :
    ufgPoolSpectrum L T₀ T K J X ch i =
      ∑ p : V, ((polyChannelOp L T₀ T K J ch * X) p i) ^ 2 := by rfl

/-- Root-energy readout `√(ufgPoolSpectrum L T₀ T K J X ch i)`. -/
noncomputable def ufgPoolRms (X : Matrix V Feat ℝ) (ch : FrameletChannel J n) (i : Feat) : ℝ :=
  Real.sqrt (ufgPoolSpectrum L T₀ T K J X ch i)
theorem ufgPoolRms_def (X : Matrix V Feat ℝ) (ch : FrameletChannel J n) (i : Feat) :
    ufgPoolRms L T₀ T K J X ch i = Real.sqrt (ufgPoolSpectrum L T₀ T K J X ch i) := by rfl

/-- Polynomial framelet pooling energy conservation when `(𝒲^\natural)ᵀ * 𝒲^\natural = 1`. -/
theorem sum_ufgPoolSpectrum_eq_frobenius_sq [Fintype Feat]
    (hrec : (stackedAnalysisMatrix L T₀ T K J)ᵀ * stackedAnalysisMatrix L T₀ T K J = 1)
    (X : Matrix V Feat ℝ) :
    (∑ ch : FrameletChannel J n, ∑ i : Feat, ufgPoolSpectrum L T₀ T K J X ch i) =
      ∑ v : V, ∑ i : Feat, (X v i) ^ 2 := by
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let x : V → ℝ := fun v ↦ X v i
  have hcol : ∀ (ch : FrameletChannel J n) (p : V),
      (polyChannelOp L T₀ T K J ch * X) p i =
        (stackedAnalysisMatrix L T₀ T K J *ᵥ x) (ch, p) := fun ch p ↦ by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [stackedAnalysisMatrix_apply]
  have hdot : (stackedAnalysisMatrix L T₀ T K J *ᵥ x) ⬝ᵥ
      (stackedAnalysisMatrix L T₀ T K J *ᵥ x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose, hrec,
      Matrix.transpose_one, Matrix.one_mulVec]
  calc
    (∑ ch : FrameletChannel J n, ufgPoolSpectrum L T₀ T K J X ch i)
        = ∑ ch : FrameletChannel J n, ∑ p : V,
            ((stackedAnalysisMatrix L T₀ T K J *ᵥ x) (ch, p)) ^ 2 :=
          Finset.sum_congr rfl fun ch _ ↦ by
            rw [ufgPoolSpectrum_def]; exact Finset.sum_congr rfl fun p _ ↦ by rw [hcol ch p]
    _ = ∑ idx : FrameletChannel J n × V, ((stackedAnalysisMatrix L T₀ T K J *ᵥ x) idx) ^ 2 :=
          (Fintype.sum_prod_type fun idx : FrameletChannel J n × V ↦
            ((stackedAnalysisMatrix L T₀ T K J *ᵥ x) idx) ^ 2).symm
    _ = ∑ v : V, (X v i) ^ 2 := by
          simpa only [x, dotProduct, sq] using hdot

/-- Euclidean Frobenius norm conservation for `ufgPoolRms` when `(𝒲^\natural)ᵀ * 𝒲^\natural = 1`. -/
theorem sqrt_sum_ufgPoolRms_sq_eq_frobenius [Fintype Feat]
    (hrec : (stackedAnalysisMatrix L T₀ T K J)ᵀ * stackedAnalysisMatrix L T₀ T K J = 1)
    (X : Matrix V Feat ℝ) :
    Real.sqrt (∑ ch : FrameletChannel J n, ∑ i : Feat, (ufgPoolRms L T₀ T K J X ch i) ^ 2) =
      Real.sqrt (∑ v : V, ∑ i : Feat, (X v i) ^ 2) := by
  congr 1; rw [← sum_ufgPoolSpectrum_eq_frobenius_sq L T₀ T K J hrec X]
  refine Finset.sum_congr rfl fun ch _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ufgPoolRms_def, Real.sq_sqrt (by rw [ufgPoolSpectrum_def]; positivity)]

end PolynomialPooling

section PermutationInvariance

variable {V W Feat : Type*} [Fintype V] [Fintype W]

private lemma reindex_mul_feature (M : Matrix V V ℝ) (X : Matrix V Feat ℝ) (e : V ≃ W) :
    Matrix.reindex e e M * Matrix.reindex e (Equiv.refl Feat) X =
      Matrix.reindex e (Equiv.refl Feat) (M * X) := by
  ext w i
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.refl_apply]
  exact e.symm.sum_comp fun v ↦ M (e.symm w) v * X v i

variable [DecidableEq V] [DecidableEq W]

/-- Equivariance of `ElectricalNetwork.ResistorNetwork.laplacianMatrix` under vertex relabeling
`e : V ≃ W`. -/
theorem laplacianMatrix_map (G : ElectricalNetwork.ResistorNetwork V) (e : V ≃ W) :
    (G.map e).laplacianMatrix = Matrix.reindex e e G.laplacianMatrix := by
  ext w₁ w₂; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hw : w₁ = w₂
  · subst hw
    rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag,
      ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag]
    exact e.symm.sum_comp (fun v ↦ G.conductance (e.symm w₁) v)
  · rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ hw,
      ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _
        (fun h ↦ hw (e.symm.injective h)),
      ElectricalNetwork.ResistorNetwork.map_conductance]

private lemma reindex_aeval_smul_mul (e : V ≃ W) (c : ℝ) (L B : Matrix V V ℝ) (P : Polynomial ℝ) :
    Polynomial.aeval (c • Matrix.reindex e e L) P * Matrix.reindex e e B =
      Matrix.reindex e e (Polynomial.aeval (c • L) P * B) := by
  let φ : Matrix V V ℝ →ₐ[ℝ] Matrix W W ℝ := (Matrix.reindexAlgEquiv ℝ ℝ e).toAlgHom
  have hcoe : ∀ M : Matrix V V ℝ, Matrix.reindex e e M = φ M :=
    fun M ↦ (congrFun (Matrix.coe_reindexAlgEquiv ℝ ℝ e) M).symm
  rw [hcoe L, hcoe B, hcoe (Polynomial.aeval (c • L) P * B), ← map_smul φ, map_mul φ,
    Polynomial.aeval_algHom_apply φ (c • L) P]

private lemma polyLowPassChain_reindex (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) (K : ℤ) (e : V ≃ W) :
    ∀ m : ℕ, polyLowPassChain (Matrix.reindex e e L) T₀ K m =
      Matrix.reindex e e (polyLowPassChain L T₀ K m)
  | 0 => by
    rw [polyLowPassChain_zero, polyLowPassChain_zero,
      ← congrFun (Matrix.coe_reindexAlgEquiv ℝ ℝ e) 1]
    exact (Matrix.reindexAlgEquiv ℝ ℝ e).map_one.symm
  | m + 1 => by
    rw [polyLowPassChain_succ, polyLowPassChain_succ, polyLowPassChain_reindex L T₀ K e m]
    exact reindex_aeval_smul_mul e _ L _ T₀

private lemma polyChannelOp_reindex (L : Matrix V V ℝ) (T₀ : Polynomial ℝ) {n : ℕ}
    (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (e : V ≃ W) (ch : FrameletChannel J n) :
    polyChannelOp (Matrix.reindex e e L) T₀ T K J ch =
      Matrix.reindex e e (polyChannelOp L T₀ T K J ch) := by
  cases ch with
  | inl u =>
    cases u; rw [polyChannelOp_inl, polyChannelOp_inl, polyLowPassOp_def, polyLowPassOp_def]
    exact polyLowPassChain_reindex L T₀ K e J
  | inr mr =>
    rw [polyChannelOp_inr, polyChannelOp_inr, polyHighPassOp_def, polyHighPassOp_def,
      polyLowPassChain_reindex L T₀ K e mr.1]
    exact reindex_aeval_smul_mul e _ L _ (T mr.2)

/-- Vertex-permutation invariance of `ufgPoolSum` under relabeling `G` by `e : V ≃ W`. -/
theorem ufgPoolSum_laplacianMatrix_map (G : ElectricalNetwork.ResistorNetwork V)
    (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (e : V ≃ W)
    (X : Matrix V Feat ℝ) :
    ufgPoolSum (G.map e).laplacianMatrix T₀ T K J
        (Matrix.reindex e (Equiv.refl Feat) X) =
      ufgPoolSum G.laplacianMatrix T₀ T K J X := by
  ext ch i; rw [ufgPoolSum_def, ufgPoolSum_def, laplacianMatrix_map,
    polyChannelOp_reindex _ T₀ T K J e ch, reindex_mul_feature]
  exact e.symm.sum_comp fun p ↦ (polyChannelOp G.laplacianMatrix T₀ T K J ch * X) p i

/-- Vertex-permutation invariance of `ufgPoolSpectrum` under relabeling `G` by `e : V ≃ W`. -/
theorem ufgPoolSpectrum_laplacianMatrix_map (G : ElectricalNetwork.ResistorNetwork V)
    (T₀ : Polynomial ℝ) {n : ℕ} (T : Fin n → Polynomial ℝ) (K : ℤ) (J : ℕ) (e : V ≃ W)
    (X : Matrix V Feat ℝ) :
    ufgPoolSpectrum (G.map e).laplacianMatrix T₀ T K J
        (Matrix.reindex e (Equiv.refl Feat) X) =
      ufgPoolSpectrum G.laplacianMatrix T₀ T K J X := by
  ext ch i; rw [ufgPoolSpectrum_def, ufgPoolSpectrum_def, laplacianMatrix_map,
    polyChannelOp_reindex _ T₀ T K J e ch, reindex_mul_feature]
  exact e.symm.sum_comp fun p ↦
    ((polyChannelOp G.laplacianMatrix T₀ T K J ch * X) p i) ^ 2

end PermutationInvariance

end FrameletPooling

end Papers.arxiv_2102_06986
