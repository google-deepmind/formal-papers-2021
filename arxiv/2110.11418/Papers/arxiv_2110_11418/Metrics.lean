module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Kapil Ahuja, Marc C.
   Steinbach, Thomas Wick, "SABMIS: Sparse approximation based blind multi-image steganography
   scheme", arXiv:2110.11418, https://arxiv.org/abs/2110.11418. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2110_11418.Transforms

import Cslib.Probability.PMF
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding Capacity and Image Quality Metrics for SABMIS

Formalizes all quantitative performance metrics of Section 3 (`Sec:L1SABMIS_NumericalExp`) of
`arXiv:2110.11418`:

- **Embedding Capacity (Section 3.1, Equation (8), L525–532)**: general bpp formula and exact
  capacities of 2, 4, 6, and 8 bpp for embedding 1, 2, 3, and 4 grayscale `512 × 512` secret
  images into a `1024 × 1024` cover image.
- **MSE and PSNR (Section 3.2.1, Equations (9)–(10), L596–612)**: nonnegativity, symmetry,
  identity of indiscernibles, four-subimage averaging decomposition, 2D DCT Parseval invariance,
  and strict antitonicity of PSNR in MSE.
- **SSIM and MSSIM (Section 3.2.2, Equations (11)–(12), L635–652)**: symmetry, sharp bounds
  `-1 < SSIM ≤ 1`, exact identity characterization `SSIM(x, y) = 1 ↔ x = y` for positive weights,
  sufficient nonnegativity condition `σ_xy ≥ -C₂ / 2`, and a grayscale counterexample with the
  paper's exact constants `C₁ = (0.01 * 255)²`, `C₂ = (0.03 * 255)²` disproving the `[0, 1]`
  lower-bound claim on L651.
- **NCC (Section 3.2.2, Equation (13), L654–663)**: unit self-correlation, zero correlation for
  zero/orthogonal images, and nonnegativity on nonnegative pixels.
- **Shannon Image Entropy (Section 3.2.2, Equation (14), L665–676)**: defined directly via
  `Cslib.Probability.PMF.entropy` (`CslibFrontier.Probability.Entropy`) on the empirical
  pixel-intensity distribution `PMF (Fin 256)`, proving exact equality with `-∑ p_i log₂ p_i`,
  bounds `0 ≤ E(I) ≤ 8`, zero entropy for constant images, and pixel-permutation invariance.
- **NAE (Section 3.2.2, Equation (15), L678–686)**: nonnegativity, identity of indiscernibles,
  sharp sufficient condition `0 ≤ SI ≤ 2 CI → NAE ≤ 1`, and a valid `[0, 255]` grayscale
  counterexample (`NAE = 254 > 1`) disproving the `[0, 1]` upper-bound claim on L685.

## Main definitions

- `embeddingCapacity`, `imageMSE`, `imagePSNR`
- `weightedMean`, `weightedVar`, `weightedCov`, `ssim`, `mssim`
- `imageNCC`, `imageHistogramPMF`, `imageEntropy`, `imageNAE`

## Main results

- `embeddingCapacity_half_size_eight_bit`, `embeddingCapacity_sabmis_values`
- `imageMSE_eq_zero_iff`, `imageMSE_eq_avg_subsample`, `imageMSE_dct2D_eq`,
  `imagePSNR_strictAnti_mse`
- `ssim_le_one`, `ssim_gt_neg_one`, `ssim_eq_one_iff`, `ssim_nonneg_of_cov_ge`,
  `ssim_negative_grayscale_counterexample`, `mssim_le_one`, `mssim_eq_one_iff`
- `imageNCC_self`, `imageNCC_zero_right`, `imageNCC_nonneg`
- `imageEntropy_eq_sum`, `imageEntropy_nonneg`, `imageEntropy_le_eight`, `imageEntropy_const`,
  `imageEntropy_reindex`
- `imageNAE_nonneg`, `imageNAE_eq_zero_iff`, `imageNAE_le_one_of_le_two_mul`,
  `imageNAE_gt_one_grayscale_counterexample`
-/

public section

namespace Papers.arxiv_2110_11418

section EmbeddingCapacity

/-- Embedding capacity in bits per pixel (Section 3.1, Equation (8), L529):
`EC = (k * m² * B) / r²` when embedding `k` secret images of size `m × m` with `B` bits per pixel
into an `r × r` cover image. -/
noncomputable def embeddingCapacity (numSecretImages secretSide coverSide bitsPerPixel : ℕ) : ℝ :=
  ((numSecretImages * secretSide ^ 2 * bitsPerPixel : ℕ) : ℝ) / ((coverSide ^ 2 : ℕ) : ℝ)

/-- General half-size grayscale capacity formula: embedding `k` 8-bit grayscale secret images of
size `m × m` into a `(2 * m) × (2 * m)` cover image yields `2 * k` bpp. -/
theorem embeddingCapacity_half_size_eight_bit {k m : ℕ} (hm : 0 < m) :
    embeddingCapacity k m (2 * m) 8 = 2 * (k : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  simp only [embeddingCapacity]
  push_cast
  field_simp [hmR.ne']
  ring

/-- Exact SABMIS embedding capacities reported in the Abstract (L95), Introduction (L189–195),
Section 3.1 (L532), and Conclusions (L852): 2, 4, 6, and 8 bpp for 1, 2, 3, and 4 `512 × 512`
8-bit grayscale secret images in a `1024 × 1024` cover image. -/
theorem embeddingCapacity_sabmis_values :
    embeddingCapacity 1 512 1024 8 = 2 ∧
      embeddingCapacity 2 512 1024 8 = 4 ∧
      embeddingCapacity 3 512 1024 8 = 6 ∧
      embeddingCapacity 4 512 1024 8 = 8 := by
  simp only [embeddingCapacity]
  norm_num

/-- Embedding capacity is monotone in the number of embedded secret images. -/
theorem embeddingCapacity_mono {k₁ k₂ m r B : ℕ} (hk : k₁ ≤ k₂) :
    embeddingCapacity k₁ m r B ≤ embeddingCapacity k₂ m r B := by
  simp only [embeddingCapacity]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.mul_le_mul_right B (Nat.mul_le_mul_right (m ^ 2) hk)

end EmbeddingCapacity

section MSEAndPSNR

/-- Mean Square Error between two `r₁ × r₂` images (Section 3.2.1, Equation (10), L607). -/
noncomputable def imageMSE {r₁ r₂ : ℕ} (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) : ℝ :=
  (∑ i : Fin r₁, ∑ j : Fin r₂, (I i j - SI i j) ^ 2) / ((r₁ * r₂ : ℕ) : ℝ)

/-- Peak Signal-to-Noise Ratio in dB between two `r₁ × r₂` images with maximum pixel intensity `R`
(`R = 255` for 8-bit grayscale; Section 3.2.1, Equation (9), L601). -/
noncomputable def imagePSNR {r₁ r₂ : ℕ} (R : ℝ) (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) : ℝ :=
  10 * Real.logb 10 (R ^ 2 / imageMSE I SI)

/-- MSE is always nonnegative. -/
theorem imageMSE_nonneg {r₁ r₂ : ℕ} (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) :
    0 ≤ imageMSE I SI :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- MSE is symmetric in its two image arguments. -/
theorem imageMSE_symm {r₁ r₂ : ℕ} (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) :
    imageMSE I SI = imageMSE SI I := by
  simp only [imageMSE]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- MSE between an image and itself is zero. -/
@[simp]
theorem imageMSE_self {r₁ r₂ : ℕ} (I : Matrix (Fin r₁) (Fin r₂) ℝ) :
    imageMSE I I = 0 := by
  simp [imageMSE]

/-- For nonempty images (`0 < r₁` and `0 < r₂`), `MSE(I, SI) = 0 ↔ I = SI`. -/
theorem imageMSE_eq_zero_iff {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) :
    imageMSE I SI = 0 ↔ I = SI := by
  have hden : ((r₁ * r₂ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr₁ hr₂).ne'
  simp only [imageMSE, div_eq_zero_iff, hden, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))
  · rintro rfl
    simp

/-- The full-image MSE equals the average of the four sub-image MSEs under SABMIS sub-sampling
(connecting Section 2.1 Equations (1a)–(1d) and Section 3.2.1 Equation (10)). -/
theorem imageMSE_eq_avg_subsample {h : ℕ} (hh : 0 < h)
    (I SI : Matrix (Fin (2 * h)) (Fin (2 * h)) ℝ) :
    imageMSE I SI = (1 / 4 : ℝ) * ∑ k : Fin 4, imageMSE (subsample I k) (subsample SI k) := by
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  simp only [imageMSE, ← Finset.sum_div, subsample_sub_sum_sq]
  push_cast
  field_simp [hhR.ne']
  ring

/-- Two-dimensional orthonormal DCT-II preserves block MSE (Parseval invariance). -/
theorem imageMSE_dct2D_eq {b : ℕ} (X Y : Matrix (Fin b) (Fin b) ℝ) :
    imageMSE (dct2D X) (dct2D Y) = imageMSE X Y := by
  simp only [imageMSE, dct2D_sub_sum_sq]

/-- PSNR is symmetric in its two image arguments. -/
theorem imagePSNR_symm {r₁ r₂ : ℕ} (R : ℝ) (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) :
    imagePSNR R I SI = imagePSNR R SI I := by
  simp only [imagePSNR, imageMSE_symm]

/-- **PSNR Monotonicity (Section 3.2.1, L612)**: for `R > 0` and positive MSEs, strictly smaller
MSE produces strictly higher PSNR ("a higher PSNR value indicates a higher imperceptibility"). -/
theorem imagePSNR_strictAnti_mse {r₁ r₂ : ℕ} {R : ℝ} (hR : 0 < R)
    {I SI₁ SI₂ : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hmse₁ : 0 < imageMSE I SI₁) (hlt : imageMSE I SI₁ < imageMSE I SI₂) :
    imagePSNR R I SI₂ < imagePSNR R I SI₁ := by
  have hmse₂ : 0 < imageMSE I SI₂ := hmse₁.trans hlt
  have hdiv : R ^ 2 / imageMSE I SI₂ < R ^ 2 / imageMSE I SI₁ :=
    div_lt_div_of_pos_left (sq_pos_of_pos hR) hmse₁ hlt
  have hlog : Real.logb 10 (R ^ 2 / imageMSE I SI₂) < Real.logb 10 (R ^ 2 / imageMSE I SI₁) :=
    Real.logb_lt_logb (by norm_num) (div_pos (sq_pos_of_pos hR) hmse₂) hdiv
  simp only [imagePSNR]
  linarith

end MSEAndPSNR

section SSIMAndMSSIM

/-- Weighted mean `μ_x = ∑ w_i x_i` of a local image window (Section 3.2.2, Equation (12)). -/
def weightedMean {n : ℕ} (w x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * x i

/-- Weighted variance `σ_x² = ∑ w_i (x_i - μ_x)²` of a local image window. -/
def weightedVar {n : ℕ} (w x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * (x i - weightedMean w x) ^ 2

/-- Weighted covariance `σ_xy = ∑ w_i (x_i - μ_x)(y_i - μ_y)` between two local windows. -/
def weightedCov {n : ℕ} (w x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, w i * (x i - weightedMean w x) * (y i - weightedMean w y)

/-- Structural Similarity Index `SSIM(x, y)` between two local windows (Section 3.2.2,
Equation (12), L646). -/
noncomputable def ssim {n : ℕ} (C₁ C₂ : ℝ) (w x y : Fin n → ℝ) : ℝ :=
  ((2 * weightedMean w x * weightedMean w y + C₁) * (2 * weightedCov w x y + C₂)) /
    ((weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁) *
      (weightedVar w x + weightedVar w y + C₂))

/-- Mean Structural Similarity Index `MSSIM(I, SI)` averaged over `M` local windows
(Section 3.2.2, Equation (11), L640). -/
noncomputable def mssim {M n : ℕ} (C₁ C₂ : ℝ) (w : Fin n → ℝ)
    (winI winSI : Fin M → Fin n → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ j : Fin M, ssim C₁ C₂ w (winI j) (winSI j)

private lemma weightedVar_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    0 ≤ weightedVar w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

private lemma two_mul_weightedCov_le {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : Fin n → ℝ) :
    2 * weightedCov w x y ≤ weightedVar w x + weightedVar w y := by
  have hsub :
      weightedVar w x + weightedVar w y - 2 * weightedCov w x y =
        ∑ i : Fin n, w i * ((x i - weightedMean w x) - (y i - weightedMean w y)) ^ 2 := by
    simp only [weightedVar, weightedCov, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnn : 0 ≤ ∑ i : Fin n, w i * ((x i - weightedMean w x) - (y i - weightedMean w y)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  linarith

private lemma neg_le_two_mul_weightedCov {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : Fin n → ℝ) :
    -(weightedVar w x + weightedVar w y) ≤ 2 * weightedCov w x y := by
  have hadd :
      weightedVar w x + weightedVar w y + 2 * weightedCov w x y =
        ∑ i : Fin n, w i * ((x i - weightedMean w x) + (y i - weightedMean w y)) ^ 2 := by
    simp only [weightedVar, weightedCov, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hnn : 0 ≤ ∑ i : Fin n, w i * ((x i - weightedMean w x) + (y i - weightedMean w y)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  linarith

/-- SSIM is symmetric in the two local windows. -/
theorem ssim_symm {n : ℕ} (C₁ C₂ : ℝ) (w x y : Fin n → ℝ) :
    ssim C₁ C₂ w x y = ssim C₁ C₂ w y x := by
  have hcov : weightedCov w x y = weightedCov w y x := by
    simp only [weightedCov]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [ssim, hcov]
  ring

/-- Identical windows always achieve `SSIM(x, x) = 1` (for `C₁, C₂ > 0` and nonnegative weights). -/
theorem ssim_self {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    ssim C₁ C₂ w x x = 1 := by
  have hcov : weightedCov w x x = weightedVar w x := by
    simp only [weightedCov, weightedVar]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hvar := weightedVar_nonneg hw x
  have hd1 : 0 < weightedMean w x ^ 2 + weightedMean w x ^ 2 + C₁ := by positivity
  have hd2 : 0 < weightedVar w x + weightedVar w x + C₂ := by linarith
  simp only [ssim, hcov]
  have hnum : (2 * weightedMean w x * weightedMean w x + C₁) * (2 * weightedVar w x + C₂) =
      (weightedMean w x ^ 2 + weightedMean w x ^ 2 + C₁) *
        (weightedVar w x + weightedVar w x + C₂) := by
    ring
  rw [hnum, div_self (mul_pos hd1 hd2).ne']

/-- **Upper Bound `SSIM(x, y) ≤ 1`** for `C₁, C₂ > 0`, nonnegative weights, and nonnegative means
(in particular for all grayscale images). -/
theorem ssim_le_one {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x y : Fin n → ℝ}
    (hx : 0 ≤ weightedMean w x) (hy : 0 ≤ weightedMean w y) :
    ssim C₁ C₂ w x y ≤ 1 := by
  have hvx := weightedVar_nonneg hw x
  have hvy := weightedVar_nonneg hw y
  have hcov_le := two_mul_weightedCov_le hw x y
  have hcov_ge := neg_le_two_mul_weightedCov hw x y
  have hd1 : 0 < weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by positivity
  have hd2 : 0 < weightedVar w x + weightedVar w y + C₂ := by linarith
  have hden : 0 < (weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁) *
      (weightedVar w x + weightedVar w y + C₂) := mul_pos hd1 hd2
  simp only [ssim]
  rw [div_le_one hden]
  have hn1_pos : 0 < 2 * weightedMean w x * weightedMean w y + C₁ := by nlinarith
  have hn1_le : 2 * weightedMean w x * weightedMean w y + C₁ ≤
      weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by
    nlinarith [sq_nonneg (weightedMean w x - weightedMean w y)]
  by_cases hcov_sign : 0 ≤ 2 * weightedCov w x y + C₂
  · exact mul_le_mul hn1_le (by linarith) hcov_sign hd1.le
  · push Not at hcov_sign
    have hprod_neg : (2 * weightedMean w x * weightedMean w y + C₁) *
        (2 * weightedCov w x y + C₂) < 0 := mul_neg_of_pos_of_neg hn1_pos hcov_sign
    linarith

/-- **Sharp Lower Bound `-1 < SSIM(x, y)`** for `C₁, C₂ > 0`, nonnegative weights, and nonnegative
means. -/
theorem ssim_gt_neg_one {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x y : Fin n → ℝ}
    (hx : 0 ≤ weightedMean w x) (hy : 0 ≤ weightedMean w y) :
    -1 < ssim C₁ C₂ w x y := by
  have hvx := weightedVar_nonneg hw x
  have hvy := weightedVar_nonneg hw y
  have hcov_ge := neg_le_two_mul_weightedCov hw x y
  have hd1 : 0 < weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by positivity
  have hd2 : 0 < weightedVar w x + weightedVar w y + C₂ := by linarith
  have hden : 0 < (weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁) *
      (weightedVar w x + weightedVar w y + C₂) := mul_pos hd1 hd2
  simp only [ssim]
  rw [lt_div_iff₀ hden]
  have hn1_pos : 0 < 2 * weightedMean w x * weightedMean w y + C₁ := by nlinarith
  have hn1_le : 2 * weightedMean w x * weightedMean w y + C₁ ≤
      weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by
    nlinarith [sq_nonneg (weightedMean w x - weightedMean w y)]
  have hn2_gt : -(weightedVar w x + weightedVar w y + C₂) < 2 * weightedCov w x y + C₂ := by
    linarith
  have hstep1 :
      -(weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁) *
          (weightedVar w x + weightedVar w y + C₂) ≤
        -(2 * weightedMean w x * weightedMean w y + C₁) *
          (weightedVar w x + weightedVar w y + C₂) := by
    nlinarith
  have hstep2 :
      -(2 * weightedMean w x * weightedMean w y + C₁) *
          (weightedVar w x + weightedVar w y + C₂) <
        (2 * weightedMean w x * weightedMean w y + C₁) * (2 * weightedCov w x y + C₂) := by
    nlinarith
  linarith

/-- **Sharp Nonnegativity Condition for SSIM**: `0 ≤ SSIM(x, y)` holds whenever
`-C₂ / 2 ≤ σ_xy` (with nonnegative means and `C₁, C₂ > 0`). -/
theorem ssim_nonneg_of_cov_ge {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {x y : Fin n → ℝ}
    (hx : 0 ≤ weightedMean w x) (hy : 0 ≤ weightedMean w y)
    (hcov : -C₂ / 2 ≤ weightedCov w x y) :
    0 ≤ ssim C₁ C₂ w x y := by
  have hvx := weightedVar_nonneg hw x
  have hvy := weightedVar_nonneg hw y
  have hd1 : 0 < weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by positivity
  have hd2 : 0 < weightedVar w x + weightedVar w y + C₂ := by linarith
  simp only [ssim]
  exact div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (mul_pos hd1 hd2).le

/-- **Exact SSIM Identity Characterization (Section 3.2.2, L651)**: for strictly positive weights,
`C₁, C₂ > 0`, and nonnegative means, `SSIM(x, y) = 1 ↔ x = y`. -/
theorem ssim_eq_one_iff {n : ℕ} {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {x y : Fin n → ℝ}
    (hx : 0 ≤ weightedMean w x) (hy : 0 ≤ weightedMean w y) :
    ssim C₁ C₂ w x y = 1 ↔ x = y := by
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  constructor
  · intro heq
    have hvx := weightedVar_nonneg hw_nn x
    have hvy := weightedVar_nonneg hw_nn y
    have hcov_le := two_mul_weightedCov_le hw_nn x y
    have hd1 : 0 < weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by positivity
    have hd2 : 0 < weightedVar w x + weightedVar w y + C₂ := by linarith
    have hden : 0 < (weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁) *
        (weightedVar w x + weightedVar w y + C₂) := mul_pos hd1 hd2
    simp only [ssim] at heq
    rw [div_eq_one_iff_eq hden.ne'] at heq
    have hn1_pos : 0 < 2 * weightedMean w x * weightedMean w y + C₁ := by nlinarith
    have hn1_le : 2 * weightedMean w x * weightedMean w y + C₁ ≤
        weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by
      nlinarith [sq_nonneg (weightedMean w x - weightedMean w y)]
    have hn2_le : 2 * weightedCov w x y + C₂ ≤ weightedVar w x + weightedVar w y + C₂ := by
      linarith
    have hn2_pos : 0 < 2 * weightedCov w x y + C₂ := by
      by_contra hle
      push Not at hle
      have hprod_le : (2 * weightedMean w x * weightedMean w y + C₁) *
          (2 * weightedCov w x y + C₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn1_pos.le hle
      linarith
    have hmean_eq : weightedMean w x = weightedMean w y := by
      have h1_eq : 2 * weightedMean w x * weightedMean w y + C₁ =
          weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by
        by_contra hne
        have hlt : 2 * weightedMean w x * weightedMean w y + C₁ <
            weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := lt_of_le_of_ne hn1_le hne
        nlinarith
      have hsq : (weightedMean w x - weightedMean w y) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have h2_eq : 2 * weightedCov w x y + C₂ = weightedVar w x + weightedVar w y + C₂ := by
      have h1_eq : 2 * weightedMean w x * weightedMean w y + C₁ =
          weightedMean w x ^ 2 + weightedMean w y ^ 2 + C₁ := by
        rw [hmean_eq]; ring
      rw [h1_eq] at heq
      exact mul_left_cancel₀ hd1.ne' heq
    have hsum0 :
        ∑ i : Fin n, w i * ((x i - weightedMean w x) - (y i - weightedMean w y)) ^ 2 = 0 := by
      have hsub :
          weightedVar w x + weightedVar w y - 2 * weightedCov w x y =
            ∑ i : Fin n, w i * ((x i - weightedMean w x) - (y i - weightedMean w y)) ^ 2 := by
        simp only [weightedVar, weightedCov, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _))] at hsum0
    funext i
    have hi := hsum0 i (Finset.mem_univ i)
    have hsq0 : ((x i - weightedMean w x) - (y i - weightedMean w y)) ^ 2 = 0 :=
      (mul_eq_zero.mp hi).resolve_left (hw i).ne'
    have hdiff0 := sq_eq_zero_iff.mp hsq0
    linarith
  · rintro rfl
    exact ssim_self hC₁ hC₂ hw_nn x

/-- Upper bound `MSSIM ≤ 1` when `M > 0`, `C₁, C₂ > 0`, weights are nonnegative, and window means
are nonnegative. -/
theorem mssim_le_one {M n : ℕ} (hM : 0 < M) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) {winI winSI : Fin M → Fin n → ℝ}
    (hI : ∀ j, 0 ≤ weightedMean w (winI j)) (hSI : ∀ j, 0 ≤ weightedMean w (winSI j)) :
    mssim C₁ C₂ w winI winSI ≤ 1 := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  simp only [mssim]
  have hsum : ∑ j : Fin M, ssim C₁ C₂ w (winI j) (winSI j) ≤ (M : ℝ) := by
    calc
      ∑ j : Fin M, ssim C₁ C₂ w (winI j) (winSI j) ≤ ∑ _j : Fin M, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ ssim_le_one hC₁ hC₂ hw (hI j) (hSI j)
      _ = (M : ℝ) := by simp
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
  have hcancel : (1 / (M : ℝ)) * (M : ℝ) = 1 := by field_simp [hMR.ne']
  linarith

/-- Exact MSSIM identity theorem: for `M > 0`, strictly positive weights, `C₁, C₂ > 0`, and
nonnegative window means, `MSSIM = 1` iff every pair of corresponding windows is identical. -/
theorem mssim_eq_one_iff {M n : ℕ} (hM : 0 < M) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {winI winSI : Fin M → Fin n → ℝ}
    (hI : ∀ j, 0 ≤ weightedMean w (winI j)) (hSI : ∀ j, 0 ≤ weightedMean w (winSI j)) :
    mssim C₁ C₂ w winI winSI = 1 ↔ ∀ j : Fin M, winI j = winSI j := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  constructor
  · intro heq j
    have hsum_eq : ∑ k : Fin M, ssim C₁ C₂ w (winI k) (winSI k) = (M : ℝ) := by
      simp only [mssim] at heq
      have hmul := congrArg ((M : ℝ) * ·) heq
      field_simp [hMR.ne'] at hmul
      linarith
    have hdiff_zero : ∑ k : Fin M, (1 - ssim C₁ C₂ w (winI k) (winSI k)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_eq, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ sub_nonneg.mpr (ssim_le_one hC₁ hC₂ hw_nn (hI k) (hSI k)))] at hdiff_zero
    have hj := sub_eq_zero.mp (hdiff_zero j (Finset.mem_univ j))
    exact (ssim_eq_one_iff hC₁ hC₂ hw (hI j) (hSI j)).mp hj.symm
  · intro hall
    simp only [mssim]
    have hsum : ∑ j : Fin M, ssim C₁ C₂ w (winI j) (winSI j) = (M : ℝ) := by
      calc
        ∑ j : Fin M, ssim C₁ C₂ w (winI j) (winSI j) = ∑ _j : Fin M, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hall j]
          exact ssim_self hC₁ hC₂ hw_nn _
        _ = (M : ℝ) := by simp
    rw [hsum]
    field_simp [hMR.ne']

/-- **Formalization Note Counterexample (Negative SSIM/MSSIM on Grayscale Images, Section 3.2.2,
L650–651)**: using the paper's exact constants `C₁ = (0.01 * 255)²` and `C₂ = (0.03 * 255)²`,
positive uniform weights summing to `1`, and valid 8-bit grayscale windows with pixels in
`[0, 255]`, `SSIM` (and hence `MSSIM`) is strictly negative, showing the true range is `(-1, 1]`
rather than `[0, 1]`. -/
theorem ssim_negative_grayscale_counterexample :
    let C₁ : ℝ := (0.01 * 255) ^ 2
    let C₂ : ℝ := (0.03 * 255) ^ 2
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 0 else 255
    let y : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 255 else 0
    (∀ i, 0 < w i) ∧ (∑ i : Fin 2, w i = 1) ∧
      (∀ i, 0 ≤ x i ∧ x i ≤ 255) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 255) ∧
      ssim C₁ C₂ w x y < 0 ∧
      mssim C₁ C₂ w (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ y) < 0 := by
  dsimp only
  refine ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp only [ssim, weightedMean, weightedVar, weightedCov, Fin.sum_univ_two]
    norm_num
  · simp only [mssim, ssim, weightedMean, weightedVar, weightedCov, Fin.sum_univ_one,
      Fin.sum_univ_two]
    norm_num

end SSIMAndMSSIM

section NCC

/-- Normalized Cross-Correlation coefficient between cover image `I` and stego-image `SI`
(Section 3.2.2, Equation (13), L659). -/
noncomputable def imageNCC {r₁ r₂ : ℕ} (I SI : Matrix (Fin r₁) (Fin r₂) ℝ) : ℝ :=
  (∑ i : Fin r₁, ∑ j : Fin r₂, I i j * SI i j) / (∑ i : Fin r₁, ∑ j : Fin r₂, (I i j) ^ 2)

/-- Identical nonzero images have `NCC(I, I) = 1` (Section 3.2.2, L662). -/
theorem imageNCC_self {r₁ r₂ : ℕ} {I : Matrix (Fin r₁) (Fin r₂) ℝ} (hI : I ≠ 0) :
    imageNCC I I = 1 := by
  have hsum_pos : 0 < ∑ i : Fin r₁, ∑ j : Fin r₂, (I i j) ^ 2 := by
    refine lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    intro h0
    apply hI
    have h0' : ∑ i : Fin r₁, ∑ j : Fin r₂, (I i j) ^ 2 = 0 := h0.symm
    rw [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (I i j))] at h0'
    ext i j
    have hi := h0' i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (I i j))] at hi
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  simp only [imageNCC]
  have hnum : ∑ i : Fin r₁, ∑ j : Fin r₂, I i j * I i j =
      ∑ i : Fin r₁, ∑ j : Fin r₂, (I i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnum, div_self hsum_pos.ne']

/-- Comparing with the zero image gives `NCC(I, 0) = 0`. -/
@[simp]
theorem imageNCC_zero_right {r₁ r₂ : ℕ} (I : Matrix (Fin r₁) (Fin r₂) ℝ) :
    imageNCC I 0 = 0 := by
  simp [imageNCC]

/-- Orthogonal images have `NCC(I, SI) = 0`. -/
theorem imageNCC_eq_zero_of_orthogonal {r₁ r₂ : ℕ} {I SI : Matrix (Fin r₁) (Fin r₂) ℝ}
    (horth : ∑ i : Fin r₁, ∑ j : Fin r₂, I i j * SI i j = 0) :
    imageNCC I SI = 0 := by
  simp [imageNCC, horth]

/-- For nonnegative images (in particular grayscale images), `NCC(I, SI) ≥ 0`. -/
theorem imageNCC_nonneg {r₁ r₂ : ℕ} {I SI : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hI : ∀ i j, 0 ≤ I i j) (hSI : ∀ i j, 0 ≤ SI i j) :
    0 ≤ imageNCC I SI :=
  div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hI i j) (hSI i j))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end NCC

section Entropy

/-- Empirical pixel-intensity probability mass function `p : PMF (Fin 256)` of an 8-bit grayscale
image `I : Matrix (Fin r₁) (Fin r₂) (Fin 256)` (Section 3.2.2, L676). -/
noncomputable def imageHistogramPMF {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) : PMF (Fin 256) :=
  let _ : Nonempty (Fin r₁ × Fin r₂) := ⟨(⟨0, hr₁⟩, ⟨0, hr₂⟩)⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin r₁ × Fin r₂)).map (fun p ↦ I p.1 p.2)

/-- The empirical probability `p_k` of intensity level `k : Fin 256` equals the fraction of image
pixels having intensity `k` (Section 3.2.2, L676). -/
theorem imageHistogramPMF_toReal {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) (k : Fin 256) :
    (imageHistogramPMF hr₁ hr₂ I k).toReal =
      ((Finset.univ.filter (fun p : Fin r₁ × Fin r₂ ↦ I p.1 p.2 = k)).card : ℝ) /
        ((r₁ * r₂ : ℕ) : ℝ) := by
  classical
  let _ : Nonempty (Fin r₁ × Fin r₂) := ⟨(⟨0, hr₁⟩, ⟨0, hr₂⟩)⟩
  simp only [imageHistogramPMF, PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_prod, Fintype.card_fin]
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [hr₁.ne', hr₂.ne'])]
  have hterm : ∀ p : Fin r₁ × Fin r₂,
      (if k = I p.1 p.2 then ((r₁ * r₂ : ℕ) : ENNReal)⁻¹ else 0).toReal =
        if I p.1 p.2 = k then (((r₁ * r₂ : ℕ) : ℝ))⁻¹ else 0 := by
    intro p
    by_cases hp : I p.1 p.2 = k
    · have hp' : k = I p.1 p.2 := hp.symm
      have h1 : (if k = I p.1 p.2 then ((r₁ * r₂ : ℕ) : ENNReal)⁻¹ else 0) =
          ((r₁ * r₂ : ℕ) : ENNReal)⁻¹ := by simp only [hp', ↓reduceIte]
      have h2 : (if I p.1 p.2 = k then (((r₁ * r₂ : ℕ) : ℝ))⁻¹ else 0) =
          (((r₁ * r₂ : ℕ) : ℝ))⁻¹ := by simp only [hp, ↓reduceIte]
      rw [h1, h2, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · have hp' : k ≠ I p.1 p.2 := fun h ↦ hp h.symm
      have h1 : (if k = I p.1 p.2 then ((r₁ * r₂ : ℕ) : ENNReal)⁻¹ else 0) = 0 := by
        simp only [hp', ↓reduceIte]
      have h2 : (if I p.1 p.2 = k then (((r₁ * r₂ : ℕ) : ℝ))⁻¹ else 0) = 0 := by
        simp only [hp, ↓reduceIte]
      rw [h1, h2, ENNReal.toReal_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]

/-- Shannon entropy of an 8-bit grayscale image (Section 3.2.2, Equation (14), L672), defined
directly via `Cslib.Probability.PMF.entropy` (`CslibFrontier.Probability.Entropy`). -/
noncomputable def imageEntropy {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) : ℝ :=
  Cslib.Probability.PMF.entropy (imageHistogramPMF hr₁ hr₂ I)

/-- Exact match with Equation (14) (L672): `E = -∑_{k=0}^{255} p_k log₂ p_k`. -/
theorem imageEntropy_eq_sum {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) :
    imageEntropy hr₁ hr₂ I =
      -∑ k : Fin 256,
        (imageHistogramPMF hr₁ hr₂ I k).toReal *
          Real.logb 2 (imageHistogramPMF hr₁ hr₂ I k).toReal := by
  rw [imageEntropy, Cslib.Probability.PMF.entropy_eq_sum_surprisal]
  simp only [Cslib.Probability.PMF.surprisal, mul_neg, Finset.sum_neg_distrib]

/-- Image entropy is always nonnegative (directly from `Cslib.Probability.PMF.entropy_nonneg`). -/
theorem imageEntropy_nonneg {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) :
    0 ≤ imageEntropy hr₁ hr₂ I :=
  Cslib.Probability.PMF.entropy_nonneg _

/-- Any 8-bit grayscale image has Shannon entropy at most `8` bits (directly from
`Cslib.Probability.PMF.entropy_le_log_card`). -/
theorem imageEntropy_le_eight {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) :
    imageEntropy hr₁ hr₂ I ≤ 8 := by
  have h := Cslib.Probability.PMF.entropy_le_log_card (imageHistogramPMF hr₁ hr₂ I)
  rw [Fintype.card_fin] at h
  have hlog : Real.logb 2 ((256 : ℕ) : ℝ) = 8 := by
    have h256 : ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [h256, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hlog] at h
  exact h

/-- A constant grayscale image has zero Shannon entropy. -/
theorem imageEntropy_const {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (v : Fin 256) :
    imageEntropy hr₁ hr₂ (Matrix.of fun _ _ ↦ v) = 0 := by
  have hpmf : imageHistogramPMF hr₁ hr₂ (Matrix.of fun _ _ ↦ v) = PMF.pure v := by
    let _ : Nonempty (Fin r₁ × Fin r₂) := ⟨(⟨0, hr₁⟩, ⟨0, hr₂⟩)⟩
    ext k
    simp only [imageHistogramPMF, PMF.map_apply, Matrix.of_apply, PMF.pure_apply,
      Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
    by_cases hk : k = v
    · have hne : ((r₁ : ENNReal) * (r₂ : ENNReal)) ≠ 0 := by
        simp [hr₁.ne', hr₂.ne']
      have htop : ((r₁ : ENNReal) * (r₂ : ENNReal)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
      simp only [hk, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      exact ENNReal.mul_inv_cancel hne htop
    · simp [hk]
  rw [imageEntropy, hpmf, Cslib.Probability.PMF.entropy_pure]

/-- Permuting pixel coordinates leaves the empirical histogram and Shannon entropy unchanged. -/
theorem imageEntropy_reindex {r₁ r₂ r₁' r₂' : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr₁' : 0 < r₁') (hr₂' : 0 < r₂')
    (e : Fin r₁' × Fin r₂' ≃ Fin r₁ × Fin r₂)
    (I : Matrix (Fin r₁) (Fin r₂) (Fin 256)) :
    imageEntropy hr₁' hr₂' (Matrix.of fun i j ↦ I (e (i, j)).1 (e (i, j)).2) =
      imageEntropy hr₁ hr₂ I := by
  have hpmf :
      imageHistogramPMF hr₁' hr₂' (Matrix.of fun i j ↦ I (e (i, j)).1 (e (i, j)).2) =
        imageHistogramPMF hr₁ hr₂ I := by
    let _ : Nonempty (Fin r₁ × Fin r₂) := ⟨(⟨0, hr₁⟩, ⟨0, hr₂⟩)⟩
    let _ : Nonempty (Fin r₁' × Fin r₂') := ⟨(⟨0, hr₁'⟩, ⟨0, hr₂'⟩)⟩
    have hcomp :
        (fun p : Fin r₁' × Fin r₂' ↦ I (e p).1 (e p).2) =
          (fun q : Fin r₁ × Fin r₂ ↦ I q.1 q.2) ∘ e := rfl
    simp only [imageHistogramPMF, Matrix.of_apply]
    rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rw [imageEntropy, imageEntropy, hpmf]

end Entropy

section NAE

/-- Normalized Absolute Error between cover image `CI` and stego-image `SI` (Section 3.2.2,
Equation (15), L682). -/
noncomputable def imageNAE {r₁ r₂ : ℕ} (CI SI : Matrix (Fin r₁) (Fin r₂) ℝ) : ℝ :=
  (∑ i : Fin r₁, ∑ j : Fin r₂, |CI i j - SI i j|) / (∑ i : Fin r₁, ∑ j : Fin r₂, CI i j)

/-- NAE is nonnegative for any nonnegative cover image. -/
theorem imageNAE_nonneg {r₁ r₂ : ℕ} {CI SI : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hCI : ∀ i j, 0 ≤ CI i j) :
    0 ≤ imageNAE CI SI :=
  div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hCI i j)

/-- Identical images have `NAE(CI, CI) = 0`. -/
@[simp]
theorem imageNAE_self {r₁ r₂ : ℕ} (CI : Matrix (Fin r₁) (Fin r₂) ℝ) :
    imageNAE CI CI = 0 := by
  simp [imageNAE]

/-- For a cover image with positive total intensity, `NAE(CI, SI) = 0 ↔ CI = SI`. -/
theorem imageNAE_eq_zero_iff {r₁ r₂ : ℕ} {CI SI : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hpos : 0 < ∑ i : Fin r₁, ∑ j : Fin r₂, CI i j) :
    imageNAE CI SI = 0 ↔ CI = SI := by
  simp only [imageNAE, div_eq_zero_iff, hpos.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  constructor
  · intro h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)] at hi
    exact sub_eq_zero.mp (abs_eq_zero.mp (hi j (Finset.mem_univ j)))
  · rintro rfl
    simp

/-- **Sharp Upper-Bound Repair for NAE**: if `0 ≤ SI(i, j) ≤ 2 * CI(i, j)` pointwise and the cover
image has positive total intensity, then `NAE(CI, SI) ≤ 1`. -/
theorem imageNAE_le_one_of_le_two_mul {r₁ r₂ : ℕ} {CI SI : Matrix (Fin r₁) (Fin r₂) ℝ}
    (hpos : 0 < ∑ i : Fin r₁, ∑ j : Fin r₂, CI i j)
    (hSI : ∀ i j, 0 ≤ SI i j ∧ SI i j ≤ 2 * CI i j) :
    imageNAE CI SI ≤ 1 := by
  simp only [imageNAE]
  rw [div_le_one hpos]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have ⟨h0, h2⟩ := hSI i j
  rw [abs_le]
  constructor <;> linarith

/-- **Formalization Note Counterexample (NAE Exceeding `1` on Valid Grayscale Images, Section 3.2.2,
L685)**: on valid 8-bit grayscale images `CI, SI` with all pixel intensities in `[0, 255]` and
positive total intensity (`CI ≡ 1`, `SI ≡ 255`), `NAE(CI, SI) = 254 > 1`, disproving the
unqualified `[0, 1]` range claim on L685. -/
theorem imageNAE_gt_one_grayscale_counterexample :
    ∃ (CI SI : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, 0 ≤ CI i j ∧ CI i j ≤ 255) ∧
      (∀ i j, 0 ≤ SI i j ∧ SI i j ≤ 255) ∧
      0 < ∑ i : Fin 2, ∑ j : Fin 2, CI i j ∧
      imageNAE CI SI = 254 ∧ 1 < imageNAE CI SI := by
  let CI : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let SI : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 255
  refine ⟨CI, SI, fun _ _ ↦ by norm_num [CI], fun _ _ ↦ by norm_num [SI], ?_, ?_, ?_⟩
  · norm_num [CI, Fin.sum_univ_two]
  · simp only [imageNAE, CI, SI, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  · simp only [imageNAE, CI, SI, Matrix.of_apply, Fin.sum_univ_two]
    norm_num

end NAE

end Papers.arxiv_2110_11418
