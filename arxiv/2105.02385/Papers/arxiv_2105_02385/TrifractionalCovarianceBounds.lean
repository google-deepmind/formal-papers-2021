module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyue Han, "A Gladyshev theorem for
   trifractional Brownian motion and $n$-th order fractional Brownian motion", arXiv:2105.02385,
   https://arxiv.org/abs/2105.02385, DOI: https://doi.org/10.1214/21-ecp422. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Process.TrifractionalBrownian
public import Papers.arxiv_2105_02385.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Trifractional Brownian Motion: Interior Increment Covariance Bounds (Lemma 3.1(a)-(b))

Formalization of the covariance rectangle formulas, mixed partial derivative representation, and
Lemma 3.1(a)-(b) (Eqs. (3.6), (3.1), (3.2), and (3.3)) of Han (`arXiv:2105.02385`). Boundary
increment bounds (`j = 1`) and the sharpened form of Lemma 3.1(d) reside in
`Papers.arxiv_2105_02385.TrifractionalBoundaryBounds`.

## Main declarations

* `Papers.arxiv_2105_02385.incrCov_trifbm_eq`,
  `Papers.arxiv_2105_02385.incrCov_trifbm_one_left`,
  `Papers.arxiv_2105_02385.incrCov_trifbm_one_one`,
  `Papers.arxiv_2105_02385.trifbmCov_le_left`,
  `Papers.arxiv_2105_02385.trifbmCov_le_right`,
  `Papers.arxiv_2105_02385.incrCov_trifbm_one_one_le`:
  covariance difference formulas and `j = k = 1` bounds.
* `Papers.arxiv_2105_02385.trifbmMixedDeriv`,
  `Papers.arxiv_2105_02385.trifbmMixedDeriv_le_bound1`,
  `Papers.arxiv_2105_02385.trifbmMixedDeriv_le_min`:
  mixed derivative `∂_s ∂_t C_{H,K}` and pointwise bounds (Eq. (3.6)).
* `Papers.arxiv_2105_02385.lemma_upper_bound_1a`,
  `Papers.arxiv_2105_02385.lemma_upper_bound_1b_ge`,
  `Papers.arxiv_2105_02385.lemma_upper_bound_1b_lt`:
  Lemma 3.1(a)-(b) (`1 < j`, `1 < k`).

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * Eq. (3.6): `Papers.arxiv_2105_02385.trifbmMixedDeriv_le_bound1`.
  * Lemma 3.1(a), Eq. (3.1): `Papers.arxiv_2105_02385.lemma_upper_bound_1a`.
  * Lemma 3.1(b), Eq. (3.2): `Papers.arxiv_2105_02385.lemma_upper_bound_1b_ge`.
  * Lemma 3.1(b), Eq. (3.3): `Papers.arxiv_2105_02385.lemma_upper_bound_1b_lt`.

## Formalization Notes

None in this module (see `Papers.arxiv_2105_02385.TrifractionalBoundaryBounds` for Lemma 3.1(d)).
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Real

section CovarianceDifferences

/-- Exact `trifbmCov` rectangle difference formula for `incrCov` of a centered Gaussian process
with covariance kernel `trifbmCov H K`. -/
theorem incrCov_trifbm_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) (m n j k : ℕ) :
    incrCov Z P m n j k =
      trifbmCov H K ((j : ℝ≥0) / 2 ^ m) ((k : ℝ≥0) / 2 ^ n) +
        trifbmCov H K (((j - 1 : ℕ) : ℝ≥0) / 2 ^ m) (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) -
        trifbmCov H K ((j : ℝ≥0) / 2 ^ m) (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) -
        trifbmCov H K (((j - 1 : ℕ) : ℝ≥0) / 2 ^ m) ((k : ℝ≥0) / 2 ^ n) := by
  have hP := hZ_gp.isProbabilityMeasure
  have hint (t : ℝ≥0) : Integrable (Z t) P := (hZ_gp.hasGaussianLaw_eval t).integrable
  have hmem (t : ℝ≥0) : MemLp (Z t) 2 P := (hZ_gp.hasGaussianLaw_eval t).memLp_two
  rw [incrCov_eq_covariance_sub hint hZ_mean]
  rw [covariance_fun_sub_left (hmem _) (hmem _),
    covariance_fun_sub_right (hmem _) (hmem _) (hmem _),
    covariance_fun_sub_right (hmem _) (hmem _) (hmem _)]
  · simp only [hZ_cov]
    ring
  · exact (hmem _).sub (hmem _)

/-- Boundary formula for `incrCov` when `j = 1` (`0 < H`, `0 < K`). -/
theorem incrCov_trifbm_one_left {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH : 0 < H) (hK : 0 < K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) (m n k : ℕ) :
    incrCov Z P m n 1 k =
      trifbmCov H K (1 / (2 : ℝ≥0) ^ m) ((k : ℝ≥0) / 2 ^ n) -
        trifbmCov H K (1 / (2 : ℝ≥0) ^ m) (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
  rw [incrCov_trifbm_eq hZ_gp hZ_mean hZ_cov m n 1 k]
  simp only [Nat.cast_one, Nat.sub_self, Nat.cast_zero, zero_div,
    trifbmCov_zero_left hH.ne' hK.ne', add_zero, sub_zero]

/-- Diagonal origin-cell covariance `φ^{(m,n)}_{1,1}` of a trifractional Brownian motion. -/
theorem incrCov_trifbm_one_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH : 0 < H) (hK : 0 < K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) (m n : ℕ) :
    incrCov Z P m n 1 1 = trifbmCov H K (1 / (2 : ℝ≥0) ^ m) (1 / (2 : ℝ≥0) ^ n) := by
  rw [incrCov_trifbm_one_left hH hK hZ_gp hZ_mean hZ_cov m n 1]
  simp [trifbmCov_zero_right hH.ne' hK.ne']

/-- Pointwise bound `trifbmCov H K s t ≤ (s : ℝ) ^ (2 * H * K)` when `0 ≤ K`. -/
theorem trifbmCov_le_left {H K : ℝ} (hK : 0 ≤ K) (s t : ℝ≥0) :
    trifbmCov H K s t ≤ (s : ℝ) ^ (2 * H * K) := by
  rw [trifbmCov_apply]
  have hle : (t : ℝ) ^ (2 * H) ≤ (t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H) :=
    le_add_of_nonneg_right (Real.rpow_nonneg s.coe_nonneg _)
  have hrpow : (t : ℝ) ^ (2 * H * K) ≤ ((t : ℝ) ^ (2 * H) + (s : ℝ) ^ (2 * H)) ^ K := by
    rw [Real.rpow_mul t.coe_nonneg]
    exact Real.rpow_le_rpow (Real.rpow_nonneg t.coe_nonneg _) hle hK
  linarith

/-- Pointwise bound `trifbmCov H K s t ≤ (t : ℝ) ^ (2 * H * K)` when `0 ≤ K`. -/
theorem trifbmCov_le_right {H K : ℝ} (hK : 0 ≤ K) (s t : ℝ≥0) :
    trifbmCov H K s t ≤ (t : ℝ) ^ (2 * H * K) := by
  rw [trifbmCov_symm]
  exact trifbmCov_le_left hK t s

/-- Nonnegativity and scale bound for `φ^{(m,n)}_{1,1}`. -/
theorem incrCov_trifbm_one_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH : 0 < H) (hK0 : 0 < K) (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) (m n : ℕ) :
    0 ≤ incrCov Z P m n 1 1 ∧
      incrCov Z P m n 1 1 ≤ (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by
  rw [incrCov_trifbm_one_one hH hK0 hZ_gp hZ_mean hZ_cov m n]
  refine ⟨trifbmCov_nonneg H hK1.le _ _, ?_⟩
  refine (trifbmCov_le_left hK0.le _ _).trans_eq ?_
  have hcast : ((1 / (2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-(m : ℝ)) := by
    push_cast
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  rw [hcast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

end CovarianceDifferences

section MixedPartialBounds

/-- Mixed partial derivative `∂_s ∂_t C_{H,K}(s, t) = 4 K (1 - K) H² (t^{2H} + s^{2H})^{K - 2}
(s t)^{2H - 1}`. -/
def trifbmMixedDeriv (H K s t : ℝ) : ℝ :=
  4 * K * (1 - K) * H ^ 2 * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) * (s * t) ^ (2 * H - 1)

/-- Definitional expansion of `trifbmMixedDeriv`. -/
theorem trifbmMixedDeriv_def (H K s t : ℝ) :
    trifbmMixedDeriv H K s t =
      4 * K * (1 - K) * H ^ 2 * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) *
        (s * t) ^ (2 * H - 1) := by
  unfold trifbmMixedDeriv; rfl

/-- Nonnegativity of `trifbmMixedDeriv H K s t` for `0 < K < 1` and `0 ≤ s, t`. -/
theorem trifbmMixedDeriv_nonneg {H K s t : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ trifbmMixedDeriv H K s t := by
  unfold trifbmMixedDeriv
  have h1K : 0 ≤ 1 - K := sub_nonneg.mpr hK1.le
  have hpow1 : 0 ≤ (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) :=
    Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg ht _) (Real.rpow_nonneg hs _)) _
  have hpow2 : 0 ≤ (s * t) ^ (2 * H - 1) := Real.rpow_nonneg (mul_nonneg hs ht) _
  positivity

/-- Mixed derivative upper bound (Eq. (3.6)):
`trifbmMixedDeriv H K s t ≤ L₁ * (s * t) ^ (H * K - 1)` for `s, t > 0` and `0 < K < 1`. -/
theorem trifbmMixedDeriv_le_bound1 {H K s t : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    (hs : 0 < s) (ht : 0 < t) :
    trifbmMixedDeriv H K s t ≤ trifbmBoundConst₁ H K * (s * t) ^ (H * K - 1) := by
  unfold trifbmMixedDeriv
  rw [trifbmBoundConst₁_apply]
  have hst : 0 < s * t := mul_pos hs ht
  have hgm : 2 * (s * t) ^ H ≤ t ^ (2 * H) + s ^ (2 * H) := by
    have ht2 : (t ^ H) ^ 2 = t ^ (2 * H) := by
      rw [← Real.rpow_natCast (t ^ H) 2, ← Real.rpow_mul ht.le]; congr 1; norm_num; ring
    have hs2 : (s ^ H) ^ 2 = s ^ (2 * H) := by
      rw [← Real.rpow_natCast (s ^ H) 2, ← Real.rpow_mul hs.le]; congr 1; norm_num; ring
    rw [Real.mul_rpow hs.le ht.le]
    nlinarith [sq_nonneg (t ^ H - s ^ H)]
  have hrpow : (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) ≤
      (2 : ℝ) ^ (K - 2) * (s * t) ^ (H * K - 2 * H) := by
    have hle := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two (Real.rpow_pos_of_pos hst H))
      hgm (by linarith : K - 2 ≤ 0)
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hst.le H), ← Real.rpow_mul hst.le] at hle
    exact hle.trans_eq (by congr 2; ring)
  have hfour : (4 : ℝ) * (2 : ℝ) ^ (K - 2) = (2 : ℝ) ^ K := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_add two_pos]; congr 1; ring
  have hst_mul : (s * t) ^ (H * K - 2 * H) * (s * t) ^ (2 * H - 1) = (s * t) ^ (H * K - 1) := by
    rw [← Real.rpow_add hst]; congr 1; ring
  have hc : 0 ≤ 4 * K * (1 - K) * H ^ 2 := by
    have : 0 ≤ 1 - K := sub_nonneg.mpr hK1.le
    positivity
  calc 4 * K * (1 - K) * H ^ 2 * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) * (s * t) ^ (2 * H - 1)
      ≤ 4 * K * (1 - K) * H ^ 2 * ((2 : ℝ) ^ (K - 2) * (s * t) ^ (H * K - 2 * H)) *
          (s * t) ^ (2 * H - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hc)
          (Real.rpow_nonneg hst.le _)
    _ = (4 * (2 : ℝ) ^ (K - 2)) * (1 - K) * K * H ^ 2 *
          ((s * t) ^ (H * K - 2 * H) * (s * t) ^ (2 * H - 1)) := by ring
    _ = (2 : ℝ) ^ K * (1 - K) * K * H ^ 2 * (s * t) ^ (H * K - 1) := by
        rw [hfour, hst_mul]

/-- Mixed derivative minimum bound:
`trifbmMixedDeriv H K s t ≤ L₂ * min (s ^ (2 * H * (K - 2))) (t ^ (2 * H * (K - 2))) *
(s * t) ^ (2 * H - 1)` for `s, t > 0` and `0 < K < 1`. -/
theorem trifbmMixedDeriv_le_min {H K s t : ℝ} (hK0 : 0 < K) (hK1 : K < 1)
    (hs : 0 < s) (ht : 0 < t) :
    trifbmMixedDeriv H K s t ≤
      trifbmBoundConst₂ H K * min (s ^ (2 * H * (K - 2))) (t ^ (2 * H * (K - 2))) *
        (s * t) ^ (2 * H - 1) := by
  unfold trifbmMixedDeriv
  rw [trifbmBoundConst₂_apply]
  have hK2 : K - 2 ≤ 0 := by linarith
  have h1 : (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) ≤ s ^ (2 * H * (K - 2)) := by
    calc (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2)
        ≤ (s ^ (2 * H)) ^ (K - 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hs _)
            (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _)) hK2
      _ = s ^ (2 * H * (K - 2)) := (Real.rpow_mul hs.le (2 * H) (K - 2)).symm
  have h2 : (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2) ≤ t ^ (2 * H * (K - 2)) := by
    calc (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2)
        ≤ (t ^ (2 * H)) ^ (K - 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht _)
            (le_add_of_nonneg_right (Real.rpow_nonneg hs.le _)) hK2
      _ = t ^ (2 * H * (K - 2)) := (Real.rpow_mul ht.le (2 * H) (K - 2)).symm
  have hc : 0 ≤ 4 * K * (1 - K) * H ^ 2 := by
    have : 0 ≤ 1 - K := sub_nonneg.mpr hK1.le
    positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_min h1 h2) hc)
    (Real.rpow_nonneg (mul_nonneg hs.le ht.le) _)

private lemma hasDerivAt_neg_add_rpow {H r y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ -(y ^ (2 * H) + s ^ (2 * H)) ^ r)
      (-2 * H * r * x ^ (2 * H - 1) * (y ^ (2 * H) + x ^ (2 * H)) ^ (r - 1)) x := by
  have hpos : 0 < y ^ (2 * H) + x ^ (2 * H) :=
    add_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)
  have h1 : HasDerivAt (fun s : ℝ ↦ y ^ (2 * H) + s ^ (2 * H)) (2 * H * x ^ (2 * H - 1)) x :=
    (Real.hasDerivAt_rpow_const (p := 2 * H) (Or.inl hx.ne')).const_add _
  exact (h1.rpow_const (p := r) (Or.inl hpos.ne')).neg.congr_deriv (by ring)

private lemma continuousOn_trifbmMixedDeriv {H K a' a b' b : ℝ} (ha' : 0 < a') (hb' : 0 < b') :
    ContinuousOn (Function.uncurry (trifbmMixedDeriv H K)) (Icc a' a ×ˢ Icc b' b) := by
  unfold trifbmMixedDeriv
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Icc a' a ×ˢ Icc b' b) :=
    continuous_fst.continuousOn
  have hsnd : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Icc a' a ×ˢ Icc b' b) :=
    continuous_snd.continuousOn
  have hp1 : ∀ p ∈ Icc a' a ×ˢ Icc b' b, p.1 ≠ 0 := fun p hp ↦ (ha'.trans_le hp.1.1).ne'
  have hp2 : ∀ p ∈ Icc a' a ×ˢ Icc b' b, p.2 ≠ 0 := fun p hp ↦ (hb'.trans_le hp.2.1).ne'
  have hsum : ∀ p ∈ Icc a' a ×ˢ Icc b' b, p.2 ^ (2 * H) + p.1 ^ (2 * H) ≠ 0 := fun p hp ↦
    (add_pos (Real.rpow_pos_of_pos (hb'.trans_le hp.2.1) _)
      (Real.rpow_pos_of_pos (ha'.trans_le hp.1.1) _)).ne'
  refine (continuousOn_const.mul ((hsnd.rpow_const fun p hp ↦ Or.inl (hp2 p hp)).add
    (hfst.rpow_const fun p hp ↦ Or.inl (hp1 p hp)) |>.rpow_const fun p hp ↦
    Or.inl (hsum p hp))).mul ((hfst.mul hsnd).rpow_const fun p hp ↦
    Or.inl (mul_pos (ha'.trans_le hp.1.1) (hb'.trans_le hp.2.1)).ne')

private lemma continuousOn_trifbmMixedDeriv_right {H K s b' b : ℝ} (hs : 0 < s) (hb' : 0 < b') :
    ContinuousOn (fun t : ℝ ↦ trifbmMixedDeriv H K s t) (Icc b' b) := by
  unfold trifbmMixedDeriv
  refine (continuousOn_const.mul (((continuousOn_id.rpow_const fun t (ht : t ∈ Icc b' b) ↦
    Or.inl (hb'.trans_le ht.1).ne').add continuousOn_const).rpow_const fun t (ht : t ∈ Icc b' b) ↦
    Or.inl (add_pos (Real.rpow_pos_of_pos (hb'.trans_le ht.1) _)
      (Real.rpow_pos_of_pos hs _)).ne')).mul ((continuousOn_const.mul continuousOn_id).rpow_const
    fun t (ht : t ∈ Icc b' b) ↦ Or.inl (mul_pos hs (hb'.trans_le ht.1)).ne')

private lemma dyadic_pred_div_pos {j : ℕ} (hj : 1 < j) (m : ℕ) :
    (0 : ℝ) < ((j - 1 : ℕ) : ℝ) / 2 ^ m := by
  have : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  positivity

private lemma dyadic_pred_le (j m : ℕ) : ((j - 1 : ℕ) : ℝ) / 2 ^ m ≤ (j : ℝ) / 2 ^ m := by
  gcongr; exact Nat.sub_le j 1

private lemma dyadic_sub_pred {j : ℕ} (hj : 1 ≤ j) (m : ℕ) :
    (j : ℝ) / 2 ^ m - ((j - 1 : ℕ) : ℝ) / 2 ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [Nat.cast_sub hj, Nat.cast_one, sub_div, sub_sub_cancel,
    ← Real.rpow_natCast, one_div, Real.rpow_neg zero_le_two]

private lemma dyadic_mul_rpow (p q m n : ℕ) (r : ℝ) :
    (((p : ℝ) / 2 ^ m) * ((q : ℝ) / 2 ^ n)) ^ r =
      ((p : ℝ) * (q : ℝ)) ^ r * (2 : ℝ) ^ (-((m + n : ℕ) : ℝ) * r) := by
  have hrew : ((p : ℝ) / 2 ^ m) * ((q : ℝ) / 2 ^ n) =
      ((p : ℝ) * (q : ℝ)) * (2 : ℝ) ^ (-((m + n : ℕ) : ℝ)) := by
    rw [div_mul_div_comm, ← pow_add, div_eq_mul_inv, ← Real.rpow_natCast,
      ← Real.rpow_neg zero_le_two]
  rw [hrew, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le]

private lemma incrCov_eq_iterated_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {m n j k : ℕ} (hj : 1 < j) (hk : 1 < k) :
    incrCov Z P m n j k =
      ∫ s in (((j - 1 : ℕ) : ℝ) / 2 ^ m)..((j : ℝ) / 2 ^ m),
        ∫ t in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n),
          trifbmMixedDeriv H K s t := by
  rw [incrCov_trifbm_eq hZ_gp hZ_mean hZ_cov m n j k]
  set a' : ℝ := ((j - 1 : ℕ) : ℝ) / 2 ^ m
  set a : ℝ := (j : ℝ) / 2 ^ m
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  set b : ℝ := (k : ℝ) / 2 ^ n
  have ha'_pos : 0 < a' := dyadic_pred_div_pos hj m
  have hb'_pos : 0 < b' := dyadic_pred_div_pos hk n
  have ha_le : a' ≤ a := dyadic_pred_le j m
  have hb_le : b' ≤ b := dyadic_pred_le k n
  have halg :
      trifbmCov H K ((j : ℝ≥0) / 2 ^ m) ((k : ℝ≥0) / 2 ^ n) +
        trifbmCov H K (((j - 1 : ℕ) : ℝ≥0) / 2 ^ m) (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) -
        trifbmCov H K ((j : ℝ≥0) / 2 ^ m) (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) -
        trifbmCov H K (((j - 1 : ℕ) : ℝ≥0) / 2 ^ m) ((k : ℝ≥0) / 2 ^ n) =
      (-(b ^ (2 * H) + a ^ (2 * H)) ^ K - -(b ^ (2 * H) + a' ^ (2 * H)) ^ K) -
        (-(b' ^ (2 * H) + a ^ (2 * H)) ^ K - -(b' ^ (2 * H) + a' ^ (2 * H)) ^ K) := by
    simp only [trifbmCov_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat]
    change (b ^ (2 * H * K) + a ^ (2 * H * K) - (b ^ (2 * H) + a ^ (2 * H)) ^ K) +
      (b' ^ (2 * H * K) + a' ^ (2 * H * K) - (b' ^ (2 * H) + a' ^ (2 * H)) ^ K) -
      (b' ^ (2 * H * K) + a ^ (2 * H * K) - (b' ^ (2 * H) + a ^ (2 * H)) ^ K) -
      (b ^ (2 * H * K) + a' ^ (2 * H * K) - (b ^ (2 * H) + a' ^ (2 * H)) ^ K) = _
    ring
  rw [halg]
  have houter_cont (y : ℝ) (hy : 0 < y) :
      ContinuousOn (fun s : ℝ ↦
        -2 * H * K * s ^ (2 * H - 1) * (y ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) (Icc a' a) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun s (hs : s ∈ Icc a' a) ↦
      Or.inl (ha'_pos.trans_le hs.1).ne')).mul ((continuousOn_const.add
      (continuousOn_id.rpow_const fun s (hs : s ∈ Icc a' a) ↦
        Or.inl (ha'_pos.trans_le hs.1).ne')).rpow_const fun s (hs : s ∈ Icc a' a) ↦
      Or.inl (add_pos (Real.rpow_pos_of_pos hy _)
        (Real.rpow_pos_of_pos (ha'_pos.trans_le hs.1) _)).ne')
  have houter (y : ℝ) (hy : 0 < y) :
      -(y ^ (2 * H) + a ^ (2 * H)) ^ K - -(y ^ (2 * H) + a' ^ (2 * H)) ^ K =
        ∫ s in a'..a,
          (-2 * H * K * s ^ (2 * H - 1) * (y ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s : ℝ ↦ -(y ^ (2 * H) + s ^ (2 * H)) ^ K) ha_le ?_
      (fun s hs ↦ hasDerivAt_neg_add_rpow hy (ha'_pos.trans hs.1))
      ((houter_cont y hy).intervalIntegrable_of_Icc ha_le)).symm
    exact ((continuousOn_const.add (continuousOn_id.rpow_const fun s (hs : s ∈ Icc a' a) ↦
      Or.inl (ha'_pos.trans_le hs.1).ne')).rpow_const fun s (hs : s ∈ Icc a' a) ↦
      Or.inl (add_pos (Real.rpow_pos_of_pos hy _)
        (Real.rpow_pos_of_pos (ha'_pos.trans_le hs.1) _)).ne').neg
  have hb_pos : 0 < b := hb'_pos.trans_le hb_le
  rw [houter b hb_pos, houter b' hb'_pos, ← intervalIntegral.integral_sub
    ((houter_cont b hb_pos).intervalIntegrable_of_Icc ha_le)
    ((houter_cont b' hb'_pos).intervalIntegrable_of_Icc ha_le)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ha_le] at hs
  have hs_pos : 0 < s := ha'_pos.trans_le hs.1
  have hinner_cont :
      ContinuousOn (fun t : ℝ ↦ 2 * H * (1 - K) * t ^ (2 * H - 1) *
        (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2)) (Icc b' b) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t (ht : t ∈ Icc b' b) ↦
      Or.inl (hb'_pos.trans_le ht.1).ne')).mul (((continuousOn_id.rpow_const
      fun t (ht : t ∈ Icc b' b) ↦ Or.inl (hb'_pos.trans_le ht.1).ne').add
      continuousOn_const).rpow_const fun t (ht : t ∈ Icc b' b) ↦ Or.inl (add_pos
        (Real.rpow_pos_of_pos (hb'_pos.trans_le ht.1) _) (Real.rpow_pos_of_pos hs_pos _)).ne')
  have hinner :
      -(b ^ (2 * H) + s ^ (2 * H)) ^ (K - 1) - -(b' ^ (2 * H) + s ^ (2 * H)) ^ (K - 1) =
        ∫ t in b'..b,
          (2 * H * (1 - K) * t ^ (2 * H - 1) * (t ^ (2 * H) + s ^ (2 * H)) ^ (K - 2)) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y : ℝ ↦ -(y ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) hb_le ?_ (fun t ht ↦ ?_)
      (hinner_cont.intervalIntegrable_of_Icc hb_le)).symm
    · exact (((continuousOn_id.rpow_const fun t (ht : t ∈ Icc b' b) ↦
        Or.inl (hb'_pos.trans_le ht.1).ne').add continuousOn_const).rpow_const
        fun t (ht : t ∈ Icc b' b) ↦ Or.inl (add_pos
          (Real.rpow_pos_of_pos (hb'_pos.trans_le ht.1) _) (Real.rpow_pos_of_pos hs_pos _)).ne').neg
    · have ht_pos : 0 < t := hb'_pos.trans ht.1
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (2 * H) + s ^ (2 * H)) (2 * H * t ^ (2 * H - 1)) t :=
        (Real.hasDerivAt_rpow_const (p := 2 * H) (Or.inl ht_pos.ne')).add_const _
      have hpos : 0 < t ^ (2 * H) + s ^ (2 * H) :=
        add_pos (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos hs_pos _)
      exact ((h1.rpow_const (p := K - 1) (Or.inl hpos.ne')).neg).congr_deriv (by
        rw [show (K - 1 : ℝ) - 1 = K - 2 by ring]; ring)
  have hrew_sub :
      (-2 * H * K * s ^ (2 * H - 1) * (b ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) -
        (-2 * H * K * s ^ (2 * H - 1) * (b' ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) =
      2 * H * K * s ^ (2 * H - 1) *
        (-(b ^ (2 * H) + s ^ (2 * H)) ^ (K - 1) - -(b' ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) := by
    ring
  change (-2 * H * K * s ^ (2 * H - 1) * (b ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) -
      (-2 * H * K * s ^ (2 * H - 1) * (b' ^ (2 * H) + s ^ (2 * H)) ^ (K - 1)) =
    ∫ t in b'..b, trifbmMixedDeriv H K s t
  rw [hrew_sub, hinner, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hb_le] at ht
  unfold trifbmMixedDeriv
  rw [Real.mul_rpow hs_pos.le (hb'_pos.trans_le ht.1).le]; ring

private lemma trifbmMixedDeriv_integrableOn {H K a' a b' b : ℝ} (ha' : 0 < a') (hb' : 0 < b') :
    Integrable (fun p : ℝ × ℝ ↦ trifbmMixedDeriv H K p.1 p.2)
      ((volume.restrict (Ioc a' a)).prod (volume.restrict (Ioc b' b))) := by
  rw [Measure.prod_restrict]
  exact ((continuousOn_trifbmMixedDeriv ha' hb').integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma incrCov_le_const_mul_of_mixedDeriv_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hK0 : 0 < K) (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {m n j k : ℕ} (hj : 1 < j) (hk : 1 < k)
    {B : ℝ} (hB : ∀ s ∈ Icc (((j - 1 : ℕ) : ℝ) / 2 ^ m) ((j : ℝ) / 2 ^ m),
      ∀ t ∈ Icc (((k - 1 : ℕ) : ℝ) / 2 ^ n) ((k : ℝ) / 2 ^ n), trifbmMixedDeriv H K s t ≤ B) :
    0 ≤ incrCov Z P m n j k ∧
      incrCov Z P m n j k ≤ (2 : ℝ) ^ (-((m + n : ℕ) : ℝ)) * B := by
  rw [incrCov_eq_iterated_integral hZ_gp hZ_mean hZ_cov hj hk]
  have ha'_pos : 0 < ((j - 1 : ℕ) : ℝ) / 2 ^ m := dyadic_pred_div_pos hj m
  have hb'_pos : 0 < ((k - 1 : ℕ) : ℝ) / 2 ^ n := dyadic_pred_div_pos hk n
  have ha_le : ((j - 1 : ℕ) : ℝ) / 2 ^ m ≤ (j : ℝ) / 2 ^ m := dyadic_pred_le j m
  have hb_le : ((k - 1 : ℕ) : ℝ) / 2 ^ n ≤ (k : ℝ) / 2 ^ n := dyadic_pred_le k n
  have ha_diff : (j : ℝ) / 2 ^ m - ((j - 1 : ℕ) : ℝ) / 2 ^ m = (2 : ℝ) ^ (-(m : ℝ)) :=
    dyadic_sub_pred (by omega) m
  have hb_diff : (k : ℝ) / 2 ^ n - ((k - 1 : ℕ) : ℝ) / 2 ^ n = (2 : ℝ) ^ (-(n : ℝ)) :=
    dyadic_sub_pred (by omega) n
  have hint_prod := trifbmMixedDeriv_integrableOn (H := H) (K := K)
    (a := (j : ℝ) / 2 ^ m) (b := (k : ℝ) / 2 ^ n) ha'_pos hb'_pos
  have hint_outer : IntervalIntegrable
      (fun s : ℝ ↦ ∫ t in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n),
        trifbmMixedDeriv H K s t)
      volume (((j - 1 : ℕ) : ℝ) / 2 ^ m) ((j : ℝ) / 2 ^ m) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha_le]
    simpa only [IntegrableOn, intervalIntegral.integral_of_le hb_le] using
      hint_prod.integral_prod_left
  have hnn : 0 ≤ ∫ s in (((j - 1 : ℕ) : ℝ) / 2 ^ m)..((j : ℝ) / 2 ^ m),
      ∫ t in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n), trifbmMixedDeriv H K s t := by
    refine intervalIntegral.integral_nonneg ha_le fun s hs ↦ ?_
    refine intervalIntegral.integral_nonneg hb_le fun t ht ↦ ?_
    exact trifbmMixedDeriv_nonneg hK0 hK1 (ha'_pos.trans_le hs.1).le (hb'_pos.trans_le ht.1).le
  refine ⟨hnn, ?_⟩
  have hinner_le (s : ℝ) (hs : s ∈ Icc (((j - 1 : ℕ) : ℝ) / 2 ^ m) ((j : ℝ) / 2 ^ m)) :
      ∫ t in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n), trifbmMixedDeriv H K s t ≤
        (2 : ℝ) ^ (-(n : ℝ)) * B := by
    have hcont_s := continuousOn_trifbmMixedDeriv_right (H := H) (K := K) (b := (k : ℝ) / 2 ^ n)
      (ha'_pos.trans_le hs.1) hb'_pos
    calc ∫ t in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n), trifbmMixedDeriv H K s t
        ≤ ∫ _ in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n), B :=
          intervalIntegral.integral_mono_on hb_le (hcont_s.intervalIntegrable_of_Icc hb_le)
            intervalIntegrable_const fun t ht ↦ hB s hs t ht
      _ = (2 : ℝ) ^ (-(n : ℝ)) * B := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hb_diff]
  calc ∫ s in (((j - 1 : ℕ) : ℝ) / 2 ^ m)..((j : ℝ) / 2 ^ m),
        ∫ t in (((k - 1 : ℕ) : ℝ) / 2 ^ n)..((k : ℝ) / 2 ^ n), trifbmMixedDeriv H K s t
      ≤ ∫ _ in (((j - 1 : ℕ) : ℝ) / 2 ^ m)..((j : ℝ) / 2 ^ m), ((2 : ℝ) ^ (-(n : ℝ)) * B) :=
        intervalIntegral.integral_mono_on ha_le hint_outer intervalIntegrable_const hinner_le
    _ = (2 : ℝ) ^ (-(m : ℝ)) * ((2 : ℝ) ^ (-(n : ℝ)) * B) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, ha_diff]
    _ = (2 : ℝ) ^ (-((m + n : ℕ) : ℝ)) * B := by
        rw [← mul_assoc, ← Real.rpow_add two_pos]; congr 2; push_cast; ring

end MixedPartialBounds

section Lemma31Interior

private lemma div_two_pow_rpow_eq (j m : ℕ) (r : ℝ) :
    ((j : ℝ) / 2 ^ m) ^ r = (j : ℝ) ^ r * (2 : ℝ) ^ (-(m : ℝ) * r) := by
  have hrew : (j : ℝ) / 2 ^ m = (j : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  rw [hrew, Real.mul_rpow (Nat.cast_nonneg j) (by positivity), ← Real.rpow_mul two_pos.le]

private lemma min_two_pow_factor {L J A B e₁ e₂ : ℝ} :
    (2 : ℝ) ^ e₁ * (L * min A B * (J * (2 : ℝ) ^ e₂)) =
      L * J * min ((2 : ℝ) ^ (e₁ + e₂) * A) ((2 : ℝ) ^ (e₁ + e₂) * B) := by
  rw [← mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (e₁ + e₂)),
    Real.rpow_add two_pos]
  ring

/-- **Lemma 3.1(a)** (Eq. (3.1)): for `0 < H < 1`, `0 < K < 1`, `1 < j`, and
`1 < k`, `0 ≤ φ^{(m,n)}_{j,k} ≤ L₁ 2^{-(n + m) H K} (k - 1)^{H K - 1} (j - 1)^{H K - 1}`. -/
theorem lemma_upper_bound_1a {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {m n j k : ℕ} (hj : 1 < j) (hk : 1 < k) :
    0 ≤ incrCov Z P m n j k ∧
      incrCov Z P m n j k ≤
        trifbmBoundConst₁ H K * (2 : ℝ) ^ (-((n + m : ℕ) : ℝ) * (H * K)) *
          ((k - 1 : ℕ) : ℝ) ^ (H * K - 1) * ((j - 1 : ℕ) : ℝ) ^ (H * K - 1) := by
  set a' : ℝ := ((j - 1 : ℕ) : ℝ) / 2 ^ m
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  have ha'_pos : 0 < a' := by
    have : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    positivity
  have hb'_pos : 0 < b' := by
    have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
    positivity
  have hHK1 : H * K - 1 < 0 := by nlinarith
  have hres := incrCov_le_const_mul_of_mixedDeriv_le hK0 hK1 hZ_gp hZ_mean hZ_cov hj hk
    (B := trifbmBoundConst₁ H K * (a' * b') ^ (H * K - 1)) fun s hs t ht ↦ by
      have hs_pos : 0 < s := ha'_pos.trans_le hs.1
      have ht_pos : 0 < t := hb'_pos.trans_le ht.1
      refine (trifbmMixedDeriv_le_bound1 hK0 hK1 hs_pos ht_pos).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (trifbmBoundConst₁_pos hH0 hK0 hK1).le
      exact Real.rpow_le_rpow_of_nonpos (mul_pos ha'_pos hb'_pos)
        (mul_le_mul hs.1 ht.1 hb'_pos.le hs_pos.le) hHK1.le
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  rw [Real.mul_rpow ha'_pos.le hb'_pos.le,
    div_two_pow_rpow_eq (j - 1) m (H * K - 1), div_two_pow_rpow_eq (k - 1) n (H * K - 1)]
  have hpow :
      (2 : ℝ) ^ (-((m + n : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (-(m : ℝ) * (H * K - 1)) * (2 : ℝ) ^ (-(n : ℝ) * (H * K - 1))) =
        (2 : ℝ) ^ (-((n + m : ℕ) : ℝ) * (H * K)) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  calc (2 : ℝ) ^ (-((m + n : ℕ) : ℝ)) * (trifbmBoundConst₁ H K *
          ((((j - 1 : ℕ) : ℝ) ^ (H * K - 1) * (2 : ℝ) ^ (-(m : ℝ) * (H * K - 1))) *
            (((k - 1 : ℕ) : ℝ) ^ (H * K - 1) * (2 : ℝ) ^ (-(n : ℝ) * (H * K - 1)))))
      = trifbmBoundConst₁ H K * ((2 : ℝ) ^ (-((m + n : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (-(m : ℝ) * (H * K - 1)) * (2 : ℝ) ^ (-(n : ℝ) * (H * K - 1)))) *
          ((k - 1 : ℕ) : ℝ) ^ (H * K - 1) * ((j - 1 : ℕ) : ℝ) ^ (H * K - 1) := by ring
    _ = _ := by rw [hpow]

private lemma lemma_upper_bound_1b_div {H K : ℝ} (m n a : ℕ) :
    (2 : ℝ) ^ (-((m + n : ℕ) : ℝ) + -((m + n : ℕ) : ℝ) * (2 * H - 1)) *
        (((a : ℝ) / 2 ^ m) ^ (2 * H * (K - 2))) =
      (a : ℝ) ^ (2 * H * K - 4 * H) /
        (2 : ℝ) ^ (2 * H * (n : ℝ) + (2 * H * K - 2 * H) * (m : ℝ)) := by
  rw [div_two_pow_rpow_eq a m (2 * H * (K - 2)), div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
    show 2 * H * (K - 2) = 2 * H * K - 4 * H by ring]
  have hpow :
      (2 : ℝ) ^ (-((m + n : ℕ) : ℝ) + -((m + n : ℕ) : ℝ) * (2 * H - 1)) *
          (2 : ℝ) ^ (-(m : ℝ) * (2 * H * K - 4 * H)) =
        (2 : ℝ) ^ (-(2 * H * (n : ℝ) + (2 * H * K - 2 * H) * (m : ℝ))) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  calc (2 : ℝ) ^ (-((m + n : ℕ) : ℝ) + -((m + n : ℕ) : ℝ) * (2 * H - 1)) *
        ((a : ℝ) ^ (2 * H * K - 4 * H) * (2 : ℝ) ^ (-(m : ℝ) * (2 * H * K - 4 * H)))
      = (a : ℝ) ^ (2 * H * K - 4 * H) *
          ((2 : ℝ) ^ (-((m + n : ℕ) : ℝ) + -((m + n : ℕ) : ℝ) * (2 * H - 1)) *
            (2 : ℝ) ^ (-(m : ℝ) * (2 * H * K - 4 * H))) := by ring
    _ = _ := by rw [hpow]

/-- **Lemma 3.1(b), case `1 / 2 ≤ H`** (Eq. (3.2)): for `1 / 2 ≤ H`, `0 < K < 1`,
`1 < j`, and `1 < k`,
`φ^{(m,n)}_{j,k} ≤ L₂ (j k)^{2 H - 1} min ((j-1)^{2HK-4H} / 2^{2Hn+(2HK-2H)m},
(k-1)^{2HK-4H} / 2^{2Hm+(2HK-2H)n})`. -/
theorem lemma_upper_bound_1b_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH : 1 / 2 ≤ H) (hK0 : 0 < K) (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {m n j k : ℕ} (hj : 1 < j) (hk : 1 < k) :
    incrCov Z P m n j k ≤
      trifbmBoundConst₂ H K * ((j : ℝ) * (k : ℝ)) ^ (2 * H - 1) *
        min (((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 4 * H) /
              (2 : ℝ) ^ (2 * H * (n : ℝ) + (2 * H * K - 2 * H) * (m : ℝ)))
            (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 4 * H) /
              (2 : ℝ) ^ (2 * H * (m : ℝ) + (2 * H * K - 2 * H) * (n : ℝ))) := by
  have hH0 : 0 < H := by linarith
  set a' : ℝ := ((j - 1 : ℕ) : ℝ) / 2 ^ m
  set b' : ℝ := ((k - 1 : ℕ) : ℝ) / 2 ^ n
  have ha'_pos : 0 < a' := dyadic_pred_div_pos hj m
  have hb'_pos : 0 < b' := dyadic_pred_div_pos hk n
  have hres := incrCov_le_const_mul_of_mixedDeriv_le hK0 hK1 hZ_gp hZ_mean hZ_cov hj hk
    (B := trifbmBoundConst₂ H K *
      min (a' ^ (2 * H * (K - 2))) (b' ^ (2 * H * (K - 2))) *
        (((j : ℝ) / 2 ^ m) * ((k : ℝ) / 2 ^ n)) ^ (2 * H - 1))
    fun s hs t ht ↦ by
      have hs_pos : 0 < s := ha'_pos.trans_le hs.1
      have ht_pos : 0 < t := hb'_pos.trans_le ht.1
      refine (trifbmMixedDeriv_le_min hK0 hK1 hs_pos ht_pos).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (min_le_min
        (Real.rpow_le_rpow_of_nonpos ha'_pos hs.1 (by nlinarith))
        (Real.rpow_le_rpow_of_nonpos hb'_pos ht.1 (by nlinarith)))
        (trifbmBoundConst₂_pos hH0 hK0 hK1).le)
        (Real.rpow_le_rpow (mul_nonneg hs_pos.le ht_pos.le)
          (mul_le_mul hs.2 ht.2 ht_pos.le (by positivity)) (by linarith)) (by positivity)
        (mul_nonneg (trifbmBoundConst₂_pos hH0 hK0 hK1).le (by positivity))
  refine hres.2.trans_eq ?_
  rw [dyadic_mul_rpow j k m n (2 * H - 1), min_two_pow_factor,
    lemma_upper_bound_1b_div (H := H) (K := K) m n (j - 1),
    add_comm m n, lemma_upper_bound_1b_div (H := H) (K := K) n m (k - 1)]

/-- **Lemma 3.1(b), case `H < 1 / 2`** (Eq. (3.3)): for `0 < H < 1 / 2`,
`0 < K < 1`, `1 < j`, and `1 < k`,
`φ^{(m,n)}_{j,k} ≤ L₂ ((j - 1)(k - 1))^{2H-1} min ((j-1)^{2HK-4H}/2^{2Hn+(2HK-2H)m},
(k-1)^{2HK-4H}/2^{2Hm+(2HK-2H)n})`. -/
theorem lemma_upper_bound_1b_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hK0 : 0 < K) (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {m n j k : ℕ} (hj : 1 < j) (hk : 1 < k) :
    incrCov Z P m n j k ≤
      trifbmBoundConst₂ H K * (((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ (2 * H - 1) *
        min (((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 4 * H) /
              (2 : ℝ) ^ (2 * H * (n : ℝ) + (2 * H * K - 2 * H) * (m : ℝ)))
            (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 4 * H) /
              (2 : ℝ) ^ (2 * H * (m : ℝ) + (2 * H * K - 2 * H) * (n : ℝ))) := by
  have ha'_pos : 0 < ((j - 1 : ℕ) : ℝ) / 2 ^ m := dyadic_pred_div_pos hj m
  have hb'_pos : 0 < ((k - 1 : ℕ) : ℝ) / 2 ^ n := dyadic_pred_div_pos hk n
  have hres := incrCov_le_const_mul_of_mixedDeriv_le hK0 hK1 hZ_gp hZ_mean hZ_cov hj hk
    (B := trifbmBoundConst₂ H K *
      min ((((j - 1 : ℕ) : ℝ) / 2 ^ m) ^ (2 * H * (K - 2)))
        ((((k - 1 : ℕ) : ℝ) / 2 ^ n) ^ (2 * H * (K - 2))) *
        ((((j - 1 : ℕ) : ℝ) / 2 ^ m) * (((k - 1 : ℕ) : ℝ) / 2 ^ n)) ^ (2 * H - 1))
    fun s hs t ht ↦ by
      have hs_pos : 0 < s := ha'_pos.trans_le hs.1
      have ht_pos : 0 < t := hb'_pos.trans_le ht.1
      refine (trifbmMixedDeriv_le_min hK0 hK1 hs_pos ht_pos).trans ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left (min_le_min
        (Real.rpow_le_rpow_of_nonpos ha'_pos hs.1 (by nlinarith))
        (Real.rpow_le_rpow_of_nonpos hb'_pos ht.1 (by nlinarith)))
        (trifbmBoundConst₂_pos hH0 hK0 hK1).le)
        (Real.rpow_le_rpow_of_nonpos (mul_pos ha'_pos hb'_pos)
          (mul_le_mul hs.1 ht.1 hb'_pos.le hs_pos.le) (by linarith)) (by positivity)
        (mul_nonneg (trifbmBoundConst₂_pos hH0 hK0 hK1).le (by positivity))
  refine hres.2.trans_eq ?_
  rw [dyadic_mul_rpow (j - 1) (k - 1) m n (2 * H - 1), min_two_pow_factor,
    lemma_upper_bound_1b_div (H := H) (K := K) m n (j - 1),
    add_comm m n, lemma_upper_bound_1b_div (H := H) (K := K) n m (k - 1)]

end Lemma31Interior

end

end

end Papers.arxiv_2105_02385
