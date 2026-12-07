module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria I. Delova, Olga S. Rozanova,
   "The Interplay of Regularizing Factors in the Model of Upper Hybrid Oscillations of Cold
   Plasma", arXiv:2111.07826 (v3), https://arxiv.org/abs/2111.07826, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126449. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2111_07826.Spectrum

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Upper Hybrid Plasma Oscillations: High- and Low-Collision Spectral Asymptotics

Asymptotic expansions of the characteristic roots `λ₂, λ₃, λ₄` of `uhCubicPoly B₀ ν` in the
high-collision (`ν → +∞`) and low-collision (`ν → 0`) regimes for the collisional upper hybrid
plasma oscillation model (`arXiv:2111.07826v3`, `Hybrid2.tex`),
formalizing Theorem 4 part 1 (``) and Remark 1 under standard Lean axioms.

1. **High-collision asymptotics (`ν → +∞`, Theorem 4 part 1, ll. 456, 465–466)**:
   `uhRealRoot B₀ ν = -1 / ν + O(1 / ν³)`, `uhOscBranch B₀ ν = -ν + i B₀ + O(1 / ν)`,
   `uhComplexPlus B₀ ν = -ν + i |B₀| + O(1 / ν)`, and
   `uhComplexMinus B₀ ν = -ν - i |B₀| + O(1 / ν)`, yielding `Im (uhOscBranch B₀ ν) → B₀` for
   every `B₀ : ℝ` (`uhComplexPlus` has `Im > 0` when `uhK B₀ ν > 0` so its limit is `|B₀|`,
   whereas `uhOscBranch` aligns the `±` branch sign with `B₀` so `Im (uhOscBranch B₀ ν) → B₀`,
   including `B₀ = 0` where `uhOscBranch 0 ν = -ν` for `4 ≤ ν`).
2. **Low-collision asymptotics (`ν → 0`, Remark 1, ll. 531–538)**:
   `uhRealRoot B₀ ν = -(1 / (B₀² + 1)) * ν + O(ν²)`,
   `uhComplexPlus B₀ ν = i √(B₀² + 1) - (1 / 2) * ((2 B₀² + 1) / (B₀² + 1)) * ν + O(ν²)`, and
   `uhComplexMinus B₀ ν = -i √(B₀² + 1) - (1 / 2) * ((2 B₀² + 1) / (B₀² + 1)) * ν + O(ν²)`,
   exact derivatives at `ν = 0`, and magnetic-field monotonicity and high-field limit `1` of the
   first-order damping rate `uhLowCollisionDamping B₀ = (1 / 2) * (2 B₀² + 1) / (B₀² + 1)`.

## Main declarations

* `eq_uhRealRoot_of_uhK_pos`, `isBigO_uhRealRoot_atTop`, `tendsto_uhRealRoot_atTop_zero`,
  `uhOscBranch_zero_of_ge_four`, `isBigO_uhComplexPlus_atTop`, `isBigO_uhComplexMinus_atTop`,
  `isBigO_uhOscBranch_atTop`, `tendsto_im_uhOscBranch_atTop`, `tendsto_im_uhComplexPlus_atTop`,
  `tendsto_im_uhComplexMinus_atTop`.
* `uhLowCollisionDamping`, `uhLowCollisionDamping_eq_one_sub`, `uhLowCollisionDamping_mem_Ico`,
  `uhLowCollisionDamping_le_iff_abs_le`, `tendsto_uhLowCollisionDamping_atTop`,
  `tendsto_uhLowCollisionDamping_atBot`, `abs_uhRealRoot_le_abs`, `uhRealRoot_zero_right`,
  `isBigO_uhRealRoot_nhds_zero`, `hasDerivAt_uhRealRoot_zero`, `uhComplexPlus_zero_right`,
  `uhComplexMinus_zero_right`, `isBigO_uhComplexPlus_nhds_zero`,
  `isBigO_uhComplexMinus_nhds_zero`, `hasDerivAt_uhComplexPlus_zero`,
  `hasDerivAt_uhComplexMinus_zero`.

## Source correspondence

* `Hybrid2.tex` (`arXiv:2111.07826v3`):
  * Theorem 4 part 1 (``, ll. 456, 465–466): `isBigO_uhRealRoot_atTop`,
    `isBigO_uhOscBranch_atTop`, `isBigO_uhComplexPlus_atTop`, `isBigO_uhComplexMinus_atTop`,
    `tendsto_im_uhOscBranch_atTop`, `tendsto_im_uhComplexPlus_atTop`.
  * Remark 1 (ll. 531–538): `isBigO_uhRealRoot_nhds_zero`, `isBigO_uhComplexPlus_nhds_zero`,
    `isBigO_uhComplexMinus_nhds_zero`, `hasDerivAt_uhComplexPlus_zero`, `uhLowCollisionDamping`,
    `uhLowCollisionDamping_mem_Ico`, `uhLowCollisionDamping_le_iff_abs_le`,
    `tendsto_uhLowCollisionDamping_atTop`, `tendsto_uhLowCollisionDamping_atBot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07826

open Asymptotics Filter Polynomial Set Topology

/-! ### 1. High-Collision Spectral Asymptotics (`ν → +∞`) -/

section HighCollision

private lemma tendsto_one_div_pow_atTop {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun ν : ℝ ↦ 1 / ν ^ k) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_div] using
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop hk)

/-- When `0 < uhK B₀ ν`, `uhRealRoot B₀ ν` is the unique real root of `uhCubicEval B₀ ν`. -/
theorem eq_uhRealRoot_of_uhK_pos {B₀ ν r₀ : ℝ} (hK : 0 < uhK B₀ ν)
    (hr₀ : uhCubicEval B₀ ν r₀ = 0) : r₀ = uhRealRoot B₀ ν := by
  have haeval : aeval (r₀ : ℂ) (uhCubicPoly B₀ ν) = 0 := by
    have hcast : aeval (algebraMap ℝ ℂ r₀) (uhCubicPoly B₀ ν) =
        algebraMap ℝ ℂ ((uhCubicPoly B₀ ν).eval r₀) := by
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    change aeval (algebraMap ℝ ℂ r₀) (uhCubicPoly B₀ ν) = 0
    rw [hcast, eval_uhCubicPoly, hr₀, map_zero]
  have hfac := congrArg (Polynomial.eval (r₀ : ℂ)) (uhCubicPoly_map_eq_star_of_uhK_nonneg hK.le)
  rw [Polynomial.eval_map_algebraMap, haeval] at hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hfac
  have him_pos : 0 < (uhComplexPlus B₀ ν).im := im_uhComplexPlus_pos_of_uhK_pos hK
  rcases mul_eq_zero.mp hfac.symm with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Complex.ofReal_injective (sub_eq_zero.mp h1)
    · have him := congrArg Complex.im (sub_eq_zero.mp h2); simp only [Complex.ofReal_im] at him
      linarith
  · have him := congrArg Complex.im (sub_eq_zero.mp h3)
    simp only [Complex.ofReal_im, Complex.star_def, Complex.conj_im] at him; linarith

private lemma exists_root_Icc_neg_two_div (B₀ : ℝ) {ν : ℝ} (hν : 3 ≤ ν) :
    ∃ r₀ ∈ Icc (-2 / ν) 0, uhCubicEval B₀ ν r₀ = 0 := by
  have hν_pos : 0 < ν := by linarith
  have hν3_pos : 0 < ν ^ 3 := pow_pos hν_pos 3
  have hneg : uhCubicEval B₀ ν (-2 / ν) < 0 := by
    have hp : uhCubicEval B₀ ν (-2 / ν) * ν ^ 3 =
        -ν ^ 2 * (ν ^ 2 - 6) - 2 * B₀ ^ 2 * ν ^ 2 - 8 := by
      rw [uhCubicEval_def]; field_simp [hν_pos.ne']; ring
    by_contra h; push Not at h
    nlinarith [mul_nonneg h hν3_pos.le, sq_nonneg B₀, sq_nonneg ν, hp]
  have hle : -2 / ν ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hν_pos.le
  have hc : Continuous (uhCubicEval B₀ ν) := by rw [funext (uhCubicEval_def B₀ ν)]; fun_prop
  exact intermediate_value_Icc hle hc.continuousOn ⟨hneg.le, by rw [uhCubicEval_zero]; linarith⟩

private lemma uhK_pos_of_ne_zero_of_large {B₀ ν : ℝ} (hB₀ : B₀ ≠ 0)
    (hν : 3 + 1 / |B₀| ≤ ν) : 0 < uhK B₀ ν := by
  have hB₀_sq : 0 < B₀ ^ 2 := sq_pos_of_ne_zero hB₀
  have hinv_pos : 0 < 1 / |B₀| := div_pos zero_lt_one (abs_pos.mpr hB₀)
  have hν_pos : 0 < ν := by linarith
  have hν_sq : (3 + 1 / |B₀|) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by positivity) hν 2
  have hexp : (3 + 1 / |B₀|) ^ 2 = 9 + 6 * (1 / |B₀|) + 1 / B₀ ^ 2 := by
    rw [show (3 + 1 / |B₀|) ^ 2 = 9 + 6 * (1 / |B₀|) + 1 / |B₀| ^ 2 by ring, sq_abs]
  have hmul : 5 * B₀ ^ 2 + 1 ≤ B₀ ^ 2 * ν ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith : 5 + 1 / B₀ ^ 2 ≤ ν ^ 2) hB₀_sq.le
    linarith [show B₀ ^ 2 * (5 + 1 / B₀ ^ 2) = 5 * B₀ ^ 2 + 1 by field_simp [hB₀_sq.ne']]
  rw [uhK_eq_biquadratic]
  have hquad : 0 < B₀ ^ 2 * ν ^ 2 + (2 * B₀ ^ 4 - 5 * B₀ ^ 2 - 1 / 4) := by
    nlinarith [sq_nonneg (B₀ ^ 2)]
  nlinarith [mul_pos (sq_pos_of_pos hν_pos) hquad, show 0 < (1 + B₀ ^ 2) ^ 3 by positivity]

private lemma uhRealRoot_bounds_and_err (B₀ : ℝ) {ν : ℝ}
    (hν : max 4 (3 + 1 / |B₀|) ≤ ν) :
    -2 / ν ≤ uhRealRoot B₀ ν ∧ uhRealRoot B₀ ν < 0 ∧
      |uhRealRoot B₀ ν - (-1 / ν)| ≤ (12 + 4 * B₀ ^ 2) * (1 / ν ^ 3) := by
  have hν4 : 4 ≤ ν := le_trans (le_max_left _ _) hν
  have hν_pos : 0 < ν := by linarith
  obtain ⟨r₀, ⟨hr₀_lo, _⟩, hr₀_root⟩ := exists_root_Icc_neg_two_div B₀ (by linarith)
  have hr_lt : uhRealRoot B₀ ν < 0 := by
    simpa using re_lt_zero_of_uhCubicPoly_root (B₀ := B₀) hν_pos
      (aeval_uhCubicPoly_uhRealRoot B₀ ν)
  have hr_lo : -2 / ν ≤ uhRealRoot B₀ ν := by
    by_cases hB₀ : B₀ = 0
    · subst hB₀
      have hK_neg : uhK 0 ν < 0 := by rw [uhK_zero_left]; nlinarith
      rw [uhRealRoot_def, ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hK_neg h).elim)]
      exact hr₀_lo.trans (le_csSup (bddAbove_uhCubicEval_zero 0 ν) hr₀_root)
    · rwa [← eq_uhRealRoot_of_uhK_pos
        (uhK_pos_of_ne_zero_of_large hB₀ (le_trans (le_max_right _ _) hν)) hr₀_root]
  refine ⟨hr_lo, hr_lt, ?_⟩
  set r := uhRealRoot B₀ ν; set D := (r + ν) ^ 2 + 1 + B₀ ^ 2
  have hD_pos : 0 < D := by positivity
  have hdiff : r - (-1 / ν) = (r ^ 2 + 2 * ν * r + 1 + B₀ ^ 2) / (ν * D) := by
    refine eq_div_of_mul_eq (mul_pos hν_pos hD_pos).ne' ?_
    have h1 : (r - (-1 / ν)) * (ν * D) = ν * (r * D) + D := by field_simp [hν_pos.ne']; ring
    rw [h1, uhRealRoot_eq_neg_div_add_err B₀ ν]; dsimp [D]; ring
  have hr_ge_half : -1 / 2 ≤ r :=
    le_trans (by rw [div_le_div_iff₀ (by norm_num) hν_pos]; linarith) hr_lo
  have hνr_lo : -4 ≤ 2 * ν * r := by
    have hm := mul_le_mul_of_nonneg_left hr_lo (by positivity : 0 ≤ 2 * ν)
    linarith [show 2 * ν * (-2 / ν) = -4 by field_simp [hν_pos.ne']; ring]
  have hνr_hi : 2 * ν * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hr_lt.le
  have hnum_abs : |r ^ 2 + 2 * ν * r + 1 + B₀ ^ 2| ≤ 3 + B₀ ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg r, sq_nonneg B₀], by nlinarith [sq_nonneg r]⟩
  have hD_ge : ν ^ 2 / 4 ≤ D := by
    have hsq : (ν / 2) ^ 2 ≤ (r + ν) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    dsimp [D]; nlinarith [sq_nonneg B₀]
  have hden_ge : ν ^ 3 / 4 ≤ ν * D := by
    linarith [mul_le_mul_of_nonneg_left hD_ge hν_pos.le, show ν * (ν ^ 2 / 4) = ν ^ 3 / 4 by ring]
  have hν3_pos : 0 < ν ^ 3 := pow_pos hν_pos 3
  rw [hdiff, abs_div, abs_of_pos (mul_pos hν_pos hD_pos)]
  exact (div_le_div₀ (by positivity) hnum_abs (by positivity) hden_ge).trans_eq
    (by field_simp [hν3_pos.ne']; ring)

/-- High-collision asymptotic expansion `uhRealRoot B₀ ν = -1 / ν + O(1 / ν³)` as `ν → +∞` for
every `B₀ : ℝ`. -/
theorem isBigO_uhRealRoot_atTop (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhRealRoot B₀ ν - (-1 / ν)) =O[atTop] (fun ν : ℝ ↦ 1 / ν ^ 3) := by
  rw [isBigO_iff]
  refine ⟨12 + 4 * B₀ ^ 2, eventually_atTop.mpr ⟨max 4 (3 + 1 / |B₀|), fun ν hν ↦ ?_⟩⟩
  have hν_pos : 0 < ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (le_trans (le_max_left _ _) hν)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (pow_pos hν_pos 3))]
  exact (uhRealRoot_bounds_and_err B₀ hν).2.2

/-- The canonical real root `uhRealRoot B₀ ν` tends to `0` as `ν → +∞`. -/
theorem tendsto_uhRealRoot_atTop_zero (B₀ : ℝ) :
    Tendsto (uhRealRoot B₀) atTop (𝓝 0) := by
  have hinv : Tendsto (fun ν : ℝ ↦ -1 / ν) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  simpa using ((isBigO_uhRealRoot_atTop B₀).trans_tendsto
    (tendsto_one_div_pow_atTop (by decide))).add hinv

private lemma uhComplex_zero_of_ge_four {ν : ℝ} (hν : 4 ≤ ν) :
    uhComplexPlus 0 ν = -(ν : ℂ) ∧ uhOscBranch 0 ν = -(ν : ℂ) ∧
      uhComplexMinus 0 ν = (-(ν + uhRealRoot 0 ν) : ℝ) := by
  have hmax : max 4 (3 + 1 / |(0 : ℝ)|) ≤ ν := max_le hν (by simp; linarith)
  obtain ⟨hr_lo, hr_lt, _⟩ := uhRealRoot_bounds_and_err 0 hmax
  set r := uhRealRoot 0 ν; have hν_pos : 0 < ν := by linarith
  have hrν_pos : 0 < r + ν := by
    have h2 : -1 / 2 ≤ -2 / ν := by rw [div_le_div_iff₀ (by norm_num) hν_pos]; linarith
    linarith
  have hfac : (r + ν) * (r ^ 2 + ν * r + 1) = 0 := by
    have h0 := uhCubicEval_uhRealRoot 0 ν; dsimp only [r]; rw [uhCubicEval_def] at h0; linarith
  have hquad : r ^ 2 + ν * r + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hrν_pos.ne'
  set b := 2 * ν + r; set c := 1 + (0 : ℝ) ^ 2 + ν ^ 2 + r * b
  have hdisc : b ^ 2 - 4 * c = r ^ 2 := by dsimp [b, c]; linear_combination -4 * hquad
  have hge : 4 * c ≤ b ^ 2 := by linarith [sq_nonneg r, hdisc]
  have hplus : uhComplexPlus 0 ν = -(ν : ℂ) := by
    rw [uhComplexPlus_of_ge hge]
    change (⟨(-b - Real.sqrt (b ^ 2 - 4 * c)) / 2, 0⟩ : ℂ) = -(ν : ℂ)
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_neg hr_lt]; apply Complex.ext <;> simp [b]; ring
  have hminus : uhComplexMinus 0 ν = (-(ν + r) : ℝ) := by
    rw [uhComplexMinus_of_ge hge]
    change (⟨(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, 0⟩ : ℂ) = (-(ν + r) : ℝ)
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_neg hr_lt]; apply Complex.ext <;> simp [b]; ring
  exact ⟨hplus, by rw [uhOscBranch_of_nonneg le_rfl, hplus], hminus⟩

/-- At zero magnetic field `B₀ = 0` and `4 ≤ ν`, `uhComplexPlus 0 ν` and `uhOscBranch 0 ν` are
identically equal to `-(ν : ℂ)`. -/
theorem uhOscBranch_zero_of_ge_four {ν : ℝ} (hν : 4 ≤ ν) :
    uhComplexPlus 0 ν = -(ν : ℂ) ∧ uhOscBranch 0 ν = -(ν : ℂ) :=
  ⟨(uhComplex_zero_of_ge_four hν).1, (uhComplex_zero_of_ge_four hν).2.1⟩

private lemma uhComplexPlus_atTop_est {B₀ : ℝ} (hB₀ : B₀ ≠ 0) {ν : ℝ}
    (hν : max 4 (3 + 1 / |B₀|) ≤ ν) :
    |(uhComplexPlus B₀ ν).re - (-ν)| ≤ 1 / ν ∧
      abs ((uhComplexPlus B₀ ν).im - |B₀|) ≤ ((15 + 4 * B₀ ^ 2) / |B₀|) * (1 / ν ^ 2) ∧
      uhComplexMinus B₀ ν = star (uhComplexPlus B₀ ν) := by
  have hν4 : 4 ≤ ν := le_trans (le_max_left _ _) hν
  have hν_pos : 0 < ν := by linarith
  have hK_pos := uhK_pos_of_ne_zero_of_large hB₀ (le_trans (le_max_right _ _) hν)
  obtain ⟨hr_lo, hr_lt, hr_err⟩ := uhRealRoot_bounds_and_err B₀ hν
  set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  obtain ⟨hid, _⟩ := uhK_quad_disc_identity B₀ ν
  have hcb_pos : 0 < 4 * c - b ^ 2 := pos_of_mul_pos_left
    (by linarith [hid] : 0 < (4 * c - b ^ 2) * (3 * (r + 2 * ν / 3) ^ 2 + uhDepP B₀ ν) ^ 2)
    (sq_nonneg _)
  have hlt : b ^ 2 < 4 * c := by linarith
  have h2ν : -2 / ν = -2 * (1 / ν) := by ring
  have hre : |(uhComplexPlus B₀ ν).re - (-ν)| ≤ 1 / ν := by
    rw [uhComplexPlus_of_lt hlt]; change |-(2 * ν + r) / 2 - (-ν)| ≤ 1 / ν
    rw [show -(2 * ν + r) / 2 - (-ν) = -r / 2 by ring, abs_le]; constructor <;> linarith
  have hcb_diff : 4 * c - b ^ 2 - 4 * B₀ ^ 2 = 4 * ν * (r - (-1 / ν)) + 3 * r ^ 2 := by
    dsimp [b, c]; field_simp [hν_pos.ne']; ring
  have hr_abs : |r| ≤ 2 / ν := by
    rw [abs_of_neg hr_lt]; linarith [show 2 / ν = 2 * (1 / ν) by ring]
  have hr_sq : r ^ 2 ≤ 4 / ν ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg r) hr_abs 2
    rw [sq_abs] at h1; linarith [show (2 / ν) ^ 2 = 4 / ν ^ 2 by ring]
  have hterm1 : |4 * ν * (r - (-1 / ν))| ≤ (48 + 16 * B₀ ^ 2) * (1 / ν ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * ν)]
    have hm := mul_le_mul_of_nonneg_left hr_err (by positivity : 0 ≤ 4 * ν)
    linarith [show 4 * ν * ((12 + 4 * B₀ ^ 2) * (1 / ν ^ 3)) =
      (48 + 16 * B₀ ^ 2) * (1 / ν ^ 2) by field_simp [hν_pos.ne']; ring]
  have hcb_bound : |4 * c - b ^ 2 - 4 * B₀ ^ 2| ≤ (60 + 16 * B₀ ^ 2) * (1 / ν ^ 2) := by
    rw [hcb_diff]
    have h3r : |3 * r ^ 2| ≤ 12 * (1 / ν ^ 2) := by
      rw [abs_of_nonneg (by positivity)]; linarith [show 4 / ν ^ 2 = 4 * (1 / ν ^ 2) by ring]
    linarith [abs_add_le (4 * ν * (r - (-1 / ν))) (3 * r ^ 2)]
  set S := Real.sqrt (4 * c - b ^ 2)
  have hB₀_abs : 0 < |B₀| := abs_pos.mpr hB₀
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hden_pos : 0 < 2 * (S + 2 * |B₀|) := by positivity
  have him_eq : S / 2 - |B₀| = (4 * c - b ^ 2 - 4 * B₀ ^ 2) / (2 * (S + 2 * |B₀|)) :=
    eq_div_of_mul_eq hden_pos.ne' (by
      rw [show (S / 2 - |B₀|) * (2 * (S + 2 * |B₀|)) = S ^ 2 - 4 * |B₀| ^ 2 by ring,
        Real.sq_sqrt hcb_pos.le, sq_abs])
  have him : abs ((uhComplexPlus B₀ ν).im - |B₀|) ≤ ((15 + 4 * B₀ ^ 2) / |B₀|) * (1 / ν ^ 2) := by
    rw [uhComplexPlus_of_lt hlt]
    change abs (S / 2 - |B₀|) ≤ ((15 + 4 * B₀ ^ 2) / |B₀|) * (1 / ν ^ 2)
    rw [him_eq, abs_div, abs_of_pos hden_pos]
    have hden_ge : 4 * |B₀| ≤ 2 * (S + 2 * |B₀|) := by linarith
    exact (div_le_div₀ (by positivity) hcb_bound (by positivity) hden_ge).trans_eq
      (by field_simp [hB₀_abs.ne']; ring)
  exact ⟨hre, him, uhComplexMinus_eq_star_of_uhK_nonneg hK_pos.le⟩

/-- High-collision asymptotic expansion `uhComplexPlus B₀ ν = -ν + i |B₀| + O(1 / ν)` as `ν → +∞`
for every `B₀ : ℝ`. -/
theorem isBigO_uhComplexPlus_atTop (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhComplexPlus B₀ ν - (-(ν : ℂ) + Complex.I * (|B₀| : ℝ))) =O[atTop]
      (fun ν : ℝ ↦ 1 / ν) := by
  by_cases hB₀ : B₀ = 0
  · subst hB₀; rw [isBigO_iff]
    exact ⟨0, eventually_atTop.mpr ⟨4, fun ν hν ↦ by
      rw [(uhOscBranch_zero_of_ge_four hν).1]; simp⟩⟩
  · rw [isBigO_iff]
    set C := 1 + (15 + 4 * B₀ ^ 2) / |B₀|
    refine ⟨C, eventually_atTop.mpr ⟨max 4 (3 + 1 / |B₀|), fun ν hν ↦ ?_⟩⟩
    have hν4 : 4 ≤ ν := le_trans (le_max_left _ _) hν
    have hν_pos : 0 < ν := by linarith
    obtain ⟨hre, him, _⟩ := uhComplexPlus_atTop_est hB₀ hν
    have h1_le : 1 / ν ^ 2 ≤ 1 / ν := by
      rw [one_div_le_one_div (sq_pos_of_pos hν_pos) hν_pos]; nlinarith
    have him' : abs ((uhComplexPlus B₀ ν).im - |B₀|) ≤ ((15 + 4 * B₀ ^ 2) / |B₀|) * (1 / ν) :=
      him.trans (mul_le_mul_of_nonneg_left h1_le (by positivity))
    set z := uhComplexPlus B₀ ν - (-(ν : ℂ) + Complex.I * (|B₀| : ℝ))
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hν_pos)]
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = |(uhComplexPlus B₀ ν).re - (-ν)| + abs ((uhComplexPlus B₀ ν).im - |B₀|) := by simp [z]
      _ ≤ 1 / ν + ((15 + 4 * B₀ ^ 2) / |B₀|) * (1 / ν) := add_le_add hre him'
      _ = C * (1 / ν) := by dsimp [C]; ring

/-- High-collision asymptotic expansion `uhComplexMinus B₀ ν = -ν - i |B₀| + O(1 / ν)` as `ν → +∞`
for every `B₀ : ℝ`. -/
theorem isBigO_uhComplexMinus_atTop (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhComplexMinus B₀ ν - (-(ν : ℂ) - Complex.I * (|B₀| : ℝ))) =O[atTop]
      (fun ν : ℝ ↦ 1 / ν) := by
  by_cases hB₀ : B₀ = 0
  · subst hB₀; rw [isBigO_iff]
    refine ⟨2, eventually_atTop.mpr ⟨4, fun ν hν ↦ ?_⟩⟩
    obtain ⟨hr_lo, hr_lt, _⟩ := uhRealRoot_bounds_and_err 0 (max_le hν (by simp; linarith))
    have hν_pos : 0 < ν := by linarith
    rw [(uhComplex_zero_of_ge_four hν).2.2, show ((-(ν + uhRealRoot 0 ν) : ℝ) : ℂ) -
        (-(ν : ℂ) - Complex.I * (|(0 : ℝ)| : ℝ)) = ((-uhRealRoot 0 ν : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_neg hr_lt,
      Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hν_pos)]
    linarith [show -2 / ν = -(2 * (1 / ν)) by ring]
  · obtain ⟨C, hC⟩ := isBigO_iff.mp (isBigO_uhComplexPlus_atTop B₀)
    rw [isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (max 4 (3 + 1 / |B₀|))] with ν hνC hν
    rw [(uhComplexPlus_atTop_est hB₀ hν).2.2,
      show star (uhComplexPlus B₀ ν) - (-(ν : ℂ) - Complex.I * (|B₀| : ℝ)) =
        star (uhComplexPlus B₀ ν - (-(ν : ℂ) + Complex.I * (|B₀| : ℝ))) by
          apply Complex.ext <;> simp, norm_star]
    exact hνC

/-- High-collision asymptotic expansion `uhOscBranch B₀ ν = -ν + i B₀ + O(1 / ν)` as `ν → +∞` for
every `B₀ : ℝ`. -/
theorem isBigO_uhOscBranch_atTop (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhOscBranch B₀ ν - (-(ν : ℂ) + Complex.I * (B₀ : ℂ))) =O[atTop]
      (fun ν : ℝ ↦ 1 / ν) := by
  rcases le_or_gt 0 B₀ with hB₀ | hB₀
  · rw [show (fun ν : ℝ ↦ uhOscBranch B₀ ν - (-(ν : ℂ) + Complex.I * (B₀ : ℂ))) =
      fun ν : ℝ ↦ uhComplexPlus B₀ ν - (-(ν : ℂ) + Complex.I * (|B₀| : ℝ)) by
        ext ν; rw [uhOscBranch_of_nonneg hB₀, abs_of_nonneg hB₀]]
    exact isBigO_uhComplexPlus_atTop B₀
  · obtain ⟨C, hC⟩ := isBigO_iff.mp (isBigO_uhComplexPlus_atTop B₀)
    rw [isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [hC] with ν hν
    rw [uhOscBranch_of_neg hB₀,
      show star (uhComplexPlus B₀ ν) - (-(ν : ℂ) + Complex.I * (B₀ : ℂ)) =
        star (uhComplexPlus B₀ ν - (-(ν : ℂ) + Complex.I * (|B₀| : ℝ))) by
          rw [abs_of_neg hB₀]; apply Complex.ext <;> simp, norm_star]
    exact hν

/-- For every fixed `B₀ : ℝ`, the imaginary part of `uhOscBranch B₀ ν` converges to `B₀` as
`ν → +∞`, showing that oscillations persist at arbitrarily high collision frequency whenever
`B₀ ≠ 0`. -/
theorem tendsto_im_uhOscBranch_atTop (B₀ : ℝ) :
    Tendsto (fun ν : ℝ ↦ (uhOscBranch B₀ ν).im) atTop (𝓝 B₀) := by
  have hinv : Tendsto (fun ν : ℝ ↦ 1 / ν) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have him : Tendsto (fun ν : ℝ ↦ (uhOscBranch B₀ ν).im - B₀) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp
      ((isBigO_uhOscBranch_atTop B₀).trans_tendsto hinv)
  simpa using him.add_const B₀

/-- For every fixed `B₀ : ℝ`, the imaginary part of `uhComplexPlus B₀ ν` converges to `|B₀|` as
`ν → +∞`. -/
theorem tendsto_im_uhComplexPlus_atTop (B₀ : ℝ) :
    Tendsto (fun ν : ℝ ↦ (uhComplexPlus B₀ ν).im) atTop (𝓝 |B₀|) := by
  have hinv : Tendsto (fun ν : ℝ ↦ 1 / ν) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have him : Tendsto (fun ν : ℝ ↦ (uhComplexPlus B₀ ν).im - |B₀|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp
      ((isBigO_uhComplexPlus_atTop B₀).trans_tendsto hinv)
  simpa using him.add_const |B₀|

/-- For every fixed `B₀ : ℝ`, the imaginary part of `uhComplexMinus B₀ ν` converges to `-|B₀|` as
`ν → +∞`. -/
theorem tendsto_im_uhComplexMinus_atTop (B₀ : ℝ) :
    Tendsto (fun ν : ℝ ↦ (uhComplexMinus B₀ ν).im) atTop (𝓝 (-|B₀|)) := by
  have hinv : Tendsto (fun ν : ℝ ↦ 1 / ν) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have him : Tendsto (fun ν : ℝ ↦ (uhComplexMinus B₀ ν).im + |B₀|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp
      ((isBigO_uhComplexMinus_atTop B₀).trans_tendsto hinv)
  simpa using him.sub_const |B₀|

end HighCollision

/-! ### 2. Low-Collision Spectral Asymptotics (`ν → 0`) and Damping Rate -/

section LowCollision

private lemma hasDerivAt_zero_of_isBigO_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E}
    (h : (fun ν : ℝ ↦ f ν - (f 0 + ν • f')) =O[𝓝 0] (fun ν : ℝ ↦ ν ^ 2)) :
    HasDerivAt f f' 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hsq : (fun ν : ℝ ↦ ν ^ 2) =o[𝓝 0] (fun ν : ℝ ↦ ν) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hc) hc] with ν hν
    calc ‖ν ^ 2‖ = |ν| * |ν| := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ν), ← sq_abs]; ring
      _ ≤ c * |ν| := mul_le_mul_of_nonneg_right (abs_lt.mpr hν).le (abs_nonneg ν)
      _ = c * ‖ν‖ := by rw [Real.norm_eq_abs]
  exact (h.congr' (Filter.Eventually.of_forall fun ν ↦ by simp [sub_sub])
    EventuallyEq.rfl).trans_isLittleO hsq

/-- First-order low-collision damping rate `(1 / 2) * (2 B₀² + 1) / (B₀² + 1)` of the conjugate
oscillatory modes as `ν → 0`. -/
noncomputable def uhLowCollisionDamping (B₀ : ℝ) : ℝ :=
  (1 / 2) * (2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1)

/-- Definitional expansion of `uhLowCollisionDamping`. -/
theorem uhLowCollisionDamping_def (B₀ : ℝ) :
    uhLowCollisionDamping B₀ = (1 / 2) * (2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1) := by rfl

@[simp, grind =] theorem uhLowCollisionDamping_zero : uhLowCollisionDamping 0 = 1 / 2 := by
  rw [uhLowCollisionDamping_def]; norm_num

@[simp, grind =] theorem uhLowCollisionDamping_neg (B₀ : ℝ) :
    uhLowCollisionDamping (-B₀) = uhLowCollisionDamping B₀ := by
  rw [uhLowCollisionDamping_def, uhLowCollisionDamping_def]; ring

/-- Decomposition `uhLowCollisionDamping B₀ = 1 - 1 / (2 * (B₀² + 1))`. -/
theorem uhLowCollisionDamping_eq_one_sub (B₀ : ℝ) :
    uhLowCollisionDamping B₀ = 1 - 1 / (2 * (B₀ ^ 2 + 1)) := by
  rw [uhLowCollisionDamping_def]; field_simp [show B₀ ^ 2 + 1 ≠ 0 by positivity]; ring

/-- For every `B₀ : ℝ`, `uhLowCollisionDamping B₀` lies in `[1 / 2, 1)`. -/
theorem uhLowCollisionDamping_mem_Ico (B₀ : ℝ) :
    1 / 2 ≤ uhLowCollisionDamping B₀ ∧ uhLowCollisionDamping B₀ < 1 := by
  rw [uhLowCollisionDamping_eq_one_sub]
  have hinv_le : 1 / (2 * (B₀ ^ 2 + 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg B₀])
  have hinv_pos : 0 < 1 / (2 * (B₀ ^ 2 + 1)) := one_div_pos.mpr (by positivity)
  exact ⟨by linarith, by linarith⟩

/-- The low-collision damping rate increases monotonically with `|B₀|`. -/
theorem uhLowCollisionDamping_le_iff_abs_le (B₁ B₂ : ℝ) :
    uhLowCollisionDamping B₁ ≤ uhLowCollisionDamping B₂ ↔ |B₁| ≤ |B₂| := by
  rw [uhLowCollisionDamping_eq_one_sub, uhLowCollisionDamping_eq_one_sub]
  have h1 : 0 < 2 * (B₁ ^ 2 + 1) := by positivity
  have h2 : 0 < 2 * (B₂ ^ 2 + 1) := by positivity
  have hsub : (1 - 1 / (2 * (B₁ ^ 2 + 1)) ≤ 1 - 1 / (2 * (B₂ ^ 2 + 1))) ↔
      1 / (2 * (B₂ ^ 2 + 1)) ≤ 1 / (2 * (B₁ ^ 2 + 1)) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hsub, one_div_le_one_div h2 h1,
    show (2 * (B₁ ^ 2 + 1) ≤ 2 * (B₂ ^ 2 + 1)) ↔ B₁ ^ 2 ≤ B₂ ^ 2 from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ← sq_abs B₁, ← sq_abs B₂, sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)]

/-- As `B₀ → +∞`, the low-collision damping rate `uhLowCollisionDamping B₀` tends to `1`. -/
theorem tendsto_uhLowCollisionDamping_atTop :
    Tendsto uhLowCollisionDamping atTop (𝓝 1) := by
  rw [show uhLowCollisionDamping = fun B₀ : ℝ ↦ 1 - (2 * (B₀ ^ 2 + 1))⁻¹ by
    ext B₀; rw [uhLowCollisionDamping_eq_one_sub, one_div]]
  have hsq : Tendsto (fun B₀ : ℝ ↦ 2 * (B₀ ^ 2 + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hsq.inv_tendsto_atTop

/-- As `B₀ → -∞`, the low-collision damping rate `uhLowCollisionDamping B₀` tends to `1`. -/
theorem tendsto_uhLowCollisionDamping_atBot :
    Tendsto uhLowCollisionDamping atBot (𝓝 1) := by
  rw [show uhLowCollisionDamping = fun B₀ : ℝ ↦ uhLowCollisionDamping (-B₀) by ext B₀; simp]
  exact tendsto_uhLowCollisionDamping_atTop.comp tendsto_neg_atBot_atTop

/-- Unconditional global bound `|uhRealRoot B₀ ν| ≤ |ν|` for all `B₀, ν : ℝ`. -/
theorem abs_uhRealRoot_le_abs (B₀ ν : ℝ) : |uhRealRoot B₀ ν| ≤ |ν| := by
  set r := uhRealRoot B₀ ν; set D := (r + ν) ^ 2 + 1 + B₀ ^ 2
  have hD_ge : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (r + ν), sq_nonneg B₀]
  have hD_pos : 0 < D := by linarith
  have hr_eq : r = -ν / D := eq_div_of_mul_eq hD_pos.ne' (uhRealRoot_eq_neg_div_add_err B₀ ν)
  rw [hr_eq, abs_div, abs_neg, abs_of_pos hD_pos]
  exact div_le_self (abs_nonneg ν) hD_ge

@[simp, grind =] theorem uhRealRoot_zero_right (B₀ : ℝ) : uhRealRoot B₀ 0 = 0 := by
  simpa using abs_uhRealRoot_le_abs B₀ 0

private lemma uhRealRoot_sub_linear_bound (B₀ ν : ℝ) :
    |uhRealRoot B₀ ν - (-(1 / (B₀ ^ 2 + 1)) * ν)| ≤ 4 * |ν| ^ 3 := by
  set r := uhRealRoot B₀ ν; set D := (r + ν) ^ 2 + 1 + B₀ ^ 2
  have hD_ge : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (r + ν), sq_nonneg B₀]
  have hD_pos : 0 < D := by linarith
  have hB_ge : 1 ≤ B₀ ^ 2 + 1 := by nlinarith [sq_nonneg B₀]
  have hB_pos : 0 < B₀ ^ 2 + 1 := by linarith
  have hdiff : r - (-(1 / (B₀ ^ 2 + 1)) * ν) = ν * (r + ν) ^ 2 / ((B₀ ^ 2 + 1) * D) := by
    refine eq_div_of_mul_eq (mul_pos hB_pos hD_pos).ne' ?_
    have h1 : (r - (-(1 / (B₀ ^ 2 + 1)) * ν)) * ((B₀ ^ 2 + 1) * D) =
        (B₀ ^ 2 + 1) * (r * D) + ν * D := by field_simp [hB_pos.ne']; ring
    rw [h1, uhRealRoot_eq_neg_div_add_err B₀ ν]; dsimp [D]; ring
  have hrν_abs : |r + ν| ≤ 2 * |ν| :=
    (abs_add_le r ν).trans (by linarith [abs_uhRealRoot_le_abs B₀ ν])
  have hrν_sq : (r + ν) ^ 2 ≤ 4 * |ν| ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hrν_abs 2
    rw [sq_abs] at h1; linarith [show (2 * |ν|) ^ 2 = 4 * |ν| ^ 2 by ring]
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (r + ν)),
    abs_of_pos (mul_pos hB_pos hD_pos)]
  exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hB_ge hD_ge)).trans
    ((mul_le_mul_of_nonneg_left hrν_sq (abs_nonneg ν)).trans_eq (by ring))

/-- Low-collision asymptotic expansion `uhRealRoot B₀ ν = -(1 / (B₀² + 1)) * ν + O(ν²)` as
`ν → 0`. -/
theorem isBigO_uhRealRoot_nhds_zero (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhRealRoot B₀ ν - (-(1 / (B₀ ^ 2 + 1)) * ν)) =O[𝓝 0]
      (fun ν : ℝ ↦ ν ^ 2) := by
  rw [isBigO_iff]; refine ⟨4, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with ν hν
  have h3_le_2 : |ν| ^ 3 ≤ ν ^ 2 := by
    calc |ν| ^ 3 = |ν| * |ν| ^ 2 := by ring
      _ ≤ 1 * |ν| ^ 2 := mul_le_mul_of_nonneg_right (abs_le.mpr hν) (sq_nonneg _)
      _ = ν ^ 2 := by rw [one_mul, sq_abs]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ν)]
  linarith [uhRealRoot_sub_linear_bound B₀ ν]

/-- Exact derivative `(d/dν) (uhRealRoot B₀ ν)|_{ν=0} = -(1 / (B₀² + 1))`. -/
theorem hasDerivAt_uhRealRoot_zero (B₀ : ℝ) :
    HasDerivAt (uhRealRoot B₀) (-(1 / (B₀ ^ 2 + 1))) 0 :=
  hasDerivAt_zero_of_isBigO_sq ((isBigO_uhRealRoot_nhds_zero B₀).congr'
    (Filter.Eventually.of_forall fun ν ↦ by simp [smul_eq_mul, mul_comm]) EventuallyEq.rfl)

private lemma uhK_pos_of_abs_le_half (B₀ : ℝ) {ν : ℝ} (hν : |ν| ≤ 1 / 2) :
    0 < uhK B₀ ν := by
  have hsq : ν ^ 2 ≤ 1 / 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg ν) hν 2; rw [sq_abs] at h1; linarith
  rw [uhK_def]
  have hc2 : 0 ≤ ν ^ 4 - 5 * ν ^ 2 + 3 := by nlinarith [sq_nonneg ν, sq_nonneg (ν ^ 2)]
  nlinarith [mul_nonneg hc2 (sq_nonneg B₀),
    mul_nonneg (by positivity : 0 ≤ 2 * ν ^ 2 + 3) (show 0 ≤ B₀ ^ 4 by positivity),
    show 0 ≤ B₀ ^ 6 by positivity]

private lemma uhComplex_nhds_zero_est (B₀ : ℝ) {ν : ℝ} (hν : |ν| ≤ 1 / 2) :
    let r := uhRealRoot B₀ ν; let b := 2 * ν + r; let c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
    b ^ 2 < 4 * c ∧ |-b / 2 - (-(uhLowCollisionDamping B₀) * ν)| ≤ ν ^ 2 ∧
      |Real.sqrt (4 * c - b ^ 2) / 2 - Real.sqrt (B₀ ^ 2 + 1)| ≤ (7 / 4) * ν ^ 2 := by
  dsimp only; set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  obtain ⟨hid, _⟩ := uhK_quad_disc_identity B₀ ν
  have hcb_pos : 0 < 4 * c - b ^ 2 := pos_of_mul_pos_left
    (by linarith [hid, uhK_pos_of_abs_le_half B₀ hν] :
      0 < (4 * c - b ^ 2) * (3 * (r + 2 * ν / 3) ^ 2 + uhDepP B₀ ν) ^ 2) (sq_nonneg _)
  have hre_id : -b / 2 - (-(uhLowCollisionDamping B₀) * ν) =
      -(1 / 2) * (r - (-(1 / (B₀ ^ 2 + 1)) * ν)) := by
    dsimp [b]; rw [uhLowCollisionDamping_def]
    field_simp [show B₀ ^ 2 + 1 ≠ 0 by positivity]; ring
  have h3_le : |ν| ^ 3 ≤ (1 / 2) * ν ^ 2 := by
    calc |ν| ^ 3 = |ν| * |ν| ^ 2 := by ring
      _ ≤ (1 / 2) * |ν| ^ 2 := mul_le_mul_of_nonneg_right hν (sq_nonneg _)
      _ = (1 / 2) * ν ^ 2 := by rw [sq_abs]
  have hre_est : |-b / 2 - (-(uhLowCollisionDamping B₀) * ν)| ≤ ν ^ 2 := by
    rw [hre_id, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [uhRealRoot_sub_linear_bound B₀ ν]
  have hr_le : |r| ≤ |ν| := abs_uhRealRoot_le_abs B₀ ν
  have hr_sq : r ^ 2 ≤ ν ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg r) hr_le 2; rwa [sq_abs, sq_abs] at h1
  have hrν : |4 * r * ν + 3 * r ^ 2| ≤ 7 * ν ^ 2 := by
    have h1 : |4 * r * ν| ≤ 4 * ν ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [mul_le_mul_of_nonneg_right hr_le (abs_nonneg ν),
        show |ν| * |ν| = ν ^ 2 by rw [← sq, sq_abs]]
    have h2 : |3 * r ^ 2| ≤ 3 * ν ^ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
    linarith [abs_add_le (4 * r * ν) (3 * r ^ 2)]
  set S := Real.sqrt (4 * c - b ^ 2); set S₀ := Real.sqrt (B₀ ^ 2 + 1)
  have hS₀_ge : 1 ≤ S₀ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg B₀])
  have hden_ge : 1 ≤ S / 2 + S₀ := by linarith [Real.sqrt_nonneg (4 * c - b ^ 2)]
  have hden_pos : 0 < S / 2 + S₀ := by linarith
  have him_id : S / 2 - S₀ = ((4 * r * ν + 3 * r ^ 2) / 4) / (S / 2 + S₀) :=
    eq_div_of_mul_eq hden_pos.ne' (by
      rw [show (S / 2 - S₀) * (S / 2 + S₀) = S ^ 2 / 4 - S₀ ^ 2 by ring,
        Real.sq_sqrt hcb_pos.le, Real.sq_sqrt (by positivity)]; dsimp [b, c]; ring)
  have him_est : |S / 2 - S₀| ≤ (7 / 4) * ν ^ 2 := by
    rw [him_id, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden_pos]
    exact (div_le_self (by positivity) hden_ge).trans
      ((div_le_div_of_nonneg_right hrν (by norm_num)).trans_eq (by ring))
  exact ⟨by linarith, hre_est, him_est⟩

@[simp, grind =] theorem uhComplexPlus_zero_right (B₀ : ℝ) :
    uhComplexPlus B₀ 0 = Complex.I * Real.sqrt (B₀ ^ 2 + 1) := by
  obtain ⟨hlt, _, _⟩ := uhComplex_nhds_zero_est B₀ (by norm_num : |(0 : ℝ)| ≤ 1 / 2)
  rw [uhComplexPlus_of_lt hlt, uhRealRoot_zero_right]
  apply Complex.ext
  · simp
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [show 4 * (1 + B₀ ^ 2 + (0 : ℝ) ^ 2 + 0 * (2 * 0 + 0)) - (2 * 0 + 0) ^ 2 =
      4 * (B₀ ^ 2 + 1) by ring, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring

@[simp, grind =] theorem uhComplexMinus_zero_right (B₀ : ℝ) :
    uhComplexMinus B₀ 0 = -Complex.I * Real.sqrt (B₀ ^ 2 + 1) := by
  rw [uhComplexMinus_eq_star_of_uhK_nonneg (by rw [uhK_zero_right]; positivity),
    uhComplexPlus_zero_right]
  apply Complex.ext <;> simp

/-- Low-collision asymptotic expansion
`uhComplexPlus B₀ ν = i √(B₀² + 1) - (1 / 2) * ((2 B₀² + 1) / (B₀² + 1)) * ν + O(ν²)`
as `ν → 0`. -/
theorem isBigO_uhComplexPlus_nhds_zero (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhComplexPlus B₀ ν -
      (Complex.I * Real.sqrt (B₀ ^ 2 + 1) -
        (1 / 2 : ℂ) * (((2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1) : ℝ) : ℂ) * (ν : ℂ))) =O[𝓝 0]
      (fun ν : ℝ ↦ ν ^ 2) := by
  rw [isBigO_iff]; refine ⟨11 / 4, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with ν hν
  have habs : |ν| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hν.1], hν.2⟩
  obtain ⟨hlt, hre, him⟩ := uhComplex_nhds_zero_est B₀ habs
  rw [uhComplexPlus_of_lt hlt]
  set r := uhRealRoot B₀ ν; set b := 2 * ν + r; set c := 1 + B₀ ^ 2 + ν ^ 2 + r * b
  set z : ℂ := ⟨-b / 2, Real.sqrt (4 * c - b ^ 2) / 2⟩ -
    (Complex.I * Real.sqrt (B₀ ^ 2 + 1) -
      (1 / 2 : ℂ) * (((2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1) : ℝ) : ℂ) * (ν : ℂ))
  have hz_re : z.re = -b / 2 - (-(uhLowCollisionDamping B₀) * ν) := by
    simp only [z, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, uhLowCollisionDamping_def]
    ring
  have hz_im : z.im = Real.sqrt (4 * c - b ^ 2) / 2 - Real.sqrt (B₀ ^ 2 + 1) := by
    simp only [z, Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ν)]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [hz_re, hz_im]; linarith)

/-- Low-collision asymptotic expansion
`uhComplexMinus B₀ ν = -i √(B₀² + 1) - (1 / 2) * ((2 B₀² + 1) / (B₀² + 1)) * ν + O(ν²)`
as `ν → 0`. -/
theorem isBigO_uhComplexMinus_nhds_zero (B₀ : ℝ) :
    (fun ν : ℝ ↦ uhComplexMinus B₀ ν -
      (-Complex.I * Real.sqrt (B₀ ^ 2 + 1) -
        (1 / 2 : ℂ) * (((2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1) : ℝ) : ℂ) * (ν : ℂ))) =O[𝓝 0]
      (fun ν : ℝ ↦ ν ^ 2) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (isBigO_uhComplexPlus_nhds_zero B₀)
  rw [isBigO_iff]; refine ⟨C, ?_⟩
  filter_upwards [hC, Icc_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with ν hνC hν
  have habs : |ν| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hν.1], hν.2⟩
  rw [uhComplexMinus_eq_star_of_uhK_nonneg (uhK_pos_of_abs_le_half B₀ habs).le,
    show star (uhComplexPlus B₀ ν) - (-Complex.I * Real.sqrt (B₀ ^ 2 + 1) -
        (1 / 2 : ℂ) * (((2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1) : ℝ) : ℂ) * (ν : ℂ)) =
      star (uhComplexPlus B₀ ν - (Complex.I * Real.sqrt (B₀ ^ 2 + 1) -
        (1 / 2 : ℂ) * (((2 * B₀ ^ 2 + 1) / (B₀ ^ 2 + 1) : ℝ) : ℂ) * (ν : ℂ))) by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re,
          Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring, norm_star]
  exact hνC

/-- Exact derivative `(d/dν) (uhComplexPlus B₀ ν)|_{ν=0} = -(uhLowCollisionDamping B₀ : ℂ)`,
confirming zero first-order frequency shift and first-order exponential damping rate
`uhLowCollisionDamping B₀`. -/
theorem hasDerivAt_uhComplexPlus_zero (B₀ : ℝ) :
    HasDerivAt (uhComplexPlus B₀) (-(uhLowCollisionDamping B₀ : ℂ)) 0 :=
  hasDerivAt_zero_of_isBigO_sq ((isBigO_uhComplexPlus_nhds_zero B₀).congr'
    (Filter.Eventually.of_forall fun ν ↦ by
      dsimp only; rw [uhComplexPlus_zero_right, Complex.real_smul, uhLowCollisionDamping_def]
      push_cast; ring) EventuallyEq.rfl)

/-- Exact derivative `(d/dν) (uhComplexMinus B₀ ν)|_{ν=0} = -(uhLowCollisionDamping B₀ : ℂ)`. -/
theorem hasDerivAt_uhComplexMinus_zero (B₀ : ℝ) :
    HasDerivAt (uhComplexMinus B₀) (-(uhLowCollisionDamping B₀ : ℂ)) 0 :=
  hasDerivAt_zero_of_isBigO_sq ((isBigO_uhComplexMinus_nhds_zero B₀).congr'
    (Filter.Eventually.of_forall fun ν ↦ by
      dsimp only; rw [uhComplexMinus_zero_right, Complex.real_smul, uhLowCollisionDamping_def]
      push_cast; ring) EventuallyEq.rfl)

end LowCollision

end Papers.arxiv_2111_07826
