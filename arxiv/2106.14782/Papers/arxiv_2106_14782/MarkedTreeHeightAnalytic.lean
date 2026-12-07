module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14782.MarkedTreeHeightSeries

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Continuation and Sectorial Euler–Maclaurin Limit for Marked Tree Height

Complex $\Delta$-domain continuation of the divided height-tail generating series
$\frac{1}{z}\sum_{h \ge 1} q_h(z)$ (`main.tex:888`), exact Taylor-coefficient identification with
`markedTotalHeight (N + 1) - markedTreeCount (N + 1)` at $z = 0$, and the sectorial Euler–Maclaurin
limit for $\tau \sum_{k \ge 1} \frac{1}{e^{k\tau} - 1} + \log(1 - e^{-\tau})$ (`main.tex:899`) from
Section 5 (*The height*, lines 885–905) of Helmut Prodinger, *"Weighted unary-binary trees,
Hex-trees, marked ordered trees, and related structures"* (`arXiv:2106.14782v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_14782.heightRatio`,
  `Papers.arxiv_2106_14782.norm_heightRatio_lt_one_on_delta`.
* `Papers.arxiv_2106_14782.analyticHeightTailTerm`,
  `Papers.arxiv_2106_14782.analyticHeightTailSum`,
  `Papers.arxiv_2106_14782.summable_analyticHeightTailTerm`,
  `Papers.arxiv_2106_14782.differentiableOn_analyticHeightTailSum`,
  `Papers.arxiv_2106_14782.iteratedDeriv_analyticHeightTailSum_div_factorial`.
* `Papers.arxiv_2106_14782.heightEulerConst`,
  `Papers.arxiv_2106_14782.tendsto_sector_eulerMaclaurin`.

## Source correspondence

Section 5 (*The height*, lines 885–905) of `main.tex`:
* Divided height-tail sum $\frac{1}{z}\sum_{h \ge 1} q_h(z)$ (`analyticHeightTailSum`,
  `iteratedDeriv_analyticHeightTailSum_div_factorial`).
* Lambert-series logarithmic asymptotics (`heightEulerConst`, `tendsto_sector_eulerMaclaurin`).

## Formalization Notes

None in the complex continuation and general Euler–Maclaurin limit proved here; see
`Papers.arxiv_2106_14782.MarkedTreeHeight` for the $\lambda'(1) = 2 / 3$ derivative factor in
lines 892–916.
-/

public section

namespace Papers.arxiv_2106_14782

open Asymptotics Combinatorics.Analytic Filter Finset MeasureTheory PowerSeries Set
open scoped Topology Real Interval Asymptotics

/-! ### Global $\Delta$-domain bounds and holomorphicity of the height tail series -/

/-- Rational base $\lambda(v) = \frac{v(v + 2)}{1 + 2v}$ governing the geometric powers in $q_h(z)$
(`main.tex:883`). -/
noncomputable def heightRatio (v : ℂ) : ℂ :=
  v * (v + 2) / (1 + 2 * v)

/-- Definitional expansion of `heightRatio`. -/
theorem heightRatio_def (v : ℂ) :
    heightRatio v = v * (v + 2) / (1 + 2 * v) := by rfl

/-- Across the entire $\Delta$-domain for `a = 1`, `1 + 2 * analyticUBParam 1 z ≠ 0` and
`‖heightRatio (analyticUBParam 1 z)‖ < 1`. -/
theorem norm_heightRatio_lt_one_on_delta {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) :
    1 + 2 * analyticUBParam 1 z ≠ 0 ∧ ‖heightRatio (analyticUBParam 1 z)‖ < 1 := by
  have hz_rad : ‖z / (ubRadius 1 : ℂ)‖ < ubDeltaOuter 1 := hz.1
  have hrad_val : ubRadius 1 = 1 / 5 := by rw [ubRadius_def]; norm_num
  have hout_val : ubDeltaOuter 1 = 11 / 10 := by rw [ubDeltaOuter_def]; norm_num
  have hz_norm : ‖z‖ < 11 / 50 := by
    rw [norm_div, hrad_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hout_val, div_lt_iff₀ (by norm_num)] at hz_rad
    linarith
  have h1z_ge : (39 / 50 : ℝ) < ‖1 - z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at htri; linarith
  have h15z_le : ‖1 - 5 * z‖ < 21 / 10 := by
    have htri := norm_sub_le (1 : ℂ) (5 * z)
    rw [norm_one, norm_mul, Complex.norm_ofNat] at htri; linarith
  set p := (1 - z) ^ (1 / 2 : ℂ)
  set q := (1 - 5 * z) ^ (1 / 2 : ℂ)
  have hp_slit : 1 - z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
  have hq_slit : 1 - 5 * z ∈ Complex.slitPlane := by
    have h15 : 1 - 5 * z = 1 - z / (ubRadius 1 : ℂ) := by
      rw [hrad_val]; push_cast; field_simp
    rw [h15]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos 1).le hz
  have hp_sq : ‖p‖ ^ 2 = ‖1 - z‖ := by
    have h1 : p ^ 2 = 1 - z := by
      dsimp [p]
      have him : (Complex.log (1 - z) * (1 / 2 : ℂ)).im = (1 - z).arg / 2 := by
        have hl : Complex.log (1 - z) =
            (Real.log ‖1 - z‖ : ℂ) + ((1 - z).arg : ℂ) * Complex.I := by
          rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
        rw [hl]
        have hrw : ((Real.log ‖1 - z‖ : ℂ) + ((1 - z).arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
            ((Real.log ‖1 - z‖ / 2 : ℝ) : ℂ) + (((1 - z).arg / 2 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrw]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re]
        ring
      rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
      · norm_num
      · rw [him]; linarith [Complex.neg_pi_lt_arg (1 - z), Real.pi_pos]
      · rw [him]; linarith [Complex.arg_le_pi (1 - z), Real.pi_pos]
    rw [← norm_pow, h1]
  have hq_sq : ‖q‖ ^ 2 = ‖1 - 5 * z‖ := by
    have hpos : 0 < ‖1 - 5 * z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq_slit)
    have hnorm : ‖q‖ = ‖1 - 5 * z‖ ^ (1 / 2 : ℝ) := by
      dsimp [q]
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hq_slit),
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp, Complex.mul_re, Complex.log_re, Complex.ofReal_re,
        Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_def_of_pos hpos]
    rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have h3p_gt_q : ‖q‖ ^ 2 < 3 * ‖p‖ ^ 2 := by linarith
  set v := analyticUBParam 1 z
  have hv_lt1 : ‖v‖ < 1 := norm_analyticUBParam_lt_one 1 hz
  have hv_eq : v = (p - q) / (p + q) := by
    dsimp [v, p, q]; rw [analyticUBParam_def]; push_cast; ring_nf
  have hpq_ne : p + q ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by rw [hv_eq, h0, div_zero]
    have hquad := analyticUBParam_quad_eq 1 hz
    rw [show analyticUBParam 1 z = v from rfl, hv0] at hquad
    have hz0 : z = 0 := by simpa using hquad
    subst hz0
    have hp1 : p = 1 := by dsimp [p]; simp
    have hq1 : q = 1 := by dsimp [q]; simp
    rw [hp1, hq1] at h0; norm_num at h0
  have hquad_pos : 0 < 1 + ‖v‖ ^ 2 + 4 * v.re := by
    have hpq_pos : 0 < ‖p + q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpq_ne)
    have hpar : (1 + ‖v‖ ^ 2 + 4 * v.re) * ‖p + q‖ ^ 2 = 2 * (3 * ‖p‖ ^ 2 - ‖q‖ ^ 2) := by
      have hv_re : v.re = (‖p‖ ^ 2 - ‖q‖ ^ 2) / ‖p + q‖ ^ 2 := by
        rw [hv_eq, Complex.div_re, ← Complex.sq_norm]
        field_simp [hpq_pos.ne']
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
          Complex.sub_im, Complex.add_im]
        ring
      have hv_n2 : ‖v‖ ^ 2 = ‖p - q‖ ^ 2 / ‖p + q‖ ^ 2 := by
        rw [hv_eq, norm_div, div_pow]
      have hsum_pq : ‖p + q‖ ^ 2 + ‖p - q‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
          Complex.add_im, Complex.sub_im]
        ring
      rw [hv_re, hv_n2]; field_simp [hpq_pos.ne']; linarith [hsum_pq]
    nlinarith
  have hdiff_sq : ‖1 + 2 * v‖ ^ 2 - ‖v * (v + 2)‖ ^ 2 =
      (1 - ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2 + 4 * v.re) := by
    rw [norm_mul, mul_pow, two_mul, show (2 : ℂ) = 1 + 1 by norm_num]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have h1v_sq_lt : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  have hdiff_pos : 0 < ‖1 + 2 * v‖ ^ 2 - ‖v * (v + 2)‖ ^ 2 :=
    hdiff_sq ▸ mul_pos (by linarith) hquad_pos
  have hden_pos : 0 < ‖1 + 2 * v‖ := by
    by_contra hle; push Not at hle
    have h0 : ‖1 + 2 * v‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hdiff_pos; nlinarith [sq_nonneg ‖v * (v + 2)‖]
  have hlt_norm : ‖v * (v + 2)‖ < ‖1 + 2 * v‖ := by
    nlinarith [norm_nonneg (v * (v + 2)), hden_pos, hdiff_pos]
  exact ⟨norm_pos_iff.mp hden_pos, by
    rw [heightRatio_def, norm_div, div_lt_one hden_pos]; exact hlt_norm⟩

/-- `m`-th divided height-tail term $\frac{(1 - v^2) v \lambda(v)^m}{1 - v^2 \lambda(v)^m}$
(`main.tex:883`, divided by `z`). -/
noncomputable def analyticHeightTailTerm (m : ℕ) (z : ℂ) : ℂ :=
  (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
    heightRatio (analyticUBParam 1 z) ^ m /
    (1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m)

/-- Definitional expansion of `analyticHeightTailTerm`. -/
theorem analyticHeightTailTerm_def (m : ℕ) (z : ℂ) :
    analyticHeightTailTerm m z =
      (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
        heightRatio (analyticUBParam 1 z) ^ m /
        (1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m) := by rfl

/-- Complex continuation of $\frac{1}{z}\sum_{h \ge 1} q_h(z)$ across the $\Delta$-domain
(`main.tex:888`). -/
noncomputable def analyticHeightTailSum (z : ℂ) : ℂ :=
  ∑' m : ℕ, analyticHeightTailTerm m z

/-- Definitional expansion of `analyticHeightTailSum`. -/
theorem analyticHeightTailSum_def (z : ℂ) :
    analyticHeightTailSum z = ∑' m : ℕ, analyticHeightTailTerm m z := by rfl

private lemma differentiableOn_heightRatio :
    DifferentiableOn ℂ (fun z : ℂ ↦ heightRatio (analyticUBParam 1 z))
      (rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) := by
  have hv := differentiableOn_analyticUBParam 1
  refine ((hv.mul (hv.add (differentiableOn_const 2))).div
    ((differentiableOn_const 1).add (hv.const_mul 2))
    fun z hz ↦ (norm_heightRatio_lt_one_on_delta hz).1).congr fun z _ ↦ ?_
  rw [heightRatio_def]; simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply]

private lemma differentiableOn_heightShiftSum (k_pow : ℕ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' m : ℕ, heightRatio (analyticUBParam 1 z) ^ m /
        (1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ (m + k_pow)))
      (rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos 1).le
    ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
  have hv := differentiableOn_analyticUBParam 1
  have hlam := differentiableOn_heightRatio
  intro z₀ hz₀
  set r := (max ‖analyticUBParam 1 z₀‖ ‖heightRatio (analyticUBParam 1 z₀)‖ + 1) / 2
  have hmax_lt : max ‖analyticUBParam 1 z₀‖ ‖heightRatio (analyticUBParam 1 z₀)‖ < 1 :=
    max_lt (norm_analyticUBParam_lt_one 1 hz₀) (norm_heightRatio_lt_one_on_delta hz₀).2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hev_U : ∀ᶠ z in 𝓝 z₀, z ∈ D ∧
      ‖analyticUBParam 1 z‖ < r ∧ ‖heightRatio (analyticUBParam 1 z)‖ < r := by
    have hv_at := (hv.differentiableAt (hopen.mem_nhds hz₀)).continuousAt.norm
    have hl_at := (hlam.differentiableAt (hopen.mem_nhds hz₀)).continuousAt.norm
    have hv_lt_r : ‖analyticUBParam 1 z₀‖ < r := by
      dsimp [r]; linarith [le_max_left ‖analyticUBParam 1 z₀‖ ‖heightRatio (analyticUBParam 1 z₀)‖]
    have hl_lt_r : ‖heightRatio (analyticUBParam 1 z₀)‖ < r := by
      dsimp [r]
      linarith [le_max_right ‖analyticUBParam 1 z₀‖ ‖heightRatio (analyticUBParam 1 z₀)‖]
    exact Filter.inter_mem (hopen.mem_nhds hz₀)
      (Filter.inter_mem (hv_at.eventually (gt_mem_nhds hv_lt_r))
        (hl_at.eventually (gt_mem_nhds hl_lt_r)))
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.eventually_nhds_iff.mp hev_U
  have hsub_D : Metric.ball z₀ δ ⊆ D := fun z hz ↦
    (hball_sub (Metric.mem_ball.mp hz)).1
  have hmaj : Summable fun m : ℕ ↦ r ^ m / (1 - r ^ 2) :=
    (summable_geometric_of_lt_one hr0 hr1).div_const (1 - r ^ 2)
  have hball : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∑' m : ℕ, heightRatio (analyticUBParam 1 z) ^ m /
        (1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ (m + k_pow)))
      (Metric.ball z₀ δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj (fun m ↦ ?_)
      Metric.isOpen_ball (fun m z hz ↦ ?_)
    · refine ((hlam.mono hsub_D).pow m).div
        ((differentiableOn_const 1).sub (((hv.mono hsub_D).pow 2).mul
          ((hlam.mono hsub_D).pow (m + k_pow)))) fun z hz h0 ↦ ?_
      obtain ⟨_, hv_r, hl_r⟩ := hball_sub (Metric.mem_ball.mp hz)
      have hprod_lt : ‖analyticUBParam 1 z ^ 2 *
          heightRatio (analyticUBParam 1 z) ^ (m + k_pow)‖ < 1 := by
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖analyticUBParam 1 z‖ ^ 2 * ‖heightRatio (analyticUBParam 1 z)‖ ^ (m + k_pow)
          _ ≤ r ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv_r.le 2)
              (pow_le_one₀ (norm_nonneg _) (hl_r.le.trans hr1.le)) (by positivity) (by positivity)
          _ < 1 := by linarith
      have heq1 : analyticUBParam 1 z ^ 2 *
          heightRatio (analyticUBParam 1 z) ^ (m + k_pow) = 1 := (sub_eq_zero.mp h0).symm
      rw [heq1, norm_one] at hprod_lt
      exact lt_irrefl 1 hprod_lt
    · obtain ⟨_, hv_r, hl_r⟩ := hball_sub (Metric.mem_ball.mp hz)
      have hnum : ‖heightRatio (analyticUBParam 1 z) ^ m‖ ≤ r ^ m := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hl_r.le m
      have hden : 1 - r ^ 2 ≤
          ‖1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ (m + k_pow)‖ := by
        have htri := norm_sub_norm_le (1 : ℂ)
          (analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ (m + k_pow))
        have hprod : ‖analyticUBParam 1 z ^ 2 *
            heightRatio (analyticUBParam 1 z) ^ (m + k_pow)‖ ≤ r ^ 2 := by
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖analyticUBParam 1 z‖ ^ 2 * ‖heightRatio (analyticUBParam 1 z)‖ ^ (m + k_pow)
            _ ≤ r ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv_r.le 2)
                (pow_le_one₀ (norm_nonneg _) (hl_r.le.trans hr1.le)) (by positivity) (by positivity)
            _ = r ^ 2 := mul_one _
        rw [norm_one] at htri; linarith
      rw [norm_div]
      exact div_le_div₀ (pow_nonneg hr0 m) hnum (by linarith) hden
  exact (hball.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).differentiableWithinAt

/-- Holomorphicity of `analyticHeightTailSum` across the full $\Delta$-domain. -/
theorem differentiableOn_analyticHeightTailSum :
    DifferentiableOn ℂ analyticHeightTailSum
      (rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) := by
  have hv := differentiableOn_analyticUBParam 1
  have hcomp := differentiableOn_heightShiftSum 0
  refine ((((differentiableOn_const 1).sub (hv.pow 2)).mul hv).mul hcomp).congr fun z _ ↦ ?_
  rw [analyticHeightTailSum_def]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, add_zero, ← tsum_mul_left]
  exact tsum_congr fun m ↦ by rw [analyticHeightTailTerm_def, mul_div_assoc]

/-! ### Taylor-coefficient bridge at $z = 0$ -/

/-- Summability of `analyticHeightTailTerm · z` across the $\Delta$-domain. -/
theorem summable_analyticHeightTailTerm {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) :
    Summable fun m : ℕ ↦ analyticHeightTailTerm m z := by
  set v := analyticUBParam 1 z
  set lam := heightRatio v
  have hv_lt : ‖v‖ < 1 := norm_analyticUBParam_lt_one 1 hz
  have hlam_lt : ‖lam‖ < 1 := (norm_heightRatio_lt_one_on_delta hz).2
  have hv2_lt : ‖v‖ ^ 2 < 1 := by nlinarith [norm_nonneg v]
  have hmaj : Summable fun m : ℕ ↦
      ‖(1 - v ^ 2) * v‖ * ‖lam‖ ^ m / (1 - ‖v‖ ^ 2) :=
    ((summable_geometric_of_lt_one (norm_nonneg lam) hlam_lt).mul_left _).div_const _
  refine .of_norm_bounded hmaj fun m ↦ ?_
  rw [analyticHeightTailTerm_def, norm_div, norm_mul, norm_pow]
  have hden : 1 - ‖v‖ ^ 2 ≤ ‖1 - v ^ 2 * lam ^ m‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (v ^ 2 * lam ^ m)
    have hle : ‖v ^ 2 * lam ^ m‖ ≤ ‖v‖ ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hlam_lt.le)
    rw [norm_one] at htri; linarith
  exact div_le_div₀ (by positivity) le_rfl (by linarith) hden

private lemma X_mul_analyticJetAtZero_heightTerm (m : ℕ) :
    X * analyticJetAtZero (analyticHeightTailTerm m) =
      markedHeightTailSeries ℂ (m + 1) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos 1).le
    ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter 1))
  let vF : ℂ → ℂ := analyticUBParam 1
  let numF : ℂ → ℂ := fun z ↦ (1 - vF z ^ 2) * vF z ^ (m + 1) * (vF z + 2) ^ m
  let denF : ℂ → ℂ := fun z ↦ (1 + 2 * vF z) ^ m - vF z ^ (m + 2) * (vF z + 2) ^ m
  have hden_ne : ∀ z ∈ D, denF z ≠ 0 := fun z hz h0 ↦ by
    obtain ⟨h12_ne, hlam_lt⟩ := norm_heightRatio_lt_one_on_delta hz
    have hv_lt := norm_analyticUBParam_lt_one 1 hz
    have hpow_ne : (1 + 2 * vF z) ^ m ≠ 0 := pow_ne_zero m h12_ne
    have hdiv : vF z ^ 2 * heightRatio (vF z) ^ m = 1 := by
      rw [heightRatio_def, div_pow, mul_pow]
      have h1 : vF z ^ 2 * (vF z ^ m * (vF z + 2) ^ m) = vF z ^ (m + 2) * (vF z + 2) ^ m := by
        rw [pow_add]; ring
      rw [← mul_div_assoc, h1, div_eq_one_iff_eq hpow_ne]
      exact (sub_eq_zero.mp h0).symm
    have hlt1 : ‖vF z ^ 2 * heightRatio (vF z) ^ m‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖vF z‖ ^ 2 * ‖heightRatio (vF z) ^ m‖
        _ ≤ ‖vF z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left
            (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hlam_lt.le) (sq_nonneg _)
        _ < 1 := by nlinarith [norm_nonneg (vF z)]
    rw [hdiv, norm_one] at hlt1; exact lt_irrefl 1 hlt1
  have hterm_eq : ∀ z ∈ D, analyticHeightTailTerm m z * denF z = numF z := fun z hz ↦ by
    obtain ⟨h12_ne, _⟩ := norm_heightRatio_lt_one_on_delta hz
    have hpow_ne : (1 + 2 * vF z) ^ m ≠ 0 := pow_ne_zero m h12_ne
    dsimp [numF, denF, vF]
    rw [analyticHeightTailTerm_def, heightRatio_def, div_pow, mul_pow]
    have h1 : analyticUBParam 1 z * analyticUBParam 1 z ^ m =
        analyticUBParam 1 z ^ (m + 1) := by rw [pow_succ']
    have h2 : analyticUBParam 1 z ^ 2 * analyticUBParam 1 z ^ m =
        analyticUBParam 1 z ^ (m + 2) := by rw [pow_add]; ring
    have hden_div : 1 - analyticUBParam 1 z ^ 2 *
        (analyticUBParam 1 z ^ m * (analyticUBParam 1 z + 2) ^ m /
          (1 + 2 * analyticUBParam 1 z) ^ m) =
        ((1 + 2 * analyticUBParam 1 z) ^ m -
          analyticUBParam 1 z ^ (m + 2) * (analyticUBParam 1 z + 2) ^ m) /
          (1 + 2 * analyticUBParam 1 z) ^ m := by
      rw [← mul_div_assoc, ← mul_assoc, h2, one_sub_div hpow_ne]
    rw [hden_div]
    have hd_ne : (1 + 2 * analyticUBParam 1 z) ^ m -
        analyticUBParam 1 z ^ (m + 2) * (analyticUBParam 1 z + 2) ^ m ≠ 0 := hden_ne z hz
    dsimp [vF] at hpow_ne
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ hd_ne, mul_assoc ((1 - _) * _),
      div_mul_cancel₀ _ hpow_ne, ← mul_assoc ((1 - _) * _), mul_assoc (1 - _), h1]
  have hterm_diff : DifferentiableOn ℂ (analyticHeightTailTerm m) D := by
    refine ((differentiableOn_const 1 |>.sub ((differentiableOn_analyticUBParam 1).pow 2)
      |>.mul (differentiableOn_analyticUBParam 1) |>.mul (differentiableOn_heightRatio.pow m)).div
      ((differentiableOn_const 1).sub (((differentiableOn_analyticUBParam 1).pow 2).mul
        (differentiableOn_heightRatio.pow m))) fun z hz h0 ↦ ?_)
    have hv_lt := norm_analyticUBParam_lt_one 1 hz
    have hlam_lt := (norm_heightRatio_lt_one_on_delta hz).2
    have hlt1 : ‖analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖analyticUBParam 1 z‖ ^ 2 * ‖heightRatio (analyticUBParam 1 z)‖ ^ m
        _ ≤ ‖analyticUBParam 1 z‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hlam_lt.le) (sq_nonneg _)
        _ < 1 := by nlinarith [norm_nonneg (analyticUBParam 1 z)]
    have heq1 : analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  have han_term : AnalyticAt ℂ (analyticHeightTailTerm m) 0 :=
    (hterm_diff.analyticOnNhd hopen) 0 h0D
  have han_v : AnalyticAt ℂ vF 0 := analyticAt_zero_analyticUBParam 1
  have han_1sub : AnalyticAt ℂ (fun z : ℂ ↦ 1 - vF z ^ 2) 0 :=
    analyticAt_const.sub (han_v.fun_pow 2)
  have han_vadd2 : AnalyticAt ℂ (fun z : ℂ ↦ vF z + 2) 0 := han_v.add analyticAt_const
  have han_1add2v : AnalyticAt ℂ (fun z : ℂ ↦ 1 + 2 * vF z) 0 :=
    analyticAt_const.add (analyticAt_const.fun_mul han_v)
  have han_den : AnalyticAt ℂ denF 0 :=
    (han_1add2v.fun_pow m).sub ((han_v.fun_pow (m + 2)).fun_mul (han_vadd2.fun_pow m))
  have hjet := analyticJetAtZero_congr (Filter.eventually_of_mem (hopen.mem_nhds h0D) hterm_eq)
  rw [analyticJetAtZero_mul han_term han_den] at hjet
  have hnum_jet : analyticJetAtZero numF =
      (1 - unaryBinaryParam ℂ 1 ^ 2) * unaryBinaryParam ℂ 1 ^ (m + 1) *
        (unaryBinaryParam ℂ 1 + 2) ^ m := by
    dsimp [numF, vF]
    rw [analyticJetAtZero_mul (han_1sub.fun_mul (han_v.fun_pow (m + 1))) (han_vadd2.fun_pow m),
      analyticJetAtZero_mul han_1sub (han_v.fun_pow (m + 1)),
      analyticJetAtZero_sub analyticAt_const (han_v.fun_pow 2), analyticJetAtZero_one,
      analyticJetAtZero_pow han_v, analyticJetAtZero_pow han_v,
      analyticJetAtZero_pow han_vadd2, analyticJetAtZero_add han_v analyticAt_const,
      analyticJetAtZero_analyticUBParam, analyticJetAtZero_const]
    simp only [map_ofNat]
  have hden_jet : analyticJetAtZero denF = markedHeightDen ℂ m := by
    dsimp [denF, vF]
    rw [markedHeightDen_def,
      analyticJetAtZero_sub (han_1add2v.fun_pow m)
        ((han_v.fun_pow (m + 2)).fun_mul (han_vadd2.fun_pow m)),
      analyticJetAtZero_pow han_1add2v,
      analyticJetAtZero_add analyticAt_const (analyticAt_const.fun_mul han_v),
      analyticJetAtZero_one, analyticJetAtZero_const_mul,
      analyticJetAtZero_mul (han_v.fun_pow (m + 2)) (han_vadd2.fun_pow m),
      analyticJetAtZero_pow han_v, analyticJetAtZero_pow han_vadd2,
      analyticJetAtZero_add han_v analyticAt_const, analyticJetAtZero_analyticUBParam,
      analyticJetAtZero_const]
    simp only [map_ofNat]
  rw [hnum_jet, hden_jet] at hjet
  have hunit := isUnit_markedHeightDen ℂ m
  rw [markedHeightTailSeries_succ_eq_closed]
  calc X * analyticJetAtZero (analyticHeightTailTerm m)
    _ = X * (analyticJetAtZero (analyticHeightTailTerm m) *
          (markedHeightDen ℂ m * Ring.inverse (markedHeightDen ℂ m))) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = X * ((analyticJetAtZero (analyticHeightTailTerm m) * markedHeightDen ℂ m) *
          Ring.inverse (markedHeightDen ℂ m)) := by ring
    _ = X * (1 - unaryBinaryParam ℂ 1 ^ 2) * unaryBinaryParam ℂ 1 ^ (m + 1) *
          (unaryBinaryParam ℂ 1 + 2) ^ m * Ring.inverse (markedHeightDen ℂ m) := by
        rw [hjet]; ring

/-- Exact Taylor-coefficient bridge between `analyticHeightTailSum` at `0` and
`markedTotalHeight (N + 1) - markedTreeCount (N + 1)` (`main.tex:888`). -/
theorem iteratedDeriv_analyticHeightTailSum_div_factorial (N : ℕ) :
    iteratedDeriv N analyticHeightTailSum 0 / (N.factorial : ℂ) =
      ((markedTotalHeight (N + 1) - markedTreeCount (N + 1) : ℕ) : ℂ) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos 1).le
    ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter 1))
  let finPart : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range (N + 1), analyticHeightTailTerm m z
  let tailCof : ℂ → ℂ := fun z ↦
    (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
      ((analyticUBParam 1 z + 2) / (1 + 2 * analyticUBParam 1 z)) ^ (N + 1) *
      ∑' k : ℕ, heightRatio (analyticUBParam 1 z) ^ k /
        (1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ (k + (N + 1)))
  have hv := differentiableOn_analyticUBParam 1
  have htail_sum_diff := differentiableOn_heightShiftSum (N + 1)
  have hrat_diff : DifferentiableOn ℂ
      (fun z : ℂ ↦ (analyticUBParam 1 z + 2) / (1 + 2 * analyticUBParam 1 z)) D :=
    (hv.add (differentiableOn_const 2)).div ((differentiableOn_const 1).add (hv.const_mul 2))
      fun _ hz ↦ (norm_heightRatio_lt_one_on_delta hz).1
  have htailCof_diff : DifferentiableOn ℂ tailCof D :=
    ((((differentiableOn_const 1).sub (hv.pow 2)).mul hv).mul (hrat_diff.pow (N + 1))).mul
      htail_sum_diff
  have han_tailCof : AnalyticAt ℂ tailCof 0 := (htailCof_diff.analyticOnNhd hopen) 0 h0D
  have han_u : AnalyticAt ℂ (analyticUBParam 1) 0 := analyticAt_zero_analyticUBParam 1
  have han_rem : AnalyticAt ℂ (fun z : ℂ ↦ analyticUBParam 1 z ^ (N + 1) * tailCof z) 0 :=
    (han_u.fun_pow (N + 1)).fun_mul han_tailCof
  have han_term : ∀ m : ℕ, AnalyticAt ℂ (analyticHeightTailTerm m) 0 := fun m ↦ by
    refine (((((differentiableOn_const 1).sub (hv.pow 2)).mul hv).mul
      (differentiableOn_heightRatio.pow m)).div
      ((differentiableOn_const 1).sub ((hv.pow 2).mul (differentiableOn_heightRatio.pow m)))
      fun z hz h0 ↦ ?_).analyticOnNhd hopen 0 h0D
    have hv_lt := norm_analyticUBParam_lt_one 1 hz
    have hlam_lt := (norm_heightRatio_lt_one_on_delta hz).2
    have hlt1 : ‖analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ < 1 := by
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖analyticUBParam 1 z‖ ^ 2 * ‖heightRatio (analyticUBParam 1 z)‖ ^ m
        _ ≤ ‖analyticUBParam 1 z‖ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hlam_lt.le) (sq_nonneg _)
        _ < 1 := by nlinarith [norm_nonneg (analyticUBParam 1 z)]
    dsimp at h0
    have heq1 : analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  have han_fin : ∀ r : ℕ, AnalyticAt ℂ
      (fun z : ℂ ↦ ∑ m ∈ Finset.range r, analyticHeightTailTerm m z) 0 := by
    intro r
    induction r with
    | zero => simpa using (analyticAt_const (v := (0 : ℂ)))
    | succ r ih => simp_rw [Finset.sum_range_succ]; exact ih.add (han_term r)
  have hev : analyticHeightTailSum =ᶠ[𝓝 0]
      fun z : ℂ ↦ finPart z + analyticUBParam 1 z ^ (N + 1) * tailCof z := by
    filter_upwards [hopen.mem_nhds h0D] with z hz
    rw [analyticHeightTailSum_def,
      ← (summable_analyticHeightTailTerm hz).sum_add_tsum_nat_add (N + 1)]
    dsimp [finPart, tailCof]
    congr 1
    rw [← mul_assoc _ _ (∑' k : ℕ, _), ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hnum_pow : heightRatio (analyticUBParam 1 z) ^ (k + (N + 1)) =
        heightRatio (analyticUBParam 1 z) ^ k *
          (analyticUBParam 1 z ^ (N + 1) *
            ((analyticUBParam 1 z + 2) / (1 + 2 * analyticUBParam 1 z)) ^ (N + 1)) := by
      rw [pow_add]; nth_rw 2 [heightRatio_def]; rw [mul_div_assoc, mul_pow]
    rw [analyticHeightTailTerm_def]
    nth_rw 1 [hnum_pow]
    ring
  have hjet := analyticJetAtZero_congr hev
  rw [analyticJetAtZero_add (han_fin (N + 1)) han_rem,
    analyticJetAtZero_mul (han_u.fun_pow (N + 1)) han_tailCof,
    analyticJetAtZero_pow han_u, analyticJetAtZero_analyticUBParam] at hjet
  have hfin_coeff : ∀ r : ℕ, coeff N (analyticJetAtZero
      (fun z : ℂ ↦ ∑ m ∈ Finset.range r, analyticHeightTailTerm m z)) =
      ∑ m ∈ Finset.range r, (markedHeightGtCount (m + 1) (N + 1) : ℂ) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      simp_rw [Finset.sum_range_succ]
      rw [analyticJetAtZero_add (han_fin r) (han_term r), map_add, ih,
        ← coeff_succ_X_mul, X_mul_analyticJetAtZero_heightTerm, coeff_markedHeightTailSeries]
  have hdvd : X ^ (N + 1) ∣ unaryBinaryParam ℂ 1 ^ (N + 1) * analyticJetAtZero tailCof :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
      (X_dvd_iff.mpr (constantCoeff_unaryBinaryParam ℂ 1)) (N + 1)) _
  have hrem_zero : coeff N (unaryBinaryParam ℂ 1 ^ (N + 1) * analyticJetAtZero tailCof) = 0 :=
    (X_pow_dvd_iff.mp hdvd) N (Nat.lt_succ_self N)
  rw [← coeff_analyticJetAtZero, hjet, map_add, hrem_zero, add_zero, hfin_coeff (N + 1)]
  have htot := markedTotalHeight_eq_add_sum_gt (N + 1)
  have hsub_eq : markedTotalHeight (N + 1) - markedTreeCount (N + 1) =
      ∑ h ∈ Finset.Icc 1 (N + 1), markedHeightGtCount h (N + 1) := by omega
  rw [hsub_eq, Nat.cast_sum]
  refine Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun h hh ↦ ⟨h - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega),
      by have := Finset.mem_Icc.mp hh; omega⟩)
    (fun _ _ ↦ rfl)

/-! ### Sectorial Euler–Maclaurin limit for the Lambert series -/

/-- Euler–Maclaurin remainder constant
$\gamma_H = \sum_{m=0}^{\infty} \int_0^1 \frac{1 - t}{(m + 1 + t)^2}\,dt$
governing the constant term of $\tau \sum_{k \ge 1} \frac{1}{e^{k\tau} - 1} + \log(1 - e^{-\tau})$.
-/
noncomputable def heightEulerConst : ℝ :=
  ∑' m : ℕ, ∫ t in (0 : ℝ)..1, (1 - t) / ((m : ℝ) + 1 + t) ^ 2

/-- Definitional expansion of `heightEulerConst`. -/
theorem heightEulerConst_def :
    heightEulerConst = ∑' m : ℕ, ∫ t in (0 : ℝ)..1, (1 - t) / ((m : ℝ) + 1 + t) ^ 2 := by rfl

private noncomputable def eulerMaclaurinKernel : ℂ → ℂ := fun w ↦
  if w = 0 then 1 else w ^ 2 * Complex.exp (-w) / (1 - Complex.exp (-w)) ^ 2

private lemma eulerMaclaurinKernel_lipschitz_and_sector_bound {θ₁ : ℝ}
    (hθ₁_nn : 0 ≤ θ₁) (hθ₁_lt : θ₁ < Real.pi / 2) :
    ∃ r₀ > 0, ∃ L > 0, ∃ M > 0,
      (∀ ⦃w : ℂ⦄, ‖w‖ ≤ r₀ → ‖eulerMaclaurinKernel w - 1‖ ≤ L * ‖w‖) ∧
      (∀ ⦃w : ℂ⦄, 0 < w.re → |w.arg| ≤ θ₁ → ‖eulerMaclaurinKernel w‖ ≤ M) := by
  let g₀ : ℂ → ℂ := fun w ↦ 1 - Complex.exp (-w)
  let g₁ : ℂ → ℂ := dslope g₀ 0
  have hg₀_an : AnalyticOnNhd ℂ g₀ Set.univ :=
    (analyticOnNhd_const (v := (1 : ℂ))).sub
      (Complex.differentiable_exp.comp differentiable_neg |>.differentiableOn.analyticOnNhd
        isOpen_univ)
  have hg₁_an : AnalyticOnNhd ℂ g₁ Set.univ := hg₀_an.dslope 0
  have hg₀0 : g₀ 0 = 0 := by simp [g₀]
  have hg₁0 : g₁ 0 = 1 := by
    rw [show g₁ 0 = deriv g₀ 0 from dslope_same g₀ 0]
    have hd : HasDerivAt g₀ (0 - Complex.exp (-0) * (-1)) 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        ((Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))
    rw [hd.deriv]; simp
  have hg₁_cont : ContinuousAt g₁ 0 := (hg₁_an 0 (Set.mem_univ 0)).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.continuousAt_iff.mp hg₁_cont (1 / 2) (by norm_num)
  set r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hg₁_ge : ∀ w : ℂ, ‖w‖ ≤ r₀ → (1 / 2 : ℝ) ≤ ‖g₁ w‖ := fun w hw ↦ by
    have hlt : dist w 0 < r₁ := by rw [dist_zero_right]; dsimp [r₀] at hw; linarith
    have hd := hr₁_ball hlt
    rw [dist_eq_norm, hg₁0] at hd
    have htri := norm_sub_norm_le (1 : ℂ) (1 - g₁ w)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at htri
    linarith
  let Φ : ℂ → ℂ := fun w ↦ Complex.exp (-w) / g₁ w ^ 2
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hg₁0]
  have hΦ_eq : ∀ w : ℂ, ‖w‖ ≤ r₀ → eulerMaclaurinKernel w = Φ w := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simp [eulerMaclaurinKernel, hΦ0]
    · dsimp [eulerMaclaurinKernel, Φ]
      simp only [hw0, ↓reduceIte]
      have hfac : g₀ w = w * g₁ w := by
        simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hg₀0 w).symm
      change w ^ 2 * Complex.exp (-w) / g₀ w ^ 2 = _
      have hg1_ne : g₁ w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hg₁_ge w hw))
      rw [hfac, mul_pow]
      field_simp [hw0, hg1_ne]
  let ψ : ℂ → ℂ := dslope Φ 0
  have hΦ_open : DifferentiableOn ℂ Φ (Metric.ball 0 r₁) := by
    refine ((Complex.differentiable_exp.comp differentiable_neg).differentiableOn).div
      ((hg₁_an.differentiableOn.mono (Set.subset_univ _)).pow 2) fun w hw h0 ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hd := hr₁_ball (by simpa using hw)
    rw [dist_eq_norm, hg₁0] at hd
    have hg0_w : g₁ w = 0 := eq_zero_of_pow_eq_zero h0
    rw [hg0_w, zero_sub, norm_neg, norm_one] at hd
    linarith
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.ball 0 r₁) :=
    (hΦ_open.analyticOnNhd Metric.isOpen_ball).dslope 0
  have hsub_cb : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball 0 r₁ := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r₀] at hw; linarith
  obtain ⟨w_max, _, hw_max⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩
    (hψ_an.differentiableOn.mono hsub_cb).continuousOn.norm
  set L : ℝ := ‖ψ w_max‖ + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hlip : ∀ ⦃w : ℂ⦄, ‖w‖ ≤ r₀ → ‖eulerMaclaurinKernel w - 1‖ ≤ L * ‖w‖ := fun w hw ↦ by
    rw [hΦ_eq w hw, ← hΦ0]
    have hfac : Φ w - Φ 0 = w * ψ w := by
      simpa [smul_eq_mul] using (sub_smul_dslope Φ 0 w).symm
    have hle_L : ‖ψ w‖ ≤ L := by
      have hm : w ∈ Metric.closedBall (0 : ℂ) r₀ := by rwa [Metric.mem_closedBall, dist_zero_right]
      dsimp [L]; linarith [show ‖ψ w‖ ≤ ‖ψ w_max‖ from hw_max hm]
    rw [hfac, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hle_L (norm_nonneg w)
  set c₀ : ℝ := Real.cos θ₁
  have hc₀_pos : 0 < c₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ₁_lt⟩
  have h1_sub_exp_pos : 0 < 1 - Real.exp (-(c₀ * r₀)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hc₀_pos hr₀_pos]))
  set M : ℝ := max (1 + L * r₀) ((4 / c₀ ^ 2) / (1 - Real.exp (-(c₀ * r₀))) ^ 2 + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨r₀, hr₀_pos, L, hL_pos, M, hM_pos, hlip, fun w hw_re hw_arg ↦ ?_⟩
  rcases le_or_gt ‖w‖ r₀ with hw_le | hw_gt
  · have htri : ‖eulerMaclaurinKernel w‖ ≤ 1 + ‖eulerMaclaurinKernel w - 1‖ := by
      have h := norm_add_le (1 : ℂ) (eulerMaclaurinKernel w - 1)
      rw [add_sub_cancel, norm_one] at h; exact h
    have h1 := hlip hw_le
    exact (htri.trans (by nlinarith)).trans (le_max_left _ _)
  · have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_gt; linarith
    have hw_re_ge : c₀ * ‖w‖ ≤ w.re := by
      have hcos_le : Real.cos θ₁ ≤ Real.cos |w.arg| :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, (hw_arg.trans hθ₁_lt.le).trans (half_lt_self Real.pi_pos).le⟩
          ⟨hθ₁_nn, hθ₁_lt.le.trans (half_lt_self Real.pi_pos).le⟩ hw_arg
      rw [Real.cos_abs, Complex.cos_arg hw_ne, le_div_iff₀ (norm_pos_iff.mpr hw_ne)] at hcos_le
      exact hcos_le
    have hw_re_r0 : c₀ * r₀ ≤ w.re :=
      (mul_le_mul_of_nonneg_left hw_gt.le hc₀_pos.le).trans hw_re_ge
    have hden_ge : 1 - Real.exp (-(c₀ * r₀)) ≤ ‖1 - Complex.exp (-w)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-w))
      rw [norm_one, Complex.norm_exp, Complex.neg_re] at htri
      have hexp_le : Real.exp (-w.re) ≤ Real.exp (-(c₀ * r₀)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have hnum_le : ‖w ^ 2 * Complex.exp (-w)‖ ≤ 4 / c₀ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re]
      have hexp_ge : (c₀ * ‖w‖ / 2) ^ 2 ≤ Real.exp (w.re) := by
        have h1 : 0 ≤ 1 + c₀ * ‖w‖ / 2 := by positivity
        have h2 : 1 + c₀ * ‖w‖ / 2 ≤ Real.exp (c₀ * ‖w‖ / 2) := by
          linarith [Real.add_one_le_exp (c₀ * ‖w‖ / 2)]
        calc (c₀ * ‖w‖ / 2) ^ 2
          _ ≤ (1 + c₀ * ‖w‖ / 2) ^ 2 := by nlinarith [mul_nonneg hc₀_pos.le (norm_nonneg w)]
          _ ≤ Real.exp (c₀ * ‖w‖ / 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
          _ = Real.exp (c₀ * ‖w‖) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp w.re := Real.exp_le_exp.mpr hw_re_ge
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hsq_eq : 4 / c₀ ^ 2 * (c₀ * ‖w‖ / 2) ^ 2 = ‖w‖ ^ 2 := by
        field_simp [hc₀_pos.ne']; ring
      nlinarith [mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ 4 / c₀ ^ 2)]
    dsimp [eulerMaclaurinKernel]
    simp only [hw_ne, ↓reduceIte]
    rw [norm_div, norm_pow]
    have hdiv_le : ‖w ^ 2 * Complex.exp (-w)‖ / ‖1 - Complex.exp (-w)‖ ^ 2 ≤
        (4 / c₀ ^ 2) / (1 - Real.exp (-(c₀ * r₀))) ^ 2 :=
      div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos h1_sub_exp_pos)
        (pow_le_pow_left₀ h1_sub_exp_pos.le hden_ge 2)
    exact (hdiv_le.trans (by linarith)).trans (le_max_right _ _)

private lemma eulerMaclaurin_step_integral {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) :
    (∫ t in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) *
          (τ ^ 2 * Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2)) =
      τ * Complex.exp (-τ * ((m : ℂ) + 1)) / (1 - Complex.exp (-τ * ((m : ℂ) + 1))) +
        Complex.log (1 - Complex.exp (-τ * ((m : ℂ) + 1))) -
        Complex.log (1 - Complex.exp (-τ * ((m : ℂ) + 2))) := by
  let eF : ℂ → ℂ := fun w ↦ Complex.exp (-τ * ((m : ℂ) + 1 + w))
  let primC : ℂ → ℂ := fun w ↦
    -(1 - w) * (τ * eF w / (1 - eF w)) - Complex.log (1 - eF w)
  let f' : ℝ → ℂ := fun t ↦
    ((1 - t : ℝ) : ℂ) * (τ ^ 2 * eF t / (1 - eF t) ^ 2)
  have hslit_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 1 - eF t ∈ Complex.slitPlane := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < ((m : ℝ) + 1 + t) := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
    have hexp_lt : ‖eF t‖ < 1 := by
      dsimp [eF]
      have hre : (-τ * ((m : ℂ) + 1 + (t : ℂ))).re = -τ.re * ((m : ℝ) + 1 + t) := by
        rw [show ((m : ℂ) + 1 + (t : ℂ)) = (((m : ℝ) + 1 + t : ℝ) : ℂ) by push_cast; rfl,
          mul_comm, Complex.re_ofReal_mul, Complex.neg_re]
        ring
      rw [Complex.norm_exp, hre, Real.exp_lt_one_iff]
      nlinarith
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (eF t)]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ primC x) (f' t) t := by
    intro t ht
    have hslit := hslit_t t ht
    have h1_ne : 1 - eF t ≠ 0 := Complex.slitPlane_ne_zero hslit
    have heF : HasDerivAt eF (eF t * (-τ)) (t : ℂ) := by
      have hlin : HasDerivAt (fun w : ℂ ↦ -τ * ((m : ℂ) + 1 + w)) (-τ) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_add ((m : ℂ) + 1)).const_mul (-τ)
      simpa [eF, Function.comp_def] using (Complex.hasDerivAt_exp _).comp (t : ℂ) hlin
    have h1_sub_eF : HasDerivAt (fun w : ℂ ↦ 1 - eF w) (-(eF t * (-τ))) (t : ℂ) :=
      ((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub heF).congr_deriv (by ring)
    have hquot : HasDerivAt (fun w : ℂ ↦ τ * eF w / (1 - eF w))
        ((τ * (eF t * (-τ)) * (1 - eF t) - τ * eF t * (-(eF t * (-τ)))) /
          (1 - eF t) ^ 2) (t : ℂ) :=
      (heF.const_mul τ).div h1_sub_eF h1_ne
    have hneg_1mw : HasDerivAt (fun w : ℂ ↦ -(1 - w)) 1 (t : ℂ) :=
      (((hasDerivAt_const (t : ℂ) (1 : ℂ)).sub (hasDerivAt_id' (t : ℂ))).neg).congr_deriv (by ring)
    have hterm1 := hneg_1mw.mul hquot
    have hterm2 : HasDerivAt (Complex.log ∘ fun w : ℂ ↦ 1 - eF w)
        ((1 - eF t)⁻¹ * (-(eF t * (-τ)))) (t : ℂ) :=
      (Complex.hasDerivAt_log hslit).comp (t : ℂ) h1_sub_eF
    have hprimC : HasDerivAt primC (f' t) (t : ℂ) := by
      refine (hterm1.sub hterm2).congr_deriv ?_
      dsimp [f']; push_cast; field_simp [h1_ne]; ring
    exact hprimC.comp_ofReal
  have hint : IntervalIntegrable f' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul
      (((continuousOn_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (continuous_const.add Complex.continuous_ofReal))).continuousOn)).div
        ((continuousOn_const.sub
          (Complex.continuous_exp.comp
            (continuous_const.mul
              (continuous_const.add Complex.continuous_ofReal))).continuousOn).pow 2)
        fun t ht ↦ pow_ne_zero 2 (Complex.slitPlane_ne_zero
          (hslit_t t (by rwa [Set.uIcc_of_le zero_le_one]))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [primC, eF]
  simp only [sub_self, neg_zero, zero_mul, zero_sub, sub_zero, add_zero,
    show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring]
  ring

private lemma eulerMaclaurinKernel_div_sq_eq {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    τ ^ 2 * Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ))) /
        (1 - Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2 =
      eulerMaclaurinKernel (τ * (((m : ℝ) + 1 + t : ℝ) : ℂ)) /
        (((m : ℝ) + 1 + t : ℝ) : ℂ) ^ 2 := by
  set u : ℝ := (m : ℝ) + 1 + t
  have hu_pos : 0 < u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) m]
  set w : ℂ := τ * (u : ℂ)
  have hw_re : 0 < w.re := by
    dsimp [w]; rw [mul_comm, Complex.re_ofReal_mul]; exact mul_pos hu_pos hτ
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw_re; exact lt_irrefl 0 hw_re
  have heq_w : -τ * ((m : ℂ) + 1 + (t : ℂ)) = -w := by dsimp [w, u]; push_cast; ring
  have hu_neC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hexp_ne : 1 - Complex.exp (-w) ≠ 0 := fun h0 ↦ by
    have h1 : ‖Complex.exp (-w)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [Complex.norm_exp, Complex.neg_re] at h1
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw_re)]
  dsimp [eulerMaclaurinKernel]
  simp only [hw_ne, ↓reduceIte]
  rw [heq_w]
  dsimp [w] at hexp_ne ⊢
  field_simp [hu_neC, hexp_ne]

private lemma hasSum_eulerMaclaurin_lambert {τ : ℂ} (hτ : 0 < τ.re) :
    HasSum (fun m : ℕ ↦
      ∫ t in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) *
          (τ ^ 2 * Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2))
      (τ * (∑' m : ℕ,
          Complex.exp (-τ * ((m : ℂ) + 1)) / (1 - Complex.exp (-τ * ((m : ℂ) + 1)))) +
        Complex.log (1 - Complex.exp (-τ))) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hq_lt : Real.exp (-τ.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlam_sum : Summable fun m : ℕ ↦
        Complex.exp (-τ * ((m : ℂ) + 1)) / (1 - Complex.exp (-τ * ((m : ℂ) + 1))) := by
      have hmaj : Summable fun m : ℕ ↦
          Real.exp (-τ.re) * Real.exp (-τ.re) ^ m / (1 - Real.exp (-τ.re)) :=
        (((summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left _).div_const _)
      refine .of_norm_bounded hmaj fun m ↦ ?_
      have hnorm_e : ‖Complex.exp (-τ * ((m : ℂ) + 1))‖ =
          Real.exp (-τ.re) * Real.exp (-τ.re) ^ m := by
        have hre : (-τ * ((m : ℂ) + 1)).re = -τ.re + (m : ℝ) * (-τ.re) := by
          rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            mul_comm, Complex.re_ofReal_mul, Complex.neg_re]
          ring
        rw [Complex.norm_exp, hre, Real.exp_add, Real.exp_nat_mul]
      have hle_e : Real.exp (-τ.re) * Real.exp (-τ.re) ^ m ≤ Real.exp (-τ.re) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (Real.exp_pos _).le hq_lt.le)
      have hden : 1 - Real.exp (-τ.re) ≤ ‖1 - Complex.exp (-τ * ((m : ℂ) + 1))‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-τ * ((m : ℂ) + 1)))
        rw [norm_one, hnorm_e] at htri; linarith
      rw [norm_div, hnorm_e]
      exact div_le_div₀ (by positivity) le_rfl (by linarith) hden
    have hpart_lam := (hlam_sum.hasSum.mul_left τ).tendsto_sum_nat
    have hlog_zero : Tendsto
        (fun N : ℕ ↦ Complex.log (1 - Complex.exp (-τ * ((N : ℂ) + 1)))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun N : ℕ ↦ 1 - Complex.exp (-τ * ((N : ℂ) + 1))) atTop (𝓝 1) := by
        have hnorm0 : Tendsto (fun N : ℕ ↦ ‖Complex.exp (-τ * ((N : ℂ) + 1))‖) atTop (𝓝 0) := by
          have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hq_lt).const_mul
            (Real.exp (-τ.re))
          rw [mul_zero] at hg
          refine hg.congr fun N ↦ ?_
          have hre : (-τ * ((N : ℂ) + 1)).re = -τ.re + (N : ℝ) * (-τ.re) := by
            rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
              mul_comm, Complex.re_ofReal_mul, Complex.neg_re]
            ring
          rw [Complex.norm_exp, hre, Real.exp_add, Real.exp_nat_mul]
        simpa using tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)
      have h := hexp0.clog (Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one))
      rwa [Complex.log_one] at h
    have hcomb := (hpart_lam.add_const (Complex.log (1 - Complex.exp (-τ)))).sub hlog_zero
    rw [sub_zero] at hcomb
    refine hcomb.congr fun N ↦ ?_
    induction N with
    | zero => simp [Finset.range_zero]
    | succ N ih =>
      have hstep := eulerMaclaurin_step_integral hτ N
      have hN2 : ((N + 1 : ℕ) : ℂ) + 1 = (N : ℂ) + 2 := by push_cast; ring
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep, hN2]
      linear_combination ih
  · have harg_lt : |τ.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hτ)
    obtain ⟨_, _, _, _, M, hM_pos, _, hsec⟩ :=
      eulerMaclaurinKernel_lipschitz_and_sector_bound (abs_nonneg τ.arg) harg_lt
    have hmaj : Summable fun m : ℕ ↦ M / ((m : ℝ) + 1) ^ 2 := by
      have hs : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 :=
        (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).congr fun k ↦ by simp
      exact ((summable_nat_add_iff 1).mpr hs |>.mul_left M).congr fun m ↦ by
        push_cast; ring
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
    have hbd_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖((1 - t : ℝ) : ℂ) *
          (τ ^ 2 * Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2)‖ ≤
          M / ((m : ℝ) + 1) ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      set u : ℝ := (m : ℝ) + 1 + t
      have hu_ge : (m : ℝ) + 1 ≤ u := by dsimp [u]; linarith [ht.1]
      have hu_pos : 0 < u := by linarith [Nat.cast_nonneg (α := ℝ) m]
      set w : ℂ := τ * (u : ℂ)
      have hw_re : 0 < w.re := by
        dsimp [w]; rw [mul_comm, Complex.re_ofReal_mul]; exact mul_pos hu_pos hτ
      have hw_arg : |w.arg| ≤ |τ.arg| := by
        have hw_mul : w = (u : ℂ) * τ := by dsimp [w]; ring
        rw [hw_mul, Complex.arg_real_mul _ hu_pos]
      have hrew : τ ^ 2 * Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ))) /
          (1 - Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2 =
          eulerMaclaurinKernel w / (u : ℂ) ^ 2 :=
        eulerMaclaurinKernel_div_sq_eq hτ m ht.1.le
      rw [hrew, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2]), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu_pos]
      calc (1 - t) * (‖eulerMaclaurinKernel w‖ / u ^ 2)
        _ ≤ 1 * (M / ((m : ℝ) + 1) ^ 2) :=
            mul_le_mul (by linarith [ht.1])
              (div_le_div₀ hM_pos.le (hsec hw_re hw_arg)
                (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) hu_ge 2))
              (by positivity) zero_le_one
        _ = M / ((m : ℝ) + 1) ^ 2 := one_mul _
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_t

private noncomputable def eulerMaclaurinTerm (θ₁ : ℝ) (τ : ℂ) (m : ℕ) : ℂ :=
  if 0 < τ.re ∧ |τ.arg| ≤ θ₁ then
    ∫ t in (0 : ℝ)..1,
      ((1 - t : ℝ) : ℂ) *
        (τ ^ 2 * Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ))) /
          (1 - Complex.exp (-τ * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2)
  else
    ((∫ t in (0 : ℝ)..1, (1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ)

private lemma tendsto_eulerMaclaurinTerm {θ₁ r₀ L : ℝ} (hr₀_pos : 0 < r₀) (hL_pos : 0 < L)
    (hlip : ∀ ⦃w : ℂ⦄, ‖w‖ ≤ r₀ → ‖eulerMaclaurinKernel w - 1‖ ≤ L * ‖w‖)
    {τF : ℂ → ℂ} {l : Filter ℂ}
    (hτ_zero : Tendsto τF l (𝓝 0))
    (hτ_sec : ∀ᶠ z in l, 0 < (τF z).re ∧ |(τF z).arg| ≤ θ₁) (m : ℕ) :
    Tendsto (fun z ↦ eulerMaclaurinTerm θ₁ (τF z) m) l
      (𝓝 ((∫ t in (0 : ℝ)..1, (1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnorm_zero : Tendsto (fun z ↦ ‖τF z‖) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hτ_zero
  have hrad_small : 0 < min (r₀ / ((m : ℝ) + 2)) (ε / (L * ((m : ℝ) + 2))) :=
    lt_min (div_pos hr₀_pos (by positivity)) (div_pos hε (by positivity))
  filter_upwards [hτ_sec, hnorm_zero.eventually (gt_mem_nhds hrad_small)] with z hz_sec hz_sm
  have h1 : ‖τF z‖ < r₀ / ((m : ℝ) + 2) := hz_sm.trans_le (min_le_left _ _)
  have h2 : ‖τF z‖ < ε / (L * ((m : ℝ) + 2)) := hz_sm.trans_le (min_le_right _ _)
  dsimp [eulerMaclaurinTerm]
  simp only [hz_sec, and_self, ↓reduceIte]
  rw [dist_eq_norm]
  have hint_real : ((∫ t in (0 : ℝ)..1, (1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..1, (((1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal.symm
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) *
        ((τF z) ^ 2 * Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) /
          (1 - Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.mul
      (((continuousOn_const.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (continuous_const.add Complex.continuous_ofReal))).continuousOn)).div
        ((continuousOn_const.sub
          (Complex.continuous_exp.comp
            (continuous_const.mul
              (continuous_const.add Complex.continuous_ofReal))).continuousOn).pow 2)
        fun t ht ↦ pow_ne_zero 2 fun h0 ↦ ?_)
    have hexp_eq1 : Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) = 1 :=
      (sub_eq_zero.mp h0).symm
    have hexp1 : ‖Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))‖ = 1 := by
      rw [hexp_eq1, norm_one]
    have hre : (-τF z * ((m : ℂ) + 1 + (t : ℂ))).re = -(τF z).re * ((m : ℝ) + 1 + t) := by
      rw [show ((m : ℂ) + 1 + (t : ℂ)) = (((m : ℝ) + 1 + t : ℝ) : ℂ) by push_cast; rfl,
        mul_comm, Complex.re_ofReal_mul, Complex.neg_re]
      ring
    rw [Complex.norm_exp, hre] at hexp1
    have hlt1 : Real.exp (-(τF z).re * ((m : ℝ) + 1 + t)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [hz_sec.1, ht.1, Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact Complex.continuous_ofReal.continuousOn.comp
      (((continuousOn_const.sub continuousOn_id).div
        ((continuousOn_const.add continuousOn_id).pow 2) fun t ht ↦
          pow_ne_zero 2 (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m])))
      (Set.mapsTo_univ _ _)
  rw [hint_real, ← intervalIntegral.integral_sub hint1 hint2]
  have hbd_diff : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖((1 - t : ℝ) : ℂ) *
          ((τF z) ^ 2 * Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2) -
        (((1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ)‖ ≤
        L * ((m : ℝ) + 2) * ‖τF z‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    set u : ℝ := (m : ℝ) + 1 + t
    have hu_ge1 : 1 ≤ u := by dsimp [u]; linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
    have hu_le : u ≤ (m : ℝ) + 2 := by dsimp [u]; linarith [ht.2]
    have hu_pos : 0 < u := by linarith
    set w : ℂ := τF z * (u : ℂ)
    have hw_le_r0 : ‖w‖ ≤ r₀ := by
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
      have hm2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)).mp h1
      exact (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)).trans hm2.le
    have hrew : ((1 - t : ℝ) : ℂ) *
          ((τF z) ^ 2 * Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2) -
        (((1 - t) / u ^ 2 : ℝ) : ℂ) =
        (((1 - t) / u ^ 2 : ℝ) : ℂ) * (eulerMaclaurinKernel w - 1) := by
      have hk := eulerMaclaurinKernel_div_sq_eq hz_sec.1 m ht.1.le
      dsimp [w, u] at hk ⊢
      rw [hk]; push_cast; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith [ht.2]) (sq_nonneg u))]
    have hfrac_le : (1 - t) / u ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hu_pos)]; nlinarith [ht.1]
    have hw_norm : ‖w‖ ≤ ((m : ℝ) + 2) * ‖τF z‖ := by
      dsimp [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
    calc (1 - t) / u ^ 2 * ‖eulerMaclaurinKernel w - 1‖
      _ ≤ 1 * (L * (((m : ℝ) + 2) * ‖τF z‖)) :=
          mul_le_mul hfrac_le
            ((hlip hw_le_r0).trans (mul_le_mul_of_nonneg_left hw_norm hL_pos.le))
            (norm_nonneg _) zero_le_one
      _ = L * ((m : ℝ) + 2) * ‖τF z‖ := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_diff
  rw [sub_zero, abs_one, mul_one] at hint_le
  exact hint_le.trans_lt ((lt_div_iff₀' (by positivity)).mp h2)

/-- Sectorial Euler–Maclaurin limit: as $\tau \to 0$ inside $\{0 < \mathrm{Re}\,\tau,\;
|\arg \tau| \le \theta_1 < \pi / 2\}$,
$$\tau \sum_{m=0}^{\infty} \frac{e^{-(m+1)\tau}}{1 - e^{-(m+1)\tau}} + \log(1 - e^{-\tau})
  \longrightarrow \gamma_H.$$ -/
theorem tendsto_sector_eulerMaclaurin {θ₁ : ℝ} (hθ₁_nn : 0 ≤ θ₁) (hθ₁_lt : θ₁ < Real.pi / 2)
    {τF : ℂ → ℂ} {l : Filter ℂ}
    (hτ_zero : Tendsto τF l (𝓝 0))
    (hτ_sec : ∀ᶠ z in l, 0 < (τF z).re ∧ |(τF z).arg| ≤ θ₁) :
    Tendsto (fun z : ℂ ↦
      τF z * (∑' m : ℕ,
          Complex.exp (-τF z * ((m : ℂ) + 1)) / (1 - Complex.exp (-τF z * ((m : ℂ) + 1)))) +
        Complex.log (1 - Complex.exp (-τF z)))
      l (𝓝 (heightEulerConst : ℂ)) := by
  obtain ⟨r₀, hr₀_pos, L, hL_pos, M, hM_pos, hlip, hsec⟩ :=
    eulerMaclaurinKernel_lipschitz_and_sector_bound hθ₁_nn hθ₁_lt
  have hmaj : Summable fun m : ℕ ↦ (M + 1) / ((m : ℝ) + 1) ^ 2 := by
    have hs : Summable fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 :=
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 2)).congr fun k ↦ by simp
    exact ((summable_nat_add_iff 1).mpr hs |>.mul_left (M + 1)).congr fun m ↦ by
      push_cast; ring
  have hbound : ∀ᶠ z in l, ∀ m : ℕ,
      ‖eulerMaclaurinTerm θ₁ (τF z) m‖ ≤ (M + 1) / ((m : ℝ) + 1) ^ 2 := by
    refine Eventually.of_forall fun z m ↦ ?_
    dsimp [eulerMaclaurinTerm]
    split_ifs with hz_sec
    · have hbd_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖((1 - t : ℝ) : ℂ) *
            ((τF z) ^ 2 * Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) /
              (1 - Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2)‖ ≤
            (M + 1) / ((m : ℝ) + 1) ^ 2 := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        set u : ℝ := (m : ℝ) + 1 + t
        have hu_ge : (m : ℝ) + 1 ≤ u := by dsimp [u]; linarith [ht.1]
        have hu_pos : 0 < u := by linarith [Nat.cast_nonneg (α := ℝ) m]
        set w : ℂ := τF z * (u : ℂ)
        have hw_re : 0 < w.re := by
          dsimp [w]; rw [mul_comm, Complex.re_ofReal_mul]; exact mul_pos hu_pos hz_sec.1
        have hw_arg : |w.arg| ≤ θ₁ := by
          have hw_mul : w = (u : ℂ) * τF z := by dsimp [w]; ring
          rw [hw_mul, Complex.arg_real_mul _ hu_pos]; exact hz_sec.2
        have hrew : (τF z) ^ 2 * Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2 =
            eulerMaclaurinKernel w / (u : ℂ) ^ 2 :=
          eulerMaclaurinKernel_div_sq_eq hz_sec.1 m ht.1.le
        rw [hrew, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [ht.2]), Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hu_pos]
        calc (1 - t) * (‖eulerMaclaurinKernel w‖ / u ^ 2)
          _ ≤ 1 * ((M + 1) / ((m : ℝ) + 1) ^ 2) :=
              mul_le_mul (by linarith [ht.1])
                (div_le_div₀ (by positivity) ((hsec hw_re hw_arg).trans (by linarith))
                  (sq_pos_of_pos (by positivity)) (pow_le_pow_left₀ (by positivity) hu_ge 2))
                (by positivity) zero_le_one
          _ = (M + 1) / ((m : ℝ) + 1) ^ 2 := one_mul _
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
    · rw [Complex.norm_real]
      have hbd_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖(1 - t) / ((m : ℝ) + 1 + t) ^ 2‖ ≤ (M + 1) / ((m : ℝ) + 1) ^ 2 := by
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [ht.2]) (sq_nonneg _))]
        exact div_le_div₀ (by positivity) (by linarith [ht.1, hM_pos])
          (sq_pos_of_pos (by positivity))
          (pow_le_pow_left₀ (by positivity) (by linarith [ht.1]) 2)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
  have htann := tendsto_tsum_of_dominated_convergence hmaj
    (tendsto_eulerMaclaurinTerm hr₀_pos hL_pos hlip hτ_zero hτ_sec) hbound
  have hlim_sum : (∑' m : ℕ,
      ((∫ t in (0 : ℝ)..1, (1 - t) / ((m : ℝ) + 1 + t) ^ 2 : ℝ) : ℂ)) =
      (heightEulerConst : ℂ) := by
    rw [heightEulerConst_def]
    exact (Complex.ofReal_tsum _).symm
  rw [hlim_sum] at htann
  refine htann.congr' ?_
  filter_upwards [hτ_sec] with z hz_sec
  have hcongr : (fun m : ℕ ↦ eulerMaclaurinTerm θ₁ (τF z) m) = fun m : ℕ ↦
      ∫ t in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) *
          ((τF z) ^ 2 * Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ))) /
            (1 - Complex.exp (-τF z * ((m : ℂ) + 1 + (t : ℂ)))) ^ 2) := by
    ext m; dsimp [eulerMaclaurinTerm]; simp only [hz_sec, and_self, ↓reduceIte]
  rw [hcongr]
  exact (hasSum_eulerMaclaurin_lambert hz_sec.1).tsum_eq

end Papers.arxiv_2106_14782
