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

public import Papers.arxiv_2106_14782.MarkedTreeHeightAnalytic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Singular Expansion and Asymptotic Average Height of Marked Ordered Trees

Formalization of the singular expansion and Flajolet–Odlyzko singularity transfer for the height of
marked ordered trees from the conclusion of Section 5 (*Parameters of marked ordered trees — The
height*, `main.tex:878, 888–920`, together with the abstract/introduction announcement at
`main.tex:96`) of Helmut Prodinger, *"Weighted unary-binary trees, Hex-trees, marked ordered trees,
and related structures"* (`arXiv:2106.14782v2`, text revision August 16, 2021), under standard Lean
axioms:
1. Formal $(X)$-adic convergence `X_pow_dvd_markedTreeSeries_sub_markedHeightBoundSeries` of
   $p_h(z)$ to $A(z) = z(1 + v)$ as $h \to \infty$ (`main.tex:878`).
2. Repaired singular expansion `analyticHeightTailSum_local_expansion` around $\rho_1 = 1 / 5$:
   $$\frac{1}{z}\sum_{h \ge 1} q_h(z) = C_H - \frac{3}{2}\log(1 - 5z) + o(1),$$
   accounting for the derivative factor $\lambda'(1) = \frac{2}{3} \ne 1$ in
   $\lambda(v) = \frac{v(v + 2)}{1 + 2v}$ omitted at `main.tex:892–893, 908`.
3. Total-height asymptotics `markedTotalHeight_succ_isEquivalent`
   ($\sim \frac{3}{2}\frac{5^n}{n}$),
   repaired average-height asymptotics `markedAverageHeight_isEquivalent`
   ($\mathrm{markedAverageHeight}(n) \sim \frac{3}{\sqrt{5}}\sqrt{\pi n}$), and formal refutation
   `not_markedAverageHeight_isEquivalent_two_div_sqrt_five` of the printed constant
   $\frac{2}{\sqrt{5}}\sqrt{\pi n}$ at `main.tex:96, 916` (Erratum 4b, documented in
   `README.md#formalization-notes`).

## Main declarations

* `Papers.arxiv_2106_14782.X_pow_dvd_markedTreeSeries_sub_markedHeightBoundSeries`.
* `Papers.arxiv_2106_14782.heightSingularConst`,
  `Papers.arxiv_2106_14782.heightSingularModel`,
  `Papers.arxiv_2106_14782.differentiableOn_heightSingularModel`,
  `Papers.arxiv_2106_14782.analyticHeightTailSum_local_expansion`.
* `Papers.arxiv_2106_14782.markedTotalHeight_succ_isEquivalent`,
  `Papers.arxiv_2106_14782.markedAverageHeight`,
  `Papers.arxiv_2106_14782.markedAverageHeight_four`,
  `Papers.arxiv_2106_14782.markedAverageHeight_isEquivalent`,
  `Papers.arxiv_2106_14782.not_markedAverageHeight_isEquivalent_two_div_sqrt_five`.

## Source correspondence

Anchored to Section 5 (*The height*, `main.tex:878, 888–920`) and `main.tex:96`:
* Formal convergence $p_h(z) \to z(1 + v)$ (`main.tex:878`):
  `X_pow_dvd_markedTreeSeries_sub_markedHeightBoundSeries`.
* Logarithmic singular expansion and transfer (`main.tex:888–916`):
  `analyticHeightTailSum_local_expansion`, `markedTotalHeight_succ_isEquivalent`,
  `markedAverageHeight_isEquivalent`, `not_markedAverageHeight_isEquivalent_two_div_sqrt_five`.

## Formalization Notes

* Section 5 (*The height*, lines 892–893, 908, 916) and Section 1 (line 96): Replacing
  $(v + 2)^{h - 1}$ and $(1 + 2v)^{h - 1}$ separately by $3^{h - 1}$ omits the derivative
  $\lambda'(1) = \frac{2}{3}$ of $\lambda(v) = \frac{v(v + 2)}{1 + 2v}$, stretching the singular
  logarithm by $\frac{3}{2}$ (`analyticHeightTailSum_local_expansion`) and giving average height
  $\sim \frac{3}{\sqrt{5}}\sqrt{\pi n}$ (`markedAverageHeight_isEquivalent`) rather than
  $\frac{2}{\sqrt{5}}\sqrt{\pi n}$ (`not_markedAverageHeight_isEquivalent_two_div_sqrt_five`).
-/

public section

namespace Papers.arxiv_2106_14782

open Asymptotics Combinatorics.Analytic Filter Finset PowerSeries Set
open scoped Topology Real Asymptotics

/-! ### Formal $(X)$-adic convergence of $p_h(z)$ to $A(z)$ (`main.tex:878`) -/

/-- Formal $(X)$-adic convergence $p_h(z) \to A(z) = z(1 + v)$ as $h \to \infty$ (`main.tex:878`):
$X^{h+1}$ divides $A(z) - p_h(z)$. -/
theorem X_pow_dvd_markedTreeSeries_sub_markedHeightBoundSeries (R : Type*) [CommRing R] (h : ℕ) :
    X ^ (h + 1) ∣ markedTreeSeries R - markedHeightBoundSeries R h := by
  rw [← markedHeightTailSeries_eq_sub, X_pow_dvd_iff]
  intro n hn
  rw [coeff_markedHeightTailSeries, markedHeightGtCount_eq_zero_of_le (by omega), Nat.cast_zero]

/-! ### Singular model and local sectorial asymptotics around $\rho_1 = 1 / 5$ -/

/-- Constant term $C_H = -\frac{9}{2} + 3\gamma_H - 3\log\bigl(\frac{2\sqrt{5}}{3}\bigr)$ in the
singular expansion $\frac{1}{z}\sum_{h \ge 1} q_h(z) = C_H - \frac{3}{2}\log(1 - 5z) + o(1)$. -/
noncomputable def heightSingularConst : ℝ :=
  -(9 / 2) + 3 * heightEulerConst - 3 * Real.log (2 * Real.sqrt 5 / 3)

/-- Definitional expansion of `heightSingularConst`. -/
theorem heightSingularConst_def :
    heightSingularConst =
      -(9 / 2) + 3 * heightEulerConst - 3 * Real.log (2 * Real.sqrt 5 / 3) := by rfl

/-- Logarithmic singular model $C_H - \frac{3}{2}\log(1 - z / \rho_1)$ on the $\Delta$-domain
(`main.tex:908`, Erratum 4b). -/
noncomputable def heightSingularModel (z : ℂ) : ℂ :=
  (heightSingularConst : ℂ) - (3 / 2 : ℂ) * Complex.log (1 - z / (ubRadius 1 : ℂ))

/-- Definitional expansion of `heightSingularModel`. -/
theorem heightSingularModel_def (z : ℂ) :
    heightSingularModel z =
      (heightSingularConst : ℂ) - (3 / 2 : ℂ) * Complex.log (1 - z / (ubRadius 1 : ℂ)) := by rfl

/-- Holomorphicity of `heightSingularModel` across the full $\Delta$-domain. -/
theorem differentiableOn_heightSingularModel :
    DifferentiableOn ℂ heightSingularModel
      (rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  have hslit : ∀ z ∈ D, 1 - z / (ubRadius 1 : ℂ) ∈ Complex.slitPlane :=
    fun _ hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos 1).le hz
  have hlog : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (1 - z / (ubRadius 1 : ℂ))) D :=
    fun z hz ↦ by
      simpa [Function.comp_def] using
        (((Complex.hasDerivAt_log (hslit z hz)).comp z
          (((hasDerivAt_id z).div_const (ubRadius 1 : ℂ)).const_sub
            (1 : ℂ))).differentiableAt).differentiableWithinAt
  exact ((differentiableOn_const (heightSingularConst : ℂ)).sub
    (hlog.const_mul (3 / 2 : ℂ))).congr fun z _ ↦ by
      rw [heightSingularModel_def]; simp only [Pi.sub_apply]

private noncomputable def pHeight (z : ℂ) : ℂ :=
  (1 - z) ^ (1 / 2 : ℂ)

private noncomputable def qHeight (z : ℂ) : ℂ :=
  (1 - z / (ubRadius 1 : ℂ)) ^ (1 / 2 : ℂ)

private noncomputable def τHeight (z : ℂ) : ℂ :=
  -Complex.log (heightRatio (analyticUBParam 1 z))

private noncomputable def heightSubsectorAngle : ℝ :=
  ((Real.pi - ubDeltaAngle 1) / 2 + Real.pi / 2) / 2

private lemma sqrt_five_lt_three : Real.sqrt 5 < 3 := by
  have h9 : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h9, Real.sqrt_lt_sqrt_iff (by norm_num)]
  norm_num

private lemma analyticUBParam_one_eq_pHeight_qHeight (z : ℂ) :
    analyticUBParam 1 z = (pHeight z - qHeight z) / (pHeight z + qHeight z) := by
  have h15 : 1 - ((1 : ℂ) + 4) * z = 1 - z / (ubRadius 1 : ℂ) := by
    rw [ubRadius_def]; push_cast; field_simp
  rw [analyticUBParam_def]
  simp only [Nat.cast_one, one_mul]
  rw [h15]
  rfl

private lemma qHeight_sector_and_log {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)) :
    0 < (qHeight z).re ∧
      |(qHeight z).arg| ≤ (Real.pi - ubDeltaAngle 1) / 2 ∧
      Complex.log (qHeight z) = Complex.log (1 - z / (ubRadius 1 : ℂ)) / 2 ∧
      ‖qHeight z‖ = ‖1 - z / (ubRadius 1 : ℂ)‖ ^ (1 / 2 : ℝ) ∧
      qHeight z ≠ 0 := by
  set w : ℂ := 1 - z / (ubRadius 1 : ℂ)
  have hφ0 := (ubDeltaAngle_pos 1).le
  have hφπ : ubDeltaAngle 1 < Real.pi :=
    (ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos)
  have hw_slit : w ∈ Complex.slitPlane :=
    one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0 hz
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hmem := (mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0 hφπ).mp hz
  have hw_re_ineq : -Real.cos (ubDeltaAngle 1) * ‖w‖ < w.re := by
    have h2 := hmem.2
    rw [show z / (ubRadius 1 : ℂ) - 1 = -w by dsimp [w]; ring, Complex.neg_re, norm_neg] at h2
    linarith
  have hw_arg_lt : |w.arg| < Real.pi - ubDeltaAngle 1 := by
    have hcos_gt : Real.cos (Real.pi - ubDeltaAngle 1) < Real.cos |w.arg| := by
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hw_ne,
        lt_div_iff₀ (norm_pos_iff.mpr hw_ne)]
      exact hw_re_ineq
    have h1 : |w.arg| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩
    have h2 : Real.pi - ubDeltaAngle 1 ∈ Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    by_contra hge; push Not at hge
    exact not_le_of_gt hcos_gt (Real.strictAntiOn_cos.antitoneOn h2 h1 hge)
  have him_half : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    have hl : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
      rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
    rw [hl]
    have hrew : ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  have him_bounds : -Real.pi < (Complex.log w * (1 / 2 : ℂ)).im ∧
      (Complex.log w * (1 / 2 : ℂ)).im ≤ Real.pi := by
    rw [him_half]
    exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [Complex.arg_le_pi w]⟩
  have hlog_q : Complex.log (qHeight z) = Complex.log w / 2 := by
    dsimp [qHeight, w]
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.log_exp him_bounds.1 him_bounds.2]; ring
  have hq_arg : (qHeight z).arg = w.arg / 2 := by
    rw [← Complex.log_im, hlog_q, div_eq_mul_one_div, him_half]
  have hq_abs_arg : |(qHeight z).arg| ≤ (Real.pi - ubDeltaAngle 1) / 2 := by
    rw [hq_arg, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right hw_arg_lt.le zero_le_two
  have hq_ne : qHeight z ≠ 0 := by
    dsimp [qHeight, w]
    exact fun h0 ↦ hw_ne ((Complex.cpow_eq_zero_iff _ _).mp h0).1
  have hq_re : 0 < (qHeight z).re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp
      (hq_abs_arg.trans_lt (by linarith [ubDeltaAngle_pos 1]))).resolve_right hq_ne
  have hpos_w : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hq_norm : ‖qHeight z‖ = ‖w‖ ^ (1 / 2 : ℝ) := by
    dsimp [qHeight, w]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
      Complex.ofReal_re, Complex.log_im, Complex.ofReal_im, mul_zero, sub_zero,
      Real.rpow_def_of_pos hpos_w]
  exact ⟨hq_re, hq_abs_arg, hlog_q, hq_norm, hq_ne⟩

private lemma tendsto_pHeight :
    Tendsto pHeight
      (𝓝[rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)] (ubRadius 1 : ℂ))
      (𝓝 ((2 / Real.sqrt 5 : ℝ) : ℂ)) := by
  set ρ : ℂ := (ubRadius 1 : ℂ)
  have hρ_val : ρ = ((1 / 5 : ℝ) : ℂ) := by dsimp [ρ]; rw [ubRadius_def]; push_cast; norm_num
  have hp_slit : 1 - ρ ∈ Complex.slitPlane := by
    rw [hρ_val]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hp_cont : ContinuousAt pHeight ρ :=
    (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const hp_slit).continuousAt
  have hp_ρ : pHeight ρ = ((2 / Real.sqrt 5 : ℝ) : ℂ) := by
    have h1 : 1 - ρ = ((4 / 5 : ℝ) : ℂ) := by rw [hρ_val]; push_cast; norm_num
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp [pHeight]
    rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by norm_num), Real.div_rpow (by norm_num) (by norm_num),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsq4]
  have h := hp_cont.tendsto.mono_left (nhdsWithin_le_nhds
    (s := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)))
  rwa [hp_ρ] at h

private lemma tendsto_height_basic_limits :
    let D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
    let ρ : ℂ := (ubRadius 1 : ℂ)
    Tendsto (fun z : ℂ ↦ ‖1 - z / ρ‖) (𝓝[D] ρ) (𝓝 0) ∧
      Tendsto qHeight (𝓝[D] ρ) (𝓝 0) ∧
      Tendsto (analyticUBParam 1) (𝓝[D] ρ) (𝓝 1) ∧
      Tendsto (fun z : ℂ ↦ heightRatio (analyticUBParam 1 z)) (𝓝[D] ρ) (𝓝 1) ∧
      Tendsto (fun z : ℂ ↦ (1 - analyticUBParam 1 z) / qHeight z) (𝓝[D] ρ)
        (𝓝 (Real.sqrt 5 : ℂ)) ∧
      Tendsto (fun z : ℂ ↦ (1 - heightRatio (analyticUBParam 1 z)) / qHeight z) (𝓝[D] ρ)
        (𝓝 ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ)) := by
  intro D ρ
  have hw_norm : Tendsto (fun z : ℂ ↦ ‖1 - z / ρ‖) (𝓝[D] ρ) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ ↦ ‖1 - z / ρ‖) ρ :=
      ((continuous_const.sub (continuous_id.div_const ρ)).norm).continuousAt
    have hv0 : ‖(1 : ℂ) - ρ / ρ‖ = 0 := by rw [div_self (ubRadius_ne_zero 1), sub_self, norm_zero]
    rw [← hv0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hq_zero : Tendsto qHeight (𝓝[D] ρ) (𝓝 0) := by
    have hr : Tendsto (fun z : ℂ ↦ ‖1 - z / ρ‖ ^ (1 / 2 : ℝ)) (𝓝[D] ρ) (𝓝 0) := by
      have h := hw_norm.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
      rwa [Real.zero_rpow (by norm_num)] at h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hr.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hzD
    exact (qHeight_sector_and_log hzD).2.2.2.1.symm
  have hp_lim : Tendsto pHeight (𝓝[D] ρ) (𝓝 ((2 / Real.sqrt 5 : ℝ) : ℂ)) := tendsto_pHeight
  have hp_ne : ((2 / Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpq_lim : Tendsto (fun z : ℂ ↦ pHeight z + qHeight z) (𝓝[D] ρ)
      (𝓝 ((2 / Real.sqrt 5 : ℝ) : ℂ)) := by simpa using hp_lim.add hq_zero
  have hv_lim : Tendsto (analyticUBParam 1) (𝓝[D] ρ) (𝓝 1) := by
    have hdiv := (show Tendsto (fun z : ℂ ↦ pHeight z - qHeight z) (𝓝[D] ρ)
      (𝓝 ((2 / Real.sqrt 5 : ℝ) : ℂ)) by simpa using hp_lim.sub hq_zero).div hpq_lim hp_ne
    rw [div_self hp_ne] at hdiv
    exact hdiv.congr fun z ↦ (analyticUBParam_one_eq_pHeight_qHeight z).symm
  have hlam_lim : Tendsto (fun z : ℂ ↦ heightRatio (analyticUBParam 1 z)) (𝓝[D] ρ) (𝓝 1) := by
    have h := (hv_lim.mul (hv_lim.add (tendsto_const_nhds (x := (2 : ℂ))))).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hv_lim.const_mul (2 : ℂ)))
      (by norm_num : (1 : ℂ) + 2 * 1 ≠ 0)
    have hval : (1 : ℂ) * (1 + 2) / (1 + 2 * 1) = 1 := by norm_num
    rw [hval] at h
    exact h.congr fun _ ↦ (heightRatio_def _).symm
  have hrat_v : Tendsto (fun z : ℂ ↦ (1 - analyticUBParam 1 z) / qHeight z) (𝓝[D] ρ)
      (𝓝 (Real.sqrt 5 : ℂ)) := by
    have hdiv := (tendsto_const_nhds (x := (2 : ℂ))).div hpq_lim hp_ne
    have hval : (2 : ℂ) / ((2 / Real.sqrt 5 : ℝ) : ℂ) = (Real.sqrt 5 : ℂ) := by
      have hs5 : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hs5]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hpq_lim.eventually (isOpen_ne.mem_nhds hp_ne)] with z hzD hpq_ne
    have hq_ne := (qHeight_sector_and_log hzD).2.2.2.2
    simp only [Pi.div_apply]
    rw [analyticUBParam_one_eq_pHeight_qHeight z]; field_simp [hpq_ne, hq_ne]; ring
  have hrat_lam : Tendsto (fun z : ℂ ↦ (1 - heightRatio (analyticUBParam 1 z)) / qHeight z)
      (𝓝[D] ρ) (𝓝 ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ)) := by
    have hfac := (((tendsto_const_nhds (x := (1 : ℂ))).add hv_lim).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hv_lim.const_mul (2 : ℂ)))
      (by norm_num : (1 : ℂ) + 2 * 1 ≠ 0)).mul hrat_v
    have hval : ((1 : ℂ) + 1) / (1 + 2 * 1) * (Real.sqrt 5 : ℂ) =
        ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at hfac
    refine hfac.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hzD
    have h12_ne := (norm_heightRatio_lt_one_on_delta hzD).1
    simp only [Pi.div_apply]
    rw [heightRatio_def, one_sub_div h12_ne, div_mul_div_comm, div_div]
    congr 1
    ring
  exact ⟨hw_norm, hq_zero, hv_lim, hlam_lim, hrat_v, hrat_lam⟩

private lemma tendsto_τHeight_and_sector :
    let D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
    let ρ : ℂ := (ubRadius 1 : ℂ)
    0 ≤ heightSubsectorAngle ∧ heightSubsectorAngle < Real.pi / 2 ∧
      Tendsto τHeight (𝓝[D] ρ) (𝓝 0) ∧
      Tendsto (fun z : ℂ ↦ τHeight z / (1 - heightRatio (analyticUBParam 1 z))) (𝓝[D] ρ) (𝓝 1) ∧
      Tendsto (fun z : ℂ ↦ τHeight z / qHeight z) (𝓝[D] ρ)
        (𝓝 ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ)) ∧
      ∀ᶠ z in 𝓝[D] ρ,
        0 < (τHeight z).re ∧ |(τHeight z).arg| ≤ heightSubsectorAngle ∧
        Complex.exp (-τHeight z) = heightRatio (analyticUBParam 1 z) ∧
        Complex.log (1 - heightRatio (analyticUBParam 1 z)) =
          Complex.log ((1 - heightRatio (analyticUBParam 1 z)) / qHeight z) +
            Complex.log (1 - z / ρ) / 2 := by
  intro D ρ
  obtain ⟨_, hq_zero, _, hlam_lim, _, hrat_lam⟩ := tendsto_height_basic_limits
  have hθ₁_nn : 0 ≤ heightSubsectorAngle := by
    dsimp [heightSubsectorAngle]; linarith [ubDeltaAngle_lt_pi_div_two 1, Real.pi_pos]
  have hθ₁_lt : heightSubsectorAngle < Real.pi / 2 := by
    dsimp [heightSubsectorAngle]; linarith [ubDeltaAngle_pos 1]
  have hθ_gap : 0 < heightSubsectorAngle - (Real.pi - ubDeltaAngle 1) / 2 := by
    dsimp [heightSubsectorAngle]; linarith [ubDeltaAngle_pos 1]
  let gLog : ℂ → ℂ := fun u ↦ -Complex.log (1 - u)
  let gSlope : ℂ → ℂ := dslope gLog 0
  have hg_diff : DifferentiableOn ℂ gLog (Metric.ball 0 1) := fun u hu ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hslit : 1 - u ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm u]))
    exact (((Complex.hasDerivAt_log hslit).comp u
      ((hasDerivAt_id u).const_sub (1 : ℂ))).neg.differentiableAt).differentiableWithinAt
  have hgSlope_an : AnalyticOnNhd ℂ gSlope (Metric.ball 0 1) :=
    (hg_diff.analyticOnNhd Metric.isOpen_ball).dslope 0
  have hgSlope0 : gSlope 0 = 1 := by
    rw [show gSlope 0 = deriv gLog 0 from dslope_same gLog 0]
    have hslit0 : (1 : ℂ) - 0 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
    have hd : HasDerivAt gLog (-((1 - 0)⁻¹ * -1)) 0 :=
      ((Complex.hasDerivAt_log hslit0).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ))).neg
    rw [hd.deriv]; norm_num
  have h1lam_zero : Tendsto (fun z : ℂ ↦ 1 - heightRatio (analyticUBParam 1 z))
      (𝓝[D] ρ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hlam_lim
  have hgSlope_lim : Tendsto (fun z : ℂ ↦ gSlope (1 - heightRatio (analyticUBParam 1 z)))
      (𝓝[D] ρ) (𝓝 1) := by
    have h := (hgSlope_an 0 (Metric.mem_ball_self zero_lt_one)).continuousAt.tendsto.comp
      h1lam_zero
    rwa [Function.comp_def, hgSlope0] at h
  have hc_pos : 0 < 2 * Real.sqrt 5 / 3 := by positivity
  have hc_ne : ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hτ_div_1lam : Tendsto (fun z : ℂ ↦ τHeight z / (1 - heightRatio (analyticUBParam 1 z)))
      (𝓝[D] ρ) (𝓝 1) := by
    refine hgSlope_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hrat_lam.eventually (isOpen_ne.mem_nhds hc_ne)] with z hzD hr_ne
    have h1_ne : 1 - heightRatio (analyticUBParam 1 z) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hr_ne; exact hr_ne rfl
    dsimp [gSlope, gLog, τHeight]
    rw [dslope_of_ne _ h1_ne, slope_def_field]
    simp [sub_sub_cancel]
  have hτ_div_q : Tendsto (fun z : ℂ ↦ τHeight z / qHeight z) (𝓝[D] ρ)
      (𝓝 ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ)) := by
    have hm := (hτ_div_1lam.mul hrat_lam)
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      hrat_lam.eventually (isOpen_ne.mem_nhds hc_ne)] with z hzD hr_ne
    have hq_ne := (qHeight_sector_and_log hzD).2.2.2.2
    have h1_ne : 1 - heightRatio (analyticUBParam 1 z) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hr_ne; exact hr_ne rfl
    field_simp [hq_ne, h1_ne]
  have hτ_zero : Tendsto τHeight (𝓝[D] ρ) (𝓝 0) := by
    have hm := hτ_div_q.mul hq_zero
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hzD
    exact div_mul_cancel₀ _ (qHeight_sector_and_log hzD).2.2.2.2
  have hc_slit : ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hc_pos]))
  have harg_c : (((2 * Real.sqrt 5 / 3 : ℝ) : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hc_pos.le
  have harg_τq : Tendsto (fun z : ℂ ↦ |(τHeight z / qHeight z).arg|) (𝓝[D] ρ) (𝓝 0) := by
    have hc_arg : ContinuousAt (fun w : ℂ ↦ |w.arg|) ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) :=
      continuous_abs.continuousAt.comp (Complex.continuousAt_arg hc_slit)
    have h := hc_arg.tendsto.comp hτ_div_q
    rwa [Function.comp_def, harg_c, abs_zero] at h
  have harg_lq : Tendsto (fun z : ℂ ↦ |((1 - heightRatio (analyticUBParam 1 z)) / qHeight z).arg|)
      (𝓝[D] ρ) (𝓝 0) := by
    have hc_arg : ContinuousAt (fun w : ℂ ↦ |w.arg|) ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) :=
      continuous_abs.continuousAt.comp (Complex.continuousAt_arg hc_slit)
    have h := hc_arg.tendsto.comp hrat_lam
    rwa [Function.comp_def, harg_c, abs_zero] at h
  refine ⟨hθ₁_nn, hθ₁_lt, hτ_zero, hτ_div_1lam, hτ_div_q, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hτ_div_q.eventually (isOpen_ne.mem_nhds hc_ne),
    hrat_lam.eventually (isOpen_ne.mem_nhds hc_ne),
    hlam_lim.eventually (isOpen_ne.mem_nhds one_ne_zero),
    harg_τq.eventually (gt_mem_nhds hθ_gap),
    harg_lq.eventually (gt_mem_nhds hθ_gap)] with z hzD hτq_ne hlq_ne hlam_ne hτq_arg hlq_arg
  obtain ⟨_, hq_arg, hlog_q, _, hq_ne⟩ := qHeight_sector_and_log hzD
  have hlt_pi : heightSubsectorAngle < Real.pi := hθ₁_lt.trans (half_lt_self Real.pi_pos)
  have hmul_τ : qHeight z * (τHeight z / qHeight z) = τHeight z := mul_div_cancel₀ _ hq_ne
  have hsum_τ : |(qHeight z).arg + (τHeight z / qHeight z).arg| ≤ heightSubsectorAngle :=
    (abs_add_le _ _).trans
      (by linarith [hq_arg, show |(τHeight z / qHeight z).arg| < _ from hτq_arg])
  have hlog_mul_τ := Complex.log_mul hq_ne hτq_ne
    ⟨by linarith [(abs_le.mp hsum_τ).1], (abs_le.mp hsum_τ).2.trans hlt_pi.le⟩
  rw [hmul_τ] at hlog_mul_τ
  have hτ_arg : |(τHeight z).arg| ≤ heightSubsectorAngle := by
    rw [← Complex.log_im, hlog_mul_τ, Complex.add_im, Complex.log_im, Complex.log_im]
    exact hsum_τ
  have hτ_ne : τHeight z ≠ 0 := by rw [← hmul_τ]; exact mul_ne_zero hq_ne hτq_ne
  have hτ_re : 0 < (τHeight z).re :=
    (Complex.abs_arg_lt_pi_div_two_iff.mp (hτ_arg.trans_lt hθ₁_lt)).resolve_right hτ_ne
  have hexp_τ : Complex.exp (-τHeight z) = heightRatio (analyticUBParam 1 z) := by
    dsimp [τHeight]; rw [neg_neg, Complex.exp_log hlam_ne]
  have hmul_l : qHeight z * ((1 - heightRatio (analyticUBParam 1 z)) / qHeight z) =
      1 - heightRatio (analyticUBParam 1 z) := mul_div_cancel₀ _ hq_ne
  have hsum_l : |(qHeight z).arg + ((1 - heightRatio (analyticUBParam 1 z)) / qHeight z).arg| ≤
      heightSubsectorAngle :=
    (abs_add_le _ _).trans
      (by linarith [hq_arg, show |(_ / qHeight z).arg| < _ from hlq_arg])
  have hlog_mul_l := Complex.log_mul hq_ne hlq_ne
    ⟨by linarith [(abs_le.mp hsum_l).1], (abs_le.mp hsum_l).2.trans hlt_pi.le⟩
  rw [hmul_l, hlog_q, add_comm] at hlog_mul_l
  exact ⟨hτ_re, hτ_arg, hexp_τ, hlog_mul_l⟩

private lemma heightTailTerm_sub_swapped_eq (m : ℕ) (v : ℂ)
    (h12_ne : 1 + 2 * v ≠ 0)
    (hd1_ne : 1 - v ^ 2 * heightRatio v ^ m ≠ 0)
    (hd2_ne : 1 - heightRatio v ^ (m + 3) ≠ 0) :
    (1 - v ^ 2) * v * heightRatio v ^ m / (1 - v ^ 2 * heightRatio v ^ m) -
        (1 - v ^ 2) * v * (heightRatio v ^ m / (1 - heightRatio v ^ (m + 3))) =
      ((1 - v) ^ 4 * (1 + v) ^ 2 * v ^ 3 / (1 + 2 * v) ^ 3) *
        (heightRatio v ^ m * heightRatio v ^ m) /
        ((1 - v ^ 2 * heightRatio v ^ m) * (1 - heightRatio v ^ (m + 3))) := by
  have h12_3 : (1 + 2 * v) ^ 3 ≠ 0 := pow_ne_zero 3 h12_ne
  have hlam_cube : v ^ 2 - heightRatio v ^ 3 =
      v ^ 2 * (1 - v) ^ 3 * (1 + v) / (1 + 2 * v) ^ 3 := by
    rw [heightRatio_def, div_pow, eq_div_iff h12_3, sub_mul, div_mul_cancel₀ _ h12_3]
    ring
  rw [← mul_div_assoc ((1 - v ^ 2) * v), div_sub_div _ _ hd1_ne hd2_ne]
  congr 1
  have hnum_eq : (1 - v ^ 2) * v * heightRatio v ^ m * (1 - heightRatio v ^ (m + 3)) -
      (1 - v ^ 2 * heightRatio v ^ m) * ((1 - v ^ 2) * v * heightRatio v ^ m) =
      (1 - v ^ 2) * v * (v ^ 2 - heightRatio v ^ 3) *
        (heightRatio v ^ m * heightRatio v ^ m) := by
    rw [pow_add]; ring
  rw [hnum_eq, hlam_cube]
  congr 1
  rw [← mul_div_assoc]
  congr 1
  ring

private lemma one_sub_norm_heightRatio_ge {z : ℂ} {c_q c_v : ℝ}
    (hzD : z ∈ rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1))
    (hcq_def : c_q = Real.cos ((Real.pi - ubDeltaAngle 1) / 2))
    (hcv_def : c_v = c_q / (2 * Real.sqrt 5))
    (hcq_pos : 0 < c_q) (hcv_pos : 0 < c_v)
    (hp_re : 1 / Real.sqrt 5 ≤ (pHeight z).re)
    (hp_im : |(pHeight z).im| ≤ c_v)
    (hpq_le : ‖pHeight z + qHeight z‖ ≤ 2)
    (hv_re : 0 ≤ (analyticUBParam 1 z).re)
    (h12_le4 : ‖1 + 2 * analyticUBParam 1 z‖ ≤ 4) :
    c_v * ‖qHeight z‖ ≤ 1 - ‖analyticUBParam 1 z‖ ^ 2 ∧
      (c_v / 32) * ‖qHeight z‖ ≤ 1 - ‖heightRatio (analyticUBParam 1 z)‖ := by
  obtain ⟨hq_re_pos, hq_arg, _, _, hq_ne⟩ := qHeight_sector_and_log hzD
  have hq_pos : 0 < ‖qHeight z‖ := norm_pos_iff.mpr hq_ne
  obtain ⟨h12_ne, hlam_lt⟩ := norm_heightRatio_lt_one_on_delta hzD
  have hq_re_ge : c_q * ‖qHeight z‖ ≤ (qHeight z).re := by
    have hc : c_q ≤ Real.cos |(qHeight z).arg| := by
      rw [hcq_def]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, hq_arg.trans (by linarith [ubDeltaAngle_pos 1, Real.pi_pos])⟩
        ⟨by linarith [ubDeltaAngle_lt_pi_div_two 1, Real.pi_pos],
          by linarith [ubDeltaAngle_pos 1, Real.pi_pos]⟩ hq_arg
    rwa [Real.cos_abs, Complex.cos_arg hq_ne, le_div_iff₀ hq_pos] at hc
  have h1v2_ge : c_v * ‖qHeight z‖ ≤ 1 - ‖analyticUBParam 1 z‖ ^ 2 := by
    have hpq_re_pos : 0 < (pHeight z + qHeight z).re := by
      rw [Complex.add_re]; linarith [show (0 : ℝ) < 1 / Real.sqrt 5 by positivity]
    have hpq_pos : 0 < ‖pHeight z + qHeight z‖ ^ 2 :=
      sq_pos_of_pos (lt_of_lt_of_le hpq_re_pos (Complex.re_le_norm _))
    have hpar : ‖pHeight z + qHeight z‖ ^ 2 - ‖pHeight z - qHeight z‖ ^ 2 =
        4 * ((pHeight z).re * (qHeight z).re + (pHeight z).im * (qHeight z).im) := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
        Complex.add_im, Complex.sub_im]
      ring
    have him_ge : -(c_v * ‖qHeight z‖) ≤ (pHeight z).im * (qHeight z).im := by
      have h1 : -|(pHeight z).im * (qHeight z).im| ≤ (pHeight z).im * (qHeight z).im :=
        neg_abs_le _
      have h2 : |(pHeight z).im * (qHeight z).im| ≤ c_v * ‖qHeight z‖ := by
        rw [abs_mul]
        exact mul_le_mul hp_im (Complex.abs_im_le_norm _) (abs_nonneg _) hcv_pos.le
      linarith
    have hre_ge : 2 * c_v * ‖qHeight z‖ ≤ (pHeight z).re * (qHeight z).re := by
      have h1 : (1 / Real.sqrt 5) * (c_q * ‖qHeight z‖) ≤ (pHeight z).re * (qHeight z).re :=
        mul_le_mul hp_re hq_re_ge (mul_nonneg hcq_pos.le hq_pos.le)
          ((by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 5).trans hp_re)
      have heq : (1 / Real.sqrt 5) * (c_q * ‖qHeight z‖) = 2 * c_v * ‖qHeight z‖ := by
        rw [hcv_def]; ring
      linarith
    have h1v2_eq : 1 - ‖analyticUBParam 1 z‖ ^ 2 =
        (‖pHeight z + qHeight z‖ ^ 2 - ‖pHeight z - qHeight z‖ ^ 2) /
          ‖pHeight z + qHeight z‖ ^ 2 := by
      rw [analyticUBParam_one_eq_pHeight_qHeight z, norm_div, div_pow, one_sub_div hpq_pos.ne']
    rw [h1v2_eq, le_div_iff₀ hpq_pos]
    have hpq_sq_le : ‖pHeight z + qHeight z‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (pHeight z + qHeight z)]
    nlinarith [mul_nonneg hcv_pos.le hq_pos.le]
  refine ⟨h1v2_ge, ?_⟩
  have hdiff_sq : ‖1 + 2 * analyticUBParam 1 z‖ ^ 2 -
      ‖analyticUBParam 1 z * (analyticUBParam 1 z + 2)‖ ^ 2 =
      (1 - ‖analyticUBParam 1 z‖ ^ 2) *
        (1 + ‖analyticUBParam 1 z‖ ^ 2 + 4 * (analyticUBParam 1 z).re) := by
    rw [norm_mul, mul_pow, two_mul, show (2 : ℂ) = 1 + 1 by norm_num]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have hquad_ge1 : 1 ≤ 1 + ‖analyticUBParam 1 z‖ ^ 2 + 4 * (analyticUBParam 1 z).re := by
    nlinarith [hv_re, sq_nonneg ‖analyticUBParam 1 z‖]
  have hden_le16 : ‖1 + 2 * analyticUBParam 1 z‖ ^ 2 ≤ 16 := by
    nlinarith [norm_nonneg (1 + 2 * analyticUBParam 1 z), h12_le4]
  have hden_pos : 0 < ‖1 + 2 * analyticUBParam 1 z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr h12_ne)
  have h1lam2_eq : 1 - ‖heightRatio (analyticUBParam 1 z)‖ ^ 2 =
      (‖1 + 2 * analyticUBParam 1 z‖ ^ 2 -
        ‖analyticUBParam 1 z * (analyticUBParam 1 z + 2)‖ ^ 2) /
        ‖1 + 2 * analyticUBParam 1 z‖ ^ 2 := by
    rw [heightRatio_def, norm_div, div_pow, one_sub_div hden_pos.ne']
  have h1lam2_ge : (1 - ‖analyticUBParam 1 z‖ ^ 2) / 16 ≤
      1 - ‖heightRatio (analyticUBParam 1 z)‖ ^ 2 := by
    rw [h1lam2_eq, hdiff_sq, div_le_div_iff₀ (by norm_num) hden_pos]
    have h1v2_nn : 0 ≤ 1 - ‖analyticUBParam 1 z‖ ^ 2 := by linarith [mul_pos hcv_pos hq_pos]
    nlinarith
  have h2_le : 1 - ‖heightRatio (analyticUBParam 1 z)‖ ^ 2 ≤
      2 * (1 - ‖heightRatio (analyticUBParam 1 z)‖) := by
    nlinarith [norm_nonneg (heightRatio (analyticUBParam 1 z)), hlam_lt]
  linarith

private lemma norm_analyticHeightTailSum_sub_swapped_le {z : ℂ} {c_v : ℝ}
    (hzD : z ∈ rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1))
    (hcv_pos : 0 < c_v)
    (hq_pos : 0 < ‖qHeight z‖)
    (hv_le2 : ‖analyticUBParam 1 z‖ ≤ 2)
    (h1v_le3 : ‖1 + analyticUBParam 1 z‖ ≤ 3)
    (h12_ge2 : 2 ≤ ‖1 + 2 * analyticUBParam 1 z‖)
    (h1v_q : ‖1 - analyticUBParam 1 z‖ ≤ 3 * ‖qHeight z‖)
    (h1v2_ge : c_v * ‖qHeight z‖ ≤ 1 - ‖analyticUBParam 1 z‖ ^ 2)
    (h1lam_ge : (c_v / 32) * ‖qHeight z‖ ≤ 1 - ‖heightRatio (analyticUBParam 1 z)‖) :
    ‖analyticHeightTailSum z -
        (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
          ∑' m : ℕ, heightRatio (analyticUBParam 1 z) ^ m /
            (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3))‖ ≤
      (729 * 32 ^ 2 / c_v ^ 3) * ‖qHeight z‖ := by
  obtain ⟨h12_ne, hlam_lt⟩ := norm_heightRatio_lt_one_on_delta hzD
  have hs1 := summable_analyticHeightTailTerm hzD
  have hs2 : Summable fun m : ℕ ↦ heightRatio (analyticUBParam 1 z) ^ m /
      (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hlam_lt).div_const
      (1 - ‖heightRatio (analyticUBParam 1 z)‖)) fun m ↦ ?_
    rw [norm_div, norm_pow]
    have hden : 1 - ‖heightRatio (analyticUBParam 1 z)‖ ≤
        ‖1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (heightRatio (analyticUBParam 1 z) ^ (m + 3))
      rw [norm_one, norm_pow] at htri
      linarith [pow_le_of_le_one (norm_nonneg _) hlam_lt.le (by omega : m + 3 ≠ 0)]
    exact div_le_div₀ (pow_nonneg (norm_nonneg _) _) le_rfl (by linarith [hlam_lt]) hden
  rw [analyticHeightTailSum_def, ← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left _)]
  have hpre_le : ‖(1 - analyticUBParam 1 z) ^ 4 * (1 + analyticUBParam 1 z) ^ 2 *
      analyticUBParam 1 z ^ 3 / (1 + 2 * analyticUBParam 1 z) ^ 3‖ ≤ 729 * ‖qHeight z‖ ^ 4 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
    have h1 : ‖1 - analyticUBParam 1 z‖ ^ 4 ≤ (3 * ‖qHeight z‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) h1v_q 4
    have h2 : ‖1 + analyticUBParam 1 z‖ ^ 2 ≤ 9 := by
      nlinarith [norm_nonneg (1 + analyticUBParam 1 z), h1v_le3]
    have h3 : ‖analyticUBParam 1 z‖ ^ 3 ≤ 8 := by
      calc ‖analyticUBParam 1 z‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hv_le2 3
        _ = 8 := by norm_num
    have h4 : (8 : ℝ) ≤ ‖1 + 2 * analyticUBParam 1 z‖ ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ ‖1 + 2 * analyticUBParam 1 z‖ ^ 3 := pow_le_pow_left₀ zero_le_two h12_ge2 3
    rw [div_le_iff₀ (by linarith)]
    have hprod : ‖1 - analyticUBParam 1 z‖ ^ 4 *
        (‖1 + analyticUBParam 1 z‖ ^ 2 * ‖analyticUBParam 1 z‖ ^ 3) ≤
        (3 * ‖qHeight z‖) ^ 4 * (9 * 8) :=
      mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity))
        (by positivity) (by positivity)
    nlinarith [pow_nonneg hq_pos.le 4]
  have hterm_bd : ∀ m : ℕ, ‖analyticHeightTailTerm m z -
      (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
        (heightRatio (analyticUBParam 1 z) ^ m /
          (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)))‖ ≤
      (729 * 32 / c_v ^ 2) * ‖qHeight z‖ ^ 2 * ‖heightRatio (analyticUBParam 1 z)‖ ^ m := by
    intro m
    have hd1_ge : c_v * ‖qHeight z‖ ≤
        ‖1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ := by
      have htri := norm_sub_norm_le (1 : ℂ)
        (analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m)
      have hle : ‖analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ ≤
          ‖analyticUBParam 1 z‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hlam_lt.le)
      rw [norm_one] at htri; linarith
    have hd2_ge : (c_v / 32) * ‖qHeight z‖ ≤
        ‖1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (heightRatio (analyticUBParam 1 z) ^ (m + 3))
      rw [norm_one, norm_pow] at htri
      linarith [pow_le_of_le_one (norm_nonneg _) hlam_lt.le (by omega : m + 3 ≠ 0)]
    have hd1_ne : 1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hcv_pos hq_pos) hd1_ge)
    have hd2_ne : 1 - heightRatio (analyticUBParam 1 z) ^ (m + 3) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hd2_ge)
    have halg : analyticHeightTailTerm m z -
        (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
          (heightRatio (analyticUBParam 1 z) ^ m /
            (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3))) =
        ((1 - analyticUBParam 1 z) ^ 4 * (1 + analyticUBParam 1 z) ^ 2 *
            analyticUBParam 1 z ^ 3 / (1 + 2 * analyticUBParam 1 z) ^ 3) *
          (heightRatio (analyticUBParam 1 z) ^ m * heightRatio (analyticUBParam 1 z) ^ m) /
          ((1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m) *
            (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3))) := by
      rw [analyticHeightTailTerm_def]
      exact heightTailTerm_sub_swapped_eq m (analyticUBParam 1 z) h12_ne hd1_ne hd2_ne
    have hlam2_le :
        ‖heightRatio (analyticUBParam 1 z) ^ m * heightRatio (analyticUBParam 1 z) ^ m‖ ≤
          ‖heightRatio (analyticUBParam 1 z)‖ ^ m := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) hlam_lt.le)
    have hden_prod : (c_v ^ 2 / 32) * ‖qHeight z‖ ^ 2 ≤
        ‖1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ *
          ‖1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)‖ := by
      calc (c_v ^ 2 / 32) * ‖qHeight z‖ ^ 2
        _ = (c_v * ‖qHeight z‖) * ((c_v / 32) * ‖qHeight z‖) := by ring
        _ ≤ ‖1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ *
              ‖1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)‖ :=
            mul_le_mul hd1_ge hd2_ge (by positivity) (by positivity)
    calc ‖analyticHeightTailTerm m z -
            (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
              (heightRatio (analyticUBParam 1 z) ^ m /
                (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)))‖
      _ = ‖(1 - analyticUBParam 1 z) ^ 4 * (1 + analyticUBParam 1 z) ^ 2 *
              analyticUBParam 1 z ^ 3 / (1 + 2 * analyticUBParam 1 z) ^ 3‖ *
            ‖heightRatio (analyticUBParam 1 z) ^ m * heightRatio (analyticUBParam 1 z) ^ m‖ /
            (‖1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m‖ *
              ‖1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)‖) := by
          rw [halg, norm_div,
            norm_mul ((1 - analyticUBParam 1 z) ^ 4 * (1 + analyticUBParam 1 z) ^ 2 *
              analyticUBParam 1 z ^ 3 / (1 + 2 * analyticUBParam 1 z) ^ 3),
            norm_mul (1 - analyticUBParam 1 z ^ 2 * heightRatio (analyticUBParam 1 z) ^ m)]
      _ ≤ (729 * ‖qHeight z‖ ^ 4 * ‖heightRatio (analyticUBParam 1 z)‖ ^ m) /
            ((c_v ^ 2 / 32) * ‖qHeight z‖ ^ 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hpre_le hlam2_le (norm_nonneg _) (by positivity))
            (by positivity) hden_prod
      _ = (729 * 32 / c_v ^ 2) * ‖qHeight z‖ ^ 2 *
            ‖heightRatio (analyticUBParam 1 z)‖ ^ m := by
          field_simp [hcv_pos.ne', hq_pos.ne']
  have hsum_maj : Summable fun m : ℕ ↦
      (729 * 32 / c_v ^ 2) * ‖qHeight z‖ ^ 2 * ‖heightRatio (analyticUBParam 1 z)‖ ^ m :=
    (summable_geometric_of_lt_one (norm_nonneg _) hlam_lt).mul_left _
  have hsum_norm : Summable fun m : ℕ ↦
      ‖analyticHeightTailTerm m z -
        (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
          (heightRatio (analyticUBParam 1 z) ^ m /
            (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)))‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd hsum_maj
  calc ‖∑' m : ℕ, (analyticHeightTailTerm m z -
        (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
          (heightRatio (analyticUBParam 1 z) ^ m /
            (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3))))‖
    _ ≤ ∑' m : ℕ, ‖analyticHeightTailTerm m z -
          (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
            (heightRatio (analyticUBParam 1 z) ^ m /
              (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)))‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, (729 * 32 / c_v ^ 2) * ‖qHeight z‖ ^ 2 *
          ‖heightRatio (analyticUBParam 1 z)‖ ^ m :=
        hsum_norm.tsum_le_tsum hterm_bd hsum_maj
    _ = (729 * 32 / c_v ^ 2) * ‖qHeight z‖ ^ 2 *
          (1 - ‖heightRatio (analyticUBParam 1 z)‖)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hlam_lt]
    _ ≤ (729 * 32 / c_v ^ 2) * ‖qHeight z‖ ^ 2 * ((c_v / 32) * ‖qHeight z‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1lam_ge) (by positivity)
    _ = (729 * 32 ^ 2 / c_v ^ 3) * ‖qHeight z‖ := by
        field_simp [hcv_pos.ne', hq_pos.ne']

private lemma tendsto_height_swap_sum :
    Tendsto (fun z : ℂ ↦
      analyticHeightTailSum z -
        (1 - analyticUBParam 1 z ^ 2) * analyticUBParam 1 z *
          ∑' m : ℕ, heightRatio (analyticUBParam 1 z) ^ m /
            (1 - heightRatio (analyticUBParam 1 z) ^ (m + 3)))
      (𝓝[rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)] (ubRadius 1 : ℂ))
      (𝓝 0) := by
  let D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  let ρ : ℂ := (ubRadius 1 : ℂ)
  obtain ⟨_, hq_zero, hv_lim, _, hrat_v, _⟩ := tendsto_height_basic_limits
  have hp_lim : Tendsto pHeight (𝓝[D] ρ) (𝓝 ((2 / Real.sqrt 5 : ℝ) : ℂ)) := tendsto_pHeight
  let c_q : ℝ := Real.cos ((Real.pi - ubDeltaAngle 1) / 2)
  have hcq_pos : 0 < c_q := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [ubDeltaAngle_lt_pi_div_two 1, Real.pi_pos], by linarith [ubDeltaAngle_pos 1]⟩
  let c_v : ℝ := c_q / (2 * Real.sqrt 5)
  have hcv_pos : 0 < c_v := div_pos hcq_pos (by positivity)
  have hp_re_ev : ∀ᶠ z in 𝓝[D] ρ, 1 / Real.sqrt 5 ≤ (pHeight z).re := by
    have hgt : 1 / Real.sqrt 5 < (((2 / Real.sqrt 5 : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]; exact div_lt_div_of_pos_right one_lt_two (by positivity)
    exact ((Complex.continuous_re.continuousAt.tendsto.comp hp_lim).eventually
      (lt_mem_nhds hgt)).mono fun _ h ↦ h.le
  have hp_im_ev : ∀ᶠ z in 𝓝[D] ρ, |(pHeight z).im| ≤ c_v := by
    have hlt : |(((2 / Real.sqrt 5 : ℝ) : ℂ)).im| < c_v := by simp [hcv_pos]
    exact ((continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.comp hp_lim
      |>.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hpq_norm_ev : ∀ᶠ z in 𝓝[D] ρ, ‖pHeight z + qHeight z‖ ≤ 2 := by
    have hlt : ‖((2 / Real.sqrt 5 : ℝ) : ℂ) + 0‖ < 2 := by
      rw [add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < Real.sqrt 5 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp, Real.sqrt_lt_sqrt_iff zero_le_one]; norm_num
      linarith
    exact ((hp_lim.add hq_zero).norm.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hv_re_ev : ∀ᶠ z in 𝓝[D] ρ, 0 ≤ (analyticUBParam 1 z).re ∧
      ‖analyticUBParam 1 z‖ ≤ 2 ∧ ‖1 + analyticUBParam 1 z‖ ≤ 3 ∧
      2 ≤ ‖1 + 2 * analyticUBParam 1 z‖ ∧ ‖1 + 2 * analyticUBParam 1 z‖ ≤ 4 := by
    have h12 : Tendsto (fun z : ℂ ↦ ‖1 + 2 * analyticUBParam 1 z‖) (𝓝[D] ρ) (𝓝 3) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ))).add (hv_lim.const_mul (2 : ℂ))).norm
      have h3 : ‖(1 : ℂ) + 2 * 1‖ = 3 := by norm_num
      rwa [h3] at h
    have h11 : Tendsto (fun z : ℂ ↦ ‖1 + analyticUBParam 1 z‖) (𝓝[D] ρ) (𝓝 2) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ))).add hv_lim).norm
      have h2 : ‖(1 : ℂ) + 1‖ = 2 := by norm_num
      rwa [h2] at h
    filter_upwards [(Complex.continuous_re.continuousAt.tendsto.comp hv_lim).eventually
        (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)),
      hv_lim.norm.eventually (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2)),
      h11.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
      h12.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
      h12.eventually (gt_mem_nhds (by norm_num : (3 : ℝ) < 4))] with z h1 h2 h3 h4 h5
    exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le⟩
  have h1v_q_ev : ∀ᶠ z in 𝓝[D] ρ, ‖1 - analyticUBParam 1 z‖ ≤ 3 * ‖qHeight z‖ := by
    have hlt : ‖(Real.sqrt 5 : ℂ)‖ < 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact sqrt_five_lt_three
    filter_upwards [self_mem_nhdsWithin, hrat_v.norm.eventually (gt_mem_nhds hlt)] with z hzD h
    have hq_pos : 0 < ‖qHeight z‖ := norm_pos_iff.mpr (qHeight_sector_and_log hzD).2.2.2.2
    rw [norm_div, div_lt_iff₀ hq_pos] at h
    exact h.le
  have hmaj_zero : Tendsto (fun z : ℂ ↦ (729 * 32 ^ 2 / c_v ^ 3) * ‖qHeight z‖)
      (𝓝[D] ρ) (𝓝 0) := by
    simpa using hq_zero.norm.const_mul (729 * 32 ^ 2 / c_v ^ 3)
  refine squeeze_zero_norm' ?_ hmaj_zero
  filter_upwards [self_mem_nhdsWithin, hp_re_ev, hp_im_ev, hpq_norm_ev, hv_re_ev, h1v_q_ev]
    with z hzD hp_re hp_im hpq_le hv_bds h1v_le
  have hq_pos : 0 < ‖qHeight z‖ := norm_pos_iff.mpr (qHeight_sector_and_log hzD).2.2.2.2
  obtain ⟨h1v2_ge, h1lam_ge⟩ := one_sub_norm_heightRatio_ge hzD rfl rfl hcq_pos hcv_pos
    hp_re hp_im hpq_le hv_bds.1 hv_bds.2.2.2.2
  exact norm_analyticHeightTailSum_sub_swapped_le hzD hcv_pos hq_pos hv_bds.2.1 hv_bds.2.2.1
    hv_bds.2.2.2.1 h1v_le h1v2_ge h1lam_ge

private lemma tendsto_height_peel :
    Tendsto (fun z : ℂ ↦
      analyticHeightTailSum z -
        (analyticUBParam 1 z * (1 + 2 * analyticUBParam 1 z) /
            heightRatio (analyticUBParam 1 z) ^ 3) *
          (1 - heightRatio (analyticUBParam 1 z)) *
          ∑' k : ℕ, heightRatio (analyticUBParam 1 z) ^ (k + 1) /
            (1 - heightRatio (analyticUBParam 1 z) ^ (k + 1)))
      (𝓝[rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)] (ubRadius 1 : ℂ))
      (𝓝 ((-(9 / 2) : ℝ) : ℂ)) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  set ρ : ℂ := (ubRadius 1 : ℂ)
  obtain ⟨_, _, hv_lim, hlam_lim, _, hrat_lam⟩ := tendsto_height_basic_limits
  have hpeel_lim : Tendsto (fun z : ℂ ↦
      -(analyticUBParam 1 z * (1 + 2 * analyticUBParam 1 z) /
          heightRatio (analyticUBParam 1 z) ^ 3) *
        (heightRatio (analyticUBParam 1 z) +
          heightRatio (analyticUBParam 1 z) ^ 2 /
            (1 + heightRatio (analyticUBParam 1 z))))
      (𝓝[D] ρ) (𝓝 ((-(9 / 2) : ℝ) : ℂ)) := by
    have h1 := ((hv_lim.mul ((tendsto_const_nhds (x := (1 : ℂ))).add
      (hv_lim.const_mul (2 : ℂ)))).div
      (hlam_lim.pow 3) (by norm_num : (1 : ℂ) ^ 3 ≠ 0)).neg.mul
      (hlam_lim.add ((hlam_lim.pow 2).div
        ((tendsto_const_nhds (x := (1 : ℂ))).add hlam_lim)
        (by norm_num : (1 : ℂ) + 1 ≠ 0)))
    have hval : -((1 : ℂ) * (1 + 2 * 1) / 1 ^ 3) * (1 + 1 ^ 2 / (1 + 1)) =
        ((-(9 / 2) : ℝ) : ℂ) := by push_cast; norm_num
    rw [hval] at h1
    exact h1
  have hsum := tendsto_height_swap_sum.add hpeel_lim
  rw [zero_add] at hsum
  have hc_ne : ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1lam_add_lim : Tendsto (fun z : ℂ ↦ 1 + heightRatio (analyticUBParam 1 z))
      (𝓝[D] ρ) (𝓝 2) := by
    have h := tendsto_const_nhds (x := (1 : ℂ)).add hlam_lim
    have h2 : (1 : ℂ) + 1 = 2 := by norm_num
    rwa [h2] at h
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hlam_lim.eventually (isOpen_ne.mem_nhds one_ne_zero),
    h1lam_add_lim.eventually (isOpen_ne.mem_nhds two_ne_zero),
    hrat_lam.eventually (isOpen_ne.mem_nhds hc_ne)] with z hzD hlam_ne h1add_ne hrat_ne
  set v := analyticUBParam 1 z
  set lam := heightRatio v
  obtain ⟨h12_ne, hlam_lt⟩ := norm_heightRatio_lt_one_on_delta hzD
  have h1sub_ne : 1 - lam ≠ 0 := fun h0 ↦ by
    dsimp [lam, v] at h0; rw [h0, zero_div] at hrat_ne; exact hrat_ne rfl
  have h1sub_sq_ne : 1 - lam ^ 2 ≠ 0 := by
    have hfac : 1 - lam ^ 2 = (1 - lam) * (1 + lam) := by ring
    rw [hfac]; exact mul_ne_zero h1sub_ne h1add_ne
  have hs_k : Summable fun k : ℕ ↦ lam ^ (k + 1) / (1 - lam ^ (k + 1)) := by
    refine .of_norm_bounded (((summable_geometric_of_lt_one (norm_nonneg lam) hlam_lt).mul_left
      ‖lam‖).div_const (1 - ‖lam‖)) fun k ↦ ?_
    rw [norm_div, norm_pow, pow_succ']
    have hden : 1 - ‖lam‖ ≤ ‖1 - lam ^ (k + 1)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (lam ^ (k + 1))
      rw [norm_one, norm_pow] at htri
      linarith [pow_le_of_le_one (norm_nonneg lam) hlam_lt.le (by omega : k + 1 ≠ 0)]
    exact div_le_div₀ (by positivity) le_rfl (by linarith) hden
  have hsplit := hs_k.sum_add_tsum_nat_add 2
  have hfin2 : (∑ k ∈ Finset.range 2, lam ^ (k + 1) / (1 - lam ^ (k + 1))) =
      lam / (1 - lam) + lam ^ 2 / (1 - lam ^ 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  have htail3 : (∑' m : ℕ, lam ^ (m + 2 + 1) / (1 - lam ^ (m + 2 + 1))) =
      lam ^ 3 * ∑' m : ℕ, lam ^ m / (1 - lam ^ (m + 3)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show m + 2 + 1 = m + 3 by omega, ← mul_div_assoc, ← pow_add, add_comm 3 m]
  rw [hfin2, htail3] at hsplit
  have h1v2_eq : 1 - v ^ 2 = (1 + 2 * v) * (1 - lam) := by
    dsimp [lam, v]
    rw [heightRatio_def, one_sub_div h12_ne, mul_div_cancel₀ _ h12_ne]
    ring
  have hlam3_ne : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam_ne
  change (analyticHeightTailSum z - (1 - v ^ 2) * v * ∑' m : ℕ, lam ^ m / (1 - lam ^ (m + 3))) +
      (-(v * (1 + 2 * v) / lam ^ 3) * (lam + lam ^ 2 / (1 + lam))) =
    analyticHeightTailSum z - (v * (1 + 2 * v) / lam ^ 3) * (1 - lam) *
      ∑' k : ℕ, lam ^ (k + 1) / (1 - lam ^ (k + 1))
  rw [← hsplit, h1v2_eq]
  field_simp [hlam3_ne, h1sub_ne, h1add_ne, h1sub_sq_ne]
  ring

private lemma rpow_half_mul_abs_log_le {x : ℝ} (hx_pos : 0 < x) (hx_lt1 : x < 1) :
    x ^ (1 / 2 : ℝ) * |Real.log x| ≤ 4 * x ^ (1 / 4 : ℝ) := by
  rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx_lt1.le)]
  let y := (x⁻¹) ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (inv_pos.mpr hx_pos) _
  have hlog_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_eq : Real.log y = -Real.log x / 4 := by
    dsimp [y]; rw [Real.log_rpow (inv_pos.mpr hx_pos), Real.log_inv]; ring
  have hy_mul : x ^ (1 / 2 : ℝ) * y = x ^ (1 / 4 : ℝ) := by
    dsimp [y]; rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, ← Real.rpow_add hx_pos]
    norm_num
  calc x ^ (1 / 2 : ℝ) * (-Real.log x)
    _ ≤ x ^ (1 / 2 : ℝ) * (4 * y) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx_pos.le _)
    _ = 4 * x ^ (1 / 4 : ℝ) := by rw [← mul_assoc, mul_comm _ 4, mul_assoc, hy_mul]

private lemma tendsto_weight_sub_three_mul_log :
    Tendsto (fun z : ℂ ↦
      ((analyticUBParam 1 z * (1 + 2 * analyticUBParam 1 z) /
          heightRatio (analyticUBParam 1 z) ^ 3) *
        ((1 - heightRatio (analyticUBParam 1 z)) / τHeight z) - 3) *
        Complex.log (1 - heightRatio (analyticUBParam 1 z)))
      (𝓝[rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)] (ubRadius 1 : ℂ))
      (𝓝 0) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  set ρ : ℂ := (ubRadius 1 : ℂ)
  obtain ⟨hw_norm, _, hv_lim, _, hrat_v, hrat_lam⟩ := tendsto_height_basic_limits
  obtain ⟨_, _, hτ_zero, _, hτ_div_q, hev_sec⟩ := tendsto_τHeight_and_sector
  let ratF : ℂ → ℂ := fun w ↦ w * (1 + 2 * w) / heightRatio w ^ 3
  have hratF_diff : DifferentiableAt ℂ ratF 1 := by
    have hlam_diff : DifferentiableAt ℂ heightRatio 1 := by
      rw [show heightRatio = fun w : ℂ ↦ w * (w + 2) / (1 + 2 * w) from funext heightRatio_def]
      exact (differentiableAt_id.mul (differentiableAt_id.add
        (differentiableAt_const (2 : ℂ)))).div
        ((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.const_mul (2 : ℂ)))
        (by norm_num : (1 : ℂ) + 2 * 1 ≠ 0)
    have hlam1 : heightRatio 1 ^ 3 ≠ 0 := by rw [heightRatio_def]; norm_num
    exact (differentiableAt_id.mul
      ((differentiableAt_const (1 : ℂ)).add (differentiableAt_id.const_mul (2 : ℂ)))).div
      (hlam_diff.pow 3) hlam1
  have hratF1 : ratF 1 = 3 := by dsimp [ratF]; rw [heightRatio_def]; norm_num
  obtain ⟨C_r, hCr_pos, hratF_lip⟩ :
      ∃ C_r > 0, ∀ᶠ w in 𝓝 (1 : ℂ), ‖ratF w - 3‖ ≤ C_r * ‖w - 1‖ := by
    obtain ⟨C₀, hC₀_pos, hb⟩ := hratF_diff.isBigO_sub.exists_pos
    exact ⟨C₀, hC₀_pos, hb.bound.mono fun w hw ↦ by simpa [hratF1] using hw⟩
  let eZero : ℂ → ℂ := fun w ↦ 1 - Complex.exp (-w)
  let eSlope : ℂ → ℂ := dslope eZero 0
  have heZero_an : AnalyticOnNhd ℂ eZero Set.univ :=
    (analyticOnNhd_const (v := (1 : ℂ))).sub
      ((Complex.differentiable_exp.comp differentiable_neg).differentiableOn.analyticOnNhd
        isOpen_univ)
  have heSlope_diff : DifferentiableAt ℂ eSlope 0 :=
    ((heZero_an.dslope 0) 0 (Set.mem_univ 0)).differentiableAt
  have heSlope0 : eSlope 0 = 1 := by
    rw [show eSlope 0 = deriv eZero 0 from dslope_same eZero 0]
    have hd : HasDerivAt eZero (0 - Complex.exp (-0) * -1) 0 :=
      (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        ((Complex.hasDerivAt_exp (-0)).comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ)))
    rw [hd.deriv]; simp
  obtain ⟨C_e, hCe_pos, heSlope_lip⟩ :
      ∃ C_e > 0, ∀ᶠ w in 𝓝 (0 : ℂ), ‖eSlope w - 1‖ ≤ C_e * ‖w‖ := by
    obtain ⟨C₀, hC₀_pos, hb⟩ := heSlope_diff.isBigO_sub.exists_pos
    exact ⟨C₀, hC₀_pos, hb.bound.mono fun w hw ↦ by simpa [heSlope0] using hw⟩
  have heSlope_lim : Tendsto (fun z : ℂ ↦ ‖eSlope (τHeight z)‖) (𝓝[D] ρ) (𝓝 1) := by
    simpa [heSlope0] using (heSlope_diff.continuousAt.tendsto.comp hτ_zero).norm
  have hc_pos : 0 < 2 * Real.sqrt 5 / 3 := by positivity
  have hc_slit : ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hc_pos]))
  have hlog_rat_lim : Tendsto
      (fun z : ℂ ↦ ‖Complex.log ((1 - heightRatio (analyticUBParam 1 z)) / qHeight z)‖)
      (𝓝[D] ρ) (𝓝 |Real.log (2 * Real.sqrt 5 / 3)|) := by
    have h := (((Complex.hasDerivAt_log hc_slit).continuousAt.tendsto).comp hrat_lam).norm
    rwa [← Complex.ofReal_log hc_pos.le, Complex.norm_real, Real.norm_eq_abs] at h
  set B_log : ℝ := |Real.log (2 * Real.sqrt 5 / 3)| + 1
  set K_w : ℝ := 2 * C_r * 3 + 3 * C_e * 2
  have h12 : Tendsto (fun z : ℂ ↦ ‖1 - z / ρ‖ ^ (1 / 2 : ℝ)) (𝓝[D] ρ) (𝓝 0) := by
    have h := hw_norm.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rwa [Real.zero_rpow (by norm_num)] at h
  have h14 : Tendsto (fun z : ℂ ↦ ‖1 - z / ρ‖ ^ (1 / 4 : ℝ)) (𝓝[D] ρ) (𝓝 0) := by
    have h := hw_norm.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 4))
    rwa [Real.zero_rpow (by norm_num)] at h
  have hmaj_zero : Tendsto (fun z : ℂ ↦
      K_w * ((B_log + Real.pi / 2) * ‖1 - z / ρ‖ ^ (1 / 2 : ℝ) +
        2 * ‖1 - z / ρ‖ ^ (1 / 4 : ℝ))) (𝓝[D] ρ) (𝓝 0) := by
    simpa using (((h12.const_mul (B_log + Real.pi / 2)).add (h14.const_mul 2)).const_mul K_w)
  refine squeeze_zero_norm' ?_ hmaj_zero
  have hv_q_lt3 : ‖(Real.sqrt 5 : ℂ)‖ < 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact sqrt_five_lt_three
  have hτ_q_lt2 : ‖((2 * Real.sqrt 5 / 3 : ℝ) : ℂ)‖ < 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, div_lt_iff₀ (by norm_num)]
    linarith [sqrt_five_lt_three]
  filter_upwards [self_mem_nhdsWithin, hev_sec,
    hv_lim.eventually hratF_lip, hτ_zero.eventually heSlope_lip,
    heSlope_lim.eventually (gt_mem_nhds one_lt_two),
    hrat_v.norm.eventually (gt_mem_nhds hv_q_lt3),
    hτ_div_q.norm.eventually (gt_mem_nhds hτ_q_lt2),
    hlog_rat_lim.eventually (gt_mem_nhds (by dsimp [B_log]; linarith : _ < B_log)),
    hw_norm.eventually (gt_mem_nhds zero_lt_one)]
    with z hzD ⟨hτ_re, _, hexp_τ, hlog_split⟩ hlip_r hlip_e he_le2 hv_le3 hτ_le2 hlog_leB hw_lt1
  obtain ⟨_, _, _, hq_norm, hq_ne⟩ := qHeight_sector_and_log hzD
  have hq_pos : 0 < ‖qHeight z‖ := norm_pos_iff.mpr hq_ne
  have hw_pos : 0 < ‖1 - z / ρ‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero
    (one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos 1).le hzD))
  have hτ_ne : τHeight z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hτ_re; exact lt_irrefl 0 hτ_re
  have heSlope_eq : (1 - heightRatio (analyticUBParam 1 z)) / τHeight z = eSlope (τHeight z) := by
    dsimp [eSlope, eZero]
    rw [dslope_of_ne _ hτ_ne, slope_def_field, hexp_τ]
    simp
  have h1v_bd : ‖analyticUBParam 1 z - 1‖ ≤ 3 * ‖qHeight z‖ := by
    rw [norm_sub_rev]
    rw [norm_div, div_lt_iff₀ hq_pos] at hv_le3
    exact hv_le3.le
  have hτ_bd : ‖τHeight z‖ ≤ 2 * ‖qHeight z‖ := by
    rw [norm_div, div_lt_iff₀ hq_pos] at hτ_le2
    exact hτ_le2.le
  have hW_bd : ‖ratF (analyticUBParam 1 z) * eSlope (τHeight z) - 3‖ ≤ K_w * ‖qHeight z‖ := by
    have hsplit_W : ratF (analyticUBParam 1 z) * eSlope (τHeight z) - 3 =
        (ratF (analyticUBParam 1 z) - 3) * eSlope (τHeight z) + 3 * (eSlope (τHeight z) - 1) := by
      ring
    rw [hsplit_W]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have hterm1 : ‖ratF (analyticUBParam 1 z) - 3‖ * ‖eSlope (τHeight z)‖ ≤
        (C_r * (3 * ‖qHeight z‖)) * 2 :=
      mul_le_mul (hlip_r.trans (mul_le_mul_of_nonneg_left h1v_bd hCr_pos.le)) he_le2.le
        (norm_nonneg _) (by positivity)
    have hterm2 : 3 * ‖eSlope (τHeight z) - 1‖ ≤ 3 * (C_e * (2 * ‖qHeight z‖)) :=
      mul_le_mul_of_nonneg_left (hlip_e.trans (mul_le_mul_of_nonneg_left hτ_bd hCe_pos.le))
        (by norm_num)
    dsimp [K_w]; linarith
  have hlog_w_bd : ‖Complex.log (1 - z / ρ)‖ ≤ |Real.log ‖1 - z / ρ‖| + Real.pi := by
    have hl : Complex.log (1 - z / ρ) =
        (Real.log ‖1 - z / ρ‖ : ℂ) + ((1 - z / ρ).arg : ℂ) * Complex.I := by
      rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
    rw [hl]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one]
    linarith [Complex.abs_arg_le_pi (1 - z / ρ)]
  have hlog_tot_bd : ‖Complex.log (1 - heightRatio (analyticUBParam 1 z))‖ ≤
      B_log + (|Real.log ‖1 - z / ρ‖| + Real.pi) / 2 := by
    rw [hlog_split]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    linarith [hlog_leB.le, div_le_div_of_nonneg_right hlog_w_bd zero_le_two]
  have hrpow_log : ‖1 - z / ρ‖ ^ (1 / 2 : ℝ) * |Real.log ‖1 - z / ρ‖| ≤
      4 * ‖1 - z / ρ‖ ^ (1 / 4 : ℝ) :=
    rpow_half_mul_abs_log_le hw_pos hw_lt1
  change ‖(ratF (analyticUBParam 1 z) *
        ((1 - heightRatio (analyticUBParam 1 z)) / τHeight z) - 3) *
      Complex.log (1 - heightRatio (analyticUBParam 1 z))‖ ≤ _
  rw [heSlope_eq, norm_mul]
  calc ‖ratF (analyticUBParam 1 z) * eSlope (τHeight z) - 3‖ *
        ‖Complex.log (1 - heightRatio (analyticUBParam 1 z))‖
    _ ≤ (K_w * ‖qHeight z‖) * (B_log + (|Real.log ‖1 - z / ρ‖| + Real.pi) / 2) :=
        mul_le_mul hW_bd hlog_tot_bd (norm_nonneg _) (by positivity)
    _ = K_w * ((B_log + Real.pi / 2) * ‖1 - z / ρ‖ ^ (1 / 2 : ℝ) +
          (‖1 - z / ρ‖ ^ (1 / 2 : ℝ) * |Real.log ‖1 - z / ρ‖|) / 2) := by
        rw [hq_norm]; ring
    _ ≤ K_w * ((B_log + Real.pi / 2) * ‖1 - z / ρ‖ ^ (1 / 2 : ℝ) +
          2 * ‖1 - z / ρ‖ ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith [hrpow_log]) (by dsimp [K_w]; positivity)

/-- Repaired logarithmic singular expansion of `analyticHeightTailSum` around $\rho_1 = 1 / 5$
(`main.tex:888–908`, Erratum 4b):
$$\frac{1}{z}\sum_{h \ge 1} q_h(z) - \Bigl(C_H - \frac{3}{2}\log(1 - 5z)\Bigr) \longrightarrow 0$$
as $z \to \rho_1$ inside `rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)`. -/
theorem analyticHeightTailSum_local_expansion :
    Tendsto (fun z : ℂ ↦ analyticHeightTailSum z - heightSingularModel z)
      (𝓝[rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)] (ubRadius 1 : ℂ))
      (𝓝 0) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  set ρ : ℂ := (ubRadius 1 : ℂ)
  obtain ⟨_, _, hv_lim, hlam_lim, _, hrat_lam⟩ := tendsto_height_basic_limits
  obtain ⟨hθ₁_nn, hθ₁_lt, hτ_zero, hτ_div_1lam, _, hev_sec⟩ := tendsto_τHeight_and_sector
  have hsec_τ : ∀ᶠ z in 𝓝[D] ρ, 0 < (τHeight z).re ∧ |(τHeight z).arg| ≤ heightSubsectorAngle :=
    hev_sec.mono fun _ h ↦ ⟨h.1, h.2.1⟩
  have hem := tendsto_sector_eulerMaclaurin hθ₁_nn hθ₁_lt hτ_zero hsec_τ
  let weightF : ℂ → ℂ := fun z ↦
    (analyticUBParam 1 z * (1 + 2 * analyticUBParam 1 z) /
        heightRatio (analyticUBParam 1 z) ^ 3) *
      ((1 - heightRatio (analyticUBParam 1 z)) / τHeight z)
  have hweight_lim : Tendsto weightF (𝓝[D] ρ) (𝓝 3) := by
    have hrat_lim : Tendsto (fun z : ℂ ↦
        (1 - heightRatio (analyticUBParam 1 z)) / τHeight z) (𝓝[D] ρ) (𝓝 1) := by
      simpa using hτ_div_1lam.inv₀ one_ne_zero
    have hm := (((hv_lim.mul ((tendsto_const_nhds (x := (1 : ℂ))).add
      (hv_lim.const_mul (2 : ℂ)))).div
      (hlam_lim.pow 3) (by norm_num : (1 : ℂ) ^ 3 ≠ 0)).mul hrat_lim)
    have h3 : ((1 : ℂ) * (1 + 2 * 1) / 1 ^ 3) * 1 = 3 := by norm_num
    rwa [h3] at hm
  have hc_pos : 0 < 2 * Real.sqrt 5 / 3 := by positivity
  have hc_slit : ((2 * Real.sqrt 5 / 3 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hc_pos]))
  have hlog_rat : Tendsto
      (fun z : ℂ ↦ Complex.log ((1 - heightRatio (analyticUBParam 1 z)) / qHeight z))
      (𝓝[D] ρ) (𝓝 ((Real.log (2 * Real.sqrt 5 / 3) : ℝ) : ℂ)) := by
    have h := ((Complex.hasDerivAt_log hc_slit).continuousAt.tendsto).comp hrat_lam
    rwa [Function.comp_def, ← Complex.ofReal_log hc_pos.le] at h
  have hpeel0 : Tendsto (fun z : ℂ ↦
      analyticHeightTailSum z -
        (analyticUBParam 1 z * (1 + 2 * analyticUBParam 1 z) /
            heightRatio (analyticUBParam 1 z) ^ 3) *
          (1 - heightRatio (analyticUBParam 1 z)) *
          (∑' k : ℕ, heightRatio (analyticUBParam 1 z) ^ (k + 1) /
            (1 - heightRatio (analyticUBParam 1 z) ^ (k + 1))) -
        ((-(9 / 2) : ℝ) : ℂ)) (𝓝[D] ρ) (𝓝 0) := by
    simpa using tendsto_height_peel.sub_const ((-(9 / 2) : ℝ) : ℂ)
  have hem0 : Tendsto (fun z : ℂ ↦
      weightF z * (τHeight z * (∑' m : ℕ,
          Complex.exp (-τHeight z * ((m : ℂ) + 1)) /
            (1 - Complex.exp (-τHeight z * ((m : ℂ) + 1)))) +
        Complex.log (1 - Complex.exp (-τHeight z))) -
        3 * (heightEulerConst : ℂ)) (𝓝[D] ρ) (𝓝 0) := by
    simpa using (hweight_lim.mul hem).sub_const (3 * (heightEulerConst : ℂ))
  have hlog0 : Tendsto (fun z : ℂ ↦
      -3 * Complex.log ((1 - heightRatio (analyticUBParam 1 z)) / qHeight z) +
        3 * ((Real.log (2 * Real.sqrt 5 / 3) : ℝ) : ℂ)) (𝓝[D] ρ) (𝓝 0) := by
    have h := (hlog_rat.const_mul (-3 : ℂ)).add_const
      (3 * ((Real.log (2 * Real.sqrt 5 / 3) : ℝ) : ℂ))
    have h0 : (-3 : ℂ) * ((Real.log (2 * Real.sqrt 5 / 3) : ℝ) : ℂ) +
        3 * ((Real.log (2 * Real.sqrt 5 / 3) : ℝ) : ℂ) = 0 := by ring
    rwa [h0] at h
  have hcomb := ((hpeel0.add hem0).sub tendsto_weight_sub_three_mul_log).add hlog0
  simp only [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hev_sec] with z ⟨hτ_re, _, hexp_τ, hlog_split⟩
  have hτ_ne : τHeight z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hτ_re; exact lt_irrefl 0 hτ_re
  have htsum_eq : (∑' m : ℕ,
      Complex.exp (-τHeight z * ((m : ℂ) + 1)) /
        (1 - Complex.exp (-τHeight z * ((m : ℂ) + 1)))) =
      ∑' k : ℕ, heightRatio (analyticUBParam 1 z) ^ (k + 1) /
        (1 - heightRatio (analyticUBParam 1 z) ^ (k + 1)) := by
    refine tsum_congr fun k ↦ ?_
    have hexp_k : Complex.exp (-τHeight z * ((k : ℂ) + 1)) =
        heightRatio (analyticUBParam 1 z) ^ (k + 1) := by
      rw [← hexp_τ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_k]
  dsimp only [weightF]
  rw [htsum_eq, hexp_τ, heightSingularModel_def, heightSingularConst_def, hlog_split]
  push_cast
  field_simp [hτ_ne]
  ring

/-! ### Singularity transfer to total and average height (`main.tex:908–916`, Erratum 4b) -/

private lemma iteratedDeriv_inv_one_sub_five_mul (m : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) (1 / 5),
      iteratedDeriv m (fun w : ℂ ↦ (1 - 5 * w)⁻¹) z =
        (5 : ℂ) ^ m * (m.factorial : ℂ) * ((1 - 5 * z)⁻¹) ^ (m + 1) := by
  induction m with
  | zero => intro z _; simp
  | succ m ih =>
    intro z hz
    have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 5)) := Metric.isOpen_ball
    have hev : iteratedDeriv m (fun w : ℂ ↦ (1 - 5 * w)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ ↦ (5 : ℂ) ^ m * (m.factorial : ℂ) * ((1 - 5 * w)⁻¹) ^ (m + 1) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) ih
    have h15_ne : 1 - 5 * z ≠ 0 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      intro h0
      have h1 : ‖5 * z‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, Complex.norm_ofNat] at h1
      linarith
    have hd_inv : HasDerivAt (fun w : ℂ ↦ (1 - 5 * w)⁻¹) (5 * ((1 - 5 * z)⁻¹) ^ 2) z := by
      have hd_lin : HasDerivAt (fun w : ℂ ↦ 1 - 5 * w) (-5) z :=
        ((hasDerivAt_const z (1 : ℂ)).sub
          ((hasDerivAt_id z).const_mul (5 : ℂ))).congr_deriv (by ring)
      refine (hd_lin.inv h15_ne).congr_deriv ?_
      field_simp [h15_ne]
    have hd_pow : HasDerivAt
        (fun w : ℂ ↦ (5 : ℂ) ^ m * (m.factorial : ℂ) * ((1 - 5 * w)⁻¹) ^ (m + 1))
        ((5 : ℂ) ^ (m + 1) * ((m + 1).factorial : ℂ) * ((1 - 5 * z)⁻¹) ^ (m + 2)) z := by
      refine ((hd_inv.pow (m + 1)).const_mul ((5 : ℂ) ^ m * (m.factorial : ℂ))).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [iteratedDeriv_succ, hev.deriv_eq, hd_pow.deriv]

private lemma iteratedDeriv_heightSingularModel_div_factorial {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n heightSingularModel 0 / (n.factorial : ℂ) =
      (((3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) : ℝ) : ℂ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 5)) := Metric.isOpen_ball
  have h0_in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 5) := Metric.mem_ball_self (by norm_num)
  have hev_deriv : deriv heightSingularModel =ᶠ[𝓝 0]
      fun z : ℂ ↦ ((15 / 2 : ℝ) : ℂ) * (1 - 5 * z)⁻¹ := by
    filter_upwards [hopen.mem_nhds h0_in] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hslit : 1 - 5 * z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [Complex.sub_re, Complex.one_re]
      have h5 : ‖5 * z‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
      linarith [Complex.re_le_norm (5 * z)]))
    have hfun : heightSingularModel = fun w : ℂ ↦
        (heightSingularConst : ℂ) - (3 / 2 : ℂ) * Complex.log (1 - 5 * w) := by
      ext w
      rw [heightSingularModel_def, ubRadius_def]
      congr 3; push_cast; field_simp; ring
    have hd_lin : HasDerivAt (fun w : ℂ ↦ 1 - 5 * w) (-5) z :=
      ((hasDerivAt_const z (1 : ℂ)).sub
        ((hasDerivAt_id z).const_mul (5 : ℂ))).congr_deriv (by ring)
    have hd_log := (Complex.hasDerivAt_log hslit).comp z hd_lin
    have hd_mod : HasDerivAt heightSingularModel (((15 / 2 : ℝ) : ℂ) * (1 - 5 * z)⁻¹) z := by
      rw [hfun]
      refine ((hasDerivAt_const z (heightSingularConst : ℂ)).sub
        (hd_log.const_mul (3 / 2 : ℂ))).congr_deriv ?_
      push_cast; ring
    exact hd_mod.deriv
  rw [iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_one_sub_five_mul m 0 h0_in]
  have hm_fac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Nat.factorial_succ, mul_zero, sub_zero, inv_one, one_pow, mul_one]
  push_cast
  field_simp [hm_fac, hm1]
  ring

/-- Repaired asymptotic formula for the total height `markedTotalHeight (n + 1)` of marked ordered
trees of size `n + 1` (`main.tex:908–910`, Erratum 4b):
$$\mathrm{markedTotalHeight}(n + 1) \sim \frac{3}{2}\,\frac{5^n}{n}.$$ -/
theorem markedTotalHeight_succ_isEquivalent :
    (fun n : ℕ ↦ (markedTotalHeight (n + 1) : ℝ)) ~[atTop]
      fun n : ℕ ↦ (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) := by
  set D := rescaledDeltaDomain (ubRadius 1) (ubDeltaAngle 1) (ubDeltaOuter 1)
  set ρ : ℂ := (ubRadius 1 : ℂ)
  let E : ℂ → ℂ := fun z ↦ analyticHeightTailSum z - heightSingularModel z
  have hE_diff : DifferentiableOn ℂ E D :=
    differentiableOn_analyticHeightTailSum.sub differentiableOn_heightSingularModel
  have hE_o : E =o[𝓝[D] ρ] fun z : ℂ ↦ ‖1 - z / ρ‖ ^ (-(0 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp
      analyticHeightTailSum_local_expansion).eventually (gt_mem_nhds hε)] with z hz
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact hz.le
  have htrans := isLittleO_iteratedDeriv_div_factorial_of_deltaDomain
    (ubDeltaAngle_pos 1) (ubDeltaAngle_lt_pi_div_two 1) (one_lt_ubDeltaOuter 1)
    (ubRadius_ne_zero 1) hE_diff 0 hE_o
  have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos 1).le
    ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
  have h0D : (0 : ℂ) ∈ D := by
    rw [mem_rescaledDeltaDomain_iff, zero_div]
    exact zero_mem_deltaDomain
      ((ubDeltaAngle_lt_pi_div_two 1).trans (half_lt_self Real.pi_pos))
      (zero_lt_one.trans (one_lt_ubDeltaOuter 1))
  have han1 : AnalyticAt ℂ analyticHeightTailSum 0 :=
    (differentiableOn_analyticHeightTailSum.analyticOnNhd hopen) 0 h0D
  have han2 : AnalyticAt ℂ heightSingularModel 0 :=
    (differentiableOn_heightSingularModel.analyticOnNhd hopen) 0 h0D
  have hdiff_o : (fun n : ℕ ↦
      ((markedTotalHeight (n + 1) : ℝ) - (markedTreeCount (n + 1) : ℝ)) -
        (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) := by
    rw [Asymptotics.isLittleO_iff] at htrans ⊢
    intro ε hε
    filter_upwards [htrans (by positivity : (0 : ℝ) < (3 / 2) * ε), eventually_ge_atTop 1]
      with n hn hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hid_sub : iteratedDeriv n E 0 / (n.factorial : ℂ) =
        iteratedDeriv n analyticHeightTailSum 0 / (n.factorial : ℂ) -
          iteratedDeriv n heightSingularModel 0 / (n.factorial : ℂ) := by
      change iteratedDeriv n (analyticHeightTailSum - heightSingularModel) 0 / _ = _
      rw [iteratedDeriv_sub (han1.contDiffAt.of_le le_top) (han2.contDiffAt.of_le le_top), sub_div]
    have hle_tot : markedTreeCount (n + 1) ≤ markedTotalHeight (n + 1) := by
      have htot := markedTotalHeight_eq_add_sum_gt (n + 1); omega
    rw [hid_sub, iteratedDeriv_analyticHeightTailSum_div_factorial,
      iteratedDeriv_heightSingularModel_div_factorial hn1,
      Nat.cast_sub hle_tot] at hn
    have hlhs : ‖(((markedTotalHeight (n + 1) : ℂ) - (markedTreeCount (n + 1) : ℂ)) -
        (((3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) : ℝ) : ℂ))‖ =
        ‖((markedTotalHeight (n + 1) : ℝ) - (markedTreeCount (n + 1) : ℝ)) -
          (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ)‖ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, Complex.norm_real]
    have hρ_inv : (‖ρ‖ ^ n)⁻¹ = (5 : ℝ) ^ n := by
      dsimp [ρ]
      rw [ubRadius_def]
      simp only [Nat.cast_one]
      rw [show (1 : ℝ) + 4 = 5 by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity), inv_pow, inv_inv]
    have hrhs : ‖(n : ℝ) ^ ((0 : ℝ) - 1) * (‖ρ‖ ^ n)⁻¹‖ = (5 : ℝ) ^ n / (n : ℝ) := by
      rw [hρ_inv, zero_sub, Real.rpow_neg hn_pos.le, Real.rpow_one,
        Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    rw [hlhs, hrhs] at hn
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ))]
    exact hn.trans_eq (by ring)
  have htree_o : (fun n : ℕ ↦ (markedTreeCount (n + 1) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) := by
    have heq1 := unaryBinaryCount_isEquivalent 1
    have hne1 : ∀ᶠ n : ℕ in atTop,
        (((1 : ℕ) : ℝ) + 4) ^ ((n : ℝ) + 1 / 2) /
          (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n _
      positivity
    have ht1 := (Asymptotics.isEquivalent_iff_tendsto_one hne1).mp heq1
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (max B 0 ^ 2))] with n hn
      have h1 : max B 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact (le_max_left B 0).trans (Real.sqrt_sq (le_max_right B 0) ▸ Real.sqrt_le_sqrt h1)
    have hrat0 : Tendsto (fun n : ℕ ↦
        (unaryBinaryCount 1 n : ℝ) / ((3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ))) atTop (𝓝 0) := by
      have hm := ht1.mul ((tendsto_const_nhds
        (x := Real.sqrt 5 / (3 * Real.sqrt Real.pi))).div_atTop
        hsqrt_atTop)
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have h5 : ((1 : ℝ) + 4) ^ ((n : ℝ) + 1 / 2) = (5 : ℝ) ^ n * Real.sqrt 5 := by
        rw [show (1 : ℝ) + 4 = 5 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast,
          Real.sqrt_eq_rpow]
      have h32 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add hn_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsqn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have h5n_ne : (5 : ℝ) ^ n ≠ 0 := by positivity
      simp only [Pi.div_apply, Nat.cast_one]
      rw [h5, h32]
      field_simp [hpi_ne, hsqn_ne, h5n_ne, hn_pos.ne']
    rw [Asymptotics.isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop 1] with n _ h0
      have : (0 : ℝ) < (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) := by positivity
      linarith)]
    exact hrat0.congr fun n ↦ by rw [markedTreeCount_succ]
  have htot_o : (fun n : ℕ ↦ (markedTotalHeight (n + 1) : ℝ) -
      (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ) :=
    (hdiff_o.add htree_o).congr_left fun n ↦ by ring
  change (fun n : ℕ ↦ (markedTotalHeight (n + 1) : ℝ) -
      (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (3 / 2 : ℝ) * (5 : ℝ) ^ n / (n : ℝ)
  exact htot_o

/-- Average height among all marked ordered trees with `n` nodes (`main.tex:885, 916`). -/
noncomputable def markedAverageHeight (n : ℕ) : ℝ :=
  (markedTotalHeight n : ℝ) / (markedTreeCount n : ℝ)

/-- Definitional expansion of `markedAverageHeight`. -/
theorem markedAverageHeight_def (n : ℕ) :
    markedAverageHeight n = (markedTotalHeight n : ℝ) / (markedTreeCount n : ℝ) := by rfl

/-- Exact average height `33 / 10` across the `10` marked ordered trees of size `4` in Figure 1. -/
theorem markedAverageHeight_four : markedAverageHeight 4 = 33 / 10 := by
  rw [markedAverageHeight_def, markedTotalHeight_four, markedTreeCount_values.2.2.2.2.1]
  norm_num

/-- Repaired asymptotic average height of a random marked ordered tree of size `n`
(`main.tex:96, 916`, Erratum 4b):
$$\mathrm{markedAverageHeight}(n) \sim \frac{3}{\sqrt{5}}\sqrt{\pi n}.$$ -/
theorem markedAverageHeight_isEquivalent :
    markedAverageHeight ~[atTop]
      fun n : ℕ ↦ (3 / Real.sqrt 5) * Real.sqrt (Real.pi * (n : ℝ)) := by
  have hnum := markedTotalHeight_succ_isEquivalent
  have hden := unaryBinaryCount_isEquivalent 1
  have hdiv_succ : (fun m : ℕ ↦ markedAverageHeight (m + 1)) ~[atTop]
      fun m : ℕ ↦ (3 / Real.sqrt 5) * Real.sqrt (Real.pi * (m : ℝ)) := by
    have hq := hnum.div hden
    refine (hq.congr_left (Eventually.of_forall fun m ↦ ?_)).congr_right ?_
    · rw [markedAverageHeight_def, markedTreeCount_succ]; rfl
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < m := by positivity
      have h1 : ((1 : ℝ) + 4) ^ ((m : ℝ) + 1 / 2) = (5 : ℝ) ^ m * Real.sqrt 5 := by
        rw [show (1 : ℝ) + 4 = 5 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast,
          Real.sqrt_eq_rpow]
      have hm_rpow : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt m := by
        rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by ring, Real.rpow_add hm_pos, Real.rpow_one,
          ← Real.sqrt_eq_rpow]
      have hsqrt_mul : Real.sqrt (Real.pi * (m : ℝ)) = Real.sqrt Real.pi * Real.sqrt m :=
        Real.sqrt_mul Real.pi_pos.le _
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
      have hsq_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have h5m_ne : (5 : ℝ) ^ m ≠ 0 := by positivity
      simp only [Pi.div_apply, Nat.cast_one]
      rw [h1, hm_rpow, hsqrt_mul]
      field_simp [hpi_ne, h5_ne, hsq_ne, h5m_ne, hm_pos.ne']
  have hne_succ : ∀ᶠ m : ℕ in atTop,
      (3 / Real.sqrt 5) * Real.sqrt (Real.pi * (m : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with m _
    have : 0 < Real.pi * (m : ℝ) := mul_pos Real.pi_pos (by positivity)
    positivity
  have ht_succ := (Asymptotics.isEquivalent_iff_tendsto_one hne_succ).mp hdiv_succ
  have hsub1 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + 1)).mono fun n hn ↦ by omega
  have ht_shift := ht_succ.comp hsub1
  have hrat_sq : Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) / Real.sqrt (Real.pi * (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((1 : ℝ) - 1 / (n : ℝ))) atTop (𝓝 1) := by
      have hlin : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rwa [sub_zero] at h
      have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlin
      rwa [Function.comp_def, Real.sqrt_one] at h
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le,
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr Real.pi_pos).ne',
      ← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub hn, Nat.cast_one]
    congr 1
    field_simp [hn_pos.ne']
  have hprod := ht_shift.mul hrat_sq
  rw [mul_one] at hprod
  have hne_n : ∀ᶠ n : ℕ in atTop,
      (3 / Real.sqrt 5) * Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos (by positivity)
    positivity
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne_n).mpr (hprod.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnm1 : (n - 1) + 1 = n := by omega
  have hpi_n_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))).ne'
  have hpi_nm1_ne : Real.sqrt (Real.pi * ((n - 1 : ℕ) : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))).ne'
  have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
  simp only [Pi.div_apply, Function.comp_apply, hnm1]
  field_simp [hpi_n_ne, hpi_nm1_ne, h5_ne]

/-- Formal refutation of the coefficient slip
$\mathrm{markedAverageHeight}(n) \sim \frac{2}{\sqrt{5}}\sqrt{\pi n}$ printed at
`main.tex:96, 916` (Erratum 4b). -/
theorem not_markedAverageHeight_isEquivalent_two_div_sqrt_five :
    ¬ (markedAverageHeight ~[atTop]
      fun n : ℕ ↦ (2 / Real.sqrt 5) * Real.sqrt (Real.pi * (n : ℝ))) := by
  intro hbad
  have htrans := markedAverageHeight_isEquivalent.symm.trans hbad
  have hne : ∀ᶠ n : ℕ in atTop,
      (2 / Real.sqrt 5) * Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos (by positivity)
    positivity
  have hlim1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp htrans
  have hlim32 : Tendsto (fun n : ℕ ↦
      ((3 / Real.sqrt 5) * Real.sqrt (Real.pi * (n : ℝ))) /
        ((2 / Real.sqrt 5) * Real.sqrt (Real.pi * (n : ℝ)))) atTop (𝓝 (3 / 2 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hsq_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))).ne'
    have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hsq_ne, h5_ne]
  have heq : (3 / 2 : ℝ) = 1 := tendsto_nhds_unique hlim32 hlim1
  norm_num at heq

end Papers.arxiv_2106_14782
