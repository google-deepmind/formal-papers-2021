module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci,
"Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty",
arXiv:2112.08985 (v2), https://arxiv.org/abs/2112.08985. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2112_08985.EffectiveRate

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-SNR Asymptotics and Remark 2 Domain Boundaries

Formalization of Remark 2 (Section III, Eq. (15) ) and its domain-boundary
counterexamples (`0 < A ≤ 1`, `L = 1`), together with high-SNR asymptotic monotonicities wrt
$\bar{\gamma}$ and $L$ (Section IV, Fig. 2), from Kong, Kisseleff, Chatzinotas, Ottersten,
and Erol-Kantarci, *Effective Rate of RIS-aided Networks with Location and Phase Estimation
Uncertainty* (`arXiv:2112.08985v2`).

## Main declarations

* `Papers.arxiv_2112_08985.asymptoticMoment`,
  `Papers.arxiv_2112_08985.asymptoticEffectiveRate`,
  `Papers.arxiv_2112_08985.asymptoticMoment_pos`,
  `Papers.arxiv_2112_08985.tendsto_mul_effectiveRateMomentClosedForm_atTop`,
  `Papers.arxiv_2112_08985.tendsto_effectiveRateMomentClosedForm_div_asymptoticMoment_atTop`,
  `Papers.arxiv_2112_08985.tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_atTop`,
  `Papers.arxiv_2112_08985.tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_rho_atTop`:
  sharp Remark 2 high-SNR asymptotics (`1 < A`, `1 < L`, `0 ≤ R₁ < R₂`) as $\bar{\gamma} \to \infty$
  and $\rho \to \infty$.
* `Papers.arxiv_2112_08985.asymptoticMoment_neg_of_lt_one`,
  `Papers.arxiv_2112_08985.errata_remark2_fig4_counterexample`,
  `Papers.arxiv_2112_08985.asymptoticMoment_denom_zero_of_A_eq_one`,
  `Papers.arxiv_2112_08985.asymptoticMoment_denom_zero_of_L_eq_one`: compiling witnesses
  documenting the omitted hypotheses `1 < A` and `1 < L` in Eq. (15) (including the Fig. 4 regime
  `θ = 1/10`, `T = 1`, `B = 1`, `L = 20`, `R₁ = 2`, `R₂ = 8`), while exact Proposition 2 remains
  positive and finite.
* `Papers.arxiv_2112_08985.strictMonoOn_asymptoticEffectiveRate_γBar`,
  `Papers.arxiv_2112_08985.strictMonoOn_asymptoticEffectiveRate_L`: asymptotic Section IV
  monotonicities wrt $\bar{\gamma}$ and $L$.

## Source correspondence

* `ER_RIS_WCNC.tex`:
  - Section III, Remark 2, Eq. (15) (lines 234–245):
    `asymptoticMoment`, `asymptoticEffectiveRate`,
    `tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_atTop`,
    `errata_remark2_fig4_counterexample`.
  - Section IV, Fig. 2 & Fig. 4 (lines 250–262, 291–297):
    `strictMonoOn_asymptoticEffectiveRate_γBar`, `strictMonoOn_asymptoticEffectiveRate_L`.

## Formalization Notes

See `README.md#formalization-notes` for Remark 2 Eq. (15) omitted hypotheses (`1 < A`, `1 < L`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Real

namespace Papers.arxiv_2112_08985

/-! ### 1. Remark 2 (Eq. (15)): High-SNR Asymptotic Effective Rate (`1 < A`, `1 < L`) -/

/-- High-SNR asymptotic moment $\mathcal{M}^\infty =
\frac{R_2^{2+\delta} - R_1^{2+\delta}}{\bar{\gamma}(2\delta + 4)(L - 1)(A - 1)(R_2^2 - R_1^2)}$
from Remark 2 (Eq. (15) ). -/
def asymptoticMoment (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  (R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
    (γBar * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2))

theorem asymptoticMoment_def (A L δ γBar R₁ R₂ : ℝ) :
    asymptoticMoment A L δ γBar R₁ R₂ =
      (R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
        (γBar * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2)) := by rfl

/-- High-SNR asymptotic effective rate $\mathcal{R}^\infty = -\frac{1}{A}\log_2 \mathcal{M}^\infty$
from Remark 2 (Eq. (15) ). -/
def asymptoticEffectiveRate (A L δ γBar R₁ R₂ : ℝ) : ℝ :=
  effectiveRateFromMoment A (asymptoticMoment A L δ γBar R₁ R₂)

theorem asymptoticEffectiveRate_def (A L δ γBar R₁ R₂ : ℝ) :
    asymptoticEffectiveRate A L δ γBar R₁ R₂ =
      effectiveRateFromMoment A (asymptoticMoment A L δ γBar R₁ R₂) := by rfl

/-- Strict positivity of `asymptoticMoment` for $1 < A$, $1 < L$, $0 < \delta$, $0 < \bar{\gamma}$,
and $0 \le R_1 < R_2$. -/
theorem asymptoticMoment_pos {A L δ γBar R₁ R₂ : ℝ} (hA : 1 < A) (hL : 1 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    0 < asymptoticMoment A L δ γBar R₁ R₂ := by
  have hnum : 0 < R₂ ^ (2 + δ) - R₁ ^ (2 + δ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hR₁ hR (by linarith))
  have hsq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hden : 0 < γBar * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) :=
    mul_pos (mul_pos (mul_pos (mul_pos hγBar (by linarith)) (sub_pos.mpr hL)) (sub_pos.mpr hA)) hsq
  exact div_pos hnum hden

/-- Scaled high-SNR limit of the exact closed-form moment $\bar{\gamma}\mathcal{M}_{\mathrm{cf}}$
as $\bar{\gamma} \to \infty$ for $1 < A$, $1 < L$, $0 < \delta$, and $0 \le R_1 < R_2$. -/
theorem tendsto_mul_effectiveRateMomentClosedForm_atTop {A L δ R₁ R₂ : ℝ} (hA : 1 < A)
    (hL : 1 < L) (hδ : 0 < δ) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    Tendsto (fun γBar : ℝ ↦ γBar * effectiveRateMomentClosedForm A L δ γBar R₁ R₂) atTop
      (𝓝 ((R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
        ((2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2)))) := by
  have hR₂ : 0 < R₂ := hR₁.trans_lt hR
  have hL1 : 0 < L - 1 := sub_pos.mpr hL
  have hA1 : 0 < A - 1 := sub_pos.mpr hA
  have hα : 0 < 1 + 2 / δ := by
    have : 0 < 2 / δ := div_pos two_pos hδ
    linarith
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  have hGL : Real.Gamma L = (L - 1) * Real.Gamma (L - 1) := by
    conv_lhs => rw [show L = (L - 1) + 1 by ring, Real.Gamma_add_one hL1.ne']
  have hGA : Real.Gamma A = (A - 1) * Real.Gamma (A - 1) := by
    conv_lhs => rw [show A = (A - 1) + 1 by ring, Real.Gamma_add_one hA1.ne']
  have hGL1 : Real.Gamma (L - 1) ≠ 0 := (Real.Gamma_pos_of_pos hL1).ne'
  have hGA1 : Real.Gamma (A - 1) ≠ 0 := (Real.Gamma_pos_of_pos hA1).ne'
  have hscale : ∀ R : ℝ, 0 < R →
      Tendsto (fun γBar : ℝ ↦ R ^ δ / (4 * γBar)) atTop (𝓝[>] 0) := by
    intro R hR_pos
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hinv : Tendsto (fun γBar : ℝ ↦ (R ^ δ / 4) * γBar⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (R ^ δ / 4)
      refine hinv.congr fun γBar ↦ ?_
      ring
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
      exact div_pos (Real.rpow_pos_of_pos hR_pos δ) (mul_pos (by norm_num) hγ)
  have hlim₂ := ((tendsto_meijerG2432_nhdsGT_zero hα hA hL1).comp (hscale R₂ hR₂)).const_mul
    (R₂ ^ (2 + δ))
  rcases eq_or_lt_of_le hR₁ with rfl | hR₁pos
  · have hlim := hlim₂.const_mul (1 / (2 * δ * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - 0 ^ 2)))
    have hval : (1 / (2 * δ * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - 0 ^ 2))) *
        (R₂ ^ (2 + δ) * (Real.Gamma (L - 1) * Real.Gamma (A - 1) / (1 + 2 / δ))) =
        (R₂ ^ (2 + δ) - (0 : ℝ) ^ (2 + δ)) /
          ((2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - 0 ^ 2)) := by
      rw [hGL, hGA, Real.zero_rpow (by positivity)]
      field_simp [hδ.ne', hGL1, hGA1, hL1.ne', hA1.ne', hα.ne', hsq]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    dsimp only [Function.comp_apply]
    rw [effectiveRateMomentClosedForm_def, effectiveRateW_def, Real.zero_rpow (by positivity),
      zero_mul, sub_zero]
    have hden : Real.Gamma L ≠ 0 ∧ Real.Gamma A ≠ 0 :=
      ⟨(Real.Gamma_pos_of_pos (by linarith)).ne', (Real.Gamma_pos_of_pos (by linarith)).ne'⟩
    field_simp [hγ.ne', hδ.ne', hden.1, hden.2, hsq]
  · have hlim₁ := ((tendsto_meijerG2432_nhdsGT_zero hα hA hL1).comp (hscale R₁ hR₁pos)).const_mul
      (R₁ ^ (2 + δ))
    have hlim := (hlim₂.sub hlim₁).const_mul
      (1 / (2 * δ * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2)))
    have hval : (1 / (2 * δ * Real.Gamma L * Real.Gamma A * (R₂ ^ 2 - R₁ ^ 2))) *
        (R₂ ^ (2 + δ) * (Real.Gamma (L - 1) * Real.Gamma (A - 1) / (1 + 2 / δ)) -
          R₁ ^ (2 + δ) * (Real.Gamma (L - 1) * Real.Gamma (A - 1) / (1 + 2 / δ))) =
        (R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
          ((2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2)) := by
      rw [hGL, hGA]
      field_simp [hδ.ne', hGL1, hGA1, hL1.ne', hA1.ne', hα.ne', hsq]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
    dsimp only [Function.comp_apply]
    rw [effectiveRateMomentClosedForm_def, effectiveRateW_def]
    have hden : Real.Gamma L ≠ 0 ∧ Real.Gamma A ≠ 0 :=
      ⟨(Real.Gamma_pos_of_pos (by linarith)).ne', (Real.Gamma_pos_of_pos (by linarith)).ne'⟩
    field_simp [hγ.ne', hδ.ne', hden.1, hden.2, hsq]

/-- Ratio limit $\mathcal{M}_{\mathrm{cf}} / \mathcal{M}^\infty \to 1$ as $\bar{\gamma} \to \infty$
for $1 < A$, $1 < L$, $0 < \delta$, and $0 \le R_1 < R_2$. -/
theorem tendsto_effectiveRateMomentClosedForm_div_asymptoticMoment_atTop {A L δ R₁ R₂ : ℝ}
    (hA : 1 < A) (hL : 1 < L) (hδ : 0 < δ) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    Tendsto (fun γBar : ℝ ↦
        effectiveRateMomentClosedForm A L δ γBar R₁ R₂ / asymptoticMoment A L δ γBar R₁ R₂)
      atTop (𝓝 1) := by
  let C : ℝ := (R₂ ^ (2 + δ) - R₁ ^ (2 + δ)) /
    ((2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2))
  have hC_pos : 0 < C := by
    have h1 := asymptoticMoment_pos hA hL hδ zero_lt_one hR₁ hR
    simpa [asymptoticMoment_def, C] using h1
  have hdiv := (tendsto_mul_effectiveRateMomentClosedForm_atTop hA hL hδ hR₁ hR).div_const C
  rw [div_self hC_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
  rw [asymptoticMoment_def]
  have hnum : R₂ ^ (2 + δ) - R₁ ^ (2 + δ) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_rpow hR₁ hR (by linarith))).ne'
  have hsq : R₂ ^ 2 - R₁ ^ 2 ≠ 0 := (by nlinarith : 0 < R₂ ^ 2 - R₁ ^ 2).ne'
  have hL1 : L - 1 ≠ 0 := (sub_pos.mpr hL).ne'
  have hA1 : A - 1 ≠ 0 := (sub_pos.mpr hA).ne'
  dsimp only [C]
  field_simp [hγ.ne', hnum, hsq, hL1, hA1]

/-- Asymptotic convergence $\mathcal{R} - \mathcal{R}^\infty \to 0$ as $\bar{\gamma} \to \infty$
(Remark 2, Eq. (15) ) for $1 < A$, $1 < L$, $0 < \delta$, and
$0 \le R_1 < R_2$. -/
theorem tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_atTop {A L δ R₁ R₂ : ℝ}
    (hA : 1 < A) (hL : 1 < L) (hδ : 0 < δ) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    Tendsto (fun γBar : ℝ ↦
        effectiveRateClosedForm A L δ γBar R₁ R₂ - asymptoticEffectiveRate A L δ γBar R₁ R₂)
      atTop (𝓝 0) := by
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hlog : ContinuousAt (Real.logb 2) 1 := by fun_prop (disch := norm_num)
  have hlim := ((hlog.tendsto.comp
    (tendsto_effectiveRateMomentClosedForm_div_asymptoticMoment_atTop hA hL hδ hR₁ hR)).const_mul
    (-(1 / A)))
  rw [Real.logb_one, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γBar hγ
  dsimp only [Function.comp_apply]
  have hM1 : 0 < effectiveRateMomentClosedForm A L δ γBar R₁ R₂ :=
    effectiveRateMomentClosedForm_pos hA0 hL0 hδ hγ hR₁ hR
  have hM2 : 0 < asymptoticMoment A L δ γBar R₁ R₂ :=
    asymptoticMoment_pos hA hL hδ hγ hR₁ hR
  rw [effectiveRateClosedForm_def, asymptoticEffectiveRate_def, effectiveRateFromMoment_def,
    effectiveRateFromMoment_def, Real.logb_div hM1.ne' hM2.ne']
  ring

/-- Physical transmit-SNR form of Remark 2 (Eq. (15)): for fixed $d_{SR} > 0$,
$\mathcal{R}(\rho/d_{SR}^\delta) - \mathcal{R}^\infty(\rho/d_{SR}^\delta) \to 0$ as
$\rho \to \infty$. -/
theorem tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_rho_atTop
    {A L δ d_SR R₁ R₂ : ℝ} (hA : 1 < A) (hL : 1 < L) (hδ : 0 < δ) (hd_SR : 0 < d_SR)
    (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    Tendsto (fun ρ : ℝ ↦
        effectiveRateClosedForm A L δ (avgFirstHopSNR ρ d_SR δ) R₁ R₂ -
          asymptoticEffectiveRate A L δ (avgFirstHopSNR ρ d_SR δ) R₁ R₂)
      atTop (𝓝 0) := by
  simp only [avgFirstHopSNR_def]
  have hγ : Tendsto (fun ρ : ℝ ↦ ρ / d_SR ^ δ) atTop atTop :=
    tendsto_id.atTop_div_const (Real.rpow_pos_of_pos hd_SR δ)
  exact (tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_atTop hA hL hδ hR₁ hR).comp hγ

/-! ### 2. Remark 2 Domain Boundaries and Counterexamples (`0 < A ≤ 1`, `L = 1`) -/

/-- When `0 < A < 1` and `1 < L`, `0 < δ`, `0 < γBar`, `0 ≤ R₁ < R₂`, Remark 2's
`asymptoticMoment` is strictly negative while the exact Proposition 2 moment stays in `(0, 1)` and
the exact rate is strictly positive. -/
theorem asymptoticMoment_neg_of_lt_one {A L δ γBar R₁ R₂ : ℝ} (hA0 : 0 < A) (hA1 : A < 1)
    (hL : 1 < L) (hδ : 0 < δ) (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    asymptoticMoment A L δ γBar R₁ R₂ < 0 ∧
      0 < effectiveRateMomentClosedForm A L δ γBar R₁ R₂ ∧
      effectiveRateMomentClosedForm A L δ γBar R₁ R₂ < 1 ∧
      0 < effectiveRateClosedForm A L δ γBar R₁ R₂ := by
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hnum : 0 < R₂ ^ (2 + δ) - R₁ ^ (2 + δ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hR₁ hR (by linarith))
  have hsq : 0 < R₂ ^ 2 - R₁ ^ 2 := by nlinarith
  have hden : γBar * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) < 0 := by
    have hp : 0 < γBar * (2 * δ + 4) * (L - 1) :=
      mul_pos (mul_pos hγBar (by linarith)) (sub_pos.mpr hL)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp (sub_neg.mpr hA1)) hsq
  exact ⟨div_neg_of_pos_of_neg hnum hden,
    effectiveRateMomentClosedForm_pos hA0 hL0 hδ hγBar hR₁ hR,
    effectiveRateMomentClosedForm_lt_one hA0 hL0 hδ hγBar hR₁ hR,
    effectiveRateClosedForm_pos hA0 hL0 hδ hγBar hR₁ hR⟩

/-- Explicit Fig. 4 counterexample (`θ = 1/10`, `T = 1`, `B = 1`, `L = 20`, `δ = 2`, `γBar = 1`,
`R₁ = 2`, `R₂ = 8`) showing Remark 2 Eq. (15)'s `asymptoticMoment` is strictly negative in a
parameter regime plotted in Section IV, while Proposition 2 remains positive and finite. -/
theorem errata_remark2_fig4_counterexample :
    let A := delayExponent (1 / 10) 1 1
    0 < A ∧ A < 1 ∧
      asymptoticMoment A 20 2 1 2 8 < 0 ∧
      0 < effectiveRateMomentClosedForm A 20 2 1 2 8 ∧
      effectiveRateMomentClosedForm A 20 2 1 2 8 < 1 ∧
      0 < effectiveRateClosedForm A 20 2 1 2 8 := by
  dsimp only
  have hA0 : 0 < delayExponent (1 / 10) 1 1 :=
    delayExponent_pos (by norm_num) zero_lt_one zero_lt_one
  have hA1 : delayExponent (1 / 10) 1 1 < 1 := by
    rw [delayExponent_def, mul_one, mul_one]
    exact (div_lt_one (Real.log_pos one_lt_two)).mpr (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hneg := asymptoticMoment_neg_of_lt_one hA0 hA1 (by norm_num : (1 : ℝ) < 20)
    (by norm_num : (0 : ℝ) < 2) zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (2 : ℝ) < 8)
  exact ⟨hA0, hA1, hneg.1, hneg.2.1, hneg.2.2.1, hneg.2.2.2⟩

/-- At `A = 1`, the denominator of Eq. (15) vanishes while Proposition 2 remains strictly positive
for all `0 < L`, `0 < δ`, `0 < γBar`, and `0 ≤ R₁ < R₂`. -/
theorem asymptoticMoment_denom_zero_of_A_eq_one {L δ γBar R₁ R₂ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    γBar * (2 * δ + 4) * (L - 1) * (1 - 1) * (R₂ ^ 2 - R₁ ^ 2) = 0 ∧
      0 < effectiveRateClosedForm 1 L δ γBar R₁ R₂ :=
  ⟨by ring, effectiveRateClosedForm_pos zero_lt_one hL hδ hγBar hR₁ hR⟩

/-- At `L = 1` (single-element RIS), the denominator of Eq. (15) vanishes while Proposition 2
remains strictly positive for all `0 < A`, `0 < δ`, `0 < γBar`, and `0 ≤ R₁ < R₂`. -/
theorem asymptoticMoment_denom_zero_of_L_eq_one {A δ γBar R₁ R₂ : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    γBar * (2 * δ + 4) * (1 - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) = 0 ∧
      0 < effectiveRateClosedForm A 1 δ γBar R₁ R₂ :=
  ⟨by ring, effectiveRateClosedForm_pos hA zero_lt_one hδ hγBar hR₁ hR⟩

/-! ### 3. Section IV Asymptotic Monotonicities (`γBar`, `L`) -/

/-- Strict monotonicity of the asymptotic effective rate $\mathcal{R}^\infty$ with respect to
$\bar{\gamma} > 0$ for $1 < A$ and $1 < L$ (Section IV, Fig. 2). -/
theorem strictMonoOn_asymptoticEffectiveRate_γBar {A L δ R₁ R₂ : ℝ} (hA : 1 < A) (hL : 1 < L)
    (hδ : 0 < δ) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictMonoOn (fun γBar : ℝ ↦ asymptoticEffectiveRate A L δ γBar R₁ R₂) (Ioi 0) := by
  intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hlt
  dsimp only
  have hnum : 0 < R₂ ^ (2 + δ) - R₁ ^ (2 + δ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hR₁ hR (by linarith))
  have hc : 0 < (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (sub_pos.mpr hL)) (sub_pos.mpr hA)) (by nlinarith)
  have hden₁ : 0 < γ₁ * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) := by
    rw [mul_assoc γ₁, mul_assoc γ₁, mul_assoc γ₁]; exact mul_pos hγ₁ hc
  have hden_lt : γ₁ * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) <
      γ₂ * (2 * δ + 4) * (L - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) := by
    rw [mul_assoc γ₁, mul_assoc γ₁, mul_assoc γ₁, mul_assoc γ₂, mul_assoc γ₂, mul_assoc γ₂]
    exact mul_lt_mul_of_pos_right hlt hc
  have hMlt : asymptoticMoment A L δ γ₂ R₁ R₂ < asymptoticMoment A L δ γ₁ R₁ R₂ := by
    rw [asymptoticMoment_def, asymptoticMoment_def]
    exact div_lt_div_of_pos_left hnum hden₁ hden_lt
  rw [asymptoticEffectiveRate_def, asymptoticEffectiveRate_def,
    effectiveRateFromMoment_def, effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (asymptoticMoment_pos hA hL hδ hγ₂ hR₁ hR) hMlt)
    (one_div_pos.mpr (zero_lt_one.trans hA))

/-- Strict monotonicity of the asymptotic effective rate $\mathcal{R}^\infty$ with respect to the
number of RIS elements $L > 1$ for $1 < A$ (Section IV, Fig. 2). -/
theorem strictMonoOn_asymptoticEffectiveRate_L {A δ γBar R₁ R₂ : ℝ} (hA : 1 < A) (hδ : 0 < δ)
    (hγBar : 0 < γBar) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    StrictMonoOn (fun L : ℝ ↦ asymptoticEffectiveRate A L δ γBar R₁ R₂) (Ioi 1) := by
  intro L₁ (hL₁ : 1 < L₁) L₂ (hL₂ : 1 < L₂) hlt
  dsimp only
  have hnum : 0 < R₂ ^ (2 + δ) - R₁ ^ (2 + δ) :=
    sub_pos.mpr (Real.rpow_lt_rpow hR₁ hR (by linarith))
  have hc₁ : 0 < γBar * (2 * δ + 4) := mul_pos hγBar (by linarith)
  have hc₂ : 0 < (A - 1) * (R₂ ^ 2 - R₁ ^ 2) := mul_pos (sub_pos.mpr hA) (by nlinarith)
  have hden₁ : 0 < γBar * (2 * δ + 4) * (L₁ - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) := by
    rw [mul_assoc (γBar * (2 * δ + 4) * (L₁ - 1))]
    exact mul_pos (mul_pos hc₁ (sub_pos.mpr hL₁)) hc₂
  have hden_lt : γBar * (2 * δ + 4) * (L₁ - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) <
      γBar * (2 * δ + 4) * (L₂ - 1) * (A - 1) * (R₂ ^ 2 - R₁ ^ 2) := by
    rw [mul_assoc (γBar * (2 * δ + 4) * (L₁ - 1)), mul_assoc (γBar * (2 * δ + 4) * (L₂ - 1))]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt 1) hc₁) hc₂
  have hMlt : asymptoticMoment A L₂ δ γBar R₁ R₂ < asymptoticMoment A L₁ δ γBar R₁ R₂ := by
    rw [asymptoticMoment_def, asymptoticMoment_def]
    exact div_lt_div_of_pos_left hnum hden₁ hden_lt
  rw [asymptoticEffectiveRate_def, asymptoticEffectiveRate_def,
    effectiveRateFromMoment_def, effectiveRateFromMoment_def, neg_mul, neg_mul, neg_lt_neg_iff]
  exact mul_lt_mul_of_pos_left
    (Real.logb_lt_logb one_lt_two (asymptoticMoment_pos hA hL₂ hδ hγBar hR₁ hR) hMlt)
    (one_div_pos.mpr (zero_lt_one.trans hA))

end Papers.arxiv_2112_08985

end
