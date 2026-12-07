/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Vasilis Tsilidis,
   "Mathematical modeling of tumor-immune system interactions: the effect of rituximab on breast
   cancer immune response", arXiv:2110.01545, https://arxiv.org/abs/2110.01545, DOI:
   https://doi.org/10.1016/J.JTBI.2021.111001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01545.Defs
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Zero-Tumor Equilibrium Linearization, Hurwitz Spectrum, and Local Stability

Complete formalization under standard Lean axioms of the zero-tumor equilibrium existence,
positivity, and uniqueness, the two-sided Fréchet derivative of `noRituximabField` at
`zeroTumorEq` for arbitrary positive Hill exponents, the degree-7 characteristic polynomial and
eigenvalue spectrum of `zeroTumorJacobian`, the Hurwitz stability criterion and ratio-parameter
invariance, nonlinear Poincaré–Lyapunov local exponential stability for the fitted parameter
family, and linear and nonlinear immune-surveillance breakdown instability for Bitsouni and
Tsilidis (*Mathematical modeling of tumor–immune system interactions: the effect of rituximab on
breast cancer immune response*, `BT_2021.tex`,
`arXiv:2110.01545v2`).

## Main declarations

* Equilibrium positivity, stationarity, and uniqueness:
  `zeroTumorEq_one_pos`..`zeroTumorEq_five_pos`, `zeroTumorEq_mem_nonnegOrthant`,
  `noRituximabField_zeroTumorEq`, `zeroTumor_eq_iff`, `zeroTumor_mem_nonnegOrthant_eq_iff`.
* Two-sided Fréchet derivative at the zero-tumor equilibrium:
  `hasFDerivAt_noRituximabField_zeroTumorEq`.
* Characteristic polynomial, eigenvalues, Hurwitz criterion, and ratio-parameter invariance:
  `charpoly_zeroTumorJacobian`, `aeval_charpoly_zeroTumorJacobian_eq_zero_iff`,
  `eval_charpoly_zeroTumorJacobian_eq_zero_iff`, `exists_eigenvector_zeroTumorJacobian`,
  `zeroTumorEig_neg_of_ne_zero`, `isHurwitzStable_zeroTumorJacobian_iff`,
  `zeroTumorA11_lt_zero_iff`, `zeroTumorA11_pos_iff`,
  `isSpectrallyHyperbolic_zeroTumorJacobian_iff`, `zeroTumor_ratio_params_invariance`.
* Parameter admissibility, local exponential stability, and immune-surveillance breakdown:
  `table2ParametersOf_hasZeroTumorEq`, `table2Baseline_hasZeroTumorEq`,
  `table2MDA231_hasZeroTumorEq`, `table2MDA453_hasZeroTumorEq`, `table2Fig10_hasZeroTumorEq`,
  `table2Breakdown_hasZeroTumorEq`, `zeroTumorA11_table2ParametersOf_neg`,
  `isHurwitzStable_zeroTumorJacobian_table2ParametersOf`,
  `isHurwitzStable_zeroTumorJacobian_table2FittedBox`, `exists_ball_localExpDecay_zeroTumorEq`,
  `exists_ball_localExpDecay_table2ParametersOf`, `exists_ball_localExpDecay_table2Baseline`,
  `exists_ball_localExpDecay_table2MDA231`, `exists_ball_localExpDecay_table2MDA453`,
  `zeroTumorA11_table2Breakdown_pos`, `not_isHurwitzStable_zeroTumorJacobian_table2Breakdown`,
  `not_lyapunov_stable_zeroTumorJacobian_of_zeroTumorA11_pos`,
  `not_lyapunov_stable_zeroTumorJacobian_table2Breakdown`,
  `exists_pos_tumor_escape_of_zeroTumorA11_pos`, `exists_pos_tumor_escape_table2Breakdown`.

## Source correspondence (`BT_2021.tex`, `arXiv:2110.01545v2`)

* `\label{LinearStabilityLargeSection}` (ll. 853–898): `zeroTumorEq_mem_nonnegOrthant`,
  `noRituximabField_zeroTumorEq`, `zeroTumor_eq_iff`,
  `hasFDerivAt_noRituximabField_zeroTumorEq`, `charpoly_zeroTumorJacobian`,
  `aeval_charpoly_zeroTumorJacobian_eq_zero_iff`, `zeroTumorEig_neg_of_ne_zero`,
  `isHurwitzStable_zeroTumorJacobian_iff`, `exists_ball_localExpDecay_zeroTumorEq`,
  `exists_ball_localExpDecay_table2ParametersOf`.
* `\label{NumericalSimulationsWithoutRituximab}`, `\label{fig:immuneBreakdown}`
  (ll. 676–682): `zeroTumor_ratio_params_invariance`,
  `isHurwitzStable_zeroTumorJacobian_table2FittedBox`, `zeroTumorA11_table2Breakdown_pos`,
  `not_lyapunov_stable_zeroTumorJacobian_table2Breakdown`,
  `exists_pos_tumor_escape_table2Breakdown`.

## Formalization Notes

* `\label{LinearStabilityLargeSection}` prints `s_N` in place of `\sigma_N` in the NK
  coordinate of `E^*` and in entries `(2, 1)`, `(2, 4)`, `(2, 5)`, `A_{31}` of `\mathbf{J}(E^*)`.
  All equilibrium and linearization theorems here are proved for the analytical equilibrium
  `zeroTumorEq` and Jacobian `zeroTumorJacobian` (with `\sigma_N` and general `\delta_N > 0`).
-/

public section

open Filter Matrix Polynomial Set Topology

namespace Papers.arxiv_2110_01545

/-! ### 1. Zero-Tumor Equilibrium Positivity, Stationarity, and Uniqueness -/

/-- Strict positivity of the NK cell coordinate of `zeroTumorEq P` under `P.HasZeroTumorEq`. -/
theorem zeroTumorEq_one_pos {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq) :
    0 < zeroTumorEq P 1 := by
  rw [zeroTumorEq_apply_one]
  exact div_pos (mul_pos hP.isPositive.thH_pos hP.isPositive.sigN_pos) hP.zeroTumorLambda_pos

/-- Strict positivity of the CD8⁺ T cell coordinate of `zeroTumorEq P` under `P.HasZeroTumorEq`. -/
theorem zeroTumorEq_two_pos {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq) :
    0 < zeroTumorEq P 2 := by
  rw [zeroTumorEq_apply_two]; exact div_pos hP.isPositive.sigC_pos hP.zeroTumorCD8Denom_pos

/-- Strict positivity of the non-Treg CD4⁺ T cell coordinate of `zeroTumorEq P`. -/
theorem zeroTumorEq_three_pos {P : TumorImmuneParameters} (hP : P.IsPositive) :
    0 < zeroTumorEq P 3 := by
  rw [zeroTumorEq_apply_three]; exact div_pos hP.sigH_pos hP.thH_pos

/-- Strict positivity of the Treg coordinate of `zeroTumorEq P`. -/
theorem zeroTumorEq_four_pos {P : TumorImmuneParameters} (hP : P.IsPositive) :
    0 < zeroTumorEq P 4 := by
  rw [zeroTumorEq_apply_four]; exact div_pos hP.sigR_pos hP.thR_pos

/-- Strict positivity of the non-tBreg B cell coordinate of `zeroTumorEq P`. -/
theorem zeroTumorEq_five_pos {P : TumorImmuneParameters} (hP : P.IsPositive) :
    0 < zeroTumorEq P 5 := by
  rw [zeroTumorEq_apply_five]; exact div_pos hP.sigB_pos hP.thB_pos

/-- The zero-tumor equilibrium `zeroTumorEq P` lies in `ODE.nonnegOrthant (Fin 7)`. -/
theorem zeroTumorEq_mem_nonnegOrthant {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq) :
    zeroTumorEq P ∈ ODE.nonnegOrthant (Fin 7) := by
  rw [ODE.mem_nonnegOrthant_iff]; intro i; fin_cases i
  · simp
  · exact (zeroTumorEq_one_pos hP).le
  · exact (zeroTumorEq_two_pos hP).le
  · exact (zeroTumorEq_three_pos hP.isPositive).le
  · exact (zeroTumorEq_four_pos hP.isPositive).le
  · exact (zeroTumorEq_five_pos hP.isPositive).le
  · simp

/-- The state `zeroTumorEq P` is an exact equilibrium of `noRituximabField P`. -/
theorem noRituximabField_zeroTumorEq {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq) :
    noRituximabField P (zeroTumorEq P) = 0 := by
  have hpos := hP.isPositive
  have hthH : P.thH ≠ 0 := hpos.thH_pos.ne'
  have hthR : P.thR ≠ 0 := hpos.thR_pos.ne'
  have hthB : P.thB ≠ 0 := hpos.thB_pos.ne'
  have hlam : zeroTumorLambda P ≠ 0 := hP.zeroTumorLambda_pos.ne'
  have hcd8 : zeroTumorCD8Denom P ≠ 0 := hP.zeroTumorCD8Denom_pos.ne'
  have heta : P.eta2 * P.thH + P.sigH ≠ 0 :=
    (add_pos (mul_pos hpos.eta2_pos hpos.thH_pos) hpos.sigH_pos).ne'
  have heta' : P.eta2 + P.sigH / P.thH ≠ 0 :=
    (add_pos hpos.eta2_pos (div_pos hpos.sigH_pos hpos.thH_pos)).ne'
  ext i; fin_cases i
  · simp
  · change noRituximabField P (zeroTumorEq P) 1 = 0
    simp only [noRituximabField_apply_one, zeroTumorEq_apply_zero, zeroTumorEq_apply_one,
      zeroTumorEq_apply_three, zeroTumorEq_apply_four]
    field_simp [hthH, hlam]; rw [zeroTumorLambda_def]; ring
  · change noRituximabField P (zeroTumorEq P) 2 = 0
    simp only [noRituximabField_apply_two, zeroTumorEq_apply_zero, zeroTumorEq_apply_two,
      zeroTumorEq_apply_three, zeroTumorEq_apply_four]
    field_simp [hthH, heta', hcd8]; rw [zeroTumorCD8Denom_def]; field_simp [hthR, heta]; ring
  · change noRituximabField P (zeroTumorEq P) 3 = 0
    simp only [noRituximabField_apply_three, zeroTumorEq_apply_zero, zeroTumorEq_apply_three,
      zeroTumorEq_apply_six]
    field_simp [hthH]; ring
  · change noRituximabField P (zeroTumorEq P) 4 = 0
    simp only [noRituximabField_apply_four, zeroTumorEq_apply_four, zeroTumorEq_apply_six]
    field_simp [hthR]; ring
  · change noRituximabField P (zeroTumorEq P) 5 = 0
    simp only [noRituximabField_apply_five, zeroTumorEq_apply_zero, zeroTumorEq_apply_five]
    field_simp [hthB]; ring
  · simp

/-- Exact uniqueness of the zero-tumor equilibrium on `EuclideanSpace ℝ (Fin 7)`: under
`P.HasZeroTumorEq`, `zeroTumorEq P` is the unique state with vanishing tumor coordinate at which
`noRituximabField P` vanishes. -/
theorem zeroTumor_eq_iff {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq)
    (x : EuclideanSpace ℝ (Fin 7)) :
    (x 0 = 0 ∧ noRituximabField P x = 0) ↔ x = zeroTumorEq P := by
  constructor
  · rintro ⟨hx0, hfx⟩
    have hpos := hP.isPositive
    have hthH : P.thH ≠ 0 := hpos.thH_pos.ne'
    have h6 : x 6 = 0 := by
      have h := congr_arg (fun y : EuclideanSpace ℝ (Fin 7) ↦ y 6) hfx
      simp only [noRituximabField_apply_six, hx0, mul_zero, zero_mul, add_zero, PiLp.zero_apply,
        neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left hpos.thBT_pos.ne'
    have h5 : x 5 = P.sigB / P.thB := by
      have h := congr_arg (fun y : EuclideanSpace ℝ (Fin 7) ↦ y 5) hfx
      simp only [noRituximabField_apply_five, hx0, mul_zero, zero_mul, sub_zero,
        PiLp.zero_apply] at h
      exact (eq_div_iff hpos.thB_pos.ne').mpr (by linarith)
    have h4 : x 4 = P.sigR / P.thR := by
      have h := congr_arg (fun y : EuclideanSpace ℝ (Fin 7) ↦ y 4) hfx
      simp only [noRituximabField_apply_four, h6, mul_zero, add_zero, PiLp.zero_apply] at h
      exact (eq_div_iff hpos.thR_pos.ne').mpr (by linarith)
    have h3 : x 3 = P.sigH / P.thH := by
      have h := congr_arg (fun y : EuclideanSpace ℝ (Fin 7) ↦ y 3) hfx
      simp only [noRituximabField_apply_three, hx0, h6, mul_zero, zero_div, zero_mul, add_zero,
        sub_zero, PiLp.zero_apply] at h
      exact (eq_div_iff hthH).mpr (by linarith)
    have h1 : x 1 = P.thH * P.sigN / zeroTumorLambda P := by
      have h := congr_arg (fun y : EuclideanSpace ℝ (Fin 7) ↦ y 1) hfx
      simp only [noRituximabField_apply_one, hx0, h3, h4, mul_zero, zero_mul, sub_zero,
        PiLp.zero_apply] at h
      have h' : P.thH * (P.sigN - P.thN * x 1 - P.gamN * (P.sigR / P.thR) ^ P.deltaN * x 1 +
          P.kappa * (P.sigH / P.thH) * x 1) = 0 := by rw [h, mul_zero]
      have h'' : P.thH * (P.kappa * (P.sigH / P.thH) * x 1) = P.kappa * P.sigH * x 1 := by
        field_simp [hthH]
      have hlin : zeroTumorLambda P * x 1 = P.thH * P.sigN := by rw [zeroTumorLambda_def]; linarith
      exact (eq_div_iff hP.zeroTumorLambda_pos.ne').mpr (by linarith)
    have h2 : x 2 = P.sigC / zeroTumorCD8Denom P := by
      have h := congr_arg (fun y : EuclideanSpace ℝ (Fin 7) ↦ y 2) hfx
      simp only [noRituximabField_apply_two, hx0, h3, h4, mul_zero, zero_div, zero_mul, add_zero,
        sub_zero, PiLp.zero_apply] at h
      have heta : P.eta2 * P.thH + P.sigH ≠ 0 :=
        (add_pos (mul_pos hpos.eta2_pos hpos.thH_pos) hpos.sigH_pos).ne'
      have heta' : P.eta2 + P.sigH / P.thH ≠ 0 :=
        (add_pos hpos.eta2_pos (div_pos hpos.sigH_pos hpos.thH_pos)).ne'
      have hfrac : P.eta1 * (P.sigH / P.thH) / (P.eta2 + P.sigH / P.thH) =
          P.eta1 * P.sigH / (P.eta2 * P.thH + P.sigH) := by field_simp [hthH, heta, heta']
      rw [hfrac] at h
      have hlin : zeroTumorCD8Denom P * x 2 = P.sigC := by rw [zeroTumorCD8Denom_def]; linarith
      exact (eq_div_iff hP.zeroTumorCD8Denom_pos.ne').mpr (by linarith)
    ext i; fin_cases i <;> simp [hx0, h1, h2, h3, h4, h5, h6]
  · rintro rfl; exact ⟨zeroTumorEq_apply_zero P, noRituximabField_zeroTumorEq hP⟩

/-- Nonnegative-orthant characterization of `zeroTumorEq P` under `P.HasZeroTumorEq`. -/
theorem zeroTumor_mem_nonnegOrthant_eq_iff {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq)
    (x : EuclideanSpace ℝ (Fin 7)) :
    (x ∈ ODE.nonnegOrthant (Fin 7) ∧ x 0 = 0 ∧ noRituximabField P x = 0) ↔ x = zeroTumorEq P :=
  ⟨fun h ↦ (zeroTumor_eq_iff hP x).mp h.2,
    fun h ↦ h ▸ ⟨zeroTumorEq_mem_nonnegOrthant hP, zeroTumorEq_apply_zero P,
      noRituximabField_zeroTumorEq hP⟩⟩

/-! ### 2. Two-Sided Open-Neighborhood Fréchet Derivative at `zeroTumorEq` -/

private abbrev coordCLM (j : Fin 7) : EuclideanSpace ℝ (Fin 7) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 7 ↦ ℝ) j

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {u' v' : E →L[ℝ] ℝ} {x₀ : E}
    (hu : HasFDerivAt u u' x₀) (hv : HasFDerivAt v v' x₀) (hv0 : v x₀ ≠ 0) :
    HasFDerivAt (fun x ↦ u x / v x) ((v x₀)⁻¹ • u' + (u x₀ * (-(v x₀ ^ 2)⁻¹)) • v') x₀ := by
  have hinv := (hasDerivAt_inv hv0).comp_hasFDerivAt x₀ hv
  refine ((hu.mul hinv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv (u x) (v x))).congr_fderiv ?_
  ext y; simp [smul_eq_mul]; ring

private lemma abs_rpow_le_abs_rpow {r d : ℝ} (hd : 0 < d) : |r ^ d| ≤ |r| ^ d := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [abs_of_neg hr, Real.rpow_def_of_neg hr, Real.rpow_def_of_pos (neg_pos.mpr hr),
      ← Real.log_neg_eq_log r, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · simp [Real.zero_rpow hd.ne']
  · rw [abs_of_pos hr, abs_of_pos (Real.rpow_pos_of_pos hr d)]

private lemma tendsto_coord_rpow_zero {x₀ : EuclideanSpace ℝ (Fin 7)} (hx0 : x₀ 0 = 0)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 7) ↦ (x 0) ^ d) (𝓝 x₀) (𝓝 0) := by
  have hrpow := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
  rw [Real.zero_rpow hd.ne'] at hrpow
  have hnorm := hrpow.comp (by simpa using tendsto_norm_sub_self x₀)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hnorm)
  rw [Real.norm_eq_abs]
  exact (abs_rpow_le_abs_rpow hd).trans (by
    simpa [hx0] using Real.rpow_le_rpow (abs_nonneg _) (PiLp.norm_apply_le (x - x₀) 0) hd.le)

private lemma hasFDerivAt_hillLysis_at_zero {x₀ : EuclideanSpace ℝ (Fin 7)} (hx0 : x₀ 0 = 0)
    {j : Fin 7} (hj : 0 < x₀ j) {d : ℝ} (hd : 0 < d) (s lam : ℝ) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 7) ↦
        Real.exp (-lam * x 4) * (x j ^ d / (s * x 0 ^ d + x j ^ d)) * x 0)
      (Real.exp (-lam * x₀ 4) • coordCLM 0) x₀ := by
  set E : EuclideanSpace ℝ (Fin 7) → ℝ := fun x ↦ Real.exp (-lam * x 4)
  set D : EuclideanSpace ℝ (Fin 7) → ℝ := fun x ↦ s * x 0 ^ d + x j ^ d
  set L : ℝ := x₀ j ^ d
  have hL : 0 < L := Real.rpow_pos_of_pos hj d
  have hE_cont : ContinuousAt E x₀ := Real.continuous_exp.continuousAt.comp
    (continuousAt_const.mul (PiLp.continuous_apply 2 _ 4).continuousAt)
  have hD_tendsto : Tendsto D (𝓝 x₀) (𝓝 L) := by
    have h1 : Tendsto (fun x : EuclideanSpace ℝ (Fin 7) ↦ s * x 0 ^ d) (𝓝 x₀) (𝓝 0) := by
      simpa using (tendsto_coord_rpow_zero hx0 hd).const_mul s
    have h2 : Tendsto (fun x : EuclideanSpace ℝ (Fin 7) ↦ x j ^ d) (𝓝 x₀) (𝓝 L) :=
      (Real.continuousAt_rpow_const (x₀ j) d (Or.inl hj.ne')).tendsto.comp
        (PiLp.continuous_apply 2 _ j).continuousAt.tendsto
    simpa [D, L] using h1.add h2
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hE1 := hE_cont.tendsto.eventually (Metric.closedBall_mem_nhds (E x₀) hε2)
  have hE2 : ∀ᶠ x in 𝓝 x₀, |E x| ≤ E x₀ + 1 := by
    filter_upwards [hE_cont.tendsto.eventually (Metric.ball_mem_nhds (E x₀) one_pos)] with x hx
    rw [Real.dist_eq] at hx; rw [abs_of_nonneg (Real.exp_pos _).le]; linarith [(abs_lt.mp hx).2]
  have hsmall : Tendsto (fun x : EuclideanSpace ℝ (Fin 7) ↦
      (E x₀ + 1) * |s| * ‖x - x₀‖ ^ d / (L / 2)) (𝓝 x₀) (𝓝 0) := by
    have hrpow := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto
    rw [Real.zero_rpow hd.ne'] at hrpow
    have h0 := hrpow.comp (by simpa using tendsto_norm_sub_self x₀)
    simpa using (h0.const_mul ((E x₀ + 1) * |s|)).div_const (L / 2)
  filter_upwards [hE1, hE2, hD_tendsto.eventually (Ici_mem_nhds (half_lt_self hL)),
    hsmall.eventually (Iic_mem_nhds hε2)] with x hEx1 hEx2 hDx hRx
  have hDx_pos : 0 < D x := (half_pos hL).trans_le hDx
  have hx0_le : |x 0| ≤ ‖x - x₀‖ := by simpa [hx0] using PiLp.norm_apply_le (x - x₀) 0
  have hdecomp : E x * (x j ^ d / D x) * x 0 - E x₀ * (x₀ j ^ d / D x₀) * x₀ 0 -
      (E x₀ • coordCLM 0) (x - x₀) = (E x - E x₀) * x 0 - E x * (s * x 0 ^ d / D x) * x 0 := by
    simp only [hx0, mul_zero, sub_zero, smul_apply, coordCLM, PiLp.proj_apply, PiLp.sub_apply,
      smul_eq_mul]
    rw [show x j ^ d = D x - s * x 0 ^ d by simp [D]]; field_simp [hDx_pos.ne']; ring
  rw [hdecomp, Real.norm_eq_abs]
  have hb1 : |(E x - E x₀) * x 0| ≤ (ε / 2) * ‖x - x₀‖ := by
    rw [abs_mul]; exact mul_le_mul hEx1 hx0_le (abs_nonneg _) hε2.le
  have hb2 : |E x * (s * x 0 ^ d / D x) * x 0| ≤ (ε / 2) * ‖x - x₀‖ := by
    rw [show |E x * (s * x 0 ^ d / D x) * x 0| = (|E x| * |s| * |x 0 ^ d| / D x) * |x 0| by
      rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hDx_pos]; ring]
    have hpow := (abs_rpow_le_abs_rpow hd).trans (Real.rpow_le_rpow (abs_nonneg _) hx0_le hd.le)
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_right hEx2 (abs_nonneg s)) hpow (abs_nonneg _)
      (mul_nonneg (by positivity) (abs_nonneg s))
    exact mul_le_mul ((div_le_div₀ (by positivity) hnum (half_pos hL) hDx).trans hRx) hx0_le
      (abs_nonneg _) hε2.le
  calc |(E x - E x₀) * x 0 - E x * (s * x 0 ^ d / D x) * x 0|
      ≤ |(E x - E x₀) * x 0| + |E x * (s * x 0 ^ d / D x) * x 0| := abs_sub _ _
    _ ≤ (ε / 2) * ‖x - x₀‖ + (ε / 2) * ‖x - x₀‖ := add_le_add hb1 hb2
    _ = ε * ‖x - x₀‖ := by ring

private lemma hasFDerivAt_noRituximabField_zero {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) :
    HasFDerivAt (fun x ↦ noRituximabField P x 0)
      (∑ j : Fin 7, zeroTumorJacobian P 0 j • coordCLM j) (zeroTumorEq P) := by
  set x₀ := zeroTumorEq P
  have hx0 : x₀ 0 = 0 := zeroTumorEq_apply_zero P
  have hc0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 0
  have hlog := (hc0.const_mul P.a).mul ((hasFDerivAt_const (1 : ℝ) x₀).sub (hc0.const_mul P.b))
  have hNK := (hasFDerivAt_hillLysis_at_zero hx0 (zeroTumorEq_one_pos hP)
    hP.isPositive.delta_pos P.sN P.lamR).const_mul P.c
  have hCD8 := (hasFDerivAt_hillLysis_at_zero hx0 (zeroTumorEq_two_pos hP)
    hP.isPositive.l_pos P.sC 0).const_mul P.d
  refine (((hlog.sub hNK).sub hCD8).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [noRituximabField_apply_zero, mul_assoc]))
    |>.congr_fderiv ?_
  have hexp_eq : -(P.lamR * (P.sigR / P.thR)) = -(P.lamR * P.sigR) / P.thR := by ring
  ext v
  simp [Fin.sum_univ_seven, zeroTumorJacobian_apply, zeroTumorA11_def, x₀, hx0,
    zeroTumorEq_apply_four, mul_div_assoc, coordCLM, hexp_eq]
  ring

private lemma hasFDerivAt_noRituximabField_one {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) :
    HasFDerivAt (fun x ↦ noRituximabField P x 1)
      (∑ j : Fin 7, zeroTumorJacobian P 1 j • coordCLM j) (zeroTumorEq P) := by
  set x₀ := zeroTumorEq P
  have hc0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 0
  have hc1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 1
  have hc3 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 3
  have hc4 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 4
  have hrpow := hc4.rpow_const (p := P.deltaN) (Or.inl (zeroTumorEq_four_pos hP.isPositive).ne')
  have hd := ((((hasFDerivAt_const P.sigN x₀).sub (hc1.const_mul P.thN)).sub
    ((hc0.const_mul P.p).mul hc1)).sub ((hrpow.const_mul P.gamN).mul hc1)).add
    ((hc3.const_mul P.kappa).mul hc1)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [noRituximabField_apply_one])).congr_fderiv ?_
  have hthH : P.thH ≠ 0 := hP.isPositive.thH_pos.ne'
  have hlam : zeroTumorLambda P ≠ 0 := hP.zeroTumorLambda_pos.ne'
  ext v; simp [Fin.sum_univ_seven, zeroTumorJacobian_apply, coordCLM, x₀]
  field_simp [hthH, hlam]
  rw [zeroTumorLambda_def, div_eq_mul_inv]
  ring

private lemma hasFDerivAt_noRituximabField_two {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) :
    HasFDerivAt (fun x ↦ noRituximabField P x 2)
      (∑ j : Fin 7, zeroTumorJacobian P 2 j • coordCLM j) (zeroTumorEq P) := by
  set x₀ := zeroTumorEq P
  have hpos := hP.isPositive
  have hc0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 0
  have hc1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 1
  have hc2 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 2
  have hc3 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 3
  have hc4 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 4
  have hkC : P.kC + x₀ 0 ≠ 0 := by simp [x₀, hpos.kC_pos.ne']
  have heta : P.eta2 + x₀ 3 ≠ 0 := (add_pos hpos.eta2_pos (zeroTumorEq_three_pos hpos)).ne'
  have hdiv0 := (hasFDerivAt_div_real (hc0.const_mul P.jC)
    ((hasFDerivAt_const P.kC x₀).add hc0) hkC).mul hc2
  have hdiv3 := (hasFDerivAt_div_real (hc3.const_mul P.eta1)
    ((hasFDerivAt_const P.eta2 x₀).add hc3) heta).mul hc2
  have hd := ((((((hasFDerivAt_const P.sigC x₀).sub (hc2.const_mul P.thC)).sub
    ((hc0.const_mul P.q).mul hc2)).sub ((hc4.const_mul P.gamC).mul hc2)).add
    ((hc1.const_mul P.r).mul hc0)).add hdiv0).add hdiv3
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    simp [noRituximabField_apply_two])).congr_fderiv ?_
  have hthH : P.thH ≠ 0 := hpos.thH_pos.ne'
  have hthR : P.thR ≠ 0 := hpos.thR_pos.ne'
  have hkC' : P.kC ≠ 0 := hpos.kC_pos.ne'
  have hlam : zeroTumorLambda P ≠ 0 := hP.zeroTumorLambda_pos.ne'
  have hcd8 : zeroTumorCD8Denom P ≠ 0 := hP.zeroTumorCD8Denom_pos.ne'
  have heta1 : P.eta2 * P.thH + P.sigH ≠ 0 :=
    (add_pos (mul_pos hpos.eta2_pos hpos.thH_pos) hpos.sigH_pos).ne'
  have heta' : P.eta2 + P.sigH / P.thH ≠ 0 :=
    (add_pos hpos.eta2_pos (div_pos hpos.sigH_pos hpos.thH_pos)).ne'
  have hbig_eq : P.gamC * P.sigR * (P.eta2 * P.thH + P.sigH) +
      P.sigH * P.thR * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH * P.thR =
      zeroTumorCD8Denom P * P.thR * (P.eta2 * P.thH + P.sigH) := by
    rw [zeroTumorCD8Denom_def]; field_simp [hthR, heta1]; ring
  have hbigk_eq : P.gamC * P.kC * P.sigR * (P.eta2 * P.thH + P.sigH) +
      P.kC * P.thR * (P.sigH * (P.thC - P.eta1) + P.eta2 * P.thC * P.thH) =
      P.kC * (zeroTumorCD8Denom P * P.thR * (P.eta2 * P.thH + P.sigH)) := by
    rw [← hbig_eq]; ring
  have h1 : zeroTumorA31 P = (P.jC / P.kC - P.q) * (P.sigC / zeroTumorCD8Denom P) +
      P.r * (P.thH * P.sigN / zeroTumorLambda P) := by
    rw [zeroTumorA31_def, hbigk_eq]; field_simp [hthR, hkC', hlam, hcd8, heta1]
  have h3 : zeroTumorA34 P =
      P.eta1 * P.eta2 / (P.eta2 + P.sigH / P.thH) ^ 2 * (P.sigC / zeroTumorCD8Denom P) := by
    rw [zeroTumorA34_def, hbig_eq]; field_simp [hthH, hthR, hcd8, heta1, heta']
  ext v
  have h3v : ((3 : Fin 7) : ℕ) = 3 := rfl
  have h4v : ((4 : Fin 7) : ℕ) = 4 := rfl
  rw [Fin.sum_univ_seven]
  simp only [Fin.isValue, add_apply, sub_apply, smul_apply, zero_apply, Pi.add_apply, coordCLM,
    PiLp.proj_apply, zeroTumorJacobian_apply, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h4v, x₀,
    zeroTumorEq_apply_zero, zeroTumorEq_apply_one, zeroTumorEq_apply_two, zeroTumorEq_apply_three,
    zeroTumorEq_apply_four, smul_eq_mul]
  rw [h1, zeroTumorA33_def, h3]
  have hneg_cd8 : -zeroTumorCD8Denom P ≠ 0 := neg_ne_zero.mpr hcd8
  field_simp [hthH, hthR, hkC', hlam, hcd8, hneg_cd8, heta']
  rw [zeroTumorCD8Denom_def]
  field_simp [hthR, heta1]
  ring

/-- **Full two-sided Fréchet derivative of `noRituximabField P` at `zeroTumorEq P`**: for all
admissible parameter sets (`P.HasZeroTumorEq`, including arbitrary positive Hill exponents
`0 < P.delta < 1` or `1 ≤ P.delta`), `noRituximabField P` is Fréchet-differentiable at
`zeroTumorEq P` on `EuclideanSpace ℝ (Fin 7)` with derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P)`. -/
theorem hasFDerivAt_noRituximabField_zeroTumorEq {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) :
    HasFDerivAt (noRituximabField P)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P)) (zeroTumorEq P) := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i; rw [hasFDerivWithinAt_univ]
  have hlin : (PiLp.proj 2 (fun _ : Fin 7 ↦ ℝ) i).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P)) =
      ∑ j : Fin 7, zeroTumorJacobian P i j • coordCLM j := by
    ext v; simp [ContinuousLinearMap.comp_apply, Matrix.mulVec, dotProduct, coordCLM,
      Fin.sum_univ_seven]
  rw [hlin]
  set x₀ := zeroTumorEq P
  have hpos := hP.isPositive
  have hc0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 0
  have hc3 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 3
  have hc4 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 4
  have hc5 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 5
  have hc6 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x₀ 6
  fin_cases i
  · exact hasFDerivAt_noRituximabField_zero hP
  · exact hasFDerivAt_noRituximabField_one hP
  · exact hasFDerivAt_noRituximabField_two hP
  · change HasFDerivAt (fun x ↦ noRituximabField P x 3)
      (∑ j : Fin 7, zeroTumorJacobian P 3 j • coordCLM j) x₀
    have hkH : P.kH + x₀ 0 ≠ 0 := by simp [x₀, hpos.kH_pos.ne']
    have hdiv := ((hasFDerivAt_div_real (hc0.const_mul P.jH)
      ((hasFDerivAt_const P.kH x₀).add hc0) hkH).mul hc5).mul hc3
    have hd := (((hasFDerivAt_const P.sigH x₀).sub (hc3.const_mul P.thH)).add hdiv).sub
      ((hc3.const_mul P.c1).mul hc6)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [noRituximabField_apply_three])).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_seven, zeroTumorJacobian_apply, coordCLM, x₀]
    field_simp [hpos.thH_pos.ne', hpos.thB_pos.ne', hpos.kH_pos.ne']; ring
  · change HasFDerivAt (fun x ↦ noRituximabField P x 4)
      (∑ j : Fin 7, zeroTumorJacobian P 4 j • coordCLM j) x₀
    have hd := ((hasFDerivAt_const P.sigR x₀).sub (hc4.const_mul P.thR)).add
      ((hc3.const_mul P.c1).mul hc6)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [noRituximabField_apply_four])).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_seven, zeroTumorJacobian_apply, coordCLM, x₀, mul_div_assoc]
  · change HasFDerivAt (fun x ↦ noRituximabField P x 5)
      (∑ j : Fin 7, zeroTumorJacobian P 5 j • coordCLM j) x₀
    have hd := ((hasFDerivAt_const P.sigB x₀).sub (hc5.const_mul P.thB)).sub
      ((hc0.const_mul P.c2).mul hc5)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [noRituximabField_apply_five])).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_seven, zeroTumorJacobian_apply, coordCLM, x₀, mul_div_assoc]; ring
  · change HasFDerivAt (fun x ↦ noRituximabField P x 6)
      (∑ j : Fin 7, zeroTumorJacobian P 6 j • coordCLM j) x₀
    have hd := (hc6.const_mul (-P.thBT)).add ((hc0.const_mul P.c2).mul hc5)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [noRituximabField_apply_six])).congr_fderiv ?_
    ext v; simp [Fin.sum_univ_seven, zeroTumorJacobian_apply, coordCLM, x₀, mul_div_assoc]; ring

/-! ### 3. Characteristic Polynomial, Eigenvalues, Hurwitz Criterion, and Invariance -/

private def zeroTumorTriangPerm : Fin 7 ≃ Fin 7 where
  toFun := ![0, 5, 6, 3, 4, 2, 1]
  invFun := ![0, 6, 5, 3, 4, 1, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Factored characteristic polynomial of `zeroTumorJacobian P` for every parameter set `P`. -/
theorem charpoly_zeroTumorJacobian (P : TumorImmuneParameters) :
    (zeroTumorJacobian P).charpoly =
      ∏ i : Fin 7, (Polynomial.X - Polynomial.C (zeroTumorEig P i)) := by
  set M : Matrix (Fin 7) (Fin 7) ℝ :=
    ((zeroTumorJacobian P).reindex zeroTumorTriangPerm.symm zeroTumorTriangPerm.symm)ᵀ
  have hchar : (zeroTumorJacobian P).charpoly = M.charpoly := by
    rw [← Matrix.charpoly_reindex zeroTumorTriangPerm.symm (zeroTumorJacobian P),
      ← Matrix.charpoly_transpose]
  have hupper : M.IsUpperTriangular := fun i j hij ↦ by
    change zeroTumorJacobian P (zeroTumorTriangPerm j) (zeroTumorTriangPerm i) = 0
    fin_cases i <;> fin_cases j <;>
      simp [Fin.isValue, zeroTumorTriangPerm, zeroTumorJacobian_apply] at hij ⊢
  rw [hchar, Matrix.charpoly_of_isUpperTriangular M hupper]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  change zeroTumorJacobian P (zeroTumorTriangPerm i) (zeroTumorTriangPerm i) = zeroTumorEig P i
  fin_cases i <;>
    simp [Fin.isValue, zeroTumorTriangPerm, zeroTumorJacobian_apply, zeroTumorEig_def]

/-- Complex characteristic roots of `zeroTumorJacobian P` coincide with `zeroTumorEig P i`. -/
theorem aeval_charpoly_zeroTumorJacobian_eq_zero_iff (P : TumorImmuneParameters) (z : ℂ) :
    Polynomial.aeval z (zeroTumorJacobian P).charpoly = 0 ↔
      ∃ i : Fin 7, z = (zeroTumorEig P i : ℂ) := by
  rw [charpoly_zeroTumorJacobian, map_prod, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi ▸ by simp⟩⟩
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at hi
  exact sub_eq_zero.mp (by simpa using hi)

/-- Real characteristic roots of `zeroTumorJacobian P` coincide with `zeroTumorEig P i`. -/
theorem eval_charpoly_zeroTumorJacobian_eq_zero_iff (P : TumorImmuneParameters) (μ : ℝ) :
    (zeroTumorJacobian P).charpoly.eval μ = 0 ↔ ∃ i : Fin 7, μ = zeroTumorEig P i := by
  rw [charpoly_zeroTumorJacobian, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, by simpa [sub_eq_zero] using hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi ▸ by simp⟩⟩

/-- Every eigenvalue `zeroTumorEig P i` admits a nonzero real eigenvector in
`EuclideanSpace ℝ (Fin 7)` for `Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P)`. -/
theorem exists_eigenvector_zeroTumorJacobian (P : TumorImmuneParameters) (i : Fin 7) :
    ∃ v : EuclideanSpace ℝ (Fin 7), v ≠ 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P) v = zeroTumorEig P i • v := by
  have hroot := (eval_charpoly_zeroTumorJacobian_eq_zero_iff P (zeroTumorEig P i)).mpr ⟨i, rfl⟩
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hroot
  obtain ⟨w, hw, hmv⟩ := hroot
  refine ⟨WithLp.toLp 2 w,
    fun h0 ↦ hw (funext fun k ↦ congr_arg (fun u : EuclideanSpace ℝ (Fin 7) ↦ u k) h0), ?_⟩
  rw [Matrix.toEuclideanCLM_toLp]
  have heq : zeroTumorJacobian P *ᵥ w = zeroTumorEig P i • w := by
    ext k; have hk := congr_fun hmv k
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Pi.zero_apply,
      Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  rw [heq]; rfl

/-- Under `P.HasZeroTumorEq`, all six immune eigenvalues (`i ≠ 0`) are strictly negative. -/
theorem zeroTumorEig_neg_of_ne_zero {P : TumorImmuneParameters} (hP : P.HasZeroTumorEq)
    {i : Fin 7} (hi : i ≠ 0) : zeroTumorEig P i < 0 := by
  have hpos := hP.isPositive
  fin_cases i
  · exact absurd rfl hi
  · simpa using neg_lt_zero.mpr hpos.thB_pos
  · simpa using neg_lt_zero.mpr hpos.thBT_pos
  · simpa using neg_lt_zero.mpr hpos.thH_pos
  · simpa using neg_lt_zero.mpr hpos.thR_pos
  · change zeroTumorEig P 5 < 0; simp only [zeroTumorEig_apply_five, zeroTumorA33_def]
    exact neg_lt_zero.mpr hP.zeroTumorCD8Denom_pos
  · change zeroTumorEig P 6 < 0; simp only [zeroTumorEig_apply_six]
    exact neg_lt_zero.mpr (div_pos hP.zeroTumorLambda_pos hpos.thH_pos)

/-- **Hurwitz stability criterion at the zero-tumor equilibrium**: under `P.HasZeroTumorEq`,
`zeroTumorJacobian P` is Hurwitz stable if and only if `zeroTumorA11 P < 0`. -/
theorem isHurwitzStable_zeroTumorJacobian_iff {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) :
    (zeroTumorJacobian P).IsHurwitzStable ↔ zeroTumorA11 P < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  refine ⟨fun h ↦ ?_, fun hA11 z hz ↦ ?_⟩
  · have h0 := (aeval_charpoly_zeroTumorJacobian_eq_zero_iff P (zeroTumorEig P 0 : ℂ)).mpr ⟨0, rfl⟩
    simpa [zeroTumorEig_apply_zero] using h (zeroTumorEig P 0 : ℂ) h0
  · obtain ⟨i, rfl⟩ := (aeval_charpoly_zeroTumorJacobian_eq_zero_iff P z).mp hz
    rw [Complex.ofReal_re]
    by_cases hi : i = 0
    · simpa [hi] using hA11
    · exact zeroTumorEig_neg_of_ne_zero hP hi

/-- Explicit parameter inequality equivalent to `zeroTumorA11 P < 0`. -/
theorem zeroTumorA11_lt_zero_iff (P : TumorImmuneParameters) :
    zeroTumorA11 P < 0 ↔ P.a - P.d < P.c * Real.exp (-P.lamR * P.sigR / P.thR) := by
  rw [zeroTumorA11_def]; constructor <;> intro h <;> linarith

/-- Explicit parameter inequality equivalent to `0 < zeroTumorA11 P`. -/
theorem zeroTumorA11_pos_iff (P : TumorImmuneParameters) :
    0 < zeroTumorA11 P ↔ P.c * Real.exp (-P.lamR * P.sigR / P.thR) < P.a - P.d := by
  rw [zeroTumorA11_def]; constructor <;> intro h <;> linarith

/-- Under `P.HasZeroTumorEq`, `zeroTumorJacobian P` is spectrally hyperbolic iff
`zeroTumorA11 P ≠ 0`. -/
theorem isSpectrallyHyperbolic_zeroTumorJacobian_iff {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) :
    (zeroTumorJacobian P).IsSpectrallyHyperbolic ↔ zeroTumorA11 P ≠ 0 := by
  rw [Matrix.isSpectrallyHyperbolic_iff]
  refine ⟨fun h h0 ↦ h 0 ((aeval_charpoly_zeroTumorJacobian_eq_zero_iff P 0).mpr
    ⟨0, by simp [h0]⟩) Complex.zero_re, fun hne z hz ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (aeval_charpoly_zeroTumorJacobian_eq_zero_iff P z).mp hz
  rw [Complex.ofReal_re]
  by_cases hi : i = 0
  · simpa [hi] using hne
  · exact (zeroTumorEig_neg_of_ne_zero hP hi).ne

/-- **Invariance of the zero-tumor equilibrium, Jacobian, spectrum, and Hurwitz stability with
respect to the Hill ratio parameters `(delta, sN, l, sC)`**. -/
theorem zeroTumor_ratio_params_invariance (P : TumorImmuneParameters)
    {delta' sN' l' sC' : ℝ} (hdelta' : 0 < delta') (hsN' : 0 < sN')
    (hl' : 0 < l') (hsC' : 0 < sC') :
    let P' : TumorImmuneParameters := { P with delta := delta', sN := sN', l := l', sC := sC' }
    zeroTumorEq P' = zeroTumorEq P ∧ zeroTumorJacobian P' = zeroTumorJacobian P ∧
      zeroTumorEig P' = zeroTumorEig P ∧ (P.HasZeroTumorEq → P'.HasZeroTumorEq) ∧
      ((zeroTumorJacobian P').IsHurwitzStable ↔ (zeroTumorJacobian P).IsHurwitzStable) := by
  intro P'
  have hlam : zeroTumorLambda P' = zeroTumorLambda P := by simp [zeroTumorLambda_def, P']
  have hcd8 : zeroTumorCD8Denom P' = zeroTumorCD8Denom P := by simp [zeroTumorCD8Denom_def, P']
  have ha11 : zeroTumorA11 P' = zeroTumorA11 P := by simp [zeroTumorA11_def, P']
  have ha31 : zeroTumorA31 P' = zeroTumorA31 P := by simp [zeroTumorA31_def, hlam, P']
  have ha33 : zeroTumorA33 P' = zeroTumorA33 P := by simp [zeroTumorA33_def, hcd8]
  have ha34 : zeroTumorA34 P' = zeroTumorA34 P := by simp [zeroTumorA34_def, P']
  have heq : zeroTumorEq P' = zeroTumorEq P := by ext i; simp [zeroTumorEq_def, hlam, hcd8, P']
  have hjac : zeroTumorJacobian P' = zeroTumorJacobian P := by
    ext i j; simp [zeroTumorJacobian_apply, hlam, ha11, ha31, ha33, ha34, P']
  have heig : zeroTumorEig P' = zeroTumorEig P := by
    ext i; simp [zeroTumorEig_def, hlam, ha11, ha33, P']
  refine ⟨heq, hjac, heig, fun hP ↦ ?_, by rw [hjac]⟩
  rw [TumorImmuneParameters.hasZeroTumorEq_iff, TumorImmuneParameters.isPositive_iff, hlam, hcd8]
  have hp := hP.isPositive
  exact ⟨⟨hp.a_pos, hp.b_pos, hp.lamR_pos, hp.c_pos, hdelta', hsN', hp.d_pos, hl', hsC',
    hp.sigN_pos, hp.thN_pos, hp.p_pos, hp.gamN_pos, hp.deltaN_pos, hp.kappa_pos, hp.sigC_pos,
    hp.thC_pos, hp.q_pos, hp.gamC_pos, hp.r_pos, hp.jC_pos, hp.kC_pos, hp.eta1_pos,
    hp.eta2_pos, hp.sigH_pos, hp.thH_pos, hp.jH_pos, hp.kH_pos, hp.c1_pos, hp.sigR_pos,
    hp.thR_pos, hp.sigB_pos, hp.thB_pos, hp.c2_pos, hp.gamB_pos, hp.thBT_pos, hp.thX_pos⟩,
    hP.zeroTumorLambda_pos, hP.zeroTumorCD8Denom_pos⟩

/-! ### 4. Parameter Admissibility, Nonlinear Local Exponential Stability, and Breakdown -/

private lemma zeroTumorLambda_table2ParametersOf_pos (c delta sN : ℝ) :
    0 < zeroTumorLambda (table2ParametersOf c delta sN) := by
  rw [zeroTumorLambda_def, table2ParametersOf_def]
  have hsqrt : (15488 : ℝ) ≤ ((9240000 : ℝ) / (3851 / 100000)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by norm_num)
  linarith

private lemma zeroTumorCD8Denom_table2ParametersOf_pos (c delta sN : ℝ) :
    0 < zeroTumorCD8Denom (table2ParametersOf c delta sN) := by
  rw [zeroTumorCD8Denom_def, table2ParametersOf_def]; norm_num

/-- Every `table2ParametersOf c delta sN` with `0 < c`, `0 < delta`, `0 < sN` satisfies
`HasZeroTumorEq`. -/
theorem table2ParametersOf_hasZeroTumorEq {c delta sN : ℝ}
    (hc : 0 < c) (hdelta : 0 < delta) (hsN : 0 < sN) :
    (table2ParametersOf c delta sN).HasZeroTumorEq :=
  (TumorImmuneParameters.hasZeroTumorEq_iff _).mpr
    ⟨table2ParametersOf_isPositive hc hdelta hsN,
      zeroTumorLambda_table2ParametersOf_pos c delta sN,
      zeroTumorCD8Denom_table2ParametersOf_pos c delta sN⟩

/-- Admissibility of the baseline parameter set `table2Baseline`. -/
theorem table2Baseline_hasZeroTumorEq : table2Baseline.HasZeroTumorEq := by
  rw [table2Baseline_def]; exact table2ParametersOf_hasZeroTumorEq
    (by norm_num) (by norm_num) (by norm_num)

/-- Admissibility of the MDA-MB-231/luc fitted parameter set `table2MDA231`. -/
theorem table2MDA231_hasZeroTumorEq : table2MDA231.HasZeroTumorEq := by
  rw [table2MDA231_def]; exact table2ParametersOf_hasZeroTumorEq
    (by norm_num) (by norm_num) (by norm_num)

/-- Admissibility of the MDA-MB-453 fitted parameter set `table2MDA453`. -/
theorem table2MDA453_hasZeroTumorEq : table2MDA453.HasZeroTumorEq := by
  rw [table2MDA453_def]; exact table2ParametersOf_hasZeroTumorEq
    (by norm_num) (by norm_num) (by norm_num)

/-- Admissibility of the `table2Fig10 delta` parameter family for `0 < delta`. -/
theorem table2Fig10_hasZeroTumorEq {delta : ℝ} (hdelta : 0 < delta) :
    (table2Fig10 delta).HasZeroTumorEq := by
  rw [table2Fig10_def]; exact table2ParametersOf_hasZeroTumorEq (by norm_num) hdelta (by norm_num)

/-- Admissibility of the immune-surveillance breakdown parameter set `table2Breakdown`. -/
theorem table2Breakdown_hasZeroTumorEq : table2Breakdown.HasZeroTumorEq := by
  rw [TumorImmuneParameters.hasZeroTumorEq_iff]
  refine ⟨table2Breakdown_isPositive, ?_, ?_⟩
  · rw [show zeroTumorLambda table2Breakdown =
      zeroTumorLambda (table2ParametersOf (1 / 10) 1 25) by
        simp [zeroTumorLambda_def, table2Breakdown_def]]
    exact zeroTumorLambda_table2ParametersOf_pos _ _ _
  · rw [show zeroTumorCD8Denom table2Breakdown =
      zeroTumorCD8Denom (table2ParametersOf (1 / 10) 1 25) by
        simp [zeroTumorCD8Denom_def, table2Breakdown_def]]
    exact zeroTumorCD8Denom_table2ParametersOf_pos _ _ _

/-- For every `c ≥ 0` and arbitrary `delta, sN`, `zeroTumorA11 (table2ParametersOf c delta sN)`
is strictly negative. -/
theorem zeroTumorA11_table2ParametersOf_neg {c : ℝ} (hc : 0 ≤ c) (delta sN : ℝ) :
    zeroTumorA11 (table2ParametersOf c delta sN) < 0 := by
  rw [zeroTumorA11_def, table2ParametersOf_def]
  linarith [mul_nonneg hc (Real.exp_pos (-(1 / 10 ^ 8 : ℝ) * 9240000 / (3851 / 100000))).le]

/-- Hurwitz stability of `zeroTumorJacobian (table2ParametersOf c delta sN)` for all `0 < c`,
`0 < delta`, and `0 < sN`. -/
theorem isHurwitzStable_zeroTumorJacobian_table2ParametersOf {c delta sN : ℝ}
    (hc : 0 < c) (hdelta : 0 < delta) (hsN : 0 < sN) :
    (zeroTumorJacobian (table2ParametersOf c delta sN)).IsHurwitzStable :=
  (isHurwitzStable_zeroTumorJacobian_iff (table2ParametersOf_hasZeroTumorEq hc hdelta hsN)).mpr
    (zeroTumorA11_table2ParametersOf_neg hc.le delta sN)

/-- Hurwitz stability across the entire fitted parameter intervals
`c ∈ [11.2263, 19.6448]`, `delta ∈ [0.8249, 1.33332]`, and `sN ∈ [3.85119, 39.222]`. -/
theorem isHurwitzStable_zeroTumorJacobian_table2FittedBox {c delta sN : ℝ}
    (hc : c ∈ Set.Icc (112263 / 10000) (196448 / 10000))
    (hdelta : delta ∈ Set.Icc (8249 / 10000) (133332 / 100000))
    (hsN : sN ∈ Set.Icc (385119 / 100000) (39222 / 1000)) :
    (zeroTumorJacobian (table2ParametersOf c delta sN)).IsHurwitzStable :=
  isHurwitzStable_zeroTumorJacobian_table2ParametersOf
    (by linarith [hc.1]) (by linarith [hdelta.1]) (by linarith [hsN.1])

/-- **Nonlinear local exponential asymptotic stability of `zeroTumorEq P`**: whenever
`P.HasZeroTumorEq` and `zeroTumorA11 P < 0`, for every radius `r > 0` there exist `δ ∈ (0, r)`,
`K ≥ 1`, and `α > 0` such that every trajectory of `noRituximabField P` on `[0, ∞)` starting
within `δ` of `zeroTumorEq P` stays in the `r`-ball and decays exponentially to `zeroTumorEq P`. -/
theorem exists_ball_localExpDecay_zeroTumorEq {P : TumorImmuneParameters}
    (hP : P.HasZeroTumorEq) (hA11 : zeroTumorA11 P < 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 7), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField P (x t)) (Set.Ici 0) t) →
        ‖x 0 - zeroTumorEq P‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - zeroTumorEq P‖ < r ∧
          ‖x t - zeroTumorEq P‖ ≤ K * Real.exp (-α * t) * ‖x 0 - zeroTumorEq P‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (noRituximabField_zeroTumorEq hP) (hasFDerivAt_noRituximabField_zeroTumorEq hP)
    ((Matrix.isHurwitzStable_toEuclideanCLM_iff (zeroTumorJacobian P)).mpr
      ((isHurwitzStable_zeroTumorJacobian_iff hP).mpr hA11))

/-- Nonlinear local exponential stability across `table2ParametersOf c delta sN` for all
`0 < c`, `0 < delta`, and `0 < sN`. -/
theorem exists_ball_localExpDecay_table2ParametersOf {c delta sN r : ℝ}
    (hc : 0 < c) (hdelta : 0 < delta) (hsN : 0 < sN) (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 7), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField (table2ParametersOf c delta sN) (x t))
            (Set.Ici 0) t) →
        ‖x 0 - zeroTumorEq (table2ParametersOf c delta sN)‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - zeroTumorEq (table2ParametersOf c delta sN)‖ < r ∧
          ‖x t - zeroTumorEq (table2ParametersOf c delta sN)‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - zeroTumorEq (table2ParametersOf c delta sN)‖ :=
  exists_ball_localExpDecay_zeroTumorEq
    (table2ParametersOf_hasZeroTumorEq hc hdelta hsN)
    (zeroTumorA11_table2ParametersOf_neg hc.le delta sN) hr

/-- Nonlinear local exponential stability of `zeroTumorEq table2Baseline`. -/
theorem exists_ball_localExpDecay_table2Baseline {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 7), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField table2Baseline (x t)) (Set.Ici 0) t) →
        ‖x 0 - zeroTumorEq table2Baseline‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - zeroTumorEq table2Baseline‖ < r ∧
          ‖x t - zeroTumorEq table2Baseline‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - zeroTumorEq table2Baseline‖ := by
  rw [table2Baseline_def]
  exact exists_ball_localExpDecay_table2ParametersOf (by norm_num) (by norm_num) (by norm_num) hr

/-- Nonlinear local exponential stability of `zeroTumorEq table2MDA231`. -/
theorem exists_ball_localExpDecay_table2MDA231 {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 7), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField table2MDA231 (x t)) (Set.Ici 0) t) →
        ‖x 0 - zeroTumorEq table2MDA231‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - zeroTumorEq table2MDA231‖ < r ∧
          ‖x t - zeroTumorEq table2MDA231‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - zeroTumorEq table2MDA231‖ := by
  rw [table2MDA231_def]
  exact exists_ball_localExpDecay_table2ParametersOf (by norm_num) (by norm_num) (by norm_num) hr

/-- Nonlinear local exponential stability of `zeroTumorEq table2MDA453`. -/
theorem exists_ball_localExpDecay_table2MDA453 {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 7), ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField table2MDA453 (x t)) (Set.Ici 0) t) →
        ‖x 0 - zeroTumorEq table2MDA453‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - zeroTumorEq table2MDA453‖ < r ∧
          ‖x t - zeroTumorEq table2MDA453‖ ≤
            K * Real.exp (-α * t) * ‖x 0 - zeroTumorEq table2MDA453‖ := by
  rw [table2MDA453_def]
  exact exists_ball_localExpDecay_table2ParametersOf (by norm_num) (by norm_num) (by norm_num) hr

/-- Strict positivity of `zeroTumorA11 table2Breakdown` (`c = 0.1`, `d = 0.1`). -/
theorem zeroTumorA11_table2Breakdown_pos : 0 < zeroTumorA11 table2Breakdown := by
  rw [zeroTumorA11_def, table2Breakdown_def, table2ParametersOf_def]
  have hexp_lt : Real.exp (-(1 / 10 ^ 8 : ℝ) * 9240000 / (3851 / 100000)) < Real.exp (-2) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hexp_inv : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg]; simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) hexp2
  linarith

/-- Whenever `0 < zeroTumorA11 P`, `zeroTumorJacobian P` is not Hurwitz stable. -/
theorem not_isHurwitzStable_zeroTumorJacobian_of_zeroTumorA11_pos {P : TumorImmuneParameters}
    (hA11 : 0 < zeroTumorA11 P) : ¬ (zeroTumorJacobian P).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro h
  have h0 := (aeval_charpoly_zeroTumorJacobian_eq_zero_iff P (zeroTumorEig P 0 : ℂ)).mpr ⟨0, rfl⟩
  linarith [show zeroTumorA11 P < 0 by simpa [zeroTumorEig_apply_zero] using h _ h0]

/-- The zero-tumor Jacobian at `table2Breakdown` is not Hurwitz stable. -/
theorem not_isHurwitzStable_zeroTumorJacobian_table2Breakdown :
    ¬ (zeroTumorJacobian table2Breakdown).IsHurwitzStable :=
  not_isHurwitzStable_zeroTumorJacobian_of_zeroTumorA11_pos zeroTumorA11_table2Breakdown_pos

/-- **Quantitative linearized Lyapunov instability** when `0 < zeroTumorA11 P`. -/
theorem not_lyapunov_stable_zeroTumorJacobian_of_zeroTumorA11_pos {P : TumorImmuneParameters}
    (hA11 : 0 < zeroTumorA11 P) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 7),
      ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P)) 0 y ∧
        ‖y t₀‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t‖ := by
  obtain ⟨v, hv, hev⟩ := exists_eigenvector_zeroTumorJacobian P 0
  rw [zeroTumorEig_apply_zero] at hev
  obtain ⟨y, hy, hy0, t, ht, hge⟩ := ODE.not_lyapunov_stable_at_of_exists_pos_eigenvalue
    (ODE.isLinearSol_zero_zero (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian P)))
    ⟨zeroTumorA11 P, v, hA11, hv, hev⟩ t₀ hδ
  exact ⟨y, hy, by simpa using hy0, t, ht, by simpa using hge⟩

/-- Quantitative linearized Lyapunov instability for `table2Breakdown`. -/
theorem not_lyapunov_stable_zeroTumorJacobian_table2Breakdown (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 7),
      ODE.IsLinearSol (Matrix.toEuclideanCLM (𝕜 := ℝ) (zeroTumorJacobian table2Breakdown))
        0 y ∧ ‖y t₀‖ < δ ∧ ∃ t ≥ t₀, 1 ≤ ‖y t‖ :=
  not_lyapunov_stable_zeroTumorJacobian_of_zeroTumorA11_pos
    zeroTumorA11_table2Breakdown_pos t₀ hδ

private lemma hill_fraction_le_one {s d u w : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    w ^ d / (s * u ^ d + w ^ d) ≤ 1 := by
  have hu' : 0 ≤ s * u ^ d := mul_nonneg hs (Real.rpow_nonneg hu d)
  have hw' : 0 ≤ w ^ d := Real.rpow_nonneg hw d
  by_cases h0 : s * u ^ d + w ^ d = 0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne (add_nonneg hu' hw') (Ne.symm h0))).mpr (by linarith)

/-- **Nonlinear positive-tumor escape from `zeroTumorEq P` when `0 < zeroTumorA11 P`**: there
exists `ε > 0` such that no forward trajectory in `ODE.nonnegOrthant (Fin 7)` starting with
positive tumor cell count `0 < x 0 0` can remain within `ε` of `zeroTumorEq P` for all `t ≥ 0`. -/
theorem exists_pos_tumor_escape_of_zeroTumorA11_pos {P : TumorImmuneParameters}
    (hP : P.IsPositive) (hA11 : 0 < zeroTumorA11 P) :
    ∃ ε > (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 7),
      ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField P (x t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ ODE.nonnegOrthant (Fin 7)) →
        0 < x 0 0 → ∃ t ≥ (0 : ℝ), ε ≤ ‖x t - zeroTumorEq P‖ := by
  set α : ℝ := zeroTumorA11 P / 2
  have hα : 0 < α := half_pos hA11
  let φ : ℝ → ℝ := fun u ↦
    P.a * (1 - P.b * u) - P.c * Real.exp (-P.lamR * (zeroTumorEq P 4 - u)) - P.d
  have hφ0 : φ 0 = zeroTumorA11 P := by
    simp only [φ, mul_zero, sub_zero, mul_one, zeroTumorA11_def, zeroTumorEq_apply_four]
    congr 2; congr 1; congr 1; ring
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hlt : α < φ 0 := by rw [hφ0]; exact half_lt_self hA11
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp
    (hφ_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds hlt))
  refine ⟨ε / 2, half_pos hε_pos, fun x hx_cont hx_deriv hx_nonneg hx0_pos ↦ ?_⟩
  by_contra! hstay
  set ε' := ε / 2
  have hφ_ε' : α < φ ε' := hε_ball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]; exact half_lt_self hε_pos)
  have hrate : ∀ t ≥ (0 : ℝ), α * x t 0 ≤ noRituximabField P (x t) 0 := fun t ht ↦ by
    have hnorm := hstay t ht
    have hxt0 : 0 ≤ x t 0 := (ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t ht)) 0
    have hxt1 : 0 ≤ x t 1 := (ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t ht)) 1
    have hxt2 : 0 ≤ x t 2 := (ODE.mem_nonnegOrthant_iff.mp (hx_nonneg t ht)) 2
    have hxt0_le : x t 0 ≤ ε' := by
      have hle := PiLp.norm_apply_le (x t - zeroTumorEq P) 0
      simp only [PiLp.sub_apply, zeroTumorEq_apply_zero, sub_zero, Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans (hle.trans hnorm.le)
    have hxt4_ge : zeroTumorEq P 4 - ε' ≤ x t 4 := by
      have hle := PiLp.norm_apply_le (x t - zeroTumorEq P) 4
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at hle
      linarith [(abs_le.mp (hle.trans hnorm.le)).1]
    have hqN := hill_fraction_le_one (d := P.delta) hP.sN_pos.le hxt0 hxt1
    have hqC := hill_fraction_le_one (d := P.l) hP.sC_pos.le hxt0 hxt2
    have hexp_le : Real.exp (-P.lamR * x t 4) ≤ Real.exp (-P.lamR * (zeroTumorEq P 4 - ε')) :=
      Real.exp_le_exp.mpr (by nlinarith [hP.lamR_pos])
    have hNK_le : P.c * Real.exp (-P.lamR * x t 4) *
        (x t 1 ^ P.delta / (P.sN * x t 0 ^ P.delta + x t 1 ^ P.delta)) * x t 0 ≤
        P.c * Real.exp (-P.lamR * (zeroTumorEq P 4 - ε')) * x t 0 :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right
        (mul_nonneg hP.c_pos.le (Real.exp_pos _).le) hqN).trans
        (mul_le_mul_of_nonneg_left hexp_le hP.c_pos.le)) hxt0
    have hCD8_le : P.d * (x t 2 ^ P.l / (P.sC * x t 0 ^ P.l + x t 2 ^ P.l)) * x t 0 ≤
        P.d * x t 0 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hP.d_pos.le hqC) hxt0
    have hlog_ge : P.a * (1 - P.b * ε') * x t 0 ≤ P.a * x t 0 * (1 - P.b * x t 0) := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 - P.b * ε' ≤ 1 - P.b * x t 0 by
        nlinarith [hP.b_pos]) hP.a_pos.le
      linarith [mul_le_mul_of_nonneg_right h2 hxt0]
    rw [noRituximabField_apply_zero]
    have hphi_mul : α * x t 0 ≤ φ ε' * x t 0 := mul_le_mul_of_nonneg_right hφ_ε'.le hxt0
    dsimp only [φ] at hphi_mul; linarith
  set g : ℝ → ℝ := fun t ↦ Real.exp (-α * t) * x t 0
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hx_cont)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
      (f' := fun t ↦ -α * Real.exp (-α * t) * x t 0 +
        Real.exp (-α * t) * noRituximabField P (x t) 0) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht0 : t ∈ Set.Ici (0 : ℝ) := interior_subset ht
      have hx0_d := (PiLp.hasFDerivAt_apply 2 (x t) 0).comp_hasDerivWithinAt t (hx_deriv t ht0)
      have hexp_d : HasDerivWithinAt (fun s ↦ Real.exp (-α * s))
          (-α * Real.exp (-α * t)) (Set.Ici 0) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp.hasDerivWithinAt
      exact (hexp_d.mul hx0_d).mono interior_subset
    · nlinarith [hrate t (interior_subset ht), Real.exp_pos (-α * t)]
  set T : ℝ := max 0 (Real.log (ε' / x 0 0 + 1) / α)
  have hT0 : 0 ≤ T := le_max_left _ _
  have hg_le : g 0 ≤ g T := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hT0 hT0
  have hgrow : x 0 0 * Real.exp (α * T) ≤ x T 0 := by
    dsimp only [g] at hg_le; simp only [mul_zero, Real.exp_zero, one_mul] at hg_le
    have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (α * T)).le
    have hcanc : Real.exp (α * T) * (Real.exp (-α * T) * x T 0) = x T 0 := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    linarith
  have hexp_ge : ε' / x 0 0 + 1 ≤ Real.exp (α * T) := by
    have h1 := (div_le_iff₀ hα).mp (le_max_right 0 (Real.log (ε' / x 0 0 + 1) / α))
    exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hxT_gt : ε' < x T 0 := by
    have h1 := mul_le_mul_of_nonneg_left hexp_ge hx0_pos.le
    have h2 : x 0 0 * (ε' / x 0 0 + 1) = ε' + x 0 0 := by field_simp [hx0_pos.ne']
    linarith
  have hxT_le : x T 0 < ε' := by
    have hle := PiLp.norm_apply_le (x T - zeroTumorEq P) 0
    simp only [PiLp.sub_apply, zeroTumorEq_apply_zero, sub_zero, Real.norm_eq_abs] at hle
    exact ((le_abs_self _).trans hle).trans_lt (hstay T hT0)
  linarith

/-- Nonlinear positive-tumor escape from `zeroTumorEq table2Breakdown` (`c = 0.1`, `d = 0.1`). -/
theorem exists_pos_tumor_escape_table2Breakdown :
    ∃ ε > (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 7),
      ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (noRituximabField table2Breakdown (x t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ ODE.nonnegOrthant (Fin 7)) →
        0 < x 0 0 → ∃ t ≥ (0 : ℝ), ε ≤ ‖x t - zeroTumorEq table2Breakdown‖ :=
  exists_pos_tumor_escape_of_zeroTumorA11_pos
    table2Breakdown_isPositive zeroTumorA11_table2Breakdown_pos

end Papers.arxiv_2110_01545
