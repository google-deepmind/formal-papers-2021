module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06040.PowerAux
public import Papers.arxiv_2107_06040.PowerTailBounds

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Counterexamples and Window Bounds for Theorem 3 Power Comparison Regimes (`ArkivCCT.tex:193–221`)

Formal counterexamples witnessing boundary failures and contradictions in Section 2.3 and Section 5
of `ArkivCCT.tex:193–221, 753–817` (the sparse small-signal-weight counterexample at `α = 0.05`
appears in `PowerSparseCounterexample.lean`):

1. `theorem3_contradictory_cardinalities`: `ArkivCCT.tex:194` states simultaneously
   `|\Omega| = m^\nu` (`0 < \nu < 1`) and `|\Omega^c| = m^\kappa` (`0 < \kappa < 1`) with
   `\Omega^c = \{1,\dots,m\} \setminus \Omega`, whereas `(m : ℝ)^ν + (m : ℝ)^κ < m` eventually.
2. `theorem3_level_threshold_slack_neg_at_005`: under normalized weights `IsCctWeights ω`
   (`c₀ / m ≤ ω i`, forcing `c₀ ≤ 1`), the Cramér extreme-value slack
   `log(c₀ / (π (C_{1/20} + M))) + G_{1/20}` is strictly negative at `α = 0.05` for every
   `M ≥ 0`.
3. `theorem3_zero_signal_weights_counterexample`: `min_i ω_i = O(1/m)` (`ArkivCCT.tex:218`)
   permits `ω = ![0, 1]` on `N((μ₀, 0), I₂)`, giving `β_CCT = 1/4` for all `μ₀` while
   `P(|Z₀| > |u|) > 1/2`.
4. Analytic Cauchy-transform window bounds and shifted Cramér-location asymptotics
   (`cauchyTransform_twoSidedNormalPValue_le_inv_mul`,
   `cauchyTransform_twoSidedNormalPValue_le_one_of_abs_le_one`, `abs_sq_half_sub_log_error`,
   `tendsto_shifted_location_ratio_and_pdf`, `integral_cauchyTransform_window_le`).

## Main declarations

- `Papers.«arxiv-2107.06040».theorem3_contradictory_cardinalities`
- `Papers.«arxiv-2107.06040».theorem3_level_threshold_slack_neg_at_005`
- `Papers.«arxiv-2107.06040».theorem3_zero_signal_weights_counterexample`
- `Papers.«arxiv-2107.06040».cauchyTransform_twoSidedNormalPValue_le_inv_mul`
- `Papers.«arxiv-2107.06040».cauchyTransform_twoSidedNormalPValue_le_one_of_abs_le_one`
- `Papers.«arxiv-2107.06040».abs_sq_half_sub_log_error`
- `Papers.«arxiv-2107.06040».tendsto_shifted_location_ratio_and_pdf`
- `Papers.«arxiv-2107.06040».integral_cauchyTransform_window_le`
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology Matrix NNReal

/-! ### 1. Cardinality Contradiction and `α = 0.05` Threshold-Slack Failure -/

/-- **Cardinality contradiction in `ArkivCCT.tex:194`**: for any `0 < ν < 1` and `0 < κ < 1`,
eventually `0 < ⌊m^ν⌋₊`, `0 < ⌊m^κ⌋₊`, `m^ν + m^κ < m`, `⌊m^ν⌋₊ + ⌊m^κ⌋₊ < m`, and no subset
`Ω ⊆ Fin m` can satisfy both `|Ω| = m^ν` and `|(Finset.univ \ Ω)| = m^κ`. -/
theorem theorem3_contradictory_cardinalities {ν κ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    ∀ᶠ m : ℕ in atTop,
      (0 < ⌊(m : ℝ) ^ ν⌋₊ ∧ 0 < ⌊(m : ℝ) ^ κ⌋₊) ∧
      (m : ℝ) ^ ν + (m : ℝ) ^ κ < (m : ℝ) ∧
      ⌊(m : ℝ) ^ ν⌋₊ + ⌊(m : ℝ) ^ κ⌋₊ < m ∧
      ¬ ∃ (Ω Ωc : Finset (Fin m)), Ωc = Finset.univ \ Ω ∧
        (Ω.card : ℝ) = (m : ℝ) ^ ν ∧ (Ωc.card : ℝ) = (m : ℝ) ^ κ := by
  have hm_real : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hν_neg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (ν - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (ν - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - ν)).congr fun x ↦ by
        rw [show -(1 - ν) = ν - 1 by ring]
    exact h0.comp hm_real
  have hκ_neg : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (κ - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (κ - 1)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - κ)).congr fun x ↦ by
        rw [show -(1 - κ) = κ - 1 by ring]
    exact h0.comp hm_real
  have hν_pos_ev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (m : ℝ) ^ ν :=
    ((tendsto_rpow_atTop hν₀).comp hm_real).eventually (eventually_ge_atTop 1)
  have hκ_pos_ev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) ≤ (m : ℝ) ^ κ :=
    ((tendsto_rpow_atTop hκ₀).comp hm_real).eventually (eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop 1, hν_pos_ev, hκ_pos_ev,
    hν_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hκ_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    m hm1 hν_ge1 hκ_ge1 hν_lt hκ_lt
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hfl_ν : 0 < ⌊(m : ℝ) ^ ν⌋₊ := Nat.floor_pos.mpr hν_ge1
  have hfl_κ : 0 < ⌊(m : ℝ) ^ κ⌋₊ := Nat.floor_pos.mpr hκ_ge1
  have h1 : (m : ℝ) ^ ν < (m : ℝ) / 2 := by
    calc (m : ℝ) ^ ν = (m : ℝ) ^ (ν - 1 + 1) := by ring_nf
      _ = (m : ℝ) ^ (ν - 1) * (m : ℝ) := by rw [Real.rpow_add hm_pos, Real.rpow_one]
      _ < (1 / 2 : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hν_lt hm_pos
      _ = (m : ℝ) / 2 := by ring
  have h2 : (m : ℝ) ^ κ < (m : ℝ) / 2 := by
    calc (m : ℝ) ^ κ = (m : ℝ) ^ (κ - 1 + 1) := by ring_nf
      _ = (m : ℝ) ^ (κ - 1) * (m : ℝ) := by rw [Real.rpow_add hm_pos, Real.rpow_one]
      _ < (1 / 2 : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hκ_lt hm_pos
      _ = (m : ℝ) / 2 := by ring
  have hsum_lt : (m : ℝ) ^ ν + (m : ℝ) ^ κ < (m : ℝ) := by linarith
  have hfl_sum : ⌊(m : ℝ) ^ ν⌋₊ + ⌊(m : ℝ) ^ κ⌋₊ < m := by
    have hle1 : (⌊(m : ℝ) ^ ν⌋₊ : ℝ) ≤ (m : ℝ) ^ ν := Nat.floor_le (by positivity)
    have hle2 : (⌊(m : ℝ) ^ κ⌋₊ : ℝ) ≤ (m : ℝ) ^ κ := Nat.floor_le (by positivity)
    exact_mod_cast (by linarith : (⌊(m : ℝ) ^ ν⌋₊ : ℝ) + (⌊(m : ℝ) ^ κ⌋₊ : ℝ) < (m : ℝ))
  refine ⟨⟨hfl_ν, hfl_κ⟩, hsum_lt, hfl_sum, ?_⟩
  rintro ⟨Ω, Ωc, hcompl, hcard_ν, hcard_κ⟩
  have hpart : Ω.card + Ωc.card = m := by
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have := Ω.card_le_univ.trans_eq (Fintype.card_fin m)
    omega
  have hpart_real : (Ω.card : ℝ) + (Ωc.card : ℝ) = (m : ℝ) := by exact_mod_cast hpart
  linarith

private lemma gumbel_quantile_005_gt_neg_log_lb :
    (467 / 9120 : ℝ) ≤ -Real.log (19 / 20) := by
  have h_bnd := Real.abs_log_sub_add_sum_range_le (x := (1 / 20 : ℝ)) (by norm_num) 3
  have hsum : (∑ i ∈ Finset.range 3, (1 / 20 : ℝ) ^ (i + 1) / (i + 1)) = 1231 / 24000 := by
    simp [Finset.sum_range_succ]; norm_num
  rw [show 1 - (1 / 20 : ℝ) = 19 / 20 by norm_num, hsum] at h_bnd
  have herr : |(1 / 20 : ℝ)| ^ (3 + 1) / (1 - |(1 / 20 : ℝ)|) = 1 / 152000 := by norm_num
  rw [herr] at h_bnd
  linarith [(abs_le.mp h_bnd).2]

private lemma pi_mul_cot_005_ge : (79 / 4 : ℝ) ≤ π * Real.cot (π * (1 / 20)) := by
  have hpi_d4 : π < 3.1416 := Real.pi_lt_d4
  have hpi_sq_lt : π ^ 2 < 10 := by nlinarith [pi_pos]
  have hcos_ge : (79 / 80 : ℝ) ≤ Real.cos (π / 20) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := π / 20)
    have h2 : (π / 20) ^ 2 / 2 < 1 / 80 := by
      have : (π / 20) ^ 2 / 2 = π ^ 2 / 800 := by ring
      linarith
    linarith
  have hsin_pos : 0 < Real.sin (π / 20) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsin_le : Real.sin (π / 20) ≤ π / 20 := Real.sin_le (by positivity)
  rw [show π * (1 / 20 : ℝ) = π / 20 by ring, Real.cot_eq_cos_div_sin,
    mul_div_assoc', le_div_iff₀ hsin_pos]
  calc (79 / 4 : ℝ) * Real.sin (π / 20) ≤ (79 / 4 : ℝ) * (π / 20) :=
        mul_le_mul_of_nonneg_left hsin_le (by norm_num)
    _ = π * (79 / 80) := by ring
    _ ≤ π * Real.cos (π / 20) := mul_le_mul_of_nonneg_left hcos_ge pi_pos.le

/-- **Threshold-slack failure at `α = 0.05` under `IsCctWeights`**: for any normalized simplex
weights `ω` with `c₀ / m ≤ ω i`, we have `c₀ ≤ 1`, and for every `M ≥ 0`,
`log(c₀ / (π (C_{1/20} + M))) + G_{1/20} < 0` (and hence also with `2π` in place of `π`). -/
theorem theorem3_level_threshold_slack_neg_at_005 {m : ℕ} [NeZero m]
    {ω : Fin m → ℝ} (hω : IsCctWeights ω) {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hω_lo : ∀ i, c₀ / (m : ℝ) ≤ ω i) {M : ℝ} (hM_nn : 0 ≤ M) :
    Real.log (c₀ / (π * (cauchyUpperQuantile (1 / 20) + M))) +
      gumbelUpperQuantile (1 / 20) < 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hc₀_le1 : c₀ ≤ 1 := by
    have hsum : ∑ _i : Fin m, c₀ / (m : ℝ) ≤ ∑ i : Fin m, ω i :=
      Finset.sum_le_sum fun i _ ↦ hω_lo i
    rw [hω.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_pos.ne'] at hsum
    exact hsum
  have hα : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cauchyUpperQuantile_eq_cot hα, gumbelUpperQuantile_eq_neg_log_neg_log hα,
    show (1 - 1 / 20 : ℝ) = 19 / 20 by norm_num]
  have hcot_ge : (79 / 4 : ℝ) ≤ π * Real.cot (π * (1 / 20)) := pi_mul_cot_005_ge
  have hC_pos : 0 < Real.cot (π * (1 / 20)) :=
    (mul_pos_iff_of_pos_left pi_pos).mp (by linarith)
  have h_neg_log_pos : 0 < -Real.log (19 / 20) := by
    linarith [gumbel_quantile_005_gt_neg_log_lb]
  have hden_gt : c₀ < -Real.log (19 / 20) * (π * (Real.cot (π * (1 / 20)) + M)) := by
    have hM_mul : π * Real.cot (π * (1 / 20)) ≤ π * (Real.cot (π * (1 / 20)) + M) := by
      nlinarith [pi_pos]
    have hprod_ge : (79 / 4 : ℝ) * (467 / 9120) ≤
        π * (Real.cot (π * (1 / 20)) + M) * (-Real.log (19 / 20)) :=
      mul_le_mul (hcot_ge.trans hM_mul) gumbel_quantile_005_gt_neg_log_lb
        (by norm_num) (by positivity)
    linarith
  have hratio_lt : c₀ / (π * (Real.cot (π * (1 / 20)) + M)) < -Real.log (19 / 20) :=
    (div_lt_iff₀ (by positivity)).mpr hden_gt
  have hlog_lt := Real.log_lt_log (by positivity) hratio_lt
  linarith

/-! ### 2. Zero-Signal-Weight Counterexample (`ArkivCCT.tex:218`) -/

/-- **Counterexample to Theorem 3 under `min_i ω_i = O(1 / m)` (`ArkivCCT.tex:218`)**:
when `ω = (0, 1)` (`IsCctWeights ω` with `min_i ω_i = 0`) and `Z ~ N((μ₀, 0), I₂)` has a sparse
signal on coordinate `0`, `CCT(Z)` depends only on the null coordinate `Z₁ ~ N(0, 1)` so its
level-`1/4` rejection probability equals `1/4` for every `μ₀ : ℝ`, whereas for every threshold
`u : ℝ` and `μ₀ ≥ |u| + 1`, `P(|Z₀| > |u|) > 1/2`. -/
theorem theorem3_zero_signal_weights_counterexample :
    let ω : Fin 2 → ℝ := ![0, 1]
    IsCctWeights ω ∧ ω 0 = 0 ∧
      ∀ (μ₀ u : ℝ), |u| + 1 ≤ μ₀ →
        let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![μ₀, 0]
        (multivariateGaussian μ 1).real
            {z : EuclideanSpace ℝ (Fin 2) |
              cauchyUpperQuantile (1 / 4) <
                cctStatistic ω (fun j ↦ twoSidedNormalPValue (z j))} = 1 / 4 ∧
          (1 / 2 : ℝ) < (multivariateGaussian μ 1).real
            {z : EuclideanSpace ℝ (Fin 2) | |u| < |z 0|} := by
  intro ω
  have hω : IsCctWeights ω := ⟨fun i ↦ by fin_cases i <;> norm_num [ω],
    by simp [Fin.sum_univ_two, ω]⟩
  refine ⟨hω, rfl, fun μ₀ u hu ↦ ?_⟩
  intro μ
  have hC_cot : cauchyUpperQuantile (1 / 4) = 1 := by
    rw [cauchyUpperQuantile_eq_cot ⟨by norm_num, by norm_num⟩]
    have hpi4 : π * (1 / 4 : ℝ) = π / 4 := by ring
    rw [hpi4, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hpsd1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    (Matrix.PosDef.one (R := ℝ)).posSemidef
  have h_cct_eval : ∀ z : EuclideanSpace ℝ (Fin 2),
      cctStatistic ω (fun j ↦ twoSidedNormalPValue (z j)) =
        cauchyTransform (twoSidedNormalPValue (z 1)) := by
    intro z; rw [cctStatistic_def, Fin.sum_univ_two]; simp [ω]
  refine ⟨?_, ?_⟩
  · set q78 : ℝ := (gaussianReal 0 1).quantile (7 / 8)
    have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
    have hq_cdf : cdf (gaussianReal 0 1) q78 = 7 / 8 :=
      Measure.cdf_quantile (gaussianReal 0 1) h_cdf_cont (by norm_num) (by norm_num)
    have hq_pos : 0 < q78 := by
      have h0 : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) q78 := by
        rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, hq_cdf]; norm_num
      exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp h0
    have h_set_eq :
        {z : EuclideanSpace ℝ (Fin 2) |
          cauchyUpperQuantile (1 / 4) <
            cctStatistic ω (fun j ↦ twoSidedNormalPValue (z j))} =
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Ioi q78 ∪
            (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Iio (-q78) := by
      ext z
      simp only [mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio,
        hC_cot, h_cct_eval]
      refine ⟨fun hgt ↦ ?_, fun hmem ↦ ?_⟩
      · have hp_lt : twoSidedNormalPValue (z 1) < 1 / 4 := by
          by_contra hge
          push Not at hge
          have hp_le1 : twoSidedNormalPValue (z 1) ≤ 1 := by
            rw [twoSidedNormalPValue_apply]
            have hhalf : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) |z 1| := by
              rw [← TauCeti.Probability.cdf_gaussianReal_self (0 : ℝ) one_ne_zero]
              exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
                (abs_nonneg (z 1))
            linarith
          rcases eq_or_lt_of_le hp_le1 with hp1 | hp_lt1
          · have hct0 : cauchyTransform (twoSidedNormalPValue (z 1)) = 0 := by
              rw [hp1, cauchyTransform_apply, show (1 / 2 - (1 : ℝ)) * π = -(π / 2) by ring,
                Real.tan_neg, Real.tan_pi_div_two, neg_zero]
            linarith
          · have h1 := (cauchyTransform_gt_iff_of_mem_Ioo ⟨by linarith, hp_lt1⟩).mp hgt
            rw [Real.arctan_one] at h1
            have hdiv : (π / 4) / π = 1 / 4 := by field_simp [pi_ne_zero]
            linarith
        rw [twoSidedNormalPValue_apply] at hp_lt
        have habs_gt : q78 < |z 1| :=
          (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp
            (by rw [hq_cdf]; linarith)
        rcases lt_abs.mp habs_gt with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      · have habs_gt : q78 < |z 1| := by
          rcases hmem with h1 | h2
          · exact lt_abs.mpr (Or.inl h1)
          · exact lt_abs.mpr (Or.inr (by linarith))
        have hcdf_gt : 7 / 8 < cdf (gaussianReal 0 1) |z 1| := by
          rw [← hq_cdf]; exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero habs_gt
        have hp_lt : twoSidedNormalPValue (z 1) < 1 / 4 := by
          rw [twoSidedNormalPValue_apply]; linarith
        have hp_pos : 0 < twoSidedNormalPValue (z 1) := by
          rw [twoSidedNormalPValue_apply]
          linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero |z 1|]
        refine (cauchyTransform_gt_iff_of_mem_Ioo ⟨hp_pos, by linarith⟩).mpr ?_
        rw [Real.arctan_one]
        have hdiv : (π / 4) / π = 1 / 4 := by field_simp [pi_ne_zero]
        linarith
    have hdisj : Disjoint ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Ioi q78)
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ⁻¹' Iio (-q78)) :=
      Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ ↦ by
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
    have hmp1 := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := μ) hpsd1 (i := (1 : Fin 2))
    have hμ1 : μ (1 : Fin 2) = 0 := by simp [μ]
    have hv1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1).toNNReal = 1 := by simp
    rw [h_set_eq,
      measureReal_union (μ := multivariateGaussian μ 1) hdisj
        (measurableSet_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable),
      measureReal_def, measureReal_def,
      hmp1.measure_preimage measurableSet_Ioi.nullMeasurableSet,
      hmp1.measure_preimage measurableSet_Iio.nullMeasurableSet,
      hμ1, hv1, ← measureReal_def, ← measureReal_def]
    have hns0 : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    have h_hi : (gaussianReal 0 1).real (Ioi q78) = 1 / 8 := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ, ← ProbabilityTheory.cdf_eq_real, hq_cdf]; norm_num
    have h_lo : (gaussianReal 0 1).real (Iio (-q78)) = 1 / 8 := by
      rw [measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal (0 : ℝ) 1)),
        ← ProbabilityTheory.cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg q78, hq_cdf]; norm_num
    rw [h_hi, h_lo]; norm_num
  · have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' Ioi (μ₀ - 1) ⊆
        {z : EuclideanSpace ℝ (Fin 2) | |u| < |z 0|} := fun z hz ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioi, mem_ofPred_eq] at hz ⊢
      exact (by linarith : |u| < z 0).trans_le (le_abs_self _)
    have hmp0 := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := μ) hpsd1 (i := (0 : Fin 2))
    have hμ0 : μ (0 : Fin 2) = μ₀ := by simp [μ]
    have hv0 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal = 1 := by simp
    have h_gt_half : (1 / 2 : ℝ) < (multivariateGaussian μ 1).real
        ((fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' Ioi (μ₀ - 1)) := by
      rw [measureReal_def, hmp0.measure_preimage measurableSet_Ioi.nullMeasurableSet,
        ← measureReal_def, hμ0, hv0, ← Set.compl_Iic,
        measureReal_compl measurableSet_Iic, probReal_univ, ← ProbabilityTheory.cdf_eq_real]
      have hcdf_lt : cdf (gaussianReal μ₀ 1) (μ₀ - 1) < cdf (gaussianReal μ₀ 1) μ₀ :=
        TauCeti.Probability.strictMono_cdf_gaussianReal μ₀ one_ne_zero (by linarith)
      rw [TauCeti.Probability.cdf_gaussianReal_self μ₀ one_ne_zero] at hcdf_lt; linarith
    exact h_gt_half.trans_le (measureReal_mono hsub (measure_ne_top (multivariateGaussian μ 1) _))

/-! ### 3. Sparse Small-Signal-Weight Counterexample at `α = 0.05` -/

lemma cauchyTransform_twoSidedNormalPValue_le_inv_mul {x : ℝ} (hx : 1 ≤ x) :
    cauchyTransform (twoSidedNormalPValue x) ≤ x / (2 * gaussianPDFReal 0 1 x) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hp_lt_half : twoSidedNormalPValue x < 1 / 2 := by
    have hq1 : gaussianQ x ≤ gaussianQ 1 := by
      rw [gaussianQ_eq_one_sub_cdf, gaussianQ_eq_one_sub_cdf]
      linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hx]
    have hq1_lt : gaussianQ 1 < 1 / 4 := by
      have h1 := gaussianQ_eq_millsRatio_mul_gaussianPDFReal 1
      have hm : millsRatio 1 < 1 := by simpa using millsRatio_lt_inv zero_lt_one
      have hpdf_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
      have h_prod : 4 < Real.sqrt (2 * π) * Real.exp (1 / 2) := by
        have hsq16 : (16 : ℝ) < (Real.sqrt (2 * π) * Real.exp (1 / 2)) ^ 2 := by
          have hexp : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          rw [mul_pow, Real.sq_sqrt (by positivity), hexp]
          nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
        have hnn : 0 ≤ Real.sqrt (2 * π) * Real.exp (1 / 2) := by positivity
        exact lt_of_pow_lt_pow_left₀ 2 hnn (by linarith [hsq16])
      have hpdf_lt : gaussianPDFReal 0 1 1 < 1 / 4 := by
        simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
          one_pow]
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg (1 / 2), ← mul_inv,
          show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by norm_num)]
        exact h_prod
      rw [h1]
      exact (mul_lt_of_lt_one_left hpdf_pos hm).trans hpdf_lt
    rw [twoSidedNormalPValue_apply, abs_of_pos hx_pos, ← gaussianQ_eq_one_sub_cdf]
    linarith
  have hp_pos : 0 < twoSidedNormalPValue x := (twoSidedNormalPValue_mem_Ioo_of_pos hx_pos).1
  have hp_eq : twoSidedNormalPValue x = 2 * gaussianQ x := by
    rw [twoSidedNormalPValue_apply, abs_of_pos hx_pos, gaussianQ_eq_one_sub_cdf]
  have hpi_mem : twoSidedNormalPValue x * π ∈ Ioc (0 : ℝ) (π / 2) :=
    ⟨mul_pos hp_pos pi_pos, by nlinarith [pi_pos, hp_lt_half]⟩
  have hsin_pos : 0 < Real.sin (twoSidedNormalPValue x * π) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_mem.1 (lt_of_le_of_lt hpi_mem.2 (by linarith [pi_pos]))
  have hsin_ge : 2 * twoSidedNormalPValue x ≤ Real.sin (twoSidedNormalPValue x * π) := by
    have h1 := Real.mul_le_sin hpi_mem.1.le hpi_mem.2
    have h2 : 2 / π * (twoSidedNormalPValue x * π) = 2 * twoSidedNormalPValue x := by
      field_simp [pi_ne_zero]
    linarith
  have hct_le : cauchyTransform (twoSidedNormalPValue x) ≤ 1 / (4 * gaussianQ x) := by
    have hq_pos : 0 < gaussianQ x := by linarith
    rw [cauchyTransform_apply, show (1 / 2 - twoSidedNormalPValue x) * π =
      π / 2 - twoSidedNormalPValue x * π by ring, Real.tan_pi_div_two_sub,
      Real.tan_eq_sin_div_cos, inv_div,
      div_le_div_iff₀ hsin_pos (mul_pos (by norm_num) hq_pos)]
    calc Real.cos (twoSidedNormalPValue x * π) * (4 * gaussianQ x)
        ≤ 1 * (4 * gaussianQ x) :=
          mul_le_mul_of_nonneg_right (Real.cos_le_one _) (mul_pos (by norm_num) hq_pos).le
      _ = 1 * (2 * twoSidedNormalPValue x) := by rw [hp_eq]; ring
      _ ≤ 1 * Real.sin (twoSidedNormalPValue x * π) := mul_le_mul_of_nonneg_left hsin_ge zero_le_one
  have hmills : 1 / (2 * x) ≤ millsRatio x := by
    have h1 : x / (x ^ 2 + 1) < millsRatio x := div_add_one_lt_millsRatio x
    have h2 : 1 / (2 * x) ≤ x / (x ^ 2 + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h2.trans h1.le
  have hq_ge : (1 / (2 * x)) * gaussianPDFReal 0 1 x ≤ gaussianQ x := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_le_mul_of_nonneg_right hmills (gaussianPDFReal_nonneg 0 1 x)
  have hpdf_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  calc cauchyTransform (twoSidedNormalPValue x)
      ≤ 1 / (4 * gaussianQ x) := hct_le
    _ ≤ 1 / (4 * ((1 / (2 * x)) * gaussianPDFReal 0 1 x)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hq_ge (by norm_num))
    _ = x / (2 * gaussianPDFReal 0 1 x) := by
        field_simp [hx_pos.ne', hpdf_pos.ne']; norm_num

lemma cauchyTransform_twoSidedNormalPValue_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    cauchyTransform (twoSidedNormalPValue x) ≤ cauchyTransform (twoSidedNormalPValue 1) := by
  by_cases h0 : x = 0
  · subst h0
    rw [twoSidedNormalPValue_apply, abs_zero,
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
      show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, cauchyTransform_apply,
      show (1 / 2 - (1 : ℝ)) * π = -(π / 2) by ring, Real.tan_neg, Real.tan_pi_div_two, neg_zero]
    rw [← abs_one]
    exact cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le (by simp)
  · have hx_pos : 0 < |x| := abs_pos.mpr h0
    have heq : cauchyTransform (twoSidedNormalPValue x) =
        cauchyTransform (twoSidedNormalPValue |x|) := by
      simp [twoSidedNormalPValue_apply]
    rw [heq]
    exact cauchyTransform_twoSidedNormalPValue_mono hx_pos hx

lemma abs_sq_half_sub_log_error (c : ℝ) :
    Tendsto (fun k : ℕ ↦
      (Real.sqrt (2 * Real.log k) -
        (Real.log (Real.log k) + c) / (2 * Real.sqrt (2 * Real.log k))) ^ 2 / 2 -
      (Real.log k - (Real.log (Real.log k) + c) / 2)) atTop (𝓝 0) := by
  have hm_real : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun k : ℕ ↦ Real.log k) atTop atTop := Real.tendsto_log_atTop.comp hm_real
  have hlogL :
      Tendsto (fun k : ℕ ↦ Real.log (Real.log k) / Real.sqrt (Real.log k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ Real.log y / Real.sqrt y) atTop (𝓝 0) := by
      have h_sq : (fun y : ℝ ↦ Real.log y / Real.sqrt y) =ᶠ[atTop]
          (fun y : ℝ ↦ 2 * (Real.log (Real.sqrt y) / Real.sqrt y)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [Real.sqrt_eq_rpow, Real.log_rpow hy]; ring
      have h2 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using ((h2.comp Real.tendsto_sqrt_atTop).const_mul 2).congr' h_sq.symm
    exact h1.comp hL
  have hA :
      Tendsto (fun k : ℕ ↦ (Real.log (Real.log k) + c) ^ 2 / (16 * Real.log k)) atTop (𝓝 0) := by
    have h_sum : Tendsto (fun k : ℕ ↦
        Real.log (Real.log k) / Real.sqrt (Real.log k) + c / Real.sqrt (Real.log k))
        atTop (𝓝 0) := by
      simpa using hlogL.add (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hL))
    have h_sq := (h_sum.pow 2).div_const 16
    rw [zero_pow (by norm_num), zero_div] at h_sq
    refine h_sq.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    have hsq : Real.sqrt (Real.log k) ^ 2 = Real.log k := Real.sq_sqrt hk.le
    rw [← add_div, div_pow, hsq]; ring
  refine hA.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  have hsq : Real.sqrt (2 * Real.log k) ^ 2 = 2 * Real.log k := Real.sq_sqrt (by positivity)
  have hs_ne : Real.sqrt (2 * Real.log k) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hk_ne : Real.log k ≠ 0 := hk.ne'
  symm
  calc (Real.sqrt (2 * Real.log k) -
          (Real.log (Real.log k) + c) / (2 * Real.sqrt (2 * Real.log k))) ^ 2 / 2 -
        (Real.log k - (Real.log (Real.log k) + c) / 2)
      = (Real.sqrt (2 * Real.log k) ^ 2 - (Real.log (Real.log k) + c) +
          (Real.log (Real.log k) + c) ^ 2 / (4 * Real.sqrt (2 * Real.log k) ^ 2)) / 2 -
          (Real.log k - (Real.log (Real.log k) + c) / 2) := by
        field_simp [hs_ne]; ring
    _ = ((2 * Real.log k) - (Real.log (Real.log k) + c) +
          (Real.log (Real.log k) + c) ^ 2 / (4 * (2 * Real.log k))) / 2 -
          (Real.log k - (Real.log (Real.log k) + c) / 2) := by rw [hsq]
    _ = (Real.log (Real.log k) + c) ^ 2 / (16 * Real.log k) := by
        field_simp [hk_ne]; ring

lemma tendsto_shifted_location_ratio_and_pdf {s : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    (d : ℝ) :
    let u : ℕ → ℝ := fun n ↦ maxAbsLocation (s n) - (d / 2) * maxAbsScale (s n)
    Tendsto (fun n ↦ u n / Real.sqrt (2 * Real.log (s n))) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (s n : ℝ) * gaussianPDFReal 0 1 (u n) / Real.sqrt (2 * Real.log (s n)))
      atTop (𝓝 (Real.exp (d / 2) / 2)) := by
  intro u
  have hs_real : Tendsto (fun n ↦ (s n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs_top
  have hLs_top : Tendsto (fun n ↦ Real.log (s n)) atTop atTop := Real.tendsto_log_atTop.comp hs_real
  have hs_ge3 : ∀ᶠ n in atTop, 3 ≤ s n := hs_top.eventually (eventually_ge_atTop 3)
  have hu_eq : u =ᶠ[atTop] fun n ↦
      Real.sqrt (2 * Real.log (s n)) -
        (Real.log (Real.log (s n)) + (Real.log π + d)) /
          (2 * Real.sqrt (2 * Real.log (s n))) := by
    filter_upwards [hs_ge3] with n hn3
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hLs : 0 < Real.log (s n) := Real.log_pos hs1
    have h8 : Real.sqrt (8 * Real.log (s n)) = 2 * Real.sqrt (2 * Real.log (s n)) := by
      rw [show 8 * Real.log (s n) = 4 * (2 * Real.log (s n)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp only [u]
    rw [maxAbsLocation_def, maxAbsScale_def, h8,
      show Real.log (Real.log (s n)) + Real.log (4 * π) - Real.log 4 =
        Real.log (Real.log (s n)) + Real.log π by
        rw [Real.log_mul (by norm_num) pi_ne_zero]; ring]
    ring
  have h_ratio : Tendsto (fun n ↦ u n / Real.sqrt (2 * Real.log (s n))) atTop (𝓝 1) := by
    have h_eq : (fun n ↦ u n / Real.sqrt (2 * Real.log (s n))) =ᶠ[atTop]
        (fun n ↦ 1 - (Real.log (Real.log (s n)) + (Real.log π + d)) / (4 * Real.log (s n))) := by
      filter_upwards [hs_ge3, hu_eq] with n hn3 hu_n
      have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
      have hLs : 0 < Real.log (s n) := Real.log_pos hs1
      have hsq : Real.sqrt (2 * Real.log (s n)) ^ 2 = 2 * Real.log (s n) :=
        Real.sq_sqrt (by positivity)
      have hs2L : Real.sqrt (2 * Real.log (s n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hu_n]
      field_simp [hs2L, hLs.ne']
      rw [hsq]; ring
    have h_zero : Tendsto (fun n ↦
        (Real.log (Real.log (s n)) + (Real.log π + d)) / (4 * Real.log (s n))) atTop (𝓝 0) := by
      have hll : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 := ((hll.comp hLs_top).add
        ((tendsto_const_nhds (x := Real.log π + d)).div_atTop hLs_top)).div_const 4
      rw [add_zero, zero_div] at h1
      refine h1.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
    have h1' : Tendsto (fun n ↦
        1 - (Real.log (Real.log (s n)) + (Real.log π + d)) / (4 * Real.log (s n)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_zero
    exact h1'.congr' h_eq.symm
  have h_err0 : Tendsto (fun n ↦ (u n) ^ 2 / 2 -
      (Real.log (s n) - (Real.log (Real.log (s n)) + (Real.log π + d)) / 2)) atTop (𝓝 0) := by
    refine ((abs_sq_half_sub_log_error (Real.log π + d)).comp hs_top).congr' ?_
    filter_upwards [hu_eq] with n hu_n
    dsimp only [Function.comp_apply]
    rw [hu_n]
  have h_pdf_lim : Tendsto (fun n ↦
      (s n : ℝ) * gaussianPDFReal 0 1 (u n) / Real.sqrt (2 * Real.log (s n)))
      atTop (𝓝 (Real.exp (d / 2) / 2)) := by
    have h_lim_exp : Tendsto (fun n ↦ (Real.exp (d / 2) / 2) *
        Real.exp (-((u n) ^ 2 / 2 -
          (Real.log (s n) - (Real.log (Real.log (s n)) + (Real.log π + d)) / 2))))
        atTop (𝓝 (Real.exp (d / 2) / 2)) := by
      have hneg : Tendsto (fun n ↦ -((u n) ^ 2 / 2 -
          (Real.log (s n) - (Real.log (Real.log (s n)) + (Real.log π + d)) / 2)))
          atTop (𝓝 0) := by
        simpa using h_err0.neg
      have h1 := (Real.continuous_exp.tendsto 0).comp hneg
      rw [Real.exp_zero] at h1
      simpa using h1.const_mul (Real.exp (d / 2) / 2)
    refine h_lim_exp.congr' ?_
    filter_upwards [hs_ge3] with n hn3
    have hs1 : (1 : ℝ) < s n := by exact_mod_cast (by omega : 1 < s n)
    have hs_pos : (0 : ℝ) < s n := zero_lt_one.trans hs1
    have hLs_pos : 0 < Real.log (s n) := Real.log_pos hs1
    have h_sqrt_pi : Real.exp (Real.log π / 2) = Real.sqrt π := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos pi_pos]; ring_nf
    have h_sqrt_L : Real.exp (Real.log (Real.log (s n)) / 2) = Real.sqrt (Real.log (s n)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hLs_pos]; ring_nf
    have h_exp_split : Real.exp (-(Real.log (s n) -
        (Real.log (Real.log (s n)) + (Real.log π + d)) / 2)) =
        (s n : ℝ)⁻¹ * Real.sqrt (Real.log (s n)) * Real.sqrt π * Real.exp (d / 2) := by
      rw [show -(Real.log (s n) - (Real.log (Real.log (s n)) + (Real.log π + d)) / 2) =
        (-Real.log (s n) + Real.log (Real.log (s n)) / 2) + (Real.log π / 2 + d / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hs_pos,
        h_sqrt_pi, h_sqrt_L]
      ring
    have h_exp_prod : Real.exp (-((u n) ^ 2 / 2)) =
        Real.exp (-((u n) ^ 2 / 2 -
          (Real.log (s n) - (Real.log (Real.log (s n)) + (Real.log π + d)) / 2))) *
        ((s n : ℝ)⁻¹ * Real.sqrt (Real.log (s n)) * Real.sqrt π * Real.exp (d / 2)) := by
      rw [← h_exp_split, ← Real.exp_add]
      congr 1; ring
    have h_den : Real.sqrt (2 * π) * Real.sqrt (2 * Real.log (s n)) =
        2 * Real.sqrt π * Real.sqrt (Real.log (s n)) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      calc (Real.sqrt 2 * Real.sqrt π) * (Real.sqrt 2 * Real.sqrt (Real.log (s n)))
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt π * Real.sqrt (Real.log (s n)) := by ring
        _ = 2 * Real.sqrt π * Real.sqrt (Real.log (s n)) := by rw [hsq2]
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [neg_div, h_exp_prod]
    have hpi_ne : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hL_ne : Real.sqrt (Real.log (s n)) ≠ 0 := (Real.sqrt_pos.mpr hLs_pos).ne'
    set E := Real.exp (-((u n) ^ 2 / 2 -
      (Real.log (s n) - (Real.log (Real.log (s n)) + (Real.log π + d)) / 2)))
    have h_inv_den : (Real.sqrt (2 * π))⁻¹ / Real.sqrt (2 * Real.log (s n)) =
        (2 * Real.sqrt π * Real.sqrt (Real.log (s n)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv_rev, mul_comm (Real.sqrt (2 * Real.log (s n))), h_den]
    calc Real.exp (d / 2) / 2 * E
        = (s n : ℝ) * (E *
            ((s n : ℝ)⁻¹ * Real.sqrt (Real.log (s n)) * Real.sqrt π * Real.exp (d / 2))) *
            (2 * Real.sqrt π * Real.sqrt (Real.log (s n)))⁻¹ := by
          field_simp [hs_pos.ne', hpi_ne, hL_ne]
      _ = (s n : ℝ) * ((Real.sqrt (2 * π))⁻¹ *
            (E * ((s n : ℝ)⁻¹ * Real.sqrt (Real.log (s n)) * Real.sqrt π * Real.exp (d / 2)))) /
            Real.sqrt (2 * Real.log (s n)) := by
          rw [← h_inv_den]; ring
  exact ⟨h_ratio, h_pdf_lim⟩

lemma integral_cauchyTransform_window_le {μ₀ u : ℝ} (hμ₀ : 0 < μ₀) (hu : 1 ≤ u) :
    let h : ℝ → ℝ := Set.indicator {x : ℝ | 1 < |x| ∧ |x| ≤ u}
      (fun x ↦ cauchyTransform (twoSidedNormalPValue x))
    Integrable h (gaussianReal μ₀ 1) ∧
      ∫ x, h x ∂(gaussianReal μ₀ 1) ≤ (u / μ₀) * Real.exp (μ₀ * u - μ₀ ^ 2 / 2) := by
  intro h
  have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  have hm_p : Measurable twoSidedNormalPValue := by
    have hfun : twoSidedNormalPValue = fun x : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |x|) :=
      funext twoSidedNormalPValue_apply
    rw [hfun]
    exact measurable_const.mul (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
  have hm_T : Measurable (fun x : ℝ ↦ cauchyTransform (twoSidedNormalPValue x)) :=
    measurable_cauchyTransform.comp hm_p
  let S : Set ℝ := {x : ℝ | 1 < |x| ∧ |x| ≤ u}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  have h_bnd : ∀ x : ℝ, ‖h x‖ ≤ cauchyTransform (twoSidedNormalPValue u) := fun x ↦ by
    by_cases hx : x ∈ S
    · have hx1 : 1 ≤ |x| := hx.1.le
      have hxu : |x| ≤ u := hx.2
      have hnn : 0 ≤ cauchyTransform (twoSidedNormalPValue x) :=
        cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le hx1
      have hle : cauchyTransform (twoSidedNormalPValue x) ≤
          cauchyTransform (twoSidedNormalPValue u) := by
        have heq : cauchyTransform (twoSidedNormalPValue x) =
            cauchyTransform (twoSidedNormalPValue |x|) := by simp [twoSidedNormalPValue_apply]
        rw [heq]
        exact cauchyTransform_twoSidedNormalPValue_mono (zero_lt_one.trans hx.1) hxu
      dsimp only [h]; rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hnn]; exact hle
    · dsimp only [h]; rw [Set.indicator_of_notMem hx, norm_zero]
      have hu_abs : 1 ≤ |u| := hu.trans (le_abs_self u)
      exact cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le hu_abs
  have hint : Integrable h (gaussianReal μ₀ 1) :=
    Integrable.of_bound (hm_T.indicator hS_meas).aestronglyMeasurable
      (cauchyTransform (twoSidedNormalPValue u)) (ae_of_all _ h_bnd)
  refine ⟨hint, ?_⟩
  let g : ℝ → ℝ := fun x ↦ gaussianPDFReal μ₀ 1 x * cauchyTransform (twoSidedNormalPValue x)
  have h_int_eq : ∫ x, h x ∂(gaussianReal μ₀ 1) = ∫ x, S.indicator g x := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    congr 1; ext x
    dsimp only [h, g]
    change gaussianPDFReal μ₀ 1 x *
        S.indicator (fun x ↦ cauchyTransform (twoSidedNormalPValue x)) x =
      S.indicator (fun x ↦ gaussianPDFReal μ₀ 1 x * cauchyTransform (twoSidedNormalPValue x)) x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hS_split : S = Ico (-u) (-1) ∪ Ioc 1 u := by
    ext x
    simp only [S, mem_ofPred_eq, mem_union, mem_Ico, mem_Ioc]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      constructor
      · intro h1; exact Or.inr h1
      · rintro (⟨_, hlt⟩ | h1)
        · linarith
        · exact h1
    · rw [abs_of_neg hx0]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
  have hdisj : Disjoint (Ico (-u) (-1)) (Ioc 1 u) :=
    Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
      simp only [mem_Ico, mem_Ioc] at h1 h2; linarith
  have hpdf_meas : Measurable (gaussianPDFReal μ₀ 1) := by
    rw [gaussianPDFReal_def]
    exact Continuous.measurable (by fun_prop)
  have hint_g_S : Integrable (S.indicator g) volume := by
    refine Integrable.mono' ((integrable_gaussianPDFReal μ₀ 1).const_mul
        (cauchyTransform (twoSidedNormalPValue u)))
      ((hpdf_meas.mul hm_T |>.indicator hS_meas).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hpdf_nn : 0 ≤ gaussianPDFReal μ₀ 1 x := gaussianPDFReal_nonneg μ₀ 1 x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hx1 : 1 ≤ |x| := hx.1.le
      have hnn := cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le hx1
      rw [Real.norm_of_nonneg (mul_nonneg hpdf_nn hnn)]
      have hle : cauchyTransform (twoSidedNormalPValue x) ≤
          cauchyTransform (twoSidedNormalPValue u) := by
        have heq : cauchyTransform (twoSidedNormalPValue x) =
            cauchyTransform (twoSidedNormalPValue |x|) := by simp [twoSidedNormalPValue_apply]
        rw [heq]
        exact cauchyTransform_twoSidedNormalPValue_mono (zero_lt_one.trans hx.1) hx.2
      calc gaussianPDFReal μ₀ 1 x * cauchyTransform (twoSidedNormalPValue x)
          ≤ gaussianPDFReal μ₀ 1 x * cauchyTransform (twoSidedNormalPValue u) :=
            mul_le_mul_of_nonneg_left hle hpdf_nn
        _ = cauchyTransform (twoSidedNormalPValue u) * gaussianPDFReal μ₀ 1 x := mul_comm _ _
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le
        (hu.trans (le_abs_self u))) hpdf_nn
  have hint_lo : Integrable ((Ico (-u) (-1)).indicator g) volume := by
    refine hint_g_S.mono
      ((hpdf_meas.mul hm_T |>.indicator measurableSet_Ico).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ico (-u) (-1)
    · have hxS : x ∈ S := by rw [hS_split]; exact Or.inl hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have hint_hi : Integrable ((Ioc 1 u).indicator g) volume := by
    refine hint_g_S.mono
      ((hpdf_meas.mul hm_T |>.indicator measurableSet_Ioc).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ioc 1 u
    · have hxS : x ∈ S := by rw [hS_split]; exact Or.inr hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact norm_nonneg _
  have h_lo_le_hi : ∫ x, (Ico (-u) (-1)).indicator g x ≤ ∫ x, (Ioc 1 u).indicator g x := by
    have hneg_eq : (fun x : ℝ ↦ (Ico (-u) (-1)).indicator g (-x)) =
        (Ioc 1 u).indicator (fun y ↦ g (-y)) := by
      ext y
      by_cases hy : y ∈ Ioc 1 u
      · have hy' : -y ∈ Ico (-u) (-1) := by
          simp only [mem_Ioc, mem_Ico] at hy ⊢; constructor <;> linarith
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
      · have hy' : -y ∉ Ico (-u) (-1) := by
          simp only [mem_Ioc, mem_Ico] at hy ⊢; intro h1; apply hy; constructor <;> linarith
        rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hint_neg_eq : ∫ x, (Ico (-u) (-1)).indicator g (-x) =
        ∫ x, (Ico (-u) (-1)).indicator g x := by
      have hm_ind : AEStronglyMeasurable ((Ico (-u) (-1)).indicator g)
          (volume.map (Neg.neg : ℝ → ℝ)) := by
        rw [hmp.map_eq]
        exact (hpdf_meas.mul hm_T |>.indicator measurableSet_Ico).aestronglyMeasurable
      rw [← MeasureTheory.integral_map measurable_neg.aemeasurable hm_ind, hmp.map_eq]
    calc ∫ x, (Ico (-u) (-1)).indicator g x
        = ∫ x, (Ico (-u) (-1)).indicator g (-x) := hint_neg_eq.symm
      _ = ∫ y, (Ioc 1 u).indicator (fun y ↦ g (-y)) y := by rw [hneg_eq]
      _ ≤ ∫ y, (Ioc 1 u).indicator g y := by
          refine integral_mono (hneg_eq ▸ hint_lo.comp_neg) hint_hi fun y ↦ ?_
          by_cases hy : y ∈ Ioc 1 u
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            dsimp only [g]
            have hTeq : cauchyTransform (twoSidedNormalPValue (-y)) =
                cauchyTransform (twoSidedNormalPValue y) := by simp [twoSidedNormalPValue_apply]
            have hTnn : 0 ≤ cauchyTransform (twoSidedNormalPValue y) :=
              cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le
                (hy.1.le.trans (le_abs_self y))
            have hpdf_le : gaussianPDFReal μ₀ 1 (-y) ≤ gaussianPDFReal μ₀ 1 y := by
              simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hsq : (y - μ₀) ^ 2 ≤ (-y - μ₀) ^ 2 := by nlinarith [hy.1, hμ₀]
              linarith
            rw [hTeq]
            exact mul_le_mul_of_nonneg_right hpdf_le hTnn
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have h_hi_ub : ∫ y, (Ioc 1 u).indicator g y ≤
      (u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) * ((Real.exp (μ₀ * u) - Real.exp (μ₀ * 1)) / μ₀) := by
    let F : ℝ → ℝ := fun y ↦ (u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y)
    have hF_int : IntervalIntegrable F volume 1 u :=
      (Continuous.intervalIntegrable (by fun_prop) 1 u)
    have hF_ioc : Integrable ((Ioc 1 u).indicator F) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp hF_int
    have h_mono : ∀ y : ℝ, (Ioc 1 u).indicator g y ≤ (Ioc 1 u).indicator F y := fun y ↦ by
      by_cases hy : y ∈ Ioc 1 u
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have hy1 : 1 ≤ y := hy.1.le
        have hT := cauchyTransform_twoSidedNormalPValue_le_inv_mul hy1
        have hpdf0_pos : 0 < gaussianPDFReal 0 1 y := gaussianPDFReal_pos 0 1 y one_ne_zero
        have hpdf_ratio : gaussianPDFReal μ₀ 1 y / gaussianPDFReal 0 1 y =
            Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y) := by
          simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
          have hpi_ne : (Real.sqrt (2 * π))⁻¹ ≠ 0 := by positivity
          rw [mul_div_mul_left _ _ hpi_ne, ← Real.exp_sub, ← Real.exp_add]
          congr 1; ring
        calc gaussianPDFReal μ₀ 1 y * cauchyTransform (twoSidedNormalPValue y)
            ≤ gaussianPDFReal μ₀ 1 y * (y / (2 * gaussianPDFReal 0 1 y)) :=
              mul_le_mul_of_nonneg_left hT (gaussianPDFReal_nonneg μ₀ 1 y)
          _ = (y / 2) * (gaussianPDFReal μ₀ 1 y / gaussianPDFReal 0 1 y) := by ring
          _ = (y / 2) * (Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y)) := by rw [hpdf_ratio]
          _ ≤ (u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y) := by
              have hnn : 0 ≤ Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y) := by positivity
              calc (y / 2) * (Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y))
                  ≤ (u / 2) * (Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * y)) :=
                    mul_le_mul_of_nonneg_right (by linarith [hy.2]) hnn
                _ = F y := by dsimp only [F]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    have h_int_F : ∫ y, (Ioc 1 u).indicator F y =
        (u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) * ((Real.exp (μ₀ * u) - Real.exp (μ₀ * 1)) / μ₀) := by
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hu]
      dsimp only [F]
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul hμ₀.ne']
    exact (integral_mono hint_hi hF_ioc h_mono).trans_eq h_int_F
  have h_sum_eq : ∫ x, S.indicator g x =
      (∫ x, (Ico (-u) (-1)).indicator g x) + ∫ x, (Ioc 1 u).indicator g x := by
    rw [hS_split, Set.indicator_union_of_disjoint hdisj]
    simpa only using integral_add hint_lo hint_hi
  rw [h_int_eq, h_sum_eq]
  have h_2 : (∫ x, (Ico (-u) (-1)).indicator g x) + ∫ x, (Ioc 1 u).indicator g x ≤
      2 * ((u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) *
        ((Real.exp (μ₀ * u) - Real.exp (μ₀ * 1)) / μ₀)) := by
    linarith [h_lo_le_hi, h_hi_ub]
  have hexp_drop : (Real.exp (μ₀ * u) - Real.exp (μ₀ * 1)) / μ₀ ≤ Real.exp (μ₀ * u) / μ₀ := by
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hμ₀.le
  calc (∫ x, (Ico (-u) (-1)).indicator g x) + ∫ x, (Ioc 1 u).indicator g x
      ≤ 2 * ((u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) *
          ((Real.exp (μ₀ * u) - Real.exp (μ₀ * 1)) / μ₀)) := h_2
    _ ≤ 2 * ((u / 2) * Real.exp (-(μ₀ ^ 2 / 2)) * (Real.exp (μ₀ * u) / μ₀)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_drop (by positivity))
          zero_le_two
    _ = (u / μ₀) * (Real.exp (-(μ₀ ^ 2 / 2)) * Real.exp (μ₀ * u)) := by ring
    _ = (u / μ₀) * Real.exp (μ₀ * u - μ₀ ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 2; ring

end Papers.arxiv_2107_06040
