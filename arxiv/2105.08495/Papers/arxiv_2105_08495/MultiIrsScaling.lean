module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Kang, Changsheng You, Rui Zhang,
   "IRS-Aided Wireless Relaying: Optimal Deployment and Capacity Scaling", arXiv:2105.08495
   (v1), https://arxiv.org/abs/2105.08495, DOI: https://doi.org/10.1109/LWC.2021.3123075.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08495.MultiIrsBounds
public import Papers.arxiv_2105_08495.SingleIrs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multi-IRS Quadratic Capacity Scaling, Optimal Allocation, and Deployment Comparison

This module formalizes Section IV.C, Footnote 6, and the Section V deployment comparisons of Zhenyu
Kang, Changsheng You, and Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity
Scaling*, `arXiv:2105.08495v2` (`you_WCL.tex`).

## Main declarations

* `Papers.arxiv_2105_08495.proposition4_multiIrs_scaling`,
  `Papers.arxiv_2105_08495.proposition4_multiIrs_scaling_floor`,
  `Papers.arxiv_2105_08495.proposition4_multiIrs_scaling_rational`,
  `Papers.arxiv_2105_08495.proposition4_multiIrs_scaling_exact_multiple`: quadratic capacity
  scaling order $\lim_{M \to \infty} C^{\mathrm{(M)}} / \log_2 M = 2$ (Proposition 3, eq. `(25)`).
* `Papers.arxiv_2105_08495.asymptoticMultiIrsRateOffset`,
  `Papers.arxiv_2105_08495.tendsto_multiIrsCapacity_sub_two_log2`,
  `Papers.arxiv_2105_08495.optimal_element_allocation_quarter`,
  `Papers.arxiv_2105_08495.asymptoticMultiIrsRateOffset_le_quarter`,
  `Papers.arxiv_2105_08495.asymptoticMultiIrsRateOffset_eq_quarter_iff`,
  `Papers.arxiv_2105_08495.asymptoticMultiIrsRateOffset_quarter_sub_third`,
  `Papers.arxiv_2105_08495.asymptoticMultiIrsRateOffset_third_lt_quarter`: second-order rate
  offset (eqs. `(26)`–`(29)`), unique global maximizer `ρ = 1 / 4`, and exact $\log_2(9 / 8)$
  offset advantage over equal three-way allocation `ρ = 1 / 3`.
* `Papers.arxiv_2105_08495.multiIrsCapacity_zero_end_eq_singleIrsNearR`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_end_scaling`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_relay_eq_independent`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_relay_symm_eq`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_relay_half_eq`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_relay_scaling`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_relay_half_scaling`,
  `Papers.arxiv_2105_08495.multiIrsCapacity_zero_relay_symm_scaling`: Footnote 6 reductions and
  order-1 $\log_2 M$ scaling theorems at `ρ = 0` (`M₁ = M₃ = 0`) and `ρ = 1 / 2` (`M₂ = 0`).
* `Papers.arxiv_2105_08495.eventually_lt_multiIrsCapacity_of_tendsto_div_log2`,
  `Papers.arxiv_2105_08495.eventually_singleIrsNearR_lt_multiIrsCapacity`,
  `Papers.arxiv_2105_08495.eventually_singleIrsNearS_lt_multiIrsCapacity`,
  `Papers.arxiv_2105_08495.eventually_singleIrsNearD_lt_multiIrsCapacity`,
  `Papers.arxiv_2105_08495.section5_multiIrs_gt_singleIrs`: asymptotic and concrete Section V
  strict superiority of multi-IRS deployment over all single-IRS strategies.

## Source correspondence

Formalizes Proposition 3 (eqs. `(25)`–`(29)`), Footnote 6 (`ρ ∈ {0, 1 / 2}`), and the Section V
comparison of `arXiv:2105.08495v2`.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### 1. Quadratic Capacity Scaling Order and Optimal Element Allocation -/

section CapacityScaling

private lemma tendsto_multiIrs_bounds_div_sq (g : RelayGeometry) (p : ChannelParams)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (M₁ M₂ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds η)) :
    Filter.Tendsto (fun M : ℕ ↦ multiIrsLowChannelGain g p (M₁ M) (M₂ M) / (M : ℝ) ^ 2)
        Filter.atTop
        (nhds (p.refGain ^ (3 / 2 : ℝ) /
          ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
            (p.pathLossExp / 2 : ℝ)) * ρ * η)) ∧
      Filter.Tendsto (fun M : ℕ ↦ multiIrsUppChannelGain g p (M₁ M) (M₂ M) / (M : ℝ) ^ 2)
        Filter.atTop
        (nhds (p.refGain ^ (3 / 2 : ℝ) /
          ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
            (p.pathLossExp / 2 : ℝ)) * ρ * η)) := by
  let b : ℝ := p.refGain ^ (3 / 2 : ℝ) /
    ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
      (p.pathLossExp / 2 : ℝ))
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos p.refGain_pos _)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (altRelayIrs_pos g) g.altEndIrs_pos)
      (dist_sourceIrsPos_relayIrsPos_pos g)) _)
  refine ⟨?_, ?_⟩
  · refine InformationTheory.tendsto_quadratic_sandwich_div_sq
      (a := p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ))
      (b := b) (c₁ := 0) (c₂ := 0) hb hρ hη h₁ h₂ ?_ ?_
    · filter_upwards with M; rw [multiIrsLowChannelGain_def]
      exact max_le (le_trans (le_of_eq (by ring)) (le_max_left _ _)) (le_max_right _ _)
    · filter_upwards with M
      rw [multiIrsLowChannelGain_def, zero_mul, zero_mul, add_zero, add_zero]
      have ha : 0 ≤ p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) :=
        div_nonneg (Real.rpow_nonneg p.refGain_pos.le _) (Real.rpow_nonneg g.halfDist_pos.le _)
      have hprod : 0 ≤ b * ((M₁ M : ℝ) * (M₂ M : ℝ)) :=
        mul_nonneg hb.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      dsimp only [b] at hprod ⊢
      exact max_le (by linarith [show (M₁ M : ℝ) * (M₂ M : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) = p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) * ((M₁ M : ℝ) * (M₂ M : ℝ)) from by ring]) (by linarith)
  · refine InformationTheory.tendsto_quadratic_sandwich_div_sq
      (a := p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ)) (b := b)
      (c₁ := p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)))
      (c₂ := p.refGain / (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)))
      hb hρ hη h₁ h₂ ?_ ?_
    · filter_upwards with M; rw [multiIrsUppChannelGain_def]
      refine max_le ?_ (multiIrsUppChannelGain_nonneg g p (M₁ M) (M₂ M))
      have := p.refGain_pos; have := g.halfDist_pos
      have := altRelayIrs_pos g; have := g.altEndIrs_pos
      have hsq1 : 0 ≤ g.halfDist ^ 2 + g.altEndIrs ^ 2 := by positivity
      have hsq2 : 0 ≤ g.halfDist ^ 2 + g.altRelayIrs ^ 2 := by positivity
      have h1 : 0 ≤ (M₁ M : ℝ) * p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
          (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.refGain_pos.le)
          (mul_nonneg (Real.rpow_nonneg g.altEndIrs_pos.le _) (Real.rpow_nonneg hsq1 _))
      have h2 : 0 ≤ (M₂ M : ℝ) * p.refGain / (g.altRelayIrs ^ (p.pathLossExp / 2 : ℝ) *
          (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.pathLossExp / 4 : ℝ)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.refGain_pos.le)
          (mul_nonneg (Real.rpow_nonneg (altRelayIrs_pos g).le _) (Real.rpow_nonneg hsq2 _))
      have ha : 0 ≤ p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) := by positivity
      dsimp only [b]
      linarith [show p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ)) * ((M₁ M : ℝ) * (M₂ M : ℝ)) =
        (M₁ M : ℝ) * (M₂ M : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
          ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
            (p.pathLossExp / 2 : ℝ)) from by ring]
    · filter_upwards with M; rw [multiIrsUppChannelGain_def]; exact le_of_eq (by ring)

private lemma tendsto_multiIrs_cap_div_log2_gen (g : RelayGeometry) (p : ChannelParams)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (d : ℕ) (hd : 0 < d)
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds η))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) / Real.logb 2 (d * M : ℕ))
      Filter.atTop (nhds 2) := by
  have hb : 0 < p.refGain ^ (3 / 2 : ℝ) /
      ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
        (p.pathLossExp / 2 : ℝ)) :=
    div_pos (Real.rpow_pos_of_pos p.refGain_pos _)
      (Real.rpow_pos_of_pos (mul_pos (mul_pos (altRelayIrs_pos g) g.altEndIrs_pos)
        (dist_sourceIrsPos_relayIrsPos_pos g)) _)
  have hne : p.refGain ^ (3 / 2 : ℝ) /
      ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
        (p.pathLossExp / 2 : ℝ)) * ρ * η ≠ 0 := by positivity
  obtain ⟨hlow_sq, hupp_sq⟩ := tendsto_multiIrs_bounds_div_sq g p hρ hη M₁ M₂ h₁ h₂
  have hlow := InformationTheory.tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
    (k := 2) (by decide) (snrRatio_pos p) hne hlow_sq
  have hupp := InformationTheory.tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
    (k := 2) (by decide) (snrRatio_pos p) hne hupp_sq
  have hcap : Filter.Tendsto (fun M : ℕ ↦
      multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
        (angSR M) (angRD M) / Real.logb 2 M) Filter.atTop (nhds 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
      exact div_le_div_of_nonneg_right
        (lemma1_multiIrs_capacity_ge_low g p (hM M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M))
        (Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))).le
    · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
      exact div_le_div_of_nonneg_right
        (lemma2_multiIrs_capacity_le_upp g p (M₁ M) (M₂ M) (M₃ M)
          (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M))
        (Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))).le
  have hlog_ratio : Filter.Tendsto (fun M : ℕ ↦ Real.logb 2 (d * M : ℕ) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
    have hlogM : Filter.Tendsto (fun M : ℕ ↦ Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
    have hlim : Filter.Tendsto (fun M : ℕ ↦ Real.logb 2 (d : ℝ) / Real.logb 2 M + 1)
        Filter.atTop (nhds 1) := by
      simpa [zero_add] using (tendsto_const_nhds.div_atTop hlogM).add_const (1 : ℝ)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by lia : M ≠ 0)
    have hlogne : Real.logb 2 (M : ℝ) ≠ 0 :=
      (Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))).ne'
    rw [Nat.cast_mul, Real.logb_mul hdne hMne]; field_simp
  have hdiv := hcap.div hlog_ratio one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
  have hlogne : Real.logb 2 (M : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))).ne'
  change (multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
      (angSR M) (angRD M) / Real.logb 2 M) /
      (Real.logb 2 (d * M : ℕ) / Real.logb 2 M) = _
  rw [div_div_div_cancel_right₀ hlogne]

/-- **Proposition 3** of `arXiv:2105.08495v2` (eq. `(25)`): for any element split fraction
`ρ ∈ (0, 1 / 2)` and any element count sequences with `M₁ M = M₃ M`, `M₁ M / M → ρ`, and
`M₂ M / M → 1 - 2 * ρ`, the normalized multi-IRS capacity `C^(M) / log₂ M` converges to `2`. -/
theorem proposition4_multiIrs_scaling (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  simpa using tendsto_multiIrs_cap_div_log2_gen g p hρ.1 (sub_pos.mpr (by linarith [hρ.2]))
    1 one_pos M₁ M₂ M₃ hM h₁ h₂ s₁ s₂ s₃ angSR angRD

/-- Real-valued floor specialization of `proposition4_multiIrs_scaling`: for any real
`ρ ∈ (0, 1 / 2)`, setting `M₁ M = M₃ M = ⌊ρ M⌋` and `M₂ M = M - 2 ⌊ρ M⌋` yields
`C^(M) / log₂ M → 2`. -/
theorem proposition4_multiIrs_scaling_floor (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (s₁ : ∀ M : ℕ, UpaPartition (Nat.floor (ρ * M)))
    (s₂ : ∀ M : ℕ, UpaPartition (M - 2 * Nat.floor (ρ * M)))
    (s₃ : ∀ M : ℕ, UpaPartition (Nat.floor (ρ * M)))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (Nat.floor (ρ * M)) (M - 2 * Nat.floor (ρ * M))
          (Nat.floor (ρ * M)) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  have h₁ : Filter.Tendsto (fun M : ℕ ↦ (Nat.floor (ρ * M) : ℝ) / M) Filter.atTop (nhds ρ) := by
    have hinv : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlow : Filter.Tendsto (fun M : ℕ ↦ ρ - (1 : ℝ) / (M : ℝ)) Filter.atTop (nhds ρ) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := ρ)).sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
      have hsub : ρ * (M : ℝ) - 1 ≤ (Nat.floor (ρ * (M : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (ρ * (M : ℝ))]
      rw [show ρ - 1 / (M : ℝ) = (ρ * (M : ℝ) - 1) / (M : ℝ) from by field_simp]
      exact div_le_div_of_nonneg_right hsub hMpos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
      rw [div_le_iff₀ hMpos]
      exact Nat.floor_le (mul_nonneg hρ.1.le hMpos.le)
  have h₂ : Filter.Tendsto (fun M : ℕ ↦ ((M - 2 * Nat.floor (ρ * M) : ℕ) : ℝ) / M)
      Filter.atTop (nhds (1 - 2 * ρ)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (h₁.const_mul 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    have hle_real : (Nat.floor (ρ * (M : ℝ)) : ℝ) ≤ ρ * (M : ℝ) :=
      Nat.floor_le (mul_nonneg hρ.1.le hMpos.le)
    have hle_nat : 2 * Nat.floor (ρ * M) ≤ M := by
      exact_mod_cast (show (2 * Nat.floor (ρ * (M : ℝ)) : ℝ) < (M : ℝ) by nlinarith [hρ.2]).le
    rw [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_ofNat]; field_simp
  exact proposition4_multiIrs_scaling g p hρ _ _ _ (fun M ↦ rfl) h₁ h₂ s₁ s₂ s₃ angSR angRD

/-- Rational-fraction specialization of `proposition4_multiIrs_scaling`: for integers `0 < p₁`
and `2 * p₁ < q` (so `ρ = p₁ / q ∈ (0, 1 / 2)`), setting `M₁ M = M₃ M = p₁ * (M / q)` and
`M₂ M = M - 2 * (p₁ * (M / q))` yields `C^(M) / log₂ M → 2`. -/
theorem proposition4_multiIrs_scaling_rational (g : RelayGeometry) (p : ChannelParams)
    {p₁ q : ℕ} (hp₁ : 0 < p₁) (hlt : 2 * p₁ < q)
    (s₁ : ∀ M : ℕ, UpaPartition (p₁ * (M / q)))
    (s₂ : ∀ M : ℕ, UpaPartition (M - 2 * (p₁ * (M / q))))
    (s₃ : ∀ M : ℕ, UpaPartition (p₁ * (M / q)))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (p₁ * (M / q)) (M - 2 * (p₁ * (M / q)))
          (p₁ * (M / q)) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  have hq : 0 < q := by lia
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp₁pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁
  have hlt_real : (2 * p₁ : ℝ) < (q : ℝ) := by exact_mod_cast hlt
  have hρ : (p₁ : ℝ) / q ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos hp₁pos hqpos, by rw [div_lt_div_iff₀ hqpos (by norm_num)]; linarith⟩
  have h₁ : Filter.Tendsto (fun M : ℕ ↦ ((p₁ * (M / q) : ℕ) : ℝ) / M)
      Filter.atTop (nhds ((p₁ : ℝ) / q)) := by
    have hdiv := (InformationTheory.tendsto_nat_div_const_div hq).const_mul (p₁ : ℝ)
    rw [show (p₁ : ℝ) * (1 / (q : ℝ)) = (p₁ : ℝ) / q from by ring] at hdiv
    exact hdiv.congr (fun M ↦ by rw [Nat.cast_mul]; ring)
  have h₂ : Filter.Tendsto (fun M : ℕ ↦ ((M - 2 * (p₁ * (M / q)) : ℕ) : ℝ) / M)
      Filter.atTop (nhds (1 - 2 * ((p₁ : ℝ) / q))) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (h₁.const_mul 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    have hle : 2 * (p₁ * (M / q)) ≤ M :=
      calc 2 * (p₁ * (M / q)) = (2 * p₁) * (M / q) := by ring
        _ ≤ q * (M / q) := Nat.mul_le_mul_right _ hlt.le
        _ ≤ M := Nat.mul_div_le M q
    rw [Nat.cast_sub hle, Nat.cast_mul]; norm_num; field_simp
  exact proposition4_multiIrs_scaling g p hρ _ _ _ (fun M ↦ rfl) h₁ h₂ s₁ s₂ s₃ angSR angRD

/-- Exact integer-multiple specialization of Proposition 3: for integers `0 < p₁` and
`2 * p₁ < q`, taking total element counts `M = q * k` with exact partition
`M₁ = p₁ * k`, `M₂ = (q - 2 * p₁) * k`, `M₃ = p₁ * k` (`M₁ + M₂ + M₃ = q * k`) yields
`C^(M)(q * k) / log₂ (q * k) → 2` as `k → ∞`. -/
theorem proposition4_multiIrs_scaling_exact_multiple (g : RelayGeometry) (p : ChannelParams)
    {p₁ q : ℕ} (hp₁ : 0 < p₁) (hlt : 2 * p₁ < q)
    (s₁ : ∀ k : ℕ, UpaPartition (p₁ * k))
    (s₂ : ∀ k : ℕ, UpaPartition ((q - 2 * p₁) * k))
    (s₃ : ∀ k : ℕ, UpaPartition (p₁ * k))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun k : ℕ ↦
        multiIrsCapacity g p (p₁ * k) ((q - 2 * p₁) * k) (p₁ * k)
          (s₁ k) (s₂ k) (s₃ k) (angSR k) (angRD k) / Real.logb 2 (q * k : ℕ))
      Filter.atTop (nhds 2) := by
  have hp₁pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁
  have hηpos : (0 : ℝ) < ((q - 2 * p₁ : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < q - 2 * p₁)
  have hk₁ : Filter.Tendsto (fun k : ℕ ↦ ((p₁ * k : ℕ) : ℝ) / k) Filter.atTop (nhds (p₁ : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by lia : 0 < k)
    rw [Nat.cast_mul]; field_simp
  have hk₂ : Filter.Tendsto (fun k : ℕ ↦ (((q - 2 * p₁) * k : ℕ) : ℝ) / k)
      Filter.atTop (nhds ((q - 2 * p₁ : ℕ) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by lia : 0 < k)
    rw [Nat.cast_mul]; field_simp
  exact tendsto_multiIrs_cap_div_log2_gen g p hp₁pos hηpos q (by lia) _ _ _ (fun _ ↦ rfl)
    hk₁ hk₂ s₁ s₂ s₃ angSR angRD

/-- Asymptotic constant rate offset in $C^{\mathrm{(M)}}(M) = 2\log_2 M + \mathrm{offset}(\rho) +
o(1)$ (eqs. `(26)`–`(29)`):
$\log_2\Bigl(\frac{\sqrt{P}\,\beta_0^{3/2}\,\rho(1 - 2\rho)}{\sigma\,(H_1 H_2
D_{\mathrm{I_1, I_2}})^{\alpha/2}}\Bigr)$. -/
noncomputable def asymptoticMultiIrsRateOffset (g : RelayGeometry) (p : ChannelParams)
    (ρ : ℝ) : ℝ :=
  Real.logb 2 ((snrRatio p) ^ (1 / 2 : ℝ) * p.refGain ^ (3 / 2 : ℝ) * (ρ * (1 - 2 * ρ)) /
    ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
      (p.pathLossExp / 2 : ℝ)))

private lemma tendsto_halfLog2Rate_sub_two_log2 {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    {h : ℕ → ℝ} (hh : Filter.Tendsto (fun M : ℕ ↦ h M / (M : ℝ) ^ 2) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun M : ℕ ↦ InformationTheory.halfLog2Rate (γ * (h M) ^ 2) - 2 * Real.logb 2 M)
      Filter.atTop (nhds (Real.logb 2 (γ ^ (1 / 2 : ℝ) * L))) := by
  let u : ℕ → ℝ := fun M ↦ 1 / (M : ℝ) ^ 4 + γ * (h M / (M : ℝ) ^ 2) ^ 2
  have hpow4 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ 4) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hinv4 : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) ^ 4) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow4
  have hu : Filter.Tendsto u Filter.atTop (nhds (γ * L ^ 2)) := by
    simpa [u, zero_add] using hinv4.add ((hh.pow 2).const_mul γ)
  have hγL : 0 < γ * L ^ 2 := mul_pos hγ (sq_pos_of_ne_zero hL.ne')
  have hlim : Filter.Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) * Real.logb 2 (u M))
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.logb 2 (γ * L ^ 2))) :=
    (hu.logb hγL.ne').const_mul (1 / 2 : ℝ)
  have heq_lim : (1 / 2 : ℝ) * Real.logb 2 (γ * L ^ 2) =
      Real.logb 2 (γ ^ (1 / 2 : ℝ) * L) := by
    have hsq : γ * L ^ 2 = (γ ^ (1 / 2 : ℝ) * L) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (γ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hγ.le]; norm_num
    rw [hsq, Real.logb_pow]; ring
  rw [heq_lim] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hu.eventually (Ioi_mem_nhds hγL)] with M hM1 huM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
  have hM4ne : (M : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hMpos.ne'
  have hprod : 1 + γ * (h M) ^ 2 = (M : ℝ) ^ 4 * u M := by simp only [u]; field_simp
  rw [InformationTheory.halfLog2Rate_def, hprod, Real.logb_mul hM4ne huM.ne', Real.logb_pow]
  push_cast; ring

/-- Second-order asymptotic expansion $C^{\mathrm{(M)}}(M) - 2\log_2 M \to
\mathrm{asymptoticMultiIrsRateOffset}(g, p, \rho)$ (eqs. `(26)`–`(29)`). -/
theorem tendsto_multiIrsCapacity_sub_two_log2 (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) - 2 * Real.logb 2 M)
      Filter.atTop (nhds (asymptoticMultiIrsRateOffset g p ρ)) := by
  set b := p.refGain ^ (3 / 2 : ℝ) /
    ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
      (p.pathLossExp / 2 : ℝ))
  have hb : 0 < b := div_pos (Real.rpow_pos_of_pos p.refGain_pos _)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (altRelayIrs_pos g) g.altEndIrs_pos)
      (dist_sourceIrsPos_relayIrsPos_pos g)) _)
  have hη : 0 < 1 - 2 * ρ := sub_pos.mpr (by linarith [hρ.2])
  have hbρη : 0 < b * ρ * (1 - 2 * ρ) := mul_pos (mul_pos hb hρ.1) hη
  have heq_off : Real.logb 2 ((snrRatio p) ^ (1 / 2 : ℝ) * (b * ρ * (1 - 2 * ρ))) =
      asymptoticMultiIrsRateOffset g p ρ := by
    rw [asymptoticMultiIrsRateOffset]; congr 1; simp only [b]; ring
  obtain ⟨hlow_sq, hupp_sq⟩ := tendsto_multiIrs_bounds_div_sq g p hρ.1 hη M₁ M₂ h₁ h₂
  have hlow := tendsto_halfLog2Rate_sub_two_log2 (snrRatio_pos p) hbρη hlow_sq
  have hupp := tendsto_halfLog2Rate_sub_two_log2 (snrRatio_pos p) hbρη hupp_sq
  rw [heq_off] at hlow hupp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards with M
    exact sub_le_sub_right
      (lemma1_multiIrs_capacity_ge_low g p (hM M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M)) _
  · filter_upwards with M
    exact sub_le_sub_right
      (lemma2_multiIrs_capacity_le_upp g p (M₁ M) (M₂ M) (M₃ M)
        (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M)) _

/-- **Optimal Element Allocation** (`ρ = 1 / 4`, i.e. $M_1 = M_3 = M/4$, $M_2 = M/2$):
for all `ρ : ℝ`, `ρ * (1 - 2 * ρ) ≤ 1 / 8`, with equality if and only if `ρ = 1 / 4`. -/
theorem optimal_element_allocation_quarter (ρ : ℝ) :
    ρ * (1 - 2 * ρ) ≤ 1 / 8 ∧ (ρ * (1 - 2 * ρ) = 1 / 8 ↔ ρ = 1 / 4) :=
  ⟨InformationTheory.quadPartition_le_one_eighth ρ,
   InformationTheory.quadPartition_eq_one_eighth_iff ρ⟩

private lemma asymptoticMultiIrsRateOffset_eq_logb_mul (g : RelayGeometry) (p : ChannelParams)
    (ρ : ℝ) :
    asymptoticMultiIrsRateOffset g p ρ =
      Real.logb 2 (((snrRatio p) ^ (1 / 2 : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
        ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
          (p.pathLossExp / 2 : ℝ))) * (ρ * (1 - 2 * ρ))) := by
  rw [asymptoticMultiIrsRateOffset]; congr 1; ring

private lemma asymptoticMultiIrsRateOffset_const_pos (g : RelayGeometry) (p : ChannelParams) :
    0 < (snrRatio p) ^ (1 / 2 : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
      ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
        (p.pathLossExp / 2 : ℝ)) :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (snrRatio_pos p) _)
    (Real.rpow_pos_of_pos p.refGain_pos _))
    (Real.rpow_pos_of_pos (mul_pos (mul_pos (altRelayIrs_pos g) g.altEndIrs_pos)
      (dist_sourceIrsPos_relayIrsPos_pos g)) _)

/-- The asymptotic multi-IRS rate offset `asymptoticMultiIrsRateOffset g p ρ` is maximized over
`ρ ∈ (0, 1 / 2)` at `ρ = 1 / 4`. -/
theorem asymptoticMultiIrsRateOffset_le_quarter (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    asymptoticMultiIrsRateOffset g p ρ ≤ asymptoticMultiIrsRateOffset g p (1 / 4) := by
  have hc := asymptoticMultiIrsRateOffset_const_pos g p
  have hprod : 0 < ρ * (1 - 2 * ρ) := mul_pos hρ.1 (sub_pos.mpr (by linarith [hρ.2]))
  have hle : ρ * (1 - 2 * ρ) ≤ (1 / 4 : ℝ) * (1 - 2 * (1 / 4)) := by
    rw [show (1 / 4 : ℝ) * (1 - 2 * (1 / 4)) = 1 / 8 from by norm_num]
    exact (optimal_element_allocation_quarter ρ).1
  rw [asymptoticMultiIrsRateOffset_eq_logb_mul, asymptoticMultiIrsRateOffset_eq_logb_mul]
  exact Real.logb_le_logb_of_le one_lt_two (mul_pos hc hprod) (mul_le_mul_of_nonneg_left hle hc.le)

/-- Strict uniqueness of the optimal element partition `ρ = 1 / 4`: for `ρ ∈ (0, 1 / 2)`,
`asymptoticMultiIrsRateOffset g p ρ = asymptoticMultiIrsRateOffset g p (1 / 4)` iff `ρ = 1 / 4`. -/
theorem asymptoticMultiIrsRateOffset_eq_quarter_iff (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    asymptoticMultiIrsRateOffset g p ρ = asymptoticMultiIrsRateOffset g p (1 / 4) ↔
      ρ = 1 / 4 := by
  constructor
  · intro heq
    have hc := asymptoticMultiIrsRateOffset_const_pos g p
    have hprod : 0 < ρ * (1 - 2 * ρ) := mul_pos hρ.1 (sub_pos.mpr (by linarith [hρ.2]))
    have hqprod : (0 : ℝ) < (1 / 4 : ℝ) * (1 - 2 * (1 / 4)) := by norm_num
    rw [asymptoticMultiIrsRateOffset_eq_logb_mul, asymptoticMultiIrsRateOffset_eq_logb_mul] at heq
    have hinj := (Real.strictMonoOn_logb one_lt_two).injOn
      (mul_pos hc hprod) (mul_pos hc hqprod) heq
    have hmul : ρ * (1 - 2 * ρ) = 1 / 8 := by
      have := mul_left_cancel₀ hc.ne' hinj; linarith
    exact (optimal_element_allocation_quarter ρ).2.mp hmul
  · intro h; subst h; rfl

/-- Exact second-order asymptotic rate offset advantage `Real.logb 2 (9 / 8)` of the optimal
element allocation `ρ = 1 / 4` over equal three-way allocation `ρ = 1 / 3`. -/
theorem asymptoticMultiIrsRateOffset_quarter_sub_third (g : RelayGeometry) (p : ChannelParams) :
    asymptoticMultiIrsRateOffset g p (1 / 4) - asymptoticMultiIrsRateOffset g p (1 / 3) =
      Real.logb 2 (9 / 8) := by
  set C := (snrRatio p) ^ (1 / 2 : ℝ) * p.refGain ^ (3 / 2 : ℝ) /
    ((g.altRelayIrs * g.altEndIrs * dist (sourceIrsPos g) (relayIrsPos g)) ^
      (p.pathLossExp / 2 : ℝ))
  have hC : 0 < C := asymptoticMultiIrsRateOffset_const_pos g p
  have h14 : asymptoticMultiIrsRateOffset g p (1 / 4) =
      Real.logb 2 ((9 / 8 : ℝ) * (C * (1 / 9))) := by
    rw [asymptoticMultiIrsRateOffset_eq_logb_mul]; congr 1; ring
  have h13 : asymptoticMultiIrsRateOffset g p (1 / 3) = Real.logb 2 (C * (1 / 9)) := by
    rw [asymptoticMultiIrsRateOffset_eq_logb_mul]; congr 1; ring
  rw [h14, h13, Real.logb_mul (by norm_num) (mul_pos hC (by norm_num)).ne']
  ring

/-- Strict asymptotic superiority of `ρ = 1 / 4` over equal three-way allocation `ρ = 1 / 3`
(Section V, Fig. 2(a)). -/
theorem asymptoticMultiIrsRateOffset_third_lt_quarter (g : RelayGeometry) (p : ChannelParams) :
    asymptoticMultiIrsRateOffset g p (1 / 3) < asymptoticMultiIrsRateOffset g p (1 / 4) := by
  have hpos : 0 < Real.logb 2 (9 / 8 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
  linarith [asymptoticMultiIrsRateOffset_quarter_sub_third g p]

end CapacityScaling

/-! ### 2. Boundary Reductions (Footnote 6) and Superiority Over Single-IRS Deployment -/

section DeploymentComparison

private lemma isEmpty_upa_zero (s : UpaPartition 0) : IsEmpty (Fin s.horiz × Fin s.vert) :=
  Fintype.card_eq_zero_iff.mp s.card_prod_eq

private lemma multiIrsRateSR_zero_end (g : RelayGeometry) (p : ChannelParams)
    (s₁ : UpaPartition 0) {M₂ : ℕ} (s₂ : UpaPartition M₂) (angSR : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    multiIrsRateSR g p s₁ s₂ angSR Φ₁ Φ₂ =
      singleIrsNearRRateSR g p angSR.angSI₂ s₂ angSR.angI₂R Φ₂ := by
  have := isEmpty_upa_zero s₁
  have h1 : vecI₂R g p angSR.angI₂R s₂ = vecIR g p angSR.angI₂R s₂ := rfl
  have h2 : vecSI₂ g p angSR.angSI₂ s₂ = vecSI g p angSR.angSI₂ s₂ := rfl
  have hch : multiIrsChannelSR g p s₁ s₂ angSR Φ₁ Φ₂ =
      singleIrsNearRChannelSR g p angSR.angSI₂ s₂ angSR.angI₂R Φ₂ := by
    rw [multiIrsChannelSR_def, singleIrsNearRChannelSR_def,
      InformationTheory.doubleReflectChannel_def, h1, h2]
    simp [InformationTheory.singleReflectChannel_def]
  rw [multiIrsRateSR_def, singleIrsNearRRateSR_def, hch]

private lemma multiIrsRateRD_zero_end (g : RelayGeometry) (p : ChannelParams)
    {M₂ : ℕ} (s₂ : UpaPartition M₂) (s₃ : UpaPartition 0) (angRD : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :
    multiIrsRateRD g p s₂ s₃ angRD Φ₂ Φ₃ =
      singleIrsNearRRateRD g p angRD.angRI₂ s₂ angRD.angI₂D Φ₂ := by
  have := isEmpty_upa_zero s₃
  have h1 : vecI₂D g p angRD.angI₂D s₂ = vecID g p angRD.angI₂D s₂ := rfl
  have h2 : vecRI₂ g p angRD.angRI₂ s₂ = vecRI g p angRD.angRI₂ s₂ := rfl
  have hch : multiIrsChannelRD g p s₂ s₃ angRD Φ₂ Φ₃ =
      singleIrsNearRChannelRD g p angRD.angRI₂ s₂ angRD.angI₂D Φ₂ := by
    rw [multiIrsChannelRD_def, singleIrsNearRChannelRD_def,
      InformationTheory.doubleReflectChannel_def, h1, h2]
    simp [InformationTheory.singleReflectChannel_def]
  rw [multiIrsRateRD_def, singleIrsNearRRateRD_def, hch]

/-- **Footnote 6 (`ρ = 0` reduction)**: setting `M₁ = M₃ = 0` and `M₂ = M` reduces
`multiIrsCapacity` identically to `singleIrsNearRCapacity`. -/
theorem multiIrsCapacity_zero_end_eq_singleIrsNearR (g : RelayGeometry) (p : ChannelParams)
    (M : ℕ) (s₁ : UpaPartition 0) (s₂ : UpaPartition M) (s₃ : UpaPartition 0)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacity g p 0 M 0 s₁ s₂ s₃ angSR angRD =
      singleIrsNearRCapacity g p angSR.angSI₂ s₂ angSR.angI₂R angRD.angRI₂ angRD.angI₂D := by
  have hSR :
      ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      (singleIrsNearRRateSR g p angSR.angSI₂ s₂ angSR.angI₂R ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
    ext x; constructor
    · rintro ⟨⟨Φ₁, Φ₂⟩, ⟨_, hΦ₂⟩, rfl⟩
      exact ⟨Φ₂, hΦ₂, (multiIrsRateSR_zero_end g p s₁ s₂ angSR Φ₁ Φ₂).symm⟩
    · rintro ⟨Φ₂, hΦ₂, rfl⟩
      exact ⟨(1, Φ₂), ⟨InformationTheory.isUnimodularDiag_one, hΦ₂⟩,
        multiIrsRateSR_zero_end g p s₁ s₂ angSR 1 Φ₂⟩
  have hRD :
      ((fun q :
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
        multiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      (singleIrsNearRRateRD g p angRD.angRI₂ s₂ angRD.angI₂D ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
    ext x; constructor
    · rintro ⟨⟨Φ₂, Φ₃⟩, ⟨hΦ₂, _⟩, rfl⟩
      exact ⟨Φ₂, hΦ₂, (multiIrsRateRD_zero_end g p s₂ s₃ angRD Φ₂ Φ₃).symm⟩
    · rintro ⟨Φ₂, hΦ₂, rfl⟩
      exact ⟨(Φ₂, 1), ⟨hΦ₂, InformationTheory.isUnimodularDiag_one⟩,
        multiIrsRateRD_zero_end g p s₂ s₃ angRD Φ₂ 1⟩
  rw [multiIrsCapacity_def, singleIrsNearRCapacity_def, hSR, hRD]

/-- **Footnote 6 (`ρ = 0` scaling order)**: when `M₁ = M₃ = 0` and `M₂ = M`, multi-IRS capacity
grows linearly in `log₂ M` (`order 1`), matching single-IRS deployment near `R`. -/
theorem multiIrsCapacity_zero_end_scaling (g : RelayGeometry) (p : ChannelParams)
    (s₁ : ℕ → UpaPartition 0) (s₂ : ∀ M : ℕ, UpaPartition M)
    (s₃ : ℕ → UpaPartition 0)
    (angSR : ℕ → MultiIrsLinkAnglesSR) (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p 0 M 0 (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  have hlim := proposition1_singleIrsNearR_scaling g p s₂
    (fun M ↦ (angSR M).angSI₂) (fun M ↦ (angSR M).angI₂R)
    (fun M ↦ (angRD M).angRI₂) (fun M ↦ (angRD M).angI₂D)
  refine hlim.congr (fun M ↦ ?_)
  rw [multiIrsCapacity_zero_end_eq_singleIrsNearR]

private lemma multiIrsRateSR_zero_relay (g : RelayGeometry) (p : ChannelParams)
    {M₁ : ℕ} (s₁ : UpaPartition M₁) (s₂ : UpaPartition 0) (angSR : MultiIrsLinkAnglesSR)
    (Φ₁ : Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ) :
    multiIrsRateSR g p s₁ s₂ angSR Φ₁ Φ₂ =
      singleIrsNearSRateSR g p angSR.angSI₁ s₁ angSR.angI₁R Φ₁ := by
  have := isEmpty_upa_zero s₂
  have h1 : vecI₁R g p angSR.angI₁R s₁ = nearSVecIR g p angSR.angI₁R s₁ := rfl
  have h2 : vecSI₁ g p angSR.angSI₁ s₁ = nearSVecSI g p angSR.angSI₁ s₁ := rfl
  have hch : multiIrsChannelSR g p s₁ s₂ angSR Φ₁ Φ₂ =
      singleIrsNearSChannelSR g p angSR.angSI₁ s₁ angSR.angI₁R Φ₁ := by
    rw [multiIrsChannelSR_def, singleIrsNearSChannelSR_def,
      InformationTheory.doubleReflectChannel_def, h1, h2]
    simp [InformationTheory.singleReflectChannel_def]
  rw [multiIrsRateSR_def, singleIrsNearSRateSR_def, hch]

private lemma multiIrsRateRD_zero_relay (g : RelayGeometry) (p : ChannelParams)
    (s₂ : UpaPartition 0) {M₃ : ℕ} (s₃ : UpaPartition M₃) (angRD : MultiIrsLinkAnglesRD)
    (Φ₂ : Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ)
    (Φ₃ : Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ) :
    multiIrsRateRD g p s₂ s₃ angRD Φ₂ Φ₃ =
      singleIrsNearDRateRD g p angRD.angRI₃ s₃ angRD.angI₃D Φ₃ := by
  have := isEmpty_upa_zero s₂
  have h1 : vecI₃D g p angRD.angI₃D s₃ = nearDVecID g p angRD.angI₃D s₃ := rfl
  have h2 : vecRI₃ g p angRD.angRI₃ s₃ = nearDVecRI g p angRD.angRI₃ s₃ := rfl
  have hch : multiIrsChannelRD g p s₂ s₃ angRD Φ₂ Φ₃ =
      singleIrsNearDChannelRD g p angRD.angRI₃ s₃ angRD.angI₃D Φ₃ := by
    rw [multiIrsChannelRD_def, singleIrsNearDChannelRD_def,
      InformationTheory.doubleReflectChannel_def, h1, h2]
    simp [InformationTheory.singleReflectChannel_def]
  rw [multiIrsRateRD_def, singleIrsNearDRateRD_def, hch]

/-- **Footnote 6 (`ρ = 1 / 2` independent end-IRS decoupling)**: setting `M₂ = 0` eliminates the
double-reflection link so `multiIrsCapacity` decouples into independent passive beamforming
optimizations at `I₁` (assisting `S → R`) and `I₃` (assisting `R → D`). -/
theorem multiIrsCapacity_zero_relay_eq_independent (g : RelayGeometry) (p : ChannelParams)
    (M₁ M₃ : ℕ) (s₁ : UpaPartition M₁) (s₂ : UpaPartition 0) (s₃ : UpaPartition M₃)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacity g p M₁ 0 M₃ s₁ s₂ s₃ angSR angRD =
      (1 / 2 : ℝ) * min
        (sSup (singleIrsNearSRateSR g p angSR.angSI₁ s₁ angSR.angI₁R ''
          {Φ | InformationTheory.IsUnimodularDiag Φ}))
        (sSup (singleIrsNearDRateRD g p angRD.angRI₃ s₃ angRD.angI₃D ''
          {Φ | InformationTheory.IsUnimodularDiag Φ})) := by
  have hSR :
      ((fun q :
          Matrix (Fin s₁.horiz × Fin s₁.vert) (Fin s₁.horiz × Fin s₁.vert) ℂ ×
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ↦
        multiIrsRateSR g p s₁ s₂ angSR q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      (singleIrsNearSRateSR g p angSR.angSI₁ s₁ angSR.angI₁R ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
    ext x; constructor
    · rintro ⟨⟨Φ₁, Φ₂⟩, ⟨hΦ₁, _⟩, rfl⟩
      exact ⟨Φ₁, hΦ₁, (multiIrsRateSR_zero_relay g p s₁ s₂ angSR Φ₁ Φ₂).symm⟩
    · rintro ⟨Φ₁, hΦ₁, rfl⟩
      exact ⟨(Φ₁, 1), ⟨hΦ₁, InformationTheory.isUnimodularDiag_one⟩,
        multiIrsRateSR_zero_relay g p s₁ s₂ angSR Φ₁ 1⟩
  have hRD :
      ((fun q :
          Matrix (Fin s₂.horiz × Fin s₂.vert) (Fin s₂.horiz × Fin s₂.vert) ℂ ×
          Matrix (Fin s₃.horiz × Fin s₃.vert) (Fin s₃.horiz × Fin s₃.vert) ℂ ↦
        multiIrsRateRD g p s₂ s₃ angRD q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      (singleIrsNearDRateRD g p angRD.angRI₃ s₃ angRD.angI₃D ''
        {Φ | InformationTheory.IsUnimodularDiag Φ}) := by
    ext x; constructor
    · rintro ⟨⟨Φ₂, Φ₃⟩, ⟨_, hΦ₃⟩, rfl⟩
      exact ⟨Φ₃, hΦ₃, (multiIrsRateRD_zero_relay g p s₂ s₃ angRD Φ₂ Φ₃).symm⟩
    · rintro ⟨Φ₃, hΦ₃, rfl⟩
      exact ⟨(1, Φ₃), ⟨InformationTheory.isUnimodularDiag_one, hΦ₃⟩,
        multiIrsRateRD_zero_relay g p s₂ s₃ angRD 1 Φ₃⟩
  rw [multiIrsCapacity_def, hSR, hRD]

/-- Closed-form symmetric evaluation of `multiIrsCapacity` at `ρ = 1 / 2` with `M₁ = M₃ = M` and
`M₂ = 0` (`2 * M` total reflecting elements, corresponding to `M / 2` per end IRS out of total
budget `2 * M`). See `multiIrsCapacity_zero_relay_half_eq` and
`multiIrsCapacity_zero_relay_half_scaling` for the total-budget `M` formulation. -/
theorem multiIrsCapacity_zero_relay_symm_eq (g : RelayGeometry) (p : ChannelParams)
    (M : ℕ) (s₁ : UpaPartition M) (s₂ : UpaPartition 0) (s₃ : UpaPartition M)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacity g p M 0 M s₁ s₂ s₃ angSR angRD =
      InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            (M : ℝ) * p.refGain /
              (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) := by
  rw [multiIrsCapacity_zero_relay_eq_independent, sSup_singleIrsNearSRateSR,
    sSup_singleIrsNearDRateRD, min_self]
  ring

/-- Closed-form evaluation of `multiIrsCapacity` at `ρ = 1 / 2` for total element budget `M`
(`M₁ = M₃ = M / 2`, `M₂ = 0`). -/
theorem multiIrsCapacity_zero_relay_half_eq (g : RelayGeometry) (p : ChannelParams)
    (M : ℕ) (s₁ : UpaPartition (M / 2)) (s₂ : UpaPartition 0) (s₃ : UpaPartition (M / 2))
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    multiIrsCapacity g p (M / 2) 0 (M / 2) s₁ s₂ s₃ angSR angRD =
      InformationTheory.halfLog2Rate
        (snrRatio p *
          (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
            ((M / 2 : ℕ) : ℝ) * p.refGain /
              (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
                (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2) :=
  multiIrsCapacity_zero_relay_symm_eq g p (M / 2) s₁ s₂ s₃ angSR angRD

/-- **Footnote 6 (`ρ = 1 / 2` order-1 capacity scaling)**: whenever `M₂ = 0` and the two
independent end IRSs grow proportionally (`M₁ M / M → ρ₁ > 0`, `M₃ M / M → ρ₃ > 0`), the
multi-IRS capacity scales linearly in `log₂ M` (`order 1`) without double-reflection cooperation. -/
theorem multiIrsCapacity_zero_relay_scaling (g : RelayGeometry) (p : ChannelParams)
    {ρ₁ ρ₃ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₃ : 0 < ρ₃) (M₁ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ₁))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ₃))
    (s₁ : ∀ M : ℕ, UpaPartition (M₁ M)) (s₂ : ℕ → UpaPartition 0)
    (s₃ : ∀ M : ℕ, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR) (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (M₁ M) 0 (M₃ M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) /
          Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  let a : ℝ := p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ)
  let b : ℝ := p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
    (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))
  have hb : 0 < b := div_pos p.refGain_pos (mul_pos (Real.rpow_pos_of_pos g.altEndIrs_pos _)
    (Real.rpow_pos_of_pos (by positivity [g.halfDist_pos]) _))
  have hh₁ : Filter.Tendsto (fun M : ℕ ↦ (a + (M₁ M : ℝ) * b) / (M : ℝ) ^ 1)
      Filter.atTop (nhds (ρ₁ * b)) := by
    have hlim : Filter.Tendsto
        (fun M : ℕ ↦ a / (M : ℝ) + ((M₁ M : ℝ) / (M : ℝ)) * b)
        Filter.atTop (nhds (0 + ρ₁ * b)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (h₁.mul_const b)
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    rw [pow_one, add_div, mul_div_right_comm]
  have hh₃ : Filter.Tendsto (fun M : ℕ ↦ (a + (M₃ M : ℝ) * b) / (M : ℝ) ^ 1)
      Filter.atTop (nhds (ρ₃ * b)) := by
    have hlim : Filter.Tendsto
        (fun M : ℕ ↦ a / (M : ℝ) + ((M₃ M : ℝ) / (M : ℝ)) * b)
        Filter.atTop (nhds (0 + ρ₃ * b)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (h₃.mul_const b)
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by lia : 0 < M)
    rw [pow_one, add_div, mul_div_right_comm]
  have hlim₁ : Filter.Tendsto (fun M : ℕ ↦
      InformationTheory.halfLog2Rate (snrRatio p * (a + (M₁ M : ℝ) * b) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
    simpa using InformationTheory.tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
      (k := 1) one_pos (snrRatio_pos p) (mul_ne_zero hρ₁.ne' hb.ne') hh₁
  have hlim₃ : Filter.Tendsto (fun M : ℕ ↦
      InformationTheory.halfLog2Rate (snrRatio p * (a + (M₃ M : ℝ) * b) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 1) := by
    simpa using InformationTheory.tendsto_halfLog2Rate_sq_div_log2_of_tendsto_div_pow
      (k := 1) one_pos (snrRatio_pos p) (mul_ne_zero hρ₃.ne' hb.ne') hh₃
  have hmin := hlim₁.min hlim₃
  rw [min_self] at hmin
  refine hmin.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
  have hlog : 0 < Real.logb 2 (M : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
  rw [multiIrsCapacity_zero_relay_eq_independent, sSup_singleIrsNearSRateSR,
    sSup_singleIrsNearDRateRD]
  dsimp only [a, b]
  simp only [mul_div_assoc']
  set u := InformationTheory.halfLog2Rate
    (snrRatio p * (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
      (M₁ M : ℝ) * p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2)
  set v := InformationTheory.halfLog2Rate
    (snrRatio p * (p.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.pathLossExp / 2 : ℝ) +
      (M₃ M : ℝ) * p.refGain / (g.altEndIrs ^ (p.pathLossExp / 2 : ℝ) *
        (g.altEndIrs ^ 2 + g.halfDist ^ 2) ^ (p.pathLossExp / 4 : ℝ))) ^ 2)
  rcases le_total u v with huv | hvu
  · have hdiv : u / Real.logb 2 M ≤ v / Real.logb 2 M := div_le_div_of_nonneg_right huv hlog.le
    rw [min_eq_left hdiv, show (1 / 2 : ℝ) * min (2 * u) (2 * v) = u by
      rw [min_eq_left (by linarith)]; ring]
  · have hdiv : v / Real.logb 2 M ≤ u / Real.logb 2 M := div_le_div_of_nonneg_right hvu hlog.le
    rw [min_eq_right hdiv, show (1 / 2 : ℝ) * min (2 * u) (2 * v) = v by
      rw [min_eq_right (by linarith)]; ring]

/-- **Footnote 6 (`ρ = 1 / 2` total-budget `M` scaling)**: setting `M₁ = M₃ = M / 2` and
`M₂ = 0` yields `lim_{M → ∞} C^(M)(M / 2, 0, M / 2) / log₂ M = 1`. -/
theorem multiIrsCapacity_zero_relay_half_scaling (g : RelayGeometry) (p : ChannelParams)
    (s₁ : ∀ M : ℕ, UpaPartition (M / 2)) (s₂ : ℕ → UpaPartition 0)
    (s₃ : ∀ M : ℕ, UpaPartition (M / 2))
    (angSR : ℕ → MultiIrsLinkAnglesSR) (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        multiIrsCapacity g p (M / 2) 0 (M / 2) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) /
          Real.logb 2 M)
      Filter.atTop (nhds 1) := by
  have hdiv :
      Filter.Tendsto (fun M : ℕ ↦ ((M / 2 : ℕ) : ℝ) / M) Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa using InformationTheory.tendsto_nat_div_const_div (d := 2) (by decide)
  exact multiIrsCapacity_zero_relay_scaling g p (by norm_num) (by norm_num)
    (fun M ↦ M / 2) (fun M ↦ M / 2) hdiv hdiv s₁ s₂ s₃ angSR angRD

/-- **Footnote 6 (`ρ = 1 / 2` symmetric `2 * K` budget scaling)**: with `K` elements on each end
IRS (`2 * K` total elements, `M₂ = 0`), `lim_{K → ∞} C^(M)(K, 0, K) / log₂ (2 * K) = 1`. -/
theorem multiIrsCapacity_zero_relay_symm_scaling (g : RelayGeometry) (p : ChannelParams)
    (s₁ : ∀ K : ℕ, UpaPartition K) (s₂ : ℕ → UpaPartition 0)
    (s₃ : ∀ K : ℕ, UpaPartition K)
    (angSR : ℕ → MultiIrsLinkAnglesSR) (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun K : ℕ ↦
        multiIrsCapacity g p K 0 K (s₁ K) (s₂ K) (s₃ K) (angSR K) (angRD K) /
          Real.logb 2 (2 * K : ℕ))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto
      (fun K : ℕ ↦
        multiIrsCapacity g p K 0 K (s₁ K) (s₂ K) (s₃ K) (angSR K) (angRD K) / Real.logb 2 K)
      Filter.atTop (nhds 1) :=
    multiIrsCapacity_zero_relay_scaling g p one_pos one_pos
      (fun K ↦ K) (fun K ↦ K)
      (by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with K hK
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by lia : K ≠ 0)
        rw [div_self hK0])
      (by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with K hK
        have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by lia : K ≠ 0)
        rw [div_self hK0])
      s₁ s₂ s₃ angSR angRD
  have hlog : Filter.Tendsto (fun K : ℕ ↦ Real.logb 2 (2 * K : ℕ) / Real.logb 2 K)
      Filter.atTop (nhds 1) := by
    have hlogK : Filter.Tendsto (fun K : ℕ ↦ Real.logb 2 (K : ℝ)) Filter.atTop Filter.atTop :=
      (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
    have hlim : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) / Real.logb 2 K + 1)
        Filter.atTop (nhds 1) := by
      simpa [zero_add] using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlogK).add_const (1 : ℝ)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with K hK2
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast (by lia : K ≠ 0)
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hKne,
      Real.logb_self_eq_one one_lt_two]
    have hlogne : Real.logb 2 (K : ℝ) ≠ 0 :=
      (Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < K))).ne'
    field_simp
  have hdiv := h1.div hlog one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with K hK2
  have hlogne : Real.logb 2 (K : ℝ) ≠ 0 :=
    (Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < K))).ne'
  change (multiIrsCapacity g p K 0 K (s₁ K) (s₂ K) (s₃ K) (angSR K) (angRD K) /
      Real.logb 2 K) / (Real.logb 2 (2 * K : ℕ) / Real.logb 2 K) = _
  rw [div_div_div_cancel_right₀ hlogne]

/-- **Asymptotic Superiority Principle**: for any scheme whose capacity `f M` has logarithmic
scaling order `s < 2`, the multi-IRS capacity strictly exceeds `f M` for all sufficiently large
`M`. -/
theorem eventually_lt_multiIrsCapacity_of_tendsto_div_log2
    (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    {f : ℕ → ℝ} {s : ℝ} (hs : s < 2)
    (hf : Filter.Tendsto (fun M : ℕ ↦ f M / Real.logb 2 M) Filter.atTop (nhds s)) :
    ∀ᶠ M : ℕ in Filter.atTop,
      f M < multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
        (angSR M) (angRD M) := by
  have hMlim := proposition4_multiIrs_scaling g p hρ M₁ M₂ M₃ hM h₁ h₂ s₁ s₂ s₃ angSR angRD
  filter_upwards [hf.eventually_lt hMlim hs, Filter.eventually_ge_atTop 2] with M hdiv hM2
  have hlog : 0 < Real.logb 2 (M : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
  exact (div_lt_div_iff_of_pos_right hlog).mp hdiv

/-- Asymptotic strict superiority of multi-IRS deployment over single-IRS deployment near `R`
(`C^(R)(M) < C^(M)(M)` for all sufficiently large `M`). -/
theorem eventually_singleIrsNearR_lt_multiIrsCapacity
    (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      singleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M) <
        multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) :=
  eventually_lt_multiIrsCapacity_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ hM h₁ h₂
    s₁ s₂ s₃ angSR angRD one_lt_two
    (proposition1_singleIrsNearR_scaling g p sI angSI angIR angRI angID)

/-- Asymptotic strict superiority of multi-IRS deployment over single-IRS deployment near `S`
(`C^(S)(M) < C^(M)(M)` for all sufficiently large `M`). -/
theorem eventually_singleIrsNearS_lt_multiIrsCapacity
    (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angSI angIR : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      singleIrsNearSCapacity g p (angSI M) (sI M) (angIR M) <
        multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) :=
  eventually_lt_multiIrsCapacity_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ hM h₁ h₂
    s₁ s₂ s₃ angSR angRD zero_lt_two
    (proposition2_singleIrsNearS_scaling g p sI angSI angIR)

/-- Asymptotic strict superiority of multi-IRS deployment over single-IRS deployment near `D`
(`C^(D)(M) < C^(M)(M)` for all sufficiently large `M`). -/
theorem eventually_singleIrsNearD_lt_multiIrsCapacity
    (g : RelayGeometry) (p : ChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M₁ M₂ M₃ : ℕ → ℕ) (hM : ∀ M, M₁ M = M₃ M)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angRI angID : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      singleIrsNearDCapacity g p (angRI M) (sI M) (angID M) <
        multiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) :=
  eventually_lt_multiIrsCapacity_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ hM h₁ h₂
    s₁ s₂ s₃ angSR angRD zero_lt_two
    (singleIrsNearDCapacity_scaling g p sI angRI angID)

/-- **Concrete Non-Asymptotic Section V Superiority**: on `(section5Geometry,
section5ChannelParams)` (`L = 500`, `H₁ = 5`, `H₂ = 4`, `β₀ = 10⁻³`, `α = 2`) with `M = 2000`
elements and optimal allocation `ρ = 1 / 4` (`M₁ = M₃ = 500`, `M₂ = 1000`), multi-IRS deployment
strictly outperforms single-IRS deployment near `R`, which strictly outperforms single-IRS
deployments near `S` and `D`. -/
theorem section5_multiIrs_gt_singleIrs
    (sI : UpaPartition 2000) (s₁ : UpaPartition 500)
    (s₂ : UpaPartition 1000) (s₃ : UpaPartition 500)
    (angSI_S angIR_S angRI_D angID_D angSI angIR angRI angID : LinkAngles)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    singleIrsNearDCapacity section5Geometry section5ChannelParams angRI_D sI angID_D =
      singleIrsNearSCapacity section5Geometry section5ChannelParams angSI_S sI angIR_S ∧
    singleIrsNearSCapacity section5Geometry section5ChannelParams angSI_S sI angIR_S <
      singleIrsNearRCapacity section5Geometry section5ChannelParams angSI sI angIR angRI angID ∧
    singleIrsNearRCapacity section5Geometry section5ChannelParams angSI sI angIR angRI angID <
      multiIrsCapacity section5Geometry section5ChannelParams
        500 1000 500 s₁ s₂ s₃ angSR angRD := by
  refine ⟨singleIrsNearDCapacity_eq_nearS _ _ _ _ _ _ _,
    singleIrsNearSCapacity_lt_nearR _ _ _ (by decide) _ _ _ _ _ _, ?_⟩
  refine lt_of_lt_of_le ?_
    (lemma1_multiIrs_capacity_ge_low section5Geometry section5ChannelParams
      rfl s₁ s₂ s₃ angSR angRD)
  rw [singleIrsNearRCapacity_eq, multiIrsCapacityLow_def]
  set s : ℝ := Real.sqrt (1e-3 : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 1e-3 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 1 / 25 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrpow_half : (1e-3 : ℝ) ^ (1 / 2 : ℝ) = s := Real.sqrt_eq_rpow (1e-3 : ℝ) |>.symm
  have hrpow_three_halves : (1e-3 : ℝ) ^ (3 / 2 : ℝ) = 1e-3 * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, hrpow_half]
  have hL : section5Geometry.halfDist = 500 := rfl
  have hH1 : section5Geometry.altRelayIrs = 5 := rfl
  have hH2 : section5Geometry.altEndIrs = 4 := rfl
  have hB0 : section5ChannelParams.refGain = 1e-3 := rfl
  have hA : section5ChannelParams.pathLossExp = 2 := rfl
  have h_single_denom_gt : 500 < Real.sqrt (5 ^ 2 + 500 ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h_single_rpow : ((5 : ℝ) ^ 2 + (500 : ℝ) ^ 2) ^ ((2 : ℝ) / 4) =
      Real.sqrt (5 ^ 2 + 500 ^ 2) := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h_single_upper :
      s / 500 + (2000 : ℝ) * 1e-3 / (5 * Real.sqrt (5 ^ 2 + 500 ^ 2)) < s * (34 / 1000) := by
    have hterm2 : (2000 : ℝ) * 1e-3 / (5 * Real.sqrt (5 ^ 2 + 500 ^ 2)) < s * (32 / 1000) := by
      rw [← hs_sq, show (2000 : ℝ) * s ^ 2 = s * (2000 * s) by ring]
      have hlt1 : 2000 * s / (5 * Real.sqrt (5 ^ 2 + 500 ^ 2)) < 32 / 1000 := by
        rw [div_lt_div_iff₀ (mul_pos (by norm_num) (by linarith)) (by norm_num)]
        nlinarith
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left hlt1 hs_pos
    linarith
  have h_inter_lt : Real.sqrt (500 ^ 2 + (5 - 4) ^ 2) < 501 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h_inter_pos : 0 < Real.sqrt (500 ^ 2 + (5 - 4) ^ 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have h_multi_lower :
      s * (25 / 501 - 1 / 500) <
        (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (500 ^ 2 + (5 - 4) ^ 2)) - s / 500 := by
    have hterm1 : s * (25 / 501) <
        (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (500 ^ 2 + (5 - 4) ^ 2)) := by
      rw [show (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (500 ^ 2 + (5 - 4) ^ 2)) =
        s * (25 / Real.sqrt (500 ^ 2 + (5 - 4) ^ 2)) by ring]
      exact mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_left (by norm_num) h_inter_pos h_inter_lt) hs_pos
    linarith
  have hgap : s * (34 / 1000) < s * (25 / 501 - 1 / 500) :=
    mul_lt_mul_of_pos_left (by norm_num) hs_pos
  have h1 := multiIrsLowChannelGain_nonneg section5Geometry section5ChannelParams 500 1000
  rw [multiIrsLowChannelGain_def, dist_sourceIrsPos_relayIrsPos, hL, hH1, hH2, hB0, hA,
    hrpow_half, hrpow_three_halves] at h1
  rw [multiIrsLowChannelGain_def, dist_sourceIrsPos_relayIrsPos, hL, hH1, hH2, hB0, hA,
    hrpow_half, hrpow_three_halves, h_single_rpow]
  simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1 ⊢
  have h2 : 0 ≤ s / 500 + (2000 : ℝ) * 1e-3 / (5 * Real.sqrt (5 ^ 2 + 500 ^ 2)) :=
    add_nonneg (div_nonneg hs_pos.le (by norm_num))
      (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hgain_lt : s / 500 + (2000 : ℝ) * 1e-3 / (5 * Real.sqrt (5 ^ 2 + 500 ^ 2)) <
      max ((500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (500 ^ 2 + (5 - 4) ^ 2)) - s / 500)
        0 :=
    lt_of_lt_of_le (by linarith) (le_max_left _ _)
  exact InformationTheory.halfLog2Rate_strictMono
    (lt_of_lt_of_le (by norm_num)
      (mul_nonneg (snrRatio_pos section5ChannelParams).le (sq_nonneg _)))
    (mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hgain_lt)
      (snrRatio_pos section5ChannelParams))

end DeploymentComparison

end Papers.arxiv_2105_08495

end
