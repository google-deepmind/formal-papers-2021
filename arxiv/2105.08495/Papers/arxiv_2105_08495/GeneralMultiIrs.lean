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

public import Papers.arxiv_2105_08495.GeneralMultiIrsPlacement

/-!
# Generalized Multi-IRS Capacity Scaling, Dominance, and Asymmetric Benchmark

This module completes the formalization of Footnote 2 (`you_WCL.tex:350`) of Zhenyu Kang,
Changsheng You, and Rui Zhang, *IRS-Aided Wireless Relaying: Optimal Deployment and Capacity
Scaling*, `arXiv:2105.08495v2` (`you_WCL.tex`), establishing
asymptotic quadratic capacity scaling (`order 2`) under arbitrary unequal transmit powers
$(P_{\mathrm{S}}, P_{\mathrm{R}})$ and intermediate relay placements $x_{\mathrm{R}} \in (0, 2L)$
(including rate-balancing placements), strict asymptotic dominance over all single-IRS strategies,
and a concrete unequal-power benchmark.

## Main declarations

* `Papers.arxiv_2105_08495.genMultiIrs_varying_scaling`: order-`2` capacity scaling under any
  unequal `(P_S, P_R)`, proportional IRS growth, and arbitrary relay trajectories
  `x_R M ∈ (0, 2L)`.
* `Papers.arxiv_2105_08495.genProposition4_multiIrs_scaling`: fixed-placement extension of
  Proposition 3 (`C^(M) / log₂ M → 2`).
* `Papers.arxiv_2105_08495.genMultiIrs_balanced_scaling`: existence of per-`M` rate-balancing
  intermediate relay coordinates `x_R^*(M) ∈ (0, 2L)` achieving equal optimal `S → R` and `R → D`
  hop rates together with quadratic scaling order `2`.
* `Papers.arxiv_2105_08495.eventually_lt_genMultiIrsCapacity_varying_of_tendsto_div_log2`,
  `Papers.arxiv_2105_08495.eventually_lt_genMultiIrsCapacity_of_tendsto_div_log2`,
  `Papers.arxiv_2105_08495.eventually_genSingleIrsNearR_lt_genMultiIrsCapacity`,
  `Papers.arxiv_2105_08495.eventually_genSingleIrsNearR_balanced_lt_genMultiIrsCapacity_balanced`,
  `Papers.arxiv_2105_08495.eventually_genSingleIrsNearS_lt_genMultiIrsCapacity`,
  `Papers.arxiv_2105_08495.eventually_genSingleIrsNearD_lt_genMultiIrsCapacity`: strict asymptotic
  dominance of generalized multi-IRS relaying over single-IRS deployments.
* `Papers.arxiv_2105_08495.footnote2_unequalPower_benchmark`: concrete asymmetric unequal-power
  benchmark at `P_S = 9` W, `P_R = 1` W, `x_R = 750 ≠ 500`, `M = 2000` proving
  `C^(D) = C^(S) < C^(R) < C^(M)`.

## Source correspondence

Formalizes the scaling-order conclusions of Footnote 2 (`you_WCL.tex:350`) extending Proposition 3
and Section V deployment comparisons to general `(P_S, P_R)` and intermediate `x_R ∈ (0, 2L)`.
-/

public section

open PaperLib

namespace Papers.arxiv_2105_08495

/-! ### Private Monotonicity and Normalization Helpers -/

private lemma halfLog2Rate_mono_sq_g {γ x y : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    InformationTheory.halfLog2Rate (γ * x ^ 2) ≤ InformationTheory.halfLog2Rate (γ * y ^ 2) :=
  InformationTheory.halfLog2Rate_mono
    (by linarith [mul_nonneg hγ (sq_nonneg x)])
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hxy) hγ)

private lemma two_mul_halfLog2Rate_g (x : ℝ) :
    2 * InformationTheory.halfLog2Rate x = Real.logb 2 (1 + x) := by
  rw [InformationTheory.halfLog2Rate_def]; ring

/-! ### 1. Generalized Multi-IRS Capacity Scaling Under Arbitrary and Balanced Placements -/

section GenMultiScaling

/-- **Footnote 2 (Arbitrary-placement multi-IRS quadratic scaling order `2`)**: for any unequal
powers `(P_S, P_R)`, any proportional IRS allocations `M₁ M / M → ρ₁ > 0`, `M₂ M / M → ρ₂ > 0`,
`M₃ M / M → ρ₃ > 0`, and **any** sequence of intermediate relay placements `xR M ∈ (0, 2L)`
(including per-`M` rate-balancing placements), `C^(M)(xR M) / log₂ M → 2`. -/
theorem genMultiIrs_varying_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ₁ ρ₂ ρ₃ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hρ₃ : 0 < ρ₃)
    (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ₁))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds ρ₂))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ₃))
    (xR : ℕ → ℝ) (hxR : ∀ M, xR M ∈ Set.Ioo 0 (2 * g.halfDist))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        genMultiIrsCapacity (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
          (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  let Pmin : ℝ := min (snrRatioS p) (snrRatioR p)
  let Pmax : ℝ := max (snrRatioS p) (snrRatioR p)
  have hPmin : 0 < Pmin := lt_min (snrRatioS_pos p) (snrRatioR_pos p)
  have hPmax : 0 < Pmax := lt_max_of_lt_left (snrRatioS_pos p)
  let M_min : ℕ → ℕ := fun M ↦ min (M₁ M) (M₃ M)
  let M_max : ℕ → ℕ := fun M ↦ max (M₁ M) (M₃ M)
  have hM_min :
      Filter.Tendsto (fun M : ℕ ↦ (M_min M : ℝ) / M) Filter.atTop (nhds (min ρ₁ ρ₃)) := by
    refine (h₁.min h₃).congr (fun M ↦ ?_)
    dsimp only [M_min]
    rcases le_total (M₁ M) (M₃ M) with hle | hle
    · have hle' : (M₁ M : ℝ) ≤ (M₃ M : ℝ) := by exact_mod_cast hle
      rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle' (Nat.cast_nonneg M))]
    · have hle' : (M₃ M : ℝ) ≤ (M₁ M : ℝ) := by exact_mod_cast hle
      rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle' (Nat.cast_nonneg M))]
  have hM_max :
      Filter.Tendsto (fun M : ℕ ↦ (M_max M : ℝ) / M) Filter.atTop (nhds (max ρ₁ ρ₃)) := by
    refine (h₁.max h₃).congr (fun M ↦ ?_)
    dsimp only [M_max]
    rcases le_total (M₁ M) (M₃ M) with hle | hle
    · have hle' : (M₁ M : ℝ) ≤ (M₃ M : ℝ) := by exact_mod_cast hle
      rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle' (Nat.cast_nonneg M))]
    · have hle' : (M₃ M : ℝ) ≤ (M₁ M : ℝ) := by exact_mod_cast hle
      rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle' (Nat.cast_nonneg M))]
  let b_low : ℝ := (1 / 2 : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
    ((g.altRelayIrs * g.altEndIrs *
      Real.sqrt ((2 * g.halfDist) ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
      (p.base.pathLossExp / 2 : ℝ))
  have hb_low : 0 < b_low :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos p.base.refGain_pos _))
      (Real.rpow_pos_of_pos (mul_pos (mul_pos g.altRelayIrs_pos g.altEndIrs_pos)
        (Real.sqrt_pos.mpr (by positivity [g.halfDist_pos]))) _)
  let a_upp : ℝ := p.base.refGain ^ (1 / 2 : ℝ) / g.halfDist ^ (p.base.pathLossExp / 2 : ℝ)
  let b_upp : ℝ := p.base.refGain ^ (3 / 2 : ℝ) /
    ((g.altRelayIrs * g.altEndIrs *
      Real.sqrt (g.halfDist ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
      (p.base.pathLossExp / 2 : ℝ))
  let c₁_upp : ℝ := p.base.refGain /
    (g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ) *
      (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))
  let c₂_upp : ℝ := p.base.refGain /
    (g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ) *
      (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.base.pathLossExp / 4 : ℝ))
  have hb_upp : 0 < b_upp := div_pos (Real.rpow_pos_of_pos p.base.refGain_pos _)
    (Real.rpow_pos_of_pos (mul_pos (mul_pos g.altRelayIrs_pos g.altEndIrs_pos)
      (Real.sqrt_pos.mpr (by positivity [g.halfDist_pos]))) _)
  have ha_nn : 0 ≤ a_upp := by dsimp only [a_upp]; positivity [p.base.refGain_pos, g.halfDist_pos]
  have hc1_nn : 0 ≤ c₁_upp := by
    dsimp only [c₁_upp]; positivity [p.base.refGain_pos, g.altEndIrs_pos, g.halfDist_pos]
  have hc2_nn : 0 ≤ c₂_upp := by
    dsimp only [c₂_upp]; positivity [p.base.refGain_pos, g.altRelayIrs_pos, g.halfDist_pos]
  have hlow : Filter.Tendsto (fun M : ℕ ↦
      InformationTheory.halfLog2Rate
        ((Pmin * b_low ^ 2) * ((M_min M : ℝ) * (M₂ M : ℝ)) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 2) :=
    InformationTheory.tendsto_halfLog2Rate_prod_sq_div_log2
      (mul_pos hPmin (sq_pos_of_pos hb_low)) (lt_min hρ₁ hρ₃) hρ₂ hM_min h₂
  let hU_bnd : ℕ → ℝ := fun M ↦
    a_upp + b_upp * ((M_max M : ℝ) * (M₂ M : ℝ)) + c₁_upp * (M_max M : ℝ) + c₂_upp * (M₂ M : ℝ)
  have hupp : Filter.Tendsto (fun M : ℕ ↦
      InformationTheory.halfLog2Rate (Pmax * (hU_bnd M) ^ 2) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
    refine InformationTheory.tendsto_halfLog2Rate_quadratic_sandwich
      (a := a_upp) (b := b_upp) (c₁ := c₁_upp) (c₂ := c₂_upp)
      hPmax hb_upp (lt_max_of_lt_left hρ₁) hρ₂ hM_max h₂ ?_ ?_
    · filter_upwards with M
      refine max_le ?_ (by dsimp only [hU_bnd]; positivity [hb_upp])
      dsimp only [hU_bnd]
      linarith [mul_nonneg hc1_nn (Nat.cast_nonneg (M_max M)),
        mul_nonneg hc2_nn (Nat.cast_nonneg (M₂ M))]
    · filter_upwards with M; exact le_rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    let gM := g.withRelayDist (xR M) (hxR M).1 (hxR M).2
    have hhop_low : ∀ {d : ℝ} (hd0 : 0 < d) (hd2 : d < 2 * g.halfDist) (M_end : ℕ)
        (γ : ℝ) (hγ : 0 ≤ γ) (hP : Pmin ≤ γ) (hM_le : M_min M ≤ M_end) (R_sSup : ℝ),
        2 * InformationTheory.halfLog2Rate
            (γ * genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs d M_end (M₂ M) ^ 2) ≤ R_sSup →
        2 * InformationTheory.halfLog2Rate
            (γ * (p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ)) ^ 2) ≤
          R_sSup →
        2 * InformationTheory.halfLog2Rate
            ((Pmin * b_low ^ 2) * ((M_min M : ℝ) * (M₂ M : ℝ)) ^ 2) ≤ R_sSup := by
      intro d hd0 hd2 M_end γ hγ hP hM_le R_sSup hL hD
      set D := genMultiIrsDoubleGain p g.altRelayIrs g.altEndIrs d M_end (M₂ M)
      set gdir := p.base.refGain ^ (1 / 2 : ℝ) / d ^ (p.base.pathLossExp / 2 : ℝ)
      have hD_ge : 2 * (b_low * ((M_min M : ℝ) * (M₂ M : ℝ))) ≤ D := by
        have hM_r : (M_min M : ℝ) ≤ (M_end : ℝ) := by exact_mod_cast hM_le
        have hd_le : d ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2 ≤
            (2 * g.halfDist) ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2 := by nlinarith
        have hbase_pos : 0 < g.altRelayIrs * g.altEndIrs *
            Real.sqrt (d ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2) :=
          mul_pos (mul_pos g.altRelayIrs_pos g.altEndIrs_pos) (Real.sqrt_pos.mpr (by positivity))
        have hden_le : (g.altRelayIrs * g.altEndIrs *
            Real.sqrt (d ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^ (p.base.pathLossExp / 2 : ℝ) ≤
            (g.altRelayIrs * g.altEndIrs *
              Real.sqrt ((2 * g.halfDist) ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
              (p.base.pathLossExp / 2 : ℝ) :=
          Real.rpow_le_rpow hbase_pos.le
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd_le)
              (mul_nonneg g.altRelayIrs_pos.le g.altEndIrs_pos.le))
            (half_pos p.base.pathLossExp_pos).le
        have hdiv_le : (M_min M : ℝ) * (M₂ M : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
            ((g.altRelayIrs * g.altEndIrs *
              Real.sqrt ((2 * g.halfDist) ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
              (p.base.pathLossExp / 2 : ℝ)) ≤ D := by
          dsimp only [D]; rw [genMultiIrsDoubleGain_def]
          calc _ ≤ (M_min M : ℝ) * (M₂ M : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
                ((g.altRelayIrs * g.altEndIrs *
                  Real.sqrt (d ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
                  (p.base.pathLossExp / 2 : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity [p.base.refGain_pos])
                (Real.rpow_pos_of_pos hbase_pos _) hden_le
            _ ≤ _ := div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_r (Nat.cast_nonneg _))
                (Real.rpow_nonneg p.base.refGain_pos.le _))
              (Real.rpow_nonneg hbase_pos.le _)
        have heq : 2 * (b_low * ((M_min M : ℝ) * (M₂ M : ℝ))) =
            (M_min M : ℝ) * (M₂ M : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
              ((g.altRelayIrs * g.altEndIrs *
                Real.sqrt ((2 * g.halfDist) ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
                (p.base.pathLossExp / 2 : ℝ)) := by
          dsimp only [b_low]; ring
        linarith
      have h0_le : 0 ≤ b_low * ((M_min M : ℝ) * (M₂ M : ℝ)) := by positivity [hb_low]
      have hrate_ge : 2 * InformationTheory.halfLog2Rate
          (γ * (b_low * ((M_min M : ℝ) * (M₂ M : ℝ))) ^ 2) ≤ R_sSup := by
        rcases le_or_gt gdir (D / 2) with hg | hg
        · have hlow_ge : b_low * ((M_min M : ℝ) * (M₂ M : ℝ)) ≤
              genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs d M_end (M₂ M) := by
            rw [genMultiIrsHopLowGain_def]
            exact le_trans (by linarith) (le_max_left _ _)
          linarith [halfLog2Rate_mono_sq_g hγ h0_le hlow_ge]
        · have hdir_ge : b_low * ((M_min M : ℝ) * (M₂ M : ℝ)) ≤ gdir := by linarith
          linarith [halfLog2Rate_mono_sq_g hγ h0_le hdir_ge]
      have hP_sq : Pmin * (b_low * ((M_min M : ℝ) * (M₂ M : ℝ))) ^ 2 ≤
          γ * (b_low * ((M_min M : ℝ) * (M₂ M : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hP (sq_nonneg _)
      have hmP := InformationTheory.halfLog2Rate_mono
        (lt_of_lt_of_le (by norm_num) (mul_nonneg hPmin.le (sq_nonneg _))) hP_sq
      rw [show (Pmin * b_low ^ 2) * ((M_min M : ℝ) * (M₂ M : ℝ)) ^ 2 =
          Pmin * (b_low * ((M_min M : ℝ) * (M₂ M : ℝ))) ^ 2 by ring]
      linarith
    have hD_SR := genMultiIrs_sSup_SR_ge_direct gM p (s₁ M) (s₂ M) (angSR M)
    rw [GeneralRelayGeometry.withRelayDist_relayDist] at hD_SR
    have hD_RD := genMultiIrs_sSup_RD_ge_direct gM p (s₂ M) (s₃ M) (angRD M)
    rw [GeneralRelayGeometry.withRelayDist_destRelayDist] at hD_RD
    have hCapSR : 2 * InformationTheory.halfLog2Rate
        ((Pmin * b_low ^ 2) * ((M_min M : ℝ) * (M₂ M : ℝ)) ^ 2) ≤
        sSup ((fun q :
            Matrix (Fin (s₁ M).horiz × Fin (s₁ M).vert) (Fin (s₁ M).horiz × Fin (s₁ M).vert) ℂ ×
            Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ↦
          genMultiIrsRateSR gM p (s₁ M) (s₂ M) (angSR M) q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧
            InformationTheory.IsUnimodularDiag q.2}) := by
      refine hhop_low (hxR M).1 (hxR M).2 (M₁ M) (snrRatioS p)
        (snrRatioS_pos p).le (min_le_left _ _) (min_le_left _ _) _ ?_ hD_SR
      obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hge⟩ :=
        norm_genMultiIrsChannelSR_coop_ge gM p (s₁ M) (s₂ M) (angSR M)
      dsimp only [gM] at hge
      rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
        GeneralRelayGeometry.withRelayDist_altEndIrs,
        GeneralRelayGeometry.withRelayDist_relayDist] at hge
      have hm := halfLog2Rate_mono_sq_g (snrRatioS_pos p).le
        (genMultiIrsHopLowGain_nonneg p _ _ _ _ _) hge
      have hrate : 2 * InformationTheory.halfLog2Rate
          (snrRatioS p * genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs (xR M)
            (M₁ M) (M₂ M) ^ 2) ≤
          genMultiIrsRateSR gM p (s₁ M) (s₂ M) (angSR M) Φ₁ Φ₂ := by
        rw [genMultiIrsRateSR_def, ← two_mul_halfLog2Rate_g]; linarith
      exact hrate.trans (le_csSup (bddAbove_genMultiIrsRateSR gM p (s₁ M) (s₂ M) (angSR M))
        ⟨(Φ₁, Φ₂), ⟨hΦ₁, hΦ₂⟩, rfl⟩)
    have hCapRD : 2 * InformationTheory.halfLog2Rate
        ((Pmin * b_low ^ 2) * ((M_min M : ℝ) * (M₂ M : ℝ)) ^ 2) ≤
        sSup ((fun q :
            Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ×
            Matrix (Fin (s₃ M).horiz × Fin (s₃ M).vert) (Fin (s₃ M).horiz × Fin (s₃ M).vert) ℂ ↦
          genMultiIrsRateRD gM p (s₂ M) (s₃ M) (angRD M) q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧
            InformationTheory.IsUnimodularDiag q.2}) := by
      refine hhop_low (sub_pos.mpr (hxR M).2) (by linarith [(hxR M).1])
        (M₃ M) (snrRatioR p) (snrRatioR_pos p).le (min_le_right _ _) (min_le_right _ _) _ ?_ hD_RD
      obtain ⟨Φ₂, Φ₃, hΦ₂, hΦ₃, hge⟩ :=
        norm_genMultiIrsChannelRD_coop_ge gM p (s₂ M) (s₃ M) (angRD M)
      dsimp only [gM] at hge
      rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
        GeneralRelayGeometry.withRelayDist_altEndIrs,
        GeneralRelayGeometry.withRelayDist_destRelayDist] at hge
      have hm := halfLog2Rate_mono_sq_g (snrRatioR_pos p).le
        (genMultiIrsHopLowGain_nonneg p _ _ _ _ _) hge
      have hrate : 2 * InformationTheory.halfLog2Rate
          (snrRatioR p * genMultiIrsHopLowGain p g.altRelayIrs g.altEndIrs (2 * g.halfDist - xR M)
            (M₃ M) (M₂ M) ^ 2) ≤
          genMultiIrsRateRD gM p (s₂ M) (s₃ M) (angRD M) Φ₂ Φ₃ := by
        rw [genMultiIrsRateRD_def, ← two_mul_halfLog2Rate_g]; linarith
      exact hrate.trans (le_csSup (bddAbove_genMultiIrsRateRD gM p (s₂ M) (s₃ M) (angRD M))
        ⟨(Φ₂, Φ₃), ⟨hΦ₂, hΦ₃⟩, rfl⟩)
    have hmin_ge : InformationTheory.halfLog2Rate
        ((Pmin * b_low ^ 2) * ((M_min M : ℝ) * (M₂ M : ℝ)) ^ 2) ≤
        genMultiIrsCapacity gM p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) := by
      rw [genMultiIrsCapacity_def]
      linarith [le_min hCapSR hCapRD]
    exact div_le_div_of_nonneg_right hmin_ge hlog.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM2
    have hlog : 0 < Real.logb 2 (M : ℝ) :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
    let gM := g.withRelayDist (xR M) (hxR M).1 (hxR M).2
    have hupp_le := genLemma2_multiIrs_capacity_le_upp gM p (M₁ M) (M₂ M) (M₃ M)
      (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M)
    have hcap_le : genMultiIrsCapacityUpp gM p (M₁ M) (M₂ M) (M₃ M) ≤
        InformationTheory.halfLog2Rate (Pmax * (hU_bnd M) ^ 2) := by
      have hhop_mono : ∀ {d : ℝ} (hd : g.halfDist ≤ d) (M_end : ℕ) (hM_le : M_end ≤ M_max M),
          genMultiIrsHopUppGain p g.altRelayIrs g.altEndIrs d M_end (M₂ M) ≤ hU_bnd M := by
        intro d hd M_end hM_le
        have hanti := genMultiIrsHopUppGain_antitoneOn p g.altRelayIrs_pos g.altEndIrs_pos
          M_end (M₂ M) g.halfDist_pos (lt_of_lt_of_le g.halfDist_pos hd) hd
        have hM_r : (M_end : ℝ) ≤ (M_max M : ℝ) := by exact_mod_cast hM_le
        have h1 : genMultiIrsDoubleGain p g.altRelayIrs g.altEndIrs g.halfDist M_end (M₂ M) ≤
            b_upp * ((M_max M : ℝ) * (M₂ M : ℝ)) := by
          rw [genMultiIrsDoubleGain_def]
          have heq : b_upp * ((M_max M : ℝ) * (M₂ M : ℝ)) =
              (M_max M : ℝ) * (M₂ M : ℝ) * p.base.refGain ^ (3 / 2 : ℝ) /
                ((g.altRelayIrs * g.altEndIrs *
                  Real.sqrt (g.halfDist ^ 2 + (g.altRelayIrs - g.altEndIrs) ^ 2)) ^
                  (p.base.pathLossExp / 2 : ℝ)) := by dsimp only [b_upp]; ring
          rw [heq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_r (Nat.cast_nonneg _))
              (Real.rpow_nonneg p.base.refGain_pos.le _))
            (Real.rpow_nonneg (mul_nonneg (mul_nonneg g.altRelayIrs_pos.le g.altEndIrs_pos.le)
              (Real.sqrt_nonneg _)) _)
        have h2 : (M_end : ℝ) * p.base.refGain /
            (g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ) *
              (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) ≤
            c₁_upp * (M_max M : ℝ) := by
          rw [show (M_end : ℝ) * p.base.refGain /
              (g.altEndIrs ^ (p.base.pathLossExp / 2 : ℝ) *
                (g.halfDist ^ 2 + g.altEndIrs ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) =
              c₁_upp * (M_end : ℝ) from by dsimp only [c₁_upp]; ring]
          exact mul_le_mul_of_nonneg_left hM_r hc1_nn
        have h3 : (M₂ M : ℝ) * p.base.refGain /
            (g.altRelayIrs ^ (p.base.pathLossExp / 2 : ℝ) *
              (g.halfDist ^ 2 + g.altRelayIrs ^ 2) ^ (p.base.pathLossExp / 4 : ℝ)) =
            c₂_upp * (M₂ M : ℝ) := by dsimp only [c₂_upp]; ring
        refine hanti.trans ?_
        dsimp only
        rw [genMultiIrsHopUppGain_def]
        dsimp only [a_upp, hU_bnd] at *
        linarith
      rw [genMultiIrsCapacityUpp_def]
      dsimp only [gM]
      rw [GeneralRelayGeometry.withRelayDist_altRelayIrs,
        GeneralRelayGeometry.withRelayDist_altEndIrs,
        GeneralRelayGeometry.withRelayDist_relayDist,
        GeneralRelayGeometry.withRelayDist_destRelayDist]
      rcases le_or_gt g.halfDist (xR M) with hL | hL
      · have hgain := hhop_mono hL (M₁ M) (le_max_left _ _)
        have hpos := genMultiIrsHopUppGain_nonneg p
          g.altRelayIrs_pos g.altEndIrs_pos (hxR M).1 (M₁ M) (M₂ M)
        have hsq := pow_le_pow_left₀ hpos hgain 2
        have hmul := mul_le_mul (le_max_left (snrRatioS p) (snrRatioR p)) hsq
          (sq_nonneg _) hPmax.le
        exact (min_le_left _ _).trans (InformationTheory.halfLog2Rate_mono
          (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _))) hmul)
      · have hdest_pos : 0 < 2 * g.halfDist - xR M := sub_pos.mpr (hxR M).2
        have hgain := hhop_mono (d := 2 * g.halfDist - xR M)
          (by linarith) (M₃ M) (le_max_right _ _)
        have hpos := genMultiIrsHopUppGain_nonneg p
          g.altRelayIrs_pos g.altEndIrs_pos hdest_pos (M₃ M) (M₂ M)
        have hsq := pow_le_pow_left₀ hpos hgain 2
        have hmul := mul_le_mul (le_max_right (snrRatioS p) (snrRatioR p)) hsq
          (sq_nonneg _) hPmax.le
        exact (min_le_right _ _).trans (InformationTheory.halfLog2Rate_mono
          (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioR_pos p).le (sq_nonneg _))) hmul)
    exact div_le_div_of_nonneg_right (hupp_le.trans hcap_le) hlog.le

/-- **Footnote 2 (Fixed-placement generalization of Proposition 3)**: for arbitrary unequal
transmit powers `(P_S, P_R)`, intermediate relay position `x_R ∈ (0, 2L)`, and proportional
allocations `M₁ M / M → ρ`, `M₂ M / M → 1 - 2ρ`, `M₃ M / M → ρ` (`ρ ∈ (0, 1/2)`),
`C^(M) / log₂ M → 2`. -/
theorem genProposition4_multiIrs_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    Filter.Tendsto
      (fun M : ℕ ↦
        genMultiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) / Real.logb 2 M)
      Filter.atTop (nhds 2) := by
  have hlim := genMultiIrs_varying_scaling g p hρ.1 (sub_pos.mpr (by linarith [hρ.2])) hρ.1
    M₁ M₂ M₃ h₁ h₂ h₃ (fun _ ↦ g.relayDist)
    (fun _ ↦ ⟨g.relayDist_pos, g.relayDist_lt_two_halfDist⟩) s₁ s₂ s₃ angSR angRD
  refine hlim.congr (fun M ↦ ?_)
  have hg : g.withRelayDist g.relayDist g.relayDist_pos g.relayDist_lt_two_halfDist = g := by
    ext <;> simp
  rw [hg]

/-- **Footnote 2 (Rate-balanced multi-IRS scaling)**: choosing an intermediate rate-balancing
relay coordinate `x_R^*(M) ∈ (0, 2L)` at each `M` yields equal optimal `S → R` and `R → D` hop
rates and capacity scaling order `2`. -/
theorem genMultiIrs_balanced_scaling (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD) :
    ∃ xR : ℕ → ℝ, ∃ hxR : ∀ M, xR M ∈ Set.Ioo 0 (2 * g.halfDist),
      (∀ M,
        sSup ((fun q :
            Matrix (Fin (s₁ M).horiz × Fin (s₁ M).vert) (Fin (s₁ M).horiz × Fin (s₁ M).vert) ℂ ×
            Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ↦
          genMultiIrsRateSR (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
            (s₁ M) (s₂ M) (angSR M) q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
        sSup ((fun q :
            Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ×
            Matrix (Fin (s₃ M).horiz × Fin (s₃ M).vert) (Fin (s₃ M).horiz × Fin (s₃ M).vert) ℂ ↦
          genMultiIrsRateRD (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
            (s₂ M) (s₃ M) (angRD M) q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2})) ∧
      Filter.Tendsto
        (fun M : ℕ ↦
          genMultiIrsCapacity (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
            (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) / Real.logb 2 M)
        Filter.atTop (nhds 2) := by
  have hex : ∀ M, ∃ xR : ℝ, ∃ hx : xR ∈ Set.Ioo 0 (2 * g.halfDist),
      sSup ((fun q :
          Matrix (Fin (s₁ M).horiz × Fin (s₁ M).vert) (Fin (s₁ M).horiz × Fin (s₁ M).vert) ℂ ×
          Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ↦
        genMultiIrsRateSR (g.withRelayDist xR hx.1 hx.2) p
          (s₁ M) (s₂ M) (angSR M) q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
      sSup ((fun q :
          Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ×
          Matrix (Fin (s₃ M).horiz × Fin (s₃ M).vert) (Fin (s₃ M).horiz × Fin (s₃ M).vert) ℂ ↦
        genMultiIrsRateRD (g.withRelayDist xR hx.1 hx.2) p
          (s₂ M) (s₃ M) (angRD M) q.1 q.2) ''
        {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) :=
    fun M ↦ exists_relayDist_eq_multiIrs_rates g p (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M)
  choose xR hxR hbal using hex
  exact ⟨xR, hxR, hbal, genMultiIrs_varying_scaling g p hρ.1 (sub_pos.mpr (by linarith [hρ.2])) hρ.1
    M₁ M₂ M₃ h₁ h₂ h₃ xR hxR s₁ s₂ s₃ angSR angRD⟩

end GenMultiScaling

/-! ### 2. Generalized Asymptotic Dominance and Unequal-Power Concrete Benchmark -/

section GenDominanceAndBenchmark

/-- **Generalized Asymptotic Superiority Principle (Arbitrary Placements)**: under unequal
`(P_S, P_R)` and arbitrary relay trajectories `xR M ∈ (0, 2L)`, any scheme of logarithmic scaling
order `s < 2` is strictly outperformed by generalized multi-IRS relaying for all sufficiently large
`M`. -/
theorem eventually_lt_genMultiIrsCapacity_varying_of_tendsto_div_log2
    (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (xR : ℕ → ℝ) (hxR : ∀ M, xR M ∈ Set.Ioo 0 (2 * g.halfDist))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    {f : ℕ → ℝ} {s : ℝ} (hs : s < 2)
    (hf : Filter.Tendsto (fun M : ℕ ↦ f M / Real.logb 2 M) Filter.atTop (nhds s)) :
    ∀ᶠ M : ℕ in Filter.atTop,
      f M < genMultiIrsCapacity (g.withRelayDist (xR M) (hxR M).1 (hxR M).2) p
        (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) := by
  have hMlim := genMultiIrs_varying_scaling g p hρ.1 (sub_pos.mpr (by linarith [hρ.2])) hρ.1
    M₁ M₂ M₃ h₁ h₂ h₃ xR hxR s₁ s₂ s₃ angSR angRD
  filter_upwards [hf.eventually_lt hMlim hs, Filter.eventually_ge_atTop 2] with M hdiv hM2
  have hlog : 0 < Real.logb 2 (M : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by lia : 1 < M))
  exact (div_lt_div_iff_of_pos_right hlog).mp hdiv

/-- **Generalized Asymptotic Superiority Principle (Fixed Placement)**: fixed-`g` specialization of
`eventually_lt_genMultiIrsCapacity_varying_of_tendsto_div_log2`. -/
theorem eventually_lt_genMultiIrsCapacity_of_tendsto_div_log2
    (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    {f : ℕ → ℝ} {s : ℝ} (hs : s < 2)
    (hf : Filter.Tendsto (fun M : ℕ ↦ f M / Real.logb 2 M) Filter.atTop (nhds s)) :
    ∀ᶠ M : ℕ in Filter.atTop,
      f M < genMultiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
        (angSR M) (angRD M) := by
  have hg : g.withRelayDist g.relayDist g.relayDist_pos g.relayDist_lt_two_halfDist = g := by
    ext <;> simp
  simpa only [hg] using
    eventually_lt_genMultiIrsCapacity_varying_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ h₁ h₂ h₃
      (fun _ ↦ g.relayDist) (fun _ ↦ ⟨g.relayDist_pos, g.relayDist_lt_two_halfDist⟩)
      s₁ s₂ s₃ angSR angRD hs hf

/-- Asymptotic strict superiority of generalized multi-IRS deployment over single-IRS deployment
near `R` under arbitrary `(P_S, P_R)` and intermediate `x_R ∈ (0, 2L)`. -/
theorem eventually_genSingleIrsNearR_lt_genMultiIrsCapacity
    (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      genSingleIrsNearRCapacity g p (angSI M) (sI M) (angIR M) (angRI M) (angID M) <
        genMultiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) :=
  eventually_lt_genMultiIrsCapacity_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ h₁ h₂ h₃
    s₁ s₂ s₃ angSR angRD one_lt_two
    (genProposition1_singleIrsNearR_scaling g p sI angSI angIR angRI angID)

/-- Asymptotic strict superiority between rate-balancing intermediate relay placements: under
unequal `(P_S, P_R)`, rate-balanced multi-IRS relaying strictly outperforms rate-balanced
single-IRS deployment near `R` for all sufficiently large `M`. -/
theorem eventually_genSingleIrsNearR_balanced_lt_genMultiIrsCapacity_balanced
    (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angSI angIR angRI angID : ℕ → LinkAngles) :
    ∃ xR_single : ℕ → ℝ, ∃ hxS : ∀ M, xR_single M ∈ Set.Ioo 0 (2 * g.halfDist),
    ∃ xR_multi : ℕ → ℝ, ∃ hxM : ∀ M, xR_multi M ∈ Set.Ioo 0 (2 * g.halfDist),
      (∀ M,
        sSup (genSingleIrsNearRRateSR (g.withRelayDist (xR_single M) (hxS M).1 (hxS M).2) p
            (angSI M) (sI M) (angIR M) '' {Φ | InformationTheory.IsUnimodularDiag Φ}) =
          sSup (genSingleIrsNearRRateRD (g.withRelayDist (xR_single M) (hxS M).1 (hxS M).2) p
            (angRI M) (sI M) (angID M) '' {Φ | InformationTheory.IsUnimodularDiag Φ})) ∧
      (∀ M,
        sSup ((fun q :
            Matrix (Fin (s₁ M).horiz × Fin (s₁ M).vert) (Fin (s₁ M).horiz × Fin (s₁ M).vert) ℂ ×
            Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ↦
          genMultiIrsRateSR (g.withRelayDist (xR_multi M) (hxM M).1 (hxM M).2) p
            (s₁ M) (s₂ M) (angSR M) q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2}) =
        sSup ((fun q :
            Matrix (Fin (s₂ M).horiz × Fin (s₂ M).vert) (Fin (s₂ M).horiz × Fin (s₂ M).vert) ℂ ×
            Matrix (Fin (s₃ M).horiz × Fin (s₃ M).vert) (Fin (s₃ M).horiz × Fin (s₃ M).vert) ℂ ↦
          genMultiIrsRateRD (g.withRelayDist (xR_multi M) (hxM M).1 (hxM M).2) p
            (s₂ M) (s₃ M) (angRD M) q.1 q.2) ''
          {q | InformationTheory.IsUnimodularDiag q.1 ∧ InformationTheory.IsUnimodularDiag q.2})) ∧
      ∀ᶠ M : ℕ in Filter.atTop,
        genSingleIrsNearRCapacity (g.withRelayDist (xR_single M) (hxS M).1 (hxS M).2) p
            (angSI M) (sI M) (angIR M) (angRI M) (angID M) <
          genMultiIrsCapacity (g.withRelayDist (xR_multi M) (hxM M).1 (hxM M).2) p
            (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M) (angSR M) (angRD M) := by
  obtain ⟨xRS, hxS, hbalS, hlimS⟩ :=
    genSingleIrsNearR_balanced_scaling g p sI angSI angIR angRI angID
  obtain ⟨xRM, hxM, hbalM, _hlimM⟩ :=
    genMultiIrs_balanced_scaling g p hρ M₁ M₂ M₃ h₁ h₂ h₃ s₁ s₂ s₃ angSR angRD
  exact ⟨xRS, hxS, xRM, hxM, hbalS, hbalM,
    eventually_lt_genMultiIrsCapacity_varying_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ h₁ h₂ h₃
      xRM hxM s₁ s₂ s₃ angSR angRD one_lt_two hlimS⟩

/-- Asymptotic strict superiority of generalized multi-IRS deployment over single-IRS deployment
near `S` under arbitrary `(P_S, P_R)` and intermediate `x_R ∈ (0, 2L)`. -/
theorem eventually_genSingleIrsNearS_lt_genMultiIrsCapacity
    (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angSI angIR : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      genSingleIrsNearSCapacity g p (angSI M) (sI M) (angIR M) <
        genMultiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) :=
  eventually_lt_genMultiIrsCapacity_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ h₁ h₂ h₃
    s₁ s₂ s₃ angSR angRD zero_lt_two
    (genProposition2_singleIrsNearS_scaling g p sI angSI angIR)

/-- Asymptotic strict superiority of generalized multi-IRS deployment over single-IRS deployment
near `D` under arbitrary `(P_S, P_R)` and intermediate `x_R ∈ (0, 2L)`. -/
theorem eventually_genSingleIrsNearD_lt_genMultiIrsCapacity
    (g : GeneralRelayGeometry) (p : GeneralChannelParams)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (M₁ M₂ M₃ : ℕ → ℕ)
    (h₁ : Filter.Tendsto (fun M : ℕ ↦ (M₁ M : ℝ) / M) Filter.atTop (nhds ρ))
    (h₂ : Filter.Tendsto (fun M : ℕ ↦ (M₂ M : ℝ) / M) Filter.atTop (nhds (1 - 2 * ρ)))
    (h₃ : Filter.Tendsto (fun M : ℕ ↦ (M₃ M : ℝ) / M) Filter.atTop (nhds ρ))
    (s₁ : ∀ M, UpaPartition (M₁ M))
    (s₂ : ∀ M, UpaPartition (M₂ M))
    (s₃ : ∀ M, UpaPartition (M₃ M))
    (angSR : ℕ → MultiIrsLinkAnglesSR)
    (angRD : ℕ → MultiIrsLinkAnglesRD)
    (sI : ∀ M, UpaPartition M) (angRI angID : ℕ → LinkAngles) :
    ∀ᶠ M : ℕ in Filter.atTop,
      genSingleIrsNearDCapacity g p (angRI M) (sI M) (angID M) <
        genMultiIrsCapacity g p (M₁ M) (M₂ M) (M₃ M) (s₁ M) (s₂ M) (s₃ M)
          (angSR M) (angRD M) :=
  eventually_lt_genMultiIrsCapacity_of_tendsto_div_log2 g p hρ M₁ M₂ M₃ h₁ h₂ h₃
    s₁ s₂ s₃ angSR angRD zero_lt_two
    (genSingleIrsNearDCapacity_scaling g p sI angRI angID)

/-- **Concrete Footnote 2 Unequal-Power Asymmetric Benchmark**: with unequal transmit powers
`P_S = 9` W and `P_R = 1` W (`L = 500`, `H₁ = 5`, `H₂ = 4`, `β₀ = 10⁻³`, `α = 2`, `σ² = 10⁻¹²`),
intermediate rate-balancing relay placement `x_R = genDirectBalanceDist 500 9 1 2 = 750 ≠ 500`,
and `M = 2000` elements (`M₁ = M₃ = 500`, `M₂ = 1000`), we have `C^(D) = C^(S) < C^(R) < C^(M)`. -/
theorem footnote2_unequalPower_benchmark
    (sI : UpaPartition 2000) (s₁ : UpaPartition 500)
    (s₂ : UpaPartition 1000) (s₃ : UpaPartition 500)
    (angSI_S angIR_S angRI_D angID_D angSI angIR angRI angID : LinkAngles)
    (angSR : MultiIrsLinkAnglesSR) (angRD : MultiIrsLinkAnglesRD) :
    let p : GeneralChannelParams :=
      { base := { section5ChannelParams with txPower := 9, txPower_pos := by norm_num }
        txPowerR := 1
        txPowerR_pos := by norm_num }
    let xR : ℝ := genDirectBalanceDist section5Geometry.toGeneral.halfDist 9 1 2
    let hx : xR ∈ Set.Ioo 0 (2 * section5Geometry.toGeneral.halfDist) :=
      genDirectBalanceDist_mem_Ioo section5Geometry.toGeneral.halfDist_pos
        (by norm_num) (by norm_num)
    let g0 : GeneralRelayGeometry := section5Geometry.toGeneral.withRelayDist xR hx.1 hx.2
    xR = 750 ∧
      genSingleIrsNearSCapacity g0 p angSI_S sI angIR_S =
        genSingleIrsNearDCapacity g0 p angRI_D sI angID_D ∧
      genSingleIrsNearSCapacity g0 p angSI_S sI angIR_S <
        genSingleIrsNearRCapacity g0 p angSI sI angIR angRI angID ∧
      genSingleIrsNearRCapacity g0 p angSI sI angIR angRI angID <
        genMultiIrsCapacity g0 p 500 1000 500 s₁ s₂ s₃ angSR angRD := by
  intro p xR hx g0
  have hxR_eq : xR = 750 := by
    dsimp only [xR]
    rw [genDirectBalanceDist_def, RelayGeometry.toGeneral_halfDist,
      show section5Geometry.halfDist = 500 from rfl, ← Real.sqrt_eq_rpow,
      show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hhalf_g : g0.halfDist = 500 := by
    simp only [g0, GeneralRelayGeometry.withRelayDist_halfDist, RelayGeometry.toGeneral_halfDist]
    rfl
  have hrel_g : g0.relayDist = 750 := by
    dsimp only [g0]
    rw [GeneralRelayGeometry.withRelayDist_relayDist]
    exact hxR_eq
  have hdest_g : g0.destRelayDist = 250 := by
    dsimp only [g0]
    rw [GeneralRelayGeometry.withRelayDist_destRelayDist, RelayGeometry.toGeneral_halfDist]
    have h500 : section5Geometry.halfDist = 500 := rfl
    linarith [hxR_eq]
  have hh1_g : g0.altRelayIrs = 5 := by
    simp only [g0, GeneralRelayGeometry.withRelayDist_altRelayIrs,
      RelayGeometry.toGeneral_altRelayIrs]
    rfl
  have hh2_g : g0.altEndIrs = 4 := by
    simp only [g0, GeneralRelayGeometry.withRelayDist_altEndIrs, RelayGeometry.toGeneral_altEndIrs]
    rfl
  have hp_S : p.txPowerS = 9 := GeneralChannelParams.txPowerS_def p
  have hp_R : p.txPowerR = 1 := rfl
  have hp_b0 : p.base.refGain = 1e-3 := rfl
  have hp_a : p.base.pathLossExp = 2 := rfl
  have hbal : g0.relayDist =
      genDirectBalanceDist g0.halfDist p.txPowerS p.txPowerR p.base.pathLossExp := by
    rw [hrel_g, hhalf_g, hp_S, hp_R, hp_a]
    have hxR' : genDirectBalanceDist section5Geometry.toGeneral.halfDist 9 1 2 = 750 := hxR_eq
    rw [RelayGeometry.toGeneral_halfDist, show section5Geometry.halfDist = 500 from rfl] at hxR'
    exact hxR'.symm
  obtain ⟨hSD, hSR⟩ := genSingleIrs_directBalanced_eq_and_lt_nearR g0 p hbal
    angSI_S angIR_S angRI_D angID_D angSI angIR angRI angID (by decide) sI
  refine ⟨hxR_eq, hSD, hSR, ?_⟩
  refine lt_of_lt_of_le ?_
    (genLemma1_multiIrs_capacity_ge_low g0 p 500 1000 500 s₁ s₂ s₃ angSR angRD)
  rw [genSingleIrsNearRCapacity_eq, genMultiIrsCapacityLow_def]
  rw [hrel_g, hdest_g, hh1_g, hh2_g]
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  set s : ℝ := Real.sqrt (1e-3 : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 1e-3 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 1 / 25 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrpow_half : (1e-3 : ℝ) ^ (1 / 2 : ℝ) = s := Real.sqrt_eq_rpow (1e-3 : ℝ) |>.symm
  have hrpow_three_halves : (1e-3 : ℝ) ^ (3 / 2 : ℝ) = 1e-3 * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, hrpow_half]
  have hsnr_rel : snrRatioS p = 9 * snrRatioR p := by
    rw [snrRatioS_def, snrRatioR_def, snrRatio_def]
    change (9 : ℝ) / section5ChannelParams.noisePower =
      9 * ((1 : ℝ) / section5ChannelParams.noisePower)
    ring
  have h_single_denom : 750 < Real.sqrt (5 ^ 2 + 750 ^ 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h_single_rpow : ((5 : ℝ) ^ 2 + (750 : ℝ) ^ 2) ^ ((2 : ℝ) / 4) =
      Real.sqrt (5 ^ 2 + 750 ^ 2) := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have h_single_upp :
      genSingleHopGain p 5 750 2000 < s * (53 / 2250) := by
    rw [genSingleHopGain_def, hp_b0, hp_a, hrpow_half, h_single_rpow]
    simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hterm2 : (2000 : ℝ) * 1e-3 / (5 * Real.sqrt (5 ^ 2 + 750 ^ 2)) < s * (1 / 45) := by
      rw [← hs_sq, show (2000 : ℝ) * s ^ 2 = s * (2000 * s) by ring]
      have hlt1 : 2000 * s / (5 * Real.sqrt (5 ^ 2 + 750 ^ 2)) < 1 / 45 := by
        rw [div_lt_div_iff₀ (mul_pos (by norm_num) (by linarith)) (by norm_num)]
        nlinarith
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left hlt1 hs_pos
    linarith
  have h_single_nn : 0 ≤ genSingleHopGain p 5 750 2000 := by
    rw [genSingleHopGain_def, hp_b0, hp_a]
    have hsq : 0 ≤ (5 : ℝ) ^ 2 + 750 ^ 2 := by positivity
    positivity [Real.rpow_nonneg hsq]
  have h_inter750_lt : Real.sqrt (750 ^ 2 + (5 - 4) ^ 2) < 751 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h_inter750_pos : 0 < Real.sqrt (750 ^ 2 + (5 - 4) ^ 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have h_inter250_lt : Real.sqrt (250 ^ 2 + (5 - 4) ^ 2) < 251 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h_inter250_pos : 0 < Real.sqrt (250 ^ 2 + (5 - 4) ^ 2) :=
    Real.sqrt_pos.mpr (by norm_num)
  have h_low750 : s * (53 / 2250) < genMultiIrsHopLowGain p 5 4 750 500 1000 := by
    rw [genMultiIrsHopLowGain_def, genMultiIrsDoubleGain_def, hp_b0, hp_a,
      hrpow_half, hrpow_three_halves]
    simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hterm : s * (25 / 751) <
        (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (750 ^ 2 + (5 - 4) ^ 2)) := by
      rw [show (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (750 ^ 2 + (5 - 4) ^ 2)) =
        s * (25 / Real.sqrt (750 ^ 2 + (5 - 4) ^ 2)) by ring]
      exact mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_left (by norm_num) h_inter750_pos h_inter750_lt) hs_pos
    have hgap : s * (53 / 2250) < s * (25 / 751) - s / 750 := by
      rw [show s * (25 / 751) - s / 750 = s * (25 / 751 - 1 / 750) by ring]
      exact mul_lt_mul_of_pos_left (by norm_num) hs_pos
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h_low250 : 3 * (s * (53 / 2250)) < genMultiIrsHopLowGain p 5 4 250 500 1000 := by
    rw [genMultiIrsHopLowGain_def, genMultiIrsDoubleGain_def, hp_b0, hp_a,
      hrpow_half, hrpow_three_halves]
    simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hterm : s * (25 / 251) <
        (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (250 ^ 2 + (5 - 4) ^ 2)) := by
      rw [show (500 : ℝ) * 1000 * (1e-3 * s) / (5 * 4 * Real.sqrt (250 ^ 2 + (5 - 4) ^ 2)) =
        s * (25 / Real.sqrt (250 ^ 2 + (5 - 4) ^ 2)) by ring]
      exact mul_lt_mul_of_pos_left
        (div_lt_div_of_pos_left (by norm_num) h_inter250_pos h_inter250_lt) hs_pos
    have hgap : 3 * (s * (53 / 2250)) < s * (25 / 251) - s / 250 := by
      rw [show 3 * (s * (53 / 2250)) = s * (53 / 750) by ring,
        show s * (25 / 251) - s / 250 = s * (25 / 251 - 1 / 250) by ring]
      exact mul_lt_mul_of_pos_left (by norm_num) hs_pos
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine lt_min ?_ ?_
  · refine InformationTheory.halfLog2Rate_strictMono
      (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _))) ?_
    have hgain_lt : genSingleHopGain p 5 750 2000 < genMultiIrsHopLowGain p 5 4 750 500 1000 :=
      h_single_upp.trans h_low750
    exact mul_lt_mul_of_pos_left
      (sq_lt_sq' (by linarith [genMultiIrsHopLowGain_nonneg p 5 4 750 500 1000]) hgain_lt)
      (snrRatioS_pos p)
  · refine InformationTheory.halfLog2Rate_strictMono
      (lt_of_lt_of_le (by norm_num) (mul_nonneg (snrRatioS_pos p).le (sq_nonneg _))) ?_
    rw [hsnr_rel, show 9 * snrRatioR p * genSingleHopGain p 5 750 2000 ^ 2 =
        snrRatioR p * (3 * genSingleHopGain p 5 750 2000) ^ 2 by ring]
    have hgain_lt : 3 * genSingleHopGain p 5 750 2000 < genMultiIrsHopLowGain p 5 4 250 500 1000 :=
      (by linarith : 3 * genSingleHopGain p 5 750 2000 < 3 * (s * (53 / 2250))).trans h_low250
    exact mul_lt_mul_of_pos_left
      (sq_lt_sq' (by linarith [genMultiIrsHopLowGain_nonneg p 5 4 250 500 1000]) hgain_lt)
      (snrRatioR_pos p)

end GenDominanceAndBenchmark

end Papers.arxiv_2105_08495

end
