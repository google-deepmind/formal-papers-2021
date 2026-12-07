/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01368.Divergence
public import Papers.arxiv_2108_01368.Robustness

/-!
# Repaired Original-Measure Distributional Robustness Theorem 3.3

This module derives sharp, sound formulations of Theorem 3.3 (`\label{thm: main}`, Section 3,
`main.tex:631-650`) directly on the original distributions `μ` and `ν` from
`deltaAlphaWassersteinInf δ α μ ν ≤ ε`, repairing two errors in the literal preprint statement
(documented in `README.md#formalization-notes` and refuted in `Counterexamples.lean`):

* Replacing `Cov_{σ, δ}(ν)` (which can be trivial when `α ≥ 1 - δ`) by the inlier-calibrated
  covering number `Cov_{σ, (1 - α) * δ'}(ν)`.
* Replacing the `δ + exp(-m / 16)` failure bound under `Cov_{σ, δ}(μ)` by `δ + δ' + exp(-m / 16)`
  (and `2 * δ + exp(-m / 16)` when `δ' = δ ≤ 1 / 3`).

Main declarations:
* `main_theorem_repaired`: full `(δ, δ', α)` statement directly from `(δ, α)-W_∞(μ, ν) ≤ ε`.
* `main_theorem_repaired_delta_le_third`: symmetric `δ' = δ ≤ 1 / 3` specialization yielding
  `Pr[‖x^* - x̂‖ ≥ c_rep * (ε + σ)] ≤ 2 * δ + exp(-m / 16)`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2108_01368

private lemma exists_inlier_decomp_of_mu_cover {E : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {δ δ' α ε₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 ≤ δ') (hδδ' : δ + δ' < 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε₀ : 0 ≤ ε₀)
    (μ ν μ' μ'' ν' ν'' : Measure E)
    [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [IsProbabilityMeasure ν'] [IsProbabilityMeasure ν'']
    (hμ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
    (hν : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (hW : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal ε₀)
    {r : ℝ} {k : ℕ} (hcov : approxCoveringNumber r δ' μ ≤ k) :
    ∃ (δHat αHat : ℝ) (μ'₀ μ''₀ ν'₀ ν''₀ : Measure E),
      IsProbabilityMeasure μ'₀ ∧ IsProbabilityMeasure μ''₀ ∧
      IsProbabilityMeasure ν'₀ ∧ IsProbabilityMeasure ν''₀ ∧
      0 ≤ δHat ∧ δHat ≤ δ + δ' ∧ 0 ≤ αHat ∧ αHat < 1 ∧
      Real.log (1 / (1 - αHat)) ≤ Real.log (1 / (1 - α)) + Real.log ((1 - δ) / (1 - δ - δ')) ∧
      μ = ENNReal.ofReal (1 - δHat) • μ'₀ + ENNReal.ofReal δHat • μ''₀ ∧
      ν = ENNReal.ofReal (1 - αHat) • ν'₀ + ENNReal.ofReal αHat • ν''₀ ∧
      TauCeti.wassersteinEDist ⊤ μ'₀ ν'₀ ≤ ENNReal.ofReal ε₀ ∧
      approxCoveringNumber r 0 μ'₀ ≤ k := by
  classical
  obtain ⟨m₀, hm₀k, xTilde, hxTilde⟩ := exists_centers_of_approxCoveringNumber_le hcov
  let U : Set E := ⋃ i : Fin m₀, Metric.closedBall (xTilde i) r
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hμU_ge : 1 - δ' ≤ μ.real U := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hxTilde
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hμ_real : μ.real U = (1 - δ) * μ'.real U + δ * μ''.real U := by
    rw [Measure.real, hμ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1), ENNReal.toReal_ofReal hδ0]
    rfl
  let p : ℝ := μ'.real U
  have hp_le1 : p ≤ 1 := measureReal_le_one
  have hp_ge : (1 - δ - δ') / (1 - δ) ≤ p := by
    have h1δ_pos : 0 < 1 - δ := by linarith
    have hμ''_le1 : μ''.real U ≤ 1 := measureReal_le_one
    have hmul : 1 - δ - δ' ≤ (1 - δ) * p := by nlinarith
    exact (div_le_iff₀ h1δ_pos).mpr (by linarith)
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hp_ge
  have hp_ofReal : ENNReal.ofReal p = μ' U := by
    rw [show p = μ'.real U from rfl, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let μ'₀ : Measure E := (ENNReal.ofReal p)⁻¹ • μ'.restrict U
  have hμ'₀_prob : IsProbabilityMeasure μ'₀ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hp_ofReal,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]⟩
  have hcov_μ'₀ : approxCoveringNumber r 0 μ'₀ ≤ k := by
    refine (approxCoveringNumber_le_of_exists xTilde ?_).trans (Nat.cast_le.mpr hm₀k)
    rw [sub_zero, ENNReal.ofReal_one, smul_apply, smul_eq_mul,
      Measure.restrict_apply hU, Set.inter_self, ← hp_ofReal,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]
  obtain ⟨Γ_coup, hΓ_prob, hΓ_coup, hΓ_ae⟩ :=
    exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le hε₀ hW
  let EU : Set (E × E) := U ×ˢ Set.univ
  have hEU : MeasurableSet EU := hU.prod MeasurableSet.univ
  have hΓ_EU : Γ_coup EU = ENNReal.ofReal p := by
    have hpre : EU = Prod.fst ⁻¹' U := by ext ⟨u, v⟩; simp [EU]
    rw [hpre, ← Measure.fst_apply hU, hΓ_coup.fst_eq, hp_ofReal]
  let Γ_0 : Measure (E × E) := (ENNReal.ofReal p)⁻¹ • Γ_coup.restrict EU
  have hΓ_0_prob : IsProbabilityMeasure Γ_0 := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hΓ_EU,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]⟩
  let ν'₀ : Measure E := Γ_0.snd
  have hν'₀_prob : IsProbabilityMeasure ν'₀ := by
    dsimp only [ν'₀, Measure.snd]
    infer_instance
  have hΓ_0_fst : Γ_0.fst = μ'₀ := by
    ext s hs
    rw [Measure.fst_apply hs, smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_fst hs)]
    have hinter : (Prod.fst ⁻¹' s) ∩ EU = Prod.fst ⁻¹' (s ∩ U) := by
      ext ⟨u, v⟩; simp [EU]
    rw [hinter, ← Measure.fst_apply (hs.inter hU), hΓ_coup.fst_eq,
      smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hW₀ : TauCeti.wassersteinEDist ⊤ μ'₀ ν'₀ ≤ ENNReal.ofReal ε₀ := by
    refine (TauCeti.wassersteinEDist_le (⟨hΓ_0_fst, rfl⟩ : TauCeti.IsCoupling Γ_0 μ'₀ ν'₀) ⊤).trans
      ?_
    refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal ε₀)
      continuous_edist.measurable.aestronglyMeasurable ?_).trans (by simp)
    have hΓ_0_ac : Γ_0 ≪ Γ_coup := (Measure.restrict_le_self.absolutelyContinuous).smul_left _
    filter_upwards [hΓ_0_ac.ae_le hΓ_ae] with z hz
    rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal hz
  let δHat : ℝ := 1 - (1 - δ) * p
  have hδHat0 : 0 ≤ δHat := by nlinarith
  have hδHat_le : δHat ≤ δ + δ' := by
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    have hmul : 1 - δ - δ' ≤ (1 - δ) * p := by
      have h1 := (div_le_iff₀ (by linarith : 0 < 1 - δ)).mp hp_ge
      linarith
    linarith
  have hp_smul_μ' : ENNReal.ofReal p • μ'₀ = μ'.restrict U := by
    dsimp only [μ'₀]
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hp_smul_Γ_0 : ENNReal.ofReal p • Γ_0 = Γ_coup.restrict EU := by
    dsimp only [Γ_0]
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  let R_μ : Measure E := ENNReal.ofReal (1 - δ) • μ'.restrict Uᶜ + ENNReal.ofReal δ • μ''
  have hR_μ_univ : R_μ Set.univ = ENNReal.ofReal δHat := by
    have hU_compl : μ' Uᶜ = ENNReal.ofReal (1 - p) := by
      have h1 : μ' Uᶜ + μ' U = 1 := by
        rw [add_comm, measure_add_measure_compl hU, measure_univ]
      rw [← hp_ofReal] at h1
      rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1,
        ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
    simp only [R_μ, add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      hU_compl, measure_univ, mul_one, ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hδ1) (sub_nonneg.mpr hp_le1)) hδ0]
    congr 1; ring
  have hμ_eq_R : μ = ENNReal.ofReal (1 - δHat) • μ'₀ + R_μ := by
    have h_split : μ' = ENNReal.ofReal p • μ'₀ + μ'.restrict Uᶜ := by
      rw [hp_smul_μ', Measure.restrict_add_restrict_compl hU]
    have h1δ_eq : 1 - δHat = (1 - δ) * p := by dsimp only [δHat]; ring
    rw [hμ, h_split, smul_add, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), ← h1δ_eq,
      add_assoc]
  have hμ''₀_exists : ∃ μ''₀ : Measure E, IsProbabilityMeasure μ''₀ ∧
      ENNReal.ofReal δHat • μ''₀ = R_μ := by
    by_cases h0 : δHat = 0
    · refine ⟨μ'₀, hμ'₀_prob, ?_⟩
      have hR0 : R_μ = 0 := Measure.measure_univ_eq_zero.mp
        (by rw [hR_μ_univ, h0, ENNReal.ofReal_zero])
      rw [h0, ENNReal.ofReal_zero, zero_smul, hR0]
    · have hδHat_pos : 0 < δHat := lt_of_le_of_ne hδHat0 (Ne.symm h0)
      refine ⟨(ENNReal.ofReal δHat)⁻¹ • R_μ, ⟨?_⟩, ?_⟩
      · rw [smul_apply, smul_eq_mul, hR_μ_univ,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδHat_pos).ne' ENNReal.ofReal_ne_top]
      · rw [smul_smul,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hδHat_pos).ne' ENNReal.ofReal_ne_top,
          one_smul]
  obtain ⟨μ''₀, hμ''₀_prob, hμ''₀_eq⟩ := hμ''₀_exists
  let αHat : ℝ := 1 - (1 - α) * p
  have hαHat0 : 0 ≤ αHat := by nlinarith
  have hαHat1 : αHat < 1 := by
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    nlinarith [mul_pos h1α_pos hp_pos]
  let R_ν : Measure E :=
    ENNReal.ofReal (1 - α) • (Γ_coup.restrict EUᶜ).snd + ENNReal.ofReal α • ν''
  have hΓ_EU_compl : Γ_coup EUᶜ = ENNReal.ofReal (1 - p) := by
    have h1 : Γ_coup EUᶜ + Γ_coup EU = 1 := by
      rw [add_comm, measure_add_measure_compl hEU, measure_univ]
    rw [hΓ_EU] at h1
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1,
      ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
  have hR_ν_univ : R_ν Set.univ = ENNReal.ofReal αHat := by
    have h_snd_univ : (Γ_coup.restrict EUᶜ).snd Set.univ = ENNReal.ofReal (1 - p) := by
      rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
        hΓ_EU_compl]
    simp only [R_ν, add_apply, smul_apply, smul_eq_mul, h_snd_univ, measure_univ,
      mul_one, ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1.le),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα1.le) (sub_nonneg.mpr hp_le1)) hα0]
    congr 1; ring
  have hν_eq_R : ν = ENNReal.ofReal (1 - αHat) • ν'₀ + R_ν := by
    have h_split : ν' = ENNReal.ofReal p • ν'₀ + (Γ_coup.restrict EUᶜ).snd := by
      have hΓ_sp : Γ_coup = ENNReal.ofReal p • Γ_0 + Γ_coup.restrict EUᶜ := by
        rw [hp_smul_Γ_0, Measure.restrict_add_restrict_compl hEU]
      calc
        ν' = Γ_coup.snd := hΓ_coup.snd_eq.symm
        _ = (ENNReal.ofReal p • Γ_0 + Γ_coup.restrict EUᶜ).snd := by rw [← hΓ_sp]
        _ = ENNReal.ofReal p • ν'₀ + (Γ_coup.restrict EUᶜ).snd := by
            dsimp only [ν'₀, Measure.snd]
            rw [Measure.map_add _ _ measurable_snd,
              Measure.map_smul _ measurable_snd.aemeasurable]
    have h1α_eq : 1 - αHat = (1 - α) * p := by dsimp only [αHat]; ring
    rw [hν, h_split, smul_add, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1.le), ← h1α_eq,
      add_assoc]
  have hν''₀_exists : ∃ ν''₀ : Measure E, IsProbabilityMeasure ν''₀ ∧
      ENNReal.ofReal αHat • ν''₀ = R_ν := by
    by_cases h0 : αHat = 0
    · refine ⟨ν'₀, hν'₀_prob, ?_⟩
      have hR0 : R_ν = 0 := Measure.measure_univ_eq_zero.mp
        (by rw [hR_ν_univ, h0, ENNReal.ofReal_zero])
      rw [h0, ENNReal.ofReal_zero, zero_smul, hR0]
    · have hαHat_pos : 0 < αHat := lt_of_le_of_ne hαHat0 (Ne.symm h0)
      refine ⟨(ENNReal.ofReal αHat)⁻¹ • R_ν, ⟨?_⟩, ?_⟩
      · rw [smul_apply, smul_eq_mul, hR_ν_univ,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hαHat_pos).ne' ENNReal.ofReal_ne_top]
      · rw [smul_smul,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hαHat_pos).ne' ENNReal.ofReal_ne_top,
          one_smul]
  obtain ⟨ν''₀, hν''₀_prob, hν''₀_eq⟩ := hν''₀_exists
  have hlog_bound : Real.log (1 / (1 - αHat)) ≤
      Real.log (1 / (1 - α)) + Real.log ((1 - δ) / (1 - δ - δ')) := by
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1δδ'_pos : 0 < 1 - δ - δ' := by linarith
    have h1αHat_eq : 1 - αHat = (1 - α) * p := by dsimp only [αHat]; ring
    have h_ratio : 1 / (1 - αHat) ≤ (1 / (1 - α)) * ((1 - δ) / (1 - δ - δ')) := by
      have hinv_p : p⁻¹ ≤ (1 - δ) / (1 - δ - δ') := by
        rw [inv_le_iff_one_le_mul₀ hp_pos, div_mul_eq_mul_div, le_div_iff₀ h1δδ'_pos, one_mul]
        have h1 := (div_le_iff₀ h1δ_pos).mp hp_ge
        linarith
      calc
        1 / (1 - αHat) = 1 / ((1 - α) * p) := by rw [h1αHat_eq]
        _ = (1 / (1 - α)) * p⁻¹ := by field_simp [h1α_pos.ne', hp_pos.ne']
        _ ≤ (1 / (1 - α)) * ((1 - δ) / (1 - δ - δ')) :=
            mul_le_mul_of_nonneg_left hinv_p (by positivity)
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h_ratio
  exact ⟨δHat, αHat, μ'₀, μ''₀, ν'₀, ν''₀, hμ'₀_prob, hμ''₀_prob, hν'₀_prob, hν''₀_prob,
    hδHat0, hδHat_le, hαHat0, hαHat1, hlog_bound, hμ''₀_eq ▸ hμ_eq_R, hν''₀_eq ▸ hν_eq_R,
    hW₀, hcov_μ'₀⟩

private lemma exists_inlier_decomp_of_nu_cover {E : Type*} [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {δ δ' α ε₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 ≤ δ') (hδδ' : δ + δ' < 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε₀ : 0 ≤ ε₀)
    (μ ν μ' μ'' ν' ν'' : Measure E)
    [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [IsProbabilityMeasure ν'] [IsProbabilityMeasure ν'']
    (hμ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
    (hν : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (hW : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal ε₀)
    {r : ℝ} {k : ℕ} (hcov : approxCoveringNumber r ((1 - α) * δ') ν ≤ k) :
    ∃ (δHat αHat : ℝ) (μ'₀ μ''₀ ν'₀ ν''₀ : Measure E),
      IsProbabilityMeasure μ'₀ ∧ IsProbabilityMeasure μ''₀ ∧
      IsProbabilityMeasure ν'₀ ∧ IsProbabilityMeasure ν''₀ ∧
      0 ≤ δHat ∧ δHat ≤ δ + δ' ∧ 0 ≤ αHat ∧ αHat < 1 ∧
      Real.log (1 / (1 - αHat)) ≤ Real.log (1 / (1 - α)) + Real.log ((1 - δ) / (1 - δ - δ')) ∧
      μ = ENNReal.ofReal (1 - δHat) • μ'₀ + ENNReal.ofReal δHat • μ''₀ ∧
      ν = ENNReal.ofReal (1 - αHat) • ν'₀ + ENNReal.ofReal αHat • ν''₀ ∧
      TauCeti.wassersteinEDist ⊤ μ'₀ ν'₀ ≤ ENNReal.ofReal ε₀ ∧
      approxCoveringNumber r 0 ν'₀ ≤ k := by
  classical
  obtain ⟨m₀, hm₀k, xTilde, hxTilde⟩ := exists_centers_of_approxCoveringNumber_le hcov
  let U : Set E := ⋃ i : Fin m₀, Metric.closedBall (xTilde i) r
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hνU_ge : 1 - (1 - α) * δ' ≤ ν.real U := by
    have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hxTilde
    have hnn : 0 ≤ 1 - (1 - α) * δ' := by nlinarith
    rwa [ENNReal.toReal_ofReal hnn] at h1
  have hν_real : ν.real U = (1 - α) * ν'.real U + α * ν''.real U := by
    rw [Measure.real, hν, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h1α_pos.le, ENNReal.toReal_ofReal hα0]
    rfl
  let p : ℝ := ν'.real U
  have hp_le1 : p ≤ 1 := measureReal_le_one
  have hp_ge_δ' : 1 - δ' ≤ p := by
    have hν''_le1 : ν''.real U ≤ 1 := measureReal_le_one
    have hmul : (1 - α) * (1 - δ') ≤ (1 - α) * p := by nlinarith
    exact le_of_mul_le_mul_left hmul h1α_pos
  have hp_ge : (1 - δ - δ') / (1 - δ) ≤ p := by
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h_diff : (1 - δ - δ') / (1 - δ) ≤ 1 - δ' := by
      rw [div_le_iff₀ h1δ_pos]
      nlinarith
    exact h_diff.trans hp_ge_δ'
  have hp_pos : 0 < p := lt_of_lt_of_le (by linarith) hp_ge_δ'
  have hp_ofReal : ENNReal.ofReal p = ν' U := by
    rw [show p = ν'.real U from rfl, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let ν'₀ : Measure E := (ENNReal.ofReal p)⁻¹ • ν'.restrict U
  have hν'₀_prob : IsProbabilityMeasure ν'₀ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hp_ofReal,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]⟩
  have hcov_ν'₀ : approxCoveringNumber r 0 ν'₀ ≤ k := by
    refine (approxCoveringNumber_le_of_exists xTilde ?_).trans (Nat.cast_le.mpr hm₀k)
    rw [sub_zero, ENNReal.ofReal_one, smul_apply, smul_eq_mul,
      Measure.restrict_apply hU, Set.inter_self, ← hp_ofReal,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]
  obtain ⟨Γ_coup, hΓ_prob, hΓ_coup, hΓ_ae⟩ :=
    exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le hε₀ hW
  let EU : Set (E × E) := Set.univ ×ˢ U
  have hEU : MeasurableSet EU := MeasurableSet.univ.prod hU
  have hΓ_EU : Γ_coup EU = ENNReal.ofReal p := by
    have hpre : EU = Prod.snd ⁻¹' U := by ext ⟨u, v⟩; simp [EU]
    rw [hpre, ← Measure.snd_apply hU, hΓ_coup.snd_eq, hp_ofReal]
  let Γ_0 : Measure (E × E) := (ENNReal.ofReal p)⁻¹ • Γ_coup.restrict EU
  have hΓ_0_prob : IsProbabilityMeasure Γ_0 := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hΓ_EU,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top]⟩
  let μ'₀ : Measure E := Γ_0.fst
  have hμ'₀_prob : IsProbabilityMeasure μ'₀ := by
    dsimp only [μ'₀, Measure.fst]
    infer_instance
  have hΓ_0_snd : Γ_0.snd = ν'₀ := by
    ext s hs
    rw [Measure.snd_apply hs, smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_snd hs)]
    have hinter : (Prod.snd ⁻¹' s) ∩ EU = Prod.snd ⁻¹' (s ∩ U) := by
      ext ⟨u, v⟩; simp [EU]
    rw [hinter, ← Measure.snd_apply (hs.inter hU), hΓ_coup.snd_eq,
      smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hW₀ : TauCeti.wassersteinEDist ⊤ μ'₀ ν'₀ ≤ ENNReal.ofReal ε₀ := by
    refine (TauCeti.wassersteinEDist_le (⟨rfl, hΓ_0_snd⟩ : TauCeti.IsCoupling Γ_0 μ'₀ ν'₀) ⊤).trans
      ?_
    refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal ε₀)
      continuous_edist.measurable.aestronglyMeasurable ?_).trans (by simp)
    have hΓ_0_ac : Γ_0 ≪ Γ_coup := (Measure.restrict_le_self.absolutelyContinuous).smul_left _
    filter_upwards [hΓ_0_ac.ae_le hΓ_ae] with z hz
    rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal hz
  let δHat : ℝ := 1 - (1 - δ) * p
  have hδHat0 : 0 ≤ δHat := by nlinarith
  have hδHat_le : δHat ≤ δ + δ' := by
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    nlinarith
  have hp_smul_ν' : ENNReal.ofReal p • ν'₀ = ν'.restrict U := by
    dsimp only [ν'₀]
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hp_smul_Γ_0 : ENNReal.ofReal p • Γ_0 = Γ_coup.restrict EU := by
    dsimp only [Γ_0]
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hΓ_EU_compl : Γ_coup EUᶜ = ENNReal.ofReal (1 - p) := by
    have h1 : Γ_coup EUᶜ + Γ_coup EU = 1 := by
      rw [add_comm, measure_add_measure_compl hEU, measure_univ]
    rw [hΓ_EU] at h1
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1,
      ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
  let R_μ : Measure E := ENNReal.ofReal (1 - δ) • (Γ_coup.restrict EUᶜ).fst + ENNReal.ofReal δ • μ''
  have hR_μ_univ : R_μ Set.univ = ENNReal.ofReal δHat := by
    have h_fst_univ : (Γ_coup.restrict EUᶜ).fst Set.univ = ENNReal.ofReal (1 - p) := by
      rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
        hΓ_EU_compl]
    simp only [R_μ, add_apply, smul_apply, smul_eq_mul, h_fst_univ, measure_univ,
      mul_one, ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hδ1) (sub_nonneg.mpr hp_le1)) hδ0]
    congr 1; ring
  have hμ_eq_R : μ = ENNReal.ofReal (1 - δHat) • μ'₀ + R_μ := by
    have h_split : μ' = ENNReal.ofReal p • μ'₀ + (Γ_coup.restrict EUᶜ).fst := by
      have hΓ_sp : Γ_coup = ENNReal.ofReal p • Γ_0 + Γ_coup.restrict EUᶜ := by
        rw [hp_smul_Γ_0, Measure.restrict_add_restrict_compl hEU]
      calc
        μ' = Γ_coup.fst := hΓ_coup.fst_eq.symm
        _ = (ENNReal.ofReal p • Γ_0 + Γ_coup.restrict EUᶜ).fst := by rw [← hΓ_sp]
        _ = ENNReal.ofReal p • μ'₀ + (Γ_coup.restrict EUᶜ).fst := by
            dsimp only [μ'₀, Measure.fst]
            rw [Measure.map_add _ _ measurable_fst,
              Measure.map_smul _ measurable_fst.aemeasurable]
    have h1δ_eq : 1 - δHat = (1 - δ) * p := by dsimp only [δHat]; ring
    rw [hμ, h_split, smul_add, smul_smul, ← ENNReal.ofReal_mul (sub_nonneg.mpr hδ1), ← h1δ_eq,
      add_assoc]
  have hμ''₀_exists : ∃ μ''₀ : Measure E, IsProbabilityMeasure μ''₀ ∧
      ENNReal.ofReal δHat • μ''₀ = R_μ := by
    by_cases h0 : δHat = 0
    · refine ⟨μ'₀, hμ'₀_prob, ?_⟩
      have hR0 : R_μ = 0 := Measure.measure_univ_eq_zero.mp
        (by rw [hR_μ_univ, h0, ENNReal.ofReal_zero])
      rw [h0, ENNReal.ofReal_zero, zero_smul, hR0]
    · have hδHat_pos : 0 < δHat := lt_of_le_of_ne hδHat0 (Ne.symm h0)
      refine ⟨(ENNReal.ofReal δHat)⁻¹ • R_μ, ⟨?_⟩, ?_⟩
      · rw [smul_apply, smul_eq_mul, hR_μ_univ,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hδHat_pos).ne' ENNReal.ofReal_ne_top]
      · rw [smul_smul,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hδHat_pos).ne' ENNReal.ofReal_ne_top,
          one_smul]
  obtain ⟨μ''₀, hμ''₀_prob, hμ''₀_eq⟩ := hμ''₀_exists
  let αHat : ℝ := 1 - (1 - α) * p
  have hαHat0 : 0 ≤ αHat := by nlinarith
  have hαHat1 : αHat < 1 := by nlinarith [mul_pos h1α_pos hp_pos]
  let R_ν : Measure E := ENNReal.ofReal (1 - α) • ν'.restrict Uᶜ + ENNReal.ofReal α • ν''
  have hR_ν_univ : R_ν Set.univ = ENNReal.ofReal αHat := by
    have hU_compl : ν' Uᶜ = ENNReal.ofReal (1 - p) := by
      have h1 : ν' Uᶜ + ν' U = 1 := by
        rw [add_comm, measure_add_measure_compl hU, measure_univ]
      rw [← hp_ofReal] at h1
      rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h1,
        ENNReal.ofReal_sub 1 hp_pos.le, ENNReal.ofReal_one]
    simp only [R_ν, add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      hU_compl, measure_univ, mul_one, ← ENNReal.ofReal_mul h1α_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg h1α_pos.le (sub_nonneg.mpr hp_le1)) hα0]
    congr 1; ring
  have hν_eq_R : ν = ENNReal.ofReal (1 - αHat) • ν'₀ + R_ν := by
    have h_split : ν' = ENNReal.ofReal p • ν'₀ + ν'.restrict Uᶜ := by
      rw [hp_smul_ν', Measure.restrict_add_restrict_compl hU]
    have h1α_eq : 1 - αHat = (1 - α) * p := by dsimp only [αHat]; ring
    rw [hν, h_split, smul_add, smul_smul, ← ENNReal.ofReal_mul h1α_pos.le, ← h1α_eq,
      add_assoc]
  have hν''₀_exists : ∃ ν''₀ : Measure E, IsProbabilityMeasure ν''₀ ∧
      ENNReal.ofReal αHat • ν''₀ = R_ν := by
    by_cases h0 : αHat = 0
    · refine ⟨ν'₀, hν'₀_prob, ?_⟩
      have hR0 : R_ν = 0 := Measure.measure_univ_eq_zero.mp
        (by rw [hR_ν_univ, h0, ENNReal.ofReal_zero])
      rw [h0, ENNReal.ofReal_zero, zero_smul, hR0]
    · have hαHat_pos : 0 < αHat := lt_of_le_of_ne hαHat0 (Ne.symm h0)
      refine ⟨(ENNReal.ofReal αHat)⁻¹ • R_ν, ⟨?_⟩, ?_⟩
      · rw [smul_apply, smul_eq_mul, hR_ν_univ,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hαHat_pos).ne' ENNReal.ofReal_ne_top]
      · rw [smul_smul,
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hαHat_pos).ne' ENNReal.ofReal_ne_top,
          one_smul]
  obtain ⟨ν''₀, hν''₀_prob, hν''₀_eq⟩ := hν''₀_exists
  have hlog_bound : Real.log (1 / (1 - αHat)) ≤
      Real.log (1 / (1 - α)) + Real.log ((1 - δ) / (1 - δ - δ')) := by
    have h1δ_pos : 0 < 1 - δ := by linarith
    have h1δδ'_pos : 0 < 1 - δ - δ' := by linarith
    have h1αHat_eq : 1 - αHat = (1 - α) * p := by dsimp only [αHat]; ring
    have h_ratio : 1 / (1 - αHat) ≤ (1 / (1 - α)) * ((1 - δ) / (1 - δ - δ')) := by
      have hinv_p : p⁻¹ ≤ (1 - δ) / (1 - δ - δ') := by
        rw [inv_le_iff_one_le_mul₀ hp_pos, div_mul_eq_mul_div, le_div_iff₀ h1δδ'_pos, one_mul]
        have h1 := (div_le_iff₀ h1δ_pos).mp hp_ge
        linarith
      calc
        1 / (1 - αHat) = 1 / ((1 - α) * p) := by rw [h1αHat_eq]
        _ = (1 / (1 - α)) * p⁻¹ := by field_simp [h1α_pos.ne', hp_pos.ne']
        _ ≤ (1 / (1 - α)) * ((1 - δ) / (1 - δ - δ')) :=
            mul_le_mul_of_nonneg_left hinv_p (by positivity)
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h_ratio
  exact ⟨δHat, αHat, μ'₀, μ''₀, ν'₀, ν''₀, hμ'₀_prob, hμ''₀_prob, hν'₀_prob, hν''₀_prob,
    hδHat0, hδHat_le, hαHat0, hαHat1, hlog_bound, hμ''₀_eq ▸ hμ_eq_R, hν''₀_eq ▸ hν_eq_R,
    hW₀, hcov_ν'₀⟩

/-- Repaired original-measure Theorem 3.3 (`\label{thm: main}`): directly from
`(δ, α)-W_∞(μ, ν) ≤ ε` (with `0 ≤ δ ≤ 1`, `0 ≤ α < 1`, `0 ≤ δ'`, `δ + δ' < 1`,
`0 ≤ ε ≤ κ σ`), replacing the flawed `Cov_{σ, δ}(ν)` hypothesis by `Cov_{σ, (1 - α) δ'}(ν)` and
the `Cov_{σ, δ}(μ)` failure bound by `δ + δ' + exp(-m / 16)`. -/
theorem main_theorem_repaired {m n : ℕ} (hm : 1 ≤ m)
    {δ δ' α σ ε κ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 ≤ δ') (hδδ' : δ + δ' < 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hεκ : ε ≤ κ * σ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hW : deltaAlphaWassersteinInf δ α μ ν ≤ ENNReal.ofReal ε)
    {k : ℕ}
    (hcov : min (approxCoveringNumber σ δ' μ)
      (approxCoveringNumber σ ((1 - α) * δ') ν) ≤ k)
    (hm_meas : 16 * (1 + Real.log (1 / (1 - α)) +
      Real.log ((1 - δ) / (1 - δ - δ')) + Real.log (k : ℝ)) ≤ (m : ℝ)) :
    let c_rep : ℝ := 2 * (8 * Real.exp (3 + 8 * (κ + 1) * (κ + 3)) + 2)
    1 - Real.exp (-(m : ℝ) / 16) ≤
      ((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).real
        {p | posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          (c_rep * (ε + σ)) ≤ δ + δ' + Real.exp (-(m : ℝ) / 16)} := by
  intro c_rep
  have hW_lt : deltaAlphaWassersteinInf δ α μ ν < ENNReal.ofReal (ε + σ) :=
    hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨ε₀, hε₀0, hε₀lt, μ', hμ', μ'', hμ'', ν', hν', ν'', hν'', hμ_dec, hν_dec, hW₀⟩ :=
    exists_decomp_of_deltaAlphaWassersteinInf_lt hW_lt
  have hε₀κ : ε₀ ≤ (κ + 1) * σ := by nlinarith
  let c_in : ℝ := 8 * Real.exp (3 + 8 * (κ + 1) * ((κ + 1) + 2)) + 2
  have hc_in_pos : 0 < c_in := by positivity
  have hrad_le : c_in * (ε₀ + σ) ≤ c_rep * (ε + σ) := by
    have hsum : ε₀ + σ ≤ 2 * (ε + σ) := by linarith
    have h1 : c_in * (ε₀ + σ) ≤ c_in * (2 * (ε + σ)) :=
      mul_le_mul_of_nonneg_left hsum hc_in_pos.le
    have heq : c_in * (2 * (ε + σ)) = c_rep * (ε + σ) := by
      dsimp only [c_in, c_rep]
      rw [show (κ + 1) + 2 = κ + 3 by ring]
      ring
    exact h1.trans_eq heq
  rw [min_le_iff] at hcov
  rcases hcov with hcov_μ | hcov_ν
  · obtain ⟨δHat, αHat, μ'₀, μ''₀, ν'₀, ν''₀, _, _, _, _, hδHat0, hδHat_le, hαHat0, hαHat1, hlog,
        hμ_eq, hν_eq, hW_in, hcov_in⟩ :=
      exists_inlier_decomp_of_mu_cover hδ0 hδ1 hδ'0 hδδ' hα0 hα1 hε₀0 μ ν μ' μ'' ν' ν''
        hμ_dec hν_dec hW₀.le hcov_μ
    have hδHat1 : δHat ≤ 1 := hδHat_le.trans hδδ'.le
    have hm_in : 16 * (1 + Real.log (1 / (1 - αHat)) + Real.log (k : ℝ)) ≤ (m : ℝ) := by linarith
    have hmain := main_theorem_inlier_covering hm hδHat0 hδHat1 hαHat0 hαHat1 hσ hε₀0 hε₀κ
      μ ν μ'₀ μ''₀ ν'₀ ν''₀ hμ_eq hν_eq hW_in (min_le_of_left_le hcov_in) hm_in
    refine hmain.trans (measureReal_mono fun p hp => ?_)
    change posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_in * (ε₀ + σ)) ≤ δHat + Real.exp (-(m : ℝ) / 16) at hp
    change posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rep * (ε + σ)) ≤ δ + δ' + Real.exp (-(m : ℝ) / 16)
    have hanti := posteriorFailureProbAt_antitone_radius μ (gaussianPosteriorKernel hm hσ ν)
      p.1 p.2 hrad_le
    linarith
  · obtain ⟨δHat, αHat, μ'₀, μ''₀, ν'₀, ν''₀, _, _, _, _, hδHat0, hδHat_le, hαHat0, hαHat1, hlog,
        hμ_eq, hν_eq, hW_in, hcov_in⟩ :=
      exists_inlier_decomp_of_nu_cover hδ0 hδ1 hδ'0 hδδ' hα0 hα1 hε₀0 μ ν μ' μ'' ν' ν''
        hμ_dec hν_dec hW₀.le hcov_ν
    have hδHat1 : δHat ≤ 1 := hδHat_le.trans hδδ'.le
    have hm_in : 16 * (1 + Real.log (1 / (1 - αHat)) + Real.log (k : ℝ)) ≤ (m : ℝ) := by linarith
    have hmain := main_theorem_inlier_covering hm hδHat0 hδHat1 hαHat0 hαHat1 hσ hε₀0 hε₀κ
      μ ν μ'₀ μ''₀ ν'₀ ν''₀ hμ_eq hν_eq hW_in (min_le_of_right_le hcov_in) hm_in
    refine hmain.trans (measureReal_mono fun p hp => ?_)
    change posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_in * (ε₀ + σ)) ≤ δHat + Real.exp (-(m : ℝ) / 16) at hp
    change posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rep * (ε + σ)) ≤ δ + δ' + Real.exp (-(m : ℝ) / 16)
    have hanti := posteriorFailureProbAt_antitone_radius μ (gaussianPosteriorKernel hm hσ ν)
      p.1 p.2 hrad_le
    linarith

/-- Symmetric `δ' = δ ≤ 1 / 3` specialization of `main_theorem_repaired`, yielding the
`1 - O(δ)` guarantee `2 δ + exp(-m / 16)` (`main.tex:629`) under
`m ≥ 16 * (2 + log (1 / (1 - α)) + log k)`. -/
theorem main_theorem_repaired_delta_le_third {m n : ℕ} (hm : 1 ≤ m)
    {δ α σ ε κ : ℝ} (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hεκ : ε ≤ κ * σ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hW : deltaAlphaWassersteinInf δ α μ ν ≤ ENNReal.ofReal ε)
    {k : ℕ}
    (hcov : min (approxCoveringNumber σ δ μ) (approxCoveringNumber σ ((1 - α) * δ) ν) ≤ k)
    (hm_meas : 16 * (2 + Real.log (1 / (1 - α)) + Real.log (k : ℝ)) ≤ (m : ℝ)) :
    let c_rep : ℝ := 2 * (8 * Real.exp (3 + 8 * (κ + 1) * (κ + 3)) + 2)
    1 - Real.exp (-(m : ℝ) / 16) ≤
      ((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).real
        {p | posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          (c_rep * (ε + σ)) ≤ 2 * δ + Real.exp (-(m : ℝ) / 16)} := by
  have hδ1 : δ ≤ 1 := by linarith
  have hδδ : δ + δ < 1 := by linarith
  have hlog2 : Real.log ((1 - δ) / (1 - δ - δ)) ≤ 1 := by
    have h12δ : 0 < 1 - δ - δ := by linarith
    have hle : (1 - δ) / (1 - δ - δ) ≤ 2 := by
      rw [div_le_iff₀ h12δ]
      linarith
    have hlog_le : Real.log ((1 - δ) / (1 - δ - δ)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos (by linarith) h12δ) hle
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    exact hlog_le.trans (by simpa [Real.log_exp] using Real.log_le_log zero_lt_two h2_le_e)
  have hm' : 16 * (1 + Real.log (1 / (1 - α)) +
      Real.log ((1 - δ) / (1 - δ - δ)) + Real.log (k : ℝ)) ≤ (m : ℝ) := by linarith
  simpa only [show δ + δ = 2 * δ by ring] using
    main_theorem_repaired hm hδ0 hδ1 hδ0 hδδ hα0 hα1 hσ hε0 hεκ μ ν hW hcov hm'

end Papers.arxiv_2108_01368
