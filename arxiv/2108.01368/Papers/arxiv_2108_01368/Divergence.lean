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

public import Papers.arxiv_2108_01368.Defs

import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Approximate Covering Numbers and `(δ, α)`-`W_∞` Divergence

This module establishes monotonicity and single-ball properties of `approxCoveringNumber`, basic
properties of `deltaAlphaWassersteinInf`, and Lemma B.1 (`\label{lemma:winf}`, Appendix B,
`main.tex:868-933`) of Jalal et al. (`arXiv:2108.01368v2`):

* `approxCoveringNumber_mono_eps`, `approxCoveringNumber_mono_delta`,
  `approxCoveringNumber_eq_zero_of_one_le_delta`, `approxCoveringNumber_le_one_of_ball`, and
  `approxCoveringNumber_dirac_le_one`: monotonicity and single-ball bounds for `Cov_{ε, δ}(μ)`.
* `deltaAlphaWassersteinInf_self`: `(δ, α)-W_∞(μ, μ) = 0` for `0 ≤ δ ≤ 1` and `0 ≤ α ≤ 1`.
* `wassersteinEDist_le_imp_deltaAlphaWassersteinInf` (Lemma B.1, Part 1): if `W_q(μ, ν) ≤ ε` for
  some `q ≥ 1` and `δ ∈ (0, 1)`, then `(δ, δ)-W_∞(μ, ν) ≤ ε / δ ^ (1 / q)`.
* `exists_deltaAlphaWassersteinInf_le_and_wassersteinEDist_eq_top` (Lemma B.1, Part 2): for any
  `δ ∈ (0, 1]` and `ε ≥ 0`, there exist probability measures `μ, ν` with
  `(δ, δ)-W_∞(μ, ν) ≤ ε` and `W_q(μ, ν) = ∞` for all `q ≥ 1`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2108_01368

/-! ### Basic Properties of `approxCoveringNumber` -/

private lemma enat_le_of_forall_le_nat {a b : ℕ∞} (h : ∀ k : ℕ, b ≤ k → a ≤ k) : a ≤ b := by
  cases b with
  | top => exact le_top
  | coe k => exact h k le_rfl

/-- Monotonicity of `approxCoveringNumber` in the radius `ε`: enlarging `ε` cannot increase the
`(ε, δ)`-approximate covering number. -/
theorem approxCoveringNumber_mono_eps {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ε₁ ε₂ δ : ℝ} (hε : ε₁ ≤ ε₂) (μ : Measure E) :
    approxCoveringNumber ε₂ δ μ ≤ approxCoveringNumber ε₁ δ μ := by
  refine enat_le_of_forall_le_nat fun k hk => ?_
  obtain ⟨m, hmk, x, hx⟩ := exists_centers_of_approxCoveringNumber_le hk
  refine (approxCoveringNumber_le_of_exists x (hx.trans (measure_mono ?_))).trans
    (Nat.cast_le.mpr hmk)
  exact Set.iUnion_mono fun i => Metric.closedBall_subset_closedBall hε

/-- Monotonicity of `approxCoveringNumber` in the slack `δ`: enlarging `δ` lowers the mass
threshold `1 - δ` and cannot increase the covering number. -/
theorem approxCoveringNumber_mono_delta {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (ε : ℝ) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (μ : Measure E) :
    approxCoveringNumber ε δ₂ μ ≤ approxCoveringNumber ε δ₁ μ := by
  refine enat_le_of_forall_le_nat fun k hk => ?_
  obtain ⟨m, hmk, x, hx⟩ := exists_centers_of_approxCoveringNumber_le hk
  refine (approxCoveringNumber_le_of_exists x ?_).trans (Nat.cast_le.mpr hmk)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hx

/-- When `δ ≥ 1`, the empty cover (`k = 0`) achieves mass at least `1 - δ ≤ 0`, so the
`(ε, δ)`-approximate covering number vanishes. -/
theorem approxCoveringNumber_eq_zero_of_one_le_delta {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (ε : ℝ) {δ : ℝ} (hδ : 1 ≤ δ) (μ : Measure E) :
    approxCoveringNumber ε δ μ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  refine approxCoveringNumber_le_of_exists (Fin.elim0 : Fin 0 → E) ?_
  have h0 : ENNReal.ofReal (1 - δ) = 0 := ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hδ)
  simp [h0]

/-- If a single closed `ε`-ball has `μ`-measure at least `1 - δ`, then `Cov_{ε, δ}(μ) ≤ 1`. -/
theorem approxCoveringNumber_le_one_of_ball {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {ε δ : ℝ} {μ : Measure E} (x : E)
    (hx : ENNReal.ofReal (1 - δ) ≤ μ (Metric.closedBall x ε)) :
    approxCoveringNumber ε δ μ ≤ 1 := by
  refine approxCoveringNumber_le_of_exists (fun _ : Fin 1 => x) ?_
  simpa [Set.iUnion_const] using hx

/-- Every Dirac measure has `(ε, δ)`-approximate covering number at most `1` for `ε ≥ 0` and
`δ ≥ 0`. -/
theorem approxCoveringNumber_dirac_le_one {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (x : E) :
    approxCoveringNumber ε δ (Measure.dirac x) ≤ 1 := by
  refine approxCoveringNumber_le_one_of_ball x ?_
  rw [Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hε)]
  exact ENNReal.ofReal_le_one.mpr (by linarith)

/-! ### Basic Properties of `deltaAlphaWassersteinInf` -/

/-- The `(δ, α)`-`W_∞` divergence from a probability measure to itself vanishes whenever
`0 ≤ δ ≤ 1` and `0 ≤ α ≤ 1`. -/
theorem deltaAlphaWassersteinInf_self {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {δ α : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    deltaAlphaWassersteinInf δ α μ μ = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hμ : μ = ENNReal.ofReal (1 - δ) • μ + ENNReal.ofReal δ • μ := by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]
  have hν : μ = ENNReal.ofReal (1 - α) • μ + ENNReal.ofReal α • μ := by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]
  have hW : TauCeti.wassersteinEDist ⊤ μ μ ≤ ENNReal.ofReal 0 := by
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]
    simp
  simpa using deltaAlphaWassersteinInf_le_of_decomp hμ hν hW

/-- Symmetry of `(δ, α)`-`W_∞` under swapping the two distributions and their weights. -/
theorem deltaAlphaWassersteinInf_comm {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (δ α : ℝ) (μ ν : Measure E) :
    deltaAlphaWassersteinInf δ α μ ν = deltaAlphaWassersteinInf α δ ν μ := by
  have hd : Measurable fun z : E × E => edist z.1 z.2 := continuous_edist.measurable
  have hle : ∀ (δ' α' : ℝ) (μ₀ ν₀ : Measure E),
      deltaAlphaWassersteinInf δ' α' μ₀ ν₀ ≤ deltaAlphaWassersteinInf α' δ' ν₀ μ₀ := by
    intro δ' α' μ₀ ν₀
    rw [deltaAlphaWassersteinInf_def α' δ' ν₀ μ₀]
    refine le_iInf fun ε => le_iInf fun _ => le_iInf fun ν' => le_iInf fun _ =>
      le_iInf fun ν'' => le_iInf fun _ => le_iInf fun μ' => le_iInf fun _ =>
      le_iInf fun μ'' => le_iInf fun _ => le_iInf fun hν => le_iInf fun hμ =>
      le_iInf fun hW => ?_
    rw [TauCeti.wassersteinEDist_comm hd] at hW
    exact deltaAlphaWassersteinInf_le_of_decomp hμ hν hW.le
  exact le_antisymm (hle δ α μ ν) (hle α δ ν μ)

/-- Extracting a mixture decomposition from a strict upper bound
`deltaAlphaWassersteinInf δ α μ ν < ENNReal.ofReal ε'`. -/
theorem exists_decomp_of_deltaAlphaWassersteinInf_lt {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {δ α ε' : ℝ} {μ ν : Measure E}
    (h : deltaAlphaWassersteinInf δ α μ ν < ENNReal.ofReal ε') :
    ∃ (ε : ℝ) (_ : 0 ≤ ε) (_ : ε < ε')
      (μ' : Measure E) (_ : IsProbabilityMeasure μ')
      (μ'' : Measure E) (_ : IsProbabilityMeasure μ'')
      (ν' : Measure E) (_ : IsProbabilityMeasure ν')
      (ν'' : Measure E) (_ : IsProbabilityMeasure ν''),
      μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'' ∧
        ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'' ∧
        TauCeti.wassersteinEDist ⊤ μ' ν' = ENNReal.ofReal ε := by
  rw [deltaAlphaWassersteinInf_def] at h
  simp only [iInf_lt_iff, exists_prop] at h
  obtain ⟨ε, hε0, μ', hμ', μ'', hμ'', ν', hν', ν'', hν'', hμ, hν, hW, hlt⟩ := h
  have hεlt : ε < ε' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε0).mp hlt
  exact ⟨ε, hε0, hεlt, μ', hμ', μ'', hμ'', ν', hν', ν'', hν'', hμ, hν, hW⟩

/-! ### Lemma B.1 (`\label{lemma:winf}`): Relation Between `W_q` and `(δ, δ)`-`W_∞` -/

private lemma good_event_measure_ge_of_eLpNorm_lt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Γ : Measure (E × E)} [IsProbabilityMeasure Γ]
    {q δ ε η : ℝ} (hq : 1 ≤ q) (hδ0 : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
    (hΓ : eLpNorm (fun z : E × E => edist z.1 z.2) (ENNReal.ofReal q) Γ < ENNReal.ofReal (ε + η)) :
    ENNReal.ofReal (1 - δ) ≤ Γ {z : E × E | dist z.1 z.2 ≤ (ε + η) / δ ^ (1 / q)} := by
  set r : ℝ := (ε + η) / δ ^ (1 / q)
  set G : Set (E × E) := {z : E × E | dist z.1 z.2 ≤ r}
  have hq_pos : 0 < q := by linarith
  have hp_ne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hp_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  have hδ_rpow_pos : 0 < δ ^ (1 / q) := Real.rpow_pos_of_pos hδ0 _
  have hr_pos : 0 < r := div_pos (by linarith) hδ_rpow_pos
  have hG_meas : MeasurableSet G :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hsub : Gᶜ ⊆ {z : E × E | ENNReal.ofReal r ≤ ‖edist z.1 z.2‖ₑ} := by
    intro z hz
    change ¬ dist z.1 z.2 ≤ r at hz
    push Not at hz
    change ENNReal.ofReal r ≤ ‖edist z.1 z.2‖ₑ
    rw [eNorm_eq_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal hz.le
  have hmarkov : (ENNReal.ofReal r) ^ q * Γ Gᶜ ≤
      (eLpNorm (fun z : E × E => edist z.1 z.2) (ENNReal.ofReal q) Γ) ^ q := by
    have hmk := mul_meas_ge_le_pow_eLpNorm' (μ := Γ) (f := fun z : E × E => edist z.1 z.2)
      hp_ne_zero hp_ne_top (ENNReal.ofReal r)
    rw [hp_toReal] at hmk
    exact (mul_le_mul_right (measure_mono hsub) _).trans hmk
  have hlp_pow : (eLpNorm (fun z : E × E => edist z.1 z.2) (ENNReal.ofReal q) Γ) ^ q ≤
      (ENNReal.ofReal (ε + η)) ^ q :=
    ENNReal.rpow_le_rpow hΓ.le hq_pos.le
  have hrq_eq : r ^ q * δ = (ε + η) ^ q := by
    have h1 : r ^ q = (ε + η) ^ q / (δ ^ (1 / q)) ^ q :=
      Real.div_rpow (by linarith) hδ_rpow_pos.le q
    have h2 : (δ ^ (1 / q)) ^ q = δ := by
      rw [← Real.rpow_mul hδ0.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
    rw [h1, h2, div_mul_cancel₀ _ hδ0.ne']
  have hrq_pos : 0 < r ^ q := Real.rpow_pos_of_pos hr_pos q
  have hmul_le : ENNReal.ofReal (r ^ q) * Γ Gᶜ ≤ ENNReal.ofReal (r ^ q) * ENNReal.ofReal δ := by
    calc ENNReal.ofReal (r ^ q) * Γ Gᶜ
        = (ENNReal.ofReal r) ^ q * Γ Gᶜ := by
          rw [ENNReal.ofReal_rpow_of_nonneg hr_pos.le hq_pos.le]
      _ ≤ (ENNReal.ofReal (ε + η)) ^ q := hmarkov.trans hlp_pow
      _ = ENNReal.ofReal ((ε + η) ^ q) :=
          ENNReal.ofReal_rpow_of_nonneg (by linarith) hq_pos.le
      _ = ENNReal.ofReal (r ^ q * δ) := by rw [hrq_eq]
      _ = ENNReal.ofReal (r ^ q) * ENNReal.ofReal δ := ENNReal.ofReal_mul hrq_pos.le
  have hGc_le : Γ Gᶜ ≤ ENNReal.ofReal δ :=
    ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hrq_pos).ne'
      ENNReal.ofReal_ne_top).mp hmul_le)
  have hsum : Γ G + Γ Gᶜ = 1 := by
    rw [measure_add_measure_compl hG_meas, measure_univ]
  have hGc_ne_top : Γ Gᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGc_le
  have hG_eq : Γ G = 1 - Γ Gᶜ := ENNReal.eq_sub_of_add_eq hGc_ne_top hsum
  rw [hG_eq, ENNReal.ofReal_sub 1 hδ0.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hGc_le 1

private lemma wassersteinEDist_le_imp_deltaAlphaWassersteinInf_add_eta {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ]
    {q δ ε η : ℝ} (hq : 1 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 ≤ ε) (hη : 0 < η)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν ≤ ENNReal.ofReal ε) :
    deltaAlphaWassersteinInf δ δ μ ν ≤ ENNReal.ofReal ((ε + η) / δ ^ (1 / q)) := by
  have hW_lt : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν < ENNReal.ofReal (ε + η) :=
    hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  obtain ⟨Γ, hΓ, hΓ_lp⟩ := TauCeti.wassersteinEDist_lt_iff.mp hW_lt
  have : IsProbabilityMeasure Γ := hΓ.isProbabilityMeasure
  set r : ℝ := (ε + η) / δ ^ (1 / q)
  set G : Set (E × E) := {z : E × E | dist z.1 z.2 ≤ r}
  have hr_pos : 0 < r := div_pos (by linarith) (Real.rpow_pos_of_pos hδ0 _)
  have hG_meas : MeasurableSet G :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hG_ge : ENNReal.ofReal (1 - δ) ≤ Γ G :=
    good_event_measure_ge_of_eLpNorm_lt hq hδ0 hε hη hΓ_lp
  have hG_le_one : Γ G ≤ 1 := by
    calc Γ G ≤ Γ Set.univ := Γ.toOuterMeasure.mono (subset_univ G)
      _ = 1 := measure_univ
  have hG_ne_top : Γ G ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hG_le_one
  set p : ℝ := (Γ G).toReal
  have hp_ge : 1 - δ ≤ p := by
    have h1 := ENNReal.toReal_mono hG_ne_top hG_ge
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hp_le : p ≤ 1 := by
    simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top hG_le_one
  have hp_pos : 0 < p := by linarith
  have hp_ofReal : ENNReal.ofReal p = Γ G := ENNReal.ofReal_toReal hG_ne_top
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  set Γ' : Measure (E × E) := (ENNReal.ofReal p)⁻¹ • Γ.restrict G
  have hΓ'_prob : IsProbabilityMeasure Γ' := by
    refine ⟨?_⟩
    simp only [Γ', smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hp_ofReal]
    exact ENNReal.inv_mul_cancel hp_ne_zero hp_ne_top
  set μ' : Measure E := Γ'.fst
  set ν' : Measure E := Γ'.snd
  have hμ'_prob : IsProbabilityMeasure μ' := by
    dsimp [μ', Measure.fst]
    infer_instance
  have hν'_prob : IsProbabilityMeasure ν' := by
    dsimp [ν', Measure.snd]
    infer_instance
  have hW'_top : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal r := by
    refine (TauCeti.wassersteinEDist_le (⟨rfl, rfl⟩ : TauCeti.IsCoupling Γ' μ' ν') ⊤).trans ?_
    refine (eLpNorm_le_of_ae_eNorm_bound (C := ENNReal.ofReal r)
      continuous_edist.measurable.aestronglyMeasurable ?_).trans ?_
    · rw [ae_iff]
      have hsub : {z : E × E | ¬ ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal r} ⊆ Gᶜ := by
        intro z hz
        change ¬ ‖edist z.1 z.2‖ₑ ≤ ENNReal.ofReal r at hz
        rw [eNorm_eq_self, edist_dist] at hz
        change ¬ dist z.1 z.2 ≤ r
        intro hle
        exact hz (ENNReal.ofReal_le_ofReal hle)
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq ?_)
      simp only [Γ', smul_apply, smul_eq_mul, Measure.restrict_apply hG_meas.compl,
        compl_inter_self, measure_empty, mul_zero]
    · simp
  have hp_smul_μ' : ENNReal.ofReal p • μ' = (Γ.restrict G).fst := by
    dsimp [μ', Γ', Measure.fst]
    rw [Measure.map_smul _ measurable_fst.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel hp_ne_zero hp_ne_top, one_smul]
  have hp_smul_ν' : ENNReal.ofReal p • ν' = (Γ.restrict G).snd := by
    dsimp [ν', Γ', Measure.snd]
    rw [Measure.map_smul _ measurable_snd.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel hp_ne_zero hp_ne_top, one_smul]
  have hμ_split : μ = (Γ.restrict G).fst + (Γ.restrict Gᶜ).fst := by
    rw [← hΓ.fst_eq, ← Measure.fst_add, Measure.restrict_add_restrict_compl hG_meas]
  have hν_split : ν = (Γ.restrict G).snd + (Γ.restrict Gᶜ).snd := by
    rw [← hΓ.snd_eq, ← Measure.snd_add, Measure.restrict_add_restrict_compl hG_meas]
  rcases eq_or_lt_of_le hp_le with hp1 | hp_lt1
  · have hG1 : Γ G = 1 := by rw [← hp_ofReal, hp1, ENNReal.ofReal_one]
    have hGc0 : Γ Gᶜ = 0 := by
      have hsum : Γ Gᶜ + Γ G = 1 := by
        rw [add_comm, measure_add_measure_compl hG_meas, measure_univ]
      rw [hG1] at hsum
      exact (ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hsum).trans (tsub_self 1)
    have hGc_zero : Γ.restrict Gᶜ = 0 := Measure.restrict_eq_zero.mpr hGc0
    have hμ_eq_μ' : μ = μ' := by
      rw [hμ_split, hGc_zero, Measure.fst_zero, add_zero, ← hp_smul_μ', hp1,
        ENNReal.ofReal_one, one_smul]
    have hν_eq_ν' : ν = ν' := by
      rw [hν_split, hGc_zero, Measure.snd_zero, add_zero, ← hp_smul_ν', hp1,
        ENNReal.ofReal_one, one_smul]
    have hμ_decomp : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ' := by
      rw [← add_smul, ← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel,
        ENNReal.ofReal_one, one_smul, hμ_eq_μ']
    have hν_decomp : ν = ENNReal.ofReal (1 - δ) • ν' + ENNReal.ofReal δ • ν' := by
      rw [← add_smul, ← ENNReal.ofReal_add (by linarith) hδ0.le, sub_add_cancel,
        ENNReal.ofReal_one, one_smul, hν_eq_ν']
    exact deltaAlphaWassersteinInf_le_of_decomp hμ_decomp hν_decomp hW'_top
  · have h1p_pos : 0 < 1 - p := by linarith
    have h1p_ne_zero : ENNReal.ofReal (1 - p) ≠ 0 := (ENNReal.ofReal_pos.mpr h1p_pos).ne'
    have h1p_ne_top : ENNReal.ofReal (1 - p) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hGc_eq : Γ Gᶜ = ENNReal.ofReal (1 - p) := by
      have hsum : Γ Gᶜ + Γ G = 1 := by
        rw [add_comm, measure_add_measure_compl hG_meas, measure_univ]
      rw [← hp_ofReal] at hsum
      rw [ENNReal.eq_sub_of_add_eq hp_ne_top hsum, ENNReal.ofReal_sub 1 hp_pos.le,
        ENNReal.ofReal_one]
    set Γ_tail : Measure (E × E) := (ENNReal.ofReal (1 - p))⁻¹ • Γ.restrict Gᶜ
    have hΓ_tail_prob : IsProbabilityMeasure Γ_tail := by
      refine ⟨?_⟩
      simp only [Γ_tail, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hGc_eq]
      exact ENNReal.inv_mul_cancel h1p_ne_zero h1p_ne_top
    set μ_tail : Measure E := Γ_tail.fst
    set ν_tail : Measure E := Γ_tail.snd
    have hμ_tail_prob : IsProbabilityMeasure μ_tail := by
      dsimp [μ_tail, Measure.fst]
      infer_instance
    have hν_tail_prob : IsProbabilityMeasure ν_tail := by
      dsimp [ν_tail, Measure.snd]
      infer_instance
    have h1p_smul_μ : ENNReal.ofReal (1 - p) • μ_tail = (Γ.restrict Gᶜ).fst := by
      dsimp [μ_tail, Γ_tail, Measure.fst]
      rw [Measure.map_smul _ measurable_fst.aemeasurable, smul_smul,
        ENNReal.mul_inv_cancel h1p_ne_zero h1p_ne_top, one_smul]
    have h1p_smul_ν : ENNReal.ofReal (1 - p) • ν_tail = (Γ.restrict Gᶜ).snd := by
      dsimp [ν_tail, Γ_tail, Measure.snd]
      rw [Measure.map_smul _ measurable_snd.aemeasurable, smul_smul,
        ENNReal.mul_inv_cancel h1p_ne_zero h1p_ne_top, one_smul]
    set w₁ : ℝ := (p - (1 - δ)) / δ
    set w₂ : ℝ := (1 - p) / δ
    have hw₁_nn : 0 ≤ w₁ := div_nonneg (by linarith) hδ0.le
    have hw₂_nn : 0 ≤ w₂ := div_nonneg h1p_pos.le hδ0.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp [w₁, w₂]
      field_simp [hδ0.ne']
      ring
    set μ'' : Measure E := ENNReal.ofReal w₁ • μ' + ENNReal.ofReal w₂ • μ_tail
    set ν'' : Measure E := ENNReal.ofReal w₁ • ν' + ENNReal.ofReal w₂ • ν_tail
    have hμ''_prob : IsProbabilityMeasure μ'' := by
      refine ⟨?_⟩
      simp only [μ'', add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add hw₁_nn hw₂_nn, hw_sum, ENNReal.ofReal_one]
    have hν''_prob : IsProbabilityMeasure ν'' := by
      refine ⟨?_⟩
      simp only [ν'', add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add hw₁_nn hw₂_nn, hw_sum, ENNReal.ofReal_one]
    have hw₁_ident : (1 - δ) + δ * w₁ = p := by
      dsimp [w₁]
      rw [mul_div_cancel₀ _ hδ0.ne']
      ring
    have hw₂_ident : δ * w₂ = 1 - p := by
      dsimp [w₂]
      exact mul_div_cancel₀ _ hδ0.ne'
    have hμ_decomp : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'' := by
      simp only [μ'', smul_add, smul_smul, ← add_assoc]
      rw [← add_smul, ← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_mul hδ0.le,
        ← ENNReal.ofReal_add (by linarith) (mul_nonneg hδ0.le hw₁_nn),
        hw₁_ident, hw₂_ident, hp_smul_μ', h1p_smul_μ, ← hμ_split]
    have hν_decomp : ν = ENNReal.ofReal (1 - δ) • ν' + ENNReal.ofReal δ • ν'' := by
      simp only [ν'', smul_add, smul_smul, ← add_assoc]
      rw [← add_smul, ← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_mul hδ0.le,
        ← ENNReal.ofReal_add (by linarith) (mul_nonneg hδ0.le hw₁_nn),
        hw₁_ident, hw₂_ident, hp_smul_ν', h1p_smul_ν, ← hν_split]
    exact deltaAlphaWassersteinInf_le_of_decomp hμ_decomp hν_decomp hW'_top

/-- Lemma B.1 (`\label{lemma:winf}`), Part 1: if two probability distributions `μ, ν` satisfy
`W_q(μ, ν) ≤ ε` for some `q ≥ 1` and `δ ∈ (0, 1)`, then
`(δ, δ)-W_∞(μ, ν) ≤ ε / δ ^ (1 / q)`. -/
theorem wassersteinEDist_le_imp_deltaAlphaWassersteinInf
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E} [IsProbabilityMeasure μ]
    {q δ ε : ℝ} (hq : 1 ≤ q) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε : 0 ≤ ε)
    (hW : TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν ≤ ENNReal.ofReal ε) :
    deltaAlphaWassersteinInf δ δ μ ν ≤ ENNReal.ofReal (ε / δ ^ (1 / q)) := by
  refine ENNReal.le_of_forall_pos_le_add fun c hc _ => ?_
  have hδ_rpow_pos : 0 < δ ^ (1 / q) := Real.rpow_pos_of_pos hδ0 _
  set η : ℝ := (c : ℝ) * δ ^ (1 / q)
  have hη_pos : 0 < η := mul_pos (NNReal.coe_pos.mpr hc) hδ_rpow_pos
  have hstep := wassersteinEDist_le_imp_deltaAlphaWassersteinInf_add_eta hq hδ0 hδ1 hε hη_pos hW
  have hr_eq : (ε + η) / δ ^ (1 / q) = ε / δ ^ (1 / q) + (c : ℝ) := by
    dsimp [η]
    rw [add_div, mul_div_cancel_right₀ _ hδ_rpow_pos.ne']
  have hbound : ENNReal.ofReal ((ε + η) / δ ^ (1 / q)) =
      ENNReal.ofReal (ε / δ ^ (1 / q)) + (c : ℝ≥0∞) := by
    rw [hr_eq, ENNReal.ofReal_add (div_nonneg hε hδ_rpow_pos.le) (NNReal.coe_nonneg c),
      ENNReal.ofReal_coe_nnreal]
  exact hstep.trans_eq hbound

/-! ### Lemma B.1 (`\label{lemma:winf}`), Part 2: Separation Between `(δ, δ)`-`W_∞` and `W_q` -/

private lemma tsum_one_ennreal : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := by
  by_contra hne
  have hsum : Summable (fun _ : ℕ => (1 : ℝ≥0∞).toReal) := ENNReal.summable_toReal hne
  have htend := hsum.tendsto_atTop_zero
  simp only [ENNReal.toReal_one] at htend
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) htend)

/-- Heavy-tailed discrete outlier distribution `∑_{n ≥ 0} 2^{-(n+1)} δ_{2^{n+1} e_0}` on
`EuclideanSpace ℝ (Fin (N + 1))` used in the counterexample of Lemma B.1. -/
private def heavyTailOutlierMeasure (N : ℕ) : Measure (EuclideanSpace ℝ (Fin (N + 1))) :=
  Measure.sum fun n : ℕ =>
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) •
      Measure.dirac ((2 : ℝ) ^ (n + 1) • EuclideanSpace.single 0 1)

private lemma isProbabilityMeasure_heavyTailOutlierMeasure (N : ℕ) :
    IsProbabilityMeasure (heavyTailOutlierMeasure N) := by
  refine ⟨?_⟩
  simp only [heavyTailOutlierMeasure, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  have hnn : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (n + 1) := fun _ => by positivity
  have hsum : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  have hval : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    have hmul : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) =
        fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; ring
    rw [hmul, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hval, ENNReal.ofReal_one]

private lemma lintegral_edist_rpow_heavyTailOutlierMeasure (N : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, edist x 0 ^ q ∂(heavyTailOutlierMeasure N) = ⊤ := by
  let X := EuclideanSpace ℝ (Fin (N + 1))
  have hq_nn : 0 ≤ q := by linarith
  have hd_meas : Measurable fun x : X => edist x 0 ^ q :=
    (by fun_prop : Measurable fun x : X => edist x 0).pow_const q
  rw [heavyTailOutlierMeasure, lintegral_sum_measure]
  have hterm : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
      ∫⁻ x : X, edist x 0 ^ q ∂(ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) •
        Measure.dirac ((2 : ℝ) ^ (n + 1) • EuclideanSpace.single 0 1)) := by
    intro n
    rw [lintegral_smul_measure, lintegral_dirac' _ hd_meas]
    have hnorm : dist ((2 : ℝ) ^ (n + 1) • EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℝ)) 0 =
        (2 : ℝ) ^ (n + 1) := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        PiLp.norm_single, norm_one, mul_one]
    have hrpow : ENNReal.ofReal (2 ^ (n + 1)) ^ q = ENNReal.ofReal ((2 ^ (n + 1)) ^ q) :=
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_nn
    rw [edist_dist, hnorm, smul_eq_mul, hrpow, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.one_le_ofReal.mpr ?_
    have hpow_ge : (2 : ℝ) ^ (n + 1) ≤ ((2 : ℝ) ^ (n + 1)) ^ q := by
      conv_lhs => rw [← Real.rpow_one ((2 : ℝ) ^ (n + 1))]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hq
    calc (1 : ℝ)
        = (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by rw [← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (n + 1)) ^ q :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  exact top_le_iff.mp (tsum_one_ennreal ▸ tsum_le_tsum hterm)

/-- Lemma B.1 (`\label{lemma:winf}`), Part 2: for any `δ ∈ (0, 1]` and `ε ≥ 0`, there exist
probability measures `μ, ν` on `ℝ^{N+1}` with `(δ, δ)-W_∞(μ, ν) ≤ ε` and `W_q(μ, ν) = ∞` for
every `q ≥ 1`. -/
theorem exists_deltaAlphaWassersteinInf_le_and_wassersteinEDist_eq_top
    (N : ℕ) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin (N + 1)))),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      deltaAlphaWassersteinInf δ δ μ ν ≤ ENNReal.ofReal ε ∧
      ∀ q : ℝ, 1 ≤ q → TauCeti.wassersteinEDist (ENNReal.ofReal q) μ ν = ⊤ := by
  let X := EuclideanSpace ℝ (Fin (N + 1))
  have : IsProbabilityMeasure (heavyTailOutlierMeasure N) :=
    isProbabilityMeasure_heavyTailOutlierMeasure N
  let ν : Measure X := Measure.dirac 0
  let μ : Measure X :=
    ENNReal.ofReal (1 - δ) • Measure.dirac 0 + ENNReal.ofReal δ • heavyTailOutlierMeasure N
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0.le, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨μ, ν, hμ_prob, inferInstance, ?_, ?_⟩
  · have hν_decomp : ν =
        ENNReal.ofReal (1 - δ) • Measure.dirac 0 + ENNReal.ofReal δ • Measure.dirac 0 := by
      rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hδ1) hδ0.le, sub_add_cancel,
        ENNReal.ofReal_one, one_smul]
    have hW_top : TauCeti.wassersteinEDist ⊤ (Measure.dirac (0 : X)) (Measure.dirac 0) ≤
        ENNReal.ofReal ε := by
      rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable,
        ← ENNReal.ofReal_zero]
      exact ENNReal.ofReal_le_ofReal hε
    exact deltaAlphaWassersteinInf_le_of_decomp rfl hν_decomp hW_top
  · intro q hq
    have hq_pos : 0 < q := by linarith
    have hp_ne_zero : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hp_ne_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    rw [TauCeti.wassersteinEDist_dirac_right continuous_edist.measurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
        (by fun_prop : Measurable fun x : X => edist x 0).aestronglyMeasurable]
    simp only [eNorm_eq_self, hp_toReal, one_div]
    have hlint_top : ∫⁻ x, edist x 0 ^ q ∂μ = ⊤ := by
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      have hρ_top : ∫⁻ x : X, edist x 0 ^ q ∂(heavyTailOutlierMeasure N) = ⊤ :=
        lintegral_edist_rpow_heavyTailOutlierMeasure N hq
      simp only [hρ_top, smul_eq_mul, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ0).ne', add_top]
    rw [hlint_top, ENNReal.top_rpow_of_pos (inv_pos.mpr hq_pos)]

end Papers.arxiv_2108_01368
