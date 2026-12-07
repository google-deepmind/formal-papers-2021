module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_05611.Model

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Edge Cases $q \in \{0, 1\}$ and General Distributions $\mathcal{G}(w, I)$

This module formalizes the impossibility results for the boundary conversion rates
$q \in \{0, 1\}$ and for the unrestricted nonparametric class $\mathcal{G}(w, I)$ from
Section 2 (`prop:generalclass`) and Appendix B (`apx:generalDistribution`, `apx:qonezero`) of
Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point*
(`arXiv:2103.05611v2`).

## Main results

* `Papers.arxiv_2103_05611.worstCaseRatio_alphaRegular_zero_eq_zero`,
  `Papers.arxiv_2103_05611.worstCaseRatio_alphaRegular_one_eq_zero`,
  `Papers.arxiv_2103_05611.worstCaseRatio_alphaRegular_zero_or_one`: impossibility results for
  $\mathcal{F}_\alpha(w, \{q\})$ when $q \in \{0, 1\}$ and $w > 0$ (`prop:qzerone`).
* `Papers.arxiv_2103_05611.worstCaseRatio_generalDistSet_eq_zero`: impossibility result for the
  general nonparametric distribution class $\mathcal{G}(w, I)$ whenever $w > 0$ and
  $I \cap [0, 1]$ is nonempty (`prop:generalclass`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2103_05611

private lemma ae_nonneg_of_mem_mechSet {μ : Measure ℝ} (hμ : μ ∈ mechSet) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  have hset : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by ext; simp
  rw [ae_iff, hset]
  exact hμ.2

private lemma toReal_measure_le_one (Ψ : Measure ℝ) [IsProbabilityMeasure Ψ] (s : Set ℝ) :
    (Ψ s).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma toReal_measure_Ioi_le_survival (Ψ : Measure ℝ) [IsProbabilityMeasure Ψ]
    (A : ℝ) : (Ψ (Set.Ioi A)).toReal ≤ survival Ψ A := by
  rw [survival_def]
  exact ENNReal.toReal_mono (measure_ne_top Ψ _) (measure_mono Set.Ioi_subset_Ici_self)

private lemma alphaRegularDistSet_mono_set {α w : ℝ} {I₁ I₂ : Set ℝ} (hsub : I₁ ⊆ I₂) :
    alphaRegularDistSet α w I₁ ⊆ alphaRegularDistSet α w I₂ := by
  intro μ hμ
  rw [mem_alphaRegularDistSet_iff] at hμ ⊢
  rw [isGeneralPricingDist_def] at hμ ⊢
  exact ⟨⟨hμ.1.1, hμ.1.2.1, hμ.1.2.2.1, hsub hμ.1.2.2.2⟩, hμ.2⟩

/-! ### Boundary conversion rates $q \in \{0, 1\}$ (`prop:qzerone`) -/

private lemma competitiveRatio_dirac_le_Ioc {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {r : ℝ} (hr : 0 < r) :
    competitiveRatio Ψ (Measure.dirac r) ≤ (Ψ (Set.Ioc 0 r)).toReal := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have h_ae : ∀ᵐ p ∂Ψ,
      p * survival (Measure.dirac r) p ≤ Set.indicator (Set.Ioc 0 r) (fun _ ↦ r) p := by
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
    rw [survival_dirac]
    rcases eq_or_lt_of_le hp with rfl | hp0
    · simp [Set.indicator]
    · by_cases hpr : p ≤ r
      · simp [Set.indicator, hp0, hpr]
      · simp [Set.indicator, hpr]
  have h_intL : Integrable (fun p : ℝ ↦ p * survival (Measure.dirac r) p) Ψ :=
    integrable_mul_survival hΨ (dirac_mem_mechSet hr.le) (integrable_dirac eNorm_lt_top)
  have h_intR : Integrable (Set.indicator (Set.Ioc 0 r) (fun _ ↦ r)) Ψ :=
    (integrable_const r).indicator measurableSet_Ioc
  have h_rev : expectedRevenue Ψ (Measure.dirac r) ≤ r * (Ψ (Set.Ioc 0 r)).toReal := by
    rw [expectedRevenue_def]
    refine (integral_mono_ae h_intL h_intR h_ae).trans_eq ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      measureReal_def, mul_comm]
  rw [competitiveRatio_def, oracleOpt_dirac hr.le, div_le_iff₀ hr]
  linarith

/-- No pricing mechanism in $\mathcal{P}$ can guarantee a positive worst-case competitive ratio
against $\alpha$-strongly regular distributions with conversion rate $q = 0$ at $w > 0$
(`prop:qzerone`, case $q = 0$). -/
theorem worstCaseRatio_alphaRegular_zero_eq_zero {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hw : 0 < w) :
    worstCaseRatio Ψ (alphaRegularDistSet α w {(0 : ℝ)}) = 0 := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  let r : ℕ → ℝ := fun n ↦ w / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ div_pos hw (by positivity)
  have hr_lt : ∀ n : ℕ, r n < w := fun n ↦ div_lt_self hw (by linarith)
  have hmem : ∀ n : ℕ, Measure.dirac (r n) ∈ alphaRegularDistSet α w {(0 : ℝ)} := fun n ↦
    dirac_mem_alphaRegularDistSet α w (hr_pos n) (by simp [(hr_lt n).not_ge])
  have hne : (alphaRegularDistSet α w {(0 : ℝ)}).Nonempty := ⟨Measure.dirac (r 0), hmem 0⟩
  have hnonneg : 0 ≤ worstCaseRatio Ψ (alphaRegularDistSet α w {(0 : ℝ)}) :=
    worstCaseRatio_nonneg hΨ hne
  have hiInter : (⋂ n : ℕ, Set.Ioc (0 : ℝ) (r n)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    rw [Set.mem_iInter] at hx
    have hx0 : 0 < x := (hx 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt (w / x)
    have hxn : x ≤ w / ((n : ℝ) + 2) := (hx n).2
    rw [le_div_iff₀ (by positivity)] at hxn
    rw [div_lt_iff₀ hx0] at hn
    nlinarith
  have hanti : Antitone (fun n : ℕ ↦ Set.Ioc (0 : ℝ) (r n)) := by
    intro m n hmn
    refine Set.Ioc_subset_Ioc_right ?_
    exact div_le_div_of_nonneg_left hw.le (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).2 hmn])
  have hmeas : Tendsto (fun n : ℕ ↦ Ψ (Set.Ioc 0 (r n))) atTop (nhds 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top Ψ _⟩
    rwa [hiInter, measure_empty] at h
  have htend : Tendsto (fun n : ℕ ↦ (Ψ (Set.Ioc 0 (r n))).toReal) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hmeas
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      worstCaseRatio Ψ (alphaRegularDistSet α w {(0 : ℝ)}) ≤ (Ψ (Set.Ioc 0 (r n))).toReal :=
    Eventually.of_forall fun n ↦
      (worstCaseRatio_le hΨ (hmem n)).trans (competitiveRatio_dirac_le_Ioc hΨ (hr_pos n))
  exact le_antisymm (ge_of_tendsto htend hle_ev) hnonneg

private lemma competitiveRatio_dirac_le_add_Ioi {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {A r : ℝ} (hA : 0 < A) (hAr : A < r) :
    competitiveRatio Ψ (Measure.dirac r) ≤ A / r + (Ψ (Set.Ioi A)).toReal := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hr : 0 < r := hA.trans hAr
  have h_ae : ∀ᵐ p ∂Ψ,
      p * survival (Measure.dirac r) p ≤
        Set.indicator (Set.Iic A) (fun _ ↦ A) p + Set.indicator (Set.Ioi A) (fun _ ↦ r) p := by
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p _
    rw [survival_dirac]
    by_cases hpA : p ≤ A
    · have hpr : p ≤ r := hpA.trans hAr.le
      simp [Set.indicator, hpA, hpr, not_lt.2 hpA]
    · have hpA' : A < p := lt_of_not_ge hpA
      by_cases hpr : p ≤ r
      · simp [Set.indicator, hpA, hpA', hpr]
      · simp [Set.indicator, hpA, hpA', hpr, hr.le]
  have h_intL : Integrable (fun p : ℝ ↦ p * survival (Measure.dirac r) p) Ψ :=
    integrable_mul_survival hΨ (dirac_mem_mechSet hr.le) (integrable_dirac eNorm_lt_top)
  have h_int1 : Integrable (Set.indicator (Set.Iic A) (fun _ ↦ A)) Ψ :=
    (integrable_const A).indicator measurableSet_Iic
  have h_int2 : Integrable (Set.indicator (Set.Ioi A) (fun _ ↦ r)) Ψ :=
    (integrable_const r).indicator measurableSet_Ioi
  have h_rev :
      expectedRevenue Ψ (Measure.dirac r) ≤ A + r * (Ψ (Set.Ioi A)).toReal := by
    rw [expectedRevenue_def]
    calc
      ∫ p, p * survival (Measure.dirac r) p ∂Ψ
        ≤ ∫ p, (Set.indicator (Set.Iic A) (fun _ ↦ A) p +
            Set.indicator (Set.Ioi A) (fun _ ↦ r) p) ∂Ψ :=
          integral_mono_ae h_intL (h_int1.add h_int2) h_ae
      _ = (∫ p, Set.indicator (Set.Iic A) (fun _ ↦ A) p ∂Ψ) +
            (∫ p, Set.indicator (Set.Ioi A) (fun _ ↦ r) p ∂Ψ) :=
          integral_add h_int1 h_int2
      _ = A * (Ψ (Set.Iic A)).toReal + r * (Ψ (Set.Ioi A)).toReal := by
          rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
            setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
            measureReal_def, measureReal_def, mul_comm _ A, mul_comm _ r]
      _ ≤ A * 1 + r * (Ψ (Set.Ioi A)).toReal := by
          gcongr
          exact toReal_measure_le_one Ψ (Set.Iic A)
      _ = A + r * (Ψ (Set.Ioi A)).toReal := by rw [mul_one]
  rw [competitiveRatio_def, oracleOpt_dirac hr.le, div_le_iff₀ hr]
  calc
    expectedRevenue Ψ (Measure.dirac r) ≤ A + r * (Ψ (Set.Ioi A)).toReal := h_rev
    _ = (A / r + (Ψ (Set.Ioi A)).toReal) * r := by
        rw [add_mul, div_mul_cancel₀ _ hr.ne', mul_comm r]

/-- No pricing mechanism in $\mathcal{P}$ can guarantee a positive worst-case competitive ratio
against $\alpha$-strongly regular distributions with conversion rate $q = 1$ at $w > 0$
(`prop:qzerone`, case $q = 1$). -/
theorem worstCaseRatio_alphaRegular_one_eq_zero {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hw : 0 < w) :
    worstCaseRatio Ψ (alphaRegularDistSet α w {(1 : ℝ)}) = 0 := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hne : (alphaRegularDistSet α w {(1 : ℝ)}).Nonempty :=
    ⟨Measure.dirac (w + 1), dirac_mem_alphaRegularDistSet α w (by linarith) (by simp)⟩
  have hnonneg : 0 ≤ worstCaseRatio Ψ (alphaRegularDistSet α w {(1 : ℝ)}) :=
    worstCaseRatio_nonneg hΨ hne
  have hlt : ∀ ε > 0, worstCaseRatio Ψ (alphaRegularDistSet α w {(1 : ℝ)}) < ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((tendsto_survival_atTop_zero Ψ).eventually (Iio_mem_nhds (half_pos hε)))
    let A : ℝ := max (w + 1) M
    have hwA : w < A := lt_of_lt_of_le (lt_add_one w) (le_max_left _ _)
    have hA_pos : 0 < A := hw.trans hwA
    have hIoi : (Ψ (Set.Ioi A)).toReal < ε / 2 :=
      (toReal_measure_Ioi_le_survival Ψ A).trans_lt (hM A (le_max_right _ _))
    let r : ℝ := max (A + 1) (2 * A / ε + 1)
    have hAr : A < r := lt_of_lt_of_le (lt_add_one A) (le_max_left _ _)
    have hwr : w < r := hwA.trans hAr
    have hr_pos : 0 < r := hw.trans hwr
    have h2A : 2 * A / ε < r := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hAr_div : A / r < ε / 2 := by
      rw [div_lt_iff₀ hr_pos]
      rw [div_lt_iff₀ hε] at h2A
      linarith
    have hmem : Measure.dirac r ∈ alphaRegularDistSet α w {(1 : ℝ)} :=
      dirac_mem_alphaRegularDistSet α w hr_pos (by simp [hwr.le])
    calc
      worstCaseRatio Ψ (alphaRegularDistSet α w {(1 : ℝ)})
        ≤ competitiveRatio Ψ (Measure.dirac r) := worstCaseRatio_le hΨ hmem
      _ ≤ A / r + (Ψ (Set.Ioi A)).toReal :=
          competitiveRatio_dirac_le_add_Ioi hΨ hA_pos hAr
      _ < ε / 2 + ε / 2 := add_lt_add hAr_div hIoi
      _ = ε := add_halves ε
  by_contra! hne0
  exact (hlt _ (lt_of_le_of_ne hnonneg (Ne.symm hne0))).false

/-- Unified boundary impossibility result (`prop:qzerone`): for any $\Psi \in \mathcal{P}$,
$\alpha \in [0, 1]$, $w > 0$, and $q \in \{0, 1\}$,
$\inf_{F \in \mathcal{F}_\alpha(w, \{q\})} R(\Psi, F) = 0$. -/
theorem worstCaseRatio_alphaRegular_zero_or_one {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hw : 0 < w) (hq : q = 0 ∨ q = 1) :
    worstCaseRatio Ψ (alphaRegularDistSet α w {q}) = 0 := by
  rcases hq with rfl | rfl
  · exact worstCaseRatio_alphaRegular_zero_eq_zero hΨ hα0 hα1 hw
  · exact worstCaseRatio_alphaRegular_one_eq_zero hΨ hα0 hα1 hw

/-! ### General distribution class $\mathcal{G}(w, I)$ (`prop:generalclass`) -/

private def threePointMeasure (q w M : ℝ) (N : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 +
  ENNReal.ofReal (q - q / (N : ℝ)) • Measure.dirac w +
  ENNReal.ofReal (q / (N : ℝ)) • Measure.dirac ((N : ℝ) ^ 2 * M)

private lemma isProbabilityMeasure_threePointMeasure {q w M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N : ℕ} (hN : 2 ≤ N) :
    IsProbabilityMeasure (threePointMeasure q w M N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN
  have hqN : q / (N : ℝ) ≤ q := div_le_self hq0.le hN1
  refine ⟨?_⟩
  simp only [threePointMeasure, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.2 hq1.le) (sub_nonneg.2 hqN),
    ← ENNReal.ofReal_add (by linarith) (div_nonneg hq0.le hNpos.le)]
  norm_num

private lemma threePointMeasure_Iio_zero {q w M : ℝ} (hw : 0 < w) (hM : 0 < M)
    {N : ℕ} (hN : 2 ≤ N) :
    threePointMeasure q w M N (Set.Iio 0) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hR : 0 < (N : ℝ) ^ 2 * M := by positivity
  simp [threePointMeasure, Measure.dirac_apply' _ measurableSet_Iio, hw.not_gt, hR.not_gt]

private lemma integrable_id_threePointMeasure (q w M : ℝ) (N : ℕ) :
    Integrable id (threePointMeasure q w M N) := by
  have h0 : Integrable id (ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hw : Integrable id (ENNReal.ofReal (q - q / (N : ℝ)) • Measure.dirac w) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hR : Integrable id (ENNReal.ofReal (q / (N : ℝ)) • Measure.dirac ((N : ℝ) ^ 2 * M)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  exact (h0.add_measure hw).add_measure hR

private lemma integral_id_threePointMeasure_pos {q w M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hM : 0 < M) {N : ℕ} (hN : 2 ≤ N) :
    0 < ∫ v, v ∂(threePointMeasure q w M N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h0 : Integrable id (ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hw_int : Integrable id (ENNReal.ofReal (q - q / (N : ℝ)) • Measure.dirac w) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hR_int :
      Integrable id (ENNReal.ofReal (q / (N : ℝ)) • Measure.dirac ((N : ℝ) ^ 2 * M)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  change 0 < ∫ v, id v ∂(threePointMeasure q w M N)
  rw [threePointMeasure, integral_add_measure (h0.add_measure hw_int) hR_int,
    integral_add_measure h0 hw_int,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  have hqN : 0 ≤ q - q / (N : ℝ) := sub_nonneg.2 (div_le_self hq0.le (by linarith))
  have h1 : (ENNReal.ofReal (1 - q)).toReal = 1 - q := ENNReal.toReal_ofReal (sub_nonneg.2 hq1.le)
  have h2 : (ENNReal.ofReal (q - q / (N : ℝ))).toReal = q - q / (N : ℝ) :=
    ENNReal.toReal_ofReal hqN
  have h3 : (ENNReal.ofReal (q / (N : ℝ))).toReal = q / (N : ℝ) :=
    ENNReal.toReal_ofReal (div_nonneg hq0.le hNpos.le)
  simp only [id_eq, smul_eq_mul, h1, h2, h3, mul_zero, zero_add]
  have hterm1 : 0 ≤ (q - q / (N : ℝ)) * w := mul_nonneg hqN hw.le
  have hterm2 : 0 < (q / (N : ℝ)) * ((N : ℝ) ^ 2 * M) := by positivity
  linarith

private lemma survival_threePointMeasure {q w M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N : ℕ} (hN : 2 ≤ N) (v : ℝ) :
    survival (threePointMeasure q w M N) v =
      (1 - q) * (if v ≤ 0 then 1 else 0) +
      (q - q / (N : ℝ)) * (if v ≤ w then 1 else 0) +
      (q / (N : ℝ)) * (if v ≤ (N : ℝ) ^ 2 * M then 1 else 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN
  have hqN : 0 ≤ q - q / (N : ℝ) := sub_nonneg.2 (div_le_self hq0.le hN1)
  have hne0 : ENNReal.ofReal (1 - q) * Measure.dirac (0 : ℝ) (Set.Ici v) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
  have hnew : ENNReal.ofReal (q - q / (N : ℝ)) * Measure.dirac w (Set.Ici v) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
  have hneR :
      ENNReal.ofReal (q / (N : ℝ)) * Measure.dirac ((N : ℝ) ^ 2 * M) (Set.Ici v) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
  rw [survival_def, threePointMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hne0, hnew⟩) hneR,
    ENNReal.toReal_add hne0 hnew,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.2 hq1.le),
    ENNReal.toReal_ofReal hqN,
    ENNReal.toReal_ofReal (div_nonneg hq0.le hNpos.le),
    ← survival_def, ← survival_def, ← survival_def,
    survival_dirac, survival_dirac, survival_dirac]

private lemma lt_sq_mul_of_le {w M : ℝ} (hw : 0 < w) (hwM : w ≤ M) {N : ℕ} (hN : 2 ≤ N) :
    M < (N : ℝ) ^ 2 * M ∧ w < (N : ℝ) ^ 2 * M := by
  have hM : 0 < M := hw.trans_le hwM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hMR : M < (N : ℝ) ^ 2 * M := by nlinarith
  exact ⟨hMR, hwM.trans_lt hMR⟩

private lemma survival_threePointMeasure_of_Ioc {q w M v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hwM : w ≤ M) {N : ℕ} (hN : 2 ≤ N) (hv0 : 0 < v) (hvw : v ≤ w) :
    survival (threePointMeasure q w M N) v = q := by
  have hvR : v ≤ (N : ℝ) ^ 2 * M := hvw.trans (lt_sq_mul_of_le hw hwM hN).2.le
  rw [survival_threePointMeasure hq0 hq1 hN v]
  simp [hv0.not_ge, hvw, hvR]

private lemma survival_threePointMeasure_of_Ioc_upper {q w M v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) {N : ℕ} (hN : 2 ≤ N) (hwv : w < v) (hvR : v ≤ (N : ℝ) ^ 2 * M) :
    survival (threePointMeasure q w M N) v = q / (N : ℝ) := by
  have hv0 : 0 < v := hw.trans hwv
  rw [survival_threePointMeasure hq0 hq1 hN v]
  simp [hv0.not_ge, hwv.not_ge, hvR]

private lemma survival_threePointMeasure_of_gt {q w M v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hwM : w ≤ M) {N : ℕ} (hN : 2 ≤ N) (hRv : (N : ℝ) ^ 2 * M < v) :
    survival (threePointMeasure q w M N) v = 0 := by
  have hvR := (lt_sq_mul_of_le hw hwM hN).2.trans hRv
  have hv0 := hw.trans hvR
  rw [survival_threePointMeasure hq0 hq1 hN v]
  simp [hv0.not_ge, hvR.not_ge, hRv.not_ge]

private lemma threePointMeasure_mem_generalDistSet {q w M : ℝ} {I : Set ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hqI : q ∈ I) (hw : 0 < w) (hwM : w ≤ M) {N : ℕ} (hN : 2 ≤ N) :
    threePointMeasure q w M N ∈ generalDistSet w I := by
  have hM : 0 < M := hw.trans_le hwM
  have hm : threePointMeasure q w M N ∈ mechSet :=
    ⟨isProbabilityMeasure_threePointMeasure hq0 hq1 hN, threePointMeasure_Iio_zero hw hM hN⟩
  have hsurv : survival (threePointMeasure q w M N) w = q :=
    survival_threePointMeasure_of_Ioc hq0 hq1 hw hwM hN hw le_rfl
  rw [mem_generalDistSet_iff, isGeneralPricingDist_def]
  exact ⟨hm, integrable_id_threePointMeasure q w M N,
    integral_id_threePointMeasure_pos hq0 hq1 hw hM hN, by rwa [hsurv]⟩

private lemma oracleOpt_threePointMeasure {q w M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hw : 0 < w) (hwM : w ≤ M) {N : ℕ} (hN : 2 ≤ N) :
    oracleOpt (threePointMeasure q w M N) = q * (N : ℝ) * M := by
  have hM : 0 < M := hw.trans_le hwM
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN
  obtain ⟨hMR, hwR⟩ := lt_sq_mul_of_le hw hwM hN
  have hm : threePointMeasure q w M N ∈ mechSet :=
    ⟨isProbabilityMeasure_threePointMeasure hq0 hq1 hN, threePointMeasure_Iio_zero hw hM hN⟩
  refine le_antisymm ?_ ?_
  · rw [oracleOpt_def]
    refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
    rintro _ ⟨p, hp0, rfl⟩
    dsimp only
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp only [zero_mul]; positivity
    · by_cases hpw : p ≤ w
      · rw [survival_threePointMeasure_of_Ioc hq0 hq1 hw hwM hN hp_pos hpw]
        calc
          p * q ≤ w * q := mul_le_mul_of_nonneg_right hpw hq0.le
          _ ≤ M * q := mul_le_mul_of_nonneg_right hwM hq0.le
          _ ≤ ((N : ℝ) * M) * q := by gcongr; exact le_mul_of_one_le_left hM.le hN1
          _ = q * (N : ℝ) * M := by ring
      · have hwp : w < p := lt_of_not_ge hpw
        by_cases hpR : p ≤ (N : ℝ) ^ 2 * M
        · rw [survival_threePointMeasure_of_Ioc_upper hq0 hq1 hw hN hwp hpR]
          calc
            p * (q / (N : ℝ)) ≤ ((N : ℝ) ^ 2 * M) * (q / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hpR (div_nonneg hq0.le hNpos.le)
            _ = q * (N : ℝ) * M := by field_simp [hNpos.ne']
        · rw [survival_threePointMeasure_of_gt hq0 hq1 hw hwM hN (lt_of_not_ge hpR)]
          simp only [mul_zero]; positivity
  · have h_at_R := mul_survival_le_oracleOpt hm (integrable_id_threePointMeasure q w M N)
      (hw.trans hwR).le
    rw [survival_threePointMeasure_of_Ioc_upper hq0 hq1 hw hN hwR le_rfl] at h_at_R
    have heq : ((N : ℝ) ^ 2 * M) * (q / (N : ℝ)) = q * (N : ℝ) * M := by
      field_simp [hNpos.ne']
    rwa [heq] at h_at_R

private lemma competitiveRatio_threePointMeasure_le {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {q w M : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hw : 0 < w) (hwM : w ≤ M) {N : ℕ} (hN : 2 ≤ N) :
    competitiveRatio Ψ (threePointMeasure q w M N) ≤
      w / ((N : ℝ) * M) + 1 / (N : ℝ) ^ 2 + (Ψ (Set.Ioi M)).toReal := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  have hM : 0 < M := hw.trans_le hwM
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨hMR, hwR⟩ := lt_sq_mul_of_le hw hwM hN
  let μ := threePointMeasure q w M N
  let f1 : ℝ → ℝ := Set.indicator (Set.Ioc 0 w) (fun _ ↦ q * w)
  let f2 : ℝ → ℝ := Set.indicator (Set.Ioc w M) (fun _ ↦ q * M / (N : ℝ))
  let f3 : ℝ → ℝ := Set.indicator (Set.Ioi M) (fun _ ↦ q * (N : ℝ) * M)
  have h_ae : ∀ᵐ p ∂Ψ, p * survival μ p ≤ (f1 + f2 + f3) p := by
    filter_upwards [ae_nonneg_of_mem_mechSet hΨ] with p hp
    dsimp only [μ, Pi.add_apply]
    rcases eq_or_lt_of_le hp with rfl | hp_pos
    · have h0 : ¬(0 : ℝ) ∈ Set.Ioc w M := fun h ↦ absurd (hw.trans h.1) (lt_irrefl 0)
      have h1 : ¬(0 : ℝ) ∈ Set.Ioi M := fun h ↦ absurd (hM.trans h) (lt_irrefl 0)
      simp [f1, f2, f3, h0, h1]
    · by_cases hpw : p ≤ w
      · rw [survival_threePointMeasure_of_Ioc hq0 hq1 hw hwM hN hp_pos hpw]
        have h1 : 0 ≤ f2 p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
        have h2 : 0 ≤ f3 p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
        have hind : p * q ≤ f1 p := by
          dsimp only [f1]
          rw [Set.indicator_of_mem (⟨hp_pos, hpw⟩ : p ∈ Set.Ioc 0 w)]
          nlinarith
        linarith
      · have hwp : w < p := lt_of_not_ge hpw
        by_cases hpM : p ≤ M
        · rw [survival_threePointMeasure_of_Ioc_upper hq0 hq1 hw hN hwp (hpM.trans hMR.le)]
          have h1 : 0 ≤ f1 p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
          have h2 : 0 ≤ f3 p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
          have hind : p * (q / (N : ℝ)) ≤ f2 p := by
            dsimp only [f2]
            rw [Set.indicator_of_mem (⟨hwp, hpM⟩ : p ∈ Set.Ioc w M)]
            have : p * (q / (N : ℝ)) ≤ M * (q / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hpM (div_nonneg hq0.le hNpos.le)
            linarith [show M * (q / (N : ℝ)) = q * M / (N : ℝ) by ring]
          linarith
        · have hMp : M < p := lt_of_not_ge hpM
          have h1 : 0 ≤ f1 p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
          have h2 : 0 ≤ f2 p := Set.indicator_nonneg (fun _ _ ↦ by positivity) p
          have hind : p * survival (threePointMeasure q w M N) p ≤ f3 p := by
            dsimp only [f3]
            rw [Set.indicator_of_mem (hMp : p ∈ Set.Ioi M)]
            by_cases hpR : p ≤ (N : ℝ) ^ 2 * M
            · rw [survival_threePointMeasure_of_Ioc_upper hq0 hq1 hw hN hwp hpR]
              calc
                p * (q / (N : ℝ)) ≤ ((N : ℝ) ^ 2 * M) * (q / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hpR (div_nonneg hq0.le hNpos.le)
                _ = q * (N : ℝ) * M := by field_simp [hNpos.ne']
            · rw [survival_threePointMeasure_of_gt hq0 hq1 hw hwM hN (lt_of_not_ge hpR)]
              simp only [mul_zero]; positivity
          linarith
  have hm : μ ∈ mechSet :=
    ⟨isProbabilityMeasure_threePointMeasure hq0 hq1 hN, threePointMeasure_Iio_zero hw hM hN⟩
  have h_intL : Integrable (fun p : ℝ ↦ p * survival μ p) Ψ :=
    integrable_mul_survival hΨ hm (integrable_id_threePointMeasure q w M N)
  have h_int1 : Integrable f1 Ψ := (integrable_const _).indicator measurableSet_Ioc
  have h_int2 : Integrable f2 Ψ := (integrable_const _).indicator measurableSet_Ioc
  have h_int3 : Integrable f3 Ψ := (integrable_const _).indicator measurableSet_Ioi
  have h_rev :
      expectedRevenue Ψ μ ≤
        q * w + q * M / (N : ℝ) + q * (N : ℝ) * M * (Ψ (Set.Ioi M)).toReal := by
    rw [expectedRevenue_def]
    calc
      ∫ p, p * survival μ p ∂Ψ
        ≤ ∫ p, (f1 + f2 + f3) p ∂Ψ :=
          integral_mono_ae h_intL ((h_int1.add h_int2).add h_int3) h_ae
      _ = (∫ p, f1 p ∂Ψ) + (∫ p, f2 p ∂Ψ) + (∫ p, f3 p ∂Ψ) :=
          (integral_add (h_int1.add h_int2) h_int3).trans
            (congrArg (· + _) (integral_add h_int1 h_int2))
      _ = (q * w) * (Ψ (Set.Ioc 0 w)).toReal +
            (q * M / (N : ℝ)) * (Ψ (Set.Ioc w M)).toReal +
            (q * (N : ℝ) * M) * (Ψ (Set.Ioi M)).toReal := by
          dsimp only [f1, f2, f3]
          rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
            integral_indicator measurableSet_Ioi,
            setIntegral_const, setIntegral_const, setIntegral_const,
            smul_eq_mul, smul_eq_mul, smul_eq_mul,
            measureReal_def, measureReal_def, measureReal_def,
            mul_comm _ (q * w), mul_comm _ (q * M / (N : ℝ)), mul_comm _ (q * (N : ℝ) * M)]
      _ ≤ (q * w) * 1 + (q * M / (N : ℝ)) * 1 +
            (q * (N : ℝ) * M) * (Ψ (Set.Ioi M)).toReal := by
          have h1 : (q * w) * (Ψ (Set.Ioc 0 w)).toReal ≤ (q * w) * 1 :=
            mul_le_mul_of_nonneg_left (toReal_measure_le_one Ψ _) (by positivity)
          have h2 : (q * M / (N : ℝ)) * (Ψ (Set.Ioc w M)).toReal ≤ (q * M / (N : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left (toReal_measure_le_one Ψ _) (by positivity)
          linarith
      _ = q * w + q * M / (N : ℝ) + q * (N : ℝ) * M * (Ψ (Set.Ioi M)).toReal := by
          ring
  have hopt_pos : 0 < q * (N : ℝ) * M := by positivity
  rw [competitiveRatio_def, oracleOpt_threePointMeasure hq0 hq1 hw hwM hN, div_le_iff₀ hopt_pos]
  calc
    expectedRevenue Ψ μ ≤ q * w + q * M / (N : ℝ) + q * (N : ℝ) * M * (Ψ (Set.Ioi M)).toReal :=
      h_rev
    _ = (w / ((N : ℝ) * M) + 1 / (N : ℝ) ^ 2 + (Ψ (Set.Ioi M)).toReal) * (q * (N : ℝ) * M) := by
      field_simp [hq0.ne', hNpos.ne', hM.ne']

/-- No pricing mechanism in $\mathcal{P}$ can guarantee a positive worst-case competitive ratio
against the unrestricted nonparametric class $\mathcal{G}(w, I)$ whenever $w > 0$ and
$I \cap [0, 1]$ is nonempty (`prop:generalclass`). -/
theorem worstCaseRatio_generalDistSet_eq_zero {Ψ : Measure ℝ} (hΨ : Ψ ∈ mechSet)
    {w q : ℝ} (hw : 0 < w) {I : Set ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqI : q ∈ I) :
    worstCaseRatio Ψ (generalDistSet w I) = 0 := by
  have : IsProbabilityMeasure Ψ := hΨ.1
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hsub : alphaRegularDistSet 0 w {(0 : ℝ)} ⊆ generalDistSet w I :=
      (alphaRegularDistSet_mono_set (by simp [hqI])).trans
        (alphaRegularDistSet_subset_generalDistSet _ _ _)
    have hne : (alphaRegularDistSet 0 w {(0 : ℝ)}).Nonempty :=
      ⟨Measure.dirac (w / 2), dirac_mem_alphaRegularDistSet 0 w (half_pos hw)
        (by simp [(half_lt_self hw).not_ge])⟩
    have h1 := worstCaseRatio_antitone hΨ hne hsub
    rw [worstCaseRatio_alphaRegular_zero_eq_zero hΨ le_rfl zero_le_one hw] at h1
    exact le_antisymm h1 (worstCaseRatio_nonneg hΨ (hne.mono hsub))
  · rcases eq_or_lt_of_le hq1 with rfl | hq_lt1
    · have hsub : alphaRegularDistSet 0 w {(1 : ℝ)} ⊆ generalDistSet w I :=
        (alphaRegularDistSet_mono_set (by simp [hqI])).trans
          (alphaRegularDistSet_subset_generalDistSet _ _ _)
      have hne : (alphaRegularDistSet 0 w {(1 : ℝ)}).Nonempty :=
        ⟨Measure.dirac (w + 1), dirac_mem_alphaRegularDistSet 0 w (by linarith) (by simp)⟩
      have h1 := worstCaseRatio_antitone hΨ hne hsub
      rw [worstCaseRatio_alphaRegular_one_eq_zero hΨ le_rfl zero_le_one hw] at h1
      exact le_antisymm h1 (worstCaseRatio_nonneg hΨ (hne.mono hsub))
    · have hne : (generalDistSet w I).Nonempty :=
        ⟨threePointMeasure q w w 2,
          threePointMeasure_mem_generalDistSet hq_pos hq_lt1 hqI hw le_rfl le_rfl⟩
      have hnonneg : 0 ≤ worstCaseRatio Ψ (generalDistSet w I) :=
        worstCaseRatio_nonneg hΨ hne
      have hlt : ∀ ε > 0, worstCaseRatio Ψ (generalDistSet w I) < ε := by
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
          ((tendsto_survival_atTop_zero Ψ).eventually (Iio_mem_nhds (half_pos hε)))
        let M : ℝ := max w M₀
        have hwM : w ≤ M := le_max_left _ _
        have hM_pos : 0 < M := hw.trans_le hwM
        have hIoi : (Ψ (Set.Ioi M)).toReal < ε / 2 :=
          (toReal_measure_Ioi_le_survival Ψ M).trans_lt (hM₀ M (le_max_right _ _))
        obtain ⟨N, hN⟩ := exists_nat_gt (max (2 : ℝ) (4 / ε))
        have hN_gt2 : (2 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
        have hN_ge2 : 2 ≤ N := by exact_mod_cast hN_gt2.le
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hN_eps : 4 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
        have h2_div : 2 / (N : ℝ) < ε / 2 := by
          rw [div_lt_iff₀ hN_pos]
          rw [div_lt_iff₀ hε] at hN_eps
          linarith
        have hwNM : w / ((N : ℝ) * M) ≤ 1 / (N : ℝ) := by
          calc
            w / ((N : ℝ) * M) ≤ M / ((N : ℝ) * M) :=
              div_le_div_of_nonneg_right hwM (by positivity)
            _ = 1 / (N : ℝ) := by field_simp [hM_pos.ne']
        have hN2_le : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
          one_div_le_one_div_of_le hN_pos (by nlinarith)
        have hmem : threePointMeasure q w M N ∈ generalDistSet w I :=
          threePointMeasure_mem_generalDistSet hq_pos hq_lt1 hqI hw hwM hN_ge2
        calc
          worstCaseRatio Ψ (generalDistSet w I)
            ≤ competitiveRatio Ψ (threePointMeasure q w M N) := worstCaseRatio_le hΨ hmem
          _ ≤ w / ((N : ℝ) * M) + 1 / (N : ℝ) ^ 2 + (Ψ (Set.Ioi M)).toReal :=
              competitiveRatio_threePointMeasure_le hΨ hq_pos hq_lt1 hw hwM hN_ge2
          _ ≤ 1 / (N : ℝ) + 1 / (N : ℝ) + (Ψ (Set.Ioi M)).toReal := by gcongr
          _ = 2 / (N : ℝ) + (Ψ (Set.Ioi M)).toReal := by ring
          _ < ε / 2 + ε / 2 := add_lt_add h2_div hIoi
          _ = ε := add_halves ε
      by_contra! hne0
      exact (hlt _ (lt_of_le_of_ne hnonneg (Ne.symm hne0))).false

end Papers.arxiv_2103_05611
