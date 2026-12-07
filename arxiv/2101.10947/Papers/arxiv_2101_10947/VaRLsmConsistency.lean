module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.VaRConvergence
public import Papers.arxiv_2101_10947.SimulationConsistency

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.Integration

/-!
# LSM Sample Consistency for Conditional Value-at-Risk Cost-of-Capital (`arXiv:2101.10947v2`)

This module formalizes the VaR-specific LSM parameter continuity and Monte Carlo sample
consistency theorems in Section 3.2 of `arXiv:2101.10947v2`:
- **Lemma 8 and Remark 5**:
  `tendstoInMeasure_condCostOfCapitalVaR_linear_comb` and
  `tendstoInMeasure_condCostOfCapitalVaR_cashflow_plus_linear_comb`, establishing convergence in
  probability $\|\phi_{t,\alpha}(L_{t+1} + \beta^\top \mathbf{\Phi}_{t+1,N}) -
  \phi_{t,\alpha}(L_{t+1} + \beta_n^\top \mathbf{\Phi}_{t+1,N})\|_2 \xrightarrow{\mathbb{P}} 0$
  whenever $\beta_n \xrightarrow{\mathbb{P}} \beta$.
- **Theorem 3**:
  `tendstoInMeasure_condL2Norm_idealLsmValue_var_sub_lsmValue` and
  `tendstoInMeasure_condL2Norm_idealLsmValue_var_sub_lsmValue_byStep` (with constant-$S_0$
  companion `tendstoInMeasure_condL2Norm_idealLsmValue_var_const_init` in
  `ConstInitConsistency.lean`), establishing simulation consistency
  $\|\widehat{V}_{N,t,\alpha}(L) - \widehat{V}^{(M)}_{N,t,\alpha}(L)\|_2
  \xrightarrow{\mathbb{P}} 0$ as $M \to \infty$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2101_10947

section PrivateVaRLsmHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_memLp_two'' {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma integrable_finset_sum'' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [h]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum'' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [h]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma condExp_finset_sum'' {ι : Type*} {P : Measure Ω} {m : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    P[∑ i ∈ s, f i | m] =ᵐ[P] ∑ i ∈ s, P[f i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h2 : Integrable (∑ i ∈ s, f i) P := by
      simpa only [Finset.sum_fn] using
        integrable_finset_sum'' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    filter_upwards [condExp_add (hf a (Finset.mem_insert_self a s)) h2 m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hih
    simp only [Pi.add_apply] at hadd ⊢; rw [hadd, hih]

private lemma integral_finset_sum'' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum'' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma condExp_norm_memLp_two (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    MemLp (P[fun ω' ↦ |Z ω'| | mHt]) 2 P := by
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
    (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hjensen := hcvx.map_condExp_le (μ := P) hm hcont (ae_of_all P fun _ ↦ abs_nonneg _)
    isClosed_Ici (hZ.abs.integrable one_le_two)
    (by simpa [Function.comp_def, sq_abs] using integrable_sq_of_memLp_two'' hZ)
  refine (memLp_two_iff_integrable_sq
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono hm)).mpr ?_
  refine (integrable_condExp (μ := P) (m := mHt) (f := fun ω' ↦ |Z ω'| ^ 2)).mono'
    ((stronglyMeasurable_condExp.aestronglyMeasurable.mono hm).pow 2) ?_
  filter_upwards [hjensen] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [Function.comp_def, sq_abs] using hω

private lemma markov_nonneg_sq_le' {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) P) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, (f ω) ^ 2 ∂P) / c ^ 2) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (f ω) ^ 2 := ae_of_all P fun _ ↦ sq_nonneg _
  have hsub : {ω | c ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal ((f ω) ^ 2)} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs (f ω)]
    exact sq_le_sq.mpr (by rw [abs_of_pos hc, abs_abs]; exact hω)
  have hlint :
      ENNReal.ofReal (c ^ 2) * P {ω | ENNReal.ofReal (c ^ 2) ≤ ENNReal.ofReal ((f ω) ^ 2)} ≤
        ∫⁻ ω, ENNReal.ofReal ((f ω) ^ 2) ∂P :=
    mul_meas_ge_le_lintegral₀ hf.aemeasurable.ennreal_ofReal (ENNReal.ofReal (c ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnonneg] at hlint
  rw [ENNReal.ofReal_div_of_pos hc2,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc2).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans hlint

private lemma tendstoInMeasure_of_tendsto_integral_sq' {P : Measure Ω} [IsProbabilityMeasure P]
    {mH0 : MeasurableSpace Ω} (hm : mH0 ≤ m0) {Zn : ℕ → Ω → ℝ}
    (htend : Tendsto (fun n ↦ ∫ ω, (Zn n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ condL2Norm P mH0 (Zn n)) atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hmarkov : ∀ n : ℕ, P {ω | ε ≤ dist (condL2Norm P mH0 (Zn n) ω) 0} ≤
      ENNReal.ofReal ((∫ ω, (Zn n ω) ^ 2 ∂P) / ε ^ 2) := by
    intro n
    have hint : Integrable (fun ω ↦ (condL2Norm P mH0 (Zn n) ω) ^ 2) P :=
      integrable_condExp.congr sq_condL2Norm_ae_eq.symm
    have hset : {ω | ε ≤ dist (condL2Norm P mH0 (Zn n) ω) 0} =
        {ω | ε ≤ |condL2Norm P mH0 (Zn n) ω|} := by
      ext ω; simp
    rw [hset]
    calc P {ω | ε ≤ |condL2Norm P mH0 (Zn n) ω|}
        ≤ ENNReal.ofReal ((∫ ω, (condL2Norm P mH0 (Zn n) ω) ^ 2 ∂P) / ε ^ 2) :=
          markov_nonneg_sq_le' hint hε
      _ = ENNReal.ofReal ((∫ ω, (Zn n ω) ^ 2 ∂P) / ε ^ 2) := by
          rw [integral_sq_condL2Norm_eq hm]
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((∫ ω, (Zn n ω) ^ 2 ∂P) / ε ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (htend.div_const (ε ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hmarkov

private lemma tendsto_integral_sq_of_tendstoInMeasure_ae_const' {P : Measure Ω}
    [IsProbabilityMeasure P] {mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0) {Zn : ℕ → Ω → ℝ}
    (hconst_all : ∀ n, condL2Norm P mH0 (Zn n) =ᵐ[P] fun _ ↦ Real.sqrt (∫ ω, (Zn n ω) ^ 2 ∂P))
    (hmeas : TendstoInMeasure P (fun n ↦ condL2Norm P mH0 (Zn n)) atTop 0) :
    Tendsto (fun n ↦ ∫ ω, (Zn n ω) ^ 2 ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsqrt_pos : 0 < Real.sqrt (ε / 2) := Real.sqrt_pos.mpr (half_pos hε)
  rw [tendstoInMeasure_iff_dist] at hmeas
  have hlt1 : (0 : ℝ≥0∞) < 1 := zero_lt_one
  obtain ⟨N0, hN0⟩ := ((hmeas (Real.sqrt (ε / 2)) hsqrt_pos).eventually
    (eventually_lt_nhds hlt1)).exists_forall_of_atTop
  refine ⟨N0, fun n hn ↦ ?_⟩
  have hconst := hconst_all n
  have hlt_one : P {ω | Real.sqrt (ε / 2) ≤ dist (condL2Norm P mH0 (Zn n) ω) 0} < 1 := hN0 n hn
  have hex : ∃ ω : Ω, Real.sqrt (∫ ω', (Zn n ω') ^ 2 ∂P) < Real.sqrt (ε / 2) := by
    by_contra hnot
    push Not at hnot
    have hae : ∀ᵐ ω ∂P, Real.sqrt (ε / 2) ≤ dist (condL2Norm P mH0 (Zn n) ω) 0 := by
      filter_upwards [hconst] with ω hω
      simp only [Real.dist_eq, sub_zero, hω, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hnot ω
    have hcompl : P {ω | Real.sqrt (ε / 2) ≤ dist (condL2Norm P mH0 (Zn n) ω) 0}ᶜ = 0 :=
      ae_iff.mp hae
    have hmeas_set :
        @MeasurableSet Ω m0 {ω | Real.sqrt (ε / 2) ≤ dist (condL2Norm P mH0 (Zn n) ω) 0} := by
      have hset : {ω | Real.sqrt (ε / 2) ≤ dist (condL2Norm P mH0 (Zn n) ω) 0} =
          {ω | Real.sqrt (ε / 2) ≤ ‖condL2Norm P mH0 (Zn n) ω‖} := by
        ext ω
        simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, Real.norm_eq_abs]
      rw [hset]
      exact hmH0 _ ((stronglyMeasurable_condL2Norm P mH0 (Zn n)).measurable.norm measurableSet_Ici)
    have hprob1 : P {ω | Real.sqrt (ε / 2) ≤ dist (condL2Norm P mH0 (Zn n) ω) 0} = 1 :=
      (prob_compl_eq_zero_iff (μ := P) hmeas_set).mp hcompl
    rw [hprob1] at hlt_one
    exact lt_irrefl _ hlt_one
  obtain ⟨_, hlt_sqrt⟩ := hex
  have hint_nonneg : 0 ≤ ∫ ω, (Zn n ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hsq_lt : ∫ ω, (Zn n ω) ^ 2 ∂P < ε / 2 := by
    have hsq1 : (Real.sqrt (∫ ω', (Zn n ω') ^ 2 ∂P)) ^ 2 < (Real.sqrt (ε / 2)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (∫ ω', (Zn n ω') ^ 2 ∂P)]
    rwa [Real.sq_sqrt hint_nonneg, Real.sq_sqrt (half_pos hε).le] at hsq1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
  linarith

private lemma condExp_ae_eq_of_eqOn {P : Measure Ω}
    {m : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[m] A) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (heq : ∀ᵐ ω ∂P, ω ∈ A → f ω = g ω) :
    ∀ᵐ ω ∂P, ω ∈ A → P[f | m] ω = P[g | m] ω := by
  have hind_ae : A.indicator f =ᵐ[P] A.indicator g := by
    filter_upwards [heq] with ω hω
    by_cases hmem : ω ∈ A
    · simp [Set.indicator, hmem, hω hmem]
    · simp [Set.indicator, hmem]
  have h1 := condExp_indicator (μ := P) (m := m) hf hA
  have h2 := condExp_indicator (μ := P) (m := m) hg hA
  have hce_congr : P[A.indicator f | m] =ᵐ[P] P[A.indicator g | m] := condExp_congr_ae hind_ae
  filter_upwards [h1, h2, hce_congr] with ω hω1 hω2 hω3 hmem
  have h3 : A.indicator (P[f | m]) ω = A.indicator (P[g | m]) ω :=
    hω1.symm.trans (hω3.trans hω2)
  simpa [Set.indicator, hmem] using h3

private lemma condQuantile_ae_eq_of_eqOn {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {A : Set Ω} (hA : MeasurableSet[mHt] A) {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : AEMeasurable Y₁ P) (hY₂ : AEMeasurable Y₂ P)
    (heq : ∀ ω ∈ A, Y₁ ω = Y₂ ω) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ω ∈ A → condQuantile P mHt Y₁ p ω = condQuantile P mHt Y₂ p ω := by
  let Y₁' : Ω → ℝ := hY₁.mk Y₁
  let Y₂' : Ω → ℝ := hY₂.mk Y₂
  have hY₁'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y₁' := hY₁.measurable_mk
  have hY₂'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y₂' := hY₂.measurable_mk
  have hlaw1 : condLaw P mHt Y₁ = condLaw P mHt Y₁' := condLaw_congr_ae P mHt hY₁.ae_eq_mk
  have hlaw2 : condLaw P mHt Y₂ = condLaw P mHt Y₂' := condLaw_congr_ae P mHt hY₂.ae_eq_mk
  have hY'_eq : ∀ᵐ ω ∂P, ω ∈ A → Y₁' ω = Y₂' ω := by
    filter_upwards [hY₁.ae_eq_mk, hY₂.ae_eq_mk] with ω h1 h2 hmem
    dsimp [Y₁', Y₂']
    rw [← h1, ← h2, heq ω hmem]
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P, ω ∈ A →
      cdf (condLaw P mHt Y₁' ω) (q : ℝ) = cdf (condLaw P mHt Y₂' ω) (q : ℝ) := by
    intro q
    have hdis1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hY₁'_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hdis2 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hY₂'_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    have hce_eq := condExp_ae_eq_of_eqOn (m := mHt) hA
      ((integrable_const (1 : ℝ)).indicator (hY₁'_meas (measurableSet_Iic (a := (q : ℝ)))))
      ((integrable_const (1 : ℝ)).indicator (hY₂'_meas (measurableSet_Iic (a := (q : ℝ)))))
      (by
        filter_upwards [hY'_eq] with ω hω hmem
        simp only [Set.indicator, Set.mem_preimage, Set.mem_Iic]
        rw [hω hmem])
    filter_upwards [hdis1, hdis2, hce_eq] with ω h1 h2 h3 hmem
    simp only [MeasurableSpace.comap_id, id_eq] at h1 h2
    rw [cdf_eq_real, cdf_eq_real, condLaw_def, condLaw_def, h1, h2, h3 hmem]
  have hall_q : ∀ᵐ ω ∂P, ω ∈ A → ∀ q : ℚ,
      cdf (condLaw P mHt Y₁' ω) (q : ℝ) = cdf (condLaw P mHt Y₂' ω) (q : ℝ) := by
    have hall := ae_all_iff.mpr hrat
    filter_upwards [hall] with ω hω hmem q
    exact hω q hmem
  filter_upwards [hall_q] with ω hω hmem
  rw [condQuantile_def, condQuantile_def, hlaw1, hlaw2]
  have hq_rat : ∀ q : ℚ,
      ((condLaw P mHt Y₁') ω).quantile p ≤ (q : ℝ) ↔
        ((condLaw P mHt Y₂') ω).quantile p ≤ (q : ℝ) := by
    intro q
    rw [Measure.quantile_le_iff _ hp.1 hp.2, Measure.quantile_le_iff _ hp.1 hp.2, hω hmem q]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_rat_imp_le fun q hq ↦ ?_
    exact (hq_rat q).mpr hq.le
  · refine le_of_forall_lt_rat_imp_le fun q hq ↦ ?_
    exact (hq_rat q).mp hq.le

private lemma condCostOfCapitalVaR_ae_eq_of_eqOn {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) (η : ℝ)
    {A : Set Ω} (hA : MeasurableSet[mHt] A) {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P)
    (heq : ∀ ω ∈ A, Y₁ ω = Y₂ ω) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ω ∈ A →
      condCostOfCapitalVaR P mHt η α Y₁ ω = condCostOfCapitalVaR P mHt η α Y₂ ω := by
  have hR_eq := condQuantile_ae_eq_of_eqOn hm hA hY₁.aemeasurable hY₂.aemeasurable heq
    (p := 1 - α) ⟨by linarith [hα.1, hα.2], by linarith [hα.1, hα.2]⟩
  have hR₁_L2 : MemLp (condVaR P mHt (-Y₁) α) 2 P := (condVaR_neg_inCondL2 P hm hY₁ hα).2
  have hR₂_L2 : MemLp (condVaR P mHt (-Y₂) α) 2 P := (condVaR_neg_inCondL2 P hm hY₂ hα).2
  have hce_eq := condExp_ae_eq_of_eqOn (m := mHt) hA
    (((hR₁_L2.sub hY₁).sup (MemLp.zero)).integrable one_le_two)
    (((hR₂_L2.sub hY₂).sup (MemLp.zero)).integrable one_le_two)
    (by
      filter_upwards [hR_eq] with ω hω hmem
      dsimp only [Pi.sup_apply, Pi.sub_apply]
      rw [condVaR_neg, condVaR_neg, hω hmem, heq ω hmem])
  filter_upwards [hR_eq, hce_eq] with ω h1 h2 hmem
  simp only [condCostOfCapitalVaR_def, condVaR_neg]
  rw [h1 hmem]
  have h2' : P[fun ω' ↦ max (condVaR P mHt (-Y₁) α ω' - Y₁ ω') 0 | mHt] ω =
      P[fun ω' ↦ max (condVaR P mHt (-Y₂) α ω' - Y₂ ω') 0 | mHt] ω := h2 hmem
  simp only [condVaR_neg] at h2'
  rw [h2']

private lemma condL2Norm_ae_eq_of_eqOn {P : Measure Ω}
    {mH0 : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[mH0] A) {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (heq : ∀ᵐ ω ∂P, ω ∈ A → f ω = g ω) :
    ∀ᵐ ω ∂P, ω ∈ A → condL2Norm P mH0 f ω = condL2Norm P mH0 g ω := by
  have hce := condExp_ae_eq_of_eqOn (m := mH0) hA
    (integrable_sq_of_memLp_two'' hf) (integrable_sq_of_memLp_two'' hg)
    (by filter_upwards [heq] with ω hω hmem; rw [hω hmem])
  filter_upwards [hce] with ω hω hmem
  simp only [condL2Norm_apply]
  rw [hω hmem]

end PrivateVaRLsmHelpers

section VaRLsmConsistencyTheorems

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Remark 5 (extended cash-flow + basis form)**:
if $\beta_n \xrightarrow{\mathbb{P}} \beta$ (`\mathcal{H}_0`-measurable estimators) and
$u \mapsto \mathrm{VaR}_{t,u}(-L_{t+1} - \beta^\top \mathbf{\Phi}_{t+1,N})$ is a.s. continuous
at $u = \alpha$, then
$$\big\|\phi_{t,\alpha}(L_{t+1} + \beta^\top \mathbf{\Phi}_{t+1,N}) -
  \phi_{t,\alpha}(L_{t+1} + \beta_n^\top \mathbf{\Phi}_{t+1,N})\big\|_2
  \xrightarrow{\mathbb{P}} 0.$$ -/
theorem tendstoInMeasure_condCostOfCapitalVaR_cashflow_plus_linear_comb {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {mHt mH0 : MeasurableSpace Ω} (hm0t : mH0 ≤ mHt) (hmHt : mHt ≤ m0)
    {η : ℝ} (hη : 0 ≤ η) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (N : ℕ) (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (Lt1 : Ω → ℝ) (hL : MemLp Lt1 2 P)
    (hbasis : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (β : Fin (N + 1) → ℝ) (β_n : ℕ → Ω → Fin (N + 1) → ℝ)
    (hβ_meas : ∀ n (j : Fin (N + 1)), StronglyMeasurable[mH0] (fun ω ↦ β_n n ω j))
    (hXn_L2 : ∀ n : ℕ,
      MemLp (fun ω ↦ Lt1 ω + ∑ j : Fin (N + 1), β_n n ω j * basisVec Φt N (St ω) j) 2 P)
    (hβ_conv : ∀ j : Fin (N + 1),
      TendstoInMeasure P (fun n ↦ fun ω ↦ β_n n ω j) atTop (fun _ ↦ β j))
    (hcont : ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P mHt
          (-(fun ω' ↦ Lt1 ω' + ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω') j)) u ω) α) :
    TendstoInMeasure P
      (fun n : ℕ ↦ condL2Norm P mH0
        (condCostOfCapitalVaR P mHt η α
            (fun ω ↦ Lt1 ω + ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω) j) -
          condCostOfCapitalVaR P mHt η α
            (fun ω ↦ Lt1 ω + ∑ j : Fin (N + 1), β_n n ω j * basisVec Φt N (St ω) j)))
      atTop 0 := by
  let X : Ω → ℝ := fun ω ↦ Lt1 ω + ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω) j
  let Xn : ℕ → Ω → ℝ := fun n ω ↦ Lt1 ω + ∑ j : Fin (N + 1), β_n n ω j * basisVec Φt N (St ω) j
  have hX_L2 : MemLp X 2 P :=
    hL.add (memLp_finset_sum'' Finset.univ fun j _ ↦ (hbasis j).const_mul (β j))
  have hφX_L2 : MemLp (condCostOfCapitalVaR P mHt η α X) 2 P :=
    (condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2 hα).2
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  simp only [Pi.zero_apply]
  rw [ENNReal.tendsto_atTop_zero]
  intro γ hγ
  by_cases hγ_top : γ = ⊤
  · subst hγ_top; exact ⟨0, fun _ _ ↦ le_top⟩
  have hγ_pos : 0 < γ.toReal := ENNReal.toReal_pos hγ.ne' hγ_top
  let δmax : ℝ := min (min (α / 2) ((1 - α) / 2)) (1 / 4)
  have hδmax_pos : 0 < δmax := by
    dsimp [δmax]
    exact lt_min (lt_min (half_pos hα.1) (half_pos (sub_pos.mpr hα.2))) (by norm_num)
  have hδmax_lt1 : δmax < α :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hα.1))
  have hδmax_lt2 : δmax < 1 - α :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hα.2)))
  let δSeq : ℕ → ℝ := fun k ↦ δmax / ((k : ℝ) + 1)
  have hδSeq_pos : ∀ k, 0 < δSeq k := fun k ↦ div_pos hδmax_pos (by positivity)
  have hδSeq_le : ∀ k, δSeq k ≤ δmax := fun k ↦
    div_le_self hδmax_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdom_L2 : MemLp (fun ω ↦ condCostOfCapitalVaR P mHt η (α - δmax) X ω -
      condCostOfCapitalVaR P mHt η (α + δmax) X ω) 2 P :=
    (condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2 ⟨by linarith, by linarith⟩).2.sub
      (condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2 ⟨by linarith, by linarith⟩).2
  have hband_tendsto :
      Tendsto (fun k : ℕ ↦
        ∫ ω, (condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
          condCostOfCapitalVaR P mHt η (α + δSeq k) X ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
    have hdom_zero :
        Tendsto (fun k : ℕ ↦
          ∫ ω, (condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω) ^ 2 ∂P)
          atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ (condCostOfCapitalVaR P mHt η (α - δmax) X ω -
          condCostOfCapitalVaR P mHt η (α + δmax) X ω) ^ 2)
        (fun k ↦ (integrable_sq_of_memLp_two''
          ((condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2
            ⟨by linarith [hδSeq_pos k, hδSeq_le k],
              by linarith [hδSeq_pos k, hδSeq_le k]⟩).2.sub
           (condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2
            ⟨by linarith [hδSeq_pos k, hδSeq_le k],
              by linarith [hδSeq_pos k, hδSeq_le k]⟩).2)).aestronglyMeasurable)
        (integrable_sq_of_memLp_two'' hdom_L2) ?_ ?_
      · intro k
        have hk_pos := hδSeq_pos k
        have hk_le := hδSeq_le k
        have h1 := condCostOfCapitalVaR_antitone_alpha P hmHt hη (hX_L2.integrable one_le_two)
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : α - δmax ≤ α - δSeq k)
        have h2 := condCostOfCapitalVaR_antitone_alpha P hmHt hη (hX_L2.integrable one_le_two)
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : α - δSeq k ≤ α + δSeq k)
        have h3 := condCostOfCapitalVaR_antitone_alpha P hmHt hη (hX_L2.integrable one_le_two)
          ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith : α + δSeq k ≤ α + δmax)
        filter_upwards [h1, h2, h3] with ω ha hb hc
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          linarith)
      · have hX_int := hX_L2.integrable one_le_two
        have h_all_anti : ∀ᵐ ω ∂P, ∀ k : ℕ,
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω ≤
              condCostOfCapitalVaR P mHt η (α - δSeq k) X ω := by
          rw [ae_all_iff]; intro k
          have hk_pos := hδSeq_pos k
          have hk_le := hδSeq_le k
          exact condCostOfCapitalVaR_antitone_alpha P hmHt hη hX_int
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have h_all_ce_mono : ∀ᵐ ω ∂P, ∀ k : ℕ,
            P[fun ω' ↦ max (condVaR P mHt (-X) (α + δSeq k) ω' - X ω') 0 | mHt] ω ≤
              P[fun ω' ↦ max (condVaR P mHt (-X) (α - δSeq k) ω' - X ω') 0 | mHt] ω := by
          rw [ae_all_iff]; intro k
          have hk_pos := hδSeq_pos k
          have hk_le := hδSeq_le k
          have hR1 := condVaR_neg_inCondL2 P hmHt hX_L2 (β := α + δSeq k) ⟨by linarith, by linarith⟩
          have hR2 := condVaR_neg_inCondL2 P hmHt hX_L2 (β := α - δSeq k) ⟨by linarith, by linarith⟩
          refine condExp_mono (m := mHt)
            (((hR1.2.integrable one_le_two).sub hX_int).sup (integrable_const 0))
            (((hR2.2.integrable one_le_two).sub hX_int).sup (integrable_const 0))
            (ae_of_all P fun ω' ↦ ?_)
          have hleR := condVaR_neg_antitone_alpha P mHt X
            (α₁ := α - δSeq k) (α₂ := α + δSeq k)
            ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) ω'
          exact max_le_max_right 0 (sub_le_sub_right hleR _)
        filter_upwards [hcont, h_all_anti, h_all_ce_mono] with ω hcont_ω hanti_ω hce_ω
        have hδSeq_zero : Tendsto δSeq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim_plus : Tendsto (fun k ↦ condVaR P mHt (-X) (α + δSeq k) ω) atTop
            (𝓝 (condVaR P mHt (-X) α ω)) :=
          hcont_ω.tendsto.comp (by simpa using tendsto_const_nhds.add hδSeq_zero)
        have hlim_minus : Tendsto (fun k ↦ condVaR P mHt (-X) (α - δSeq k) ω) atTop
            (𝓝 (condVaR P mHt (-X) α ω)) :=
          hcont_ω.tendsto.comp (by simpa using tendsto_const_nhds.sub hδSeq_zero)
        have hvar_diff : Tendsto (fun k ↦
            condVaR P mHt (-X) (α - δSeq k) ω - condVaR P mHt (-X) (α + δSeq k) ω) atTop (𝓝 0) := by
          simpa using hlim_minus.sub hlim_plus
        have hsq_tendsto : Tendsto (fun k ↦
            (condVaR P mHt (-X) (α - δSeq k) ω - condVaR P mHt (-X) (α + δSeq k) ω) ^ 2)
            atTop (𝓝 0) := by
          simpa using hvar_diff.pow 2
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsq_tendsto
        have hk_pos := hδSeq_pos k
        have hk_le := hδSeq_le k
        have hphi_nonneg : 0 ≤ condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω := sub_nonneg.mpr (hanti_ω k)
        have hphi_le : condCostOfCapitalVaR P mHt η (α - δSeq k) X ω -
            condCostOfCapitalVaR P mHt η (α + δSeq k) X ω ≤
            condVaR P mHt (-X) (α - δSeq k) ω - condVaR P mHt (-X) (α + δSeq k) ω := by
          simp only [condCostOfCapitalVaR_def]
          have hce_diff : 0 ≤ (1 / (1 + η)) *
              (P[fun ω' ↦ max (condVaR P mHt (-X) (α - δSeq k) ω' - X ω') 0 | mHt] ω -
               P[fun ω' ↦ max (condVaR P mHt (-X) (α + δSeq k) ω' - X ω') 0 | mHt] ω) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr (hce_ω k))
          linarith
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg hphi_nonneg, abs_of_nonneg (hphi_nonneg.trans hphi_le)]
          exact hphi_le)
    simpa using hdom_zero
  let targetBand : ℝ := (ε / 2) ^ 2 * (γ.toReal / 2)
  have htargetBand_pos : 0 < targetBand := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hband_tendsto targetBand htargetBand_pos
  let δ₀ : ℝ := δSeq K
  have hδ₀_pos : 0 < δ₀ := hδSeq_pos K
  have hδ₀_lt1 : δ₀ < α := (hδSeq_le K).trans_lt hδmax_lt1
  have hδ₀_lt2 : δ₀ < 1 - α := (hδSeq_le K).trans_lt hδmax_lt2
  let Dband : Ω → ℝ := fun ω ↦ condCostOfCapitalVaR P mHt η (α - δ₀) X ω -
    condCostOfCapitalVaR P mHt η (α + δ₀) X ω
  have hDband_L2 : MemLp Dband 2 P :=
    (condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2 ⟨by linarith, by linarith⟩).2.sub
      (condCostOfCapitalVaR_inCondL2 P hmHt η hX_L2 ⟨by linarith, by linarith⟩).2
  have hDband_int_lt : ∫ ω, (Dband ω) ^ 2 ∂P < targetBand := by
    have h := hK K le_rfl
    have hnonneg : 0 ≤ ∫ ω, (Dband ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h
  have hmarkov_band : P {ω | ε / 2 ≤ condL2Norm P mH0 Dband ω} ≤ γ / 2 := by
    have hint : Integrable (fun ω ↦ (condL2Norm P mH0 Dband ω) ^ 2) P :=
      integrable_condExp.congr sq_condL2Norm_ae_eq.symm
    have hset : {ω | ε / 2 ≤ condL2Norm P mH0 Dband ω} =
        {ω | ε / 2 ≤ |condL2Norm P mH0 Dband ω|} := by
      ext ω
      simp only [mem_ofPred_eq, abs_of_nonneg (condL2Norm_nonneg _ _ _ _)]
    rw [hset]
    have hm := markov_nonneg_sq_le' hint (half_pos hε)
    rw [integral_sq_condL2Norm_eq (hm0t.trans hmHt)] at hm
    refine hm.trans ?_
    have hdiv_le : (∫ ω, (Dband ω) ^ 2 ∂P) / (ε / 2) ^ 2 ≤ γ.toReal / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      dsimp [targetBand] at hDband_int_lt
      nlinarith
    calc ENNReal.ofReal ((∫ ω, (Dband ω) ^ 2 ∂P) / (ε / 2) ^ 2)
        ≤ ENNReal.ofReal (γ.toReal / 2) := ENNReal.ofReal_le_ofReal hdiv_le
      _ = γ / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hγ_top]; norm_num
  let S_basis : Ω → ℝ := fun ω ↦
    ∑ j : Fin (N + 1), P[fun ω' ↦ |basisVec Φt N (St ω') j| | mHt] ω
  have hS_basis_L2 : MemLp S_basis 2 P :=
    memLp_finset_sum'' Finset.univ fun j _ ↦ condExp_norm_memLp_two P hmHt (hbasis j)
  let I_basis : ℝ := (∫ ω, (S_basis ω) ^ 2 ∂P) + 1
  have hI_basis_pos : 0 < I_basis := by
    dsimp [I_basis]
    linarith [integral_nonneg (μ := P) (f := fun ω ↦ (S_basis ω) ^ 2) fun _ ↦ sq_nonneg _]
  let r : ℝ := (δ₀ / 2) * Real.sqrt (((ε / 2) ^ 2 * (γ.toReal / 4)) / I_basis)
  have hr_pos : 0 < r := by
    dsimp [r]
    exact mul_pos (half_pos hδ₀_pos) (Real.sqrt_pos.mpr (by positivity))
  have hmarkov_basis : P {ω | ε / 2 ≤ (2 * r / δ₀) * condL2Norm P mH0 S_basis ω} ≤ γ / 4 := by
    have hcoeff_pos : 0 < 2 * r / δ₀ := by positivity
    have hint : Integrable (fun ω ↦ (condL2Norm P mH0 S_basis ω) ^ 2) P :=
      integrable_condExp.congr sq_condL2Norm_ae_eq.symm
    have hset : {ω | ε / 2 ≤ (2 * r / δ₀) * condL2Norm P mH0 S_basis ω} =
        {ω | (ε / 2) / (2 * r / δ₀) ≤ |condL2Norm P mH0 S_basis ω|} := by
      ext ω
      simp only [mem_ofPred_eq, abs_of_nonneg (condL2Norm_nonneg _ _ _ _)]
      exact ⟨fun h ↦ (div_le_iff₀ hcoeff_pos).mpr (by linarith),
        fun h ↦ by have := (div_le_iff₀ hcoeff_pos).mp h; linarith⟩
    rw [hset]
    have hm := markov_nonneg_sq_le' hint (div_pos (half_pos hε) hcoeff_pos)
    rw [integral_sq_condL2Norm_eq (hm0t.trans hmHt)] at hm
    refine hm.trans ?_
    have hcoeff_sq : (2 * r / δ₀) ^ 2 = ((ε / 2) ^ 2 * (γ.toReal / 4)) / I_basis := by
      have h2r : 2 * r / δ₀ = Real.sqrt (((ε / 2) ^ 2 * (γ.toReal / 4)) / I_basis) := by
        dsimp [r]; field_simp [hδ₀_pos.ne']
      rw [h2r, Real.sq_sqrt (by positivity)]
    have hdiv_le : (∫ ω, (S_basis ω) ^ 2 ∂P) / ((ε / 2) / (2 * r / δ₀)) ^ 2 ≤ γ.toReal / 4 := by
      have hrew : (∫ ω, (S_basis ω) ^ 2 ∂P) / ((ε / 2) / (2 * r / δ₀)) ^ 2 =
          ((∫ ω, (S_basis ω) ^ 2 ∂P) / I_basis) * (γ.toReal / 4) := by
        rw [div_pow, div_div_eq_mul_div, hcoeff_sq]
        field_simp [hε.ne', hI_basis_pos.ne']
      rw [hrew]
      have hle1 : (∫ ω, (S_basis ω) ^ 2 ∂P) / I_basis ≤ 1 := by
        rw [div_le_one hI_basis_pos]; dsimp [I_basis]; linarith
      exact mul_le_of_le_one_left (by positivity) hle1
    calc ENNReal.ofReal ((∫ ω, (S_basis ω) ^ 2 ∂P) / ((ε / 2) / (2 * r / δ₀)) ^ 2)
        ≤ ENNReal.ofReal (γ.toReal / 4) := ENNReal.ofReal_le_ofReal hdiv_le
      _ = γ / 4 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_toReal hγ_top]
          norm_num
  have hconv_event : ∀ j : Fin (N + 1),
      Tendsto (fun n : ℕ ↦ P {ω | r < |β_n n ω j - β j|}) atTop (𝓝 0) := by
    intro j
    have hj := (tendstoInMeasure_iff_dist.mp (hβ_conv j)) r hr_pos
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
      (fun _ ↦ bot_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
    exact hω.le
  have hsum_conv : Tendsto (fun n : ℕ ↦ ∑ j : Fin (N + 1), P {ω | r < |β_n n ω j - β j|})
      atTop (𝓝 0) := by
    have hsum_aux : ∀ s : Finset (Fin (N + 1)),
        Tendsto (fun n : ℕ ↦ ∑ j ∈ s, P {ω | r < |β_n n ω j - β j|}) atTop (𝓝 0) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep : (fun n : ℕ ↦ ∑ j ∈ insert a s, P {ω | r < |β_n n ω j - β j|}) =
            fun n : ℕ ↦ P {ω | r < |β_n n ω a - β a|} +
              ∑ j ∈ s, P {ω | r < |β_n n ω j - β j|} := by
          ext n; exact Finset.sum_insert ha
        rw [hstep]
        simpa using (hconv_event a).add ih
    exact hsum_aux Finset.univ
  obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp hsum_conv (γ / 4)
    (ENNReal.div_pos hγ.ne' (by norm_num))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let β_tr : Ω → Fin (N + 1) → ℝ := fun ω j ↦ max (β j - r) (min (β j + r) (β_n n ω j))
  have hβ_tr_bdd : ∀ ω j, |β_tr ω j - β j| ≤ r := by
    intro ω j
    dsimp [β_tr]
    rw [abs_le]
    constructor
    · linarith [le_max_left (β j - r) (min (β j + r) (β_n n ω j))]
    · have hle1 : min (β j + r) (β_n n ω j) ≤ β j + r := min_le_left _ _
      have hle2 : β j - r ≤ β j + r := by linarith
      linarith [max_le hle2 hle1]
  let X_tr : Ω → ℝ := fun ω ↦ Lt1 ω + ∑ j : Fin (N + 1), β_tr ω j * basisVec Φt N (St ω) j
  have hX_tr_L2 : MemLp X_tr 2 P := by
    refine hL.add (memLp_finset_sum'' Finset.univ fun j _ ↦ ?_)
    have hβ_tr_meas : Measurable[mH0] (fun ω ↦ β_tr ω j) := by
      dsimp only [β_tr]
      exact Measurable.max measurable_const
        (Measurable.min measurable_const (hβ_meas n j).measurable)
    refine ((hbasis j).const_mul (|β j| + r)).of_le_mul (c := 1)
      ((hβ_tr_meas.mono (hm0t.trans hmHt) le_rfl).aestronglyMeasurable.mul
        (hbasis j).aestronglyMeasurable)
      (ae_of_all P fun ω ↦ ?_)
    have hβ_abs : |β_tr ω j| ≤ |β j| + r := by
      have hsub := abs_sub_abs_le_abs_sub (β_tr ω j) (β j)
      linarith [hβ_tr_bdd ω j]
    simp only [one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |β j| + r)]
    exact mul_le_mul_of_nonneg_right hβ_abs (abs_nonneg _)
  have hdiff_tr_le : ∀ ω, |X ω - X_tr ω| ≤ r * ∑ j : Fin (N + 1), |basisVec Φt N (St ω) j| := by
    intro ω
    dsimp [X, X_tr]
    have hsub : (Lt1 ω + ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω) j) -
        (Lt1 ω + ∑ j : Fin (N + 1), β_tr ω j * basisVec Φt N (St ω) j) =
        ∑ j : Fin (N + 1), (β j - β_tr ω j) * basisVec Φt N (St ω) j := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hβ_tr_bdd ω j) (abs_nonneg _)
  obtain ⟨hlo, hup⟩ := condCostOfCapitalVaR_interval P hmHt hη
    (hX_L2.integrable one_le_two) (hX_tr_L2.integrable one_le_two) hα
    hδ₀_pos hδ₀_lt1 hδ₀_lt2
  have hanti_lo := condCostOfCapitalVaR_antitone_alpha P hmHt hη (hX_L2.integrable one_le_two)
    hα ⟨by linarith, by linarith⟩ (by linarith : α ≤ α + δ₀)
  have hanti_hi := condCostOfCapitalVaR_antitone_alpha P hmHt hη (hX_L2.integrable one_le_two)
    ⟨by linarith, by linarith⟩ hα (by linarith : α - δ₀ ≤ α)
  have hce_sum :
      P[fun ω' ↦ r * ∑ j : Fin (N + 1), |basisVec Φt N (St ω') j| | mHt] =ᵐ[P]
        fun ω ↦ r * S_basis ω := by
    have hsmul := condExp_smul (m₀ := m0) (μ := P) r
      (fun ω' ↦ ∑ j : Fin (N + 1), |basisVec Φt N (St ω') j|) mHt
    have hsum_ce := condExp_finset_sum'' (P := P) (m := mHt) Finset.univ
      (f := fun j ω' ↦ |basisVec Φt N (St ω') j|)
      fun j _ ↦ (hbasis j).norm.integrable one_le_two
    filter_upwards [hsmul, hsum_ce] with ω h1 h2
    change P[r • fun ω' ↦ ∑ j : Fin (N + 1), |basisVec Φt N (St ω') j| | mHt] ω = r * S_basis ω
    rw [h1, Pi.smul_apply, smul_eq_mul]
    dsimp [S_basis]
    congr 1
    have hsum_fn : (fun ω' ↦ ∑ j : Fin (N + 1), |basisVec Φt N (St ω') j|) =
        ∑ j : Fin (N + 1), fun ω' ↦ |basisVec Φt N (St ω') j| := by
      ext ω'; simp
    rw [hsum_fn, h2]
    simp only [Finset.sum_apply]
  have hce_mono :
      P[fun ω' ↦ |X ω' - X_tr ω'| | mHt] ≤ᵐ[P]
        P[fun ω' ↦ r * ∑ j : Fin (N + 1), |basisVec Φt N (St ω') j| | mHt] :=
    condExp_mono (m := mHt) ((hX_L2.sub hX_tr_L2).norm.integrable one_le_two)
      ((integrable_finset_sum'' Finset.univ fun j _ ↦
        (hbasis j).norm.integrable one_le_two).const_mul r)
      (ae_of_all P hdiff_tr_le)
  have hpt_tr : ∀ᵐ ω ∂P,
      |condCostOfCapitalVaR P mHt η α X ω - condCostOfCapitalVaR P mHt η α X_tr ω| ≤
        Dband ω + (2 * r / δ₀) * S_basis ω := by
    filter_upwards [hlo, hup, hanti_lo, hanti_hi, hce_mono, hce_sum] with ω h1 h2 h3 h4 h5 h6
    have hce_bound : (2 / δ₀) * P[fun ω' ↦ |X ω' - X_tr ω'| | mHt] ω ≤
        (2 * r / δ₀) * S_basis ω := by
      have hmul := mul_le_mul_of_nonneg_left (h5.trans_eq h6) (by positivity : 0 ≤ 2 / δ₀)
      have hring : (2 / δ₀) * (r * S_basis ω) = (2 * r / δ₀) * S_basis ω := by ring
      rwa [hring] at hmul
    dsimp [Dband]
    rw [abs_le]
    constructor <;> linarith
  have hφX_tr_L2 : MemLp (condCostOfCapitalVaR P mHt η α X_tr) 2 P :=
    (condCostOfCapitalVaR_inCondL2 P hmHt η hX_tr_L2 hα).2
  have hφXn_L2 : MemLp (condCostOfCapitalVaR P mHt η α (Xn n)) 2 P :=
    (condCostOfCapitalVaR_inCondL2 P hmHt η (hXn_L2 n) hα).2
  have htr_norm :
      condL2Norm P mH0 (condCostOfCapitalVaR P mHt η α X -
        condCostOfCapitalVaR P mHt η α X_tr) ≤ᵐ[P]
        condL2Norm P mH0 Dband + (2 * r / δ₀) • condL2Norm P mH0 S_basis := by
    have htri := condL2Norm_add_le (mH0 := mH0) hDband_L2 (hS_basis_L2.const_mul (2 * r / δ₀))
    have hsmul := condL2Norm_const_smul (P := P) (mH0 := mH0) (2 * r / δ₀) S_basis
    have hmono_ce :
        P[fun ω' ↦ (condCostOfCapitalVaR P mHt η α X ω' -
          condCostOfCapitalVaR P mHt η α X_tr ω') ^ 2 | mH0] ≤ᵐ[P]
        P[fun ω' ↦ (Dband ω' + (2 * r / δ₀) * S_basis ω') ^ 2 | mH0] := by
      refine condExp_mono (m := mH0)
        (integrable_sq_of_memLp_two'' (hφX_L2.sub hφX_tr_L2))
        (integrable_sq_of_memLp_two'' (hDband_L2.add (hS_basis_L2.const_mul (2 * r / δ₀)))) ?_
      filter_upwards [hpt_tr] with ω hω
      rw [← sq_abs (condCostOfCapitalVaR P mHt η α X ω - condCostOfCapitalVaR P mHt η α X_tr ω)]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (le_trans (abs_nonneg _) hω)]
        exact hω)
    filter_upwards [htri, hsmul, hmono_ce] with ω h1 h2 h3
    have hsq1 :
        condL2Norm P mH0 (condCostOfCapitalVaR P mHt η α X -
          condCostOfCapitalVaR P mHt η α X_tr) ω ≤
          condL2Norm P mH0 (Dband + (2 * r / δ₀) • S_basis) ω := by
      simp only [condL2Norm_apply]
      exact Real.sqrt_le_sqrt h3
    change condL2Norm P mH0 (Dband + (2 * r / δ₀) • S_basis) ω ≤
      condL2Norm P mH0 Dband ω + condL2Norm P mH0 ((2 * r / δ₀) • S_basis) ω at h1
    rw [h2] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * r / δ₀)] at h1 ⊢
    exact hsq1.trans h1
  let A : Set Ω := ⋂ j : Fin (N + 1), {ω | |β_n n ω j - β j| ≤ r}
  have hA_meas0 : MeasurableSet[mH0] A := by
    refine MeasurableSet.iInter fun j ↦ ?_
    exact ((hβ_meas n j).sub stronglyMeasurable_const).measurable.norm measurableSet_Iic
  have hA_meast : MeasurableSet[mHt] A := hm0t _ hA_meas0
  have hX_eq_on_A : ∀ ω ∈ A, X_tr ω = Xn n ω := by
    intro ω hω
    dsimp [X_tr, Xn]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : |β_n n ω j - β j| ≤ r := mem_iInter.mp hω j
    rw [abs_le] at hj
    have htr_eq : β_tr ω j = β_n n ω j := by
      dsimp [β_tr]
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    rw [htr_eq]
  have hφ_eq_on_A := condCostOfCapitalVaR_ae_eq_of_eqOn hmHt η hA_meast
    hX_tr_L2 (hXn_L2 n) hX_eq_on_A hα
  have hnorm_eq_on_A := condL2Norm_ae_eq_of_eqOn (mH0 := mH0) hA_meas0
    (hφX_L2.sub hφX_tr_L2) (hφX_L2.sub hφXn_L2)
    (by
      filter_upwards [hφ_eq_on_A] with ω hω hmem
      simp only [Pi.sub_apply, hω hmem]
      rfl)
  have hAc_le : P Aᶜ ≤ γ / 4 := by
    have hsub : Aᶜ ⊆ ⋃ j : Fin (N + 1), {ω | r < |β_n n ω j - β j|} := by
      intro ω hω
      dsimp [A] at hω
      rw [mem_compl_iff, mem_iInter] at hω
      push Not at hω
      obtain ⟨j, hj⟩ := hω
      exact mem_iUnion.mpr ⟨j, by simpa using hj⟩
    calc P Aᶜ
        ≤ P (⋃ j : Fin (N + 1), {ω | r < |β_n n ω j - β j|}) := measure_mono hsub
      _ ≤ ∑ j : Fin (N + 1), P {ω | r < |β_n n ω j - β j|} := measure_iUnion_fintype_le P _
      _ ≤ γ / 4 := hN₀ n hn
  have hae_sub : ∀ᵐ ω ∂P,
      ε ≤ dist (condL2Norm P mH0 (condCostOfCapitalVaR P mHt η α X -
        condCostOfCapitalVaR P mHt η α (Xn n)) ω) 0 →
      ω ∈ Aᶜ ∨ ε / 2 ≤ condL2Norm P mH0 Dband ω ∨
        ε / 2 ≤ (2 * r / δ₀) * condL2Norm P mH0 S_basis ω := by
    filter_upwards [htr_norm, hnorm_eq_on_A] with ω h1 h2 hdist
    by_cases hmemA : ω ∈ A
    · right
      simp only [Real.dist_eq, sub_zero, abs_of_nonneg (condL2Norm_nonneg _ _ _ _)] at hdist
      rw [← h2 hmemA] at hdist
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      by_cases hband : ε / 2 ≤ condL2Norm P mH0 Dband ω
      · exact Or.inl hband
      · push Not at hband
        refine Or.inr ?_
        linarith
    · exact Or.inl hmemA
  calc P {ω | ε ≤ dist (condL2Norm P mH0
        (condCostOfCapitalVaR P mHt η α X - condCostOfCapitalVaR P mHt η α (Xn n)) ω) 0}
      ≤ P (Aᶜ ∪ ({ω | ε / 2 ≤ condL2Norm P mH0 Dband ω} ∪
          {ω | ε / 2 ≤ (2 * r / δ₀) * condL2Norm P mH0 S_basis ω})) := by
        refine measure_mono_ae ?_
        filter_upwards [hae_sub] with ω hω hdist
        rcases hω hdist with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
    _ ≤ P Aᶜ + (P {ω | ε / 2 ≤ condL2Norm P mH0 Dband ω} +
          P {ω | ε / 2 ≤ (2 * r / δ₀) * condL2Norm P mH0 S_basis ω}) :=
        (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
    _ ≤ γ / 4 + (γ / 2 + γ / 4) := add_le_add hAc_le (add_le_add hmarkov_band hmarkov_basis)
    _ = γ := by
        have hq : γ / 4 + γ / 4 = γ / 2 := by
          rw [← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
        calc γ / 4 + (γ / 2 + γ / 4) = (γ / 4 + γ / 4) + γ / 2 := by ac_rfl
          _ = γ / 2 + γ / 2 := by rw [hq]
          _ = γ := ENNReal.add_halves γ

/-- **Lemma 8**: for $\alpha \in (0, 1)$ and $\eta \ge 0$, if
$\beta_n \xrightarrow{\mathbb{P}} \beta$ and
$u \mapsto \mathrm{VaR}_{t,u}(v^\top \mathbf{\Phi}_{t+1,N})$ is a.s. continuous at $u = \alpha$
for all $v \in \mathbb{R}^{N+1}$, then
$$\big\|\phi_{t,\alpha}(\beta^\top \mathbf{\Phi}_{t+1,N}) -
  \phi_{t,\alpha}(\beta_n^\top \mathbf{\Phi}_{t+1,N})\big\|_2
  \xrightarrow{\mathbb{P}} 0.$$ -/
theorem tendstoInMeasure_condCostOfCapitalVaR_linear_comb {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ}
    {mHt mH0 : MeasurableSpace Ω} (hm0t : mH0 ≤ mHt) (hmHt : mHt ≤ m0)
    {η : ℝ} (hη : 0 ≤ η) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (N : ℕ) (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (hbasis : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (β : Fin (N + 1) → ℝ) (β_n : ℕ → Ω → Fin (N + 1) → ℝ)
    (hβ_meas : ∀ n (j : Fin (N + 1)), StronglyMeasurable[mH0] (fun ω ↦ β_n n ω j))
    (hXn_L2 : ∀ n : ℕ,
      MemLp (fun ω ↦ ∑ j : Fin (N + 1), β_n n ω j * basisVec Φt N (St ω) j) 2 P)
    (hβ_conv : ∀ j : Fin (N + 1),
      TendstoInMeasure P (fun n ↦ fun ω ↦ β_n n ω j) atTop (fun _ ↦ β j))
    (hcont_all : ∀ v : Fin (N + 1) → ℝ, ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P mHt (fun ω' ↦ ∑ j : Fin (N + 1), v j * basisVec Φt N (St ω') j) u ω)
        α) :
    TendstoInMeasure P
      (fun n : ℕ ↦ condL2Norm P mH0
        (condCostOfCapitalVaR P mHt η α
            (fun ω ↦ ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω) j) -
          condCostOfCapitalVaR P mHt η α
            (fun ω ↦ ∑ j : Fin (N + 1), β_n n ω j * basisVec Φt N (St ω) j)))
      atTop 0 := by
  have hcont : ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P mHt
          (-(fun ω' ↦ (0 : ℝ) + ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω') j)) u ω) α := by
    have heq : -(fun ω' ↦ (0 : ℝ) + ∑ j : Fin (N + 1), β j * basisVec Φt N (St ω') j) =
        fun ω' ↦ ∑ j : Fin (N + 1), (-β j) * basisVec Φt N (St ω') j := by
      ext ω'; simp [Finset.sum_neg_distrib]
    rw [heq]
    exact hcont_all (fun j ↦ -β j)
  have hXn_L2_zero : ∀ n : ℕ,
      MemLp (fun ω ↦ (0 : Ω → ℝ) ω +
        ∑ j : Fin (N + 1), β_n n ω j * basisVec Φt N (St ω) j) 2 P := by
    intro n
    convert hXn_L2 n using 1
    ext ω; simp
  convert tendstoInMeasure_condCostOfCapitalVaR_cashflow_plus_linear_comb hm0t hmHt hη hα
    N Φt St 0 MemLp.zero hbasis β β_n hβ_meas
    hXn_L2_zero hβ_conv hcont using 3
  ext ω; simp

private lemma inCondL2_finset_sum_var {ι : Type*} {P : Measure Ω} {mG : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, InCondL2 P mG (f i)) :
    InCondL2 P mG (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  refine ⟨?_, memLp_finset_sum'' s fun i hi ↦ (hf i hi).2⟩
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).1.add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end VaRLsmConsistencyTheorems

section VaRLsmTheorem3

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Theorem 3 (per-step basis-count form)**: sample LSM convergence in probability for
$\phi_{t,\alpha}$ (`condCostOfCapitalVaR`) allowing a step-dependent basis count `N_step s`. -/
theorem tendstoInMeasure_condL2Norm_idealLsmValue_var_sub_lsmValue_byStep {P : Measure Ω}
    [IsProbabilityMeasure P] {T d : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (S_seq : ℕ → Ω → Fin (T + 1) → Fin d → ℝ)
    (evalSample : (M : ℕ) → Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (N_step : Fin T → ℕ)
    (hindep_seq : iIndepFun S_seq P)
    (hident_seq : ∀ (i : ℕ) (t : Fin (T + 1)), IdentDistrib (fun ω ↦ S_seq i ω t) (S t) P P)
    {mH0 : MeasurableSpace Ω}
    (hm0t : ∀ t : Fin T, mH0 ≤ H t.castSucc) (hH : ∀ t : Fin (T + 1), H t ≤ m0)
    (hmH0 : mH0 ≤ m0)
    (mFuture : Fin T → MeasurableSpace Ω) (hmFut : ∀ t : Fin T, mFuture t ≤ mH0)
    (hindep_SH0 : ∀ s : Fin T, Indep (MeasurableSpace.comap (S s.castSucc) inferInstance) mH0 P)
    (hS_meas : ∀ s : Fin T, @Measurable Ω _ m0 _ (S s.castSucc))
    (hL : ∀ t : Fin T, InCondL2 P (H t.succ) (L t))
    (hbasis_L2 : ∀ (s : Fin T) (j : Fin (N_step s + 1)),
      InCondL2 P (H s.castSucc) (fun ω ↦ basisVec (Φ s) (N_step s) (S s.castSucc ω) j))
    (hbasis_meas : ∀ (s : Fin T) (j : Fin (N_step s + 1)),
      Measurable (fun x : Fin d → ℝ ↦ basisVec (Φ s) (N_step s) x j))
    (hgram_pos : ∀ s : Fin T, (idealGramMatrix P (Φ s) (S s.castSucc) (N_step s)).PosDef)
    (hmarkov_ideal : ∀ t : Fin T, ∃ zt : (Fin d → ℝ) → ℝ,
      Measurable zt ∧
      condCostOfCapitalVaR P (H t.castSucc) (η t) α
        (L t + idealLsmValueByStep P Φ S
          (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) =
        fun ω ↦ zt (S t.castSucc ω))
    (hsample_meas : ∀ (M : ℕ) (s : Fin T) (j : Fin (N_step s + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta (Φ s) (N_step s) M (fun i : Fin M ↦ S_seq i ω s.castSucc)
          (fun i ↦ evalSample M s ω i
            (condCostOfCapitalVaR P (H s.castSucc) (η s) α
              (L s + lsmValueByStep Φ S (fun r ω' i' ↦ S_seq i' ω' r.castSucc) (evalSample M)
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step s.succ))) j))
    (hsample_prod_L2 : ∀ (M : ℕ) (s : Fin T) (j : Fin (N_step s + 1)),
      InCondL2 P (H s.castSucc)
        (fun ω ↦ sampleOlsBeta (Φ s) (N_step s) M (fun i : Fin M ↦ S_seq i ω s.castSucc)
          (fun i ↦ evalSample M s ω i
            (condCostOfCapitalVaR P (H s.castSucc) (η s) α
              (L s + lsmValueByStep Φ S (fun r ω' i' ↦ S_seq i' ω' r.castSucc) (evalSample M)
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step s.succ))) j *
          basisVec (Φ s) (N_step s) (S s.castSucc ω) j))
    (hcond_mom_step : ∀ (M : ℕ) (t : Fin T) (zt : (Fin d → ℝ) → ℝ),
      (condCostOfCapitalVaR P (H t.castSucc) (η t) α
        (L t + idealLsmValueByStep P Φ S
          (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) =
        fun ω ↦ zt (S t.castSucc ω)) →
      ∀ i : Fin M,
        MemLp (fun ω ↦ evalSample M t ω i
          (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValueByStep Φ S (fun r ω' k ↦ S_seq k ω' r.castSucc)
              (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ)) -
          zt (S_seq i ω t.castSucc)) 2 P ∧
        P[fun ω' ↦ (evalSample M t ω' i
          (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValueByStep Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
              (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ)) -
          zt (S_seq i ω' t.castSucc)) ^ 2 | mFuture t] =ᵐ[P]
          P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValueByStep Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
              (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) ω' -
            condCostOfCapitalVaR P (H t.castSucc) (η t) α
              (L t + idealLsmValueByStep P Φ S
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) ω') ^ 2 |
            mFuture t])
    (hZM_fut : ∀ (M : ℕ) (t : Fin T),
      P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
          (L t + lsmValueByStep Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
            (evalSample M)
            (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) ω' -
          condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + idealLsmValueByStep P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc)
                (η r) α) L N_step t.succ) ω') ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
          (L t + lsmValueByStep Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
            (evalSample M)
            (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) ω' -
          condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + idealLsmValueByStep P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t.succ) ω') ^ 2 |
          mFuture t])
    (hcont_all : ∀ (t : Fin T) (ht : t.1 + 1 < T)
      (v : Fin (N_step ⟨t.1 + 1, ht⟩ + 1) → ℝ), ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(fun ω' ↦ L t ω' +
            ∑ j : Fin (N_step ⟨t.1 + 1, ht⟩ + 1),
              v j * basisVec (Φ ⟨t.1 + 1, ht⟩) (N_step ⟨t.1 + 1, ht⟩) (S t.succ ω') j)) u ω)
        α) :
    ∀ t : Fin (T + 1),
      TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          (idealLsmValueByStep P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t -
            lsmValueByStep Φ S (fun r ω i ↦ S_seq i ω r.castSucc) (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N_step t))
        atTop 0 := by
  let φ : Fin T → (Ω → ℝ) → (Ω → ℝ) :=
    fun r Z ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α Z
  let D_sample : (M : ℕ) → Fin T → Ω → Fin M → Fin d → ℝ :=
    fun M r ω i ↦ S_seq i ω r.castSucc
  have hV_ideal_L2 :
      ∀ t : Fin (T + 1), InCondL2 P (H t) (idealLsmValueByStep P Φ S φ L N_step t) := by
    intro t
    induction t using Fin.reverseInduction with
    | last =>
      rw [idealLsmValueByStep_terminal]
      exact inCondL2_zero P (H (Fin.last T))
    | cast s _ =>
      rw [idealLsmValueByStep_step]
      have hsum_eq : idealProjection P (Φ s) (S s.castSucc) (N_step s)
          (φ s (L s + idealLsmValueByStep P Φ S φ L N_step s.succ)) =
          fun ω ↦ ∑ j : Fin (N_step s + 1),
            idealBeta P (Φ s) (S s.castSucc) (N_step s)
              (φ s (L s + idealLsmValueByStep P Φ S φ L N_step s.succ)) j *
              basisVec (Φ s) (N_step s) (S s.castSucc ω) j := by
        ext ω; simp [idealProjection_apply]
      rw [hsum_eq]
      exact inCondL2_finset_sum_var Finset.univ fun j _ ↦
        ⟨(hbasis_L2 s j).1.const_mul _, (hbasis_L2 s j).2.const_mul _⟩
  have hV_lsm_L2 : ∀ (M : ℕ) (t : Fin (T + 1)),
      InCondL2 P (H t) (lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t) := by
    intro M t
    induction t using Fin.reverseInduction with
    | last =>
      rw [lsmValueByStep_terminal]
      exact inCondL2_zero P (H (Fin.last T))
    | cast s _ =>
      have hstep : lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step s.castSucc =
          fun ω ↦ ∑ j : Fin (N_step s + 1),
            sampleOlsBeta (Φ s) (N_step s) M (D_sample M s ω)
              (fun i : Fin M ↦ evalSample M s ω i
                (φ s (L s + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step s.succ))) j *
              basisVec (Φ s) (N_step s) (S s.castSucc ω) j := by
        ext ω; rw [lsmValueByStep_step]; simp [sampleProjection_apply]
      rw [hstep]
      exact inCondL2_finset_sum_var Finset.univ fun j _ ↦ hsample_prod_L2 M s j
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simp [idealLsmValueByStep_terminal, lsmValueByStep_terminal, hε.not_ge]
  | cast t ih =>
    let Zt : Ω → ℝ := φ t (L t + idealLsmValueByStep P Φ S φ L N_step t.succ)
    let ZM : ℕ → Ω → ℝ :=
      fun M ↦ φ t (L t + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ)
    have hZt_L2 : InCondL2 P (H t.castSucc) Zt :=
      condCostOfCapitalVaR_inCondL2 P (hH t.castSucc) (η t) ((hL t).add (hV_ideal_L2 t.succ)).2 hα
    have hZ_tend : TendstoInMeasure P (fun M : ℕ ↦ condL2Norm P mH0 (Zt - ZM M)) atTop 0 := by
      by_cases ht_last : t.succ = Fin.last T
      · have hconst_zero : ∀ M : ℕ,
            condL2Norm P mH0 (Zt - ZM M) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
          intro M
          have hdiff0 : Zt - ZM M = 0 := by
            ext ω
            simp only [Zt, ZM, Pi.sub_apply, Pi.zero_apply, ht_last,
              idealLsmValueByStep_terminal, lsmValueByStep_terminal, sub_self]
          rw [hdiff0]
          exact ae_of_all P fun ω ↦ by simp
        rw [tendstoInMeasure_iff_dist]
        intro ε hε
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_const_nhds
          (fun _ ↦ bot_le) fun M ↦ le_of_eq <| measure_mono_null
          (fun ω hω ↦ ne_of_gt <| lt_of_lt_of_le hε <| by
            simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero,
              abs_of_nonneg (condL2Norm_nonneg _ _ _ _)] using hω)
          (ae_iff.mp <| by filter_upwards [hconst_zero M] with ω hω; simpa using hω)
      · obtain ⟨s, hs⟩ := Fin.exists_castSucc_eq.mpr ht_last
        have hs_val : s.1 = t.1 + 1 := by
          simpa only [Fin.val_castSucc, Fin.val_succ] using congrArg Fin.val hs
        have ht_lt : t.1 + 1 < T := hs_val ▸ s.2
        have hs_eq : (⟨t.1 + 1, ht_lt⟩ : Fin T) = s := Fin.ext hs_val.symm
        let β_ideal : Fin (N_step s + 1) → ℝ :=
          idealBeta P (Φ s) (S s.castSucc) (N_step s)
            (φ s (L s + idealLsmValueByStep P Φ S φ L N_step s.succ))
        let β_samp : ℕ → Ω → Fin (N_step s + 1) → ℝ := fun M ω ↦
          sampleOlsBeta (Φ s) (N_step s) M (D_sample M s ω)
            (fun i ↦ evalSample M s ω i
              (φ s (L s + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step s.succ)))
        have hbasis_s : ∀ j : Fin (N_step s + 1),
            MemLp (fun ω ↦ basisVec (Φ s) (N_step s) (S s.castSucc ω) j) 2 P :=
          fun j ↦ (hbasis_L2 s j).2
        let G : Matrix (Fin (N_step s + 1)) (Fin (N_step s + 1)) ℝ :=
          idealGramMatrix P (Φ s) (S s.castSucc) (N_step s)
        have hG_pos : G.PosDef := hgram_pos s
        have hG_inv_mul : G⁻¹ * G = 1 :=
          Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG_pos.isUnit)
        have hgram_bound : ∀ (u : Fin (N_step s + 1) → ℝ) (j : Fin (N_step s + 1)) (c : ℝ), 0 < c →
            |u j| ≤ (c / 2) *
              (∫ ω', (∑ k : Fin (N_step s + 1),
                G⁻¹ j k * basisVec (Φ s) (N_step s) (S s.castSucc ω') k) ^ 2 ∂P) +
              (1 / (2 * c)) *
              (∫ ω', (∑ l : Fin (N_step s + 1),
                u l * basisVec (Φ s) (N_step s) (S s.castSucc ω') l) ^ 2 ∂P) := by
          intro u j c hc
          let A : Ω → ℝ := fun ω' ↦
            ∑ k : Fin (N_step s + 1), G⁻¹ j k * basisVec (Φ s) (N_step s) (S s.castSucc ω') k
          let B : Ω → ℝ :=
            fun ω' ↦ ∑ l : Fin (N_step s + 1), u l * basisVec (Φ s) (N_step s) (S s.castSucc ω') l
          have hA_L2 : MemLp A 2 P :=
            memLp_finset_sum'' Finset.univ fun k _ ↦ (hbasis_s k).const_mul (G⁻¹ j k)
          have hB_L2 : MemLp B 2 P :=
            memLp_finset_sum'' Finset.univ fun l _ ↦ (hbasis_s l).const_mul (u l)
          have hAB_int : Integrable (fun ω' ↦ A ω' * B ω') P := hA_L2.integrable_mul hB_L2
          have hu_eq : u j = ∫ ω', A ω' * B ω' ∂P := by
            have h1 : u j =
                ∑ l : Fin (N_step s + 1),
                  (1 : Matrix (Fin (N_step s + 1)) (Fin (N_step s + 1)) ℝ) j l * u l := by
              simp [Matrix.one_apply]
            rw [h1, ← hG_inv_mul]
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            have hterm : ∀ k : Fin (N_step s + 1),
                (∑ l : Fin (N_step s + 1), G⁻¹ j k * G k l * u l) =
                  ∫ ω', (G⁻¹ j k * basisVec (Φ s) (N_step s) (S s.castSucc ω') k) * B ω' ∂P := by
              intro k
              have hfun : (fun ω' ↦
                  (G⁻¹ j k * basisVec (Φ s) (N_step s) (S s.castSucc ω') k) * B ω') =
                  fun ω' ↦ ∑ l : Fin (N_step s + 1), (G⁻¹ j k * u l) *
                    (basisVec (Φ s) (N_step s) (S s.castSucc ω') k *
                      basisVec (Φ s) (N_step s) (S s.castSucc ω') l) := by
                ext ω'; dsimp [B]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ by ring
              rw [hfun, integral_finset_sum'' Finset.univ
                (f := fun l ω' ↦ (G⁻¹ j k * u l) *
                  (basisVec (Φ s) (N_step s) (S s.castSucc ω') k *
                    basisVec (Φ s) (N_step s) (S s.castSucc ω') l))
                fun l _ ↦ ((hbasis_s k).integrable_mul (hbasis_s l)).const_mul _]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [integral_const_mul]
              have hGkl : G k l = ∫ ω,
                  basisVec (Φ s) (N_step s) (S s.castSucc ω) k *
                    basisVec (Φ s) (N_step s) (S s.castSucc ω) l ∂P := rfl
              rw [hGkl]; ring
            simp_rw [hterm]
            rw [← integral_finset_sum'' Finset.univ
              (f := fun k ω' ↦
                (G⁻¹ j k * basisVec (Φ s) (N_step s) (S s.castSucc ω') k) * B ω')
              (fun k _ ↦ ((hbasis_s k).const_mul _).integrable_mul hB_L2)]
            congr 1; ext ω'; dsimp [A]; rw [Finset.sum_mul]
          rw [hu_eq]
          have hpt_exact : (fun ω' ↦ |A ω' * B ω'|) ≤
              fun ω' ↦ (c / 2) * (A ω') ^ 2 + (1 / (2 * c)) * (B ω') ^ 2 := by
            intro ω'
            have hsq := sq_nonneg (c * |A ω'| - |B ω'|)
            have hdiv : |A ω'| * |B ω'| ≤ ((c * |A ω'|) ^ 2 + |B ω'| ^ 2) / (2 * c) := by
              rw [le_div_iff₀ (by positivity)]; nlinarith
            have heq_div : ((c * |A ω'|) ^ 2 + |B ω'| ^ 2) / (2 * c) =
                (c / 2) * (A ω') ^ 2 + (1 / (2 * c)) * (B ω') ^ 2 := by
              rw [mul_pow, sq_abs, sq_abs]; field_simp [hc.ne']
            simpa only [abs_mul] using hdiv.trans_eq heq_div
          have hintA := (integrable_sq_of_memLp_two'' hA_L2).const_mul (c / 2)
          have hintB := (integrable_sq_of_memLp_two'' hB_L2).const_mul (1 / (2 * c))
          calc |∫ ω', A ω' * B ω' ∂P|
              ≤ ∫ ω', |A ω' * B ω'| ∂P := abs_integral_le_integral_abs
            _ ≤ ∫ ω', ((c / 2) * (A ω') ^ 2 + (1 / (2 * c)) * (B ω') ^ 2) ∂P :=
                integral_mono hAB_int.norm (hintA.add hintB) hpt_exact
            _ = (c / 2) * (∫ ω', (A ω') ^ 2 ∂P) + (1 / (2 * c)) * (∫ ω', (B ω') ^ 2 ∂P) := by
                rw [integral_add hintA hintB, integral_const_mul, integral_const_mul]
        have hcond_sq_eq : ∀ M : ℕ,
            (fun ω ↦ ∫ ω', (∑ l : Fin (N_step s + 1),
              (β_ideal l - β_samp M ω l) *
                basisVec (Φ s) (N_step s) (S s.castSucc ω') l) ^ 2 ∂P) =ᵐ[P]
            fun ω ↦ (condL2Norm P mH0
              (idealLsmValueByStep P Φ S φ L N_step t.succ -
               lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ) ω) ^ 2 := by
          intro M
          let diff : Ω → ℝ := idealLsmValueByStep P Φ S φ L N_step t.succ -
            lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ
          have hdiff_eq : ∀ ω', diff ω' =
              ∑ l : Fin (N_step s + 1),
                (β_ideal l - β_samp M ω' l) * basisVec (Φ s) (N_step s) (S s.castSucc ω') l := by
            intro ω'
            dsimp [diff, β_ideal, β_samp]
            rw [← hs, idealLsmValueByStep_step, lsmValueByStep_step]
            simp only [idealProjection_apply, sampleProjection_apply, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          let pairs :=
            (Finset.univ : Finset (Fin (N_step s + 1))) ×ˢ
              (Finset.univ : Finset (Fin (N_step s + 1)))
          let c_p : Fin (N_step s + 1) × Fin (N_step s + 1) → Ω → ℝ := fun p ω ↦
            (β_ideal p.1 - β_samp M ω p.1) * (β_ideal p.2 - β_samp M ω p.2)
          let b_p : Fin (N_step s + 1) × Fin (N_step s + 1) → Ω → ℝ := fun p ω' ↦
            basisVec (Φ s) (N_step s) (S s.castSucc ω') p.1 *
              basisVec (Φ s) (N_step s) (S s.castSucc ω') p.2
          have hsq_expand : ∀ ω ω',
              (∑ l : Fin (N_step s + 1),
                (β_ideal l - β_samp M ω l) *
                  basisVec (Φ s) (N_step s) (S s.castSucc ω') l) ^ 2 =
              ∑ p ∈ pairs, c_p p ω * b_p p ω' := by
            intro ω ω'
            rw [sq, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            dsimp [c_p, b_p]; ring
          have hb_int : ∀ p, Integrable (b_p p) P := fun p ↦
            (hbasis_s p.1).integrable_mul (hbasis_s p.2)
          have hcb_int : ∀ p, Integrable (fun ω' ↦ c_p p ω' * b_p p ω') P := by
            intro p
            have heq : (fun ω' ↦ c_p p ω' * b_p p ω') = fun ω' ↦
                ((β_ideal p.1 - β_samp M ω' p.1) *
                  basisVec (Φ s) (N_step s) (S s.castSucc ω') p.1) *
                ((β_ideal p.2 - β_samp M ω' p.2) *
                  basisVec (Φ s) (N_step s) (S s.castSucc ω') p.2) := by
              ext ω'; dsimp [c_p, b_p]; ring
            rw [heq]
            have hterm_s : ∀ q : Fin (N_step s + 1),
                MemLp (fun ω' ↦ (β_ideal q - β_samp M ω' q) *
                  basisVec (Φ s) (N_step s) (S s.castSucc ω') q) 2 P := by
              intro q
              have hq_eq : (fun ω' ↦ (β_ideal q - β_samp M ω' q) *
                  basisVec (Φ s) (N_step s) (S s.castSucc ω') q) =
                  (fun ω' ↦ β_ideal q * basisVec (Φ s) (N_step s) (S s.castSucc ω') q) -
                  (fun ω' ↦ β_samp M ω' q * basisVec (Φ s) (N_step s) (S s.castSucc ω') q) := by
                ext ω'; simp only [Pi.sub_apply]; ring
              rw [hq_eq]
              exact ((hbasis_s q).const_mul _).sub (hsample_prod_L2 M s q).2
            exact (hterm_s p.1).integrable_mul (hterm_s p.2)
          have hce_p : ∀ p,
              P[fun ω' ↦ c_p p ω' * b_p p ω' | mH0] =ᵐ[P]
              fun ω ↦ c_p p ω * ∫ ω', b_p p ω' ∂P := by
            intro p
            have hc_sm : StronglyMeasurable[mH0] (c_p p) :=
              (stronglyMeasurable_const.sub (hsample_meas M s p.1)).mul
                (stronglyMeasurable_const.sub (hsample_meas M s p.2))
            have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := mH0)
              hc_sm (hcb_int p) (hb_int p)
            let g_p : (Fin d → ℝ) → ℝ := fun x ↦
              basisVec (Φ s) (N_step s) x p.1 * basisVec (Φ s) (N_step s) x p.2
            have hg_meas : Measurable g_p :=
              (hbasis_meas s p.1).mul (hbasis_meas s p.2)
            have hce_b : (fun _ : Ω ↦ ∫ ω', b_p p ω' ∂P) =ᵐ[P] P[b_p p | mH0] := by
              refine ae_eq_condExp_of_forall_setIntegral_eq hmH0 (hb_int p)
                (fun _ _ _ ↦ integrableOn_const (hs := measure_ne_top P _)) ?_
                (aestronglyMeasurable_const (m := mH0))
              intro A hA _
              have hind := (hindep_SH0 s).symm.setIntegral_eq_mul
                hmH0 ((hS_meas s).aemeasurable (μ := P)) hA hg_meas.aestronglyMeasurable
              simpa [b_p, g_p, setIntegral_const, smul_eq_mul] using hind.symm
            filter_upwards [hpull, hce_b] with ω h1 h2
            change P[c_p p * b_p p | mH0] ω = c_p p ω * ∫ ω', b_p p ω' ∂P
            rw [h1, Pi.mul_apply, ← h2]
          have hce_all : ∀ᵐ ω ∂P, ∀ p ∈ pairs,
              P[fun ω' ↦ c_p p ω' * b_p p ω' | mH0] ω = c_p p ω * ∫ ω', b_p p ω' ∂P :=
            (ae_ball_iff pairs.countable_toSet).mpr fun p _ ↦ hce_p p
          have hdiff_sq_eq : (fun ω' ↦ (diff ω') ^ 2) =
              ∑ p ∈ pairs, fun ω' ↦ c_p p ω' * b_p p ω' := by
            ext ω'; simp only [Finset.sum_apply, hdiff_eq, hsq_expand]
          have hce_sum := condExp_finset_sum'' (P := P) (m := mH0) pairs
            (f := fun p ω' ↦ c_p p ω' * b_p p ω') (fun p _ ↦ hcb_int p)
          filter_upwards [sq_condL2Norm_ae_eq (P := P) (mH0 := mH0) (Z := diff),
            hce_sum, hce_all] with ω hsq_norm hsum hpair
          have hint_lhs : ∫ ω', (∑ l : Fin (N_step s + 1),
              (β_ideal l - β_samp M ω l) *
                basisVec (Φ s) (N_step s) (S s.castSucc ω') l) ^ 2 ∂P =
              ∑ p ∈ pairs, c_p p ω * ∫ ω', b_p p ω' ∂P := by
            simp_rw [hsq_expand]
            rw [integral_finset_sum'' _ fun p _ ↦ (hb_int p).const_mul (c_p p ω)]
            refine Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
          rw [hint_lhs, hsq_norm, hdiff_sq_eq, hsum]
          simp only [Finset.sum_apply]
          exact Finset.sum_congr rfl fun p hp ↦ (hpair p hp).symm
        have hβ_conv : ∀ j : Fin (N_step s + 1),
            TendstoInMeasure P (fun M ω ↦ β_samp M ω j) atTop (fun _ ↦ β_ideal j) := by
          intro j
          let I_A : ℝ :=
            ∫ ω', (∑ k : Fin (N_step s + 1),
              G⁻¹ j k * basisVec (Φ s) (N_step s) (S s.castSucc ω') k) ^ 2 ∂P
          rw [tendstoInMeasure_iff_dist]
          intro ε hε
          let c : ℝ := ε / (I_A + 1)
          have hI_nonneg : 0 ≤ I_A := integral_nonneg fun _ ↦ sq_nonneg _
          have hc_pos : 0 < c := div_pos hε (by linarith)
          let η_thresh : ℝ := Real.sqrt (c * ε)
          have hη_pos : 0 < η_thresh := Real.sqrt_pos.mpr (mul_pos hc_pos hε)
          have hih := (tendstoInMeasure_iff_dist.mp ih) η_thresh hη_pos
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hih
            (fun _ ↦ bot_le) (fun M ↦ ?_)
          refine measure_mono_ae ?_
          filter_upwards [hcond_sq_eq M] with ω hω hdist
          simp only [Real.dist_eq, Pi.zero_apply, sub_zero,
            abs_of_nonneg (condL2Norm_nonneg _ _ _ _)] at hdist ⊢
          have hbound := hgram_bound (fun l ↦ β_ideal l - β_samp M ω l) j c hc_pos
          rw [hω] at hbound
          have hc_half : (c / 2) * I_A < ε / 2 := by
            have h1 : (c / 2) * I_A = (ε / 2) * (I_A / (I_A + 1)) := by dsimp [c]; ring
            have h2 : I_A / (I_A + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            nlinarith
          rw [abs_sub_comm] at hdist
          let dM : ℝ := condL2Norm P mH0 (idealLsmValueByStep P Φ S φ L N_step t.succ -
            lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ) ω
          have hhalf_le : ε / 2 ≤ dM ^ 2 / (2 * c) := by
            have : (1 / (2 * c)) * dM ^ 2 = dM ^ 2 / (2 * c) := by ring
            linarith
          have hmul_le : c * ε ≤ dM ^ 2 := by
            have := (le_div_iff₀ (by positivity)).mp hhalf_le; linarith
          calc η_thresh = Real.sqrt (c * ε) := rfl
            _ ≤ Real.sqrt (dM ^ 2) := Real.sqrt_le_sqrt hmul_le
            _ = dM := Real.sqrt_sq (condL2Norm_nonneg _ _ _ _)
        have hZt_rew : Zt = condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (fun ω ↦ L t ω +
              ∑ j : Fin (N_step s + 1),
                β_ideal j * basisVec (Φ s) (N_step s) (S s.castSucc ω) j) := by
          dsimp [Zt, β_ideal]; rw [← hs, idealLsmValueByStep_step]; rfl
        have hZM_rew : ∀ M : ℕ, ZM M = condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (fun ω ↦ L t ω +
              ∑ j : Fin (N_step s + 1),
                β_samp M ω j * basisVec (Φ s) (N_step s) (S s.castSucc ω) j) := by
          intro M
          dsimp [ZM, β_samp, φ]
          have heq_fn : lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step s.castSucc =
              fun ω ↦ ∑ j : Fin (N_step s + 1),
                sampleOlsBeta (Φ s) (N_step s) M (D_sample M s ω)
                  (fun i ↦ evalSample M s ω i
                    (φ s (L s + lsmValueByStep Φ S (D_sample M)
                      (evalSample M) φ L N_step s.succ))) j *
                  basisVec (Φ s) (N_step s) (S s.castSucc ω) j := by
            ext ω; rw [lsmValueByStep_step]; simp [sampleProjection_apply]
          rw [← hs, heq_fn]; rfl
        have hfun_eq : (fun M : ℕ ↦ condL2Norm P mH0 (Zt - ZM M)) =
            fun M : ℕ ↦ condL2Norm P mH0
              (condCostOfCapitalVaR P (H t.castSucc) (η t) α
                  (fun ω ↦ L t ω +
                    ∑ j : Fin (N_step s + 1),
                      β_ideal j * basisVec (Φ s) (N_step s) (S s.castSucc ω) j) -
                condCostOfCapitalVaR P (H t.castSucc) (η t) α
                  (fun ω ↦ L t ω +
                    ∑ j : Fin (N_step s + 1),
                      β_samp M ω j * basisVec (Φ s) (N_step s) (S s.castSucc ω) j)) := by
          ext M ω; rw [hZt_rew, hZM_rew M]
        have hZM_L2_sum : ∀ M : ℕ,
            MemLp (fun ω ↦ L t ω +
              ∑ j : Fin (N_step s + 1),
                β_samp M ω j * basisVec (Φ s) (N_step s) (S s.castSucc ω) j) 2 P := by
          intro M
          have heq_M : (fun ω ↦ L t ω +
              ∑ j : Fin (N_step s + 1),
                β_samp M ω j * basisVec (Φ s) (N_step s) (S s.castSucc ω) j) =
              L t + lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.succ := by
            ext ω; simp only [Pi.add_apply]; dsimp [β_samp]
            rw [← hs, lsmValueByStep_step, sampleProjection_apply]
          rw [heq_M]; exact ((hL t).add (hV_lsm_L2 M t.succ)).2
        have hcont_t : ∀ᵐ ω ∂P, ContinuousAt
            (fun u ↦ condVaR P (H t.castSucc)
              (-(fun ω' ↦ L t ω' +
                ∑ j : Fin (N_step s + 1),
                  β_ideal j * basisVec (Φ s) (N_step s) (S s.castSucc ω') j)) u ω)
            α := by
          have hsum_cast : ∀ {s₁ s₂ : Fin T} (h : s₁ = s₂)
              (w : Fin (N_step s₂ + 1) → ℝ) (ω' : Ω),
              (∑ j : Fin (N_step s₁ + 1),
                w (j.cast (congrArg (· + 1) (congrArg N_step h))) *
                  basisVec (Φ s₁) (N_step s₁) (S s₁.castSucc ω') j) =
              ∑ j : Fin (N_step s₂ + 1),
                w j * basisVec (Φ s₂) (N_step s₂) (S s₂.castSucc ω') j := by
            intro s₁ s₂ h w ω'; subst h; rfl
          let v0 : Fin (N_step ⟨t.1 + 1, ht_lt⟩ + 1) → ℝ :=
            fun j ↦ β_ideal (j.cast (congrArg (· + 1) (congrArg N_step hs_eq)))
          have heq_sum :
              (fun ω' ↦ L t ω' + ∑ j : Fin (N_step ⟨t.1 + 1, ht_lt⟩ + 1),
                v0 j * basisVec (Φ ⟨t.1 + 1, ht_lt⟩) (N_step ⟨t.1 + 1, ht_lt⟩) (S t.succ ω') j) =
              fun ω' ↦ L t ω' + ∑ j : Fin (N_step s + 1),
                β_ideal j * basisVec (Φ s) (N_step s) (S s.castSucc ω') j := by
            ext ω'; congr 1
            have hS : S t.succ ω' = S (⟨t.1 + 1, ht_lt⟩ : Fin T).castSucc ω' := by rw [hs_eq, hs]
            rw [hS]; exact hsum_cast hs_eq β_ideal ω'
          simpa only [heq_sum] using hcont_all t ht_lt v0
        rw [hfun_eq]
        exact tendstoInMeasure_condCostOfCapitalVaR_cashflow_plus_linear_comb
          (hm0t t) (hH t.castSucc) (hη t) hα (N_step s) (Φ s) (S s.castSucc)
          (L t) (hL t).2 hbasis_s
          β_ideal β_samp (hsample_meas · s) hZM_L2_sum hβ_conv hcont_t
    obtain ⟨zt, hzt_meas, hzt_eq⟩ := hmarkov_ideal t
    have hZt_fun : Zt = fun ω ↦ zt (S t.castSucc ω) := hzt_eq
    have hindep_t : iIndepFun (fun i ω ↦ S_seq i ω t.castSucc) P :=
      hindep_seq.comp (fun _ X ↦ X t.castSucc) (fun _ ↦ measurable_pi_apply t.castSucc)
    have hident_t : ∀ i : ℕ,
        @IdentDistrib Ω Ω (Fin d → ℝ) m0 m0 inferInstance
          (fun ω ↦ S_seq i ω t.castSucc) (S t.castSucc) P P :=
      fun i ↦ hident_seq i t.castSucc
    have hterm_t : ∀ (M : ℕ) (j : Fin (N_step t + 1)),
        MemLp (fun ω ↦ (idealBeta P (Φ t) (S t.castSucc) (N_step t)
          (fun ω' ↦ zt (S t.castSucc ω')) j -
          sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) j) *
          basisVec (Φ t) (N_step t) (S t.castSucc ω) j) 2 P := by
      intro M j
      have hdiff_eq : (fun ω ↦ (idealBeta P (Φ t) (S t.castSucc) (N_step t)
          (fun ω' ↦ zt (S t.castSucc ω')) j -
          sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) j) *
          basisVec (Φ t) (N_step t) (S t.castSucc ω) j) =
          (fun ω ↦ idealBeta P (Φ t) (S t.castSucc) (N_step t) (fun ω' ↦ zt (S t.castSucc ω')) j *
            basisVec (Φ t) (N_step t) (S t.castSucc ω) j) -
          (fun ω ↦ sampleOlsBeta (Φ t) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) j *
            basisVec (Φ t) (N_step t) (S t.castSucc ω) j) :=
        funext fun ω ↦ by simp only [Pi.sub_apply]; ring
      rw [hdiff_eq]
      exact ((hbasis_L2 t j).2.const_mul _).sub (hsample_prod_L2 M t j).2
    have hstab_t := (tendstoInMeasure_sampleProjection_of_iIndep (Φ t) (S t.castSucc) (N_step t)
      zt hzt_meas ZM (fun i ω ↦ S_seq i ω t.castSucc)
      (fun M ω i ↦ evalSample M t ω i (ZM M)) hindep_t hident_t
      (hbasis_meas t) (fun j ↦ (hbasis_L2 t j).2) (hZt_fun ▸ hZt_L2.2) hmH0 (hmFut t)
      (hgram_pos t) (fun M j ↦ hsample_meas M t j) hterm_t
      (fun M i ↦ by have h := hcond_mom_step M t zt hzt_eq i; rw [hzt_eq] at h; exact h)
      (fun M ↦ by have h := hZM_fut M t; rw [hzt_eq] at h; exact h)
      (hZt_fun ▸ hZ_tend)).2
    have hstep_eq : ∀ M : ℕ,
        idealLsmValueByStep P Φ S φ L N_step t.castSucc -
          lsmValueByStep Φ S (D_sample M) (evalSample M) φ L N_step t.castSucc =
        idealProjection P (Φ t) (S t.castSucc) (N_step t) (fun ω ↦ zt (S t.castSucc ω)) -
          fun ω ↦ sampleProjection (Φ t) (S t.castSucc) (N_step t) M (D_sample M t ω)
            (fun i : Fin M ↦ evalSample M t ω i (ZM M)) ω := by
      intro M; ext ω
      simp only [Pi.sub_apply]
      rw [idealLsmValueByStep_step, lsmValueByStep_step]
      change idealProjection P (Φ t) (S t.castSucc) (N_step t) Zt ω - _ = _
      rw [hZt_fun]
    convert hstab_t using 2
    ext ω
    exact congrArg (condL2Norm P mH0 · ω) (hstep_eq _)

/-- **Theorem 3**: for $\phi_{t,\alpha}$ (`condCostOfCapitalVaR`), if
$u \mapsto \mathrm{VaR}_{t,u}(-(L_{t+1} + v^\top \mathbf{\Phi}_{t+1,N}))$ is a.s. continuous at
$u = \alpha$ for every $v \in \mathbb{R}^{N+1}$, the population Gram matrices are positive
definite, $(S_t)$ is independent of $\mathcal{H}_0$, and the i.i.d. simulated trajectories
satisfy the conditional second-moment condition Eq. (18), then for every
$t \in \{0, \dots, T-1\}$,
$$\big\|\widehat{V}_{N,t,\alpha}(L) - \widehat{V}^{(M)}_{N,t,\alpha}(L)\big\|_2
  \xrightarrow{\mathbb{P}} 0 \quad \text{as } M \to \infty.$$ -/
theorem tendstoInMeasure_condL2Norm_idealLsmValue_var_sub_lsmValue {P : Measure Ω}
    [IsProbabilityMeasure P] {T d : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (S_seq : ℕ → Ω → Fin (T + 1) → Fin d → ℝ)
    (evalSample : (M : ℕ) → Fin T → Ω → Fin M → (Ω → ℝ) → ℝ)
    (η : Fin T → ℝ) (hη : ∀ t, 0 ≤ η t) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin T → Ω → ℝ) (N : ℕ)
    (hindep_seq : iIndepFun S_seq P)
    (hident_seq : ∀ (i : ℕ) (t : Fin (T + 1)), IdentDistrib (fun ω ↦ S_seq i ω t) (S t) P P)
    {mH0 : MeasurableSpace Ω}
    (hm0t : ∀ t : Fin T, mH0 ≤ H t.castSucc) (hH : ∀ t : Fin (T + 1), H t ≤ m0)
    (hmH0 : mH0 ≤ m0)
    (mFuture : Fin T → MeasurableSpace Ω) (hmFut : ∀ t : Fin T, mFuture t ≤ mH0)
    (hindep_SH0 : ∀ s : Fin T, Indep (MeasurableSpace.comap (S s.castSucc) inferInstance) mH0 P)
    (hS_meas : ∀ s : Fin T, @Measurable Ω _ m0 _ (S s.castSucc))
    (hL : ∀ t : Fin T, InCondL2 P (H t.succ) (L t))
    (hbasis_L2 : ∀ (s : Fin T) (j : Fin (N + 1)),
      InCondL2 P (H s.castSucc) (fun ω ↦ basisVec (Φ s) N (S s.castSucc ω) j))
    (hbasis_meas : ∀ (s : Fin T) (j : Fin (N + 1)),
      Measurable (fun x : Fin d → ℝ ↦ basisVec (Φ s) N x j))
    (hgram_pos : ∀ s : Fin T, (idealGramMatrix P (Φ s) (S s.castSucc) N).PosDef)
    (hmarkov_ideal : ∀ t : Fin T, ∃ zt : (Fin d → ℝ) → ℝ,
      Measurable zt ∧
      condCostOfCapitalVaR P (H t.castSucc) (η t) α
        (L t + idealLsmValue P Φ S
          (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) =
        fun ω ↦ zt (S t.castSucc ω))
    (hsample_meas : ∀ (M : ℕ) (s : Fin T) (j : Fin (N + 1)),
      StronglyMeasurable[mH0]
        (fun ω ↦ sampleOlsBeta (Φ s) N M (fun i : Fin M ↦ S_seq i ω s.castSucc)
          (fun i ↦ evalSample M s ω i
            (condCostOfCapitalVaR P (H s.castSucc) (η s) α
              (L s + lsmValue Φ S (fun r ω' i' ↦ S_seq i' ω' r.castSucc) (evalSample M)
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N s.succ))) j))
    (hsample_prod_L2 : ∀ (M : ℕ) (s : Fin T) (j : Fin (N + 1)),
      InCondL2 P (H s.castSucc)
        (fun ω ↦ sampleOlsBeta (Φ s) N M (fun i : Fin M ↦ S_seq i ω s.castSucc)
          (fun i ↦ evalSample M s ω i
            (condCostOfCapitalVaR P (H s.castSucc) (η s) α
              (L s + lsmValue Φ S (fun r ω' i' ↦ S_seq i' ω' r.castSucc) (evalSample M)
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N s.succ))) j *
          basisVec (Φ s) N (S s.castSucc ω) j))
    (hcond_mom_step : ∀ (M : ℕ) (t : Fin T) (zt : (Fin d → ℝ) → ℝ),
      (condCostOfCapitalVaR P (H t.castSucc) (η t) α
        (L t + idealLsmValue P Φ S
          (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) =
        fun ω ↦ zt (S t.castSucc ω)) →
      ∀ i : Fin M,
        MemLp (fun ω ↦ evalSample M t ω i
          (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValue Φ S (fun r ω' k ↦ S_seq k ω' r.castSucc)
              (evalSample M) (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ)) -
          zt (S_seq i ω t.castSucc)) 2 P ∧
        P[fun ω' ↦ (evalSample M t ω' i
          (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValue Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
              (evalSample M) (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ)) -
          zt (S_seq i ω' t.castSucc)) ^ 2 | mFuture t] =ᵐ[P]
          P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + lsmValue Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
              (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω' -
            condCostOfCapitalVaR P (H t.castSucc) (η t) α
              (L t + idealLsmValue P Φ S
                (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω') ^ 2 |
            mFuture t])
    (hZM_fut : ∀ (M : ℕ) (t : Fin T),
      P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
          (L t + lsmValue Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
            (evalSample M)
            (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω' -
          condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + idealLsmValue P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc)
                (η r) α) L N t.succ) ω') ^ 2 | mH0] =ᵐ[P]
        P[fun ω' ↦ (condCostOfCapitalVaR P (H t.castSucc) (η t) α
          (L t + lsmValue Φ S (fun r ω'' k ↦ S_seq k ω'' r.castSucc)
            (evalSample M)
            (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω' -
          condCostOfCapitalVaR P (H t.castSucc) (η t) α
            (L t + idealLsmValue P Φ S
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t.succ) ω') ^ 2 |
          mFuture t])
    (hcont_all : ∀ (t : Fin T) (v : Fin (N + 1) → ℝ), ∀ᵐ ω ∂P,
      ContinuousAt
        (fun u ↦ condVaR P (H t.castSucc)
          (-(fun ω' ↦ L t ω' +
            if h : t.1 + 1 < T then
              ∑ j : Fin (N + 1), v j * basisVec (Φ ⟨t.1 + 1, h⟩) N (S t.succ ω') j
            else 0)) u ω)
        α) :
    ∀ t : Fin (T + 1),
      TendstoInMeasure P
        (fun M : ℕ ↦ condL2Norm P mH0
          (idealLsmValue P Φ S (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t -
            lsmValue Φ S (fun r ω i ↦ S_seq i ω r.castSucc) (evalSample M)
              (fun r ↦ condCostOfCapitalVaR P (H r.castSucc) (η r) α) L N t))
        atTop 0 :=
  tendstoInMeasure_condL2Norm_idealLsmValue_var_sub_lsmValue_byStep
    Φ S S_seq evalSample η hη hα L (fun _ ↦ N) hindep_seq hident_seq hm0t hH hmH0
    mFuture hmFut hindep_SH0 hS_meas hL hbasis_L2 hbasis_meas hgram_pos hmarkov_ideal
    hsample_meas hsample_prod_L2 hcond_mom_step hZM_fut
    fun t ht v ↦ by simpa [ht] using hcont_all t v

end VaRLsmTheorem3

end Papers.arxiv_2101_10947
