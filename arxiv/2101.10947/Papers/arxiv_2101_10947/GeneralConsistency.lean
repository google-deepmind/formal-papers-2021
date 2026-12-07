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

public import Papers.arxiv_2101_10947.CostOfCapital

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.Integration

/-!
# General Consistency Results for Idealized Least Squares Monte Carlo

This module formalizes the $L^2$-continuity and basis-expansion consistency results of
Section 3.1 (*General convergence results*) of
Hampus Engsner, *Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions*
(`arXiv:2101.10947v2`):

1. **Conditional $L^1$-Lipschitz implies $L^2$-continuity**:
   `isL2Continuous_of_condL1Lipschitz` (Lemma 3).
2. **Idealized LSM convergence as $N \to \infty$**:
   `tendsto_condL2Norm_idealLsmValue_sub_timePhiValue`, almost-sure conditional $L^2$-norm
   convergence `tendsto_condL2Norm_idealLsmValue_sub_timePhiValue_ae`, and the constant-$S_0$
   ($\mathcal{F}_0 = \{\emptyset, \Omega\}$) companion `tendsto_condL2Norm_idealLsmValue_const_init`
   using `idealLsmValueConstInit` (Lemma 1).
3. **One-step and multi-step error propagation**:
   `condL2Norm_oneStep_error_propagation` and `condL2Norm_multiStep_error_propagation`
   (Remark 3).

## Main declarations

* `Papers.arxiv_2101_10947.isL2Continuous_of_condL1Lipschitz`
* `Papers.arxiv_2101_10947.idealLsmValueConstInit`
* `Papers.arxiv_2101_10947.tendsto_condL2Norm_idealLsmValue_sub_timePhiValue`
* `Papers.arxiv_2101_10947.tendsto_condL2Norm_idealLsmValue_sub_timePhiValue_ae`
* `Papers.arxiv_2101_10947.tendsto_condL2Norm_idealLsmValue_const_init`
* `Papers.arxiv_2101_10947.condL2Norm_oneStep_error_propagation`
* `Papers.arxiv_2101_10947.condL2Norm_multiStep_error_propagation`

## Source correspondence

Source file: `HampusEngsner_20210412.tex` (`arXiv:2101.10947v2`):

* Lemma 1: `tendsto_condL2Norm_idealLsmValue_sub_timePhiValue`,
  `tendsto_condL2Norm_idealLsmValue_sub_timePhiValue_ae`,
  `tendsto_condL2Norm_idealLsmValue_const_init`.
* Lemma 3: `isL2Continuous_of_condL1Lipschitz`.
* Remark 3: `condL2Norm_oneStep_error_propagation`,
  `condL2Norm_multiStep_error_propagation`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2101_10947

/-! ### Private $L^2$ Helpers -/

section PrivateHelpers

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_memLp_two {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma memLp_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma markov_nonneg_sq_le {P : Measure Ω} {f : Ω → ℝ}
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

private lemma condL2Norm_ae_eq_const_of_inCondL2 {P : Measure Ω} [IsProbabilityMeasure P]
    {mG mH0 : MeasurableSpace Ω} (hmH0 : mH0 ≤ m0) (hindep : Indep mG mH0 P)
    {Z : Ω → ℝ} (hZ : InCondL2 P mG Z) :
    condL2Norm P mH0 Z =ᵐ[P] fun _ ↦ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  let g : Ω → ℝ := hZ.1.mk Z
  have hg_sm : StronglyMeasurable[mG] g := hZ.1.stronglyMeasurable_mk
  have hZg : Z =ᵐ[P] g := hZ.1.ae_eq_mk
  have hg_L2 : MemLp g 2 P := hZ.2.ae_eq hZg
  have hind_g : Indep mH0 (MeasurableSpace.comap g inferInstance) P :=
    fun t1 t2 ht1 ⟨u, hu, htu⟩ ↦ hindep.symm t1 t2 ht1 (htu ▸ hg_sm.measurable hu)
  have hconst_g := condL2Norm_ae_eq_const_of_indep hmH0 hg_L2 hind_g
  have hsq_ae : (fun ω ↦ (Z ω) ^ 2) =ᵐ[P] fun ω ↦ (g ω) ^ 2 :=
    hZg.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hce_ae : P[fun ω ↦ (Z ω) ^ 2 | mH0] =ᵐ[P] P[fun ω ↦ (g ω) ^ 2 | mH0] :=
    condExp_congr_ae hsq_ae
  have hint_eq : ∫ ω, (g ω) ^ 2 ∂P = ∫ ω, (Z ω) ^ 2 ∂P :=
    integral_congr_ae hsq_ae.symm
  filter_upwards [hce_ae, hconst_g] with ω h1 h2
  rw [condL2Norm_apply, h1, ← condL2Norm_apply, h2, hint_eq]

end PrivateHelpers

/-! ### $L^1$-Lipschitz Implies $L^2$-Continuity and General LSM Convergence -/

section GeneralConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Lemma 3**: if `φt` is conditional-$L^1$ $K$-Lipschitz
with `K > 0`, then `φt` is $L^2$-continuous (`IsL2Continuous`). -/
theorem isL2Continuous_of_condL1Lipschitz {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt mHt1 mH0 : MeasurableSpace Ω} (hm : mHt ≤ m0) (hm0t : mH0 ≤ mHt)
    {φt : (Ω → ℝ) → (Ω → ℝ)} {K : ℝ} (hK : 0 < K)
    (hφ_L2 : ∀ {Z : Ω → ℝ}, InCondL2 P mHt1 Z → InCondL2 P mHt (φt Z))
    (hφ_lip : ∀ {X Y : Ω → ℝ}, InCondL2 P mHt1 X → InCondL2 P mHt1 Y →
      (fun ω ↦ |φt X ω - φt Y ω|) ≤ᵐ[P] fun ω ↦ K * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω) :
    IsL2Continuous P mHt1 mH0 φt := by
  intro X Xn hX hXn hconv
  have hpointwise : ∀ n : ℕ, condL2Norm P mH0 (φt X - φt (Xn n)) ≤ᵐ[P]
      fun ω ↦ K * condL2Norm P mH0 (X - Xn n) ω := by
    intro n
    have hdiff_L2 : MemLp (X - Xn n) 2 P := hX.2.sub (hXn n).2
    have hφdiff_L2 : MemLp (φt X - φt (Xn n)) 2 P := (hφ_L2 hX).2.sub (hφ_L2 (hXn n)).2
    have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
    have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
      (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
    have hnonneg_ae : ∀ᵐ ω ∂P, |X ω - Xn n ω| ∈ Set.Ici (0 : ℝ) :=
      ae_of_all P fun _ ↦ abs_nonneg _
    have hjensen := hcvx.map_condExp_le hm hcont hnonneg_ae isClosed_Ici
      (hdiff_L2.abs.integrable one_le_two)
      (by simpa [Function.comp_def, sq_abs] using integrable_sq_of_memLp_two hdiff_L2)
    have hce_nonneg : 0 ≤ᵐ[P] P[fun ω' ↦ |X ω' - Xn n ω'| | mHt] :=
      condExp_nonneg (ae_of_all P fun ω ↦ abs_nonneg _)
    have hsq_le : (fun ω ↦ (φt X ω - φt (Xn n) ω) ^ 2) ≤ᵐ[P]
        fun ω ↦ K ^ 2 * P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mHt] ω := by
      filter_upwards [hφ_lip hX (hXn n), hjensen, hce_nonneg] with ω h1 h2 h3
      have hsq1 : (φt X ω - φt (Xn n) ω) ^ 2 ≤
          (K * P[fun ω' ↦ |X ω' - Xn n ω'| | mHt] ω) ^ 2 := by
        rw [← sq_abs (φt X ω - φt (Xn n) ω)]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg hK.le h3)]; exact h1)
      have hsq2 : (P[fun ω' ↦ |X ω' - Xn n ω'| | mHt] ω) ^ 2 ≤
          P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mHt] ω := by
        simpa [Function.comp_def, sq_abs] using h2
      calc (φt X ω - φt (Xn n) ω) ^ 2
          ≤ (K * P[fun ω' ↦ |X ω' - Xn n ω'| | mHt] ω) ^ 2 := hsq1
        _ = K ^ 2 * (P[fun ω' ↦ |X ω' - Xn n ω'| | mHt] ω) ^ 2 := by ring
        _ ≤ K ^ 2 * P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mHt] ω :=
            mul_le_mul_of_nonneg_left hsq2 (sq_nonneg K)
    have hce_mono := condExp_mono (m := mH0) (integrable_sq_of_memLp_two hφdiff_L2)
      (integrable_condExp.const_mul (K ^ 2)) hsq_le
    obtain ⟨g_ce, hg_ce⟩ : ∃ g_ce : Ω → ℝ, g_ce = P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mHt] := ⟨_, rfl⟩
    have hce_mul : P[fun x ↦ K ^ 2 * g_ce x | mH0] =ᵐ[P] fun x ↦ K ^ 2 * P[g_ce | mH0] x :=
      condExp_smul (m₀ := m0) (μ := P) (K ^ 2) g_ce mH0
    have hce_tower :
        P[P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mHt] | mH0] =ᵐ[P]
          P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mH0] :=
      condExp_condExp_of_le hm0t hm
    filter_upwards [hce_mono, hce_mul, hce_tower] with ω ha hb hc
    have hbound : P[fun ω' ↦ (φt X ω' - φt (Xn n) ω') ^ 2 | mH0] ω ≤
        K ^ 2 * P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mH0] ω := by
      have ha' : P[fun ω' ↦ (φt X ω' - φt (Xn n) ω') ^ 2 | mH0] ω ≤
          P[fun x ↦ K ^ 2 * g_ce x | mH0] ω := by simpa [hg_ce] using ha
      rw [hb, hg_ce, hc] at ha'
      exact ha'
    simp only [condL2Norm_apply]
    calc Real.sqrt (P[fun ω' ↦ (φt X ω' - φt (Xn n) ω') ^ 2 | mH0] ω)
        ≤ Real.sqrt (K ^ 2 * P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mH0] ω) := Real.sqrt_le_sqrt hbound
      _ = K * Real.sqrt (P[fun ω' ↦ (X ω' - Xn n ω') ^ 2 | mH0] ω) := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
  rw [tendstoInMeasure_iff_dist] at hconv ⊢
  intro ε hε
  have hεK : 0 < ε / K := div_pos hε hK
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv (ε / K) hεK)
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  refine measure_mono_ae ?_
  filter_upwards [hpointwise n] with ω hω hmem
  simp only [Pi.zero_apply, Real.dist_eq, sub_zero,
    abs_of_nonneg (condL2Norm_nonneg _ _ _ _)] at hmem ⊢
  have h1 : ε ≤ K * condL2Norm P mH0 (X - Xn n) ω := hmem.trans hω
  rwa [div_le_iff₀ hK, mul_comm]

private lemma tendstoInMeasure_of_tendsto_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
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
          markov_nonneg_sq_le hint hε
      _ = ENNReal.ofReal ((∫ ω, (Zn n ω) ^ 2 ∂P) / ε ^ 2) := by
          rw [integral_sq_condL2Norm_eq hm]
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((∫ ω, (Zn n ω) ^ 2 ∂P) / ε ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (htend.div_const (ε ^ 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hmarkov

private lemma tendsto_integral_sq_of_tendstoInMeasure_ae_const {P : Measure Ω}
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

private lemma basisVec_castSucc {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ) (M : ℕ)
    (s : Fin d → ℝ) (j : Fin (M + 1)) :
    basisVec Φt (M + 1) s j.castSucc = basisVec Φt M s j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    change basisVec Φt (M + 1) s i.castSucc.succ = basisVec Φt M s i.succ
    simp [basisVec_succ]

private lemma linComb_basisVec_nested {d : ℕ} (Φt : ℕ → (Fin d → ℝ) → ℝ)
    {N M : ℕ} (hNM : N ≤ M) (γ : Fin (N + 1) → ℝ) :
    ∃ γ' : Fin (M + 1) → ℝ, ∀ s : Fin d → ℝ,
      (∑ j : Fin (M + 1), γ' j * basisVec Φt M s j) =
        ∑ j : Fin (N + 1), γ j * basisVec Φt N s j := by
  refine ⟨fun j ↦ if h : j.val < N + 1 then γ ⟨j.val, h⟩ else 0, fun s ↦ ?_⟩
  induction M, hNM using Nat.le_induction with
  | base =>
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
  | succ m hle ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (m + 1)).val < N + 1) := by
      simp only [Fin.val_last]
      omega
    simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
    rw [← ih]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc, basisVec_castSucc]

private lemma idealGramMatrix_zero {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) :
    idealGramMatrix P Φt St 0 = 1 := by
  ext j k
  fin_cases j
  fin_cases k
  simp [idealGramMatrix_apply, basisVec_zero]

private lemma idealProjection_zero {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (Z : Ω → ℝ) (ω : Ω) :
    idealProjection P Φt St 0 Z ω = ∫ ω', Z ω' ∂P := by
  simp [idealProjection_apply, idealBeta_def, idealGramMatrix_zero, idealCrossVec_apply,
    basisVec_zero]

private lemma ae_eq_const_of_inCondL2_bot {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : InCondL2 P ⊥ Z) : ∃ c : ℝ, Z =ᵐ[P] fun _ ↦ c := by
  let g : Ω → ℝ := hZ.1.mk Z
  have hg_sm : StronglyMeasurable[⊥] g := hZ.1.stronglyMeasurable_mk
  have hZg : Z =ᵐ[P] g := hZ.1.ae_eq_mk
  have ⟨ω₀⟩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr h]
    rw [measure_univ] at h0
    exact one_ne_zero h0
  have hms : @MeasurableSet Ω ⊥ (g ⁻¹' {g ω₀}) :=
    hg_sm.measurable (measurableSet_singleton (g ω₀))
  have huniv : g ⁻¹' {g ω₀} = Set.univ := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hms with h0 | h1
    · exfalso
      have hmem : ω₀ ∈ g ⁻¹' {g ω₀} := rfl
      rw [h0] at hmem
      exact hmem
    · exact h1
  refine ⟨g ω₀, hZg.mono fun ω hω ↦ ?_⟩
  have hmem : ω ∈ g ⁻¹' {g ω₀} := huniv.symm ▸ Set.mem_univ ω
  exact hω.trans hmem

private lemma sq_integral_le_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
  let c : ℝ := ∫ ω, f ω ∂P
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P := integrable_sq_of_memLp_two hf
  have hvar : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * c * f ω + c ^ 2 := by
    ext ω; ring
  have hint12 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * c * f ω) P :=
    hf2.sub (hf1.const_mul (2 * c))
  rw [hexp, integral_add hint12 (integrable_const (c ^ 2)),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const] at hvar
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hvar
  dsimp [c] at hvar
  nlinarith

private lemma inCondL2_idealProjection {P : Measure Ω} {d : ℕ} {mF : MeasurableSpace Ω}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ) (Z : Ω → ℝ)
    (hbasis : ∀ j : Fin (N + 1), InCondL2 P mF (fun ω ↦ basisVec Φt N (St ω) j)) :
    InCondL2 P mF (idealProjection P Φt St N Z) := by
  refine ⟨?_, ?_⟩
  · have heq_proj : idealProjection P Φt St N Z =
        fun ω ↦ ∑ j : Fin (N + 1), idealBeta P Φt St N Z j * basisVec Φt N (St ω) j := by
      ext ω; exact idealProjection_apply _ _ _ _ _ ω
    rw [heq_proj]
    have hsum_asm : ∀ s : Finset (Fin (N + 1)),
        AEStronglyMeasurable[mF]
          (fun ω ↦ ∑ j ∈ s, idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) P := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [aestronglyMeasurable_const]
      | @insert a s ha ih =>
        have hstep :
            (fun ω ↦ ∑ j ∈ insert a s,
              idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) =
            (fun ω ↦ idealBeta P Φt St N Z a * basisVec Φt N (St ω) a) +
            (fun ω ↦ ∑ j ∈ s, idealBeta P Φt St N Z j * basisVec Φt N (St ω) j) := by
          ext ω; simp [Finset.sum_insert ha]
        rw [hstep]
        exact ((hbasis a).1.const_mul _).add ih
    exact hsum_asm Finset.univ
  · exact memLp_finset_sum' Finset.univ fun j _ ↦ (hbasis j).2.const_mul _

private lemma tendsto_integral_sq_phi_step {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hmH0 : mH0 ≤ m0)
    (hindep_FH0 : ∀ t, Indep (F t) mH0 P)
    {φ : Fin T → (Ω → ℝ) → (Ω → ℝ)} {L : Fin T → Ω → ℝ}
    (t : Fin T) (hLt : InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ {Z : Ω → ℝ}, InCondL2 P (F t.succ) Z → InCondL2 P (F t.castSucc) (φ t Z))
    (hφ_meas : ∀ {Z : Ω → ℝ},
      InCondL2 P (F t.succ) Z → StronglyMeasurable[F t.castSucc] (φ t Z))
    (hφ_cont : IsL2Continuous P (H t.succ) mH0 (φ t))
    {V_next : Ω → ℝ} {Vhat_next : ℕ → Ω → ℝ}
    (hV_F : InCondL2 P (F t.succ) V_next)
    (hVhat_F : ∀ N : ℕ, InCondL2 P (F t.succ) (Vhat_next N))
    (htend_next : Tendsto (fun N : ℕ ↦ ∫ ω, (Vhat_next N ω - V_next ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω, (φ t (L t + V_next) ω - φ t (L t + Vhat_next N) ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  let X : Ω → ℝ := L t + V_next
  let Xn : ℕ → Ω → ℝ := fun N ↦ L t + Vhat_next N
  have hX_H : InCondL2 P (H t.succ) X := (hLt.add hV_F).mono_measurableSpace (hFH t.succ)
  have hXn_H : ∀ N : ℕ, InCondL2 P (H t.succ) (Xn N) :=
    fun N ↦ (hLt.add (hVhat_F N)).mono_measurableSpace (hFH t.succ)
  have hdiff_eq : ∀ N : ℕ, X - Xn N = V_next - Vhat_next N := by
    intro N; ext ω; simp [X, Xn]
  have hdiff_tend : Tendsto (fun N ↦ ∫ ω, ((X - Xn N) ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hsq_eq : (fun N ↦ ∫ ω, ((X - Xn N) ω) ^ 2 ∂P) =
        fun N ↦ ∫ ω, (Vhat_next N ω - V_next ω) ^ 2 ∂P := by
      ext N; congr 1; ext ω; rw [hdiff_eq]; simp only [Pi.sub_apply]; ring
    rw [hsq_eq]
    exact htend_next
  have hX_meas : TendstoInMeasure P (fun N ↦ condL2Norm P mH0 (X - Xn N)) atTop 0 :=
    tendstoInMeasure_of_tendsto_integral_sq hmH0 hdiff_tend
  have hφ_meas_conv :
      TendstoInMeasure P (fun N ↦ condL2Norm P mH0 (φ t X - φ t (Xn N))) atTop 0 :=
    hφ_cont X Xn hX_H hXn_H hX_meas
  have hφ_const : ∀ N : ℕ, condL2Norm P mH0 (φ t X - φ t (Xn N)) =ᵐ[P]
      fun _ ↦ Real.sqrt (∫ ω, ((φ t X - φ t (Xn N)) ω) ^ 2 ∂P) := by
    intro N
    have hdiff_L2 : MemLp (φ t X - φ t (Xn N)) 2 P :=
      (hφ_markov (hLt.add hV_F)).2.sub (hφ_markov (hLt.add (hVhat_F N))).2
    have hsm : StronglyMeasurable[F t.castSucc] (φ t X - φ t (Xn N)) :=
      (hφ_meas (hLt.add hV_F)).sub (hφ_meas (hLt.add (hVhat_F N)))
    have hF_le : F t.castSucc ≤ m0 := (hFH t.castSucc).trans (hH t.castSucc)
    have hind_symm : Indep mH0 (F t.castSucc) P := (hindep_FH0 t.castSucc).symm
    have hindep_m0 : Indep mH0 (MeasurableSpace.comap (φ t X - φ t (Xn N)) inferInstance) P :=
      fun t1 t2 ht1 ⟨u, hu, htu⟩ ↦ hind_symm t1 t2 ht1 (htu ▸ hsm.measurable hu)
    have hce : (fun _ : Ω ↦ ∫ ω', ((φ t X - φ t (Xn N)) ω') ^ 2 ∂P) =ᵐ[P]
        P[fun ω ↦ ((φ t X - φ t (Xn N)) ω) ^ 2 | mH0] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hmH0 (integrable_sq_of_memLp_two hdiff_L2)
        (fun _ _ _ ↦ integrableOn_const (hs := measure_ne_top P _)) ?_
        (aestronglyMeasurable_const (m := mH0))
      intro s hs _
      have hind := hindep_m0.setIntegral_eq_mul hmH0 (hsm.mono hF_le).aemeasurable hs
        ((continuous_pow 2).aestronglyMeasurable)
      rw [hind, setIntegral_const, smul_eq_mul]
    filter_upwards [hce.symm] with ω hω
    rw [condL2Norm_apply, hω]
  simpa only [X, Xn, Pi.sub_apply] using
    tendsto_integral_sq_of_tendstoInMeasure_ae_const hmH0 hφ_const hφ_meas_conv

private lemma tendsto_integral_sq_idealProjection_step {P : Measure Ω} {d : ℕ}
    {mF : MeasurableSpace Ω}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ)
    (hbasis_L2 : ∀ (N : ℕ) (j : Fin (N + 1)), InCondL2 P mF (fun ω ↦ basisVec Φt N (St ω) j))
    (hgram_pos : ∀ N : ℕ, (idealGramMatrix P Φt St N).PosDef)
    (hdense : ∀ {Z : Ω → ℝ}, InCondL2 P mF Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j) ^ 2 ∂P < ε)
    {Y : Ω → ℝ} {Yn : ℕ → Ω → ℝ}
    (hY_in : InCondL2 P mF Y) (hYn_L2 : ∀ N : ℕ, MemLp (Yn N) 2 P)
    (hφ_L2_conv : Tendsto (fun N : ℕ ↦ ∫ ω, (Y ω - Yn N ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∫ ω, (idealProjection P Φt St N (Yn N) ω - Y ω) ^ 2 ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, γ0, hγ0⟩ := hdense hY_in (ε / 8) (by positivity)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hφ_L2_conv (ε / 16) (by positivity)
  refine ⟨max N0 N1, fun N hN ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := linComb_basisVec_nested Φt (le_of_max_le_left hN) γ0
  let Phat : Ω → ℝ := idealProjection P Φt St N (Yn N)
  let B : Ω → ℝ := fun ω ↦ ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j
  have hY_L2 : MemLp Y 2 P := hY_in.2
  have hPhat_L2 : MemLp Phat 2 P := (inCondL2_idealProjection Φt St N (Yn N) (hbasis_L2 N)).2
  have hB_L2 : MemLp B 2 P :=
    memLp_finset_sum' Finset.univ fun j _ ↦ (hbasis_L2 N j).2.const_mul _
  have hopt := integral_sq_sub_idealProjection_le Φt St N
    (fun j ↦ (hbasis_L2 N j).2) (hYn_L2 N) (hgram_pos N) γ
  have hYn_B : ∫ ω, (Yn N ω - B ω) ^ 2 ∂P ≤
      2 * (∫ ω, (Yn N ω - Y ω) ^ 2 ∂P) + 2 * (∫ ω, (Y ω - B ω) ^ 2 ∂P) := by
    have hpt : (fun ω ↦ (Yn N ω - B ω) ^ 2) ≤
        fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg ((Yn N ω - Y ω) - (Y ω - B ω))]
    have h1 := integrable_sq_of_memLp_two ((hYn_L2 N).sub hB_L2)
    have h2 := ((integrable_sq_of_memLp_two ((hYn_L2 N).sub hY_L2)).const_mul 2).add
      ((integrable_sq_of_memLp_two (hY_L2.sub hB_L2)).const_mul 2)
    calc ∫ ω, (Yn N ω - B ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Yn N ω - Y ω) ^ 2 + 2 * (Y ω - B ω) ^ 2) ∂P := integral_mono h1 h2 hpt
      _ = 2 * (∫ ω, (Yn N ω - Y ω) ^ 2 ∂P) + 2 * (∫ ω, (Y ω - B ω) ^ 2 ∂P) := by
        have hint1 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
          (integrable_sq_of_memLp_two ((hYn_L2 N).sub hY_L2)).const_mul 2
        have hint2 : Integrable (fun ω ↦ 2 * (Y ω - B ω) ^ 2) P :=
          (integrable_sq_of_memLp_two (hY_L2.sub hB_L2)).const_mul 2
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hPhat_Y : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P ≤
      2 * (∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P) + 2 * (∫ ω, (Yn N ω - Y ω) ^ 2 ∂P) := by
    have hpt : (fun ω ↦ (Phat ω - Y ω) ^ 2) ≤
        fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg ((Phat ω - Yn N ω) - (Yn N ω - Y ω))]
    have h1 := integrable_sq_of_memLp_two (hPhat_L2.sub hY_L2)
    have h2 := ((integrable_sq_of_memLp_two (hPhat_L2.sub (hYn_L2 N))).const_mul 2).add
      ((integrable_sq_of_memLp_two ((hYn_L2 N).sub hY_L2)).const_mul 2)
    calc ∫ ω, (Phat ω - Y ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Phat ω - Yn N ω) ^ 2 + 2 * (Yn N ω - Y ω) ^ 2) ∂P := integral_mono h1 h2 hpt
      _ = 2 * (∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P) + 2 * (∫ ω, (Yn N ω - Y ω) ^ 2 ∂P) := by
        have hint1 : Integrable (fun ω ↦ 2 * (Phat ω - Yn N ω) ^ 2) P :=
          (integrable_sq_of_memLp_two (hPhat_L2.sub (hYn_L2 N))).const_mul 2
        have hint2 : Integrable (fun ω ↦ 2 * (Yn N ω - Y ω) ^ 2) P :=
          (integrable_sq_of_memLp_two ((hYn_L2 N).sub hY_L2)).const_mul 2
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
  have hYn_Y_lt : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P < ε / 16 := by
    have h1 := hN1 N (le_of_max_le_right hN)
    have hnonneg : 0 ≤ ∫ ω, (Y ω - Yn N ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at h1
    have hsymm : ∫ ω, (Yn N ω - Y ω) ^ 2 ∂P = ∫ ω, (Y ω - Yn N ω) ^ 2 ∂P := by
      congr 1; ext ω; ring
    linarith
  have hY_B_lt : ∫ ω, (Y ω - B ω) ^ 2 ∂P < ε / 8 := by
    have heqB : ∀ ω, B ω = ∑ j : Fin (N0 + 1), γ0 j * basisVec Φt N0 (St ω) j :=
      fun ω ↦ hγ (St ω)
    simpa only [heqB] using hγ0
  have hPhat_Yn_eq : ∫ ω, (Phat ω - Yn N ω) ^ 2 ∂P = ∫ ω, (Yn N ω - Phat ω) ^ 2 ∂P := by
    congr 1; ext ω; ring
  have htotal : ∫ ω, (Phat ω - Y ω) ^ 2 ∂P < ε := lt_of_le_of_lt hPhat_Y (by linarith)
  have hnonneg_tot : 0 ≤ ∫ ω, (Phat ω - Y ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_tot]
  exact htotal

/-- **Lemma 1**: if `(φ_t)_{t=0}^{T-1}` are $L^2$-continuous,
map Markovian functions of `S_{t+1}` to Markovian functions of `S_t` independent of `ℋ_0`, and the
approximation spaces `⋃ N, approxSubspace (Φ t) (S t) N` are $L^2(\mathbb{P})$-dense, then
`‖\widehat{V}_{N,t}(L) - V_t(L)‖_2 → 0` as `N → ∞` at every time step `t`. -/
theorem tendsto_condL2Norm_idealLsmValue_sub_timePhiValue {P : Measure Ω} [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (_hH : ∀ t, H t ≤ m0) (hmH0 : mH0 ≤ m0)
    (hindep_FH0 : ∀ t, Indep (F t) mH0 P)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ)
    (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ},
      InCondL2 P (F t.succ) Z → InCondL2 P (F t.castSucc) (φ t Z))
    (hφ_cont : ∀ t : Fin T, IsL2Continuous P (H t.succ) mH0 (φ t))
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)),
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ),
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      InCondL2 P (F t) (timePhiValue φ L t) ∧
      (∀ N : ℕ, InCondL2 P (F t) (idealLsmValue P Φ S φ L N t)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [timePhiValue_terminal]
    refine ⟨inCondL2_zero P (F (Fin.last T)), fun N ↦ ?_, ?_⟩
    · rw [idealLsmValue_terminal]
      exact inCondL2_zero P (F (Fin.last T))
    · simp [idealLsmValue_terminal]
  | cast t ih =>
    obtain ⟨hV_F, hVhat_F, htend_next⟩ := ih
    have hV_step : InCondL2 P (F t.castSucc) (timePhiValue φ L t.castSucc) := by
      rw [timePhiValue_step]
      exact hφ_markov t ((hL t).add hV_F)
    have hVhat_step :
        ∀ N : ℕ, InCondL2 P (F t.castSucc) (idealLsmValue P Φ S φ L N t.castSucc) := by
      intro N
      rw [idealLsmValue_step]
      exact inCondL2_idealProjection (Φ t) (S t.castSucc) N _ (hbasis_L2 t N)
    refine ⟨hV_step, hVhat_step, ?_⟩
    have hφ_L2_conv :
        Tendsto
          (fun N : ℕ ↦
            ∫ ω, (φ t (L t + timePhiValue φ L t.succ) ω -
              φ t (L t + idealLsmValue P Φ S φ L N t.succ) ω) ^ 2 ∂P)
          atTop (𝓝 0) := by
      let X : Ω → ℝ := L t + timePhiValue φ L t.succ
      let Xn : ℕ → Ω → ℝ := fun N ↦ L t + idealLsmValue P Φ S φ L N t.succ
      have hX_H : InCondL2 P (H t.succ) X := ((hL t).add hV_F).mono_measurableSpace (hFH t.succ)
      have hXn_H : ∀ N : ℕ, InCondL2 P (H t.succ) (Xn N) :=
        fun N ↦ ((hL t).add (hVhat_F N)).mono_measurableSpace (hFH t.succ)
      have hdiff_tend : Tendsto (fun N ↦ ∫ ω, ((X - Xn N) ω) ^ 2 ∂P) atTop (𝓝 0) := by
        have hsq_eq : (fun N ↦ ∫ ω, ((X - Xn N) ω) ^ 2 ∂P) =
            fun N ↦ ∫ ω, (idealLsmValue P Φ S φ L N t.succ ω -
              timePhiValue φ L t.succ ω) ^ 2 ∂P := by
          ext N; congr 1; ext ω; simp only [X, Xn, Pi.sub_apply, Pi.add_apply]; ring
        rw [hsq_eq]
        exact htend_next
      have hX_meas : TendstoInMeasure P (fun N ↦ condL2Norm P mH0 (X - Xn N)) atTop 0 :=
        tendstoInMeasure_of_tendsto_integral_sq hmH0 hdiff_tend
      have hφ_meas_conv :
          TendstoInMeasure P (fun N ↦ condL2Norm P mH0 (φ t X - φ t (Xn N))) atTop 0 :=
        hφ_cont t X Xn hX_H hXn_H hX_meas
      have hφ_const : ∀ N : ℕ, condL2Norm P mH0 (φ t X - φ t (Xn N)) =ᵐ[P]
          fun _ ↦ Real.sqrt (∫ ω, ((φ t X - φ t (Xn N)) ω) ^ 2 ∂P) :=
        fun N ↦ condL2Norm_ae_eq_const_of_inCondL2 hmH0 (hindep_FH0 t.castSucc)
          ((hφ_markov t ((hL t).add hV_F)).sub (hφ_markov t ((hL t).add (hVhat_F N))))
      simpa only [X, Xn, Pi.sub_apply] using
        tendsto_integral_sq_of_tendstoInMeasure_ae_const hmH0 hφ_const hφ_meas_conv
    simpa only [idealLsmValue_step, timePhiValue_step] using
      tendsto_integral_sq_idealProjection_step (Φ t) (S t.castSucc)
        (hbasis_L2 t) (hgram_pos t) (hdense t)
        (by simpa only [timePhiValue_step] using hV_step)
        (fun N ↦ (hφ_markov t ((hL t).add (hVhat_F N))).2) hφ_L2_conv

/-- **Lemma 1 (almost-sure $\mathcal{H}_0$-conditional $L^2$-norm
form)**: under the hypotheses of `tendsto_condL2Norm_idealLsmValue_sub_timePhiValue`, for every
time step `t`, the $\mathcal{H}_0$-conditional $L^2$-norm
`‖\widehat{V}_{N,t}(L) - V_t(L)‖_2` converges to `0` almost surely as `N → ∞`. -/
theorem tendsto_condL2Norm_idealLsmValue_sub_timePhiValue_ae {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hmH0 : mH0 ≤ m0)
    (hindep_FH0 : ∀ t, Indep (F t) mH0 P)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ)
    (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ},
      InCondL2 P (F t.succ) Z → InCondL2 P (F t.castSucc) (φ t Z))
    (hφ_cont : ∀ t : Fin T, IsL2Continuous P (H t.succ) mH0 (φ t))
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)),
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ),
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T) {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      ∀ᵐ ω ∂P,
        Tendsto (fun N : ℕ ↦
          condL2Norm P mH0 (idealLsmValue P Φ S φ L N t - timePhiValue φ L t) ω)
          atTop (𝓝 0) := by
  intro t
  obtain ⟨hV, hVhat, htend⟩ := tendsto_condL2Norm_idealLsmValue_sub_timePhiValue
    hFH hH hmH0 hindep_FH0 Φ S φ L hL hφ_markov hφ_cont hbasis_L2 hgram_pos hdense t
  have hconst : ∀ N : ℕ,
      condL2Norm P mH0 (idealLsmValue P Φ S φ L N t - timePhiValue φ L t) =ᵐ[P]
        fun _ ↦ Real.sqrt (∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P) :=
    fun N ↦ condL2Norm_ae_eq_const_of_inCondL2 hmH0 (hindep_FH0 t) ((hVhat N).sub hV)
  have hlim :
      Tendsto
        (fun N : ℕ ↦ Real.sqrt (∫ ω, (idealLsmValue P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp htend
  filter_upwards [ae_all_iff.mpr hconst] with ω hω
  simpa only [hω] using hlim

/-- Idealized LSM value sequence for the constant-initial-state setting ($\mathcal{F}_0 =
\{\emptyset, \Omega\}$), projecting onto the constant span $\mathcal{B}_{0,0} = \mathrm{span}\{1\}$
at `t = 0` and onto $\mathcal{B}_{t,N}$ (`N` basis functions) for `1 ≤ t`. -/
@[expose] noncomputable def idealLsmValueConstInit (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    Fin (T + 1) → Ω → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 fun t V_next ↦
    idealProjection P (Φ t) (S t.castSucc) (if t.val = 0 then 0 else N) (φ t (L t + V_next))

/-- Definitional equality for `idealLsmValueConstInit`. -/
lemma idealLsmValueConstInit_def (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    idealLsmValueConstInit P Φ S φ L N =
      Fin.reverseInduction (motive := fun _ ↦ Ω → ℝ) 0 (fun t V_next ↦
        idealProjection P (Φ t) (S t.castSucc) (if t.val = 0 then 0 else N)
          (φ t (L t + V_next))) := rfl

/-- Terminal boundary condition `idealLsmValueConstInit P Φ S φ L N (Fin.last T) = 0`. -/
@[simp] lemma idealLsmValueConstInit_terminal (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) :
    idealLsmValueConstInit P Φ S φ L N (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step for `idealLsmValueConstInit`. -/
@[simp] lemma idealLsmValueConstInit_step (P : Measure Ω) {T d : ℕ}
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ) (N : ℕ) (t : Fin T) :
    idealLsmValueConstInit P Φ S φ L N t.castSucc =
      idealProjection P (Φ t) (S t.castSucc) (if t.val = 0 then 0 else N)
        (φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ)) :=
  Fin.reverseInduction_castSucc t

/-- **Lemma 1 (constant-$S_0$ /
$\mathcal{F}_0 = \{\emptyset, \Omega\}$ case)**: when `F 0 = ⊥` (so `S_0` is deterministic and
Gram invertibility and basis density are only needed for `1 ≤ t`), projecting onto `span {1}` at
`t = 0` and onto `N` basis functions for `1 ≤ t` via `idealLsmValueConstInit` yields
$L^2(\mathbb{P})$ convergence at every time step `t : Fin (T + 1)`. -/
theorem tendsto_condL2Norm_idealLsmValue_const_init {P : Measure Ω} [IsProbabilityMeasure P]
    {T d : ℕ} {F H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hFH : ∀ t, F t ≤ H t) (hH : ∀ t, H t ≤ m0) (hmH0 : mH0 ≤ m0)
    (hindep_FH0 : ∀ t, Indep (F t) mH0 P) (hF0_bot : F 0 = ⊥)
    (Φ : Fin T → ℕ → (Fin d → ℝ) → ℝ) (S : Fin (T + 1) → Ω → Fin d → ℝ)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) (L : Fin T → Ω → ℝ)
    (hL : ∀ t : Fin T, InCondL2 P (F t.succ) (L t))
    (hφ_markov : ∀ (t : Fin T) {Z : Ω → ℝ},
      InCondL2 P (F t.succ) Z → InCondL2 P (F t.castSucc) (φ t Z))
    (hφ_meas : ∀ (t : Fin T) {Z : Ω → ℝ},
      InCondL2 P (F t.succ) Z → StronglyMeasurable[F t.castSucc] (φ t Z))
    (hφ_cont : ∀ t : Fin T, IsL2Continuous P (H t.succ) mH0 (φ t))
    (hbasis_L2 : ∀ (t : Fin T) (N : ℕ) (j : Fin (N + 1)), 1 ≤ t.val →
      InCondL2 P (F t.castSucc) (fun ω ↦ basisVec (Φ t) N (S t.castSucc ω) j))
    (hgram_pos : ∀ (t : Fin T) (N : ℕ), 1 ≤ t.val →
      (idealGramMatrix P (Φ t) (S t.castSucc) N).PosDef)
    (hdense : ∀ (t : Fin T), 1 ≤ t.val → ∀ {Z : Ω → ℝ}, InCondL2 P (F t.castSucc) Z →
      ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (γ : Fin (N + 1) → ℝ),
        ∫ ω, (Z ω - ∑ j : Fin (N + 1), γ j * basisVec (Φ t) N (S t.castSucc ω) j) ^ 2 ∂P < ε) :
    ∀ t : Fin (T + 1),
      InCondL2 P (F t) (timePhiValue φ L t) ∧
      (∀ N : ℕ, InCondL2 P (F t) (idealLsmValueConstInit P Φ S φ L N t)) ∧
      Tendsto (fun N : ℕ ↦
          ∫ ω, (idealLsmValueConstInit P Φ S φ L N t ω - timePhiValue φ L t ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    rw [timePhiValue_terminal]
    refine ⟨inCondL2_zero P (F (Fin.last T)), fun N ↦ ?_, ?_⟩
    · rw [idealLsmValueConstInit_terminal]
      exact inCondL2_zero P (F (Fin.last T))
    · simp [idealLsmValueConstInit_terminal]
  | cast t ih =>
    obtain ⟨hV_F, hVhat_F, htend_next⟩ := ih
    have hV_step : InCondL2 P (F t.castSucc) (timePhiValue φ L t.castSucc) := by
      rw [timePhiValue_step]
      exact hφ_markov t ((hL t).add hV_F)
    have hφ_L2_conv := tendsto_integral_sq_phi_step hFH hH hmH0 hindep_FH0 t (hL t)
      (hφ_markov t) (hφ_meas t) (hφ_cont t) hV_F hVhat_F htend_next
    by_cases ht0 : t.val = 0
    · have hVhat_step :
          ∀ N : ℕ, InCondL2 P (F t.castSucc) (idealLsmValueConstInit P Φ S φ L N t.castSucc) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        have hconst : idealProjection P (Φ t) (S t.castSucc) 0
            (φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ)) =
            fun _ ↦ ∫ ω', φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω' ∂P := by
          ext ω; exact idealProjection_zero _ _ _ ω
        rw [hconst]
        exact ⟨aestronglyMeasurable_const, memLp_const _⟩
      refine ⟨hV_step, hVhat_step, ?_⟩
      have hcast0 : t.castSucc = 0 := Fin.ext (by simp [ht0])
      have hF_bot : F t.castSucc = ⊥ := by rw [hcast0, hF0_bot]
      have hV_bot : InCondL2 P ⊥ (timePhiValue φ L t.castSucc) := hF_bot ▸ hV_step
      obtain ⟨c, hc⟩ := ae_eq_const_of_inCondL2_bot hV_bot
      have hc_int : ∫ ω', timePhiValue φ L t.castSucc ω' ∂P = c := by
        rw [integral_congr_ae hc, integral_const]
        simp
      have hV_ae_int :
          timePhiValue φ L t.castSucc =ᵐ[P] fun _ ↦ ∫ ω', timePhiValue φ L t.castSucc ω' ∂P :=
        hc.mono fun ω hω ↦ hω.trans hc_int.symm
      have hbound : ∀ N : ℕ,
          ∫ ω, (idealLsmValueConstInit P Φ S φ L N t.castSucc ω -
              timePhiValue φ L t.castSucc ω) ^ 2 ∂P ≤
            ∫ ω, (timePhiValue φ L t.castSucc ω -
              φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ) ω) ^ 2 ∂P := by
        intro N
        let Y : Ω → ℝ := timePhiValue φ L t.castSucc
        let Yn : Ω → ℝ := φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ)
        have hYn_L2 : MemLp Yn 2 P := (hφ_markov t ((hL t).add (hVhat_F N))).2
        have hproj : ∀ ω, idealLsmValueConstInit P Φ S φ L N t.castSucc ω = ∫ ω', Yn ω' ∂P := by
          intro ω
          rw [idealLsmValueConstInit_step]
          simp only [ht0, ↓reduceIte]
          exact idealProjection_zero _ _ _ ω
        have hae_sq :
            (fun ω ↦ (idealLsmValueConstInit P Φ S φ L N t.castSucc ω - Y ω) ^ 2) =ᵐ[P]
              fun _ ↦ (∫ ω', (Y ω' - Yn ω') ∂P) ^ 2 := by
          filter_upwards [hV_ae_int] with ω hω
          dsimp only [Y]
          rw [hproj ω, hω, integral_sub (hV_step.2.integrable one_le_two)
            (hYn_L2.integrable one_le_two)]
          ring
        rw [integral_congr_ae hae_sq, integral_const]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        simpa only [Pi.sub_apply] using sq_integral_le_integral_sq (hV_step.2.sub hYn_L2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [timePhiValue_step] using hφ_L2_conv)
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbound
    · have ht_ge : 1 ≤ t.val := Nat.one_le_iff_ne_zero.mpr ht0
      have hVhat_step :
          ∀ N : ℕ, InCondL2 P (F t.castSucc) (idealLsmValueConstInit P Φ S φ L N t.castSucc) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
        exact inCondL2_idealProjection (Φ t) (S t.castSucc) N _ (fun j ↦ hbasis_L2 t N j ht_ge)
      refine ⟨hV_step, hVhat_step, ?_⟩
      have hstep_eq : ∀ N : ℕ,
          idealLsmValueConstInit P Φ S φ L N t.castSucc =
            idealProjection P (Φ t) (S t.castSucc) N
              (φ t (L t + idealLsmValueConstInit P Φ S φ L N t.succ)) := by
        intro N
        rw [idealLsmValueConstInit_step]
        simp only [ht0, ↓reduceIte]
      simp_rw [hstep_eq]
      simpa only [timePhiValue_step] using
        tendsto_integral_sq_idealProjection_step (Φ t) (S t.castSucc)
          (fun N j ↦ hbasis_L2 t N j ht_ge) (fun N ↦ hgram_pos t N ht_ge)
          (hdense t ht_ge) (by simpa only [timePhiValue_step] using hV_step)
          (fun N ↦ (hφ_markov t ((hL t).add (hVhat_F N))).2) hφ_L2_conv

/-- **Remark 3**: when each `φ_t` is conditional-$L^1$ $K$-Lipschitz
with `K > 0`, the approximation error propagates backwards with geometric amplification:
`‖\widehat{V}_t(L) - V_t(L)‖_2 ≤ ‖\widehat{V}_t(L) - φ_t(L_{t+1} + \widehat{V}_{t+1}(L))‖_2 +`
`K ‖\widehat{V}_{t+1}(L) - V_{t+1}(L)‖_2` a.s. -/
theorem condL2Norm_oneStep_error_propagation {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt mHt1 mH0 : MeasurableSpace Ω} (hm : mHt ≤ m0) (hm0t : mH0 ≤ mHt)
    {φt : (Ω → ℝ) → (Ω → ℝ)} {K : ℝ} (hK : 0 < K)
    (hφ_L2 : ∀ {Z : Ω → ℝ}, InCondL2 P mHt1 Z → InCondL2 P mHt (φt Z))
    (hφ_lip : ∀ {X Y : Ω → ℝ}, InCondL2 P mHt1 X → InCondL2 P mHt1 Y →
      (fun ω ↦ |φt X ω - φt Y ω|) ≤ᵐ[P] fun ω ↦ K * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω)
    {Lt1 Vt1 Vhat_t Vhat_t1 : Ω → ℝ}
    (hLt1 : InCondL2 P mHt1 Lt1) (hVt1 : InCondL2 P mHt1 Vt1)
    (hVhat_t : InCondL2 P mHt Vhat_t) (hVhat_t1 : InCondL2 P mHt1 Vhat_t1) :
    condL2Norm P mH0 (Vhat_t - φt (Lt1 + Vt1)) ≤ᵐ[P]
      condL2Norm P mH0 (Vhat_t - φt (Lt1 + Vhat_t1)) +
        K • condL2Norm P mH0 (Vhat_t1 - Vt1) := by
  have hX : InCondL2 P mHt1 (Lt1 + Vhat_t1) := hLt1.add hVhat_t1
  have hY : InCondL2 P mHt1 (Lt1 + Vt1) := hLt1.add hVt1
  have htri := condL2Norm_sub_le (mH0 := mH0) hVhat_t.2 (hφ_L2 hX).2 (hφ_L2 hY).2
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
    (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hdiff_L2 : MemLp (Vhat_t1 - Vt1) 2 P := hVhat_t1.2.sub hVt1.2
  have hnonneg_ae : ∀ᵐ ω ∂P, |Vhat_t1 ω - Vt1 ω| ∈ Set.Ici (0 : ℝ) :=
    ae_of_all P fun _ ↦ abs_nonneg _
  have hjensen := hcvx.map_condExp_le hm hcont hnonneg_ae isClosed_Ici
    (hdiff_L2.abs.integrable one_le_two)
    (by simpa [Function.comp_def, sq_abs] using integrable_sq_of_memLp_two hdiff_L2)
  have hce_nonneg : 0 ≤ᵐ[P] P[fun ω' ↦ |Vhat_t1 ω' - Vt1 ω'| | mHt] :=
    condExp_nonneg (ae_of_all P fun ω ↦ abs_nonneg _)
  have hsq_le : (fun ω ↦ (φt (Lt1 + Vhat_t1) ω - φt (Lt1 + Vt1) ω) ^ 2) ≤ᵐ[P]
      fun ω ↦ K ^ 2 * P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mHt] ω := by
    have hlip := hφ_lip hX hY
    have hce_eq : P[fun ω' ↦ |(Lt1 + Vhat_t1) ω' - (Lt1 + Vt1) ω'| | mHt] =
        P[fun ω' ↦ |Vhat_t1 ω' - Vt1 ω'| | mHt] := by
      congr 1; ext ω'; simp
    rw [hce_eq] at hlip
    filter_upwards [hlip, hjensen, hce_nonneg] with ω h1 h2 h3
    have hsq1 : (φt (Lt1 + Vhat_t1) ω - φt (Lt1 + Vt1) ω) ^ 2 ≤
        (K * P[fun ω' ↦ |Vhat_t1 ω' - Vt1 ω'| | mHt] ω) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg (mul_nonneg hK.le h3)]; exact h1)
    have hsq2 : (P[fun ω' ↦ |Vhat_t1 ω' - Vt1 ω'| | mHt] ω) ^ 2 ≤
        P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mHt] ω := by
      simpa [Function.comp_def, sq_abs] using h2
    calc (φt (Lt1 + Vhat_t1) ω - φt (Lt1 + Vt1) ω) ^ 2
        ≤ (K * P[fun ω' ↦ |Vhat_t1 ω' - Vt1 ω'| | mHt] ω) ^ 2 := hsq1
      _ = K ^ 2 * (P[fun ω' ↦ |Vhat_t1 ω' - Vt1 ω'| | mHt] ω) ^ 2 := by ring
      _ ≤ K ^ 2 * P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mHt] ω :=
          mul_le_mul_of_nonneg_left hsq2 (sq_nonneg K)
  have hce_mono := condExp_mono (m := mH0)
    (integrable_sq_of_memLp_two ((hφ_L2 hX).2.sub (hφ_L2 hY).2))
    (integrable_condExp.const_mul (K ^ 2)) hsq_le
  obtain ⟨g_ce2, hg_ce2⟩ :
      ∃ g_ce2 : Ω → ℝ, g_ce2 = P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mHt] := ⟨_, rfl⟩
  have hce_mul : P[fun x ↦ K ^ 2 * g_ce2 x | mH0] =ᵐ[P] fun x ↦ K ^ 2 * P[g_ce2 | mH0] x :=
    condExp_smul (m₀ := m0) (μ := P) (K ^ 2) g_ce2 mH0
  have hce_tower :
      P[P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mHt] | mH0] =ᵐ[P]
        P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mH0] :=
    condExp_condExp_of_le hm0t hm
  filter_upwards [htri, hce_mono, hce_mul, hce_tower] with ω h1 ha hb hc
  have hbound : P[fun ω' ↦ (φt (Lt1 + Vhat_t1) ω' - φt (Lt1 + Vt1) ω') ^ 2 | mH0] ω ≤
      K ^ 2 * P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mH0] ω := by
    have ha' : P[fun ω' ↦ (φt (Lt1 + Vhat_t1) ω' - φt (Lt1 + Vt1) ω') ^ 2 | mH0] ω ≤
        P[fun x ↦ K ^ 2 * g_ce2 x | mH0] ω := by simpa [hg_ce2] using ha
    rw [hb, hg_ce2, hc] at ha'
    exact ha'
  have h2 : condL2Norm P mH0 (φt (Lt1 + Vhat_t1) - φt (Lt1 + Vt1)) ω ≤
      K * condL2Norm P mH0 (Vhat_t1 - Vt1) ω := by
    simp only [condL2Norm_apply]
    calc Real.sqrt (P[fun ω' ↦ (φt (Lt1 + Vhat_t1) ω' - φt (Lt1 + Vt1) ω') ^ 2 | mH0] ω)
        ≤ Real.sqrt (K ^ 2 * P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mH0] ω) :=
          Real.sqrt_le_sqrt hbound
      _ = K * Real.sqrt (P[fun ω' ↦ (Vhat_t1 ω' - Vt1 ω') ^ 2 | mH0] ω) := by
          rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK.le]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  linarith

/-- **Remark 3 (multi-step bound)**: iterating
`condL2Norm_oneStep_error_propagation` backwards from `T` to `t` yields
`‖\widehat{V}_t(L) - V_t(L)‖_2 ≤ \sum_{s=t}^{T-1} K^{s-t} ‖\widehat{V}_s(L) -`
`\phi_s(L_{s+1} + \widehat{V}_{s+1}(L))‖_2` almost surely. -/
theorem condL2Norm_multiStep_error_propagation {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω} {mH0 : MeasurableSpace Ω}
    (hm : ∀ s : Fin T, H s.castSucc ≤ m0) (hm0t : ∀ s : Fin T, mH0 ≤ H s.castSucc)
    (φ : Fin T → (Ω → ℝ) → (Ω → ℝ)) {K : ℝ} (hK : 0 < K)
    (hφ_L2 : ∀ (s : Fin T) {Z : Ω → ℝ}, InCondL2 P (H s.succ) Z → InCondL2 P (H s.castSucc) (φ s Z))
    (hφ_lip : ∀ (s : Fin T) {X Y : Ω → ℝ}, InCondL2 P (H s.succ) X → InCondL2 P (H s.succ) Y →
      (fun ω ↦ |φ s X ω - φ s Y ω|) ≤ᵐ[P]
        fun ω ↦ K * P[fun ω' ↦ |X ω' - Y ω'| | H s.castSucc] ω)
    (L : Fin T → Ω → ℝ) (hL : ∀ s : Fin T, InCondL2 P (H s.succ) (L s))
    (Vhat : Fin (T + 1) → Ω → ℝ) (hVhat_term : Vhat (Fin.last T) = 0)
    (hVhat : ∀ s : Fin (T + 1), InCondL2 P (H s) (Vhat s)) :
    ∀ t : Fin (T + 1),
      condL2Norm P mH0 (Vhat t - timePhiValue φ L t) ≤ᵐ[P]
        fun ω ↦ ∑ s ∈ Finset.Ico t.val T,
          if hs : s < T then
            K ^ (s - t.val) *
              condL2Norm P mH0
                (Vhat ⟨s, Nat.lt_succ_of_lt hs⟩ -
                  φ ⟨s, hs⟩ (L ⟨s, hs⟩ + Vhat ⟨s + 1, Nat.succ_lt_succ hs⟩)) ω
          else 0 := by
  have hV : ∀ s : Fin (T + 1), InCondL2 P (H s) (timePhiValue φ L s) := by
    intro s
    induction s using Fin.reverseInduction with
    | last =>
      rw [timePhiValue_terminal]
      exact inCondL2_zero P (H (Fin.last T))
    | cast j ih =>
      rw [timePhiValue_step]
      exact hφ_L2 j ((hL j).add ih)
  intro t
  induction t using Fin.reverseInduction with
  | last =>
    refine ae_of_all P fun ω ↦ ?_
    rw [hVhat_term, timePhiValue_terminal, sub_self, condL2Norm_zero]
    simp
  | cast j ih =>
    have hstep := condL2Norm_oneStep_error_propagation (hm j) (hm0t j) hK
      (hφ_L2 j) (hφ_lip j) (hL j) (hV j.succ) (hVhat j.castSucc) (hVhat j.succ)
    rw [← timePhiValue_step φ L j] at hstep
    filter_upwards [hstep, ih] with ω h1 h2
    have h1' : condL2Norm P mH0 (Vhat j.castSucc - timePhiValue φ L j.castSucc) ω ≤
        condL2Norm P mH0 (Vhat j.castSucc - φ j (L j + Vhat j.succ)) ω +
          K * condL2Norm P mH0 (Vhat j.succ - timePhiValue φ L j.succ) ω := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hico : Finset.Ico j.castSucc.val T = insert j.val (Finset.Ico (j.val + 1) T) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert, Fin.val_castSucc]
      have hjT : j.val < T := j.isLt
      omega
    have hnotmem : j.val ∉ Finset.Ico (j.val + 1) T := by
      simp [Finset.mem_Ico]
    rw [hico, Finset.sum_insert hnotmem]
    have hhead : (if hs : j.val < T then
        K ^ (j.val - j.castSucc.val) *
          condL2Norm P mH0
            (Vhat ⟨j.val, Nat.lt_succ_of_lt hs⟩ -
              φ ⟨j.val, hs⟩ (L ⟨j.val, hs⟩ + Vhat ⟨j.val + 1, Nat.succ_lt_succ hs⟩)) ω
        else 0) = condL2Norm P mH0 (Vhat j.castSucc - φ j (L j + Vhat j.succ)) ω := by
      split_ifs with hs
      · have hc1 : (⟨j.val, Nat.lt_succ_of_lt hs⟩ : Fin (T + 1)) = j.castSucc := rfl
        have hc2 : (⟨j.val + 1, Nat.succ_lt_succ hs⟩ : Fin (T + 1)) = j.succ := rfl
        simp [Fin.val_castSucc, hc1, hc2]
      · exact absurd j.isLt hs
    rw [hhead]
    have htail :
        (∑ s ∈ Finset.Ico (j.val + 1) T,
          if hs : s < T then
            K ^ (s - j.castSucc.val) *
              condL2Norm P mH0
                (Vhat ⟨s, Nat.lt_succ_of_lt hs⟩ -
                  φ ⟨s, hs⟩ (L ⟨s, hs⟩ + Vhat ⟨s + 1, Nat.succ_lt_succ hs⟩)) ω
          else 0) =
        K * (∑ s ∈ Finset.Ico j.succ.val T,
          if hs : s < T then
            K ^ (s - j.succ.val) *
              condL2Norm P mH0
                (Vhat ⟨s, Nat.lt_succ_of_lt hs⟩ -
                  φ ⟨s, hs⟩ (L ⟨s, hs⟩ + Vhat ⟨s + 1, Nat.succ_lt_succ hs⟩)) ω
          else 0) := by
      rw [Finset.mul_sum, Fin.val_succ]
      refine Finset.sum_congr rfl fun s hs_mem ↦ ?_
      have hs_ge : j.val + 1 ≤ s := (Finset.mem_Ico.mp hs_mem).1
      split_ifs with hs
      · have hexp : s - j.castSucc.val = (s - (j.val + 1)) + 1 := by
          rw [Fin.val_castSucc]
          omega
        rw [hexp, pow_succ']
        ring
      · simp
    rw [htail]
    linarith [mul_le_mul_of_nonneg_left h2 hK.le]

end GeneralConvergence

end Papers.arxiv_2101_10947
