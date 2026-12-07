module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Yaskov, "Marchenko-Pastur law for a
   random tensor model", arXiv:2111.04296, https://arxiv.org/abs/2111.04296, DOI:
   https://doi.org/10.1214/23-ecp527. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04296.ElemSymmScaling
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

/-!
# Truncation, Symmetrization, and Lévy Maximal Inequality (`arXiv:2111.04296`)

This module provides the `d Z ≤ n` / `n < d Z` truncation helpers, proves the sufficiency
direction `(iii) → (ii)` of Theorem 2.4, and establishes the product-pair
independence and Lévy symmetrization maximal inequality used in proving `(ii) → (iii)` of
Yaskov (*Electron. Commun. Probab.* **28**, 2023, `arXiv:2111.04296`).

## Main declarations

* `Papers.arxiv_2111_04296.truncBelow`, `Papers.arxiv_2111_04296.truncAbove`: coordinate
  truncations at `n / d` (`1_{d Z ≤ n} Z` and `1_{d Z > n} Z`).
* `Papers.arxiv_2111_04296.ii_of_iii`: implication `(iii) → (ii)` of Theorem 2.4.
* `Papers.arxiv_2111_04296.iIndepFun_prod_pair`: coordinatewise independence on `(P.prod P)`.
* `Papers.arxiv_2111_04296.symm_max_le_two_sum`: Lévy symmetrization maximal inequality.

## Source correspondence

* `main.tex`:
  * Theorem 2.4 (lines 151–159) and proof lines 296–308: truncation split,
    `(iii) → (ii)`, and symmetrization maximal inequality for `(ii) → (iii)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_04296

/-! ### Truncations `truncBelow` and `truncAbove` -/

/-- Lower truncation `z 1_{d z ≤ n}` at threshold `n / d`. -/
def truncBelow (n d : ℕ) (z : ℝ) : ℝ :=
  if (d : ℝ) * z ≤ (n : ℝ) then z else 0

lemma truncBelow_def (n d : ℕ) :
    truncBelow n d = fun z ↦ if (d : ℝ) * z ≤ (n : ℝ) then z else 0 := by rfl

@[simp]
lemma truncBelow_apply (n d : ℕ) (z : ℝ) :
    truncBelow n d z = if (d : ℝ) * z ≤ (n : ℝ) then z else 0 := by rfl

/-- Upper tail truncation `z 1_{n < d z}` above threshold `n / d`. -/
def truncAbove (n d : ℕ) (z : ℝ) : ℝ :=
  if (n : ℝ) < (d : ℝ) * z then z else 0

lemma truncAbove_def (n d : ℕ) :
    truncAbove n d = fun z ↦ if (n : ℝ) < (d : ℝ) * z then z else 0 := by rfl

@[simp]
lemma truncAbove_apply (n d : ℕ) (z : ℝ) :
    truncAbove n d z = if (n : ℝ) < (d : ℝ) * z then z else 0 := by rfl

lemma measurable_truncBelow (n d : ℕ) : Measurable (truncBelow n d) :=
  Measurable.ite (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
    measurable_id measurable_const

lemma measurable_truncAbove (n d : ℕ) : Measurable (truncAbove n d) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
    measurable_id measurable_const

lemma add_truncBelow_truncAbove (n d : ℕ) (z : ℝ) :
    z = truncBelow n d z + truncAbove n d z := by
  simp only [truncBelow_apply, truncAbove_apply]
  split_ifs <;> linarith

lemma memLp_truncBelow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    {n d : ℕ} (hd : 1 ≤ d) :
    MemLp (fun ω ↦ truncBelow n d (Z ω)) 2 P := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine MemLp.of_bound ((measurable_truncBelow n d).comp hZ_meas).aestronglyMeasurable
    ((n : ℝ) / (d : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [truncBelow_apply]; split_ifs with h
  · rw [Real.norm_of_nonneg (hZ_nn ω)]; exact (le_div_iff₀' hd_pos).2 h
  · rw [norm_zero]; positivity

lemma integrable_truncAbove {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z P) (n d : ℕ) :
    Integrable (fun ω ↦ truncAbove n d (Z ω)) P :=
  hZ_int.mono' ((measurable_truncAbove n d).comp hZ_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [truncAbove_apply]; split_ifs
      · simp [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]
      · simp [hZ_nn ω])

lemma integral_truncBelow_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (n d : ℕ) :
    ∫ ω, truncBelow n d (Z ω) ^ 2 ∂P =
      ∫ ω in {ω | (d : ℝ) * Z ω ≤ (n : ℝ)}, Z ω ^ 2 ∂P := by
  have hm : MeasurableSet {ω | (d : ℝ) * Z ω ≤ (n : ℝ)} :=
    measurableSet_le (measurable_const.mul hZ_meas) measurable_const
  rw [← integral_indicator hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : (d : ℝ) * Z ω ≤ (n : ℝ)
  · simp [truncBelow_apply, h]
  · simp [truncBelow_apply, h]

lemma integral_truncAbove_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (n d : ℕ) :
    ∫ ω, truncAbove n d (Z ω) ∂P =
      ∫ ω in {ω | (n : ℝ) < (d : ℝ) * Z ω}, Z ω ∂P := by
  have hm : MeasurableSet {ω | (n : ℝ) < (d : ℝ) * Z ω} :=
    measurableSet_lt measurable_const (measurable_const.mul hZ_meas)
  rw [← integral_indicator hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases h : (n : ℝ) < (d : ℝ) * Z ω
  · simp [truncAbove_apply, h]
  · simp [truncAbove_apply, h]

lemma integral_truncBelow_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZ_int : Integrable Z P) (hZ_mean : ∫ ω, Z ω ∂P = 1) (n d : ℕ) :
    ∫ ω, truncBelow n d (Z ω) ∂P =
      1 - ∫ ω in {ω | (n : ℝ) < (d : ℝ) * Z ω}, Z ω ∂P := by
  have hT := integrable_truncAbove hZ_meas hZ_nn hZ_int n d
  have hY : Integrable (fun ω ↦ truncBelow n d (Z ω)) P :=
    hZ_int.mono' ((measurable_truncBelow n d).comp hZ_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        simp only [truncBelow_apply]; split_ifs
        · simp [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]
        · simp [hZ_nn ω])
  have hsplit : Z = fun ω ↦ truncBelow n d (Z ω) + truncAbove n d (Z ω) :=
    funext fun ω ↦ add_truncBelow_truncAbove n d (Z ω)
  have hsum : ∫ ω, Z ω ∂P =
      (∫ ω, truncBelow n d (Z ω) ∂P) + ∫ ω, truncAbove n d (Z ω) ∂P := by
    conv_lhs => rw [hsplit]
    exact integral_add hY hT
  rw [hZ_mean, integral_truncAbove_eq hZ_meas] at hsum; linarith

/-! ### Variance, Chebyshev, and `(iii) → (ii)` -/

private lemma measureReal_abs_sub_integral_ge_le_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / ε ^ 2 := by
  have h := meas_ge_le_variance_div_sq hX hε
  have hnn : 0 ≤ Var[X; P] / ε ^ 2 := div_nonneg (variance_nonneg X P) (sq_nonneg ε)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hnn)

lemma tendstoInMeasure_truncBelow_centered_of_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    {v : ℕ → ℝ} (hv_lim : Tendsto v atTop (𝓝 0))
    (hv_ge : ∀ᶠ n in atTop, ((d n : ℝ) ^ 2 / (n : ℝ)) *
      Var[fun ω ↦ truncBelow n (d n) (Z 0 ω); P] ≤ v n) :
    TendstoInMeasure P (fun n ω ↦ ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n,
      (truncBelow n (d n) (Z k ω) - ∫ ω', truncBelow n (d n) (Z k ω') ∂P)) atTop 0 := by
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ truncBelow n (d n) (Z k ω)
  have hY_indep : ∀ n, iIndepFun (Y n) P := fun n ↦
    hZ_indep.comp (fun _ ↦ truncBelow n (d n)) fun _ ↦ measurable_truncBelow n (d n)
  have hY_ident : ∀ n k, IdentDistrib (Y n k) (Y n 0) P P := fun n k ↦
    (hZ_ident k).comp (measurable_truncBelow n (d n))
  rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [zero_div] using hv_lim.div_const (ε ^ 2))
  filter_upwards [hv_ge, eventually_ge_atTop 1] with n hn_v hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
  have hY_Lp : ∀ k, MemLp (Y n k) 2 P := fun k ↦
    memLp_truncBelow (hZ_meas k) (hZ_nonneg k) (hd_bounds n hn1).1
  let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, Y n k ω
  have hS_Lp : MemLp S 2 P := memLp_finsetSum _ fun k _ ↦ hY_Lp k
  have hS_mean : ∫ ω, S ω ∂P = ∑ k ∈ Finset.range n, ∫ ω, Y n k ω ∂P :=
    integral_finsetSum _ fun k _ ↦ (hY_Lp k).integrable one_le_two
  have heq_set : {ω | ε ≤ |((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n,
      (Y n k ω - ∫ ω', Y n k ω' ∂P)|} =
      {ω | ε * (n : ℝ) / (d n : ℝ) ≤ |S ω - ∫ ω', S ω' ∂P|} := by
    ext ω; simp only [mem_ofPred_eq, S, hS_mean, ← Finset.sum_sub_distrib]
    rw [abs_mul, abs_of_pos (div_pos hd_pos hn_pos),
      div_mul_eq_mul_div, le_div_iff₀' hn_pos, mul_comm ε, div_le_iff₀' hd_pos]
  rw [heq_set]
  have hcheb := measureReal_abs_sub_integral_ge_le_variance hS_Lp
    (div_pos (mul_pos hε hn_pos) hd_pos)
  have hvar : Var[S; P] = (n : ℝ) * Var[Y n 0; P] := by
    have hmem : ∀ k ∈ Finset.range n, MemLp (Y n k) 2 P := fun k _ ↦ hY_Lp k
    rw [variance_fun_sum' hmem]
    have hcongr : ∀ i ∈ Finset.range n,
        (∑ j ∈ Finset.range n, cov[Y n i, Y n j; P]) = Var[Y n 0; P] := fun i hi ↦ by
      rw [Finset.sum_eq_single i]
      · rw [covariance_self (hmem i hi).aestronglyMeasurable.aemeasurable,
          (hY_ident n i).variance_eq]
      · intro j hj hji
        exact ((hY_indep n).indepFun hji.symm).covariance_eq_zero (hmem i hi) (hmem j hj)
      · intro hi'; exact absurd hi hi'
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine hcheb.trans ?_; rw [hvar]
  have hmul : (n : ℝ) * Var[Y n 0; P] / (ε * (n : ℝ) / (d n : ℝ)) ^ 2 =
      (((d n : ℝ) ^ 2 / (n : ℝ)) * Var[Y n 0; P]) / ε ^ 2 := by
    field_simp [hε.ne', hn_pos.ne', hd_pos.ne']
  rw [hmul]; exact div_le_div_of_nonneg_right hn_v (sq_nonneg ε)

lemma tendstoInMeasure_truncAbove_sum_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) {d : ℕ → ℕ}
    (htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω})
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, truncAbove n (d n) (Z k ω))
      atTop 0 := by
  rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) htail
  have hsub : {ω | ε ≤ |((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n,
      truncAbove n (d n) (Z k ω)|} ⊆
      ⋃ k ∈ Finset.range n, {ω | (n : ℝ) < (d n : ℝ) * Z k ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_iUnion] at hω ⊢
    by_contra hall; push Not at hall
    have hs0 : ∑ k ∈ Finset.range n, truncAbove n (d n) (Z k ω) = 0 := Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.2 fun hlt ↦ absurd hlt (not_lt.2 (hall k hk))
    rw [hs0, mul_zero, abs_zero] at hω; linarith
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  have hcongr : ∀ k ∈ Finset.range n, P.real {ω | (n : ℝ) < (d n : ℝ) * Z k ω} =
      P.real {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω} := fun k _ ↦
    identDistrib_measureReal_preimage (hZ_ident k)
      (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma ii_of_iii
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hZ_nonneg : ∀ k ω, 0 ≤ Z k ω)
    (hZ_int : Integrable (Z 0) P) (hZ_mean : ∫ ω, Z 0 ω ∂P = 1)
    {d : ℕ → ℕ} (hd_bounds : ∀ n, 1 ≤ n → 1 ≤ d n ∧ d n ≤ n)
    (hiii1 : Tendsto (fun n ↦ (d n : ℝ) * ∫ ω in {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω}, Z 0 ω ∂P)
      atTop (𝓝 0))
    (hiii2 : Tendsto (fun n ↦
        ((d n : ℝ) ^ 2 / (n : ℝ)) * ∫ ω in {ω | (d n : ℝ) * Z 0 ω ≤ (n : ℝ)}, Z 0 ω ^ 2 ∂P)
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1)) atTop 0 := by
  let Y : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ truncBelow n (d n) (Z k ω)
  let T : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ truncAbove n (d n) (Z k ω)
  have hY_ident : ∀ n k, IdentDistrib (Y n k) (Y n 0) P P := fun n k ↦
    (hZ_ident k).comp (measurable_truncBelow n (d n))
  have hY_mean : ∀ n k, ∫ ω, Y n k ω ∂P = 1 - ∫ ω, T n 0 ω ∂P := fun n k ↦ by
    rw [(hY_ident n k).integral_eq,
      integral_truncBelow_eq_one_sub (hZ_meas 0) (hZ_nonneg 0) hZ_int hZ_mean n (d n),
      integral_truncAbove_eq (hZ_meas 0)]
  have hA_zero : TendstoInMeasure P (fun n ω ↦ ((d n : ℝ) / (n : ℝ)) *
      ∑ k ∈ Finset.range n, (Y n k ω - ∫ ω', Y n k ω' ∂P)) atTop 0 :=
    tendstoInMeasure_truncBelow_centered_of_var hZ_meas hZ_indep hZ_ident hZ_nonneg hd_bounds
      hiii2 <|
      (eventually_ge_atTop 1).mono fun n hn1 ↦ mul_le_mul_of_nonneg_left
        ((variance_le_expectation_sq ((memLp_truncBelow (hZ_meas 0) (hZ_nonneg 0)
          (hd_bounds n hn1).1).aestronglyMeasurable)).trans_eq
          (integral_truncBelow_sq_eq (hZ_meas 0) n (d n))) (by positivity)
  have htail : Tendsto (fun n : ℕ ↦ (n : ℝ) * P.real {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hiii1
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hd_pos : (0 : ℝ) < d n := Nat.cast_pos.2 (hd_bounds n hn1).1
    have hm : MeasurableSet {ω | (n : ℝ) < (d n : ℝ) * Z 0 ω} :=
      measurableSet_lt measurable_const (measurable_const.mul (hZ_meas 0))
    have hle := setIntegral_ge_of_const_le hm (measure_ne_top P _) (c := (n : ℝ) / (d n : ℝ))
      (fun ω (hω : (n : ℝ) < (d n : ℝ) * Z 0 ω) ↦ (div_le_iff₀' hd_pos).2 hω.le)
      hZ_int.integrableOn
    rw [smul_eq_mul] at hle
    have h2 := mul_le_mul_of_nonneg_left hle hd_pos.le
    rwa [mul_comm (P.real _) _, ← mul_assoc, mul_div_cancel₀ _ hd_pos.ne'] at h2
  have hB1 := tendstoInMeasure_truncAbove_sum_of_tail hZ_ident htail
  have hB2 : TendstoInMeasure P (fun n (_ : Ω) ↦ (d n : ℝ) * ∫ ω, T n 0 ω ∂P) atTop 0 := by
    rw [tendstoInMeasure_zero_iff_measureReal]; intro ε hε
    have h0 := hiii1; simp_rw [← integral_truncAbove_eq (hZ_meas 0)] at h0
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
    have hn' : |(d n : ℝ) * ∫ ω, T n 0 ω ∂P| < ε := by
      simpa [T, truncAbove_apply, Metric.mem_ball, Real.dist_eq] using hn
    rw [show {ω : Ω | ε ≤ |(d n : ℝ) * ∫ ω', T n 0 ω' ∂P|} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]; exact hn',
      measureReal_empty]
  refine tendstoInMeasure_zero_of_abs_le (tendstoInMeasure_zero_add hA_zero
    (tendstoInMeasure_zero_sub hB1 hB2)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1 ω
  have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn1).ne'
  have heq : (d n : ℝ) * ((∑ k ∈ Finset.range n, Z k ω) / (n : ℝ) - 1) =
      ((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, (Y n k ω - ∫ ω', Y n k ω' ∂P) +
      (((d n : ℝ) / (n : ℝ)) * ∑ k ∈ Finset.range n, T n k ω -
        (d n : ℝ) * ∫ ω', T n 0 ω' ∂P) := by
    have hsumZ : ∑ k ∈ Finset.range n, Z k ω =
        ∑ k ∈ Finset.range n, Y n k ω + ∑ k ∈ Finset.range n, T n k ω := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ add_truncBelow_truncAbove n (d n) (Z k ω)
    rw [hsumZ]
    simp_rw [Finset.sum_sub_distrib, hY_mean n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hn_pos]; ring
  rw [heq]

/-! ### Product-pair independence and Lévy symmetrization maximal inequality -/

lemma iIndepFun_prod_pair
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P) :
    iIndepFun (fun k (p : Ω × Ω) ↦ (Z k p.1, Z k p.2)) (P.prod P) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
  let g : ℕ → Ω → Ω → ℝ≥0∞ := fun k x y ↦ Set.indicator (sets k) (1 : ℝ × ℝ → ℝ≥0∞) (Z k x, Z k y)
  have hg_meas : ∀ k ∈ S, Measurable (Function.uncurry (g k)) := fun k hk ↦
    measurable_one.indicator ((hsets k hk).preimage
      (((hZ_meas k).comp measurable_fst).prodMk ((hZ_meas k).comp measurable_snd)))
  have h1 : (P.prod P) (⋂ i ∈ S, (fun p : Ω × Ω ↦ (Z i p.1, Z i p.2)) ⁻¹' sets i) =
      ∫⁻ p, ∏ i ∈ S, Function.uncurry (g i) p ∂(P.prod P) := by
    have hpre_eq : (⋂ i ∈ S, (fun p : Ω × Ω ↦ (Z i p.1, Z i p.2)) ⁻¹' sets i).indicator
        (1 : Ω × Ω → ℝ≥0∞) = fun p ↦ ∏ i ∈ S, Function.uncurry (g i) p := by
      ext p; by_cases hp : p ∈ ⋂ i ∈ S, (fun q : Ω × Ω ↦ (Z i q.1, Z i q.2)) ⁻¹' sets i
      · rw [Set.indicator_of_mem hp, Pi.one_apply, Finset.prod_eq_one]
        intro i hi
        exact Set.indicator_of_mem
          (show (Z i p.1, Z i p.2) ∈ sets i from (mem_iInter₂.1 hp) i hi) (1 : ℝ × ℝ → ℝ≥0∞)
      · rw [Set.indicator_of_notMem hp]; simp only [mem_iInter₂, not_forall] at hp
        obtain ⟨i, hi, hni⟩ := hp
        exact (Finset.prod_eq_zero hi (Set.indicator_of_notMem
          (show (Z i p.1, Z i p.2) ∉ sets i from hni) (1 : ℝ × ℝ → ℝ≥0∞))).symm
    have hm : MeasurableSet (⋂ i ∈ S, (fun p : Ω × Ω ↦ (Z i p.1, Z i p.2)) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (hsets i hi).preimage
        (((hZ_meas i).comp measurable_fst).prodMk ((hZ_meas i).comp measurable_snd))
    rw [← lintegral_indicator_one hm]; exact congrArg (∫⁻ p, · p ∂(P.prod P)) hpre_eq
  rw [h1, lintegral_prod _ (Finset.measurable_prod S fun i hi ↦ hg_meas i hi).aemeasurable]
  have hinter : ∀ x, ∫⁻ y, ∏ i ∈ S, g i x y ∂P = ∏ i ∈ S, ∫⁻ y, g i x y ∂P := fun x ↦ by
    let G : ℕ → Ω → ℝ≥0∞ := fun i y ↦ if _ : i ∈ S then g i x y else 1
    have hG_indep : iIndepFun G P := hZ_indep.comp
      (fun i r ↦ if _ : i ∈ S then Set.indicator (sets i) 1 (Z i x, r) else 1) fun i ↦ by
        split_ifs with hi
        · exact measurable_one.indicator
            ((hsets i hi).preimage (measurable_const.prodMk measurable_id))
        · exact measurable_const
    have hG_meas : ∀ i, Measurable (G i) := fun i ↦ by
      dsimp only [G]; split_ifs with hi
      · exact (hg_meas i hi).comp (measurable_const.prodMk measurable_id)
      · exact measurable_const
    have hprodG := lintegral_prod_eq_prod_lintegral_of_indepFun S G hG_indep hG_meas
    refine (lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦
      Finset.prod_congr rfl fun i hi ↦ by simp [G, hi])).trans (hprodG.trans ?_)
    exact Finset.prod_congr rfl fun i hi ↦
      lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [G, hi])
  change ∫⁻ x, ∫⁻ y, ∏ i ∈ S, g i x y ∂P ∂P = _
  simp_rw [hinter]
  let H : ℕ → Ω → ℝ≥0∞ := fun i x ↦ if _ : i ∈ S then ∫⁻ y, g i x y ∂P else 1
  have hH_indep : iIndepFun H P := hZ_indep.comp
    (fun i r ↦ if _ : i ∈ S then ∫⁻ y, Set.indicator (sets i) 1 (r, Z i y) ∂P else 1) fun i ↦ by
      split_ifs with hi
      · exact Measurable.lintegral_prod_right' (measurable_one.indicator
          ((hsets i hi).preimage (measurable_fst.prodMk ((hZ_meas i).comp measurable_snd))))
      · exact measurable_const
  have hH_meas : ∀ i, Measurable (H i) := fun i ↦ by
    dsimp only [H]; split_ifs with hi
    · exact Measurable.lintegral_prod_right' (hg_meas i hi)
    · exact measurable_const
  have hprodH := lintegral_prod_eq_prod_lintegral_of_indepFun S H hH_indep hH_meas
  have hprod_eq : ∫⁻ x, ∏ i ∈ S, ∫⁻ y, g i x y ∂P ∂P = ∏ i ∈ S, ∫⁻ x, ∫⁻ y, g i x y ∂P ∂P :=
    (lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Finset.prod_congr rfl fun i hi ↦ by simp [H, hi])).symm.trans
      (hprodH.trans (Finset.prod_congr rfl fun i hi ↦
        lintegral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [H, hi])))
  rw [hprod_eq]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hl : (∫⁻ x, ∫⁻ y, g i x y ∂P ∂P) = ∫⁻ p, Function.uncurry (g i) p ∂(P.prod P) :=
    (lintegral_prod (Function.uncurry (g i)) (hg_meas i hi).aemeasurable).symm
  have hpre_i : Function.uncurry (g i) =
      ((fun p : Ω × Ω ↦ (Z i p.1, Z i p.2)) ⁻¹' sets i).indicator 1 := by
    ext p; by_cases hp : (Z i p.1, Z i p.2) ∈ sets i
    · simp [g, hp, Function.uncurry]
    · simp [g, hp, Function.uncurry]
  have hm_i : MeasurableSet ((fun p : Ω × Ω ↦ (Z i p.1, Z i p.2)) ⁻¹' sets i) :=
    (hsets i hi).preimage
      (((hZ_meas i).comp measurable_fst).prodMk ((hZ_meas i).comp measurable_snd))
  rw [hl, hpre_i, lintegral_indicator_one hm_i]

private lemma measurableSet_pi_sum_gt {ι : Type*} (s : Finset ι) (t : ℝ) :
    MeasurableSet {v : ι → ℝ | t < |∑ j ∈ s, v j|} :=
  measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (Finset.measurable_sum s fun j _ ↦ measurable_pi_apply j))

private lemma measurableSet_pi_sum_le {ι : Type*} (s : Finset ι) (t : ℝ) :
    MeasurableSet {v : ι → ℝ | |∑ j ∈ s, v j| ≤ t} :=
  measurableSet_le
    (continuous_abs.measurable.comp (Finset.measurable_sum s fun j _ ↦ measurable_pi_apply j))
    measurable_const

lemma symm_max_le_two_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P)
    {t : ℝ} (ht_pos : 0 ≤ t) :
    (P.prod P).real {p : Ω × Ω | ∃ k < n, 2 * t < |Z k p.1 - Z k p.2|} ≤
      2 * (P.prod P).real {p : Ω × Ω | t < |∑ k ∈ Finset.range n, (Z k p.1 - Z k p.2)|} := by
  let Q := P.prod P
  let Δ : ℕ → Ω × Ω → ℝ := fun k p ↦ Z k p.1 - Z k p.2
  have hΔ_meas : ∀ k, Measurable (Δ k) := fun k ↦
    ((hZ_meas k).comp measurable_fst).sub ((hZ_meas k).comp measurable_snd)
  have hΔ_indep : iIndepFun Δ Q :=
    (iIndepFun_prod_pair hZ_meas hZ_indep).comp (fun _ q ↦ q.1 - q.2)
      fun _ ↦ measurable_fst.sub measurable_snd
  let S : ℕ → Ω × Ω → ℝ := fun j p ↦ ∑ k ∈ Finset.range j, Δ k p
  have hS_meas : ∀ j, Measurable (S j) := fun j ↦ Finset.measurable_sum _ fun k _ ↦ hΔ_meas k
  let E : ℕ → Set (Ω × Ω) := fun k ↦
    {p | t < |S (k + 1) p|} ∩ ⋂ j ∈ Finset.range k, {p | |S (j + 1) p| ≤ t}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas (k + 1)))).inter
      (Finset.measurableSet_biInter _ fun j _ ↦
        measurableSet_le (continuous_abs.measurable.comp (hS_meas (j + 1))) measurable_const)
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_iff]; intro p ⟨hi, hj⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hi.1 (by simpa [not_lt] using (mem_iInter₂.1 hj.2) i (Finset.mem_range.2 hlt))
    · exact hij rfl
    · exact absurd hj.1 (by simpa [not_lt] using (mem_iInter₂.1 hi.2) j (Finset.mem_range.2 hgt))
  have hcov : {p : Ω × Ω | ∃ k < n, 2 * t < |Δ k p|} ⊆ ⋃ k ∈ Finset.range n, E k := by
    classical
    intro p ⟨k₀, hk₀, hgt⟩
    have hex : ∃ k < n, t < |S (k + 1) p| := by
      by_contra hall; push Not at hall
      have h1 : |S (k₀ + 1) p| ≤ t := hall k₀ hk₀
      have h2 : |S k₀ p| ≤ t := by
        rcases k₀ with _ | k'
        · simp [S, ht_pos]
        · exact hall k' (Nat.lt_of_succ_lt hk₀)
      have hdiff : Δ k₀ p = S (k₀ + 1) p - S k₀ p := by simp [S, Finset.sum_range_succ]
      linarith [show |Δ k₀ p| ≤ |S (k₀ + 1) p| + |S k₀ p| from hdiff ▸ abs_sub _ _]
    let km := Nat.find hex; have hkm := Nat.find_spec hex
    rw [mem_iUnion₂]; refine ⟨km, Finset.mem_range.2 hkm.1, hkm.2, ?_⟩
    simp only [mem_iInter, Finset.mem_range]
    exact fun j hj ↦ not_lt.1 fun hlt ↦ Nat.find_min hex hj ⟨lt_trans hj hkm.1, hlt⟩
  let R : ℕ → Ω × Ω → ℝ := fun k p ↦ ∑ i ∈ Finset.Ico (k + 1) n, Δ i p
  have hR_meas : ∀ k, Measurable (R k) := fun k ↦ Finset.measurable_sum _ fun i _ ↦ hΔ_meas i
  have hSR : ∀ k < n, ∀ p, S n p = S (k + 1) p + R k p := fun k hk p ↦
    (Finset.sum_range_add_sum_Ico (fun i ↦ Δ i p) hk).symm
  have hE_bound : ∀ k < n, Q.real (E k) ≤ 2 * Q.real (E k ∩ {p | t < |S n p|}) := by
    intro k hk
    let Ek_pos := E k ∩ {p | 0 ≤ S (k + 1) p}; let Ek_neg := E k ∩ {p | S (k + 1) p < 0}
    have hEk_neg_meas : MeasurableSet Ek_neg :=
      (hE_meas k).inter (measurableSet_lt (hS_meas (k + 1)) measurable_const)
    have hR_indep_tup : IndepFun (fun p (i : Finset.range (k + 1)) ↦ Δ i.1 p)
        (fun p (j : Finset.Ico (k + 1) n) ↦ Δ j.1 p) Q :=
      hΔ_indep.indepFun_finset (Finset.range (k + 1)) (Finset.Ico (k + 1) n)
        (Finset.disjoint_left.2 fun m hm1 hm2 ↦ by
          rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega) hΔ_meas
    let subFin : ℕ → Finset (Finset.range (k + 1)) := fun m ↦
      Finset.univ.filter (fun j : Finset.range (k + 1) ↦ j.1 < m)
    let Sbase : Set (Finset.range (k + 1) → ℝ) :=
      {v | t < |∑ j ∈ subFin (k + 1), v j|} ∩
      ⋂ j : Fin k, {v | |∑ i ∈ subFin (j.1 + 1), v i| ≤ t}
    let Spos := Sbase ∩ {v | 0 ≤ ∑ j ∈ subFin (k + 1), v j}
    let Sneg := Sbase ∩ {v | ∑ j ∈ subFin (k + 1), v j < 0}
    have hSbase_meas : MeasurableSet Sbase :=
      (measurableSet_pi_sum_gt (subFin (k + 1)) t).inter
        (MeasurableSet.iInter fun j : Fin k ↦ measurableSet_pi_sum_le _ t)
    have hSpos_meas : MeasurableSet Spos := hSbase_meas.inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j))
    have hSneg_meas : MeasurableSet Sneg := hSbase_meas.inter (measurableSet_lt
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const)
    have hsum_sub : ∀ m ≤ k + 1, ∀ p, (∑ j ∈ subFin m, Δ j.1 p) = S m p := fun m hm p ↦ by
      dsimp only [subFin, S]
      refine Finset.sum_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      have hi' := Finset.mem_range.1 hi
      exact ⟨⟨i, Finset.mem_range.2 (lt_of_lt_of_le hi' hm)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩, rfl⟩
    have hE_base_eq : ∀ p, (t < |S (k + 1) p| ∧ ∀ j < k, |S (j + 1) p| ≤ t) ↔
        (fun i : Finset.range (k + 1) ↦ Δ i.1 p) ∈ Sbase := fun p ↦ by
      simp only [Sbase, mem_inter_iff, mem_ofPred_eq, mem_iInter, hsum_sub (k + 1) le_rfl p]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun m ↦ by
        rw [hsum_sub (m.1 + 1) (by omega) p]; exact h2 m.1 m.isLt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ by
          have := h2 ⟨j, hj⟩; rwa [hsum_sub (j + 1) (by omega) p] at this⟩⟩
    have hEk_pos_eq : Ek_pos = (fun p (i : Finset.range (k + 1)) ↦ Δ i.1 p) ⁻¹' Spos := by
      ext p; simp only [Ek_pos, E, Spos, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        Finset.mem_range, mem_preimage]
      rw [← hE_base_eq p, hsum_sub (k + 1) le_rfl p]
    have hEk_neg_eq : Ek_neg = (fun p (i : Finset.range (k + 1)) ↦ Δ i.1 p) ⁻¹' Sneg := by
      ext p; simp only [Ek_neg, E, Sneg, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        Finset.mem_range, mem_preimage]
      rw [← hE_base_eq p, hsum_sub (k + 1) le_rfl p]
    let ψ : (Finset.Ico (k + 1) n → ℝ) → ℝ := fun w ↦ ∑ j : Finset.Ico (k + 1) n, w j
    have hR_eq : R k = ψ ∘ fun p (j : Finset.Ico (k + 1) n) ↦ Δ j.1 p := by
      ext p; simp only [R, ψ, Function.comp_apply]
      exact (Finset.sum_attach (Finset.Ico (k + 1) n) (fun i ↦ Δ i p)).symm
    have hind_R : IndepFun (fun p (i : Finset.range (k + 1)) ↦ Δ i.1 p) (R k) Q := by
      rw [hR_eq]
      exact hR_indep_tup.comp measurable_id
        (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
    have hR_symm : (1 / 2 : ℝ) ≤ Q.real {p | 0 ≤ R k p} ∧
        (1 / 2 : ℝ) ≤ Q.real {p | R k p ≤ 0} := by
      have hswap : MeasurePreserving Prod.swap Q Q := Measure.measurePreserving_swap
      have hpre_eq : Prod.swap ⁻¹' {p | 0 ≤ R k p} = {p | R k p ≤ 0} := by
        ext p; simp only [mem_preimage, mem_ofPred_eq, R, Δ, Prod.fst_swap, Prod.snd_swap]
        have hneg : (∑ i ∈ Finset.Ico (k + 1) n, (Z i p.2 - Z i p.1)) =
            -(∑ i ∈ Finset.Ico (k + 1) n, (Z i p.1 - Z i p.2)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hneg]; constructor <;> intro h <;> linarith
      have hmeq : Q.real {p | R k p ≤ 0} = Q.real {p | 0 ≤ R k p} := by
        rw [← hpre_eq, measureReal_def, measureReal_def,
          hswap.measure_preimage (measurableSet_le measurable_const (hR_meas k)).nullMeasurableSet]
      have h1 : (1 : ℝ) ≤ Q.real {p | 0 ≤ R k p} + Q.real {p | R k p ≤ 0} := by
        have := (measureReal_mono (s₁ := univ) (s₂ := {p | 0 ≤ R k p} ∪ {p | R k p ≤ 0})
          (fun p _ ↦ le_total 0 (R k p)) (measure_ne_top Q _)).trans (measureReal_union_le _ _)
        rwa [probReal_univ] at this
      exact ⟨by linarith, by linarith⟩
    have hp1 : Q.real (Ek_pos ∩ {p | 0 ≤ R k p}) = Q.real Ek_pos * Q.real {p | 0 ≤ R k p} := by
      rw [hEk_pos_eq, show {p | 0 ≤ R k p} = R k ⁻¹' Ici 0 from rfl,
        measureReal_def, hind_R.measure_inter_preimage_eq_mul Spos (Ici 0)
          hSpos_meas measurableSet_Ici, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hp2 : Q.real (Ek_neg ∩ {p | R k p ≤ 0}) = Q.real Ek_neg * Q.real {p | R k p ≤ 0} := by
      rw [hEk_neg_eq, show {p | R k p ≤ 0} = R k ⁻¹' Iic 0 from rfl,
        measureReal_def, hind_R.measure_inter_preimage_eq_mul Sneg (Iic 0)
          hSneg_meas measurableSet_Iic, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hdisj_pn : Disjoint Ek_pos Ek_neg := Set.disjoint_iff.2 fun p ⟨⟨_, hnn⟩, ⟨_, hlt⟩⟩ ↦ by
      simp only [mem_ofPred_eq] at hnn hlt; linarith
    have hEk_split : Q.real (E k) = Q.real Ek_pos + Q.real Ek_neg := by
      have hu : E k = Ek_pos ∪ Ek_neg := by
        ext p; simp only [Ek_pos, Ek_neg, mem_union, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun hp ↦ (le_or_gt 0 (S (k + 1) p)).imp (fun h ↦ ⟨hp, h⟩) (fun h ↦ ⟨hp, h⟩),
          fun hp ↦ hp.elim And.left And.left⟩
      rw [hu, measureReal_union hdisj_pn hEk_neg_meas]
    have hsub_Sn : (Ek_pos ∩ {p | 0 ≤ R k p}) ∪ (Ek_neg ∩ {p | R k p ≤ 0}) ⊆
        E k ∩ {p | t < |S n p|} := by
      rintro p (⟨⟨hpE, hs_nn⟩, hr_nn⟩ | ⟨⟨hpE, hs_neg⟩, hr_np⟩) <;> refine ⟨hpE, ?_⟩
      · have hs : 0 ≤ S (k + 1) p := hs_nn; have hr : 0 ≤ R k p := hr_nn
        have ht_lt : t < |S (k + 1) p| := hpE.1; rw [abs_of_nonneg hs] at ht_lt
        change t < |S n p|; rw [hSR k hk p, abs_of_nonneg (by linarith)]; linarith
      · have hs : S (k + 1) p < 0 := hs_neg; have hr : R k p ≤ 0 := hr_np
        have ht_lt : t < |S (k + 1) p| := hpE.1; rw [abs_of_neg hs] at ht_lt
        change t < |S n p|; rw [hSR k hk p, abs_of_neg (by linarith)]; linarith
    have hle_Sn : Q.real (Ek_pos ∩ {p | 0 ≤ R k p}) + Q.real (Ek_neg ∩ {p | R k p ≤ 0}) ≤
        Q.real (E k ∩ {p | t < |S n p|}) :=
      (measureReal_union (hdisj_pn.mono Set.inter_subset_left Set.inter_subset_left)
        (hEk_neg_meas.inter (measurableSet_le (hR_meas k) measurable_const))).symm.trans_le
        (measureReal_mono hsub_Sn (measure_ne_top Q _))
    rw [hp1, hp2] at hle_Sn
    nlinarith [hR_symm.1, hR_symm.2, hEk_split,
      measureReal_nonneg (μ := Q) (s := Ek_pos), measureReal_nonneg (μ := Q) (s := Ek_neg)]
  have hsum_eq : ∑ k ∈ Finset.range n, Q.real (E k ∩ {p | t < |S n p|}) =
      Q.real (⋃ k ∈ Finset.range n, (E k ∩ {p | t < |S n p|})) :=
    (measureReal_biUnion_finset
      (fun i _ j _ hij ↦ (hE_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun k _ ↦ (hE_meas k).inter
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas n))))).symm
  calc Q.real {p | ∃ k < n, 2 * t < |Δ k p|}
      ≤ Q.real (⋃ k ∈ Finset.range n, E k) := measureReal_mono hcov (measure_ne_top Q _)
    _ ≤ ∑ k ∈ Finset.range n, Q.real (E k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range n, 2 * Q.real (E k ∩ {p | t < |S n p|}) :=
        Finset.sum_le_sum fun k hk ↦ hE_bound k (Finset.mem_range.1 hk)
    _ = 2 * Q.real (⋃ k ∈ Finset.range n, (E k ∩ {p | t < |S n p|})) := by
        rw [← Finset.mul_sum, hsum_eq]
    _ ≤ 2 * Q.real {p | t < |S n p|} :=
        mul_le_mul_of_nonneg_left
          (measureReal_mono (iUnion₂_subset fun _ _ ↦ Set.inter_subset_right) (measure_ne_top Q _))
          zero_le_two

end Papers.arxiv_2111_04296
