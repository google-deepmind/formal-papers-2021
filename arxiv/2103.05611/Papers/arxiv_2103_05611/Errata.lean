module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.Asymptotics
public import Papers.arxiv_2103_05611.Deterministic
public import Papers.arxiv_2103_05611.RandomizedLP

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Refutations and Counterexamples for Literal Source Discrepancies

This module proves, under standard Lean axioms only, concrete counterexamples on the canonical
pricing carriers refuting literal source typos and missing side conditions in `Main_MS_paper_R1.tex`
(`arXiv:2103.05611v2`) and historical `v1` formulas that the authors later corrected in `v2`.

## Main results

* `Papers.arxiv_2103_05611.expMeasure_virtualValue_not_antitone`,
  `Papers.arxiv_2103_05611.expMeasure_virtualValue_literal_not_antitone`: refute the non-increasing
  $(1 - \alpha) v - f(v)/\overline{F}(v)$ (`Main_MS_paper_R1.tex:860`) and
  $(1 - \alpha) v - \overline{F}(v)/f(v)$ (`l. 779`) phrasing in Section 2 on `expMeasure 1`.
* `Papers.arxiv_2103_05611.eq_subset_literal_omits_mem`,
  `Papers.arxiv_2103_05611.eq_subset_literal_refutes_thm_LB_1D`: refutes the closed interval
  $[\underline{r}_\alpha, \overline{r}_\alpha]$ omitted-regime formulation (adopted as a split
  interval in `v2` at `l. 924` and `l. 4259`).
* `Papers.arxiv_2103_05611.lem_opt_feas_literal_counterexample`: refutes $(w, 1) \in \mathcal{B}_l$
  when $q < 1$ (`lem:opt_feas`, fixed in `v2` at `l. 2688--2689` except
  $w \le \overline{r}_\alpha$).
* `Papers.arxiv_2103_05611.thm_deterministic_perf_pb_literal_muQ_false`: refutes the `v1`
  $\mu_q(p)$ formula (commented out in `v2` at `l. 2930--2932`).
* `Papers.arxiv_2103_05611.ratio_regular_properties_literal_item2_false`,
  `Papers.arxiv_2103_05611.ratio_regular_properties_literal_item5_false`: refutes the `v1`
  `ratio_regular_properties` items 2 and 5 (replaced in `v2` by `ratio_alpha_properties` and
  `r3_properties` at `l. 2950--2967`).
* `Papers.arxiv_2103_05611.lem_bsupport_literal_false`,
  `Papers.arxiv_2103_05611.lem_bsupport_unscaled_false`: refutes the `v1` extra square and missing
  $b/w$ scaling in `lem:bsupport` (fixed in `v2` at `l. 3508`).
* `Papers.arxiv_2103_05611.thm_mechanismreduction_literal_a0_false`,
  `Papers.arxiv_2103_05611.thm_mechanismreduction_literal_unscaled_false`,
  `Papers.arxiv_2103_05611.thm_mechanismreduction_uncertainty_unscaled_false`: refutes `v2`
  `thm:mechanismreduction` (`l. 1795--1801`, without $a_1 \le \underline{r}_\alpha(w, q)$ and
  $a_N / w$ scaling) and unscaled `thm:mechanismreduction_uncertainty_1` (`v1`; fixed in `v2` at
  `l. 4283--4289`).
* `Papers.arxiv_2103_05611.maximinRatio_regular_threeQuarters_le`,
  `Papers.arxiv_2103_05611.eq_small_LP_literal_exceeds_maximinRatio`,
  `Papers.arxiv_2103_05611.lpLowerVal_exceeds_maximinRatio`: refutes the literal unpenalized
  `thm:LB_LP` (i) (`eq:small-LP`, `l. 1811--1824`) and `thm:LB_LP_robust` (i) (`eq:small-LP-2`,
  `l. 2055--2070`) bounds.
* `Papers.arxiv_2103_05611.lem_qonebounds_proof_constant_false`: refutes the `v1` intermediate
  lower bound constant `(9 / 6) / log(1 / (1 - q))` in Appendix E (`fixed to 9 / 32` in `v2` at
  `l. 4100--4101`); see also `Papers.arxiv_2103_05611.not_exists_mhr_small_q_upper_inv_log` in
  `Asymptotics.lean` refuting a uniform $O(1 / \log(q^{-1}))$ upper bound when $\alpha = 1$.
* `Papers.arxiv_2103_05611.apx_upb_params_literal_tail_zero`: shows that the `v1` misplaced
  closing bracket in `apx:upb_params` (fixed in `v2` at `l. 4857`) forces the tail RHS to `0`
  whenever `p_{2N+1} = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2103_05611

/-! ### Section 2 (`Main_MS_paper_R1.tex:779, 860`): $\alpha$-virtual value sign/reciprocal typo -/

/-- The unit exponential law `expMeasure 1` belongs to `alphaRegularDistSet 0 1 {Real.exp (-1)}`,
yet the literal expression `(1 - 0) * v - f v / survival μ v` from Section 2
(`Main_MS_paper_R1.tex:860`) with density `f v = Real.exp (-v)` is strictly increasing rather than
non-increasing on `Set.Ioi 0`. -/
theorem expMeasure_virtualValue_not_antitone :
    expMeasure 1 ∈ alphaRegularDistSet 0 1 {Real.exp (-1)} ∧
      ¬ AntitoneOn (fun v : ℝ ↦ (1 - (0 : ℝ)) * v - Real.exp (-v) / survival (expMeasure 1) v)
        (Set.Ioi 0) := by
  refine ⟨unitExpMeasure_mem_alphaRegularDistSet zero_le_one zero_le_one rfl, fun hanti ↦ ?_⟩
  have hsurv : ∀ v ≥ (0 : ℝ), survival (expMeasure 1) v = Real.exp (-v) := fun v hv ↦ by
    have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
    have : NullSingletonClass (expMeasure (1 : ℝ)) :=
      TauCeti.Probability.nullSingletonClass_expMeasure 1
    rw [survival_eq_survivalFun_of_noAtoms _ v, survivalFun_expMeasure_of_nonneg zero_lt_one hv]
    simp
  have hle := hanti (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num : (1 : ℝ) ≤ 2)
  dsimp only at hle
  rw [hsurv 1 zero_le_one, hsurv 2 (by norm_num), div_self (Real.exp_pos _).ne',
    div_self (Real.exp_pos _).ne'] at hle
  linarith

/-- The unit exponential law `expMeasure 1` belongs to `alphaRegularDistSet 0 1 {Real.exp (-1)}`,
yet the literal expression `(1 - 0) * v - survival μ v / f v = v - 1` from Section 2
(`Main_MS_paper_R1.tex:779`) with density `f v = Real.exp (-v)` is strictly increasing rather than
non-increasing on `Set.Ioi 0`. -/
theorem expMeasure_virtualValue_literal_not_antitone :
    expMeasure 1 ∈ alphaRegularDistSet 0 1 {Real.exp (-1)} ∧
      ¬ AntitoneOn (fun v : ℝ ↦ (1 - (0 : ℝ)) * v - survival (expMeasure 1) v / Real.exp (-v))
        (Set.Ioi 0) := by
  refine ⟨unitExpMeasure_mem_alphaRegularDistSet zero_le_one zero_le_one rfl, fun hanti ↦ ?_⟩
  have hsurv : ∀ v ≥ (0 : ℝ), survival (expMeasure 1) v = Real.exp (-v) := fun v hv ↦ by
    have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    have : NullSingletonClass (expMeasure (1 : ℝ)) :=
      TauCeti.Probability.nullSingletonClass_expMeasure 1
    rw [survival_eq_survivalFun_of_noAtoms _ v, survivalFun_expMeasure_of_nonneg zero_lt_one hv]
    simp
  have hle := hanti (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (by norm_num : (1 : ℝ) ≤ 2)
  dsimp only at hle
  rw [hsurv 1 zero_le_one, hsurv 2 (by norm_num), div_self (Real.exp_pos _).ne',
    div_self (Real.exp_pos _).ne'] at hle
  linarith

/-! ### Section 3 & Appendix F (`Main_MS_paper_R1.tex:924, 4259`): closed `eq:subset` interval -/

/-- At `α = 1`, `w = 1`, `q = Real.exp (-2)`, the point `r = 3 / 4` satisfies `rUpper 1 1 q < r`,
yet `worstCaseDistF 1 r 1 q ∈ alphaRegularDistSet 1 1 {q}` and `r` is an optimal reserve. -/
theorem eq_subset_literal_omits_mem :
    let q : ℝ := Real.exp (-2)
    let r : ℝ := 3 / 4
    rUpper 1 1 q < (r : WithTop ℝ) ∧
      worstCaseDistF 1 r 1 q ∈ alphaRegularDistSet 1 1 {q} ∧
      IsOptimalReserve (worstCaseDistF 1 r 1 q) r := by
  intro q r
  have hq0 : 0 < q := Real.exp_pos (-2)
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hinv : gammaAlphaInv 1 q = 2 := by
    dsimp [q]; rw [gammaAlphaInv_one_eq, Real.log_exp]; norm_num
  have hru : rUpper 1 1 q = ((1 / 2 : ℝ) : WithTop ℝ) := by
    rw [rUpper_of_pos zero_lt_one, hinv]; norm_num
  have hr_mem : r ∈ reducedParamSet 1 1 q := by
    rw [mem_reducedParamSet_iff, rLower_def, hinv]
    exact ⟨by dsimp [r]; norm_num, Or.inl (by dsimp [r]; norm_num)⟩
  refine ⟨?_, worstCaseDistF_mem_alphaRegularDistSet le_rfl zero_lt_one hq0 hq1 hr_mem,
    isOptimalReserve_worstCaseDistF zero_le_one le_rfl zero_lt_one hq0 hq1 hr_mem⟩
  rw [hru, WithTop.coe_lt_coe]; dsimp [r]; norm_num

/-- Literal `eq:subset` (`[rLower, rUpper]`) omits `(rUpper, w)` when `rUpper < w`, strictly
overestimating the worst-case ratio of `Measure.dirac (1 / 2)` at `α = 1`, `w = 1`, `q = e⁻²`
and refuting the literal `thm:LB_1D` statement on `[rLower, rUpper]`. -/
theorem eq_subset_literal_refutes_thm_LB_1D :
    let q : ℝ := Real.exp (-2)
    let Ψ : Measure ℝ := Measure.dirac (1 / 2 : ℝ)
    let S_lit : Set (Measure ℝ) :=
      (fun r ↦ worstCaseDistF 1 r 1 q) ''
        {r : ℝ | rLower 1 1 q ≤ r ∧ (r : WithTop ℝ) ≤ rUpper 1 1 q}
    worstCaseRatio Ψ (alphaRegularDistSet 1 1 {q}) ≤ 2 / 3 ∧
      3 / 4 ≤ worstCaseRatio Ψ S_lit ∧
      worstCaseRatio Ψ (alphaRegularDistSet 1 1 {q}) < worstCaseRatio Ψ S_lit := by
  intro q Ψ S_lit
  have hq0 : 0 < q := Real.exp_pos (-2)
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hΨ : Ψ ∈ mechSet := dirac_mem_mechSet (by norm_num)
  have hinv : gammaAlphaInv 1 q = 2 := by
    dsimp [q]; rw [gammaAlphaInv_one_eq, Real.log_exp]; norm_num
  have hrl : rLower 1 1 q = 1 / 3 := by rw [rLower_def, hinv]; norm_num
  have hru : rUpper 1 1 q = ((1 / 2 : ℝ) : WithTop ℝ) := by
    rw [rUpper_of_pos zero_lt_one, hinv]; norm_num
  have hmem34 := eq_subset_literal_omits_mem.2.1
  have hwc_le : worstCaseRatio Ψ (alphaRegularDistSet 1 1 {q}) ≤ 2 / 3 := by
    refine (worstCaseRatio_le hΨ hmem34).trans_eq ?_
    have hr34 : (3 / 4 : ℝ) ∈ reducedParamSet 1 1 q := by
      rw [mem_reducedParamSet_iff, hrl]; exact ⟨by norm_num, Or.inl (by norm_num)⟩
    rw [competitiveRatio_worstCaseDistF_lt hΨ zero_le_one le_rfl zero_lt_one hq0 hq1
      (by rw [hrl]; norm_num) (by norm_num : (3 / 4 : ℝ) < 1)]
    have hIco : ∫ u in Set.Ico 0 (3 / 4 : ℝ), u ∂Ψ = 1 / 2 := by
      dsimp [Ψ]; rw [← integral_indicator measurableSet_Ico, integral_dirac,
        Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 (3 / 4))]
    have hIcc : ∫ u in Set.Icc (3 / 4 : ℝ) 1,
        u * condSurvivalH 1 u (3 / 4) 1 1 q ∂Ψ = 0 := setIntegral_measure_zero _ (by
      dsimp [Ψ]; rw [Measure.dirac_apply' _ measurableSet_Icc,
        Set.indicator_of_notMem (by norm_num : (1 / 2 : ℝ) ∉ Set.Icc (3 / 4) 1)])
    rw [hIco, hIcc]; norm_num
  have hS_ne : S_lit.Nonempty := ⟨worstCaseDistF 1 (1 / 3) 1 q, 1 / 3,
    ⟨by rw [hrl], by rw [hru, WithTop.coe_le_coe]; norm_num⟩, rfl⟩
  have hwc_ge : (3 / 4 : ℝ) ≤ worstCaseRatio Ψ S_lit := by
    rw [le_worstCaseRatio_iff hΨ hS_ne]
    rintro _ ⟨r, ⟨hr_lo, hr_hi⟩, rfl⟩
    rw [hrl] at hr_lo
    rw [hru, WithTop.coe_le_coe] at hr_hi
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by linarith
    rw [competitiveRatio_worstCaseDistF_lt hΨ zero_le_one le_rfl zero_lt_one hq0 hq1
      (by rw [hrl]; exact hr_lo) hr1]
    have hIco : ∫ u in Set.Ico 0 r, u ∂Ψ = 0 := setIntegral_measure_zero _ (by
      dsimp [Ψ]; rw [Measure.dirac_apply' _ measurableSet_Ico,
        Set.indicator_of_notMem (fun h : (1 / 2 : ℝ) ∈ Set.Ico 0 r ↦ hr_hi.not_gt h.2)])
    have hIcc : ∫ u in Set.Icc r 1, u * condSurvivalH 1 u r 1 1 q ∂Ψ =
        (1 / 2) * condSurvivalH 1 (1 / 2) r 1 1 q := by
      dsimp [Ψ]; rw [← integral_indicator measurableSet_Icc, integral_dirac,
        Set.indicator_of_mem (⟨hr_hi, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc r 1)]
    rw [hIco, hIcc, zero_add]
    have hcond : condSurvivalH 1 (1 / 2) r 1 1 q = Real.exp (-((1 - 2 * r) / (1 - r))) := by
      rcases eq_or_lt_of_le hr_hi with rfl | hlt
      · simp
      · rw [condSurvivalH_of_gt hlt hq0, one_mul, div_one, hinv, gammaAlpha_one]
        congr 1; field_simp [(by linarith : 1 - r ≠ 0)]
    have hexp_ge : r / (1 - r) ≤ Real.exp (-((1 - 2 * r) / (1 - r))) := by
      have hid : -((1 - 2 * r) / (1 - r)) + 1 = r / (1 - r) := by
        field_simp [(by linarith : 1 - r ≠ 0)]; ring
      linarith [Real.add_one_le_exp (-((1 - 2 * r) / (1 - r)))]
    have hmul_ge : (3 / 4 : ℝ) ≤ (1 / r) * ((1 / 2) * (r / (1 - r))) := by
      have h1r : 0 < 1 - r := by linarith
      rw [show (1 / r) * ((1 / 2) * (r / (1 - r))) = 1 / (2 * (1 - r)) by
        field_simp [hr0.ne', h1r.ne']]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [hcond]
    exact hmul_ge.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)) (by positivity))
  exact ⟨hwc_le, hwc_ge, hwc_le.trans_lt (lt_of_lt_of_le (by norm_num) hwc_ge)⟩

/-! ### Appendix C (`Main_MS_paper_R1.tex:2688--2689`): `lem:opt_feas` boundary at $r^* = w$ -/

/-- For `α = 1`, `w = 1`, `q = 1 / 2`, the pair `(1, 1)` satisfies every literal inequality of
$\mathcal{B}_l$ in `v1` `lem:opt_feas` (separated at $r^* = w$ in
`Main_MS_paper_R1.tex:2688--2689`), yet `(1, 1) ∉ feasibleReservePairSet 1 1 (1 / 2)`. -/
theorem lem_opt_feas_literal_counterexample :
    ((1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      condSurvivalH 1 1 0 1 1 (1 / 2) ≤ 1 ∧ gammaAlpha 1 (1 / 1) ≤ 1 ∧
      (1 / 2 : ℝ) / gammaAlpha 1 (1 / 1 - 1) ≤ 1) ∧
      ((1 : ℝ), (1 : ℝ)) ∉ feasibleReservePairSet 1 1 (1 / 2) := by
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · rw [condSurvivalH_right zero_lt_one zero_lt_one (by norm_num)]; norm_num
  · exact gammaAlpha_le_one le_rfl (by norm_num)
  · simp; norm_num
  · rw [feasibleReservePairSet_def] at h
    rcases h with ⟨_, _, μ, hμ, _, hsurv⟩
    have hq : survival μ 1 = 1 / 2 := hμ.1.2.2.2
    linarith

/-! ### Appendix D (`Main_MS_paper_R1.tex:2907--2967`): `v1` deterministic errata -/

/-- In `v1` `thm:deterministic_perf_pb` (commented out in `Main_MS_paper_R1.tex:2930--2932`),
plugging the formula for $\mu_{1,q}(p)$ (`muOneQ q p`) into $(q / e) \mu e^{\mu}$ yields at most
$q = 1 / 4$ across the entire interval, strictly below
`maximinRatio detMechSet (alphaRegularDistSet 1 1 {1 / 4})`. -/
theorem thm_deterministic_perf_pb_literal_muQ_false :
    let q : ℝ := 1 / 4
    (∀ p ∈ Set.Icc (1 / (1 + Real.log q⁻¹)) 1,
      p * min ((q / Real.exp 1) * muOneQ q p * Real.exp (muOneQ q p))
          (min 1 (Real.exp 1 * Real.log q⁻¹ * q ^ p)) ≤ q) ∧
      (1 / 4 : ℝ) < maximinRatio detMechSet (alphaRegularDistSet 1 1 {q}) := by
  intro q
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hq1 : q < 1 := by dsimp [q]; norm_num
  have hη : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
  have hη_inv : Real.log q⁻¹ = -Real.log q := Real.log_inv q
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hp0 : 0 ≤ p := (div_pos zero_lt_one (by linarith [hη_inv])).le.trans hp.1
    have hp1 : p ≤ 1 := hp.2
    have hμ_le1 : muOneQ q p ≤ 1 := by
      rw [muOneQ_def]
      dsimp only
      set x : ℝ := -Real.log q * (1 - p)
      have hx0 : 0 ≤ x := mul_nonneg hη.le (sub_nonneg.2 hp1)
      have hsq : x ≤ Real.sqrt (x ^ 2 + 4 * x) := Real.le_sqrt_of_sq_le (by linarith)
      have h1 : x ≤ Real.sqrt (x ^ 2 + 4 * -Real.log q * (1 - p)) := by
        rw [show x ^ 2 + 4 * -Real.log q * (1 - p) = x ^ 2 + 4 * x by dsimp [x]; ring]
        exact hsq
      linarith
    have hprod_le : muOneQ q p * Real.exp (muOneQ q p) ≤ Real.exp 1 := by
      rcases le_or_gt (muOneQ q p) 0 with hμ0 | hμ0
      · exact (mul_nonpos_of_nonpos_of_nonneg hμ0 (Real.exp_pos _).le).trans (Real.exp_pos 1).le
      · exact (mul_le_mul hμ_le1 (Real.exp_le_exp.2 hμ_le1) (Real.exp_pos _).le
          zero_le_one).trans_eq (one_mul _)
    have hterm_le : (q / Real.exp 1) * muOneQ q p * Real.exp (muOneQ q p) ≤ q := by
      rw [mul_assoc]
      calc (q / Real.exp 1) * (muOneQ q p * Real.exp (muOneQ q p))
          ≤ (q / Real.exp 1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hprod_le (div_nonneg hq0.le (Real.exp_pos 1).le)
        _ = q := div_mul_cancel₀ _ (Real.exp_pos 1).ne'
    exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hterm_le) hp0).trans
      (mul_le_of_le_one_left hq0.le hp1)
  · have hmono : maximinRatio detMechSet (alphaRegularDistSet 0 1 {q}) ≤
        maximinRatio detMechSet (alphaRegularDistSet 1 1 {q}) := by
      refine maximinRatio_antitone_right nonempty_detMechSet detMechSet_subset_mechSet ?_
        (fun _ h ↦ alphaRegularDistSet_valid h) (alphaRegularDistSet_antitone zero_le_one 1 {q})
      obtain ⟨μ, hμ⟩ := reducedDistSet_nonempty (α := 1) zero_lt_one hq0 hq1
      exact ⟨μ, reducedDistSet_subset_alphaRegularDistSet le_rfl zero_lt_one hq0 hq1 hμ⟩
    have hreg : maximinRatio detMechSet (alphaRegularDistSet 0 1 {q}) = 2 / 3 := by
      rw [maximinRatio_detMechSet_regular zero_lt_one hq0 hq1, optDetRatioRegular_def]
      dsimp [q]
      rw [ite_eq_left_iff.mpr (by norm_num)]
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; norm_num
    linarith

/-- In `v1` `ratio_regular_properties` item 2 (replaced at `Main_MS_paper_R1.tex:2950--2967`),
even after correcting `[1, q]` to `[q, 1]`, `∀ p ∈ [q, 1], regRatio3 p q ≤ regRatio2 p q` holds
at `q = 2 / 5` despite `q < 1 / 2`. -/
theorem ratio_regular_properties_literal_item2_false :
    (∀ p ∈ Set.Icc (2 / 5 : ℝ) 1, regRatio3 p (2 / 5) ≤ regRatio2 p (2 / 5)) ∧
      ¬ ((1 / 2 : ℝ) ≤ 2 / 5) := by
  refine ⟨fun p hp ↦ ?_, by norm_num⟩
  rw [regRatio3_def, regRatio2_def]
  have hden : 0 < 1 - (1 - (2 / 5 : ℝ)) * (1 - p) := by nlinarith [hp.1, hp.2]
  rw [div_le_iff₀ hden]
  nlinarith [hp.1, hp.2]

/-- In `v1` `ratio_regular_properties` item 5 (replaced at `Main_MS_paper_R1.tex:2950--2967`),
at `q = 9 / 25` and `p = 1 / 2`, we have `p ≤ 1 - (1 - 2 * q)^2 / (1 - q)` and `1 / 4 ≤ q`, yet
`regRatio2 p q < regRatio1 p q`. -/
theorem ratio_regular_properties_literal_item5_false :
    let q : ℝ := 9 / 25
    let p : ℝ := 1 / 2
    p ≤ 1 - (1 - 2 * q) ^ 2 / (1 - q) ∧ (1 / 4 : ℝ) ≤ q ∧ regRatio2 p q < regRatio1 p q := by
  intro q p
  refine ⟨by norm_num [q, p], by norm_num [q], ?_⟩
  rw [regRatio2_def, regRatio1_def, mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos (by
    rw [sub_pos, Real.sqrt_lt' zero_lt_one]; norm_num [p, q]))]
  have hsq : Real.sqrt ((1 - p) * (1 - q)) = 2 * Real.sqrt 2 / 5 := by
    rw [show (1 - p) * (1 - q) = (2 / 5 : ℝ) ^ 2 * 2 by norm_num [p, q],
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hs2_lo : (1.41 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2_hi : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hsq]
  dsimp [p, q]; nlinarith

/-! ### Section 5.1 & Appendices E–F (`Main_MS_paper_R1.tex:1795--1801, 3508, 4283--4289`) -/

/-- `v1` `lem:bsupport` (fixed in `Main_MS_paper_R1.tex:3508`) with squared denominator fails at
`α = 0, w = 1, q = 1 / 2, b = 2, r = 10, Ψ = Measure.dirac 10`: truncation yields `11 / 15 < 7 / 9`.
-/
theorem lem_bsupport_literal_false :
    let w : ℝ := 1
    let q : ℝ := 1 / 2
    let b : ℝ := 2
    let Ψ : Measure ℝ := Measure.dirac 10
    let F : Measure ℝ := worstCaseDistF 0 10 w q
    w < b ∧ F ∈ alphaRegularDistSet 0 w {q} ∧ Ψ ∈ mechSet ∧ (b : WithTop ℝ) ≤ rUpper 0 w q ∧
      competitiveRatio (truncateMech b Ψ) F <
        competitiveRatio Ψ F - 1 / (q * (1 + (q⁻¹ - 1) * b) ^ 2) := by
  intro w q b Ψ F
  have hred : (10 : ℝ) ∈ reducedParamSet 0 w q := by
    rw [mem_reducedParamSet_iff, rLower_def, gammaAlphaInv_zero_alpha]
    exact ⟨by norm_num [w, q], Or.inr (by rw [rUpper_zero]; exact le_top)⟩
  have hF := worstCaseDistF_mem_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one
    (by norm_num) (by norm_num) hred
  have htrunc : truncateMech b Ψ = Measure.dirac 2 := by
    have hm : Measurable (fun x : ℝ ↦ min x b) := (continuous_id.min continuous_const).measurable
    dsimp [Ψ, b]
    rw [truncateMech_def, Measure.map_dirac' hm]
    norm_num
  have hopt : oracleOpt F = 10 / 11 := by
    dsimp [F]
    rw [oracleOpt_worstCaseDistF (α := 0) le_rfl zero_le_one zero_lt_one (by norm_num)
        (by norm_num) hred,
      ite_eq_right_iff.mpr (by norm_num), condSurvivalH_of_gt (by norm_num) (by norm_num),
      one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
    norm_num [w, q]
  have hcrΨ : competitiveRatio Ψ F = 1 := by
    dsimp [Ψ, F]
    rw [competitiveRatio_dirac (by norm_num), hopt,
      survival_worstCaseDistF_of_ge_le (α := 0) (r := 10) (w := w) (q := q)
        zero_le_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) le_rfl,
      condSurvivalH_of_gt (by norm_num) (by norm_num), one_mul, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by norm_num)]
    norm_num [w, q]
  have hcrT : competitiveRatio (truncateMech b Ψ) F = 11 / 15 := by
    rw [htrunc, competitiveRatio_dirac (by norm_num), hopt]
    dsimp [F]
    rw [survival_worstCaseDistF_of_ge_le (α := 0) (r := 10) (w := w) (q := q)
        zero_le_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      condSurvivalH_of_gt (by norm_num) (by norm_num), one_mul, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by norm_num)]
    norm_num [w, q]
  refine ⟨by norm_num [w, b], hF, dirac_mem_mechSet (by norm_num),
    by rw [rUpper_zero]; exact le_top, ?_⟩
  rw [hcrT, hcrΨ]; norm_num [q, b]

/-- Even without the extra square, dropping the `b / w` scaling in `lem:bsupport` fails for
`w = 10, b = 20, q = 1 / 2, r = 100, Ψ = Measure.dirac 100`. -/
theorem lem_bsupport_unscaled_false :
    let w : ℝ := 10
    let q : ℝ := 1 / 2
    let b : ℝ := 20
    let Ψ : Measure ℝ := Measure.dirac 100
    let F : Measure ℝ := worstCaseDistF 0 100 w q
    w < b ∧ F ∈ alphaRegularDistSet 0 w {q} ∧ Ψ ∈ mechSet ∧ (b : WithTop ℝ) ≤ rUpper 0 w q ∧
      competitiveRatio (truncateMech b Ψ) F <
        competitiveRatio Ψ F - 1 / (q * (1 + (q⁻¹ - 1) * b)) := by
  intro w q b Ψ F
  have hred : (100 : ℝ) ∈ reducedParamSet 0 w q := by
    rw [mem_reducedParamSet_iff, rLower_def, gammaAlphaInv_zero_alpha]
    exact ⟨by norm_num [w, q], Or.inr (by rw [rUpper_zero]; exact le_top)⟩
  have hF := worstCaseDistF_mem_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num)
    (by norm_num) (by norm_num) hred
  have htrunc : truncateMech b Ψ = Measure.dirac 20 := by
    have hm : Measurable (fun x : ℝ ↦ min x b) := (continuous_id.min continuous_const).measurable
    dsimp [Ψ, b]
    rw [truncateMech_def, Measure.map_dirac' hm]
    norm_num
  have hopt : oracleOpt F = 100 / 11 := by
    dsimp [F]
    rw [oracleOpt_worstCaseDistF (α := 0) le_rfl zero_le_one (by norm_num) (by norm_num)
        (by norm_num) hred,
      ite_eq_right_iff.mpr (by norm_num), condSurvivalH_of_gt (by norm_num) (by norm_num),
      one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
    norm_num [w, q]
  have hcrΨ : competitiveRatio Ψ F = 1 := by
    dsimp [Ψ, F]
    rw [competitiveRatio_dirac (by norm_num), hopt,
      survival_worstCaseDistF_of_ge_le (α := 0) (r := 100) (w := w) (q := q)
        zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl,
      condSurvivalH_of_gt (by norm_num) (by norm_num), one_mul, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by norm_num)]
    norm_num [w, q]
  have hcrT : competitiveRatio (truncateMech b Ψ) F = 11 / 15 := by
    rw [htrunc, competitiveRatio_dirac (by norm_num), hopt]
    dsimp [F]
    rw [survival_worstCaseDistF_of_ge_le (α := 0) (r := 100) (w := w) (q := q)
        zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      condSurvivalH_of_gt (by norm_num) (by norm_num), one_mul, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by norm_num)]
    norm_num [w, q]
  refine ⟨by norm_num [w, b], hF, dirac_mem_mechSet (by norm_num),
    by rw [rUpper_zero]; exact le_top, ?_⟩
  rw [hcrT, hcrΨ]; norm_num [q, b]

/-- Missing lower anchor `a₁ ≤ rLower α w q` in `thm:mechanismreduction`
(`Main_MS_paper_R1.tex:1795--1801`): at `α = 0, w = 1, q = 1 / 10`, `Ψ = Measure.dirac (2 / 5)`, and
a 500-point grid on `[9 / 10, 20]`, every mechanism in `mechSetOn a` scores at most `9 / 41` while
the literal RHS exceeds `0.30`. -/
theorem thm_mechanismreduction_literal_a0_false :
    let q : ℝ := 1 / 10
    let Ψ : Measure ℝ := Measure.dirac (2 / 5)
    let a : Fin 500 → ℝ := fun i ↦ 9 / 10 + (i : ℝ) * (191 / 4990)
    StrictMono a ∧ 0 < a 0 ∧ a 0 ≤ 1 ∧ 1 ≤ a (Fin.last 499) ∧
      (∀ i : Fin 499, a i.succ - a i.castSucc = 191 / 4990) ∧
      ∀ Ψ' ∈ mechSetOn a,
        worstCaseRatio Ψ' (alphaRegularDistSet 0 1 {q}) <
          worstCaseRatio Ψ (alphaRegularDistSet 0 1 {q}) - (191 / 4990 : ℝ) / a 0 -
            1 / (q * (1 + (q⁻¹ - 1) * a (Fin.last 499))) := by
  intro q Ψ a
  have ha_mono : StrictMono a := fun i j hij ↦ by
    dsimp [a]; have : (i : ℝ) < j := Nat.cast_lt.2 hij; nlinarith
  have ha0 : a 0 = 9 / 10 := by dsimp [a]; simp
  have halast : a (Fin.last 499) = 20 := by
    dsimp [a, Fin.last]; norm_num
  have hstep : ∀ i : Fin 499, a i.succ - a i.castSucc = 191 / 4990 := fun i ↦ by
    dsimp [a, Fin.succ, Fin.castSucc]; push_cast; ring
  have hΨ_wc : worstCaseRatio Ψ (alphaRegularDistSet 0 1 {q}) = 2 / 5 := by
    have hΨm : Ψ ∈ mechSet := dirac_mem_mechSet (by norm_num)
    rw [worstCaseRatio_alphaRegularDistSet_eq_reduced hΨm (α := 0) le_rfl zero_le_one
        zero_lt_one (by norm_num) (by norm_num),
      worstCaseRatio_dirac_reducedDistSet_regular_eq_min (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
    have hR2 : regRatio2 (2 / 5) q = 2 / 5 := by rw [regRatio2_def]
    have hR3 : (2 / 5 : ℝ) ≤ regRatio3 (2 / 5) q := by
      rw [regRatio3_def]; dsimp [q]; norm_num
    have hR1 : (2 / 5 : ℝ) ≤ regRatio1 (2 / 5) q := by
      rw [regRatio1_def]
      have hsq : (7 / 10 : ℝ) < Real.sqrt ((1 - 2 / 5) * (1 - q)) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num [q]
      have hsqrt_lt : Real.sqrt ((1 - 2 / 5) * (1 - q)) < 1 :=
        (Real.sqrt_lt' zero_lt_one).2 (by norm_num [q])
      have hden_pos : 0 < (1 - Real.sqrt ((1 - 2 / 5) * (1 - q))) ^ 2 :=
        sq_pos_of_pos (by linarith)
      have hsqrt_le : Real.sqrt ((1 - 2 / 5) * (1 - q)) ≤ 1 := hsqrt_lt.le
      have hden_lt : (1 - Real.sqrt ((1 - 2 / 5) * (1 - q))) ^ 2 < 1 / 10 := by
        nlinarith
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      dsimp [q]; nlinarith
    rw [hR2, min_eq_left hR3, min_eq_right hR1]
  refine ⟨ha_mono, by rw [ha0]; norm_num, by rw [ha0]; norm_num, by rw [halast]; norm_num,
    hstep, fun Ψ' hΨ' ↦ ?_⟩
  rw [mem_mechSetOn_iff] at hΨ'
  rcases hΨ' with ⟨p, hp0, hp1, rfl⟩
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by linarith [ha_mono.monotone (Fin.zero_le i), ha0]
  have hmemΨ' : discreteMech a p ∈ mechSet := discreteMech_mem_mechSet ha_nn hp0 hp1
  have hred12 : (1 / 2 : ℝ) ∈ reducedParamSet 0 1 q := by
    rw [mem_reducedParamSet_iff, rLower_def, gammaAlphaInv_zero_alpha]
    exact ⟨by norm_num [q], Or.inl (by norm_num)⟩
  have hF12 : worstCaseDistF 0 (1 / 2) 1 q ∈ alphaRegularDistSet 0 1 {q} :=
    worstCaseDistF_mem_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one (by norm_num)
      (by norm_num) hred12
  have hopt12 : oracleOpt (worstCaseDistF 0 (1 / 2) 1 q) = 1 / 2 := by
    rw [oracleOpt_worstCaseDistF (α := 0) le_rfl zero_le_one zero_lt_one (by norm_num)
        (by norm_num) hred12,
      ite_eq_left_iff.mpr (by norm_num)]
  have hqinv : q⁻¹ - 1 = 9 := by dsimp [q]; norm_num
  have hpt : ∀ i : Fin 500,
      a i * survival (worstCaseDistF 0 (1 / 2) 1 q) (a i) ≤ 9 / 82 := fun i ↦ by
    have hai9 : 9 / 10 ≤ a i := by linarith [ha_mono.monotone (Fin.zero_le i), ha0]
    rcases le_or_gt (a i) 1 with hai1 | hai1
    · rw [survival_worstCaseDistF_of_lt_mid (α := 0) (r := 1 / 2) (w := 1) (q := q)
          zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by linarith) hai1,
        condSurvivalH_of_gt (by linarith) (by norm_num), one_mul, div_one,
        gammaAlphaInv_zero_alpha, hqinv,
        show (a i - 1 / 2) / (1 - 1 / 2) = 2 * a i - 1 by ring,
        gammaAlpha_zero_alpha (by linarith)]
      rw [div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith
    · rw [survival_worstCaseDistF_of_lt_gt (α := 0) (r := 1 / 2) (w := 1) (q := q)
          zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hai1, mul_zero]
      norm_num
  have hwc_le : worstCaseRatio (discreteMech a p) (alphaRegularDistSet 0 1 {q}) ≤ 9 / 41 := by
    refine (worstCaseRatio_le hmemΨ' hF12).trans ?_
    rw [competitiveRatio_def, hopt12, expectedRevenue_discreteMech hp0]
    have hsum : ∑ i : Fin 500, p i * (a i * survival (worstCaseDistF 0 (1 / 2) 1 q) (a i)) ≤
        9 / 82 := calc
      ∑ i : Fin 500, p i * (a i * survival (worstCaseDistF 0 (1 / 2) 1 q) (a i))
        ≤ ∑ i : Fin 500, p i * (9 / 82) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hp0 i)
      _ = (∑ i : Fin 500, p i) * (9 / 82) := by rw [← Finset.sum_mul]
      _ = 9 / 82 := by rw [hp1, one_mul]
    rw [div_le_iff₀ (by norm_num)]; linarith
  rw [hΨ_wc, ha0, halast]; dsimp [q] at hwc_le ⊢; linarith

private lemma threePointMech_worstCase_lower {qh : ℝ} (hqh : qh = 3 / 4 ∨ qh = 4 / 5) :
    let Ψ : Measure ℝ := discreteMech ![1000, 2000, 6000] ![1 / 2, 1 / 4, 1 / 4]
    3 / 10 ≤ worstCaseRatio Ψ (alphaRegularDistSet 0 1000 (Set.Icc (3 / 4) qh)) := by
  intro Ψ
  have hqh0 : (0 : ℝ) < qh := by rcases hqh with rfl | rfl <;> norm_num
  have hqh34 : (3 / 4 : ℝ) ≤ qh := by rcases hqh with rfl | rfl <;> norm_num
  have hqh1 : qh < 1 := by rcases hqh with rfl | rfl <;> norm_num
  let a0 : Fin 3 → ℝ := ![1000, 2000, 6000]
  have ha0v : a0 0 = 1000 := rfl
  have ha1v : a0 1 = 2000 := rfl
  have ha2v : a0 2 = 6000 := rfl
  have ha_nn : ∀ i : Fin 3, 0 ≤ a0 i := by intro i; fin_cases i <;> norm_num [a0]
  have hp0 : ∀ i : Fin 3, 0 ≤ (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hp1 : ∑ i : Fin 3, (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]; norm_num
  have hΨm : Ψ ∈ mechSet := discreteMech_mem_mechSet ha_nn hp0 hp1
  rw [worstCaseRatio_alphaRegularDistSet_Icc_eq_reduced hΨm (α := 0) le_rfl zero_le_one
      (by norm_num) (by norm_num) hqh34 hqh1,
    le_worstCaseRatio_reducedDistSetInterval_iff hΨm (α := 0) le_rfl zero_le_one
      (by norm_num) (by norm_num) hqh34 hqh1]
  constructor
  · intro r hrl hrw
    rw [rLower_def, gammaAlphaInv_zero_alpha] at hrl
    have hrl' : 750 ≤ r := by linarith [show (1000 : ℝ) / ((3 / 4)⁻¹ - 1 + 1) = 750 by norm_num]
    have hr0 : 0 < r := by linarith
    have hIco : 0 ≤ ∫ u in Set.Ico 0 r, u ∂Ψ := by
      dsimp [Ψ]
      rw [← integral_indicator measurableSet_Ico, integral_discreteMech hp0]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hp0 i) (Set.indicator_nonneg (s := Set.Ico 0 r) (fun _ hx ↦ hx.1) _)
    have hIcc : ∫ u in Set.Icc r 1000, u * condSurvivalH 0 u r 1 1000 (3 / 4) ∂Ψ = 375 := by
      dsimp [Ψ]
      rw [← integral_indicator measurableSet_Icc, integral_discreteMech hp0, Fin.sum_univ_three]
      change (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 0 * Set.indicator (Set.Icc r 1000) _ (a0 0) +
          (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 1 * Set.indicator (Set.Icc r 1000) _ (a0 1) +
          (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 2 * Set.indicator (Set.Icc r 1000) _ (a0 2) = 375
      rw [ha0v, ha1v, ha2v,
        Set.indicator_of_mem (⟨hrw.le, le_rfl⟩ : (1000 : ℝ) ∈ Set.Icc r 1000),
        Set.indicator_of_notMem (by norm_num : (2000 : ℝ) ∉ Set.Icc r 1000),
        Set.indicator_of_notMem (by norm_num : (6000 : ℝ) ∉ Set.Icc r 1000),
        condSurvivalH_right hrw zero_lt_one (by norm_num)]
      norm_num
    rw [hIcc]
    have h38 : (3 / 10 : ℝ) ≤ (1 / r) * (0 + 375) := by
      rw [zero_add, one_div_mul_eq_div, le_div_iff₀ hr0]; linarith
    exact h38.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  · intro r hrw _
    have hr0 : 0 < r := by linarith
    let f : ℝ → ℝ := fun u ↦ u * condSurvivalH 0 u 0 1 1000 qh
    have hqh_inv : 0 < qh⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hqh0).2 hqh1)
    have hf_val : ∀ u ≥ 0, f u = u / (1 + (qh⁻¹ - 1) * (u / 1000)) := fun u hu ↦ by
      dsimp [f]
      rcases eq_or_lt_of_le hu with rfl | hu0
      · simp
      · have harg : -1 < (qh⁻¹ - 1) * ((u - 0) / (1000 - 0)) := by
          have : 0 ≤ (qh⁻¹ - 1) * ((u - 0) / (1000 - 0)) := by positivity
          linarith
        rw [condSurvivalH_of_gt hu0 hqh0, one_mul, div_one, gammaAlphaInv_zero_alpha,
          gammaAlpha_zero_alpha harg, div_eq_mul_inv]
        congr 2; ring
    have hf_mono : MonotoneOn f (Set.Icc 0 6000) :=
      monotoneOn_mul_condSurvivalH_zero_one (α := 0) (w := 1000) (q := qh) (r := 6000)
        le_rfl zero_le_one (by norm_num) hqh0 hqh1 (by rw [rUpper_zero]; exact le_top)
    have hf_ub : f r < 1000 / (qh⁻¹ - 1) := by
      rw [hf_val r hr0.le]
      have hden : 0 < 1 + (qh⁻¹ - 1) * (r / 1000) := by positivity
      rw [div_lt_div_iff₀ hden hqh_inv]; nlinarith
    have hf_pos : 0 < f r := mul_pos hr0 (condSurvivalH_pos (α := 0) zero_le_one (by norm_num)
      zero_lt_one hqh0 hqh1.le)
    have hIcc : ∫ u in Set.Icc 0 r, f u ∂Ψ =
        (1 / 2) * f 1000 + (if 2000 ≤ r then (1 / 4) * f 2000 else 0) +
          (if 6000 ≤ r then (1 / 4) * f 6000 else 0) := by
      dsimp [Ψ]
      rw [← integral_indicator measurableSet_Icc, integral_discreteMech hp0, Fin.sum_univ_three]
      change (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 0 * Set.indicator (Set.Icc 0 r) f (a0 0) +
          (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 1 * Set.indicator (Set.Icc 0 r) f (a0 1) +
          (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 2 * Set.indicator (Set.Icc 0 r) f (a0 2) = _
      rw [ha0v, ha1v, ha2v,
        Set.indicator_of_mem (⟨by norm_num, hrw⟩ : (1000 : ℝ) ∈ Set.Icc 0 r)]
      have hpv0 : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 0 = 1 / 2 := rfl
      have hpv1 : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 1 = 1 / 4 := rfl
      have hpv2 : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) 2 = 1 / 4 := rfl
      rw [hpv0, hpv1, hpv2]
      have h2 : (1 / 4 : ℝ) * Set.indicator (Set.Icc 0 r) f 2000 =
          if 2000 ≤ r then (1 / 4) * f 2000 else 0 := by
        split_ifs with h
        · rw [Set.indicator_of_mem (⟨by norm_num, h⟩ : (2000 : ℝ) ∈ Set.Icc 0 r)]
        · rw [Set.indicator_of_notMem (fun hm ↦ h (Set.mem_Icc.1 hm).2), mul_zero]
      have h6 : (1 / 4 : ℝ) * Set.indicator (Set.Icc 0 r) f 6000 =
          if 6000 ≤ r then (1 / 4) * f 6000 else 0 := by
        split_ifs with h
        · rw [Set.indicator_of_mem (⟨by norm_num, h⟩ : (6000 : ℝ) ∈ Set.Icc 0 r)]
        · rw [Set.indicator_of_notMem (fun hm ↦ h (Set.mem_Icc.1 hm).2), mul_zero]
      rw [h2, h6]
    change (3 / 10 : ℝ) ≤ (1 / f r) * ∫ u in Set.Icc 0 r, f u ∂Ψ
    rw [hIcc, one_div_mul_eq_div, le_div_iff₀ hf_pos]
    have hf1000 : f 1000 = 1000 * qh := by
      rw [hf_val 1000 (by norm_num)]; field_simp [hqh0.ne']; ring
    have hf2000 : f 2000 = 2000 / (2 * qh⁻¹ - 1) := by
      rw [hf_val 2000 (by norm_num), show (1 : ℝ) + (qh⁻¹ - 1) * (2000 / 1000) = 2 * qh⁻¹ - 1 by
        ring]
    have hf6000 : f 6000 = 6000 / (6 * qh⁻¹ - 5) := by
      rw [hf_val 6000 (by norm_num), show (1 : ℝ) + (qh⁻¹ - 1) * (6000 / 1000) = 6 * qh⁻¹ - 5 by
        ring]
    rcases lt_or_ge r 2000 with hr2 | hr2
    · have h2_ite : (if (2000 : ℝ) ≤ r then (1 / 4) * f 2000 else 0) = 0 :=
        ite_eq_right_iff.mpr fun hm ↦ absurd hm hr2.not_ge
      have h6_ite : (if (6000 : ℝ) ≤ r then (1 / 4) * f 6000 else 0) = 0 :=
        ite_eq_right_iff.mpr fun hm ↦ absurd hm (by linarith)
      have hfr2 : f r ≤ f 2000 := hf_mono ⟨hr0.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hr2.le
      rw [hf2000] at hfr2
      rw [h2_ite, h6_ite, hf1000]
      rcases hqh with rfl | rfl <;> nlinarith
    · rcases lt_or_ge r 6000 with hr6 | hr6
      · have h2_ite : (if (2000 : ℝ) ≤ r then (1 / 4) * f 2000 else 0) = (1 / 4) * f 2000 :=
          ite_eq_left_iff.mpr fun hm ↦ absurd hr2 hm
        have h6_ite : (if (6000 : ℝ) ≤ r then (1 / 4) * f 6000 else 0) = 0 :=
          ite_eq_right_iff.mpr fun hm ↦ absurd hm hr6.not_ge
        have hfr6 : f r ≤ f 6000 := hf_mono ⟨hr0.le, hr6.le⟩ ⟨by norm_num, le_rfl⟩ hr6.le
        rw [hf6000] at hfr6
        rw [h2_ite, h6_ite, hf1000, hf2000]
        rcases hqh with rfl | rfl <;> nlinarith
      · have h2_ite : (if (2000 : ℝ) ≤ r then (1 / 4) * f 2000 else 0) = (1 / 4) * f 2000 :=
          ite_eq_left_iff.mpr fun hm ↦ absurd hr2 hm
        have h6_ite : (if (6000 : ℝ) ≤ r then (1 / 4) * f 6000 else 0) = (1 / 4) * f 6000 :=
          ite_eq_left_iff.mpr fun hm ↦ absurd hr6 hm
        rw [h2_ite, h6_ite, hf1000, hf2000, hf6000]
        rcases hqh with rfl | rfl <;> nlinarith

private lemma mechSetOn_grid_ub {qh : ℝ} (hqh : (3 / 4 : ℝ) ≤ qh) (_hqh1 : qh < 1)
    {a : Fin 201 → ℝ} (ha0 : a 0 = 750) (halast : a (Fin.last 200) = 1000) (ha_mono : StrictMono a)
    {Ψ' : Measure ℝ} (hΨ' : Ψ' ∈ mechSetOn a) :
    worstCaseRatio Ψ' (alphaRegularDistSet 0 1000 (Set.Icc (3 / 4) qh)) ≤ 1003 / 4000 := by
  rw [mem_mechSetOn_iff] at hΨ'
  rcases hΨ' with ⟨p, hp0, hp1, rfl⟩
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by linarith [ha_mono.monotone (Fin.zero_le i), ha0]
  have hmemΨ' : discreteMech a p ∈ mechSet := discreteMech_mem_mechSet ha_nn hp0 hp1
  have hred : (1000000 : ℝ) ∈ reducedParamSet 0 1000 (3 / 4) := by
    rw [mem_reducedParamSet_iff, rLower_def, gammaAlphaInv_zero_alpha]
    exact ⟨by norm_num, Or.inr (by rw [rUpper_zero]; exact le_top)⟩
  have hF_sing : worstCaseDistF 0 1000000 1000 (3 / 4) ∈ alphaRegularDistSet 0 1000 {3 / 4} :=
    worstCaseDistF_mem_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num) (by norm_num)
      (by norm_num) hred
  have hF : worstCaseDistF 0 1000000 1000 (3 / 4) ∈
      alphaRegularDistSet 0 1000 (Set.Icc (3 / 4) qh) :=
    ⟨⟨hF_sing.1.1, hF_sing.1.2.1, hF_sing.1.2.2.1,
      show survival _ 1000 ∈ Set.Icc (3 / 4) qh by rw [hF_sing.1.2.2.2]; exact ⟨le_rfl, hqh⟩⟩,
      hF_sing.2⟩
  have hopt : oracleOpt (worstCaseDistF 0 1000000 1000 (3 / 4)) = 3000000 / 1003 := by
    rw [oracleOpt_worstCaseDistF (α := 0) le_rfl zero_le_one (by norm_num) (by norm_num)
        (by norm_num) hred,
      ite_eq_right_iff.mpr (by norm_num), condSurvivalH_of_gt (by norm_num) (by norm_num),
      one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
    norm_num
  have hpt : ∀ i : Fin 201,
      a i * survival (worstCaseDistF 0 1000000 1000 (3 / 4)) (a i) ≤ 750 := fun i ↦ by
    have hai0 : 0 ≤ a i := ha_nn i
    have hai_le : a i ≤ 1000 := by
      rw [← halast]; exact ha_mono.monotone (Fin.le_last i)
    rw [survival_worstCaseDistF_of_ge_le (α := 0) (r := 1000000) (w := 1000) (q := 3 / 4)
      zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)]
    have hmono := monotoneOn_mul_condSurvivalH_zero_one (α := 0) (w := 1000) (q := 3 / 4)
      (r := 1000) le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (by rw [rUpper_zero]; exact le_top)
    have hres := hmono ⟨hai0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hai_le
    dsimp only at hres
    rw [condSurvivalH_right (by norm_num) zero_lt_one (by norm_num)] at hres
    linarith
  refine (worstCaseRatio_le hmemΨ' hF).trans ?_
  rw [competitiveRatio_def, hopt, expectedRevenue_discreteMech hp0]
  have hsum : ∑ i : Fin 201, p i * (a i * survival (worstCaseDistF 0 1000000 1000 (3 / 4)) (a i)) ≤
      750 := calc
    ∑ i : Fin 201, p i * (a i * survival (worstCaseDistF 0 1000000 1000 (3 / 4)) (a i))
      ≤ ∑ i : Fin 201, p i * 750 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hpt i) (hp0 i)
    _ = (∑ i : Fin 201, p i) * 750 := by rw [← Finset.sum_mul]
    _ = 750 := by rw [hp1, one_mul]
  rw [div_le_iff₀ (by norm_num)]; linarith

/-- Missing `a_N / w` scaling in `thm:mechanismreduction` (`Main_MS_paper_R1.tex:1795--1801`): at
`α = 0, w = 1000, q = 3 / 4`, even with `a₁ = rLower 0 1000 (3 / 4) = 750` and `a_N = 1000 = w`,
every mechanism on `[750, 1000]` scores at most `1003 / 4000`, below the literal RHS `> 0.29`. -/
theorem thm_mechanismreduction_literal_unscaled_false :
    let q : ℝ := 3 / 4
    let Ψ : Measure ℝ := discreteMech ![1000, 2000, 6000] ![1 / 2, 1 / 4, 1 / 4]
    let a : Fin 201 → ℝ := fun i ↦ 750 + (i : ℝ) * (5 / 4)
    StrictMono a ∧ 0 < a 0 ∧ a 0 ≤ 1000 ∧ 1000 ≤ a (Fin.last 200) ∧
      (∀ i : Fin 200, a i.succ - a i.castSucc = 5 / 4) ∧
      ∀ Ψ' ∈ mechSetOn a,
        worstCaseRatio Ψ' (alphaRegularDistSet 0 1000 {q}) <
          worstCaseRatio Ψ (alphaRegularDistSet 0 1000 {q}) - (5 / 4 : ℝ) / a 0 -
            1 / (q * (1 + (q⁻¹ - 1) * a (Fin.last 200))) := by
  intro q Ψ a
  have ha_mono : StrictMono a := fun i j hij ↦ by
    dsimp [a]; have : (i : ℝ) < j := Nat.cast_lt.2 hij; nlinarith
  have ha0 : a 0 = 750 := by dsimp [a]; simp
  have halast : a (Fin.last 200) = 1000 := by dsimp [a, Fin.last]; norm_num
  have hstep : ∀ i : Fin 200, a i.succ - a i.castSucc = 5 / 4 := fun i ↦ by
    dsimp [a, Fin.succ, Fin.castSucc]; push_cast; ring
  have hΨ_lb := threePointMech_worstCase_lower (qh := 3 / 4) (Or.inl rfl)
  rw [Set.Icc_self] at hΨ_lb
  refine ⟨ha_mono, by rw [ha0]; norm_num, by rw [ha0]; norm_num, by rw [halast],
    hstep, fun Ψ' hΨ' ↦ ?_⟩
  have hΨ'_ub := mechSetOn_grid_ub (qh := 3 / 4) le_rfl (by norm_num) ha0 halast ha_mono hΨ'
  rw [Set.Icc_self] at hΨ'_ub
  rw [ha0, halast]; dsimp [q] at hΨ_lb hΨ'_ub ⊢; linarith

/-- Missing `a_N / w` scaling in `v1` `thm:mechanismreduction_uncertainty_1` (fixed in
`Main_MS_paper_R1.tex:4286`): same counterexample for `I = Set.Icc (3 / 4) (4 / 5)`. -/
theorem thm_mechanismreduction_uncertainty_unscaled_false :
    let ql : ℝ := 3 / 4
    let qh : ℝ := 4 / 5
    let Ψ : Measure ℝ := discreteMech ![1000, 2000, 6000] ![1 / 2, 1 / 4, 1 / 4]
    let a : Fin 201 → ℝ := fun i ↦ 750 + (i : ℝ) * (5 / 4)
    StrictMono a ∧ a 0 = rLower 0 1000 ql ∧ 1000 ≤ a (Fin.last 200) ∧
      (∀ i : Fin 200, a i.succ - a i.castSucc = 5 / 4) ∧
      ∀ Ψ' ∈ mechSetOn a,
        worstCaseRatio Ψ' (alphaRegularDistSet 0 1000 (Set.Icc ql qh)) <
          worstCaseRatio Ψ (alphaRegularDistSet 0 1000 (Set.Icc ql qh)) -
            (5 / 4 : ℝ) / rLower 0 1000 ql -
            1 / (qh * (1 + (qh⁻¹ - 1) * a (Fin.last 200))) := by
  intro ql qh Ψ a
  have ha_mono : StrictMono a := fun i j hij ↦ by
    dsimp [a]; have : (i : ℝ) < j := Nat.cast_lt.2 hij; nlinarith
  have ha0 : a 0 = 750 := by dsimp [a]; simp
  have hrl : rLower 0 1000 ql = 750 := by
    rw [rLower_def, gammaAlphaInv_zero_alpha]; dsimp [ql]; norm_num
  have halast : a (Fin.last 200) = 1000 := by dsimp [a, Fin.last]; norm_num
  have hstep : ∀ i : Fin 200, a i.succ - a i.castSucc = 5 / 4 := fun i ↦ by
    dsimp [a, Fin.succ, Fin.castSucc]; push_cast; ring
  have hΨ_lb := threePointMech_worstCase_lower (qh := 4 / 5) (Or.inr rfl)
  refine ⟨ha_mono, ha0.trans hrl.symm, by rw [halast], hstep, fun Ψ' hΨ' ↦ ?_⟩
  have hΨ'_ub := mechSetOn_grid_ub (qh := 4 / 5) (by norm_num) (by norm_num) ha0 halast ha_mono hΨ'
  rw [hrl, halast]; dsimp [ql, qh] at hΨ_lb hΨ'_ub ⊢; linarith

/-! ### Sections 5.1 & 6 (`Main_MS_paper_R1.tex:1811--1824, 2055--2070`): `eq:small-LP` -/

/-- Exact Yao upper bound `maximinRatio mechSet (alphaRegularDistSet 0 1 {3 / 4}) ≤ 503 / 800`
from the two-point mixture `worstCaseDistF 0 (3 / 4) 1 (3 / 4)` and
`worstCaseDistF 0 100 1 (3 / 4)`. -/
theorem maximinRatio_regular_threeQuarters_le :
    maximinRatio mechSet (alphaRegularDistSet 0 1 {3 / 4}) ≤ 503 / 800 := by
  let μ₀ := worstCaseDistF 0 (3 / 4) 1 (3 / 4)
  let μ₁ := worstCaseDistF 0 100 1 (3 / 4)
  have hred0 : (3 / 4 : ℝ) ∈ reducedParamSet 0 1 (3 / 4) := by
    rw [mem_reducedParamSet_iff, rLower_def, gammaAlphaInv_zero_alpha]
    exact ⟨by norm_num, Or.inl (by norm_num)⟩
  have hred1 : (100 : ℝ) ∈ reducedParamSet 0 1 (3 / 4) := by
    rw [mem_reducedParamSet_iff, rLower_def, gammaAlphaInv_zero_alpha]
    exact ⟨by norm_num, Or.inr (by rw [rUpper_zero]; exact le_top)⟩
  have hμ₀_mem : μ₀ ∈ alphaRegularDistSet 0 1 {3 / 4} :=
    worstCaseDistF_mem_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one
      (by norm_num) (by norm_num) hred0
  have hμ₁_mem : μ₁ ∈ alphaRegularDistSet 0 1 {3 / 4} :=
    worstCaseDistF_mem_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one
      (by norm_num) (by norm_num) hred1
  have hopt1 : oracleOpt μ₁ = 300 / 103 := by
    dsimp [μ₁]
    rw [oracleOpt_worstCaseDistF (α := 0) le_rfl zero_le_one zero_lt_one (by norm_num)
        (by norm_num) hred1,
      ite_eq_right_iff.mpr (by norm_num), condSurvivalH_of_gt (by norm_num) (by norm_num),
      one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
    norm_num
  refine maximinRatio_le_finset_avg nonempty_mechSet subset_rfl Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty) ![μ₀, μ₁]
    (fun i _ ↦ by fin_cases i <;> assumption)
    (fun i _ ↦ by fin_cases i <;> exact alphaRegularDistSet_valid ‹_›)
    fun p hp ↦ ?_
  rw [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  rcases le_or_gt p 1 with hp1 | hp1
  · have hr0 : competitiveRatio (Measure.dirac p) μ₀ ≤ 1 :=
      competitiveRatio_le_one (dirac_mem_mechSet hp) hμ₀_mem.1.1 hμ₀_mem.1.2.1 hμ₀_mem.1.2.2.1
    have hr1 : competitiveRatio (Measure.dirac p) μ₁ ≤ 103 / 400 := by
      rw [competitiveRatio_dirac hp, hopt1]
      dsimp [μ₁]
      rw [survival_worstCaseDistF_of_ge_le (α := 0) (r := 100) (w := 1) (q := 3 / 4)
        zero_le_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by linarith)]
      have hmono := monotoneOn_mul_condSurvivalH_zero_one (α := 0) (w := 1) (q := 3 / 4)
        (r := 1) le_rfl zero_le_one zero_lt_one (by norm_num) (by norm_num)
        (by rw [rUpper_zero]; exact le_top)
      have hrev := hmono ⟨hp, hp1⟩ ⟨zero_le_one, le_rfl⟩ hp1
      dsimp only at hrev
      rw [condSurvivalH_right zero_lt_one zero_lt_one (by norm_num), one_mul] at hrev
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  · have hr0 : competitiveRatio (Measure.dirac p) μ₀ = 0 := by
      rw [competitiveRatio_dirac hp]; dsimp [μ₀]
      rw [survival_worstCaseDistF_of_lt_gt (α := 0) (r := 3 / 4) (w := 1) (q := 3 / 4)
        zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp1,
        mul_zero, zero_div]
    have hr1 : competitiveRatio (Measure.dirac p) μ₁ ≤ 1 :=
      competitiveRatio_le_one (dirac_mem_mechSet hp) hμ₁_mem.1.1 hμ₁_mem.1.2.1 hμ₁_mem.1.2.2.1
    linarith

private lemma maximinRatio_regular_Icc_threeQuarters_le :
    maximinRatio mechSet (alphaRegularDistSet 0 1 (Set.Icc (3 / 4) (4 / 5))) ≤ 503 / 800 := by
  have hne : (alphaRegularDistSet 0 1 {3 / 4}).Nonempty := by
    obtain ⟨μ, hμ⟩ := reducedDistSet_nonempty (α := 0) (w := 1) (q := 3 / 4)
      zero_lt_one (by norm_num) (by norm_num)
    exact ⟨μ, reducedDistSet_subset_alphaRegularDistSet (zero_le_one : (0 : ℝ) ≤ 1) zero_lt_one
      (by norm_num) (by norm_num) hμ⟩
  have hsub : alphaRegularDistSet 0 1 {3 / 4} ⊆
      alphaRegularDistSet 0 1 (Set.Icc (3 / 4) (4 / 5)) := fun μ hμ ↦
    ⟨⟨hμ.1.1, hμ.1.2.1, hμ.1.2.2.1, by rw [show survival μ 1 = 3 / 4 from hμ.1.2.2.2]; norm_num⟩,
      hμ.2⟩
  exact (maximinRatio_antitone_right nonempty_mechSet subset_rfl hne
    (fun _ h ↦ alphaRegularDistSet_valid h) hsub).trans maximinRatio_regular_threeQuarters_le

/-- Literal `eq:small-LP` (`Main_MS_paper_R1.tex:1811--1824`, `thm:LB_LP` (i)) and `eq:small-LP-2`
(`Main_MS_paper_R1.tex:2055--2070`, `thm:LB_LP_robust` (i)) on `[3/4, 17/20, 19/20, 1, 1001/1000]`
(`N = 2`, `a 2 < 1`, `a 3 = 1`) admit feasible nonnegative unit-sum weights `p = ![0, 0, 1, 0, 0]`
achieving `c = 9 / 11 > 503 / 800`, strictly exceeding `maximinRatio`. -/
theorem eq_small_LP_literal_exceeds_maximinRatio :
    let a : Fin 5 → ℝ := ![3 / 4, 17 / 20, 19 / 20, 1, 1001 / 1000]
    let p : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
    let c : ℝ := 9 / 11
    StrictMono a ∧ a 2 < 1 ∧ a 3 = 1 ∧ (∀ j, 0 ≤ p j) ∧ (∑ j, p j ≤ 1) ∧
      (∀ i : Fin 3,
        c ≤ (1 / a ⟨i.1 + 1, by omega⟩) *
          (∑ j : Fin 3,
            if j.1 ≤ i.1 then a ⟨j.1, by omega⟩ * p ⟨j.1, by omega⟩
            else a ⟨j.1, by omega⟩ *
              condSurvivalH 0 (a ⟨j.1, by omega⟩) (a ⟨i.1, by omega⟩) 1 1 (3 / 4) *
                p ⟨j.1, by omega⟩)) ∧
      (c ≤ (1 / (a 4 * condSurvivalH 0 (a 4) 0 1 1 (3 / 4))) *
        ∑ j : Fin 4, a j.castSucc * condSurvivalH 0 (a j.castSucc) 0 1 1 (3 / 4) * p j.castSucc) ∧
      (c ≤ (1 / (a 4 * condSurvivalH 0 (a 4) 0 1 1 (4 / 5))) *
        ∑ j : Fin 4, a j.castSucc * condSurvivalH 0 (a j.castSucc) 0 1 1 (4 / 5) * p j.castSucc) ∧
      maximinRatio mechSet (alphaRegularDistSet 0 1 {3 / 4}) < c ∧
      maximinRatio mechSet (alphaRegularDistSet 0 1 (Set.Icc (3 / 4) (4 / 5))) < c := by
  intro a p c
  have ha0 : a 0 = 3 / 4 := rfl
  have ha1 : a 1 = 17 / 20 := rfl
  have ha2 : a 2 = 19 / 20 := rfl
  have ha3 : a 3 = 1 := rfl
  have ha4 : a 4 = 1001 / 1000 := rfl
  have hpv0 : p 0 = 0 := rfl
  have hpv1 : p 1 = 0 := rfl
  have hpv2 : p 2 = 1 := rfl
  have hpv3 : p 3 = 0 := rfl
  have hpv4 : p 4 = 0 := rfl
  have ha_mono : StrictMono a := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i
    · change a 0 < a 1; rw [ha0, ha1]; norm_num
    · change a 1 < a 2; rw [ha1, ha2]; norm_num
    · change a 2 < a 3; rw [ha2, ha3]; norm_num
    · change a 3 < a 4; rw [ha3, ha4]; norm_num
  have hp0 : ∀ j, 0 ≤ p j := fun j ↦ by fin_cases j <;> norm_num [p]
  have hp1 : ∑ j, p j ≤ 1 := by
    rw [Fin.sum_univ_five]; rw [hpv0, hpv1, hpv2, hpv3, hpv4]; norm_num
  have hL : ∀ i : Fin 3,
      c ≤ (1 / a ⟨i.1 + 1, by omega⟩) *
        (∑ j : Fin 3,
          if j.1 ≤ i.1 then a ⟨j.1, by omega⟩ * p ⟨j.1, by omega⟩
          else a ⟨j.1, by omega⟩ *
            condSurvivalH 0 (a ⟨j.1, by omega⟩) (a ⟨i.1, by omega⟩) 1 1 (3 / 4) *
              p ⟨j.1, by omega⟩) := by
    intro i; rw [Fin.sum_univ_three]
    fin_cases i
    · change c ≤ (1 / a 1) * ((a 0 * p 0) +
        (a 1 * condSurvivalH 0 (a 1) (a 0) 1 1 (3 / 4) * p 1) +
        (a 2 * condSurvivalH 0 (a 2) (a 0) 1 1 (3 / 4) * p 2))
      rw [ha0, ha1, ha2, hpv0, hpv1, hpv2]
      simp only [mul_zero, zero_add, add_zero, mul_one]
      rw [condSurvivalH_of_gt (by norm_num) (by norm_num), one_mul,
        gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
      dsimp [c]; norm_num
    · change c ≤ (1 / a 2) * ((a 0 * p 0) + (a 1 * p 1) +
        (a 2 * condSurvivalH 0 (a 2) (a 1) 1 1 (3 / 4) * p 2))
      rw [ha0, ha1, ha2, hpv0, hpv1, hpv2, condSurvivalH_of_gt (by norm_num) (by norm_num),
        one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
      dsimp [c]; norm_num
    · change c ≤ (1 / a 3) * ((a 0 * p 0) + (a 1 * p 1) + (a 2 * p 2))
      rw [ha0, ha1, ha2, ha3, hpv0, hpv1, hpv2]; dsimp [c]; norm_num
  have hR_34 : c ≤ (1 / (a 4 * condSurvivalH 0 (a 4) 0 1 1 (3 / 4))) *
      ∑ j : Fin 4, a j.castSucc * condSurvivalH 0 (a j.castSucc) 0 1 1 (3 / 4) * p j.castSucc := by
    rw [Fin.sum_univ_four]
    change c ≤ (1 / (a 4 * condSurvivalH 0 (a 4) 0 1 1 (3 / 4))) *
      (a 0 * condSurvivalH 0 (a 0) 0 1 1 (3 / 4) * p 0 +
       a 1 * condSurvivalH 0 (a 1) 0 1 1 (3 / 4) * p 1 +
       a 2 * condSurvivalH 0 (a 2) 0 1 1 (3 / 4) * p 2 +
       a 3 * condSurvivalH 0 (a 3) 0 1 1 (3 / 4) * p 3)
    rw [ha2, ha4, hpv0, hpv1, hpv2, hpv3,
      condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 1001 / 1000) (by norm_num),
      condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 19 / 20) (by norm_num),
      one_mul, one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num),
      gammaAlpha_zero_alpha (by norm_num)]
    dsimp [c]; norm_num
  have hR_45 : c ≤ (1 / (a 4 * condSurvivalH 0 (a 4) 0 1 1 (4 / 5))) *
      ∑ j : Fin 4, a j.castSucc * condSurvivalH 0 (a j.castSucc) 0 1 1 (4 / 5) * p j.castSucc := by
    rw [Fin.sum_univ_four]
    change c ≤ (1 / (a 4 * condSurvivalH 0 (a 4) 0 1 1 (4 / 5))) *
      (a 0 * condSurvivalH 0 (a 0) 0 1 1 (4 / 5) * p 0 +
       a 1 * condSurvivalH 0 (a 1) 0 1 1 (4 / 5) * p 1 +
       a 2 * condSurvivalH 0 (a 2) 0 1 1 (4 / 5) * p 2 +
       a 3 * condSurvivalH 0 (a 3) 0 1 1 (4 / 5) * p 3)
    rw [ha2, ha4, hpv0, hpv1, hpv2, hpv3,
      condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 1001 / 1000) (by norm_num),
      condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 19 / 20) (by norm_num),
      one_mul, one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num),
      gammaAlpha_zero_alpha (by norm_num)]
    dsimp [c]; norm_num
  exact ⟨ha_mono, by rw [ha2]; norm_num, ha3, hp0, hp1, hL, hR_34, hR_45,
    maximinRatio_regular_threeQuarters_le.trans_lt (by norm_num [c]),
    maximinRatio_regular_Icc_threeQuarters_le.trans_lt (by norm_num [c])⟩

/-- Even after fixing `p_{2N} ≥ 0`, `a₀ = rLower α w ql`, `a_{N+1} = w`, and `Fin (2 * N + 2)`
indexing, omitting the truncation penalty or `lpLowerTailRhs` causes `lpLowerVal` to strictly
exceed `maximinRatio` on `![3/4, 17/20, 19/20, 1, 1001/1000, 1002/1000]`. -/
theorem lpLowerVal_exceeds_maximinRatio :
    let a' : Fin (2 * 2 + 2) → ℝ :=
      ![3 / 4, 17 / 20, 19 / 20, 1, 1001 / 1000, 1002 / 1000]
    StrictMono a' ∧ a' 0 = rLower 0 1 (3 / 4) ∧ a' 3 = 1 ∧
      maximinRatio mechSet (alphaRegularDistSet 0 1 {3 / 4}) <
        lpLowerVal (N := 2) 0 1 (3 / 4) (3 / 4) a' ∧
      maximinRatio mechSet (alphaRegularDistSet 0 1 (Set.Icc (3 / 4) (4 / 5))) <
        lpLowerVal (N := 2) 0 1 (3 / 4) (4 / 5) a' := by
  intro a'
  let p' : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
  have ha0 : a' 0 = 3 / 4 := rfl
  have ha1 : a' 1 = 17 / 20 := rfl
  have ha2 : a' 2 = 19 / 20 := rfl
  have ha3 : a' 3 = 1 := rfl
  have ha4 : a' 4 = 1001 / 1000 := rfl
  have ha5 : a' 5 = 1002 / 1000 := rfl
  have hpv0 : p' 0 = 0 := rfl
  have hpv1 : p' 1 = 0 := rfl
  have hpv2 : p' 2 = 1 := rfl
  have hpv3 : p' 3 = 0 := rfl
  have hpv4 : p' 4 = 0 := rfl
  have ha_mono : StrictMono a' := Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    fin_cases i
    · change a' 0 < a' 1; rw [ha0, ha1]; norm_num
    · change a' 1 < a' 2; rw [ha1, ha2]; norm_num
    · change a' 2 < a' 3; rw [ha2, ha3]; norm_num
    · change a' 3 < a' 4; rw [ha3, ha4]; norm_num
    · change a' 4 < a' 5; rw [ha4, ha5]; norm_num
  have har : a' 0 = rLower 0 1 (3 / 4) := by
    rw [rLower_def, gammaAlphaInv_zero_alpha, ha0]; norm_num
  have haw : a' ⟨2 + 1, by omega⟩ = 1 := ha3
  have hp0 : ∀ j : Fin 5, 0 ≤ p' j := fun j ↦ by fin_cases j <;> norm_num [p']
  have hp1 : ∑ j : Fin 5, p' j ≤ 1 := by
    rw [Fin.sum_univ_five, hpv0, hpv1, hpv2, hpv3, hpv4]; norm_num
  have hL : ∀ i : Fin 3, (9 / 11 : ℝ) ≤ lpLowerLeftRhs 0 1 (3 / 4)
      (fun m : Fin 4 ↦ a' ⟨m.1, by omega⟩) (fun j : Fin 3 ↦ p' ⟨j.1, by omega⟩) i := by
    intro i; rw [lpLowerLeftRhs_def, Fin.sum_univ_three]
    fin_cases i
    · change (9 / 11 : ℝ) ≤ (1 / a' 1) * ((a' 0 * p' 0) +
        (a' 1 * condSurvivalH 0 (a' 1) (a' 0) 1 1 (3 / 4) * p' 1) +
        (a' 2 * condSurvivalH 0 (a' 2) (a' 0) 1 1 (3 / 4) * p' 2))
      rw [ha0, ha1, ha2, hpv0, hpv1, hpv2]
      simp only [mul_zero, zero_add, add_zero, mul_one]
      rw [condSurvivalH_of_gt (by norm_num) (by norm_num), one_mul,
        gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
      norm_num
    · change (9 / 11 : ℝ) ≤ (1 / a' 2) * ((a' 0 * p' 0) + (a' 1 * p' 1) +
        (a' 2 * condSurvivalH 0 (a' 2) (a' 1) 1 1 (3 / 4) * p' 2))
      rw [ha0, ha1, ha2, hpv0, hpv1, hpv2, condSurvivalH_of_gt (by norm_num) (by norm_num),
        one_mul, gammaAlphaInv_zero_alpha, gammaAlpha_zero_alpha (by norm_num)]
      norm_num
    · change (9 / 11 : ℝ) ≤ (1 / a' 3) * ((a' 0 * p' 0) + (a' 1 * p' 1) + (a' 2 * p' 2))
      rw [ha0, ha1, ha2, ha3, hpv0, hpv1, hpv2]; norm_num
  have hR_eval : ∀ {qh : ℝ}, (qh = 3 / 4 ∨ qh = 4 / 5) → ∀ k : Fin 2,
      (9 / 11 : ℝ) ≤ lpLowerRightRhs 0 1 qh a' p' k := by
    intro qh hqh k
    rw [lpLowerRightRhs_def, Fin.sum_univ_five]
    have hqh0 : 0 < qh := by rcases hqh with rfl | rfl <;> norm_num
    fin_cases k
    · change (9 / 11 : ℝ) ≤ (1 / (a' 4 * condSurvivalH 0 (a' 4) 0 1 1 qh)) *
        (a' 0 * condSurvivalH 0 (a' 0) 0 1 1 qh * p' 0 +
         a' 1 * condSurvivalH 0 (a' 1) 0 1 1 qh * p' 1 +
         a' 2 * condSurvivalH 0 (a' 2) 0 1 1 qh * p' 2 +
         a' 3 * condSurvivalH 0 (a' 3) 0 1 1 qh * p' 3 + 0)
      rw [ha2, ha4, hpv0, hpv1, hpv2, hpv3,
        condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 1001 / 1000) hqh0,
        condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 19 / 20) hqh0,
        one_mul, one_mul, gammaAlphaInv_zero_alpha,
        gammaAlpha_zero_alpha (by rcases hqh with rfl | rfl <;> norm_num),
        gammaAlpha_zero_alpha (by rcases hqh with rfl | rfl <;> norm_num)]
      rcases hqh with rfl | rfl <;> norm_num
    · change (9 / 11 : ℝ) ≤ (1 / (a' 5 * condSurvivalH 0 (a' 5) 0 1 1 qh)) *
        (a' 0 * condSurvivalH 0 (a' 0) 0 1 1 qh * p' 0 +
         a' 1 * condSurvivalH 0 (a' 1) 0 1 1 qh * p' 1 +
         a' 2 * condSurvivalH 0 (a' 2) 0 1 1 qh * p' 2 +
         a' 3 * condSurvivalH 0 (a' 3) 0 1 1 qh * p' 3 +
         a' 4 * condSurvivalH 0 (a' 4) 0 1 1 qh * p' 4)
      rw [ha2, ha5, hpv0, hpv1, hpv2, hpv3, hpv4,
        condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 1002 / 1000) hqh0,
        condSurvivalH_of_gt (by norm_num : (0 : ℝ) < 19 / 20) hqh0,
        one_mul, one_mul, gammaAlphaInv_zero_alpha,
        gammaAlpha_zero_alpha (by rcases hqh with rfl | rfl <;> norm_num),
        gammaAlpha_zero_alpha (by rcases hqh with rfl | rfl <;> norm_num)]
      rcases hqh with rfl | rfl <;> norm_num
  have hlp34 : (9 / 11 : ℝ) ≤ lpLowerVal (N := 2) 0 1 (3 / 4) (3 / 4) a' := by
    rw [lpLowerVal_def]
    exact le_csSup (lpLowerVal_bddAbove (N := 2) zero_lt_one ha_mono haw)
      ⟨p', hp0, hp1, hL, hR_eval (Or.inl rfl)⟩
  have hlp45 : (9 / 11 : ℝ) ≤ lpLowerVal (N := 2) 0 1 (3 / 4) (4 / 5) a' := by
    rw [lpLowerVal_def]
    exact le_csSup (lpLowerVal_bddAbove (N := 2) zero_lt_one ha_mono haw)
      ⟨p', hp0, hp1, hL, hR_eval (Or.inr rfl)⟩
  exact ⟨ha_mono, har, ha3,
    (maximinRatio_regular_threeQuarters_le.trans_lt (by norm_num)).trans_le hlp34,
    (maximinRatio_regular_Icc_threeQuarters_le.trans_lt (by norm_num)).trans_le hlp45⟩

/-! ### Appendix E (`Main_MS_paper_R1.tex:4100--4101`) & Appendix F.3 (`l. 4857`): `v1` errata -/

/-- In `v1` Appendix E (fixed to `9 / 32` in `Main_MS_paper_R1.tex:4100--4101`, Step 1 of
`lem:qonebounds`), the `9 / 4` square replacement gives the lower bound
`(9 / 6) / log(1 / (1 - q))`, which exceeds `1` (and `maximinRatio`) at `q = 3 / 4`. -/
theorem lem_qonebounds_proof_constant_false :
    maximinRatio mechSet (alphaRegularDistSet 0 1 {3 / 4}) ≤ 1 ∧
      (1 : ℝ) < (9 / 6 : ℝ) / Real.log (1 / (1 - (3 / 4 : ℝ))) := by
  refine ⟨maximinRatio_alphaRegularDistSet_le_one zero_le_one zero_lt_one
    (by norm_num) (by norm_num), ?_⟩
  have h4 : (1 / (1 - (3 / 4 : ℝ)) : ℝ) = 4 := by norm_num
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_lt : Real.log 4 < 3 / 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    have hexp3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by simp
    have hsq : (4 : ℝ) ^ 2 < (Real.exp (3 / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = 3 by norm_num, hexp3]
      linarith
    nlinarith [Real.exp_pos (3 / 2)]
  rw [h4, lt_div_iff₀ hlog4_pos]; linarith

/-- In `v1` Appendix F (`apx:upb_params`, fixed in `Main_MS_paper_R1.tex:4857`), the misplaced
closing bracket before `p_{2N+1}` multiplies the entire tail sum by `p_{2N+1}`, collapsing the
literal RHS to `0` whenever `p_{2N+1} = 0` (making the literal constraint infeasible for `c > 0`
on mechanisms supported in `[0, a_{2N+1}]`). -/
theorem apx_upb_params_literal_tail_zero {N : ℕ} (α w qh : ℝ) (a p : Fin (2 * N + 2) → ℝ)
    (hp_last : p (Fin.last (2 * N + 1)) = 0) :
    let il : Fin (2 * N + 2) := Fin.last (2 * N + 1)
    (1 / (a il * condSurvivalH α (a il) 0 1 w qh)) *
      ((∑ j : Fin (2 * N + 2),
        if hj : j.1 < 2 * N + 1 then
          let j1 : Fin (2 * N + 2) := ⟨j.1 + 1, by omega⟩
          a j1 * condSurvivalH α (a j1) 0 1 w qh * p j
        else 0) +
       rUpperRevBound α w qh) * p il = 0 := by
  intro il
  rw [show p il = 0 from hp_last, mul_zero]

end Papers.arxiv_2103_05611
