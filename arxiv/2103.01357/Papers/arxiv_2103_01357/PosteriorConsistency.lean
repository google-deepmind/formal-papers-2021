module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Tang, Claudia Kirch, Jeong Eun Lee,
   Renate Meyer, "Posterior consistency for the spectral density of non-Gaussian stationary time
   series", arXiv:2103.01357, https://arxiv.org/abs/2103.01357. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01357.PriorPositivity
public import Papers.arxiv_2103_01357.WhittleAssumptions

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Posterior Consistency for Non-Gaussian Stationary Time Series and Examples

This module formalizes Sections 3.5, 4, and 5 (final consistency proof) of Tang, Kirch, Lee,
and Meyer (`arXiv:2103.01357v3`):

- **Main posterior consistency theorem (`Section 3.5` & `Section 5`)**:
  `thm_3_1_posteriorProb` and `thm_3_1_posteriorMeasure` (`thm:3.1`), proving that
  $\Pi_n(B^c(\varphi_0, r)) \to 0$ in $P$-probability as $n \to \infty$ for every $r > 0$.
- **Examples of regular non-Gaussian and non-$C^1$ time series (`Section 4`)**:
  - `pastSigmaNonpos`, `futureSigmaGe`, `alphaMixCoeff`, `IsStrongMixing`, and
    `isRegularProcess_of_isStrongMixing` (`Section 4.2`, Bradley Theorem 2.14: every stationary
    zero-mean $L^2$ strong mixing sequence has a trivial past tail $\sigma$-algebra and is
    regular).
  - `cantorMA1SpectralDensity` (`Section 4.1`): spectral density of the MA(1) process with
    centered standard Cantor innovations.
  - `piecewiseLinearSpectralDensity` (`eq:psd0`), exact cosine Fourier series
    `hasSum_piecewiseLinearSpectralDensity_cosine`, exact autocovariance sequence
    `piecewiseLinearAutocov`, and `not_summable_rpow_mul_piecewiseLinearAutocov`
    ($\sum_{h \in \mathbb{Z}} |h|^\alpha |\gamma_0(h)| = \infty$ for all $\alpha > 1$).

## Source correspondence

- `JTSA_arxiv.tex` (`arXiv:2103.01357v3`):
  - Section 3.5 & Section 5: `\label{thm:3.1}` and proof of posterior consistency.
  - Section 4 (`\label{section:4}`): `\label{subsection 4.1}`, strong mixing sequences, and
    `\label{eq:psd0}`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2103_01357

/-! ### Section 3.5 & Section 5: Main Posterior Consistency Theorem (`Theorem 3.1`) -/

section MainTheorem

private lemma neg_log_sub_one_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ y - Real.log y - 1 := by
  have h := Real.log_le_sub_one_of_pos hy
  linarith

private lemma neg_log_sub_one_eq_zero_iff {y : ℝ} (hy : 0 < y) :
    y - Real.log y - 1 = 0 ↔ y = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ by simp [h1]⟩
  by_contra hne
  have hexp : y < Real.exp (y - 1) := by
    simpa using Real.add_one_lt_exp (sub_ne_zero.mpr hne)
  have hlog : Real.log y < y - 1 := by
    simpa using Real.log_lt_log hy hexp
  linarith

private lemma limitRateH_self_lt {m M : ℝ} (hm : 0 < m)
    (φ₀ φ : ParamSpace m M) (hne : φ ≠ φ₀) :
    limitRateH φ₀.1 φ₀.1 < limitRateH φ₀.1 φ.1 := by
  have hdiff_eq : limitRateH φ₀.1 φ.1 - limitRateH φ₀.1 φ₀.1 =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (φ₀.1 (projUnit t) / φ.1 (projUnit t) -
          Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t)) - 1) := by
    rw [limitRateH_def, limitRateH_def]
    have h1 : (fun t : ℝ ↦ φ₀.1 (projUnit t) / φ₀.1 (projUnit t) -
        Real.log (φ₀.1 (projUnit t) / φ₀.1 (projUnit t))) = fun _ ↦ (1 : ℝ) := by
      funext t
      rw [div_self (paramSpace_pos hm φ₀ (projUnit t)).ne', Real.log_one, sub_zero]
    rw [h1]
    have hcont : Continuous (fun t : ℝ ↦ φ₀.1 (projUnit t) / φ.1 (projUnit t) -
        Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t))) := by
      have hdiv : Continuous (fun t : ℝ ↦ φ₀.1 (projUnit t) / φ.1 (projUnit t)) :=
        (φ₀.1.continuous.comp continuous_projUnit).div
          (φ.1.continuous.comp continuous_projUnit)
          fun t ↦ (paramSpace_pos hm φ (projUnit t)).ne'
      exact hdiv.sub (hdiv.log fun t ↦ (div_pos (paramSpace_pos hm φ₀ (projUnit t))
        (paramSpace_pos hm φ (projUnit t))).ne')
    have hint_sub : (∫ t in (0 : ℝ)..1,
        (φ₀.1 (projUnit t) / φ.1 (projUnit t) -
          Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t)) - 1)) =
        (∫ t in (0 : ℝ)..1,
          (φ₀.1 (projUnit t) / φ.1 (projUnit t) -
            Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t)))) -
        ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      have hfun : (fun t : ℝ ↦ φ₀.1 (projUnit t) / φ.1 (projUnit t) -
          Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t)) - 1) =
          (fun t : ℝ ↦ φ₀.1 (projUnit t) / φ.1 (projUnit t) -
            Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t))) - (fun _ : ℝ ↦ (1 : ℝ)) := by
        funext t; simp
      rw [hfun]
      exact intervalIntegral.integral_sub (hcont.intervalIntegrable (μ := volume) 0 1)
        intervalIntegrable_const
    rw [hint_sub]
    ring
  have hx_ne : ∃ x : I, φ.1 x ≠ φ₀.1 x := by
    by_contra hall
    push Not at hall
    exact hne (ParamSpace.ext (ContinuousMap.ext hall))
  obtain ⟨x₀, hx₀⟩ := hx_ne
  let g : ℝ → ℝ := fun t ↦ φ₀.1 (projUnit t) / φ.1 (projUnit t) -
    Real.log (φ₀.1 (projUnit t) / φ.1 (projUnit t)) - 1
  have hg_cont : Continuous g := by
    have hdiv : Continuous (fun t : ℝ ↦ φ₀.1 (projUnit t) / φ.1 (projUnit t)) :=
      (φ₀.1.continuous.comp continuous_projUnit).div
        (φ.1.continuous.comp continuous_projUnit)
        fun t ↦ (paramSpace_pos hm φ (projUnit t)).ne'
    exact (hdiv.sub (hdiv.log fun t ↦ (div_pos (paramSpace_pos hm φ₀ (projUnit t))
      (paramSpace_pos hm φ (projUnit t))).ne')).sub continuous_const
  have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦
    neg_log_sub_one_nonneg (div_pos (paramSpace_pos hm φ₀ (projUnit t))
      (paramSpace_pos hm φ (projUnit t)))
  have hg_x₀_pos : 0 < g (x₀ : ℝ) := by
    refine lt_of_le_of_ne (hg_nonneg (x₀ : ℝ)) fun h0 ↦ ?_
    have hy1 := (neg_log_sub_one_eq_zero_iff (div_pos (paramSpace_pos hm φ₀ (projUnit (x₀ : ℝ)))
      (paramSpace_pos hm φ (projUnit (x₀ : ℝ))))).mp h0.symm
    rw [projUnit_coe, div_eq_one_iff_eq (paramSpace_pos hm φ x₀).ne'] at hy1
    exact hx₀ hy1.symm
  have hex_ioo : ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, 0 < g t₁ := by
    obtain ⟨δg, hδg_pos, hδg⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (g (x₀ : ℝ) / 2) (half_pos hg_x₀_pos)
    let t₁ : ℝ := if (x₀ : ℝ) ≤ 1 / 2 then min ((x₀ : ℝ) + δg / 2) (3 / 4)
      else max ((x₀ : ℝ) - δg / 2) (1 / 4)
    have ht₁_mem : t₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [t₁]
      split_ifs with hx_half
      · exact ⟨lt_min (by linarith [x₀.2.1]) (by norm_num),
          lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      · exact ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
          max_lt (by linarith [x₀.2.2]) (by norm_num)⟩
    have ht₁_dist : dist t₁ (x₀ : ℝ) < δg := by
      dsimp only [t₁]
      split_ifs with hx_half
      · rw [Real.dist_eq, abs_of_nonneg]
        · exact lt_of_le_of_lt (sub_le_sub_right (min_le_left _ _) _) (by linarith)
        · have : (x₀ : ℝ) ≤ 3 / 4 := by linarith
          linarith [le_min (by linarith : (x₀ : ℝ) ≤ (x₀ : ℝ) + δg / 2) this]
      · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg]
        · exact lt_of_le_of_lt (sub_le_sub_left (le_max_left _ _) _) (by linarith)
        · have : 1 / 4 ≤ (x₀ : ℝ) := by linarith
          linarith [max_le (by linarith : (x₀ : ℝ) - δg / 2 ≤ (x₀ : ℝ)) this]
    have hg_t₁ : 0 < g t₁ := by
      have h1 := hδg ht₁_dist
      rw [Real.dist_eq] at h1
      linarith [(abs_sub_le_iff.mp h1.le).2]
    exact ⟨t₁, ht₁_mem, hg_t₁⟩
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, g t := by
    obtain ⟨t₁, ht₁_ioo, hg_t₁⟩ := hex_ioo
    exact intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn (fun t _ ↦ hg_nonneg t)
      ⟨t₁, Set.Ioo_subset_Icc_self ht₁_ioo, hg_t₁⟩
  linarith

private theorem thm_3_1_both {Ω Ω_p : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_p]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {δ m M : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hass : Assumption31 φ₀ φ_par δ m M)
    (hφ₀_mem : elipNorm φ₀ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ₀ x)
    {r : ℝ} (hr : 0 < r) :
    TendstoInMeasure P
      (fun n ω ↦ posteriorProb
        (restrictedSpectralPrior (implicitSpectralPrior P_p φ_par δ τ K G) m M)
        (correctedWhittleProxy φ_par X) n ω
        (complBallParam m M ⟨φ₀, hφ₀_mem⟩ r))
      atTop (0 : Ω → ℝ) ∧
    TendstoInMeasure P
      (fun n ω ↦ (posteriorMeasure
        (restrictedSpectralPrior (implicitSpectralPrior P_p φ_par δ τ K G) m M)
        (correctedWhittleProxy φ_par X) n ω).real
        (complBallParam m M ⟨φ₀, hφ₀_mem⟩ r))
      atTop (0 : Ω → ℝ) := by
  let _ : IsProbabilityMeasure P_p := hprior.isProb
  let Pi_C : Measure C(I, ℝ) := implicitSpectralPrior P_p φ_par δ τ K G
  let _ : IsProbabilityMeasure Pi_C := isProbabilityMeasure_implicitSpectralPrior hprior φ_par δ
  let pi0 : Measure (ParamSpace m M) := restrictedSpectralPrior Pi_C m M
  let φ₀_p : ParamSpace m M := ⟨φ₀, hφ₀_mem⟩
  have hball_pos_C : 0 < Pi_C
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ (∀ x : I, m ≤ φ x) ∧ dist φ φ₀ < r} :=
    proposition_3_2 hprior hpar hm hδ0 hδ1 hass hr
  have hΘ_pos : 0 < Pi_C
      {φ : C(I, ℝ) | elipNorm φ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ x} :=
    lt_of_lt_of_le hball_pos_C (measure_mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  let _ : IsProbabilityMeasure pi0 := isProbabilityMeasure_restrictedSpectralPrior hΘ_pos
  have hM_nn : 0 ≤ M := by
    by_contra hM_lt
    push Not at hM_lt
    have helip0 : elipNorm φ₀ = 0 :=
      by simpa [ENNReal.ofReal_of_nonpos hM_lt.le] using hφ₀_mem.1
    rw [elipNorm_def] at helip0
    have hφ₀_zero : φ₀ = 0 := nnNorm_eq_zero.mp (ENNReal.coe_eq_zero.mp (add_eq_zero.mp helip0).1)
    have h0 : φ₀ 0 = 0 := by simp [hφ₀_zero]
    linarith [hm, hass.1 0]
  have hM_pos : 0 < M := by
    have h0 : φ₀ 0 ≤ M := (le_abs_self _).trans
      ((ContinuousMap.norm_coe_le_norm φ₀ 0).trans
        ((norm_le_lipNorm φ₀).trans (lipNorm_le_of_elipNorm_le hM_nn hφ₀_mem.1)))
    linarith [hm, hass.1 0]
  have hφ₀_low : ∀ x : I, m ≤ φ₀ x := hφ₀_mem.2
  have hφ₀_up : ∀ x : I, φ₀ x ≤ M := fun x ↦ paramSpace_le_M hM_pos.le φ₀_p x
  let h : ParamSpace m M → ℝ := fun φ ↦ limitRateH φ₀ φ.1
  let C₀ : ℝ := ((M / m + 1) * M) / ((m / M) * m ^ 2)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hh_cont : Continuous h :=
    (LipschitzWith.of_dist_le_mul (K := ⟨C₀, hC₀⟩) fun ξ ψ ↦ by
      rw [Real.dist_eq]; exact abs_limitRateH_sub_le hm hφ₀_low hφ₀_up ξ ψ).continuous
  let _ : CompactSpace (ParamSpace m M) := proposition_3_1 m M
  have hA_closed : IsClosed (complBallParam m M φ₀_p r) := by
    have heq : complBallParam m M φ₀_p r = {φ : ParamSpace m M | r ≤ dist φ φ₀_p} := by
      ext φ; simp
    rw [heq]
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hA_meas : MeasurableSet (complBallParam m M φ₀_p r) := hA_closed.measurableSet
  have hA_compact : IsCompact (complBallParam m M φ₀_p r) := hA_closed.isCompact
  have hass21 := assumptions21_correctedWhittle (pi0 := pi0) hX hpar hm
  have hass22 := assumptions22_correctedWhittle (pi0 := pi0) hX hpar hm hφ₀_low hφ₀_up
  have hass23 := assumptions23_correctedWhittle hX hpar hm hφ₀_low hφ₀_up
  have hess_univ : essInfOn pi0 Set.univ h = (h φ₀_p : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [essInfOn_def, Measure.restrict_univ, essInf_eq_sSup]
      refine sSup_le fun c hc ↦ ?_
      by_contra hnot
      push Not at hnot
      have hopen : IsOpen {φ : ParamSpace m M | (h φ : EReal) < c} :=
        isOpen_lt (continuous_coe_real_ereal.comp hh_cont) continuous_const
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.isOpen_iff.mp hopen φ₀_p hnot
      have hball_pos : 0 < pi0 (ballParam m M φ₀_p δ₁) :=
        restrictedSpectralPrior_ballParam_pos φ₀_p hδ₁_pos
          (proposition_3_2 hprior hpar hm hδ0 hδ1 hass hδ₁_pos)
      have hpos_le : 0 < pi0 {φ : ParamSpace m M | (h φ : EReal) < c} :=
        lt_of_lt_of_le hball_pos
          (measure_mono fun φ hφ ↦ hδ₁ (by simpa [Metric.mem_ball] using hφ))
      exact hpos_le.ne' hc
    · rw [essInfOn_def, essInf_eq_sSup]
      refine le_sSup ?_
      rw [Set.mem_ofPred_eq, Measure.restrict_univ]
      have hemp : {φ : ParamSpace m M | (h φ : EReal) < (h φ₀_p : EReal)} = ∅ := by
        ext φ
        simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff, Set.mem_empty_iff_false,
          iff_false, not_lt]
        rcases eq_or_ne φ φ₀_p with rfl | hne
        · exact le_rfl
        · exact (limitRateH_self_lt hm φ₀_p φ hne).le
      rw [hemp, measure_empty]
  by_cases hA_zero : pi0 (complBallParam m M φ₀_p r) = 0
  · refine ⟨?_,
      (tendstoInMeasure_posteriorProb_of_measure_zero P (correctedWhittleProxy φ_par X) hA_zero).2⟩
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr fun n ↦ ?_
    change 0 = P {ω | ε ≤ ‖posteriorProb pi0 (correctedWhittleProxy φ_par X) n ω
      (complBallParam m M φ₀_p r) - (0 : Ω → ℝ) ω‖}
    simp only [Pi.zero_apply, sub_zero,
      posteriorProb_eq_zero_of_measure_zero (correctedWhittleProxy φ_par X) hA_zero n,
      norm_zero, not_le.mpr hε, Set.ofPred_false, measure_empty]
  · have hA_pos : 0 < pi0 (complBallParam m M φ₀_p r) := pos_iff_ne_zero.mpr hA_zero
    have hA_ne : (complBallParam m M φ₀_p r).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, measure_empty] at hA_zero
      exact hA_zero rfl
    obtain ⟨φ_min, hφ_min_mem, hφ_min⟩ :=
      hA_compact.exists_isMinOn hA_ne hh_cont.continuousOn
    have hφ_min_ne : φ_min ≠ φ₀_p := by
      intro heq
      rw [heq, mem_complBallParam_iff, dist_self] at hφ_min_mem
      linarith
    have hstrict_min : h φ₀_p < h φ_min := limitRateH_self_lt hm φ₀_p φ_min hφ_min_ne
    have hess_A : (h φ_min : EReal) ≤ essInfOn pi0 (complBallParam m M φ₀_p r) h := by
      rw [essInfOn_def, essInf_eq_sSup]
      refine le_sSup ?_
      rw [Set.mem_ofPred_eq, Measure.restrict_apply' hA_meas]
      have hemp :
          {φ : ParamSpace m M | (h φ : EReal) < (h φ_min : EReal)} ∩
            complBallParam m M φ₀_p r = ∅ := by
        ext φ
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, EReal.coe_lt_coe_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hlt hmem
        exact not_lt_of_ge (hφ_min hmem) hlt
      rw [hemp, measure_empty]
    have hgap : essInfOn pi0 Set.univ h < essInfOn pi0 (complBallParam m M φ₀_p r) h := by
      rw [hess_univ]
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hstrict_min) hess_A
    exact thm_2_1 (fun k ↦ hX.stationary.1 (k : ℤ)) hass21 hass22 hass23 hA_meas hA_pos hgap

/-- **Main Posterior Consistency Theorem (`Theorem 3.1`)**:
Under `TimeSeriesAssumptions X P φ₀`, `WorkingModelAssumptions φ_par`, a Bernstein--Dirichlet
process prior `(τ, K, G)`, and `Assumption31 φ₀ φ_par δ m M`, the pseudo-posterior probability
`Π_n(B^c(φ₀, r))` converges to `0` in `P`-probability as `n → ∞` for every `r > 0`. -/
theorem thm_3_1_posteriorProb {Ω Ω_p : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_p]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {δ m M : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hass : Assumption31 φ₀ φ_par δ m M)
    (hφ₀_mem : elipNorm φ₀ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ₀ x)
    {r : ℝ} (hr : 0 < r) :
    TendstoInMeasure P
      (fun n ω ↦ posteriorProb
        (restrictedSpectralPrior (implicitSpectralPrior P_p φ_par δ τ K G) m M)
        (correctedWhittleProxy φ_par X) n ω
        (complBallParam m M ⟨φ₀, hφ₀_mem⟩ r))
      atTop (0 : Ω → ℝ) :=
  (thm_3_1_both hprior hX hpar hm hδ0 hδ1 hass hφ₀_mem hr).1

/-- Measure-valued version of `thm_3_1_posteriorProb`:
`(Π_n(B^c(φ₀, r))).real → 0` in `P`-probability as `n → ∞` (`Theorem 3.1`). -/
theorem thm_3_1_posteriorMeasure {Ω Ω_p : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_p]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P_p : Measure Ω_p} {α_base : Measure I}
    {τ : Ω_p → ℝ} {K : Ω_p → ℕ} {G : Ω_p → Measure I}
    (hprior : BernsteinDirichletPrior P_p α_base τ K G)
    {X : ℤ → Ω → ℝ} {φ₀ φ_par : C(I, ℝ)}
    (hX : TimeSeriesAssumptions X P φ₀) (hpar : WorkingModelAssumptions φ_par)
    {δ m M : ℝ} (hm : 0 < m) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hass : Assumption31 φ₀ φ_par δ m M)
    (hφ₀_mem : elipNorm φ₀ ≤ ENNReal.ofReal M ∧ ∀ x : I, m ≤ φ₀ x)
    {r : ℝ} (hr : 0 < r) :
    TendstoInMeasure P
      (fun n ω ↦ (posteriorMeasure
        (restrictedSpectralPrior (implicitSpectralPrior P_p φ_par δ τ K G) m M)
        (correctedWhittleProxy φ_par X) n ω).real
        (complBallParam m M ⟨φ₀, hφ₀_mem⟩ r))
      atTop (0 : Ω → ℝ) :=
  (thm_3_1_both hprior hX hpar hm hδ0 hδ1 hass hφ₀_mem hr).2

end MainTheorem

/-! ### Section 4: Strong Mixing Implies Regularity and Concrete Spectral Densities -/

section Examples

/-- Past `σ`-algebra `ℱ₀ = σ(X_k, k ≤ 0)` (`Section 4.2`). -/
@[instance_reducible]
def pastSigmaNonpos {Ω Ξ : Type*} [MeasurableSpace Ξ] (X : ℤ → Ω → Ξ) : MeasurableSpace Ω :=
  ⨆ k ≤ (0 : ℤ), MeasurableSpace.comap (X k) inferInstance

/-- Future `σ`-algebra `ℱ^n = σ(X_k, k ≥ n)` (`Section 4.2`). -/
@[instance_reducible]
def futureSigmaGe {Ω Ξ : Type*} [MeasurableSpace Ξ] (X : ℤ → Ω → Ξ) (n : ℕ) :
    MeasurableSpace Ω :=
  ⨆ k ≥ (n : ℤ), MeasurableSpace.comap (X k) inferInstance

/-- Rosenblatt strong mixing coefficient `α(𝒜, ℬ) = sup {|P(A ∩ B) - P(A) P(B)|}`
(`Section 4.2`). -/
noncomputable def alphaMixCoeff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝒜 ℬ : MeasurableSpace Ω) : ℝ :=
  sSup {r : ℝ | ∃ A B : Set Ω,
    MeasurableSet[𝒜] A ∧ MeasurableSet[ℬ] B ∧ r = |P.real (A ∩ B) - P.real A * P.real B|}

/-- A stationary time series is strong mixing if `α(ℱ₀, ℱ^n) → 0` as `n → ∞`
(`Section 4.2`). -/
def IsStrongMixing {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (X : ℤ → Ω → Ξ) (P : Measure Ω) : Prop :=
  Tendsto (fun n : ℕ ↦ alphaMixCoeff P (pastSigmaNonpos X) (futureSigmaGe X n)) atTop (𝓝 0)

@[instance_reducible]
private def processSigma {Ω Ξ : Type*} [MeasurableSpace Ξ] (X : ℤ → Ω → Ξ) :
    MeasurableSpace Ω :=
  ⨆ k : ℤ, MeasurableSpace.comap (X k) inferInstance

/-- Any stationary, zero-mean, square-integrable strong mixing process has a `P`-trivial past
tail `σ`-algebra and is therefore regular (`Section 4.2`, Bradley Theorem 2.14). -/
theorem isRegularProcess_of_isStrongMixing {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : ProbabilityTheory.IsTwoSidedStationary X P)
    (hX_L2 : MemLp (X 0) 2 P)
    (hmean : ∫ ω, X 0 ω ∂P = 0)
    (hmix : IsStrongMixing X P) :
    IsRegularProcess X P := by
  have hX_memLp : ∀ k : ℤ, MemLp (X k) 2 P := fun k ↦
    (ProbabilityTheory.identDistrib_of_isTwoSidedStationary hX k).symm.memLp_snd hX_L2
  refine isRegularProcess_of_trivial_pastTailSigma hX.1 hX_memLp hmean fun T hT ↦ ?_
  let path : Ω → (ℤ → ℝ) := fun ω k ↦ X k ω
  have hℱ_all_le : processSigma X ≤ mΩ := iSup_le fun k ↦ (hX.1 k).comap_le
  have hT_le_all : MeasurableSet[processSigma X] T := by
    have hT0 : MeasurableSet[ProbabilityTheory.pastSigmaInt X 0] T :=
      (ProbabilityTheory.pastTailSigma_le_pastSigmaInt X 0) T hT
    have h0 : ProbabilityTheory.pastSigmaInt X 0 ≤ processSigma X := by
      rw [ProbabilityTheory.pastSigmaInt_def]
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact iSup_le fun s ↦ le_iSup (fun j : ℤ ↦ MeasurableSpace.comap (X j) inferInstance) s.1
    exact h0 T hT0
  let futureSigmaGeInt : ℤ → MeasurableSpace Ω :=
    fun r ↦ ⨆ k ≥ r, MeasurableSpace.comap (X k) inferInstance
  let C_pi : Set (Set Ω) :=
    {B : Set Ω | ∃ m : ℕ, MeasurableSet[futureSigmaGeInt (-((m : ℕ) : ℤ))] B}
  have hC_pi : IsPiSystem C_pi := by
    rintro B₁ ⟨m₁, hB₁⟩ B₂ ⟨m₂, hB₂⟩ _
    let m : ℕ := max m₁ m₂
    have hle1 : futureSigmaGeInt (-((m₁ : ℕ) : ℤ)) ≤ futureSigmaGeInt (-((m : ℕ) : ℤ)) :=
      iSup₂_le fun k hk ↦ le_iSup₂ (f := fun j (_ : -((m : ℕ) : ℤ) ≤ j) ↦
        MeasurableSpace.comap (X j) inferInstance) k (by omega)
    have hle2 : futureSigmaGeInt (-((m₂ : ℕ) : ℤ)) ≤ futureSigmaGeInt (-((m : ℕ) : ℤ)) :=
      iSup₂_le fun k hk ↦ le_iSup₂ (f := fun j (_ : -((m : ℕ) : ℤ) ≤ j) ↦
        MeasurableSpace.comap (X j) inferInstance) k (by omega)
    exact ⟨m, (hle1 B₁ hB₁).inter (hle2 B₂ hB₂)⟩
  have hgen_eq : processSigma X = MeasurableSpace.generateFrom C_pi := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ ?_
      let m : ℕ := k.natAbs
      have hle_m : MeasurableSpace.comap (X k) inferInstance ≤
          futureSigmaGeInt (-((m : ℕ) : ℤ)) :=
        le_iSup₂ (f := fun j (_ : -((m : ℕ) : ℤ) ≤ j) ↦
          MeasurableSpace.comap (X j) inferInstance) k (by omega)
      exact hle_m.trans fun B hB ↦ MeasurableSpace.measurableSet_generateFrom ⟨m, hB⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro B ⟨m, hB⟩
      have hle_all : futureSigmaGeInt (-((m : ℕ) : ℤ)) ≤ processSigma X :=
        iSup₂_le fun k _ ↦ le_iSup (fun j : ℤ ↦ MeasurableSpace.comap (X j) inferInstance) k
      exact hle_all B hB
  have hT_indep_C : ∀ B ∈ C_pi, P.real (T ∩ B) = P.real T * P.real B := by
    rintro B ⟨m, hB⟩
    have hle_n : ∀ n : ℕ, |P.real (T ∩ B) - P.real T * P.real B| ≤
        alphaMixCoeff P (pastSigmaNonpos X) (futureSigmaGe X n) := by
      intro n
      let d : ℤ := ((n + m : ℕ) : ℤ)
      let shiftD : (ℤ → ℝ) → (ℤ → ℝ) := fun f k ↦ f (k + d)
      have hT_d : MeasurableSet[ProbabilityTheory.pastSigmaInt X (-d)] T :=
        (ProbabilityTheory.pastTailSigma_le_pastSigmaInt X (-d)) T hT
      have hpast_eq : ProbabilityTheory.pastSigmaInt X (-d) =
          MeasurableSpace.comap path
            (⨆ k ≤ -d, MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f k) inferInstance) := by
        rw [ProbabilityTheory.pastSigmaInt_def]
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
          iSup_subtype]
        rfl
      have hfut_eq : futureSigmaGeInt (-((m : ℕ) : ℤ)) =
          MeasurableSpace.comap path
            (⨆ k ≥ -((m : ℕ) : ℤ), MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f k) inferInstance) := by
        simp only [futureSigmaGeInt, path, MeasurableSpace.comap_iSup,
          MeasurableSpace.comap_comp]
        rfl
      rw [hpast_eq] at hT_d
      rw [hfut_eq] at hB
      obtain ⟨E_T, hE_T, rfl⟩ := hT_d
      obtain ⟨E_B, hE_B, rfl⟩ := hB
      let T' : Set Ω := path ⁻¹' (shiftD ⁻¹' E_T)
      let B' : Set Ω := path ⁻¹' (shiftD ⁻¹' E_B)
      have hT'_meas : MeasurableSet[pastSigmaNonpos X] T' := by
        have hp0_eq : pastSigmaNonpos X =
            MeasurableSpace.comap path
              (⨆ k ≤ (0 : ℤ), MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f k) inferInstance) := by
          simp only [pastSigmaNonpos, path, MeasurableSpace.comap_iSup,
            MeasurableSpace.comap_comp]
          rfl
        rw [hp0_eq]
        refine ⟨shiftD ⁻¹' E_T, ?_, rfl⟩
        have hshift_past : Measurable[⨆ j ≤ (0 : ℤ),
            MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f j) inferInstance,
            ⨆ k ≤ -d, MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f k) inferInstance] shiftD := by
          rw [measurable_iff_comap_le]
          simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          refine iSup₂_le fun k hk ↦ ?_
          exact le_iSup₂ (f := fun j (_ : j ≤ (0 : ℤ)) ↦
            MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f j) inferInstance) (k + d) (by omega)
        exact hshift_past hE_T
      have hB'_meas : MeasurableSet[futureSigmaGe X n] B' := by
        have hfn_eq : futureSigmaGe X n =
            MeasurableSpace.comap path
              (⨆ k ≥ (n : ℤ), MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f k) inferInstance) := by
          simp only [futureSigmaGe, path, MeasurableSpace.comap_iSup,
            MeasurableSpace.comap_comp]
          rfl
        rw [hfn_eq]
        refine ⟨shiftD ⁻¹' E_B, ?_, rfl⟩
        have hshift_fut : Measurable[⨆ j ≥ (n : ℤ),
            MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f j) inferInstance,
            ⨆ k ≥ -((m : ℕ) : ℤ), MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f k) inferInstance]
            shiftD := by
          rw [measurable_iff_comap_le]
          simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          refine iSup₂_le fun k hk ↦ ?_
          exact le_iSup₂ (f := fun j (_ : (n : ℤ) ≤ j) ↦
            MeasurableSpace.comap (fun f : ℤ → ℝ ↦ f j) inferInstance) (k + d) (by omega)
        exact hshift_fut hE_B
      have hE_T_amb : MeasurableSet E_T :=
        (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le) _ hE_T
      have hE_B_amb : MeasurableSet E_B :=
        (iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le) _ hE_B
      have hstat : P.real T' = P.real (path ⁻¹' E_T) ∧
          P.real B' = P.real (path ⁻¹' E_B) ∧
          P.real (T' ∩ B') = P.real (path ⁻¹' E_T ∩ path ⁻¹' E_B) := by
        have hmap_eq : P.map (shiftD ∘ path) = P.map path := hX.2 d
        have hcomp_meas : Measurable (shiftD ∘ path) :=
          Measurable.of_eval fun k ↦ hX.1 (k + d)
        have h1 : P.real T' = P.real (path ⁻¹' E_T) := by
          simp only [measureReal_def, T']
          have hpre : (shiftD ∘ path) ⁻¹' E_T = path ⁻¹' (shiftD ⁻¹' E_T) := rfl
          rw [← hpre, ← Measure.map_apply hcomp_meas hE_T_amb, hmap_eq,
            Measure.map_apply hX.measurable_path hE_T_amb]
        have h2 : P.real B' = P.real (path ⁻¹' E_B) := by
          simp only [measureReal_def, B']
          have hpre : (shiftD ∘ path) ⁻¹' E_B = path ⁻¹' (shiftD ⁻¹' E_B) := rfl
          rw [← hpre, ← Measure.map_apply hcomp_meas hE_B_amb, hmap_eq,
            Measure.map_apply hX.measurable_path hE_B_amb]
        have h3 : P.real (T' ∩ B') = P.real (path ⁻¹' E_T ∩ path ⁻¹' E_B) := by
          simp only [measureReal_def, T', B']
          have hpre : (shiftD ∘ path) ⁻¹' (E_T ∩ E_B) =
              path ⁻¹' (shiftD ⁻¹' E_T) ∩ path ⁻¹' (shiftD ⁻¹' E_B) := rfl
          rw [← hpre, ← Measure.map_apply hcomp_meas (hE_T_amb.inter hE_B_amb), hmap_eq,
            Measure.map_apply hX.measurable_path (hE_T_amb.inter hE_B_amb), Set.preimage_inter]
        exact ⟨h1, h2, h3⟩
      rw [← hstat.1, ← hstat.2.1, ← hstat.2.2]
      refine le_csSup ⟨1, ?_⟩ ⟨T', B', hT'_meas, hB'_meas, rfl⟩
      rintro _ ⟨A', B'', _, _, rfl⟩
      have hle1 : ∀ S : Set Ω, P.real S ≤ 1 := fun S ↦
        (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ
      have hmul_le1 : P.real A' * P.real B'' ≤ 1 := by
        calc P.real A' * P.real B''
            ≤ 1 * P.real B'' := mul_le_mul_of_nonneg_right (hle1 A') measureReal_nonneg
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hle1 B'') zero_le_one
          _ = 1 := mul_one 1
      rw [abs_sub_le_iff]
      exact ⟨by linarith [hle1 (A' ∩ B''),
          (mul_nonneg measureReal_nonneg measureReal_nonneg : 0 ≤ P.real A' * P.real B'')],
        by linarith [(measureReal_nonneg : 0 ≤ P.real (A' ∩ B'')), hmul_le1]⟩
    have hzero : |P.real (T ∩ B) - P.real T * P.real B| = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hmix hle_n) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have hT_indep_all : ∀ B : Set Ω, MeasurableSet[processSigma X] B →
      P.real (T ∩ B) = P.real T * P.real B := by
    intro B hB
    induction B, hB using MeasurableSpace.induction_on_inter hgen_eq hC_pi with
    | empty => simp
    | basic B hB => exact hT_indep_C B hB
    | compl B hB_gen ih =>
        have hB_amb : MeasurableSet B := hℱ_all_le B (hgen_eq.symm ▸ hB_gen)
        have hT_amb : MeasurableSet T := hℱ_all_le T hT_le_all
        have hsplit : P.real (T ∩ B) + P.real (T ∩ Bᶜ) = P.real T := by
          have hunion : (T ∩ B) ∪ (T ∩ Bᶜ) = T := by ext ω; simp
          have hdisj : Disjoint (T ∩ B) (T ∩ Bᶜ) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
          rw [← measureReal_union hdisj (hT_amb.inter hB_amb.compl), hunion]
        have hcompl : P.real B + P.real Bᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hB_amb.compl, Set.union_compl_self,
            probReal_univ]
        calc P.real (T ∩ Bᶜ) = P.real T - P.real (T ∩ B) := by linarith
          _ = P.real T - P.real T * P.real B := by rw [ih]
          _ = P.real T * (1 - P.real B) := by ring
          _ = P.real T * P.real Bᶜ := by rw [← hcompl]; ring
    | iUnion f hf_disj hf_gen ih =>
        have hf_amb : ∀ i, MeasurableSet (f i) := fun i ↦
          hℱ_all_le (f i) (hgen_eq.symm ▸ hf_gen i)
        have hT_amb : MeasurableSet T := hℱ_all_le T hT_le_all
        have hdisj_T : Pairwise fun i j ↦ Disjoint (T ∩ f i) (T ∩ f j) := fun i j hij ↦
          (hf_disj hij).mono inter_subset_right inter_subset_right
        have h1 : P.real (T ∩ ⋃ i, f i) = ∑' i, P.real (T ∩ f i) := by
          rw [Set.inter_iUnion, measureReal_def,
            measure_iUnion hdisj_T fun i ↦ hT_amb.inter (hf_amb i),
            ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top P _]
          rfl
        have h2 : P.real (⋃ i, f i) = ∑' i, P.real (f i) := by
          rw [measureReal_def, measure_iUnion hf_disj hf_amb,
            ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top P _]
          rfl
        rw [h1, h2, ← tsum_mul_left]
        exact tsum_congr ih
  have hTT := hT_indep_all T hT_le_all
  rw [Set.inter_self] at hTT
  have h01 : P.real T = 0 ∨ P.real T = 1 := by
    have hfac : P.real T * (P.real T - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · left
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top P T)
  · right
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    exact h1

/-- Rescaled spectral density `φ_Cantor(x) = (2π)⁻¹ (5/36 + (1/12) cos(π x))` on `[0, 1]`
of the MA(1) process `X_n = ε_n + (1/3) ε_{n-1}` with centered standard Cantor innovations
(`Section 4.1`). -/
noncomputable def cantorMA1SpectralDensity : C(I, ℝ) where
  toFun x := (2 * Real.pi)⁻¹ * (5 / 36 + (1 / 12) * Real.cos (Real.pi * (x : ℝ)))
  continuous_toFun := continuous_const.mul
    (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))))

theorem cantorMA1SpectralDensity_lower (x : I) :
    (2 * Real.pi)⁻¹ * (1 / 18) ≤ cantorMA1SpectralDensity x := by
  dsimp only [cantorMA1SpectralDensity, ContinuousMap.coe_mk]
  have hcos : -1 ≤ Real.cos (Real.pi * (x : ℝ)) := Real.neg_one_le_cos _
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem isLip_cantorMA1SpectralDensity : IsLip cantorMA1SpectralDensity := by
  refine isLip_of_forall_abs_sub_le (C := (2 * Real.pi)⁻¹ * (1 / 12) * Real.pi) fun x y ↦ ?_
  dsimp only [cantorMA1SpectralDensity, ContinuousMap.coe_mk]
  have hdiff : (2 * Real.pi)⁻¹ * (5 / 36 + (1 / 12) * Real.cos (Real.pi * (x : ℝ))) -
      (2 * Real.pi)⁻¹ * (5 / 36 + (1 / 12) * Real.cos (Real.pi * (y : ℝ))) =
      (2 * Real.pi)⁻¹ * (1 / 12) *
        (Real.cos (Real.pi * (x : ℝ)) - Real.cos (Real.pi * (y : ℝ))) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹ * (1 / 12))]
  have hcos : |Real.cos (Real.pi * (x : ℝ)) - Real.cos (Real.pi * (y : ℝ))| ≤
      Real.pi * dist x y := by
    calc |Real.cos (Real.pi * (x : ℝ)) - Real.cos (Real.pi * (y : ℝ))|
        ≤ dist (Real.pi * (x : ℝ)) (Real.pi * (y : ℝ)) :=
          by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul _ _
      _ = Real.pi * dist x y := by
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos, Subtype.dist_eq,
            Real.dist_eq]
  calc (2 * Real.pi)⁻¹ * (1 / 12) *
          |Real.cos (Real.pi * (x : ℝ)) - Real.cos (Real.pi * (y : ℝ))|
      ≤ (2 * Real.pi)⁻¹ * (1 / 12) * (Real.pi * dist x y) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = (2 * Real.pi)⁻¹ * (1 / 12) * Real.pi * dist x y := by ring

/-- Piecewise-linear Lipschitz spectral density `φ(x) = π |x| + π / 2` on `[0, 1]`
(`Section 4.2`, `\label{eq:psd0}`). -/
noncomputable def piecewiseLinearSpectralDensity : C(I, ℝ) where
  toFun x := Real.pi * (x : ℝ) + Real.pi / 2
  continuous_toFun := (continuous_const.mul continuous_subtype_val).add continuous_const

theorem piecewiseLinearSpectralDensity_lower (x : I) :
    Real.pi / 2 ≤ piecewiseLinearSpectralDensity x := by
  dsimp only [piecewiseLinearSpectralDensity, ContinuousMap.coe_mk]
  have hx : 0 ≤ (x : ℝ) := x.2.1
  linarith [mul_nonneg Real.pi_pos.le hx]

theorem isLip_piecewiseLinearSpectralDensity : IsLip piecewiseLinearSpectralDensity := by
  refine isLip_of_forall_abs_sub_le (C := Real.pi) fun x y ↦ ?_
  dsimp only [piecewiseLinearSpectralDensity, ContinuousMap.coe_mk]
  have hdiff : (Real.pi * (x : ℝ) + Real.pi / 2) - (Real.pi * (y : ℝ) + Real.pi / 2) =
      Real.pi * ((x : ℝ) - (y : ℝ)) := by ring
  rw [hdiff, abs_mul, abs_of_pos Real.pi_pos, Subtype.dist_eq, Real.dist_eq]

/-- Exact cosine Fourier coefficients of `piecewiseLinearSpectralDensity` (`Section 4.2`). -/
theorem cosineFourierCoeff_piecewiseLinearSpectralDensity_zero :
    Real.cosineFourierCoeff piecewiseLinearSpectralDensity 0 = Real.pi := by
  rw [Real.cosineFourierCoeff_eq_integral_of_eqOn _ (g := fun t ↦ Real.pi * t + Real.pi / 2)
    (fun t _ ↦ rfl)]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.pi * (s ^ 2 / 2) + (Real.pi / 2) * s)
        (Real.pi * t + Real.pi / 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * (s ^ 2 / 2))
        (Real.pi * (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2)) t :=
      ((hasDerivAt_pow 2 t).div_const 2).const_mul Real.pi
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.pi / 2) * s) ((Real.pi / 2) * 1) t :=
      (hasDerivAt_id t).const_mul (Real.pi / 2)
    convert h1.add h2 using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable 0 1)]
  ring

theorem cosineFourierCoeff_piecewiseLinearSpectralDensity_ne_zero {k : ℤ} (hk : k ≠ 0) :
    Real.cosineFourierCoeff piecewiseLinearSpectralDensity k =
      ((-1 : ℝ) ^ k - 1) / (Real.pi * (k : ℝ) ^ 2) := by
  rw [Real.cosineFourierCoeff_eq_integral_of_eqOn _ (g := fun t ↦ Real.pi * t + Real.pi / 2)
    (fun t _ ↦ rfl)]
  let c : ℝ := (k : ℝ) * Real.pi
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_pos.ne'
  let F : ℝ → ℝ := fun t ↦
    Real.pi * (t * Real.sin (c * t) / c + Real.cos (c * t) / c ^ 2) +
      (Real.pi / 2) * (Real.sin (c * t) / c)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.pi * t + Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * t)) t := by
    intro t _
    have hct : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (c * s)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t hct
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (c * s)) (-Real.sin (c * t) * c) t :=
      (Real.hasDerivAt_cos (c * t)).comp t hct
    have ht_sin : HasDerivAt (fun s : ℝ ↦ s * Real.sin (c * s))
        (1 * Real.sin (c * t) + t * (Real.cos (c * t) * c)) t :=
      (hasDerivAt_id t).mul hsin
    convert ((ht_sin.div_const c).add (hcos.div_const (c ^ 2)) |>.const_mul Real.pi).add
      ((hsin.div_const c).const_mul (Real.pi / 2)) using 1
    dsimp only [c]
    field_simp [hc]
    ring
  have hcont : Continuous (fun t : ℝ ↦ (Real.pi * t + Real.pi / 2) *
      Real.cos ((k : ℝ) * Real.pi * t)) :=
    ((continuous_const.mul continuous_id).add continuous_const).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  have hsin_k : Real.sin (c * 1) = 0 := by simp [c]
  have hcos_k : Real.cos (c * 1) = (-1 : ℝ) ^ k := by
    simpa [c] using Real.cos_int_mul_pi k
  dsimp only [F]
  rw [hsin_k, hcos_k]
  simp only [mul_zero, zero_div, add_zero, Real.cos_zero, Real.sin_zero]
  dsimp only [c]
  field_simp [hc, Real.pi_pos.ne']
  ring

theorem cosineFourierCoeff_piecewiseLinearSpectralDensity_even {m : ℤ} (hm : m ≠ 0) :
    Real.cosineFourierCoeff piecewiseLinearSpectralDensity (2 * m) = 0 := by
  rw [cosineFourierCoeff_piecewiseLinearSpectralDensity_ne_zero (mul_ne_zero (by norm_num) hm),
    zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, sub_self, zero_div]

theorem cosineFourierCoeff_piecewiseLinearSpectralDensity_odd (m : ℤ) :
    Real.cosineFourierCoeff piecewiseLinearSpectralDensity (2 * m + 1) =
      -2 / (Real.pi * ((2 * m + 1 : ℤ) : ℝ) ^ 2) := by
  have hk : (2 * m + 1 : ℤ) ≠ 0 := by omega
  rw [cosineFourierCoeff_piecewiseLinearSpectralDensity_ne_zero hk,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
  ring

/-- Autocovariance sequence `γ₀(h) = 2π c_h(φ₀)` of `piecewiseLinearSpectralDensity`
(`Section 4.2`): `γ₀(0) = 2π²`, `γ₀(2m) = 0` (`m ≠ 0`), and `γ₀(2m+1) = -4 / (2m+1)²`. -/
noncomputable def piecewiseLinearAutocov (h : ℤ) : ℝ :=
  2 * Real.pi * Real.cosineFourierCoeff piecewiseLinearSpectralDensity h

theorem piecewiseLinearAutocov_zero : piecewiseLinearAutocov 0 = 2 * Real.pi ^ 2 := by
  rw [piecewiseLinearAutocov, cosineFourierCoeff_piecewiseLinearSpectralDensity_zero]
  ring

theorem piecewiseLinearAutocov_even {m : ℤ} (hm : m ≠ 0) :
    piecewiseLinearAutocov (2 * m) = 0 := by
  rw [piecewiseLinearAutocov, cosineFourierCoeff_piecewiseLinearSpectralDensity_even hm, mul_zero]

theorem piecewiseLinearAutocov_odd (m : ℤ) :
    piecewiseLinearAutocov (2 * m + 1) = -4 / ((2 * m + 1 : ℤ) : ℝ) ^ 2 := by
  rw [piecewiseLinearAutocov, cosineFourierCoeff_piecewiseLinearSpectralDensity_odd]
  field_simp [Real.pi_pos.ne']
  ring

/-- Exact cosine Fourier series representation of `piecewiseLinearSpectralDensity` on `[0, 1]`
(`Section 4.2`). -/
theorem hasSum_piecewiseLinearSpectralDensity_cosine (x : I) :
    HasSum (fun n : ℕ ↦ (1 / (2 * Real.pi)) *
      (-8 * Real.cos (((2 * n + 1 : ℕ) : ℝ) * Real.pi * (x : ℝ)) /
        (((2 * n + 1 : ℕ) : ℝ) ^ 2)))
      (piecewiseLinearSpectralDensity x - Real.pi) := by
  obtain ⟨K, hK⟩ :=
    (isLip_iff_exists_lipschitzWith piecewiseLinearSpectralDensity).mp
      isLip_piecewiseLinearSpectralDensity
  have hfull := Real.hasSum_cosineFourierCoeff hK x.2
  have hzero : Real.cosineFourierCoeff piecewiseLinearSpectralDensity 0 *
      Real.cos ((0 : ℤ) * Real.pi * (x : ℝ)) = Real.pi := by
    rw [cosineFourierCoeff_piecewiseLinearSpectralDensity_zero]; simp
  let g : ℕ → ℝ := fun n ↦
    Real.cosineFourierCoeff piecewiseLinearSpectralDensity (n : ℤ) *
      Real.cos ((n : ℝ) * Real.pi * (x : ℝ)) +
    Real.cosineFourierCoeff piecewiseLinearSpectralDensity (-(n : ℤ)) *
      Real.cos ((-(n : ℤ) : ℝ) * Real.pi * (x : ℝ))
  have hg0 : g 0 = 2 * Real.pi := by
    simp only [g, Nat.cast_zero, Int.cast_zero, neg_zero, zero_mul, Real.cos_zero, mul_one]
    rw [cosineFourierCoeff_piecewiseLinearSpectralDensity_zero]
    ring
  have hg : HasSum g (piecewiseLinearSpectralDensity x + Real.pi) := by
    have h1 := hfull.nat_add_neg
    rw [hzero] at h1
    exact HasSum.congr_fun h1 fun n ↦ by simp [g]
  have hshift : HasSum (fun n : ℕ ↦ g (n + 1)) (piecewiseLinearSpectralDensity x - Real.pi) := by
    rw [hasSum_nat_add_iff 1, Finset.sum_range_one, hg0]
    convert hg using 1
    ring
  have hpair : ∀ n : ℕ,
      g (n + 1) =
      2 * Real.cosineFourierCoeff piecewiseLinearSpectralDensity ((n + 1 : ℕ) : ℤ) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x : ℝ)) := by
    intro n
    dsimp only [g]
    rw [Real.cosineFourierCoeff_neg]
    simp only [Int.cast_natCast, neg_mul, Real.cos_neg]
    ring
  let term : ℕ → ℝ := fun n ↦
    2 * Real.cosineFourierCoeff piecewiseLinearSpectralDensity ((n + 1 : ℕ) : ℤ) *
      Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x : ℝ))
  have hnat : HasSum term (piecewiseLinearSpectralDensity x - Real.pi) := by
    have hfun : (fun n : ℕ ↦ g (n + 1)) = term := funext hpair
    rwa [hfun] at hshift
  have hodd_zero : HasSum (fun m : ℕ ↦ term (2 * m + 1)) 0 := by
    refine HasSum.congr_fun hasSum_zero fun m ↦ ?_
    dsimp only [term]
    have heq : (((2 * m + 1) + 1 : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, cosineFourierCoeff_piecewiseLinearSpectralDensity_even (by omega)]
    simp
  have heven_summable : Summable (fun m : ℕ ↦ term (2 * m)) :=
    hnat.summable.comp_injective fun a b hab ↦ by omega
  have heven_sum_eq : ∑' m : ℕ, term (2 * m) = piecewiseLinearSpectralDensity x - Real.pi := by
    have h1 := (heven_summable.hasSum.even_add_odd hodd_zero).unique hnat
    linarith
  have heven : HasSum (fun m : ℕ ↦ term (2 * m)) (piecewiseLinearSpectralDensity x - Real.pi) :=
    heven_sum_eq ▸ heven_summable.hasSum
  refine HasSum.congr_fun heven fun m ↦ ?_
  dsimp only [term]
  have heq : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  rw [heq, cosineFourierCoeff_piecewiseLinearSpectralDensity_odd]
  push_cast
  field_simp [Real.pi_pos.ne']
  ring

/-- For every `α > 1`, `∑_{h ∈ ℤ} |h|^α |γ₀(h)| = ∞` for the piecewise-linear spectral
density (`Section 4.2`). -/
theorem not_summable_rpow_mul_piecewiseLinearAutocov {α : ℝ} (hα : 1 < α) :
    ¬ Summable fun h : ℤ ↦ |(h : ℝ)| ^ α * |piecewiseLinearAutocov h| := by
  intro hsum
  have hnat : Summable fun m : ℕ ↦
      |(((2 * m + 1 : ℕ) : ℤ) : ℝ)| ^ α * |piecewiseLinearAutocov ((2 * m + 1 : ℕ) : ℤ)| :=
    hsum.comp_injective fun a b hab ↦ by omega
  have hrew : (fun m : ℕ ↦
      |(((2 * m + 1 : ℕ) : ℤ) : ℝ)| ^ α * |piecewiseLinearAutocov ((2 * m + 1 : ℕ) : ℤ)|) =
      fun m : ℕ ↦ 4 * (((2 * m + 1 : ℕ) : ℝ) ^ (α - 2)) := by
    funext m
    have heq : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [heq, piecewiseLinearAutocov_odd]
    push_cast
    rw [abs_of_pos hpos, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (sq_pos_of_pos hpos)]
    have hrpow : ((2 * (m : ℝ) + 1) ^ α) * (4 / (2 * (m : ℝ) + 1) ^ 2) =
        4 * ((2 * (m : ℝ) + 1) ^ (α - 2)) := by
      rw [Real.rpow_sub hpos, Real.rpow_two]
      ring
    exact hrpow
  rw [hrew] at hnat
  have hnat' : Summable fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ (α - 2) := by
    simpa using hnat.mul_left (1 / 4 : ℝ)
  rcases le_or_gt 2 α with hα2 | hα2
  · have hge1 : ∀ m : ℕ, (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (α - 2) := fun m ↦
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)) (sub_nonneg.mpr hα2)
    have hlim := hnat'.tendsto_atTop_zero
    have hle0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hge1
    linarith
  · have hnot_p : ¬ Summable (fun m : ℕ ↦ ((m : ℝ) ^ (-(2 - α)))) := by
      have hp : ¬ Summable (fun m : ℕ ↦ ((m : ℝ) ^ (2 - α))⁻¹) := by
        rw [Real.summable_nat_rpow_inv]
        linarith
      simpa only [Real.rpow_neg (Nat.cast_nonneg _)] using hp
    apply hnot_p
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun m ↦ ?_)
      (hnat'.mul_left (3 ^ (2 - α)))
    rcases eq_zero_or_pos m with rfl | hm_pos
    · simp only [CharP.cast_eq_zero, mul_zero, zero_add, Nat.cast_one, Real.one_rpow, mul_one]
      have h0 : (0 : ℝ) ^ (-(2 - α)) = 0 := Real.zero_rpow (by linarith)
      rw [h0]
      positivity
    · have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hle3 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
        push_cast; linarith [(show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos)]
      have hpow : (3 * (m : ℝ)) ^ (α - 2) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (α - 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle3 (by linarith)
      calc (m : ℝ) ^ (-(2 - α))
          = 3 ^ (2 - α) * ((3 * (m : ℝ)) ^ (α - 2)) := by
            rw [Real.mul_rpow (by norm_num) hm_posR.le, ← mul_assoc,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
            have hexp : (2 - α) + (α - 2) = 0 := by ring
            have hexp2 : α - 2 = -(2 - α) := by ring
            rw [hexp, Real.rpow_zero, one_mul, hexp2]
        _ ≤ 3 ^ (2 - α) * (((2 * m + 1 : ℕ) : ℝ) ^ (α - 2)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)

end Examples

end Papers.arxiv_2103_01357
