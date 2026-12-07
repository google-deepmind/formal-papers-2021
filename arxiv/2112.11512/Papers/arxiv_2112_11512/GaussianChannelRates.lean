module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2112_11512.GaussianChannelMoments

/-!
# End-to-End Finite-$N$ Gaussian Channel Rate Bounds, High-SNR Limits & Joint Witness

Zero-callback end-to-end formalization under standard Lean axioms of Proposition 2, Remarks 1–3,
Corollaries 2–3, Section III-B high-SNR limits and finite-SNR bounds, Proposition 7, Remarks 9–10,
Corollary 2 strict-inequality counterexamples, and the Section VI joint simulation witness of Wang,
Badiu, Chen, and Coon (`arXiv:2112.11512v2`) on `twoUserLaw`, `uncorrTwoUserLaw`, `fourUserLaw`,
and `twoUserProcessLaw`.

## Main declarations

* `prop2_twoUserLaw_rateT_le_upperBound`, `prop2_uncorrTwoUserLaw_rateT_le_upperBound`,
  `prop2_twoUserProcessLaw_rateT_le_upperBound`, `prop2_twoUserLaw_rateT_le_upperBound_vonMises`,
  `prop2_twoUserLaw_rateT_le_upperBound_quantization`: Proposition 2 on concrete Gaussian laws.
* `remark1_twoUserLaw_rateT_perfectPhase`, `remark2_twoUserLaw_rateT_uniformPhase`,
  `cor2_twoUserLaw_gainT_bounds`, `cor2_twoUserLaw_gainT_lt`,
  `errata_cor2_twoUserLaw_gainT_eq_of_N_eq_one`, `errata_cor2_twoUserLaw_gainT_eq_of_uniformPhase`,
  `remark3_twoUserLaw_rateTUpperBound_gt_uniformPhase`, `cor3_twoUserLaw_omaRateT_le_upperBound`,
  `cor3_twoUserLaw_omaRateR_le_upperBound`: Remarks 1–3 and Corollaries 2–3.
* `twoUserLaw_tendsto_rateR_snr_atTop`, `twoUserLaw_rateR_le_rateRUpperBound`,
  `prop7_fourUserLaw_rateTPrime_le_upperBound`, `prop7_fourUserLaw_rateRPrime_le_upperBound`,
  `remark9_fourUserLaw_tendsto_rateTPrime_atTop`, `remark9_fourUserLaw_tendsto_rateRPrime_atTop`,
  `remark10_twoUserLaw_tendsto_rateT_atTop`: Section III-B and Section V concrete rate bounds and
  high-SNR limits.
* `section6_joint_nonvacuity_witness`: joint Section VI parameter and finite-$N$ rate witness.

## Source correspondence

* `irs.tex`: Sections III, V, VI-A/VI-E (`N_h = 10`, `N_v = 4`,
  `P = 1/10`).

## Formalization Notes

* Corollary 2 (`irs.tex:413`) prints a strict upper inequality `$< N + N(N-1)\epsilon_t^2$`, which
  fails with equality when $N = 1$ (`errata_cor2_twoUserLaw_gainT_eq_of_N_eq_one`) or $\epsilon_t
  = 0$ (`errata_cor2_twoUserLaw_gainT_eq_of_uniformPhase`). Under $N \ge 2$, $l, w, \lambda > 0$,
  and $\epsilon_t \ne 0$, strict inequality holds (`cor2_twoUserLaw_gainT_lt`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Complex Matrix Filter Set
open scoped Topology Real Matrix ComplexConjugate ComplexOrder

namespace Papers.arxiv_2112_11512
open TauCeti.Probability
open scoped Papers.arxiv_2112_11512

/-! ### Section 2: Concrete Finite-$N$ Upper Bounds & High-SNR Limits -/

/-- **Proposition 2 on `twoUserLaw`**: $R_t \le R_t^*$ under correlated fading. -/
theorem prop2_twoUserLaw_rateT_le_upperBound {N_h N : ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    rateT (twoUserLaw N_h l w l_0 lam ν_t ν_r N) gamma_0 q_t eta_t α twoUserGainT ≤
      rateTUpperBound gamma_0 q_t eta_t α ε_t
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_t.toIsProbabilityMeasure
  have hnn : ∀ᵐ ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N, 0 ≤ twoUserGainT ω :=
    .of_forall twoUserGainT_nonneg
  have hint := (integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam ν_t ν_r N).2.1
  exact prop2_rateT_le_upperBound _ hg0 heta _ _ hnn hint
    (integrable_logb_postSNR_T hg0 heta hint hnn) (integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N)

/-- **Proposition 2 on `uncorrTwoUserLaw`**: $R_{t,u} \le R_{t,u}^*$ under uncorrelated fading. -/
theorem prop2_uncorrTwoUserLaw_rateT_le_upperBound {N : ℕ}
    {gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    rateT (uncorrTwoUserLaw ν_t ν_r N) gamma_0 q_t eta_t α twoUserGainT ≤
      rateTUpperBound gamma_0 q_t eta_t α ε_t (uncorrEnvelopeCorrMatrix N) := by
  have := hν_t.toIsProbabilityMeasure
  rw [uncorrTwoUserLaw_eq_twoUserLaw, uncorrEnvelopeCorrMatrix_def,
    ← spatialCorrMatrix_linear_halfWavelength_eq_one 1 0 zero_lt_one N]
  exact prop2_twoUserLaw_rateT_le_upperBound hg0 heta hν_t

/-- **Proposition 2 on `twoUserProcessLaw`**: $R_t(N) \le R_t^*(N)$ on the infinite-horizon
process space. -/
theorem prop2_twoUserProcessLaw_rateT_le_upperBound {N_h : ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] (N : ℕ) :
    rateT (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r) gamma_0 q_t eta_t α (processGainT N) ≤
      rateTUpperBound gamma_0 q_t eta_t α ε_t
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_t.toIsProbabilityMeasure
  rw [process_rateT_eq (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N)]
  exact prop2_twoUserLaw_rateT_le_upperBound hg0 heta hν_t

/-- **Proposition 2 (von Mises) on `twoUserLaw`**: explicit upper bound at
$\epsilon_t = I_1(\kappa_t) / I_0(\kappa_t)$. -/
theorem prop2_twoUserLaw_rateT_le_upperBound_vonMises {N_h N : ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    (κ_t : ℝ) (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    rateT (twoUserLaw N_h l w l_0 lam (vonMisesSinglePhaseMeasure κ_t) ν_r N)
        gamma_0 q_t eta_t α twoUserGainT ≤
      rateTUpperBound gamma_0 q_t eta_t α (Real.besselI 1 κ_t / Real.besselI 0 κ_t)
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) :=
  (prop2_twoUserLaw_rateT_le_upperBound hg0 heta (isSymmetricPhaseMeasure_vonMises κ_t)).trans_eq
    (by rw [vonMisesPhaseFactor_def])

/-- **Proposition 2 ($b$-bit quantization) on `twoUserLaw`**: explicit upper bound at
$\epsilon_t = 2^b \sin(\pi / 2^b) / \pi$. -/
theorem prop2_twoUserLaw_rateT_le_upperBound_quantization {N_h N : ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    (b : ℝ) (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    rateT (twoUserLaw N_h l w l_0 lam (quantizationSinglePhaseMeasure b) ν_r N)
        gamma_0 q_t eta_t α twoUserGainT ≤
      rateTUpperBound gamma_0 q_t eta_t α ((2 : ℝ) ^ b * Real.sin (Real.pi / (2 : ℝ) ^ b) / Real.pi)
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) :=
  (prop2_twoUserLaw_rateT_le_upperBound hg0 heta
    (isSymmetricPhaseMeasure_quantization b)).trans_eq (by rw [quantizationPhaseFactor_def])

/-- **Remark 1 on `twoUserLaw`**: under perfect phase adjustment `perfectSinglePhaseMeasure`,
$R_t \le \log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2 \mathrm{tr}(\bar{\mathbf{R}}\bar{\mathbf{R}}))$.
-/
theorem remark1_twoUserLaw_rateT_perfectPhase {N_h N : ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    let R_bar := envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)
    rateT (twoUserLaw N_h l w l_0 lam perfectSinglePhaseMeasure ν_r N)
        gamma_0 q_t eta_t α twoUserGainT ≤
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * (R_bar * R_bar).trace) :=
  (prop2_twoUserLaw_rateT_le_upperBound hg0 heta isSymmetricPhaseMeasure_perfect).trans_eq
    (remark1_rateTUpperBound_perfectPhase gamma_0 q_t eta_t α _)

/-- **Remark 2 on `twoUserLaw`**: under uniform random phase errors `uniformSinglePhaseMeasure`,
$R_t \le \log_2(1 + \gamma_0 q_t^2 \eta_t \alpha^2 N)$. -/
theorem remark2_twoUserLaw_rateT_uniformPhase {N_h N : ℕ}
    {l w l_0 lam gamma_0 q_t eta_t α : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    rateT (twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N)
        gamma_0 q_t eta_t α twoUserGainT ≤
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 * (N : ℝ)) :=
  (prop2_twoUserLaw_rateT_le_upperBound hg0 heta isSymmetricPhaseMeasure_uniform).trans_eq
    (remark2_rateTUpperBound_uniformPhase gamma_0 q_t eta_t α _)

/-- **Corollary 2 on `twoUserLaw`**:
$N + \frac{\pi^2 N(N - 1)}{16} \epsilon_t^2 \le \mathbb{E}[H_t] \le N + N(N - 1)\epsilon_t^2$. -/
theorem cor2_twoUserLaw_gainT_bounds (N_h : ℕ) (l w l_0 lam : ℝ) {ν_t ν_r : Measure ℝ}
    {ε_t : ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] (N : ℕ) :
    (N : ℝ) + Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2 ≤
      ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N ∧
    ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N ≤
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ε_t ^ 2 := by
  rw [integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N]
  exact cor2_expectedCompositeGain_bounds (isSymm_spatialCorrMatrix N_h l w l_0 lam N)
    (abs_spatialCorrMatrix_le_one N_h l w l_0 lam N) ε_t

/-- **Corollary 2 strict upper bound on `twoUserLaw`**: for $N \ge 2$, $l, w, \lambda > 0$,
and $\epsilon_t \ne 0$, $\mathbb{E}[H_t] < N + N(N - 1)\epsilon_t^2$. -/
theorem cor2_twoUserLaw_gainT_lt {N_h N : ℕ} (hN : 2 ≤ N) {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) {ν_t ν_r : Measure ℝ} {ε_t : ℝ} (hε : ε_t ≠ 0)
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N <
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * ε_t ^ 2 := by
  rw [integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N]
  exact cor2_expectedCompositeGain_lt hN (isSymm_spatialCorrMatrix N_h l w l_0 lam N)
    (fun _ _ hmn ↦ abs_spatialCorrMatrix_lt_one_of_ne l_0 hl hw hlam hmn) hε


/-- Counterexample to the strict upper inequality `$< N + N(N - 1)\epsilon_t^2$` in Corollary 2
(`irs.tex:413`) at $N = 1$: both sides equal $1$, so strict inequality fails. -/
theorem errata_cor2_twoUserLaw_gainT_eq_of_N_eq_one (N_h : ℕ) (l w l_0 lam : ℝ)
    {ν_t ν_r : Measure ℝ} {ε_t : ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] :
    ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r 1 =
      (1 : ℝ) + (1 : ℝ) * ((1 : ℝ) - 1) * ε_t ^ 2 ∧
    ¬ (∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r 1 <
      (1 : ℝ) + (1 : ℝ) * ((1 : ℝ) - 1) * ε_t ^ 2) := by
  have h := integral_twoUserLaw_gainT N_h l w l_0 lam (ν_r := ν_r) hν_t 1
  rw [expectedCompositeGain_def, Matrix.trace_fin_one] at h
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    envelopeCorrMatrix_diag, mul_one] at h
  have heq : ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r 1 =
      (1 : ℝ) + (1 : ℝ) * ((1 : ℝ) - 1) * ε_t ^ 2 := by
    rw [h]; push_cast; ring
  exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩

/-- Counterexample to the strict upper inequality `$< N + N(N - 1)\epsilon_t^2$` in Corollary 2
(`irs.tex:413`) under uniform phase errors ($\epsilon_t = 0$): both sides equal $N$, so strict
inequality fails for every $N$. -/
theorem errata_cor2_twoUserLaw_gainT_eq_of_uniformPhase (N_h N : ℕ) (l w l_0 lam : ℝ)
    (ν_r : Measure ℝ) [IsProbabilityMeasure ν_r] :
    ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (0 : ℝ) ^ 2 ∧
    ¬ (∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N <
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (0 : ℝ) ^ 2) := by
  have h := integral_twoUserLaw_gainT N_h l w l_0 lam (ν_r := ν_r) isSymmetricPhaseMeasure_uniform N
  rw [expectedCompositeGain_def] at h
  have heq : ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * (0 : ℝ) ^ 2 := by
    rw [h]; ring
  exact ⟨heq, by rw [heq]; exact lt_irrefl _⟩

/-- **Remark 3 on `twoUserLaw`**: for $N \ge 2$ and $\epsilon_t \ne 0$, the quadratic $N(N - 1)$
array gain strictly separates $R_t^*$ from the uniform-phase bound. -/
theorem remark3_twoUserLaw_rateTUpperBound_gt_uniformPhase {N_h N : ℕ} (hN : 2 ≤ N)
    {l w l_0 lam gamma_0 q_t eta_t α ε_t : ℝ} (hg0 : 0 < gamma_0) (hqt : q_t ≠ 0)
    (heta : 0 < eta_t) (hα : α ≠ 0) (hε : ε_t ≠ 0) {ν_t ν_r : Measure ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 *
      ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam uniformSinglePhaseMeasure ν_r N) <
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 *
        ((N : ℝ) + Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2)) ∧
    Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 *
        ((N : ℝ) + Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) - 1) / 16 * ε_t ^ 2)) ≤
      Real.logb 2 (1 + gamma_0 * q_t ^ 2 * eta_t * α ^ 2 *
        ∫ ω, twoUserGainT ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N) := by
  rw [integral_twoUserLaw_gainT N_h l w l_0 lam isSymmetricPhaseMeasure_uniform N,
    integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N]
  simpa only [rateTUpperBound_def] using
    remark3_rateTUpperBound_gt_uniformPhase hN hg0 hqt heta hα hε
      (isSymm_spatialCorrMatrix N_h l w l_0 lam N) (abs_spatialCorrMatrix_le_one N_h l w l_0 lam N)

private theorem cor3_omaRate_of_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {gamma_0 eta_u ε_u : ℝ} (hg0 : 0 ≤ gamma_0)
    (heta : 0 ≤ eta_u) {R_bar : Matrix (Fin N) (Fin N) ℝ} {H : Ω → ℝ}
    (hH_nn : ∀ ω, 0 ≤ H ω) (hH_int : Integrable H μ)
    (hH_eq : ∫ ω, H ω ∂μ = expectedCompositeGain R_bar ε_u) :
    omaRate μ gamma_0 eta_u H ≤ omaRateUpperBound gamma_0 eta_u ε_u R_bar :=
  cor3_omaRate_le_upperBound _ hg0 heta _ _ (.of_forall hH_nn) hH_int
    (by
      simpa only [omaSNR_def] using
        integrable_logb_one_add (by positivity) hH_int (.of_forall hH_nn)) hH_eq

/-- **Corollary 3 (User $T$) on `twoUserLaw`**: $\tilde{R}_t \le \tilde{R}_t^*$. -/
theorem cor3_twoUserLaw_omaRateT_le_upperBound {N_h N : ℕ} {l w l_0 lam gamma_0 eta_t ε_t : ℝ}
    (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t) {ν_t ν_r : Measure ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) [IsProbabilityMeasure ν_r] :
    omaRate (twoUserLaw N_h l w l_0 lam ν_t ν_r N) gamma_0 eta_t twoUserGainT ≤
      omaRateUpperBound gamma_0 eta_t ε_t
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_t.toIsProbabilityMeasure; exact cor3_omaRate_of_law hg0 heta twoUserGainT_nonneg
    (integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam ν_t ν_r N).2.1
    (integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N)

/-- **Corollary 3 (User $R$) on `twoUserLaw`**: $\tilde{R}_r \le \tilde{R}_r^*$. -/
theorem cor3_twoUserLaw_omaRateR_le_upperBound {N_h N : ℕ} {l w l_0 lam gamma_0 eta_r ε_r : ℝ}
    (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_r) {ν_t ν_r : Measure ℝ}
    [IsProbabilityMeasure ν_t] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    omaRate (twoUserLaw N_h l w l_0 lam ν_t ν_r N) gamma_0 eta_r twoUserGainR ≤
      omaRateUpperBound gamma_0 eta_r ε_r
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_r.toIsProbabilityMeasure; exact cor3_omaRate_of_law hg0 heta twoUserGainR_nonneg
    (integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam ν_t ν_r N).2.2.2
    (integral_twoUserLaw_gainR N_h l w l_0 lam hν_r N)

/-- **Corollary 3 (User $T$) on `twoUserProcessLaw`**: $\tilde{R}_t(N) \le \tilde{R}_t^*(N)$. -/
theorem cor3_twoUserProcessLaw_omaRateT_le_upperBound {N_h : ℕ}
    {l w l_0 lam gamma_0 eta_t ε_t : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_t)
    {ν_t ν_r : Measure ℝ} (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    [IsProbabilityMeasure ν_r] (N : ℕ) :
    omaRate (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r) gamma_0 eta_t (processGainT N) ≤
      omaRateUpperBound gamma_0 eta_t ε_t
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_t.toIsProbabilityMeasure
  rw [process_omaRateT_eq (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N)]
  exact cor3_twoUserLaw_omaRateT_le_upperBound hg0 heta hν_t

/-- **Corollary 3 (User $R$) on `twoUserProcessLaw`**: $\tilde{R}_r(N) \le \tilde{R}_r^*(N)$. -/
theorem cor3_twoUserProcessLaw_omaRateR_le_upperBound {N_h : ℕ}
    {l w l_0 lam gamma_0 eta_r ε_r : ℝ} (hg0 : 0 ≤ gamma_0) (heta : 0 ≤ eta_r)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t]
    (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) (N : ℕ) :
    omaRate (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r) gamma_0 eta_r (processGainR N) ≤
      omaRateUpperBound gamma_0 eta_r ε_r
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_r.toIsProbabilityMeasure
  rw [process_omaRateR_eq (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N)]
  exact cor3_twoUserLaw_omaRateR_le_upperBound hg0 heta hν_r

/-- **Section III-B.1 high-SNR limit on `twoUserLaw`**:
$R_r(\gamma_0) \to \log_2(1 + q_r^2 / q_t^2)$ as $\gamma_0 = P / \sigma_0^2 \to \infty$. -/
theorem twoUserLaw_tendsto_rateR_snr_atTop {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ)
    {lam q_t q_r eta_t eta_r α β sigma_0_sq : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : 1 ≤ N) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    Tendsto (fun gamma_0 ↦ rateR (twoUserLaw N_h l w l_0 lam ν_t ν_r N) (gamma_0 * sigma_0_sq)
        q_t q_r eta_t eta_r α β sigma_0_sq twoUserGainT twoUserGainR)
      atTop (𝓝 (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) := by
  have hpos := ae_twoUserLaw_compositeGain_pos (N_h := N_h) l_0 hl hw hlam hN ν_t ν_r
  have hint := integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam ν_t ν_r N
  refine (tendsto_rateR_snr_atTop _ hqt het her hα hβ hint.2.1.aestronglyMeasurable
    hint.2.2.2.aestronglyMeasurable hpos).congr fun gamma_0 ↦ ?_
  simp only [rateR_def, postSINR_TtoR_eq_postSINR_TtoR_snr hσ.ne',
    postSINR_R_eq_postSINR_R_snr hσ.ne', transmitSNR_def, mul_div_cancel_right₀ _ hσ.ne']

/-- **Section III-B.1 high-SNR limit on `twoUserProcessLaw`**:
$R_r(N; \gamma_0) \to \log_2(1 + q_r^2 / q_t^2)$ as $\gamma_0 = P / \sigma_0^2 \to \infty$. -/
theorem twoUserProcessLaw_tendsto_rateR_snr_atTop {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ)
    {lam q_t q_r eta_t eta_r α β sigma_0_sq : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam)
    (hN : 1 ≤ N) (hqt : q_t ≠ 0) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    Tendsto (fun gamma_0 ↦ rateR (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r)
        (gamma_0 * sigma_0_sq) q_t q_r eta_t eta_r α β sigma_0_sq
        (processGainT N) (processGainR N))
      atTop (𝓝 (Real.logb 2 (1 + q_r ^ 2 / q_t ^ 2))) :=
  (twoUserLaw_tendsto_rateR_snr_atTop l_0 hl hw hlam hN hqt het her hα hβ hσ ν_t ν_r).congr
    fun _ ↦ (process_rateR_eq (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N) _ _ _ _ _ _ _ _).symm

/-- **Section III-B.2 finite-SNR upper bound on `twoUserLaw`**: $R_r \le R_r^*$ for $N \ge 1$. -/
theorem twoUserLaw_rateR_le_rateRUpperBound {N_h N : ℕ} (hN : 1 ≤ N)
    {l w l_0 lam P q_t q_r eta_t eta_r α β sigma_0_sq ε_t ε_r : ℝ}
    (hP : 0 < P) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) {ν_t ν_r : Measure ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    rateR (twoUserLaw N_h l w l_0 lam ν_t ν_r N) P q_t q_r eta_t eta_r α β sigma_0_sq
        twoUserGainT twoUserGainR ≤
      rateRUpperBound (transmitSNR P sigma_0_sq) q_t q_r eta_t eta_r α β ε_t ε_r
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_t.toIsProbabilityMeasure; have := hν_r.toIsProbabilityMeasure
  have hint := integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam ν_t ν_r N
  have hpos : ∀ ε, 0 < expectedCompositeGain
      (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε := fun ε ↦
    (by exact_mod_cast hN : (0 : ℝ) < N).trans_le
      (natCast_le_expectedCompositeGain_envelopeCorrMatrix
        (isSymm_spatialCorrMatrix N_h l w l_0 lam N) ε)
  have h1 : postSINR_TtoR P q_t q_r eta_t α sigma_0_sq =
      multiUserSINR_raw P eta_t α (q_r ^ 2) (q_t ^ 2) sigma_0_sq :=
    funext fun _ ↦ by simp only [postSINR_TtoR_def, multiUserSINR_raw_def]; ring_nf
  have h2 : postSINR_R P q_t q_r eta_r β sigma_0_sq =
      multiUserSINR_raw P eta_r β (q_r ^ 2) (q_t ^ 2) sigma_0_sq :=
    funext fun _ ↦ by simp only [postSINR_R_def, multiUserSINR_raw_def]; ring_nf
  have hT := integrable_sinr_pair hP.le het.le (sq_nonneg q_r) (sq_nonneg q_t) hσ hint.2.1
    twoUserGainT_nonneg (coeff_u := α)
  have hR := integrable_sinr_pair hP.le her.le (sq_nonneg q_r) (sq_nonneg q_t) hσ hint.2.2.2
    twoUserGainR_nonneg (coeff_u := β)
  exact rateR_le_rateRUpperBound _ (q_t := q_t) (q_r := q_r) hP het her hα hβ hσ
    (.of_forall twoUserGainT_nonneg) (.of_forall twoUserGainR_nonneg) hint.2.1 hint.2.2.2
    (integral_twoUserLaw_gainT N_h l w l_0 lam hν_t N)
    (integral_twoUserLaw_gainR N_h l w l_0 lam hν_r N) (hpos ε_t) (hpos ε_r)
    (h1 ▸ hT.1) (h2 ▸ hR.1) (h1 ▸ hT.2) (h2 ▸ hR.2)

/-- **Section III-B.2 finite-SNR upper bound on `uncorrTwoUserLaw`**:
$R_{r, u} \le R_{r, u}^*$ for $N \ge 1$. -/
theorem uncorrTwoUserLaw_rateR_le_rateRUpperBound {N : ℕ} (hN : 1 ≤ N)
    {P q_t q_r eta_t eta_r α β sigma_0_sq ε_t ε_r : ℝ}
    (hP : 0 < P) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) {ν_t ν_r : Measure ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t) (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    rateR (uncorrTwoUserLaw ν_t ν_r N) P q_t q_r eta_t eta_r α β sigma_0_sq
        twoUserGainT twoUserGainR ≤
      rateRUpperBound (transmitSNR P sigma_0_sq) q_t q_r eta_t eta_r α β ε_t ε_r
        (uncorrEnvelopeCorrMatrix N) := by
  have := hν_t.toIsProbabilityMeasure; have := hν_r.toIsProbabilityMeasure
  rw [uncorrTwoUserLaw_eq_twoUserLaw, uncorrEnvelopeCorrMatrix_def,
    ← spatialCorrMatrix_linear_halfWavelength_eq_one 1 0 zero_lt_one N]
  exact twoUserLaw_rateR_le_rateRUpperBound hN hP het her hα hβ hσ hν_t hν_r

/-- **Section III-B.2 finite-SNR upper bound on `twoUserProcessLaw`**:
$R_r(N) \le R_r^*(N)$ for $N \ge 1$. -/
theorem twoUserProcessLaw_rateR_le_rateRUpperBound {N_h : ℕ} {N : ℕ} (hN : 1 ≤ N)
    {l w l_0 lam P q_t q_r eta_t eta_r α β sigma_0_sq ε_t ε_r : ℝ}
    (hP : 0 < P) (het : 0 < eta_t) (her : 0 < eta_r) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hσ : 0 < sigma_0_sq) {ν_t ν_r : Measure ℝ}
    (hν_t : IsSymmetricPhaseMeasure ν_t ε_t)
    (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    rateR (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r) P q_t q_r eta_t eta_r α β sigma_0_sq
        (processGainT N) (processGainR N) ≤
      rateRUpperBound (transmitSNR P sigma_0_sq) q_t q_r eta_t eta_r α β ε_t ε_r
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_t.toIsProbabilityMeasure; have := hν_r.toIsProbabilityMeasure
  rw [process_rateR_eq (mp_process_twoUser N_h l w l_0 lam ν_t ν_r N)]
  exact twoUserLaw_rateR_le_rateRUpperBound hN hP het her hα hβ hσ hν_t hν_r

/-- **Proposition 7 (User $T'$) on `fourUserLaw`**: $R_{t'} \le R_{t'}^*$ for $N \ge 1$. -/
theorem prop7_fourUserLaw_rateTPrime_le_upperBound {N_h N : ℕ} (hN : 1 ≤ N)
    {l w l_0 lam P q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq ε_r : ℝ}
    (hP : 0 < P) (het' : 0 < eta_t') (her : 0 < eta_r) (het : 0 < eta_t)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq)
    {ν_t ν_r : Measure ℝ} [IsProbabilityMeasure ν_t] (hν_r : IsSymmetricPhaseMeasure ν_r ε_r) :
    rateTPrime (fourUserLaw N_h l w l_0 lam ν_t ν_r N) P q_t q_r q_t' eta_t' eta_r eta_t α β
        sigma_0_sq fourUserGainTPrime fourUserGainR fourUserGainT ≤
      rateTPrimeUpperBound (transmitSNR P sigma_0_sq) q_t q_r q_t' eta_t' eta_r α β ε_r
        (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) := by
  have := hν_r.toIsProbabilityMeasure
  have hint := integrable_fourUserLaw_compositeGain N_h l w l_0 lam ν_t ν_r N
  have hEr : 0 < expectedCompositeGain
      (envelopeCorrMatrix (spatialCorrMatrix N_h l w l_0 lam N)) ε_r :=
    (by exact_mod_cast hN : (0 : ℝ) < N).trans_le
      (natCast_le_expectedCompositeGain_envelopeCorrMatrix
        (isSymm_spatialCorrMatrix N_h l w l_0 lam N) ε_r)
  let qi := q_t ^ 2 + q_r ^ 2
  have hT' := integrable_sinr_pair (q_sig_sq := q_t' ^ 2) (q_int_sq := qi)
    hP.le het'.le (sq_nonneg _) (by positivity) hσ hint.2.2.1
    fourUserGainTPrime_nonneg (coeff_u := α)
  have hR := integrable_sinr_pair (q_sig_sq := q_t' ^ 2) (q_int_sq := qi)
    hP.le her.le (sq_nonneg _) (by positivity) hσ hint.2.1 fourUserGainR_nonneg (coeff_u := β)
  have hT := (integrable_sinr_pair (q_sig_sq := q_t' ^ 2) (q_int_sq := qi)
    hP.le het.le (sq_nonneg _) (by positivity) hσ hint.1 fourUserGainT_nonneg (coeff_u := α)).2
  exact prop7_rateTPrime_le_upperBound _ hN hP het' her hα hβ hσ hEr
    (.of_forall fourUserGainTPrime_nonneg) (.of_forall fourUserGainR_nonneg) hint.2.2.1 hint.2.1
    (integral_fourUserLaw_gainTPrime N_h l w l_0 lam ν_t ν_r N)
    (integral_fourUserLaw_gainR N_h l w l_0 lam hν_r N) hT'.1 hR.1 hT'.2 hR.2 hT

/-- **Proposition 7 (User $R'$) on `fourUserLaw`**: $R_{r'} \le R_{r'}^*$ for $N \ge 1$. -/
theorem prop7_fourUserLaw_rateRPrime_le_upperBound {N_h N : ℕ} (hN : 1 ≤ N)
    {l w l_0 lam P q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq : ℝ}
    (hP : 0 < P) (her' : 0 < eta_r') (het' : 0 < eta_t') (her : 0 < eta_r) (het : 0 < eta_t)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    rateRPrime (fourUserLaw N_h l w l_0 lam ν_t ν_r N) P q_t q_r q_t' q_r' eta_r' eta_t' eta_r
        eta_t α β sigma_0_sq fourUserGainRPrime fourUserGainTPrime fourUserGainR fourUserGainT ≤
      rateRPrimeUpperBound (transmitSNR P sigma_0_sq) q_t q_r q_t' q_r' eta_r' eta_t' α β N := by
  have hint := integrable_fourUserLaw_compositeGain N_h l w l_0 lam ν_t ν_r N
  let qi := q_t ^ 2 + q_r ^ 2 + q_t' ^ 2
  have hR' := integrable_sinr_pair (q_sig_sq := q_r' ^ 2) (q_int_sq := qi)
    hP.le her'.le (sq_nonneg _) (by positivity) hσ hint.2.2.2
    fourUserGainRPrime_nonneg (coeff_u := β)
  have hT' := integrable_sinr_pair (q_sig_sq := q_r' ^ 2) (q_int_sq := qi)
    hP.le het'.le (sq_nonneg _) (by positivity) hσ hint.2.2.1
    fourUserGainTPrime_nonneg (coeff_u := α)
  have hR := (integrable_sinr_pair (q_sig_sq := q_r' ^ 2) (q_int_sq := qi)
    hP.le her.le (sq_nonneg _) (by positivity) hσ hint.2.1 fourUserGainR_nonneg (coeff_u := β)).2
  have hT := (integrable_sinr_pair (q_sig_sq := q_r' ^ 2) (q_int_sq := qi)
    hP.le het.le (sq_nonneg _) (by positivity) hσ hint.1 fourUserGainT_nonneg (coeff_u := α)).2
  exact prop7_rateRPrime_le_upperBound _ hN hP her' het' hα hβ hσ
    (.of_forall fourUserGainRPrime_nonneg) (.of_forall fourUserGainTPrime_nonneg)
    hint.2.2.2 hint.2.2.1
    (integral_fourUserLaw_gainRPrime N_h l w l_0 lam ν_t ν_r N)
    (integral_fourUserLaw_gainTPrime N_h l w l_0 lam ν_t ν_r N) hR'.1 hT'.1 hR'.2 hT'.2 hR hT

/-- **Remark 9 (User $T'$) on `fourUserLaw`**: as $\gamma_0 = P / \sigma_0^2 \to \infty$,
$R_{t'} \to \log_2(1 + q_{t'}^2 / (q_t^2 + q_r^2))$. -/
theorem remark9_fourUserLaw_tendsto_rateTPrime_atTop {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ)
    {lam q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : 1 ≤ N)
    (hq : 0 < q_t ^ 2 + q_r ^ 2) (het' : 0 < eta_t') (her : 0 < eta_r) (het : 0 < eta_t)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    Tendsto (fun gamma_0 ↦ rateTPrime (fourUserLaw N_h l w l_0 lam ν_t ν_r N)
        (gamma_0 * sigma_0_sq) q_t q_r q_t' eta_t' eta_r eta_t α β sigma_0_sq
        fourUserGainTPrime fourUserGainR fourUserGainT)
      atTop (𝓝 (Real.logb 2 (1 + q_t' ^ 2 / (q_t ^ 2 + q_r ^ 2)))) := by
  have hint := integrable_fourUserLaw_compositeGain N_h l w l_0 lam ν_t ν_r N
  have hpos : ∀ᵐ ω ∂fourUserLaw N_h l w l_0 lam ν_t ν_r N,
      0 < fourUserGainTPrime ω ∧ 0 < fourUserGainR ω ∧ 0 < fourUserGainT ω :=
    (ae_fourUserLaw_compositeGain_pos (N_h := N_h) l_0 hl hw hlam hN ν_t ν_r).mono
      fun _ h ↦ ⟨h.2.2.1, h.2.1, h.1⟩
  refine (remark9_tendsto_rateTPrime_atTop _ hq het' her het hα hβ
    hint.2.2.1.aestronglyMeasurable hint.2.1.aestronglyMeasurable hint.1.aestronglyMeasurable
    hpos).congr fun _ ↦ ?_
  simp only [rateTPrime_def, multiUserSINR_raw_eq_multiUserSINR hσ.ne', transmitSNR_def,
    mul_div_cancel_right₀ _ hσ.ne']

/-- **Remark 9 (User $R'$) on `fourUserLaw`**: as $\gamma_0 = P / \sigma_0^2 \to \infty$,
$R_{r'} \to \log_2(1 + q_{r'}^2 / (q_t^2 + q_r^2 + q_{t'}^2))$. -/
theorem remark9_fourUserLaw_tendsto_rateRPrime_atTop {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ)
    {lam q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : 1 ≤ N)
    (hq : 0 < q_t ^ 2 + q_r ^ 2 + q_t' ^ 2) (her' : 0 < eta_r') (het' : 0 < eta_t')
    (her : 0 < eta_r) (het : 0 < eta_t) (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < sigma_0_sq)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    Tendsto (fun gamma_0 ↦ rateRPrime (fourUserLaw N_h l w l_0 lam ν_t ν_r N)
        (gamma_0 * sigma_0_sq) q_t q_r q_t' q_r' eta_r' eta_t' eta_r eta_t α β sigma_0_sq
        fourUserGainRPrime fourUserGainTPrime fourUserGainR fourUserGainT)
      atTop (𝓝 (Real.logb 2 (1 + q_r' ^ 2 / (q_t ^ 2 + q_r ^ 2 + q_t' ^ 2)))) := by
  have hint := integrable_fourUserLaw_compositeGain N_h l w l_0 lam ν_t ν_r N
  have hpos : ∀ᵐ ω ∂fourUserLaw N_h l w l_0 lam ν_t ν_r N,
      0 < fourUserGainRPrime ω ∧ 0 < fourUserGainTPrime ω ∧
        0 < fourUserGainR ω ∧ 0 < fourUserGainT ω :=
    (ae_fourUserLaw_compositeGain_pos (N_h := N_h) l_0 hl hw hlam hN ν_t ν_r).mono
      fun _ h ↦ ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
  refine (remark9_tendsto_rateRPrime_atTop _ hq her' het' her het hα hβ
    hint.2.2.2.aestronglyMeasurable hint.2.2.1.aestronglyMeasurable hint.2.1.aestronglyMeasurable
    hint.1.aestronglyMeasurable hpos).congr fun _ ↦ ?_
  simp only [rateRPrime_def, multiUserSINR_raw_eq_multiUserSINR hσ.ne', transmitSNR_def,
    mul_div_cancel_right₀ _ hσ.ne']

/-- **Remark 10 on `twoUserLaw`**: unlike users $R, T', R'$ whose rates saturate at finite
high-SNR ceilings, User $T$'s rate grows without bound ($R_t(\gamma_0) \to \infty$) as
$\gamma_0 \to \infty$. -/
theorem remark10_twoUserLaw_tendsto_rateT_atTop {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ)
    {lam q_t eta_t α : ℝ} (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : 1 ≤ N)
    (hqt : q_t ≠ 0) (heta : 0 < eta_t) (hα : α ≠ 0) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    Tendsto (fun gamma_0 ↦ rateT (twoUserLaw N_h l w l_0 lam ν_t ν_r N)
      gamma_0 q_t eta_t α twoUserGainT) atTop atTop := by
  let μ := twoUserLaw N_h l w l_0 lam ν_t ν_r N
  let A : ℕ → Set (TwoUserSample N) := fun k ↦ {ω | ((k + 1 : ℝ))⁻¹ ≤ twoUserGainT ω}
  have hU_null : μ (⋃ k : ℕ, A k)ᶜ = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_)
      (ae_iff.mp ((ae_twoUserLaw_compositeGain_pos l_0 hl hw hlam hN ν_t ν_r).mono fun _ h ↦ h.1))
    simp only [mem_compl_iff, mem_iUnion, not_exists, A, mem_ofPred_eq, not_le] at hω ⊢
    by_contra hlt; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hlt
    exact (hω k).not_ge (by simpa [one_div] using hk.le)
  have hk_ex : ∃ k : ℕ, 0 < μ.real (A k) := by
    by_contra h0; push Not at h0
    have hnull : μ (⋃ k : ℕ, A k) = 0 := measure_iUnion_null fun k ↦
      (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (h0 k) measureReal_nonneg) |>.resolve_right
        (measure_ne_top μ _)
    have huniv : μ univ = 0 := by
      rw [← union_compl_self (⋃ k : ℕ, A k)]; exact measure_union_null hnull hU_null
    simp [measure_univ] at huniv
  obtain ⟨k, hk_pos⟩ := hk_ex
  let δ : ℝ := ((k + 1 : ℝ))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hAm : MeasurableSet (A k) :=
    (isClosed_le continuous_const (continuous_twoUserGainT N)).measurableSet
  have hint := (integrable_twoUserLaw_compositeGain_sq N_h l w l_0 lam ν_t ν_r N).2.1
  have hlow : Tendsto (fun gamma_0 : ℝ ↦ μ.real (A k) *
      Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α δ)) atTop atTop := by
    refine Tendsto.const_mul_atTop hk_pos ?_
    have hc : 0 < q_t ^ 2 * eta_t * α ^ 2 * δ :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hqt) heta) (sq_pos_of_ne_zero hα)) hδ
    have hlog : Tendsto (fun x : ℝ ↦ Real.logb 2 x) atTop atTop := by
      simp only [Real.logb, div_eq_mul_inv]
      exact Tendsto.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two)) Real.tendsto_log_atTop
    exact (hlog.comp (tendsto_atTop_add_const_left atTop 1
      (Tendsto.atTop_mul_const hc tendsto_id))).congr fun _ ↦ by
        simp only [Function.comp_apply, postSNR_T_def, id_eq]; ring_nf
  simp only [rateT_def]
  refine tendsto_atTop_mono' _ (eventually_ge_atTop (0 : ℝ) |>.mono fun gamma_0 hg0 ↦ ?_) hlow
  let c := Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α δ)
  have hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + postSNR_T gamma_0 q_t eta_t α
      (twoUserGainT ω))) μ :=
    integrable_logb_postSNR_T hg0 heta.le hint (.of_forall twoUserGainT_nonneg)
  have hle := integral_mono ((integrable_const c).indicator hAm) hlog_int fun ω ↦ ?_
  · rw [integral_indicator hAm, setIntegral_const, smul_eq_mul] at hle; exact hle
  · by_cases hω : ω ∈ A k
    · rw [Set.indicator_of_mem hω]
      refine Real.logb_le_logb_of_le one_lt_two (by simp only [postSNR_T_def]; positivity) ?_
      simp only [postSNR_T_def]
      linarith [mul_le_mul_of_nonneg_left (show δ ≤ twoUserGainT ω from hω)
        (by positivity : 0 ≤ gamma_0 * q_t ^ 2 * eta_t * α ^ 2)]
    · rw [Set.indicator_of_notMem hω]; have hnn := twoUserGainT_nonneg ω
      exact Real.logb_nonneg one_lt_two
        (by simp only [postSNR_T_def]; exact le_add_of_nonneg_right (by positivity))


/-! ### Section 4: Section VI Joint Parameter & Finite-$N$ Rate Non-Vacuity Witness -/

/-- **Section VI joint parameter and finite-$N$ rate non-vacuity witness**: under the
Section VI-A and VI-E simulation parameters ($N_h = 10$, $N_v = 4$, $N = 40$, $P = 0.1\,\mathrm{W}$,
$\kappa_t = \kappa_r = 2$), all standing IOS energy-conservation, NOMA power-allocation, and
pathloss-ordering hypotheses are jointly satisfied, together with all finite-$N$ NOMA and OMA rate
upper bounds on `twoUserLaw` and `fourUserLaw`. -/
theorem section6_joint_nonvacuity_witness :
    let N := numElements 10 4
    let ν := vonMisesSinglePhaseMeasure 2
    let ε := vonMisesPhaseFactor 2
    let R_bar := envelopeCorrMatrix (spatialCorrMatrix 10 sim_l sim_w 0 sim_lam N)
    let eta_t := pathloss sim_Lambda sim_d_b sim_d_t sim_chi
    let eta_r := pathloss sim_Lambda sim_d_b sim_d_r sim_chi
    let eta_t' := pathloss sim_Lambda sim_d_b sim_d_t' sim_chi
    let eta_r' := pathloss sim_Lambda sim_d_b sim_d_r' sim_chi
    let q_t4 := Real.sqrt (1 / 10)
    let q_r4 := Real.sqrt (2 / 10)
    let q_t4' := Real.sqrt (3 / 10)
    let q_r4' := Real.sqrt (4 / 10)
    let γ0 := transmitSNR (1 / 10) sim_sigma_0_sq
    IsPassiveIOS sim_alpha sim_beta ∧
    IsValidNOMAPower sim_q_t sim_q_r ∧
    IsFourUserPathlossOrdered eta_r' eta_t' eta_r eta_t ∧
    IsFourUserNOMAPower q_r4' q_t4' q_r4 q_t4 ∧
    rateT (twoUserLaw 10 sim_l sim_w 0 sim_lam ν ν N) γ0 sim_q_t eta_t sim_alpha twoUserGainT ≤
      rateTUpperBound γ0 sim_q_t eta_t sim_alpha ε R_bar ∧
    rateR (twoUserLaw 10 sim_l sim_w 0 sim_lam ν ν N) (1 / 10) sim_q_t sim_q_r eta_t eta_r
        sim_alpha sim_beta sim_sigma_0_sq twoUserGainT twoUserGainR ≤
      rateRUpperBound γ0 sim_q_t sim_q_r eta_t eta_r sim_alpha sim_beta ε ε R_bar ∧
    omaRate (twoUserLaw 10 sim_l sim_w 0 sim_lam ν ν N) γ0 eta_t twoUserGainT ≤
      omaRateUpperBound γ0 eta_t ε R_bar ∧
    omaRate (twoUserLaw 10 sim_l sim_w 0 sim_lam ν ν N) γ0 eta_r twoUserGainR ≤
      omaRateUpperBound γ0 eta_r ε R_bar ∧
    rateTPrime (fourUserLaw 10 sim_l sim_w 0 sim_lam ν ν N) (1 / 10) q_t4 q_r4 q_t4'
        eta_t' eta_r eta_t sim_alpha sim_beta sim_sigma_0_sq
        fourUserGainTPrime fourUserGainR fourUserGainT ≤
      rateTPrimeUpperBound γ0 q_t4 q_r4 q_t4' eta_t' eta_r sim_alpha sim_beta ε R_bar ∧
    rateRPrime (fourUserLaw 10 sim_l sim_w 0 sim_lam ν ν N) (1 / 10) q_t4 q_r4 q_t4' q_r4'
        eta_r' eta_t' eta_r eta_t sim_alpha sim_beta sim_sigma_0_sq
        fourUserGainRPrime fourUserGainTPrime fourUserGainR fourUserGainT ≤
      rateRPrimeUpperBound γ0 q_t4 q_r4 q_t4' q_r4' eta_r' eta_t' sim_alpha sim_beta N := by
  have hν := isSymmetricPhaseMeasure_vonMises 2
  have hN : 1 ≤ numElements 10 4 := by simp [numElements_def]
  have hP : (0 : ℝ) < 1 / 10 := by norm_num
  have hσ : 0 < sim_sigma_0_sq := by rw [sim_sigma_0_sq_def]; norm_num
  have hγ0 : 0 ≤ transmitSNR (1 / 10) sim_sigma_0_sq := by rw [transmitSNR_def]; positivity
  have hα : sim_alpha ≠ 0 := by rw [sim_alpha_def]; norm_num
  have hβ : sim_beta ≠ 0 := by rw [sim_beta_def]; norm_num
  have hord := isFourUserPathlossOrdered_sim
  have hord' := (isFourUserPathlossOrdered_def _ _ _ _).mp hord
  have het' := hord'.1.trans hord'.2.1; have her := het'.trans hord'.2.2.1
  have het := her.trans hord'.2.2.2
  exact ⟨isPassiveIOS_sim, isValidNOMAPower_sim, hord, isFourUserNOMAPower_sim,
    prop2_twoUserLaw_rateT_le_upperBound hγ0 het.le hν,
    twoUserLaw_rateR_le_rateRUpperBound hN hP het her hα hβ hσ hν hν,
    cor3_twoUserLaw_omaRateT_le_upperBound hγ0 het.le hν,
    cor3_twoUserLaw_omaRateR_le_upperBound hγ0 her.le hν,
    prop7_fourUserLaw_rateTPrime_le_upperBound hN hP het' her het hα hβ hσ hν,
    prop7_fourUserLaw_rateRPrime_le_upperBound hN hP hord'.1 het' her het hα hβ hσ _ _⟩

end Papers.arxiv_2112_11512
