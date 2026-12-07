module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Astrid Barreiro,
   Gabriele Liga, Alex Alvarado, "A Capacity Region Outer Bound for the Two-User Perturbative
   Nonlinear Fiber Optical Channel", arXiv:2105.14964 (v3), https://arxiv.org/abs/2105.14964.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14964.OuterBoundRegion
public import Mathlib.Analysis.Convex.Function

/-!
# Concavity, Jensen Averaging, General Arbitrary-Moment Bounds, and Appendix A Counterexamples

This module formalizes the concavity and finite-sum / expectation Jensen inequalities for
$u \mapsto \log_2(1 + u)$, the Appendix A single-user and sum-rate averaging bounds under explicit
moment and symbol-power hypotheses, the unconditional arbitrary-moment multi-letter upper bound,
and step-level counterexamples to the unstated fourth-moment, gain-slope, and symbol-power
assumptions in Appendix A under standard Lean axioms.

## Main declarations

* `logb_one_add_le_tangent`, `div_le_logb_one_add_and_le_div`, `strictMonoOn_logb_one_add`,
  `monotoneOn_logb_one_add`, `concaveOn_logb_one_add`, `sum_logb_one_add_le`,
  `integral_logb_one_add_le`: concavity and Jensen inequalities for $u \mapsto \log_2(1 + u)$.
* `sum_logb_effectiveGain_le_blockAvg`, `sum_expect_logb_effectiveGain_le_blockAvg`,
  `integral_effectiveGainSq`, `integral_effectiveGainSq_eq_quadGainFactor2`,
  `expect_logb_effectiveGain_le_outerBoundU1`,
  `expect_logb_effectiveGain_le_outerBoundU1_of_moments`,
  `sum_expect_logb_effectiveGain_le_mul_outerBoundU1`,
  `sum_expect_logb_effectiveGain_le_mul_outerBoundU2`,
  `sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum`,
  `sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum_of_le`:
  Appendix A single-user and sum-rate averaging bounds.
* `generalMomentGain`, `generalMomentU1`, `generalMomentU2`, `generalMomentUSum`,
  `general_moment_outer_bound_wdm`: unconditional arbitrary-moment multi-letter averaging bound.
* `errata_eq18_fourth_moment_counterexample`,
  `errata_eq18_neg_gain_zero_interferer_counterexample`,
  `errata_eq22_time_varying_power_counterexample`:
  step-level counterexamples to Appendix A, Equations (18) and (22).

## Source correspondence

* Appendix A, Equations (18), (20), and (22) (lines 272–301): Jensen averaging bounds,
  arbitrary-moment repair, and step-level counterexamples.

## Formalization Notes

* Appendix A, Equation (18) substitutes $\mathbb{E}[|W|^2] = P_2$ and
  $\mathbb{E}[|W|^4] = 2 P_2^2$ without justification from the average power constraint alone
  (`errata_eq18_fourth_moment_counterexample`,
  `errata_eq18_neg_gain_zero_interferer_counterexample`).
* Appendix A, Equation (22) averages nonlinear cross-products across time, which fails for
  correlated time-varying powers (`errata_eq22_time_varying_power_counterexample`).
-/

public section

namespace Papers.arxiv_2105_14964

open MeasureTheory Filter Topology
open scoped Real ENNReal Matrix

noncomputable section

/-! ### Concavity of $\log_2(1 + u)$ and Finite-Sum / Expectation Jensen Inequalities -/

private theorem log_one_add_le_tangent {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    Real.log (1 + u) ≤ Real.log (1 + v) + (u - v) / (1 + v) := by
  have hu' : 0 < 1 + u := by linarith
  have hv' : 0 < 1 + v := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu' hv')
  rw [Real.log_div hu'.ne' hv'.ne', div_sub_one hv'.ne'] at hlog
  linarith [show (1 + u - (1 + v)) / (1 + v) = (u - v) / (1 + v) by ring]

/-- Base-2 tangent-line upper bound for $u \mapsto \log_2(1 + u)$ at any expansion point $v > -1$:
$\log_2(1 + u) \le \log_2(1 + v) + (u - v) / ((1 + v) \ln 2)$ for all $u > -1$. -/
theorem logb_one_add_le_tangent {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    Real.logb 2 (1 + u) ≤ Real.logb 2 (1 + v) + (u - v) / ((1 + v) * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold Real.logb
  calc Real.log (1 + u) / Real.log 2
      ≤ (Real.log (1 + v) + (u - v) / (1 + v)) / Real.log 2 :=
        div_le_div_of_nonneg_right (log_one_add_le_tangent hu hv) hlog2.le
    _ = Real.log (1 + v) / Real.log 2 + (u - v) / ((1 + v) * Real.log 2) := by rw [add_div, div_div]

/-- Rational lower and upper bounds $\frac{u}{(1 + u) \ln 2} \le \log_2(1 + u) \le \frac{u}{\ln 2}$
for all $u \ge 0$. -/
theorem div_le_logb_one_add_and_le_div {u : ℝ} (hu : 0 ≤ u) :
    u / ((1 + u) * Real.log 2) ≤ Real.logb 2 (1 + u) ∧
      Real.logb 2 (1 + u) ≤ u / Real.log 2 := by
  have hu1 : -1 < u := by linarith
  have h0 : -1 < (0 : ℝ) := by norm_num
  refine ⟨?_, by simpa [Real.logb_one] using logb_one_add_le_tangent hu1 h0⟩
  have hlow := logb_one_add_le_tangent h0 hu1
  simp only [add_zero, Real.logb_one, zero_sub, neg_div] at hlow
  linarith

/-- Strict monotonicity of $u \mapsto \log_2(1 + u)$ on $[0, \infty)$. -/
theorem strictMonoOn_logb_one_add :
    StrictMonoOn (fun u : ℝ ↦ Real.logb 2 (1 + u)) (Set.Ici 0) := by
  intro u hu v hv huv
  simp only [Set.mem_Ici] at hu hv
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

/-- Monotonicity of $u \mapsto \log_2(1 + u)$ on $[0, \infty)$. -/
theorem monotoneOn_logb_one_add :
    MonotoneOn (fun u : ℝ ↦ Real.logb 2 (1 + u)) (Set.Ici 0) :=
  strictMonoOn_logb_one_add.monotoneOn

/-- Concavity of $u \mapsto \log_2(1 + u)$ on $[0, \infty)$. -/
theorem concaveOn_logb_one_add :
    ConcaveOn ℝ (Set.Ici 0) (fun u : ℝ ↦ Real.logb 2 (1 + u)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ici, smul_eq_mul] at hx hy ⊢
  let v := a * x + b * y
  have hv0 : 0 ≤ v := by positivity
  have htx := mul_le_mul_of_nonneg_left
    (logb_one_add_le_tangent (u := x) (v := v) (by linarith) (by linarith)) ha
  have hty := mul_le_mul_of_nonneg_left
    (logb_one_add_le_tangent (u := y) (v := v) (by linarith) (by linarith)) hb
  have hlin : a * (x - v) + b * (y - v) = 0 := by
    calc a * (x - v) + b * (y - v) = v - (a + b) * v := by ring
      _ = 0 := by rw [hab]; ring
  have hsum :
      a * (Real.logb 2 (1 + v) + (x - v) / ((1 + v) * Real.log 2)) +
        b * (Real.logb 2 (1 + v) + (y - v) / ((1 + v) * Real.log 2)) =
      Real.logb 2 (1 + v) := by
    calc _ = (a + b) * Real.logb 2 (1 + v) +
            (a * (x - v) + b * (y - v)) / ((1 + v) * Real.log 2) := by ring
      _ = Real.logb 2 (1 + v) := by rw [hab, hlin]; ring
  linarith

/-- Finite-sum Jensen inequality for $u \mapsto \log_2(1 + u)$: for $n > 0$ and nonnegative terms
$u_i \ge 0$, $\sum_{i \in \mathrm{Fin}\,n} \log_2(1 + u_i) \le n \log_2(1 + \frac{1}{n}\sum_i u_i)$.
-/
theorem sum_logb_one_add_le {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑ i : Fin n, Real.logb 2 (1 + u i)) ≤
      (n : ℝ) * Real.logb 2 (1 + (∑ i : Fin n, u i) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let v := (∑ i : Fin n, u i) / (n : ℝ)
  have hv0 : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) hnR.le
  calc (∑ i : Fin n, Real.logb 2 (1 + u i))
      ≤ ∑ i : Fin n, (Real.logb 2 (1 + v) + (u i - v) / ((1 + v) * Real.log 2)) :=
        Finset.sum_le_sum fun i _ ↦
          logb_one_add_le_tangent (u := u i) (v := v) (by linarith [hu i]) (by linarith)
    _ = (n : ℝ) * Real.logb 2 (1 + v) +
          ((∑ i : Fin n, u i) - (n : ℝ) * v) / ((1 + v) * Real.log 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℝ) * Real.logb 2 (1 + v) := by
        rw [mul_div_cancel₀ _ hnR.ne', sub_self, zero_div, add_zero]

private theorem sum_logb_one_add_le_of_avg_le {n : ℕ} (hn : 0 < n) {u : Fin n → ℝ} {u_bar : ℝ}
    (hu : ∀ i, 0 ≤ u i) (havg : (∑ i : Fin n, u i) / (n : ℝ) ≤ u_bar) :
    (∑ i : Fin n, Real.logb 2 (1 + u i)) ≤ (n : ℝ) * Real.logb 2 (1 + u_bar) := by
  have hm : 0 ≤ (∑ i : Fin n, u i) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) (Nat.cast_nonneg n)
  exact (sum_logb_one_add_le hn hu).trans <|
    mul_le_mul_of_nonneg_left (monotoneOn_logb_one_add hm (hm.trans havg) havg) (Nat.cast_nonneg n)

/-- Expectation Jensen inequality for $U \mapsto \log_2(1 + U)$ on a probability space
$(\Omega, P)$: $\int_\Omega \log_2(1 + U(\omega)) \, \mathrm{d}P(\omega) \le
\log_2(1 + \int_\Omega U \, \mathrm{d}P)$ for nonnegative integrable $U$ and $\log_2(1 + U)$. -/
theorem integral_logb_one_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU_nonneg : ∀ ω, 0 ≤ U ω) (hU_int : Integrable U P)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + U ω)) P) :
    (∫ ω, Real.logb 2 (1 + U ω) ∂P) ≤ Real.logb 2 (1 + ∫ ω, U ω ∂P) := by
  let v := ∫ ω, U ω ∂P
  have hv0 : 0 ≤ v := integral_nonneg hU_nonneg
  let c := (1 + v) * Real.log 2
  have hcl : Integrable (fun _ : Ω ↦ Real.logb 2 (1 + v)) P := integrable_const _
  have hcv : Integrable (fun _ : Ω ↦ v) P := integrable_const v
  have hdiv : Integrable (fun ω ↦ (U ω - v) / c) P := (hU_int.sub hcv).div_const c
  have hrhs : Integrable (fun ω ↦ Real.logb 2 (1 + v) + (U ω - v) / c) P := hcl.add hdiv
  have hle := integral_mono hlog_int hrhs fun ω ↦
    logb_one_add_le_tangent (u := U ω) (v := v) (by linarith [hU_nonneg ω]) (by linarith)
  have heq : (∫ ω, (Real.logb 2 (1 + v) + (U ω - v) / c) ∂P) = Real.logb 2 (1 + v) := by
    rw [integral_add hcl hdiv, integral_div, integral_sub hU_int hcv, integral_const,
      integral_const, probReal_univ, one_smul, one_smul]
    change Real.logb 2 (1 + v) + (v - v) / c = Real.logb 2 (1 + v)
    rw [sub_self, zero_div, add_zero]
  linarith

private theorem integral_logb_one_add_le_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {u_bar : ℝ}
    (hU_nonneg : ∀ ω, 0 ≤ U ω) (hU_int : Integrable U P)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + U ω)) P) (h_le : (∫ ω, U ω ∂P) ≤ u_bar) :
    (∫ ω, Real.logb 2 (1 + U ω) ∂P) ≤ Real.logb 2 (1 + u_bar) := by
  have hv0 : 0 ≤ ∫ ω, U ω ∂P := integral_nonneg hU_nonneg
  exact (integral_logb_one_add_le hU_nonneg hU_int hlog_int).trans
    (monotoneOn_logb_one_add hv0 (hv0.trans h_le) h_le)

/-! ### Appendix A Single-User and Sum-Rate Jensen Averaging Bounds -/

/-- Pointwise finite-sum Jensen bound across a length-$n$ block for user 1's conditional capacity
expression at fixed interferer $w \in \mathbb{C}$ under $\frac{1}{n}\sum_i P_{1i} \le P_1$. -/
theorem sum_logb_effectiveGain_le_blockAvg {n : ℕ} (hn : 0 < n) (g_x w : ℂ)
    {P₁i : Fin n → ℝ} {P₁ σ : ℝ} (hP₁i : ∀ i, 0 ≤ P₁i i)
    (havg : (∑ i : Fin n, P₁i i) / (n : ℝ) ≤ P₁) :
    (∑ i : Fin n, Real.logb 2 (1 + effectiveGainSq g_x w * P₁i i / (2 * σ ^ 2))) ≤
      (n : ℝ) * Real.logb 2 (1 + effectiveGainSq g_x w * P₁ / (2 * σ ^ 2)) := by
  have hgain : 0 ≤ effectiveGainSq g_x w := effectiveGainSq_nonneg g_x w
  refine sum_logb_one_add_le_of_avg_le hn (fun i ↦ by have := hP₁i i; positivity) ?_
  rw [show (∑ i : Fin n, effectiveGainSq g_x w * P₁i i / (2 * σ ^ 2)) / (n : ℝ) =
    effectiveGainSq g_x w * ((∑ i : Fin n, P₁i i) / (n : ℝ)) / (2 * σ ^ 2) by
      rw [← Finset.sum_div, ← Finset.mul_sum]; ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left havg hgain) (by positivity)

private theorem integrable_and_integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∑ i ∈ s, ∫ ω, f i ω ∂P) = ∫ ω, (∑ i ∈ s, f i ω) ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) P := ha_int.add hs_int
    refine ⟨by simpa [Finset.sum_insert ha] using hadd, ?_⟩
    rw [Finset.sum_insert ha, hs_eq, ← integral_add ha_int hs_int]
    congr 1; ext ω; rw [Finset.sum_insert ha]

/-- User-1 block-power Jensen step for a stationary interferer $W : \Omega \to \mathbb{C}$ and
per-symbol powers $P_{1i} \ge 0$ satisfying $\frac{1}{n}\sum_i P_{1i} \le P_1$. -/
theorem sum_expect_logb_effectiveGain_le_blockAvg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) (g_x : ℂ) (W : Ω → ℂ)
    {P₁i : Fin n → ℝ} {P₁ σ : ℝ} (hP₁i : ∀ i, 0 ≤ P₁i i)
    (havg : (∑ i : Fin n, P₁i i) / (n : ℝ) ≤ P₁)
    (hint_i : ∀ i : Fin n,
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁i i / (2 * σ ^ 2))) P)
    (hint_bar :
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2))) P) :
    (∑ i : Fin n,
        ∫ ω, Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁i i / (2 * σ ^ 2)) ∂P) ≤
      (n : ℝ) * ∫ ω, Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2)) ∂P := by
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integrable_and_integral_finset_sum_aux Finset.univ fun i _ ↦ hint_i i
  rw [hsum_eq, ← integral_const_mul]
  exact integral_mono hsum_int (hint_bar.const_mul (n : ℝ)) fun ω ↦
    sum_logb_effectiveGain_le_blockAvg hn g_x (W ω) hP₁i havg

/-- Expectation of `effectiveGainSq g (W ω)` on a probability space in terms of the second moment
$\mathbb{E}[\|W\|^2]$ and fourth moment $\mathbb{E}[\|W\|^4]$. -/
theorem integral_effectiveGainSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (g : ℂ) {W : Ω → ℂ}
    (hm2 : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P) (hm4 : Integrable (fun ω ↦ ‖W ω‖ ^ 4) P) :
    (∫ ω, effectiveGainSq g (W ω) ∂P) =
      1 + 2 * g.re * (∫ ω, ‖W ω‖ ^ 2 ∂P) + ‖g‖ ^ 2 * (∫ ω, ‖W ω‖ ^ 4 ∂P) := by
  simp only [effectiveGainSq_def]
  have h1 : Integrable (fun _ : Ω ↦ (1 : ℝ)) P := integrable_const 1
  have h2 : Integrable (fun ω ↦ 2 * g.re * ‖W ω‖ ^ 2) P := hm2.const_mul (2 * g.re)
  have h12 : Integrable (fun ω ↦ 1 + 2 * g.re * ‖W ω‖ ^ 2) P := h1.add h2
  have h3 : Integrable (fun ω ↦ ‖g‖ ^ 2 * ‖W ω‖ ^ 4) P := hm4.const_mul (‖g‖ ^ 2)
  rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul]

/-- When an interferer random variable $W$ on a probability space has second moment
$\mathbb{E}[\|W\|^2] = P_2$ and circular-Gaussian fourth moment $\mathbb{E}[\|W\|^4] = 2 P_2^2$,
the expectation of `effectiveGainSq g W` equals `quadGainFactor2 g P₂`. -/
theorem integral_effectiveGainSq_eq_quadGainFactor2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g : ℂ) {W : Ω → ℂ} {P₂ : ℝ}
    (hm2 : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P) (hm4 : Integrable (fun ω ↦ ‖W ω‖ ^ 4) P)
    (hE2 : (∫ ω, ‖W ω‖ ^ 2 ∂P) = P₂) (hE4 : (∫ ω, ‖W ω‖ ^ 4 ∂P) = 2 * P₂ ^ 2) :
    (∫ ω, effectiveGainSq g (W ω) ∂P) = quadGainFactor2 g P₂ := by
  rw [integral_effectiveGainSq g hm2 hm4, hE2, hE4, quadGainFactor2_def]; ring

/-- Appendix A user-1 expectation Jensen step: when
$\mathbb{E}[\mathrm{effectiveGainSq}(g_{(x)}, W)] \le \mathrm{quadGainFactor2}(g_{(x)}, P_2)$ and
$P_1 \ge 0$, $\mathbb{E}[\log_2(1 + \mathrm{effectiveGainSq}(g_{(x)}, W) P_1 / (2\sigma^2))] \le
U_1$. -/
theorem expect_logb_effectiveGain_le_outerBoundU1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g_x : ℂ) {W : Ω → ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁)
    (hgain_int : Integrable (fun ω ↦ effectiveGainSq g_x (W ω)) P)
    (hlog_int :
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2))) P)
    (hgain_le : (∫ ω, effectiveGainSq g_x (W ω) ∂P) ≤ quadGainFactor2 g_x P₂) :
    (∫ ω, Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2)) ∂P) ≤
      outerBoundU1 g_x P₁ P₂ σ := by
  rw [outerBoundU1_def]
  refine integral_logb_one_add_le_of_integral_le
    (fun ω ↦ by have := effectiveGainSq_nonneg g_x (W ω); positivity)
    ((hgain_int.mul_const P₁).div_const (2 * σ ^ 2)) hlog_int ?_
  rw [integral_div, integral_mul_const]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgain_le hP₁) (by positivity)

/-- Appendix A user-1 expectation Jensen step from explicit second- and fourth-moment hypotheses
$\mathbb{E}[\|W\|^2] = P_2$ and $\mathbb{E}[\|W\|^4] \le 2 P_2^2$. -/
theorem expect_logb_effectiveGain_le_outerBoundU1_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (g_x : ℂ) {W : Ω → ℂ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁)
    (hm2 : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P) (hm4 : Integrable (fun ω ↦ ‖W ω‖ ^ 4) P)
    (hlog_int :
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2))) P)
    (hE2 : (∫ ω, ‖W ω‖ ^ 2 ∂P) = P₂) (hE4 : (∫ ω, ‖W ω‖ ^ 4 ∂P) ≤ 2 * P₂ ^ 2) :
    (∫ ω, Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2)) ∂P) ≤
      outerBoundU1 g_x P₁ P₂ σ := by
  have hgain_int : Integrable (fun ω ↦ effectiveGainSq g_x (W ω)) P := by
    simp only [effectiveGainSq_def]
    exact ((integrable_const 1).add (hm2.const_mul (2 * g_x.re))).add (hm4.const_mul (‖g_x‖ ^ 2))
  refine expect_logb_effectiveGain_le_outerBoundU1 g_x hP₁ hgain_int hlog_int ?_
  rw [integral_effectiveGainSq g_x hm2 hm4, hE2, quadGainFactor2_def]
  nlinarith [mul_le_mul_of_nonneg_left hE4 (sq_nonneg ‖g_x‖)]

/-- Combined multi-symbol Appendix A user-1 upper bound:
$\sum_{i \in \mathrm{Fin}\,n} \mathbb{E}[\log_2(1 + \mathrm{effectiveGainSq}(g_{(x)}, W) P_{1i} /
(2\sigma^2))] \le n U_1$. -/
theorem sum_expect_logb_effectiveGain_le_mul_outerBoundU1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (g_x : ℂ) (W : Ω → ℂ)
    {P₁i : Fin n → ℝ} {P₁ P₂ σ : ℝ} (hP₁i : ∀ i, 0 ≤ P₁i i)
    (havg : (∑ i : Fin n, P₁i i) / (n : ℝ) ≤ P₁)
    (hgain_int : Integrable (fun ω ↦ effectiveGainSq g_x (W ω)) P)
    (hint_i : ∀ i : Fin n,
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁i i / (2 * σ ^ 2))) P)
    (hint_bar :
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁ / (2 * σ ^ 2))) P)
    (hgain_le : (∫ ω, effectiveGainSq g_x (W ω) ∂P) ≤ quadGainFactor2 g_x P₂) :
    (∑ i : Fin n,
        ∫ ω, Real.logb 2 (1 + effectiveGainSq g_x (W ω) * P₁i i / (2 * σ ^ 2)) ∂P) ≤
      (n : ℝ) * outerBoundU1 g_x P₁ P₂ σ := by
  have hP₁ : 0 ≤ P₁ :=
    le_trans (div_nonneg (Finset.sum_nonneg fun i _ ↦ hP₁i i) (Nat.cast_nonneg n)) havg
  exact le_trans (sum_expect_logb_effectiveGain_le_blockAvg hn g_x W hP₁i havg hint_i hint_bar)
    (mul_le_mul_of_nonneg_left
      (expect_logb_effectiveGain_le_outerBoundU1 g_x hP₁ hgain_int hint_bar hgain_le)
      (Nat.cast_nonneg n))

/-- Combined multi-symbol Appendix A user-2 upper bound:
$\sum_{i \in \mathrm{Fin}\,n} \mathbb{E}[\log_2(1 + \mathrm{effectiveGainSq}(g_{(w)}, X) P_{2i} /
(2\sigma^2))] \le n U_2$. -/
theorem sum_expect_logb_effectiveGain_le_mul_outerBoundU2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (g_w : ℂ) (X : Ω → ℂ)
    {P₂i : Fin n → ℝ} {P₁ P₂ σ : ℝ} (hP₂i : ∀ i, 0 ≤ P₂i i)
    (havg : (∑ i : Fin n, P₂i i) / (n : ℝ) ≤ P₂)
    (hgain_int : Integrable (fun ω ↦ effectiveGainSq g_w (X ω)) P)
    (hint_i : ∀ i : Fin n,
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_w (X ω) * P₂i i / (2 * σ ^ 2))) P)
    (hint_bar :
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_w (X ω) * P₂ / (2 * σ ^ 2))) P)
    (hgain_le : (∫ ω, effectiveGainSq g_w (X ω) ∂P) ≤ quadGainFactor2 g_w P₁) :
    (∑ i : Fin n,
        ∫ ω, Real.logb 2 (1 + effectiveGainSq g_w (X ω) * P₂i i / (2 * σ ^ 2)) ∂P) ≤
      (n : ℝ) * outerBoundU2 g_w P₁ P₂ σ := by
  rw [outerBoundU2_eq_outerBoundU1]
  exact sum_expect_logb_effectiveGain_le_mul_outerBoundU1 hn g_w X hP₂i havg hgain_int
    hint_i hint_bar hgain_le

/-- Appendix A sum-rate multi-symbol bound: when per-symbol trace terms are nonnegative and
dominated by $\mathrm{quadGainFactor4}(g_{(x)}, P_2) P_1 + \mathrm{quadGainFactor4}(g_{(w)}, P_1)
P_2$, the sum over $i \in \mathrm{Fin}\,n$ is at most $n U_{\mathrm{sum}}$. -/
theorem sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum {n : ℕ} (g_x g_w : ℂ)
    {P₁i P₂i : Fin n → ℝ} {P₁ P₂ σ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : σ ≠ 0)
    (h_nonneg : ∀ i : Fin n,
      0 ≤ quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i)
    (h_le : ∀ i : Fin n,
      quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i ≤
        quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) :
    (∑ i : Fin n,
        2 * Real.logb 2
          (1 + (quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i) /
            (4 * σ ^ 2))) ≤
      (n : ℝ) * outerBoundUSum g_x g_w P₁ P₂ σ := by
  rw [outerBoundUSum_eq_quadGainFactor4 hP₁ hP₂ hσ]
  have hsum :
      (∑ i : Fin n, 2 * Real.logb 2
          (1 + (quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i) /
            (4 * σ ^ 2))) ≤
        ∑ _i : Fin n, 2 * Real.logb 2
          (1 + (quadGainFactor4 g_x P₂ * P₁ + quadGainFactor4 g_w P₁ * P₂) / (4 * σ ^ 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0 : 0 ≤ (quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i) /
        (4 * σ ^ 2) := div_nonneg (h_nonneg i) (by positivity)
    have hle := div_le_div_of_nonneg_right (h_le i) (show (0 : ℝ) ≤ 4 * σ ^ 2 by positivity)
    exact mul_le_mul_of_nonneg_left (monotoneOn_logb_one_add h0 (h0.trans hle) hle) (by norm_num)
  simpa [Finset.sum_const, nsmul_eq_mul] using hsum

private lemma quadGainFactor4_mono_of_re_nonneg {g : ℂ} {a b : ℝ}
    (hg : 0 ≤ g.re) (ha : 0 ≤ a) (hab : a ≤ b) :
    quadGainFactor4 g a ≤ quadGainFactor4 g b := by
  simp only [quadGainFactor4_def]
  have h1 := mul_le_mul_of_nonneg_left hab (show 0 ≤ 2 * g.re by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2)
    (show 0 ≤ 4 * ‖g‖ ^ 2 by positivity)
  linarith

/-- When $0 \le P_{1i} \le P_1$, $0 \le P_{2i} \le P_2$, $g_{(x)}^R \ge 0$, and $g_{(w)}^R \ge 0$,
the Appendix A sum-rate multi-symbol sum is bounded above by $n U_{\mathrm{sum}}$. -/
theorem sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum_of_le {n : ℕ} (g_x g_w : ℂ)
    {P₁i P₂i : Fin n → ℝ} {P₁ P₂ σ : ℝ}
    (hP₁i : ∀ i, 0 ≤ P₁i i) (hP₂i : ∀ i, 0 ≤ P₂i i)
    (hP₁_le : ∀ i, P₁i i ≤ P₁) (hP₂_le : ∀ i, P₂i i ≤ P₂)
    (hgx : 0 ≤ g_x.re) (hgw : 0 ≤ g_w.re) (hσ : σ ≠ 0) :
    (∑ i : Fin n,
        2 * Real.logb 2
          (1 + (quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i) /
            (4 * σ ^ 2))) ≤
      (n : ℝ) * outerBoundUSum g_x g_w P₁ P₂ σ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have i0 : Fin n := ⟨0, hn⟩
    refine sum_two_logb_quadGainFactor4_le_mul_outerBoundUSum g_x g_w
      (le_trans (hP₁i i0) (hP₁_le i0)) (le_trans (hP₂i i0) (hP₂_le i0)) hσ
      (fun i ↦ add_nonneg (mul_nonneg (quadGainFactor4_nonneg _ _) (hP₁i i))
        (mul_nonneg (quadGainFactor4_nonneg _ _) (hP₂i i)))
      (fun i ↦ add_le_add
        (mul_le_mul (quadGainFactor4_mono_of_re_nonneg hgx (hP₂i i) (hP₂_le i))
          (hP₁_le i) (hP₁i i) (quadGainFactor4_nonneg g_x P₂))
        (mul_le_mul (quadGainFactor4_mono_of_re_nonneg hgw (hP₁i i) (hP₁_le i))
          (hP₂_le i) (hP₂i i) (quadGainFactor4_nonneg g_w P₁)))

/-! ### General Arbitrary-Moment Outer Bound and Appendix A Errata Counterexamples -/

/-- Expected effective gain factor $1 + 2 g^R m_2 + |g|^2 m_4$ of a symbol whose interferer has
second moment $m_2 = \mathbb{E}[|W|^2]$ and fourth moment $m_4 = \mathbb{E}[|W|^4]$. -/
def generalMomentGain (g : ℂ) (m₂ m₄ : ℝ) : ℝ :=
  1 + 2 * g.re * m₂ + ‖g‖ ^ 2 * m₄

/-- Definitional unfolding of `generalMomentGain`. -/
theorem generalMomentGain_def (g : ℂ) (m₂ m₄ : ℝ) :
    generalMomentGain g m₂ m₄ = 1 + 2 * g.re * m₂ + ‖g‖ ^ 2 * m₄ := by rfl

/-- When $m_2 = P$ and $m_4 = 2 P^2$, `generalMomentGain` reduces to `quadGainFactor2`. -/
@[simp, grind =]
theorem generalMomentGain_gaussian (g : ℂ) (P : ℝ) :
    generalMomentGain g P (2 * P ^ 2) = quadGainFactor2 g P := by
  rw [generalMomentGain_def, quadGainFactor2_def]; ring

/-- When $m_2 = P$ and $m_4 = 4 P^2$, `generalMomentGain` reduces to `quadGainFactor4`. -/
@[simp, grind =]
theorem generalMomentGain_four_sq (g : ℂ) (P : ℝ) :
    generalMomentGain g P (4 * P ^ 2) = quadGainFactor4 g P := by
  rw [generalMomentGain_def, quadGainFactor4_def]; ring

/-- By Cauchy–Schwarz ($m_4 \ge m_2^2$), `generalMomentGain g m₂ m₄` is nonnegative. -/
theorem generalMomentGain_nonneg_of_sq_le (g : ℂ) {m₂ m₄ : ℝ} (hcs : m₂ ^ 2 ≤ m₄) :
    0 ≤ generalMomentGain g m₂ m₄ := by
  rw [generalMomentGain_def]
  have hg : ‖g‖ ^ 2 = g.re ^ 2 + g.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 := mul_le_mul_of_nonneg_left hcs (sq_nonneg ‖g‖)
  nlinarith [sq_nonneg (1 + g.re * m₂), sq_nonneg (g.im * m₂)]

/-- General multi-letter user-1 rate upper bound for arbitrary per-symbol signal powers $P_{1i}$
and interferer second/fourth moments $(m_{2,i}^{(w)}, m_{4,i}^{(w)})$. -/
def generalMomentU1 (n : ℕ) (g_x : ℂ) (P₁i m₂w m₄w : Fin n → ℝ) (σ : ℝ) : ℝ :=
  Real.logb 2
    (1 + ((∑ i : Fin n, generalMomentGain g_x (m₂w i) (m₄w i) * P₁i i) / (n : ℝ)) / (2 * σ ^ 2))

/-- Definitional unfolding of `generalMomentU1`. -/
theorem generalMomentU1_def (n : ℕ) (g_x : ℂ) (P₁i m₂w m₄w : Fin n → ℝ) (σ : ℝ) :
    generalMomentU1 n g_x P₁i m₂w m₄w σ =
      Real.logb 2 (1 + ((∑ i : Fin n, generalMomentGain g_x (m₂w i) (m₄w i) * P₁i i) /
        (n : ℝ)) / (2 * σ ^ 2)) := by rfl

/-- General multi-letter user-2 rate upper bound for arbitrary per-symbol signal powers $P_{2i}$
and interferer second/fourth moments $(m_{2,i}^{(x)}, m_{4,i}^{(x)})$. -/
def generalMomentU2 (n : ℕ) (g_w : ℂ) (P₂i m₂x m₄x : Fin n → ℝ) (σ : ℝ) : ℝ :=
  Real.logb 2
    (1 + ((∑ i : Fin n, generalMomentGain g_w (m₂x i) (m₄x i) * P₂i i) / (n : ℝ)) / (2 * σ ^ 2))

/-- Definitional unfolding of `generalMomentU2`. -/
theorem generalMomentU2_def (n : ℕ) (g_w : ℂ) (P₂i m₂x m₄x : Fin n → ℝ) (σ : ℝ) :
    generalMomentU2 n g_w P₂i m₂x m₄x σ =
      Real.logb 2 (1 + ((∑ i : Fin n, generalMomentGain g_w (m₂x i) (m₄x i) * P₂i i) /
        (n : ℝ)) / (2 * σ ^ 2)) := by rfl

/-- General multi-letter sum-rate upper bound for arbitrary per-symbol signal powers
$(P_{1i}, P_{2i})$ and interferer second/fourth moments. -/
def generalMomentUSum (n : ℕ) (g_x g_w : ℂ)
    (P₁i P₂i m₂w m₄w m₂x m₄x : Fin n → ℝ) (σ : ℝ) : ℝ :=
  2 * Real.logb 2
    (1 + ((∑ i : Fin n, (generalMomentGain g_x (m₂w i) (m₄w i) * P₁i i +
      generalMomentGain g_w (m₂x i) (m₄x i) * P₂i i)) / (n : ℝ)) / (4 * σ ^ 2))

/-- Definitional unfolding of `generalMomentUSum`. -/
theorem generalMomentUSum_def (n : ℕ) (g_x g_w : ℂ)
    (P₁i P₂i m₂w m₄w m₂x m₄x : Fin n → ℝ) (σ : ℝ) :
    generalMomentUSum n g_x g_w P₁i P₂i m₂w m₄w m₂x m₄x σ =
      2 * Real.logb 2 (1 + ((∑ i : Fin n, (generalMomentGain g_x (m₂w i) (m₄w i) * P₁i i +
        generalMomentGain g_w (m₂x i) (m₄x i) * P₂i i)) / (n : ℝ)) / (4 * σ ^ 2)) := by rfl

private lemma sum_expect_logb_le_mul_generalMomentU1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (g : ℂ)
    (W : Fin n → Ω → ℂ) {Pi m₂ m₄ : Fin n → ℝ} {σ : ℝ} (hPi : ∀ i, 0 ≤ Pi i)
    (hm2 : ∀ i, Integrable (fun ω ↦ ‖W i ω‖ ^ 2) P)
    (hm4 : ∀ i, Integrable (fun ω ↦ ‖W i ω‖ ^ 4) P)
    (hE2 : ∀ i, (∫ ω, ‖W i ω‖ ^ 2 ∂P) = m₂ i) (hE4 : ∀ i, (∫ ω, ‖W i ω‖ ^ 4 ∂P) = m₄ i)
    (hlog : ∀ i,
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g (W i ω) * Pi i / (2 * σ ^ 2))) P) :
    (∑ i : Fin n,
        ∫ ω, Real.logb 2 (1 + effectiveGainSq g (W i ω) * Pi i / (2 * σ ^ 2)) ∂P) ≤
      (n : ℝ) * generalMomentU1 n g Pi m₂ m₄ σ := by
  have hgain_eq : ∀ i,
      (∫ ω, effectiveGainSq g (W i ω) ∂P) = generalMomentGain g (m₂ i) (m₄ i) := fun i ↦ by
    rw [integral_effectiveGainSq g (hm2 i) (hm4 i), hE2 i, hE4 i, generalMomentGain_def]
  have hgain_nonneg : ∀ i, 0 ≤ generalMomentGain g (m₂ i) (m₄ i) := fun i ↦ by
    rw [← hgain_eq i]; exact integral_nonneg fun ω ↦ effectiveGainSq_nonneg g (W i ω)
  have hstep1 :
      (∑ i : Fin n, ∫ ω, Real.logb 2 (1 + effectiveGainSq g (W i ω) * Pi i / (2 * σ ^ 2)) ∂P) ≤
        ∑ i : Fin n, Real.logb 2 (1 + generalMomentGain g (m₂ i) (m₄ i) * Pi i / (2 * σ ^ 2)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgain_int : Integrable (fun ω ↦ effectiveGainSq g (W i ω)) P := by
      simp only [effectiveGainSq_def]
      exact ((integrable_const 1).add ((hm2 i).const_mul (2 * g.re))).add
        ((hm4 i).const_mul (‖g‖ ^ 2))
    have hle := integral_logb_one_add_le
      (fun ω ↦ by have := effectiveGainSq_nonneg g (W i ω); have := hPi i; positivity)
      ((hgain_int.mul_const (Pi i)).div_const (2 * σ ^ 2)) (hlog i)
    rwa [integral_div, integral_mul_const, hgain_eq i] at hle
  refine hstep1.trans ?_
  rw [generalMomentU1_def]
  refine sum_logb_one_add_le_of_avg_le hn
    (fun i ↦ by have := hgain_nonneg i; have := hPi i; positivity) ?_
  rw [← Finset.sum_div, div_right_comm]

/-- Unconditional arbitrary-moment repair of the multi-symbol single-letterization step: without
assuming time-invariant powers, stationarity, or circular-Gaussian fourth moments, applying
expectation Jensen per symbol followed by finite-sum Jensen bounds the user-1, user-2, and
sum-rate multi-letter sums by $n \cdot \mathrm{generalMomentU1}$,
$n \cdot \mathrm{generalMomentU2}$, and $n \cdot \mathrm{generalMomentUSum}$. -/
theorem general_moment_outer_bound_wdm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (g_x g_w : ℂ)
    (X W : Fin n → Ω → ℂ) {P₁i P₂i m₂w m₄w m₂x m₄x : Fin n → ℝ} {σ : ℝ}
    (hP₁i : ∀ i, 0 ≤ P₁i i) (hP₂i : ∀ i, 0 ≤ P₂i i)
    (hm2w : ∀ i, Integrable (fun ω ↦ ‖W i ω‖ ^ 2) P)
    (hm4w : ∀ i, Integrable (fun ω ↦ ‖W i ω‖ ^ 4) P)
    (hm2x : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P)
    (hm4x : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 4) P)
    (hEw2 : ∀ i, (∫ ω, ‖W i ω‖ ^ 2 ∂P) = m₂w i) (hEw4 : ∀ i, (∫ ω, ‖W i ω‖ ^ 4 ∂P) = m₄w i)
    (hEx2 : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂P) = m₂x i) (hEx4 : ∀ i, (∫ ω, ‖X i ω‖ ^ 4 ∂P) = m₄x i)
    (hlog_u1 : ∀ i,
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_x (W i ω) * P₁i i / (2 * σ ^ 2))) P)
    (hlog_u2 : ∀ i,
      Integrable (fun ω ↦ Real.logb 2 (1 + effectiveGainSq g_w (X i ω) * P₂i i / (2 * σ ^ 2))) P) :
    (∑ i : Fin n,
        ∫ ω, Real.logb 2 (1 + effectiveGainSq g_x (W i ω) * P₁i i / (2 * σ ^ 2)) ∂P) ≤
      (n : ℝ) * generalMomentU1 n g_x P₁i m₂w m₄w σ ∧
    (∑ i : Fin n,
        ∫ ω, Real.logb 2 (1 + effectiveGainSq g_w (X i ω) * P₂i i / (2 * σ ^ 2)) ∂P) ≤
      (n : ℝ) * generalMomentU2 n g_w P₂i m₂x m₄x σ ∧
    (∑ i : Fin n,
        2 * Real.logb 2
          (1 + (generalMomentGain g_x (m₂w i) (m₄w i) * P₁i i +
            generalMomentGain g_w (m₂x i) (m₄x i) * P₂i i) / (4 * σ ^ 2))) ≤
      (n : ℝ) * generalMomentUSum n g_x g_w P₁i P₂i m₂w m₄w m₂x m₄x σ := by
  refine ⟨sum_expect_logb_le_mul_generalMomentU1 hn g_x W hP₁i hm2w hm4w hEw2 hEw4 hlog_u1,
    sum_expect_logb_le_mul_generalMomentU1 hn g_w X hP₂i hm2x hm4x hEx2 hEx4 hlog_u2, ?_⟩
  have hw : ∀ i, 0 ≤ generalMomentGain g_x (m₂w i) (m₄w i) := fun i ↦ by
    rw [generalMomentGain_def, ← hEw2 i, ← hEw4 i, ← integral_effectiveGainSq g_x (hm2w i) (hm4w i)]
    exact integral_nonneg fun ω ↦ effectiveGainSq_nonneg g_x (W i ω)
  have hx : ∀ i, 0 ≤ generalMomentGain g_w (m₂x i) (m₄x i) := fun i ↦ by
    rw [generalMomentGain_def, ← hEx2 i, ← hEx4 i, ← integral_effectiveGainSq g_w (hm2x i) (hm4x i)]
    exact integral_nonneg fun ω ↦ effectiveGainSq_nonneg g_w (X i ω)
  rw [generalMomentUSum_def, ← Finset.mul_sum, mul_left_comm (n : ℝ) 2]
  refine mul_le_mul_of_nonneg_left (sum_logb_one_add_le_of_avg_le hn
    (fun i ↦ by have := hw i; have := hx i; have := hP₁i i; have := hP₂i i; positivity) ?_)
    (by norm_num)
  rw [← Finset.sum_div, div_right_comm]

/-- Counterexample to the unstated fourth-moment assumption in the single-user averaging step: a
two-point super-Gaussian interferer ($w_1 = 2$ with probability $1/4$, $w_2 = 0$ with probability
$3/4$) satisfies the mean power constraint with equality yet has fourth moment $4 P_2^2 > 2 P_2^2$
and makes the expected single-user rate term strictly exceed $U_1$. -/
theorem errata_eq18_fourth_moment_counterexample :
    ∃ (g_x : ℂ) (P₁ P₂ σ p : ℝ) (w₁ w₂ : ℂ),
      g_x ≠ 0 ∧ 0 < P₁ ∧ 0 < P₂ ∧ 0 < σ ∧ 0 < p ∧ p < 1 ∧
      p * ‖w₁‖ ^ 2 + (1 - p) * ‖w₂‖ ^ 2 = P₂ ∧
      2 * P₂ ^ 2 < p * ‖w₁‖ ^ 4 + (1 - p) * ‖w₂‖ ^ 4 ∧
      outerBoundU1 g_x P₁ P₂ σ <
        p * Real.logb 2 (1 + effectiveGainSq g_x w₁ * P₁ / (2 * σ ^ 2)) +
          (1 - p) * Real.logb 2 (1 + effectiveGainSq g_x w₂ * P₁ / (2 * σ ^ 2)) := by
  refine ⟨1, 1 / 50, 1, 1, 1 / 4, 2, 0,
    one_ne_zero, by norm_num, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hgain1 : effectiveGainSq 1 2 * (1 / 50) / (2 * 1 ^ 2) = (1 : ℝ) / 4 := by
    rw [effectiveGainSq_def]; norm_num
  have hgain2 : effectiveGainSq 1 0 * (1 / 50) / (2 * 1 ^ 2) = (1 : ℝ) / 100 := by
    rw [effectiveGainSq_def]; norm_num
  have hquad : quadGainFactor2 1 1 * (1 / 50) / (2 * 1 ^ 2) = (1 : ℝ) / 20 := by
    rw [quadGainFactor2_def]; norm_num
  rw [outerBoundU1_def, hgain1, hgain2, hquad]
  have hU1 := (div_le_logb_one_add_and_le_div (u := (1 : ℝ) / 20) (by norm_num)).2
  have h1 := (div_le_logb_one_add_and_le_div (u := (1 : ℝ) / 4) (by norm_num)).1
  have h2 : 0 < Real.logb 2 (1 + (1 : ℝ) / 100) := Real.logb_pos one_lt_two (by norm_num)
  linarith [show ((1 : ℝ) / 20) / Real.log 2 = 1 / (20 * Real.log 2) by ring,
    show ((1 : ℝ) / 4) / ((1 + 1 / 4) * Real.log 2) = 1 / (5 * Real.log 2) by ring,
    show (1 : ℝ) / 4 * (1 / (5 * Real.log 2)) = 1 / (20 * Real.log 2) by ring]

/-- Counterexample to the single-user averaging step when $g_{(x)}^R + |g_{(x)}|^2 P_2 < 0$: a
zero-power interferer $w = 0$ satisfies $|w|^2 \le P_2$ yet makes the rate expression strictly
exceed $U_1$. -/
theorem errata_eq18_neg_gain_zero_interferer_counterexample :
    ∃ (g_x : ℂ) (P₁ P₂ σ : ℝ) (w : ℂ),
      g_x ≠ 0 ∧ 0 < P₁ ∧ 0 < P₂ ∧ 0 < σ ∧
      g_x.re + ‖g_x‖ ^ 2 * P₂ < 0 ∧
      ‖w‖ ^ 2 ≤ P₂ ∧
      outerBoundU1 g_x P₁ P₂ σ <
        Real.logb 2 (1 + effectiveGainSq g_x w * P₁ / (2 * σ ^ 2)) := by
  have hnorm : ‖(-1 / 2 : ℂ)‖ ^ 2 = (1 : ℝ) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  refine ⟨-1 / 2, 2, 1, 1, 0, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    by rw [hnorm]; norm_num, by norm_num, ?_⟩
  rw [outerBoundU1_def, quadGainFactor2_def, effectiveGainSq_def, hnorm]
  exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)

/-- Counterexample to the time-varying symbol-power sum-rate averaging step in Appendix A,
Equation (22): correlated time-varying powers $(P_{1,0}, P_{2,0}) = (2, 2)$ and
$(P_{1,1}, P_{2,1}) = (0, 0)$ satisfy the block-average constraints with equality yet make the
multi-symbol sum $2 \log_2(22)$ strictly exceed $2 U_{\mathrm{sum}} = 2 \log_2(81/4)$. -/
theorem errata_eq22_time_varying_power_counterexample :
    ∃ (g_x g_w : ℂ) (P₁ P₂ σ : ℝ) (P₁i P₂i : Fin 2 → ℝ),
      g_x ≠ 0 ∧ g_w ≠ 0 ∧ 0 < P₁ ∧ 0 < P₂ ∧ 0 < σ ∧
      (∀ i, 0 ≤ P₁i i) ∧ (∀ i, 0 ≤ P₂i i) ∧
      (∑ i : Fin 2, P₁i i) / (2 : ℝ) = P₁ ∧
      (∑ i : Fin 2, P₂i i) / (2 : ℝ) = P₂ ∧
      (2 : ℝ) * outerBoundUSum g_x g_w P₁ P₂ σ <
        ∑ i : Fin 2,
          2 * Real.logb 2
            (1 + (quadGainFactor4 g_x (P₂i i) * P₁i i + quadGainFactor4 g_w (P₁i i) * P₂i i) /
              (4 * σ ^ 2)) := by
  refine ⟨1, 1, 1, 1, 1, ![2, 0], ![2, 0],
    one_ne_zero, one_ne_zero, zero_lt_one, zero_lt_one, zero_lt_one,
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.sum_univ_two]; norm_num, by rw [Fin.sum_univ_two]; norm_num, ?_⟩
  rw [outerBoundUSum_eq_quadGainFactor4 zero_le_one zero_le_one one_ne_zero, Fin.sum_univ_two]
  simp only [quadGainFactor4_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num only [Complex.one_re, norm_one, one_pow, mul_one, mul_zero, zero_pow, add_zero,
    zero_div, Real.logb_one]
  have hlog : Real.logb 2 (81 / 4) = 2 * Real.logb 2 (9 / 2) := by
    rw [show (81 : ℝ) / 4 = ((9 : ℝ) / 2) ^ (2 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat]
  have hlt : Real.logb 2 (81 / 4) < Real.logb 2 22 :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  linarith

end

end Papers.arxiv_2105_14964
