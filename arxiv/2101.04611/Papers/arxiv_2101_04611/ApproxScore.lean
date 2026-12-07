module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiandong Wang, Panpan Zhang, "Directed
   Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms",
   arXiv:2101.04611 (v2), https://arxiv.org/abs/2101.04611. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2101_04611.DegreeCounts
public import Papers.arxiv_2101_04611.ExpectedDegreeCounts
public import Papers.arxiv_2101_04611.LimitDistribution
public import Papers.arxiv_2101_04611.Model
public import Papers.arxiv_2101_04611.ScoreEquations
public import Papers.arxiv_2101_04611.VertexProcess

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 Approximate Score Equations, Stationary Limits, and Asymptotic Validity

This module formalizes the degree-tail approximate score equations from Section 4.1
(Equations (13) and (14), lines 697–735) of Wang and Zhang (`arXiv:2101.04611v2`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04611».tsum_inDegGtCount_div_eq_sum_range`,
  `Papers.«arxiv-2101.04611».tsum_outDegGtCount_div_eq_sum_range`: finite-support reduction of
  the infinite degree-tail series $\sum_{m=0}^{\infty} \frac{N_{>m}(n)/n}{m + \tilde{\delta}}$
  along any HRN trajectory.
* `Papers.«arxiv-2101.04611».approxScoreDeltaInPrinted`,
  `Papers.«arxiv-2101.04611».approxScoreDeltaOutPrinted`: verbatim printed approximate score
  residuals from Equations (13) and (14) (which omit the factor $p$ on the second right-hand term
  after dropping $1/p$ on line 699).
* `Papers.«arxiv-2101.04611».approxScoreDeltaIn`,
  `Papers.«arxiv-2101.04611».approxScoreDeltaOut`: corrected approximate score residuals retaining
  the factor $p$ from the score decomposition on lines 671–675.
* `Papers.«arxiv-2101.04611».limitDegreeProbInGt`,
  `Papers.«arxiv-2101.04611».limitDegreeProbOutGt`,
  `Papers.«arxiv-2101.04611».stationaryApproxScoreIn_eq`,
  `Papers.«arxiv-2101.04611».stationaryApproxScoreOut_eq`: stationary tail degree probabilities
  $\tilde{\psi}_{>m}^{\mathrm{in}}, \tilde{\psi}_{>m}^{\mathrm{out}}$ and exact evaluation of
  their shifted reciprocal series against the corrected approximate score right-hand sides.
* `Papers.«arxiv-2101.04611».tendstoInMeasure_approxScoreDeltaIn_zero`,
  `Papers.«arxiv-2101.04611».tendstoInMeasure_approxScoreDeltaOut_zero`: convergence in
  probability to $0$ of the corrected approximate score residuals along `hrnPathLaw θ`.
* `Papers.«arxiv-2101.04611».not_tendstoInMeasure_approxScoreDeltaInPrinted_zero`,
  `Papers.«arxiv-2101.04611».not_tendstoInMeasure_approxScoreDeltaInPrinted_benchmarkParams_zero`,
  `Papers.«arxiv-2101.04611».not_tendstoInMeasure_approxScoreDeltaOutPrinted_zero`,
  `Papers.«arxiv-2101.04611».not_tendstoInMeasure_approxScoreDeltaOutPrinted_benchmarkParams_zero`:
  non-convergence in probability to $0$ of the verbatim printed residuals whenever $p \in (0, 1)$,
  witnessed concretely on `benchmarkParams`.
* `Papers.«arxiv-2101.04611».approxScoreP`,
  `Papers.«arxiv-2101.04611».approxScoreP_eq_zero_of_approxScoreEqs`,
  `Papers.«arxiv-2101.04611».approxScoreP_eq_neg_one_sub_p_mul_of_printed`,
  `Papers.«arxiv-2101.04611».approxScoreP_eq_of_printedApproxScoreEqs`,
  `Papers.«arxiv-2101.04611».approxScoreP_eq_linear_comb`,
  `Papers.«arxiv-2101.04611».tendstoInMeasure_approxScoreP_zero`: exact algebraic analysis
  of the approximate $p$-score equation, showing that the corrected system yields `0 = 0`
  identically for all $\bm{\theta}$ (leaving $p$ undetermined) and converges in probability to
  $0$, whereas the printed missing-$p$ system reduces to $-(1 - p)(1 + \beta)/p^2 = 0$ and
  artificially forces $p = 1$.
* `Papers.«arxiv-2101.04611».scoreDeltaIn_div_sub_approxScoreDeltaIn_tendsto_zero_ae`,
  `Papers.«arxiv-2101.04611».tendstoInMeasure_scoreDeltaIn_div_zero`,
  `Papers.«arxiv-2101.04611».scoreDeltaOut_div_sub_approxScoreDeltaOut_tendsto_zero_ae`,
  `Papers.«arxiv-2101.04611».tendstoInMeasure_scoreDeltaOut_div_zero`,
  `Papers.«arxiv-2101.04611».scoreP_div_sub_approxScoreP_tendsto_zero_ae`,
  `Papers.«arxiv-2101.04611».tendstoInMeasure_scoreP_div_zero`: exact-to-approximate score
  bridge theorems proving that $\frac{1}{n}\nabla_{\bm{\theta}} \log L(\bm{\theta} \mid
  \mathbf{E})$ agrees asymptotically with the corrected approximate score residuals almost surely
  and converges in probability to $0$ along `hrnPathLaw θ`.

## Source correspondence

* Section 4.1 (score decomposition, Equations (13) and (14), and the $p$-score discussion,
  lines 663–735) in `HRN-arxiv.tex` (`arXiv:2101.04611v2`).

## Source discrepancies

* In `HRN-arxiv.tex` (`arXiv:2101.04611v2`), Section 4.1, lines
  699–722, the factor $1/p$ from the score decomposition on lines 671–675 is omitted when passing
  to the approximate score equations Equation (13) (line 709) and Equation (14) (line 719). As a
  consequence:
  1. For any $0 < p < 1$, the verbatim printed residuals `approxScoreDeltaInPrinted` and
     `approxScoreDeltaOutPrinted` fail to converge in probability to $0$
     (`not_tendstoInMeasure_approxScoreDeltaInPrinted_zero`), whereas the corrected residuals
     `approxScoreDeltaIn` and `approxScoreDeltaOut` with factor $p$ converge in probability to $0$
     (`tendstoInMeasure_approxScoreDeltaIn_zero`, `tendstoInMeasure_approxScoreDeltaOut_zero`).
  2. Substituting the printed equations into the approximate $p$-score `approxScoreP` yields
     $-(1 - p)(1 + \beta)/p^2 = 0$ and forces $p = 1$
     (`approxScoreP_eq_of_printedApproxScoreEqs`), whereas substituting the corrected equations
     yields `approxScoreP θ s n = 0` identically for all $\bm{\theta}$
     (`approxScoreP_eq_zero_of_approxScoreEqs`), showing that the $p = 1$ collapse reported on
     lines 725–732 is an artifact of the missing $p$ factor.
-/

public section

namespace Papers.arxiv_2101_04611

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

/-! ### Finite-Support Reduction of Empirical Degree-Tail Series -/

/-- Along any HRN trajectory, the infinite series $\sum_{m=0}^\infty
\frac{N_{>m}^{\mathrm{in}}(n)/n}{m + \tilde{\delta}_{\mathrm{in}}}$ agrees identically with the
finite sum over `0 ≤ m ≤ n`. -/
theorem tsum_inDegGtCount_div_eq_sum_range (θ : HRNParams) {ω : ℕ → HRNState}
    (hω : IsHRNTraj ω) (n : ℕ) :
    (∑' m : ℕ, (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) =
      ∑ m ∈ Finset.range (n + 1),
        (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn) := by
  refine tsum_eq_sum fun m hm => ?_
  have hge : (ω n).edges.length ≤ m := by
    rw [hω.edges_length n]
    simp only [Finset.mem_range, not_lt] at hm
    exact hm
  simp [(ω n).inDegGtCount_eq_zero_of_ge hge]

/-- Along any HRN trajectory, the infinite series $\sum_{m=0}^\infty
\frac{N_{>m}^{\mathrm{out}}(n)/n}{m + \tilde{\delta}_{\mathrm{out}}}$ agrees identically with the
finite sum over `0 ≤ m ≤ n`. -/
theorem tsum_outDegGtCount_div_eq_sum_range (θ : HRNParams) {ω : ℕ → HRNState}
    (hω : IsHRNTraj ω) (n : ℕ) :
    (∑' m : ℕ, (((ω n).outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut)) =
      ∑ m ∈ Finset.range (n + 1),
        (((ω n).outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut) := by
  refine tsum_eq_sum fun m hm => ?_
  have hge : (ω n).edges.length ≤ m := by
    rw [hω.edges_length n]
    simp only [Finset.mem_range, not_lt] at hm
    exact hm
  simp [(ω n).outDegGtCount_eq_zero_of_ge hge]

/-! ### Printed and Corrected Approximate Score Residuals -/

/-- Verbatim printed approximate score residual for $\delta_{\mathrm{in}}$ from Equation (13)
(`HRN-arxiv.tex`, line 709), which omits the factor $p$ on the second right-hand term. -/
def approxScoreDeltaInPrinted (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (∑' m : ℕ, ((s.inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
    (θ.gamma / θ.tildeDeltaIn +
      (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta)))

/-- Verbatim printed approximate score residual for $\delta_{\mathrm{out}}$ from Equation (14)
(`HRN-arxiv.tex`, line 719), which omits the factor $p$ on the second right-hand term. -/
def approxScoreDeltaOutPrinted (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (∑' m : ℕ, ((s.outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut)) -
    (θ.alpha / θ.tildeDeltaOut +
      (θ.beta + θ.gamma) * (1 - θ.beta) / (1 + θ.deltaOut * (1 - θ.beta)))

/-- Corrected approximate score residual for $\delta_{\mathrm{in}}$, retaining the factor $p$ from
the score decomposition (`HRN-arxiv.tex`, lines 671–675):
$$\sum_{m=0}^{\infty} \frac{N_{>m}^{\mathrm{in}}(n)/n}{m + \tilde{\delta}_{\mathrm{in}}}
- \left(\frac{\gamma}{\tilde{\delta}_{\mathrm{in}}} +
\frac{p(\alpha + \beta)(1 - \beta)}{1 + \delta_{\mathrm{in}}(1 - \beta)}\right).$$ -/
def approxScoreDeltaIn (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (∑' m : ℕ, ((s.inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
    (θ.gamma / θ.tildeDeltaIn +
      θ.p * (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta)))

/-- Corrected approximate score residual for $\delta_{\mathrm{out}}$, retaining the factor $p$ from
the score decomposition:
$$\sum_{m=0}^{\infty} \frac{N_{>m}^{\mathrm{out}}(n)/n}{m + \tilde{\delta}_{\mathrm{out}}}
- \left(\frac{\alpha}{\tilde{\delta}_{\mathrm{out}}} +
\frac{p(\beta + \gamma)(1 - \beta)}{1 + \delta_{\mathrm{out}}(1 - \beta)}\right).$$ -/
def approxScoreDeltaOut (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (∑' m : ℕ, ((s.outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut)) -
    (θ.alpha / θ.tildeDeltaOut +
      θ.p * (θ.beta + θ.gamma) * (1 - θ.beta) / (1 + θ.deltaOut * (1 - θ.beta)))

/-- In/out parameter duality transforms `approxScoreDeltaIn` into `approxScoreDeltaOut`. -/
theorem approxScoreDeltaOut_eq_swapInOut (θ : HRNParams) (s : HRNState) (n : ℕ) :
    approxScoreDeltaOut θ s n = approxScoreDeltaIn θ.swapInOut s.reverse n := by
  simp only [approxScoreDeltaOut, approxScoreDeltaIn, HRNState.inDegGtCount_reverse,
    ← θ.tildeDeltaOut_eq_swapInOut, θ.swapInOut_gamma, θ.swapInOut_p, θ.swapInOut_alpha,
    θ.swapInOut_beta, θ.swapInOut_deltaIn]
  ring

/-- Exact constant discrepancy between `approxScoreDeltaIn` and `approxScoreDeltaInPrinted`. -/
theorem approxScoreDeltaIn_sub_printed (θ : HRNParams) (s : HRNState) (n : ℕ) :
    approxScoreDeltaIn θ s n - approxScoreDeltaInPrinted θ s n =
      (1 - θ.p) * (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta)) := by
  dsimp only [approxScoreDeltaIn, approxScoreDeltaInPrinted]
  ring

/-- Exact constant discrepancy between `approxScoreDeltaOut` and `approxScoreDeltaOutPrinted`. -/
theorem approxScoreDeltaOut_sub_printed (θ : HRNParams) (s : HRNState) (n : ℕ) :
    approxScoreDeltaOut θ s n - approxScoreDeltaOutPrinted θ s n =
      (1 - θ.p) * (θ.beta + θ.gamma) * (1 - θ.beta) / (1 + θ.deltaOut * (1 - θ.beta)) := by
  dsimp only [approxScoreDeltaOut, approxScoreDeltaOutPrinted]
  ring

/-! ### Stationary Tail Degree Probabilities and Exact Stationary Identities -/

/-- Stationary tail in-degree proportion
$\tilde{\psi}_{>m}^{\mathrm{in}} = \sum_{k > m} \tilde{\psi}_k^{\mathrm{in}}$. -/
def limitDegreeProbInGt (θ : HRNParams) (m : ℕ) : ℝ :=
  ∑' j : ℕ, limitDegreeProbIn θ (m + 1 + j)

/-- Stationary tail out-degree proportion
$\tilde{\psi}_{>m}^{\mathrm{out}} = \sum_{k > m} \tilde{\psi}_k^{\mathrm{out}}$. -/
def limitDegreeProbOutGt (θ : HRNParams) (m : ℕ) : ℝ :=
  ∑' j : ℕ, limitDegreeProbOut θ (m + 1 + j)

/-- In/out parameter duality transforms `limitDegreeProbInGt` into `limitDegreeProbOutGt`. -/
theorem limitDegreeProbOutGt_eq_swapInOut (θ : HRNParams) (m : ℕ) :
    limitDegreeProbOutGt θ m = limitDegreeProbInGt θ.swapInOut m := by
  simp only [limitDegreeProbOutGt, limitDegreeProbInGt, limitDegreeProbOut_eq_swapInOut]

/-- Nonnegativity of `limitDegreeProbInGt θ m`. -/
theorem limitDegreeProbInGt_nonneg (θ : HRNParams) (hp : 0 < θ.p) (hab : 0 < θ.alpha + θ.beta)
    (hβ : θ.beta < 1) (m : ℕ) : 0 ≤ limitDegreeProbInGt θ m :=
  tsum_nonneg fun j => limitDegreeProbIn_nonneg θ hp hab hβ (m + 1 + j)

/-- Tail representation $\tilde{\psi}_{>m}^{\mathrm{in}} = (1 - \beta) -
\sum_{k=0}^{m} \tilde{\psi}_k^{\mathrm{in}}$. -/
theorem limitDegreeProbInGt_eq_sub_sum (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    limitDegreeProbInGt θ m =
      (1 - θ.beta) - ∑ k ∈ Finset.range (m + 1), limitDegreeProbIn θ k := by
  have hsum : HasSum (limitDegreeProbIn θ)
      (((1 - θ.beta) - ∑ k ∈ Finset.range (m + 1), limitDegreeProbIn θ k) +
        ∑ k ∈ Finset.range (m + 1), limitDegreeProbIn θ k) := by
    rw [sub_add_cancel]
    exact hasSum_limitDegreeProbIn θ hp hab hβ
  have hs := (hasSum_nat_add_iff (f := limitDegreeProbIn θ) (m + 1)).mpr hsum
  have hfun : (fun j : ℕ => limitDegreeProbIn θ (j + (m + 1))) =
      fun j : ℕ => limitDegreeProbIn θ (m + 1 + j) := by
    funext j; congr 1; omega
  rw [hfun] at hs
  exact hs.tsum_eq

/-- One-step tail recurrence $\tilde{\psi}_{>m}^{\mathrm{in}} -
\tilde{\psi}_{>m+1}^{\mathrm{in}} = \tilde{\psi}_{m+1}^{\mathrm{in}}$. -/
theorem limitDegreeProbInGt_sub_succ (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    limitDegreeProbInGt θ m - limitDegreeProbInGt θ (m + 1) =
      limitDegreeProbIn θ (m + 1) := by
  rw [limitDegreeProbInGt_eq_sub_sum θ hp hab hβ m,
    limitDegreeProbInGt_eq_sub_sum θ hp hab hβ (m + 1),
    Finset.sum_range_succ (limitDegreeProbIn θ) (m + 1)]
  ring

private theorem limitDegreeProbInGt_eq_growthExpIn_mul (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    limitDegreeProbInGt θ m =
      (if m = 0 then θ.gamma else 0) +
        θ.growthExpIn * ((m : ℝ) + θ.tildeDeltaIn) * limitDegreeProbIn θ m := by
  induction m with
  | zero =>
    rw [limitDegreeProbInGt_eq_sub_sum θ hp hab hβ 0]
    have hrec0 := limitDegreeProbIn_master_recurrence θ hp hab hβ 0
    have hnot : ¬ (1 ≤ (0 : ℕ)) := by decide
    simp only [hnot, ↓reduceIte, Nat.cast_zero, zero_add, zero_mul, zero_ne_one, add_zero]
      at hrec0
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, Nat.cast_zero, zero_add]
    linarith [hrec0, θ.one_sub_beta_eq]
  | succ m _ =>
    have hstep := limitDegreeProbInGt_sub_succ θ hp hab hβ m
    have hrec := limitDegreeProbIn_master_recurrence θ hp hab hβ (m + 1)
    have h1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    simp only [h1, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero m, add_zero] at hrec
    have hiff : (if m + 1 = 1 then θ.gamma else 0) = if m = 0 then θ.gamma else 0 := by
      by_cases hm : m = 0 <;> simp [hm]
    rw [hiff] at hrec; push_cast at hrec ⊢; linarith

private theorem limitDegreeProbInGt_div_eq (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn) =
      (if m = 0 then θ.gamma / θ.tildeDeltaIn else 0) +
        θ.growthExpIn * limitDegreeProbIn θ m := by
  have htd : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  rw [limitDegreeProbInGt_eq_growthExpIn_mul θ hp hab hβ m]
  by_cases hm : m = 0 <;> simp [hm]
  · field_simp [htd.ne']
  · have hden : (m : ℝ) + θ.tildeDeltaIn ≠ 0 := by positivity
    field_simp [hden]

private theorem hasSum_stationaryApproxScoreIn (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    HasSum (fun m : ℕ => limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn))
      (θ.gamma / θ.tildeDeltaIn +
        θ.p * (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta))) := by
  have h0 : HasSum (fun m : ℕ => if m = 0 then θ.gamma / θ.tildeDeltaIn else 0)
      (θ.gamma / θ.tildeDeltaIn) := by
    simpa using hasSum_single (0 : ℕ) (fun m hm => ite_eq_right hm)
  have hsum := h0.add ((hasSum_limitDegreeProbIn θ hp hab hβ).mul_left θ.growthExpIn)
  rw [show θ.gamma / θ.tildeDeltaIn + θ.growthExpIn * (1 - θ.beta) =
      θ.gamma / θ.tildeDeltaIn + θ.p * (θ.alpha + θ.beta) * (1 - θ.beta) /
        (1 + θ.deltaIn * (1 - θ.beta)) by rw [θ.growthExpIn_def]; ring] at hsum
  exact hsum.congr_fun fun m => limitDegreeProbInGt_div_eq θ hp hab hβ m

/-- Exact stationary identity for the corrected $\delta_{\mathrm{in}}$ approximate score equation:
$$\sum_{m=0}^{\infty} \frac{\tilde{\psi}_{>m}^{\mathrm{in}}}{m + \tilde{\delta}_{\mathrm{in}}}
= \frac{\gamma}{\tilde{\delta}_{\mathrm{in}}} +
\frac{p(\alpha + \beta)(1 - \beta)}{1 + \delta_{\mathrm{in}}(1 - \beta)}.$$ -/
theorem stationaryApproxScoreIn_eq (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    (∑' m : ℕ, limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn)) =
      θ.gamma / θ.tildeDeltaIn +
        θ.p * (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta)) :=
  (hasSum_stationaryApproxScoreIn θ hp hab hβ).tsum_eq

/-- Exact stationary identity for the corrected $\delta_{\mathrm{out}}$ approximate score
equation:
$$\sum_{m=0}^{\infty} \frac{\tilde{\psi}_{>m}^{\mathrm{out}}}{m + \tilde{\delta}_{\mathrm{out}}}
= \frac{\alpha}{\tilde{\delta}_{\mathrm{out}}} +
\frac{p(\beta + \gamma)(1 - \beta)}{1 + \delta_{\mathrm{out}}(1 - \beta)}.$$ -/
theorem stationaryApproxScoreOut_eq (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    (∑' m : ℕ, limitDegreeProbOutGt θ m / ((m : ℝ) + θ.tildeDeltaOut)) =
      θ.alpha / θ.tildeDeltaOut +
        θ.p * (θ.beta + θ.gamma) * (1 - θ.beta) / (1 + θ.deltaOut * (1 - θ.beta)) := by
  have h := stationaryApproxScoreIn_eq θ.swapInOut (by simpa using hp)
    (by simpa [add_comm] using hbg) (by simpa using hβ)
  simp only [← limitDegreeProbOutGt_eq_swapInOut, ← θ.tildeDeltaOut_eq_swapInOut,
    θ.swapInOut_gamma, θ.swapInOut_p, θ.swapInOut_alpha, θ.swapInOut_beta,
    θ.swapInOut_deltaIn] at h
  convert h using 3
  ring

/-! ### Deterministic Tail Bound and Convergence in Probability -/

private theorem sum_inDegGtCount_eq_edges_length (s : HRNState) :
    ∑ m ∈ Finset.range s.edges.length, s.inDegGtCount m = s.edges.length := by
  have hterm : ∀ m ∈ Finset.range s.edges.length,
      s.inDegGtCount m = ∑ i ∈ s.vertexSet, if m < s.inDegree i then 1 else 0 := by
    intro m _
    rw [s.inDegGtCount_def m, Finset.card_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ i ∈ s.vertexSet,
      (∑ m ∈ Finset.range s.edges.length, if m < s.inDegree i then 1 else 0) = s.inDegree i := by
    intro i _
    rw [← Finset.card_filter]
    have hfilt : (Finset.range s.edges.length).filter (fun m => m < s.inDegree i) =
        Finset.range (s.inDegree i) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_le (s.inDegree_le_edges_length i), h⟩⟩
    rw [hfilt, Finset.card_range]
  rw [Finset.sum_congr rfl hinner, s.sum_inDegree]

private theorem empirical_tail_bound (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    {ω : ℕ → HRNState} (hω : IsHRNTraj ω) {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    0 ≤ (∑' m : ℕ, (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
          ∑ m ∈ Finset.range M,
            (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn) ∧
    (∑' m : ℕ, (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
          ∑ m ∈ Finset.range M,
            (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn) ≤
      2 / (M : ℝ) := by
  let f : ℕ → ℝ := fun m => (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)
  have htilde_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htsum_eq : ∑' m : ℕ, f m = ∑ m ∈ Finset.range (max M (ω n).edges.length), f m := by
    refine tsum_eq_sum fun m hm => ?_
    simp only [Finset.mem_range, not_lt, max_le_iff] at hm
    dsimp only [f]; simp [(ω n).inDegGtCount_eq_zero_of_ge hm.2]
  have hsplit : (∑' m : ℕ, f m) - ∑ m ∈ Finset.range M, f m =
      ∑ m ∈ Finset.Ico M (max M (ω n).edges.length), f m := by
    rw [htsum_eq, ← Finset.sum_range_add_sum_Ico f (Nat.le_max_left M (ω n).edges.length)]; ring
  rw [hsplit]
  refine ⟨Finset.sum_nonneg fun m _ => by dsimp only [f]; positivity, ?_⟩
  have hterm_le : ∀ m ∈ Finset.Ico M (max M (ω n).edges.length),
      f m ≤ ((ω n).inDegGtCount m : ℝ) / ((M : ℝ) * (n : ℝ)) := fun m hm => by
    have hm_ge : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    dsimp only [f]; rw [div_div, mul_comm (n : ℝ) ((m : ℝ) + θ.tildeDeltaIn)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hM_pos hn_pos)
      (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  have hsub_set : Finset.Ico M (max M (ω n).edges.length) ⊆ Finset.range (ω n).edges.length :=
    fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega)
  calc ∑ m ∈ Finset.Ico M (max M (ω n).edges.length), f m
    _ ≤ ∑ m ∈ Finset.Ico M (max M (ω n).edges.length),
          ((ω n).inDegGtCount m : ℝ) / ((M : ℝ) * (n : ℝ)) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ m ∈ Finset.range (ω n).edges.length,
          ((ω n).inDegGtCount m : ℝ) / ((M : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun m _ _ => by positivity
    _ = ((n : ℝ) + 1) / ((M : ℝ) * (n : ℝ)) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_inDegGtCount_eq_edges_length,
          hω.edges_length n]
        push_cast; ring
    _ ≤ (2 * (n : ℝ)) / ((M : ℝ) * (n : ℝ)) :=
        div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : n + 1 ≤ 2 * n) : (n : ℝ) + 1 ≤ 2 * (n : ℝ))
          (mul_pos hM_pos hn_pos).le
    _ = 2 / (M : ℝ) := by field_simp [hM_pos.ne', hn_pos.ne']

private theorem tendstoInMeasure_const_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : ℕ → α → ℝ} {g : ℝ} (c : ℝ)
    (hf : MeasureTheory.TendstoInMeasure μ f Filter.atTop (fun _ => g)) :
    MeasureTheory.TendstoInMeasure μ (fun n ω => c * f n ω) Filter.atTop (fun _ => c * g) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at hf ⊢
  intro ε hε
  let K : ℝ := |c| + 1
  have hK : 0 < K := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hf (ε / K) (div_pos hε hK)) (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n => measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, ← mul_sub, abs_mul] at hω ⊢
  have h1 : |c| * |f n ω - g| ≤ K * |f n ω - g| :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (abs_nonneg _)
  rw [div_le_iff₀' hK]
  linarith

private theorem tendstoInMeasure_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f₁ f₂ : ℕ → α → ℝ} {g₁ g₂ : ℝ}
    (hf₁ : MeasureTheory.TendstoInMeasure μ f₁ Filter.atTop (fun _ => g₁))
    (hf₂ : MeasureTheory.TendstoInMeasure μ f₂ Filter.atTop (fun _ => g₂)) :
    MeasureTheory.TendstoInMeasure μ (fun n ω => f₁ n ω + f₂ n ω)
      Filter.atTop (fun _ => g₁ + g₂) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at hf₁ hf₂ ⊢
  intro ε hε
  have hsum := (hf₁ (ε / 2) (half_pos hε)).add (hf₂ (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  have hsub : {ω : α | ε ≤ dist (f₁ n ω + f₂ n ω) (g₁ + g₂)} ⊆
      {ω : α | ε / 2 ≤ dist (f₁ n ω) g₁} ∪ {ω : α | ε / 2 ≤ dist (f₂ n ω) g₂} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Real.dist_eq, not_le] at hnot hω
    have hrew : (f₁ n ω + f₂ n ω) - (g₁ + g₂) = (f₁ n ω - g₁) + (f₂ n ω - g₂) := by ring
    rw [hrew] at hω
    have := abs_add_le (f₁ n ω - g₁) (f₂ n ω - g₂)
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private theorem tendstoInMeasure_sub {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f₁ f₂ : ℕ → α → ℝ} {g₁ g₂ : ℝ}
    (hf₁ : MeasureTheory.TendstoInMeasure μ f₁ Filter.atTop (fun _ => g₁))
    (hf₂ : MeasureTheory.TendstoInMeasure μ f₂ Filter.atTop (fun _ => g₂)) :
    MeasureTheory.TendstoInMeasure μ (fun n ω => f₁ n ω - f₂ n ω)
      Filter.atTop (fun _ => g₁ - g₂) := by
  have hneg : MeasureTheory.TendstoInMeasure μ (fun n ω => -f₂ n ω) Filter.atTop (fun _ => -g₂)
    := by
    simpa only [neg_one_mul] using tendstoInMeasure_const_mul μ (-1) hf₂
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add μ hf₁ hneg

private theorem tendstoInMeasure_finset_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → ℕ → α → ℝ) (g : ι → ℝ)
    (hf : ∀ k ∈ s, MeasureTheory.TendstoInMeasure μ (f k) Filter.atTop (fun _ => g k)) :
    MeasureTheory.TendstoInMeasure μ (fun n ω => ∑ k ∈ s, f k n ω)
      Filter.atTop (fun _ => ∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [MeasureTheory.tendstoInMeasure_iff_dist]
    intro ε hε
    simp [not_le_of_gt hε]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendstoInMeasure_add μ (hf a (Finset.mem_insert_self a s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem tendstoInMeasure_of_traj (θ : HRNParams) {f g : ℕ → (ℕ → HRNState) → ℝ}
    {L : ℝ} (hg : MeasureTheory.TendstoInMeasure (hrnPathLaw θ) g Filter.atTop (fun _ => L))
    (hfg : ∀ᶠ n in atTop, ∀ ω, IsHRNTraj ω → f n ω = g n ω) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ) f Filter.atTop (fun _ => L) := by
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hfg] with n hn
  have hsub : {ω | ε ≤ dist (f n ω) L} ⊆
      {ω | ¬ IsHRNTraj ω} ∪ {ω | ε ≤ dist (g n ω) L} := fun ω hω => by
    by_cases ht : IsHRNTraj ω
    · right; simp only [Set.mem_ofPred_eq, hn ω ht] at hω ⊢; exact hω
    · exact Or.inl ht
  calc (hrnPathLaw θ) {ω | ε ≤ dist (f n ω) L}
    _ ≤ (hrnPathLaw θ) ({ω | ¬ IsHRNTraj ω} ∪ {ω | ε ≤ dist (g n ω) L}) := measure_mono hsub
    _ ≤ (hrnPathLaw θ) {ω | ¬ IsHRNTraj ω} + (hrnPathLaw θ) {ω | ε ≤ dist (g n ω) L} :=
        measure_union_le _ _
    _ = (hrnPathLaw θ) {ω | ε ≤ dist (g n ω) L} := by
        rw [ae_iff.mp (ae_isHRNTraj θ), zero_add]

private theorem tendstoInMeasure_vertexCount_div (θ : HRNParams) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).vertexCount : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => 1 - θ.beta) := by
  refine tendstoInMeasure_of_tendsto_ae
    (fun n => ((measurable_of_countable (fun s : HRNState => (s.vertexCount : ℝ) / (n : ℝ))).comp
      (measurable_pi_apply n)).aestronglyMeasurable) ?_
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']
  filter_upwards [ae_tendsto_vertexCount_div θ] with ω hω
  have hmul := hratio.mul hω
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  field_simp [hn_pos.ne', hn1_pos.ne']

private theorem inDegGtCount_eq_vertexCount_sub_sum {s : HRNState} {m : ℕ}
    (hm : m ≤ s.edges.length) :
    (s.inDegGtCount m : ℝ) =
      (s.vertexCount : ℝ) - ∑ k ∈ Finset.range (m + 1), (s.inDegCount k : ℝ) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => s.inDegCount k) (Nat.succ_le_succ hm)
  rw [s.sum_inDegCount, ← s.inDegGtCount_eq_sum m] at hsplit
  have hcast : ((∑ k ∈ Finset.range (m + 1), s.inDegCount k) + s.inDegGtCount m : ℕ) =
      s.vertexCount := hsplit
  have hcast_r : (∑ k ∈ Finset.range (m + 1), (s.inDegCount k : ℝ)) + (s.inDegGtCount m : ℝ) =
      (s.vertexCount : ℝ) := by
    exact_mod_cast hcast
  linarith

private theorem tendstoInMeasure_inDegGtCount_div (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) (m : ℕ) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => ((ω n).inDegGtCount m : ℝ) / (n : ℝ))
      Filter.atTop (fun _ => limitDegreeProbInGt θ m) := by
  let diffFn : ℕ → (ℕ → HRNState) → ℝ := fun n ω =>
    ((ω n).vertexCount : ℝ) / (n : ℝ) -
      ∑ k ∈ Finset.range (m + 1), ((ω n).inDegCount k : ℝ) / (n : ℝ)
  have hsum := tendstoInMeasure_finset_sum (hrnPathLaw θ) (Finset.range (m + 1))
    (fun k n ω => ((ω n).inDegCount k : ℝ) / (n : ℝ)) (limitDegreeProbIn θ)
    fun k _ => tendstoInMeasure_inDegCount_div θ hp hab hβ k
  have hdiff : MeasureTheory.TendstoInMeasure (hrnPathLaw θ) diffFn Filter.atTop
      (fun _ => limitDegreeProbInGt θ m) := by
    rw [limitDegreeProbInGt_eq_sub_sum θ hp hab hβ m]
    exact tendstoInMeasure_sub (hrnPathLaw θ) (tendstoInMeasure_vertexCount_div θ) hsum
  refine tendstoInMeasure_of_traj θ hdiff ?_
  filter_upwards [eventually_ge_atTop m] with n hn ω htraj
  have hm_le : m ≤ (ω n).edges.length := by rw [htraj.edges_length n]; omega
  dsimp only [diffFn]
  rw [inDegGtCount_eq_vertexCount_sub_sum hm_le, sub_div, Finset.sum_div]

/-- Convergence in probability to `0` of the corrected $\delta_{\mathrm{in}}$ approximate score
residual `approxScoreDeltaIn θ (ω n) n` under `hrnPathLaw θ`. -/
theorem tendstoInMeasure_approxScoreDeltaIn_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreDeltaIn θ (ω n) n)
      Filter.atTop (fun _ => 0) := by
  have htilde_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hstat_sum := hasSum_stationaryApproxScoreIn θ hp hab hβ
  let fullStat : ℝ :=
    θ.gamma / θ.tildeDeltaIn +
      θ.p * (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta))
  rw [MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  have hε3 : 0 < ε / 3 := div_pos hε (by norm_num)
  have htail_lim : Tendsto (fun M : ℕ =>
      fullStat -
        ∑ m ∈ Finset.range M, limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn))
      atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := fullStat)).sub hstat_sum.tendsto_sum_nat
    rwa [sub_self] at h1
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 3) hε3
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (6 / ε)
  let M : ℕ := max (max M₁ M₂) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (le_max_right M₁ M₂).trans (le_max_left _ 1)
  have h6 : 6 / ε < (M : ℝ) := hM₂.trans_le hM2_le
  rw [div_lt_iff₀ hε] at h6
  have hM_tail_emp : 2 / (M : ℝ) < ε / 3 :=
    (div_lt_div_iff₀ hM_pos (by norm_num)).mpr (by linarith)
  have hM_tail_stat :
      |fullStat -
        ∑ m ∈ Finset.range M, limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn)| < ε / 3 := by
    simpa [Real.dist_eq, sub_zero] using
      hM₁ M ((le_max_left M₁ M₂).trans (le_max_left _ 1))
  let headEmp : ℕ → (ℕ → HRNState) → ℝ := fun n ω =>
    ∑ m ∈ Finset.range M, (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)
  let headStat : ℝ :=
    ∑ m ∈ Finset.range M, limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn)
  have hhead : MeasureTheory.TendstoInMeasure (hrnPathLaw θ) headEmp Filter.atTop
      (fun _ => headStat) :=
    tendstoInMeasure_finset_sum (hrnPathLaw θ) (Finset.range M)
      (fun m n ω => (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn))
      (fun m => limitDegreeProbInGt θ m / ((m : ℝ) + θ.tildeDeltaIn)) fun m _ => by
        simpa only [div_eq_inv_mul] using tendstoInMeasure_const_mul (hrnPathLaw θ)
          ((m : ℝ) + θ.tildeDeltaIn)⁻¹ (tendstoInMeasure_inDegGtCount_div θ hp hab hβ m)
  have hhead_tendsto := (MeasureTheory.tendstoInMeasure_iff_dist.mp hhead) (ε / 3) hε3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhead_tendsto
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsub : {ω : ℕ → HRNState | ε ≤ dist (approxScoreDeltaIn θ (ω n) n) 0} ⊆
      {ω : ℕ → HRNState | ¬ IsHRNTraj ω} ∪
        {ω : ℕ → HRNState | ε / 3 ≤ dist (headEmp n ω) headStat} := fun ω hω => by
    by_cases htraj : IsHRNTraj ω
    · right; simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
      obtain ⟨htail_nn, htail_le⟩ := empirical_tail_bound θ hp hβ htraj hn hM_ge1
      let fullEmp : ℝ :=
        ∑' m : ℕ, (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)
      have h1 := abs_sub ((headEmp n ω - headStat) + (fullEmp - headEmp n ω))
        (fullStat - headStat)
      have h2 := abs_add_le (headEmp n ω - headStat) (fullEmp - headEmp n ω)
      have hdecomp : approxScoreDeltaIn θ (ω n) n =
          (headEmp n ω - headStat) + (fullEmp - headEmp n ω) - (fullStat - headStat) := by
        dsimp only [approxScoreDeltaIn, fullEmp, fullStat, headEmp, headStat]; ring
      have htail_abs : |fullEmp - headEmp n ω| ≤ 2 / (M : ℝ) :=
        (abs_of_nonneg htail_nn).trans_le htail_le
      rw [hdecomp] at hω; linarith
    · exact Or.inl htraj
  calc (hrnPathLaw θ) {ω : ℕ → HRNState | ε ≤ dist (approxScoreDeltaIn θ (ω n) n) 0}
    _ ≤ (hrnPathLaw θ) ({ω : ℕ → HRNState | ¬ IsHRNTraj ω} ∪
          {ω : ℕ → HRNState | ε / 3 ≤ dist (headEmp n ω) headStat}) := measure_mono hsub
    _ ≤ (hrnPathLaw θ) {ω : ℕ → HRNState | ¬ IsHRNTraj ω} +
          (hrnPathLaw θ) {ω : ℕ → HRNState | ε / 3 ≤ dist (headEmp n ω) headStat} :=
        measure_union_le _ _
    _ = (hrnPathLaw θ) {ω : ℕ → HRNState | ε / 3 ≤ dist (headEmp n ω) headStat} := by
        rw [ae_iff.mp (ae_isHRNTraj θ), zero_add]

/-- Convergence in probability to `0` of the corrected $\delta_{\mathrm{out}}$ approximate score
residual `approxScoreDeltaOut θ (ω n) n` under `hrnPathLaw θ`, obtained from
`tendstoInMeasure_approxScoreDeltaIn_zero` by edge-reversal duality. -/
theorem tendstoInMeasure_approxScoreDeltaOut_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreDeltaOut θ (ω n) n)
      Filter.atTop (fun _ => 0) := by
  have h_in := tendstoInMeasure_approxScoreDeltaIn_zero θ.swapInOut
    (by simpa using hp) (by simpa [add_comm] using hbg) (by simpa using hβ)
  let revPath : (ℕ → HRNState) → (ℕ → HRNState) := fun ω k => (ω k).reverse
  have hrev_meas : Measurable revPath :=
    measurable_pi_iff.mpr fun k =>
      (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at h_in ⊢
  intro ε hε
  have h1 := h_in ε hε
  refine h1.congr fun n => ?_
  have hset_meas :
      MeasurableSet {ω : ℕ → HRNState | ε ≤ dist (approxScoreDeltaIn θ.swapInOut (ω n) n) 0} :=
    measurableSet_le measurable_const
      (((measurable_of_countable (fun s : HRNState => approxScoreDeltaIn θ.swapInOut s n)).comp
        (measurable_pi_apply n)).dist measurable_const)
  rw [← hrnPathLaw_map_reverse θ, Measure.map_apply hrev_meas hset_meas]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, revPath, ← approxScoreDeltaOut_eq_swapInOut]

/-! ### Non-Convergence of the Verbatim Printed Approximate Score Residuals -/

private theorem not_tendstoInMeasure_of_sub_const {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f g : ℕ → α → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : MeasureTheory.TendstoInMeasure μ f Filter.atTop (fun _ => 0))
    (hdiff : ∀ n ω, f n ω - g n ω = c) :
    ¬ MeasureTheory.TendstoInMeasure μ g Filter.atTop (fun _ => 0) := by
  intro hg
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at hf hg
  have hsum := (hg (c / 3) (by positivity)).add (hf (c / 3) (by positivity))
  rw [add_zero] at hsum
  have hle : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
      μ {ω | c / 3 ≤ dist (g n ω) 0} + μ {ω | c / 3 ≤ dist (f n ω) 0} := fun n => by
    have huniv : Set.univ ⊆
        {ω | c / 3 ≤ dist (g n ω) 0} ∪ {ω | c / 3 ≤ dist (f n ω) 0} := by
      intro ω _; by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_le] at hnot
      have := hdiff n ω; have := abs_sub (f n ω) (g n ω)
      have := le_abs_self (f n ω - g n ω); linarith
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ ≤ μ ({ω | c / 3 ≤ dist (g n ω) 0} ∪ {ω | c / 3 ≤ dist (f n ω) 0}) := measure_mono huniv
      _ ≤ μ {ω | c / 3 ≤ dist (g n ω) 0} + μ {ω | c / 3 ≤ dist (f n ω) 0} := measure_union_le _ _
  exact not_le_of_gt zero_lt_one (ge_of_tendsto hsum (Eventually.of_forall hle))

/-- Whenever $0 < p < 1$, $\alpha + \beta > 0$, and $\beta < 1$, the verbatim printed
$\delta_{\mathrm{in}}$ approximate score residual `approxScoreDeltaInPrinted` (Equation (13))
does **not** converge in probability to `0`. -/
theorem not_tendstoInMeasure_approxScoreDeltaInPrinted_zero (θ : HRNParams)
    (hp0 : 0 < θ.p) (hp1 : θ.p < 1) (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    ¬ MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreDeltaInPrinted θ (ω n) n)
      Filter.atTop (fun _ => 0) := by
  have h1p : 0 < 1 - θ.p := sub_pos.mpr hp1
  have h1b : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hden : 0 < 1 + θ.deltaIn * (1 - θ.beta) := by have := mul_pos θ.deltaIn_pos h1b; linarith
  exact not_tendstoInMeasure_of_sub_const (hrnPathLaw θ) (by positivity)
    (tendstoInMeasure_approxScoreDeltaIn_zero θ hp0 hab hβ)
    (fun n ω => approxScoreDeltaIn_sub_printed θ (ω n) n)

/-- Concrete counterexample witness on `benchmarkParams` ($p = 0.8 \in (0, 1)$): the verbatim
printed $\delta_{\mathrm{in}}$ approximate score residual `approxScoreDeltaInPrinted` does not
converge in probability to `0`. -/
theorem not_tendstoInMeasure_approxScoreDeltaInPrinted_benchmarkParams_zero :
    ¬ MeasureTheory.TendstoInMeasure (hrnPathLaw benchmarkParams)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreDeltaInPrinted benchmarkParams (ω n) n)
      Filter.atTop (fun _ => 0) := by
  exact not_tendstoInMeasure_approxScoreDeltaInPrinted_zero benchmarkParams
    (by rw [benchmarkParams_p]; norm_num) (by rw [benchmarkParams_p]; norm_num)
    (by rw [benchmarkParams_alpha, benchmarkParams_beta]; norm_num)
    (by rw [benchmarkParams_beta]; norm_num)

/-- Whenever $0 < p < 1$, $\beta + \gamma > 0$, and $\beta < 1$, the verbatim printed
$\delta_{\mathrm{out}}$ approximate score residual `approxScoreDeltaOutPrinted` (Equation (14))
does **not** converge in probability to `0`. -/
theorem not_tendstoInMeasure_approxScoreDeltaOutPrinted_zero (θ : HRNParams)
    (hp0 : 0 < θ.p) (hp1 : θ.p < 1) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    ¬ MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreDeltaOutPrinted θ (ω n) n)
      Filter.atTop (fun _ => 0) := by
  have h1p : 0 < 1 - θ.p := sub_pos.mpr hp1
  have h1b : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have hden : 0 < 1 + θ.deltaOut * (1 - θ.beta) := by have := mul_pos θ.deltaOut_pos h1b; linarith
  exact not_tendstoInMeasure_of_sub_const (hrnPathLaw θ) (by positivity)
    (tendstoInMeasure_approxScoreDeltaOut_zero θ hp0 hbg hβ)
    (fun n ω => approxScoreDeltaOut_sub_printed θ (ω n) n)

/-- Concrete counterexample witness on `benchmarkParams` ($p = 0.8 \in (0, 1)$): the verbatim
printed $\delta_{\mathrm{out}}$ approximate score residual `approxScoreDeltaOutPrinted` does not
converge in probability to `0`. -/
theorem not_tendstoInMeasure_approxScoreDeltaOutPrinted_benchmarkParams_zero :
    ¬ MeasureTheory.TendstoInMeasure (hrnPathLaw benchmarkParams)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreDeltaOutPrinted benchmarkParams (ω n) n)
      Filter.atTop (fun _ => 0) :=
  not_tendstoInMeasure_approxScoreDeltaOutPrinted_zero benchmarkParams
    (by rw [benchmarkParams_p]; norm_num) (by rw [benchmarkParams_p]; norm_num)
    (by rw [benchmarkParams_beta, benchmarkParams_gamma]; norm_num)
    (by rw [benchmarkParams_beta]; norm_num)

/-! ### Approximate $p$-Score Equation: Trivial Identity vs. Printed $p = 1$ Collapse -/

/-- Approximate score function for $p$ obtained by applying the $(k + 1) / |V_k| \approx
(1 - \beta)^{-1}$ and degree-tail substitution to $\frac{1}{n}\frac{\partial}{\partial p}
\log L(\bm{\theta} \mid \mathbf{E})$ (`HRN-arxiv.tex`, lines 725–732). -/
def approxScoreP (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (1 / θ.p) * ((θ.alpha + θ.beta) -
    (θ.tildeDeltaIn + (1 - θ.beta)⁻¹) *
      ((∑' m : ℕ, ((s.inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
        θ.gamma / θ.tildeDeltaIn)) +
  (1 / θ.p) * ((θ.beta + θ.gamma) -
    (θ.tildeDeltaOut + (1 - θ.beta)⁻¹) *
      ((∑' m : ℕ, ((s.outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut)) -
        θ.alpha / θ.tildeDeltaOut))

private theorem tildeDeltaIn_add_inv_one_sub_beta (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    θ.tildeDeltaIn + (1 - θ.beta)⁻¹ =
      (1 + θ.deltaIn * (1 - θ.beta)) / (θ.p * (1 - θ.beta)) := by
  have hp_ne : θ.p ≠ 0 := hp.ne'
  have hβ_ne : 1 - θ.beta ≠ 0 := (θ.one_sub_beta_pos hβ).ne'
  rw [θ.tildeDeltaIn_def]
  field_simp [hp_ne, hβ_ne]
  ring

private theorem tildeDeltaOut_add_inv_one_sub_beta (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    θ.tildeDeltaOut + (1 - θ.beta)⁻¹ =
      (1 + θ.deltaOut * (1 - θ.beta)) / (θ.p * (1 - θ.beta)) := by
  simpa [θ.tildeDeltaOut_eq_swapInOut] using
    tildeDeltaIn_add_inv_one_sub_beta θ.swapInOut
      (θ.swapInOut_p.symm ▸ hp) (θ.swapInOut_beta.symm ▸ hβ)

private theorem tsum_tail_div_natCast (f : ℕ → ℕ) (d : ℝ) (n : ℕ) :
    (∑' m : ℕ, ((f m : ℝ) / (n : ℝ)) / ((m : ℝ) + d)) =
      (∑' m : ℕ, (f m : ℝ) / ((m : ℝ) + d)) / (n : ℝ) := by
  simp_rw [div_right_comm _ (n : ℝ)]
  exact tsum_mul_right

private theorem tail_sum_eq_mul_of_sub_eq {f : ℕ → ℕ} {d c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : (∑' m : ℕ, ((f m : ℝ) / (n : ℝ)) / ((m : ℝ) + d)) - c = 0) :
    (∑' m : ℕ, (f m : ℝ) / ((m : ℝ) + d)) = (n : ℝ) * c := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [tsum_tail_div_natCast] at h
  have hmul := congrArg (fun x => x * (n : ℝ)) h
  rw [zero_mul, sub_mul, div_mul_cancel₀ _ hn_ne] at hmul
  linarith

private theorem approxScoreP_eq_of_tail_eq (θ : HRNParams) (s : HRNState) {n : ℕ} (hn : 1 ≤ n)
    {u₁ u₂ : ℝ}
    (h1 : (∑' m : ℕ, ((s.inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
      (θ.gamma / θ.tildeDeltaIn + u₁) = 0)
    (h2 : (∑' m : ℕ, ((s.outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut)) -
      (θ.alpha / θ.tildeDeltaOut + u₂) = 0) :
    approxScoreP θ s n =
      (1 / θ.p) * ((θ.alpha + θ.beta) - (θ.tildeDeltaIn + (1 - θ.beta)⁻¹) * u₁) +
      (1 / θ.p) * ((θ.beta + θ.gamma) - (θ.tildeDeltaOut + (1 - θ.beta)⁻¹) * u₂) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hin := tail_sum_eq_mul_of_sub_eq (f := s.inDegGtCount) hn h1
  have hout := tail_sum_eq_mul_of_sub_eq (f := s.outDegGtCount) hn h2
  rw [approxScoreP, tsum_tail_div_natCast, tsum_tail_div_natCast, hin, hout,
    mul_div_cancel_left₀ _ hn_ne, mul_div_cancel_left₀ _ hn_ne,
    add_sub_cancel_left, add_sub_cancel_left]

private theorem tildeDelta_add_inv_mul_p_term (p β u d : ℝ) (hp : 0 < p) (hβ : 0 < 1 - β)
    (hd : 0 < d) :
    ((1 + d * (1 - β)) / (p * (1 - β))) * (p * u * (1 - β) / (1 + d * (1 - β))) = u := by
  have hden : p * (1 - β) * (1 + d * (1 - β)) ≠ 0 := by positivity
  have hnum : (1 + d * (1 - β)) * (p * u * (1 - β)) =
      u * (p * (1 - β) * (1 + d * (1 - β))) := by ring
  rw [div_mul_div_comm, hnum, mul_div_cancel_right₀ _ hden]

/-- Under the corrected approximate score equations `approxScoreDeltaIn θ s n = 0` and
`approxScoreDeltaOut θ s n = 0`, the approximate $p$-score `approxScoreP θ s n` vanishes
identically (`0 = 0`) for **all** parameters $\bm{\theta}$ with $p > 0$ and $\beta < 1$, refuting
the claim on lines 725–732 of `HRN-arxiv.tex` that the approximate score system forces $p = 1$. -/
theorem approxScoreP_eq_zero_of_approxScoreEqs (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (s : HRNState) (n : ℕ) (hn : 1 ≤ n)
    (hdin : approxScoreDeltaIn θ s n = 0) (hdout : approxScoreDeltaOut θ s n = 0) :
    approxScoreP θ s n = 0 := by
  rw [approxScoreP_eq_of_tail_eq θ s hn hdin hdout,
    tildeDeltaIn_add_inv_one_sub_beta θ hp hβ, tildeDeltaOut_add_inv_one_sub_beta θ hp hβ,
    tildeDelta_add_inv_mul_p_term θ.p θ.beta (θ.alpha + θ.beta) θ.deltaIn hp
      (θ.one_sub_beta_pos hβ) θ.deltaIn_pos,
    tildeDelta_add_inv_mul_p_term θ.p θ.beta (θ.beta + θ.gamma) θ.deltaOut hp
      (θ.one_sub_beta_pos hβ) θ.deltaOut_pos]
  ring

private theorem printed_tail_cancel {p β u d : ℝ} (hβ : 1 - β ≠ 0)
    (hd : 1 + d * (1 - β) ≠ 0) :
    ((1 + d * (1 - β)) / (p * (1 - β))) * (u * (1 - β) / (1 + d * (1 - β))) = u / p := by
  rw [div_mul_div_comm, mul_comm (1 + d * (1 - β)),
    mul_div_mul_right _ _ hd, mul_div_mul_right _ _ hβ]

/-- Exact algebraic reduction of `approxScoreP` when the verbatim printed (missing-$p$)
approximate score equations `approxScoreDeltaInPrinted θ s n = 0` and
`approxScoreDeltaOutPrinted θ s n = 0` hold:
$\mathrm{approxScoreP}(\bm{\theta}, s, n) = -\frac{(1 - p)(1 + \beta)}{p^2}$. -/
theorem approxScoreP_eq_neg_one_sub_p_mul_of_printed (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) (s : HRNState) (n : ℕ)
    (hdin : approxScoreDeltaInPrinted θ s n = 0)
    (hdout : approxScoreDeltaOutPrinted θ s n = 0) :
    approxScoreP θ s n = -((1 - θ.p) * (1 + θ.beta)) / θ.p ^ 2 := by
  have hβ_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have h1in : 1 + θ.deltaIn * (1 - θ.beta) ≠ 0 := by
    have := mul_pos θ.deltaIn_pos hβ_pos; linarith
  have h1out : 1 + θ.deltaOut * (1 - θ.beta) ≠ 0 := by
    have := mul_pos θ.deltaOut_pos hβ_pos; linarith
  have hsin : (∑' m : ℕ, ((s.inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
      θ.gamma / θ.tildeDeltaIn =
      (θ.alpha + θ.beta) * (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta)) := by
    dsimp only [approxScoreDeltaInPrinted] at hdin; linarith
  have hsout : (∑' m : ℕ, ((s.outDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaOut)) -
      θ.alpha / θ.tildeDeltaOut =
      (θ.beta + θ.gamma) * (1 - θ.beta) / (1 + θ.deltaOut * (1 - θ.beta)) := by
    dsimp only [approxScoreDeltaOutPrinted] at hdout; linarith
  rw [approxScoreP, hsin, hsout, tildeDeltaIn_add_inv_one_sub_beta θ hp hβ,
    tildeDeltaOut_add_inv_one_sub_beta θ hp hβ,
    printed_tail_cancel hβ_pos.ne' h1in,
    printed_tail_cancel hβ_pos.ne' h1out]
  field_simp [hp.ne']; linear_combination -(1 - θ.p) * θ.sum_scenarios

/-- Explaining the paper's $p = 1$ collapse (`HRN-arxiv.tex`, lines 725–732): under $p > 0$ and
$\beta < 1$, simultaneous vanishing of the verbatim printed (missing-$p$) approximate score
equations `approxScoreDeltaInPrinted`, `approxScoreDeltaOutPrinted`, and `approxScoreP`
artificially forces $p = 1$. -/
theorem approxScoreP_eq_of_printedApproxScoreEqs (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) (s : HRNState) (n : ℕ) (hn : 1 ≤ n)
    (hdin : approxScoreDeltaInPrinted θ s n = 0)
    (hdout : approxScoreDeltaOutPrinted θ s n = 0)
    (hp_eq : approxScoreP θ s n = 0) :
    θ.p = 1 := by
  have hβ_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  have h1in : 1 + θ.deltaIn * (1 - θ.beta) ≠ 0 := by
    have := mul_pos θ.deltaIn_pos hβ_pos; linarith
  have h1out : 1 + θ.deltaOut * (1 - θ.beta) ≠ 0 := by
    have := mul_pos θ.deltaOut_pos hβ_pos; linarith
  rw [approxScoreP_eq_of_tail_eq θ s hn hdin hdout,
    tildeDeltaIn_add_inv_one_sub_beta θ hp hβ, tildeDeltaOut_add_inv_one_sub_beta θ hp hβ,
    printed_tail_cancel hβ_pos.ne' h1in,
    printed_tail_cancel hβ_pos.ne' h1out] at hp_eq
  have hred : -((1 - θ.p) * (1 + θ.beta)) / θ.p ^ 2 = 0 := by
    rw [← hp_eq]; field_simp [hp.ne']; linear_combination (1 - θ.p) * θ.sum_scenarios
  have h1β : 1 + θ.beta ≠ 0 := by linarith [θ.beta_nonneg]
  rcases mul_eq_zero.mp
    (neg_eq_zero.mp ((div_eq_zero_iff.mp hred).resolve_right (pow_ne_zero 2 hp.ne'))) with
    h1p | hbad
  · linarith
  · exact False.elim (h1β hbad)

/-- Exact algebraic decomposition of `approxScoreP` as a constant linear combination of the
corrected approximate score residuals `approxScoreDeltaIn` and `approxScoreDeltaOut`. -/
theorem approxScoreP_eq_linear_comb (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (s : HRNState) (n : ℕ) :
    approxScoreP θ s n =
      -((θ.tildeDeltaIn + (1 - θ.beta)⁻¹) / θ.p) * approxScoreDeltaIn θ s n -
        ((θ.tildeDeltaOut + (1 - θ.beta)⁻¹) / θ.p) * approxScoreDeltaOut θ s n := by
  have hin := tildeDelta_add_inv_mul_p_term θ.p θ.beta (θ.alpha + θ.beta) θ.deltaIn hp
    (θ.one_sub_beta_pos hβ) θ.deltaIn_pos
  have hout := tildeDelta_add_inv_mul_p_term θ.p θ.beta (θ.beta + θ.gamma) θ.deltaOut hp
    (θ.one_sub_beta_pos hβ) θ.deltaOut_pos
  rw [← tildeDeltaIn_add_inv_one_sub_beta θ hp hβ] at hin
  rw [← tildeDeltaOut_add_inv_one_sub_beta θ hp hβ] at hout
  dsimp only [approxScoreP, approxScoreDeltaIn, approxScoreDeltaOut]
  linear_combination -(1 / θ.p) * hin - (1 / θ.p) * hout

private theorem tendstoInMeasure_const_mul_sub_const_mul_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f g : ℕ → α → ℝ} (c₁ c₂ : ℝ)
    (hf : MeasureTheory.TendstoInMeasure μ f Filter.atTop (fun _ => 0))
    (hg : MeasureTheory.TendstoInMeasure μ g Filter.atTop (fun _ => 0)) :
    MeasureTheory.TendstoInMeasure μ (fun n ω => c₁ * f n ω - c₂ * g n ω)
      Filter.atTop (fun _ => 0) := by
  simpa only [mul_zero, sub_zero] using
    tendstoInMeasure_sub μ (tendstoInMeasure_const_mul μ c₁ hf)
      (tendstoInMeasure_const_mul μ c₂ hg)

/-- Convergence in probability to `0` of `approxScoreP θ (ω n) n` under `hrnPathLaw θ`,
deduced from `approxScoreP_eq_linear_comb`, `tendstoInMeasure_approxScoreDeltaIn_zero`, and
`tendstoInMeasure_approxScoreDeltaOut_zero`. -/
theorem tendstoInMeasure_approxScoreP_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => approxScoreP θ (ω n) n)
      Filter.atTop (fun _ => 0) := by
  have hin := tendstoInMeasure_approxScoreDeltaIn_zero θ hp hab hβ
  have hout := tendstoInMeasure_approxScoreDeltaOut_zero θ hp hbg hβ
  have hcomb := tendstoInMeasure_const_mul_sub_const_mul_zero (hrnPathLaw θ)
    (-((θ.tildeDeltaIn + (1 - θ.beta)⁻¹) / θ.p))
    ((θ.tildeDeltaOut + (1 - θ.beta)⁻¹) / θ.p) hin hout
  refine hcomb.congr (fun n => Eventually.of_forall fun ω => ?_) Filter.EventuallyEq.rfl
  exact (approxScoreP_eq_linear_comb θ hp hβ (ω n) n).symm

/-! ### Bridge from Exact Score Functions to Approximate Score Residuals -/

private def isScen12 (s s' : HRNState) : Bool :=
  decide (stepScenario s s' = 1 ∨ stepScenario s s' = 2)

private def isScen23 (s s' : HRNState) : Bool :=
  decide (stepScenario s s' = 2 ∨ stepScenario s s' = 3)

private def inEdgeDeg (s s' : HRNState) : ℕ := s.inDegree (addedEdge s').2

private def outEdgeDeg (s s' : HRNState) : ℕ := s.outDegree (addedEdge s').1

private def scorePOne (deg : HRNState → HRNState → ℕ) (p δ : ℝ) (ω : ℕ → HRNState)
    (n : ℕ) (P : HRNState → HRNState → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, if P (ω k) (ω (k + 1)) then
    ((deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)) /
      ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
        (1 - p) * ((k : ℝ) + 1)) else 0

private def scenSum (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) : ℝ :=
  Real.log θ.alpha *
    (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 1 then (1 : ℝ) else 0) +
  Real.log θ.beta *
    (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 2 then (1 : ℝ) else 0) +
  Real.log (1 - θ.alpha - θ.beta) *
    (∑ k ∈ Finset.range n, if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0)

private def attachLog1 (deg : HRNState → HRNState → ℕ) (p δ : ℝ) (ω : ℕ → HRNState)
    (n : ℕ) (P : HRNState → HRNState → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, if P (ω k) (ω (k + 1)) then
    Real.log ((p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
      (1 - p) * ((k : ℝ) + 1)) else 0

private def attachLog2 (δ : ℝ) (ω : ℕ → HRNState) (n : ℕ)
    (P : HRNState → HRNState → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, if P (ω k) (ω (k + 1)) then
    Real.log (((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) + ((ω k).vertexCount : ℝ) ^ 2 * δ) else 0

private def tailIn (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (∑' m : ℕ, ((s.inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn)) -
    θ.gamma / θ.tildeDeltaIn

private theorem measurable_reversePath :
    Measurable (fun (ω : ℕ → HRNState) k => (ω k).reverse) :=
  measurable_pi_iff.mpr fun k =>
    (measurable_of_countable HRNState.reverse).comp (measurable_pi_apply k)

private theorem hasDerivAt_sum_log_ite {n : ℕ} {P : ℕ → Bool} {f : ℕ → ℝ → ℝ}
    {a b : ℕ → ℝ} {x : ℝ}
    (h : ∀ k, P k → 0 < a k * x + b k ∧ ∀ y, f k y = a k * y + b k) :
    HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range n, if P k then Real.log (f k y) else 0)
      (∑ k ∈ Finset.range n, if P k then a k / (a k * x + b k) else 0) x := by
  refine HasDerivAt.fun_sum fun k _ => ?_
  by_cases hk : P k
  · simp only [hk, ite_true]
    have haff : HasDerivAt (fun t : ℝ => a k * t + b k) (a k) x := by
      simpa using ((hasDerivAt_id x).const_mul (a k)).add_const (b k)
    exact (haff.log (h k hk).1.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun y => by dsimp only; rw [(h k hk).2 y])
  · simp only [hk]; exact hasDerivAt_const x 0

private theorem scoreDeltaIn_eq (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    scoreDeltaIn θ ω n =
      (∑ k ∈ Finset.range n, if isScen12 (ω k) (ω (k + 1)) then
        ((ω k).vertexCount : ℝ) / ((θ.p * (inEdgeDeg (ω k) (ω (k + 1)) : ℝ) + θ.deltaIn) *
          ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) else 0) -
      (∑ k ∈ Finset.range n, if isScen12 (ω k) (ω (k + 1)) then
        ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * θ.deltaIn)
        else 0) := by
  have h1 : HasDerivAt (fun y : ℝ => attachLog1 inEdgeDeg θ.p y ω n isScen12)
      (∑ k ∈ Finset.range n, if isScen12 (ω k) (ω (k + 1)) then
        ((ω k).vertexCount : ℝ) / ((θ.p * (inEdgeDeg (ω k) (ω (k + 1)) : ℝ) + θ.deltaIn) *
          ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) else 0) θ.deltaIn :=
    (hasDerivAt_sum_log_ite (n := n) (P := fun k => isScen12 (ω k) (ω (k + 1)))
      (f := fun k y => (θ.p * (inEdgeDeg (ω k) (ω (k + 1)) : ℝ) + y) *
        ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1))
      (a := fun k => ((ω k).vertexCount : ℝ))
      (b := fun k => θ.p * (inEdgeDeg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) +
        (1 - θ.p) * ((k : ℝ) + 1)) (x := θ.deltaIn) fun k _ => by
      have hV : (0 : ℝ) < ((ω k).vertexCount : ℝ) := Nat.cast_pos.mpr (ω k).vertexCount_pos
      have := θ.p_nonneg; have := θ.one_sub_p_nonneg; have := θ.deltaIn_pos
      exact ⟨by positivity, fun y => by ring⟩).congr_deriv
      (Finset.sum_congr rfl fun k _ => by
        by_cases hP : isScen12 (ω k) (ω (k + 1)) <;> simp [hP]; ring)
  have h2 : HasDerivAt (fun y : ℝ => attachLog2 y ω n isScen12)
      (∑ k ∈ Finset.range n, if isScen12 (ω k) (ω (k + 1)) then
        ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * θ.deltaIn)
        else 0) θ.deltaIn :=
    (hasDerivAt_sum_log_ite (n := n) (P := fun k => isScen12 (ω k) (ω (k + 1)))
      (f := fun k y => ((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) +
        ((ω k).vertexCount : ℝ) ^ 2 * y)
      (a := fun k => ((ω k).vertexCount : ℝ) ^ 2)
      (b := fun k => ((k : ℝ) + 1) * ((ω k).vertexCount : ℝ)) (x := θ.deltaIn) fun k _ => by
      have hV : (0 : ℝ) < ((ω k).vertexCount : ℝ) := Nat.cast_pos.mpr (ω k).vertexCount_pos
      have := θ.deltaIn_pos; exact ⟨by positivity, fun y => by ring⟩).congr_deriv
      (Finset.sum_congr rfl fun k _ => by
        by_cases hP : isScen12 (ω k) (ω (k + 1))
        · simp only [hP, ite_true]
          have hV : ((ω k).vertexCount : ℝ) ≠ 0 := (Nat.cast_pos.mpr (ω k).vertexCount_pos).ne'
          rw [sq ((ω k).vertexCount : ℝ),
            show ((ω k).vertexCount : ℝ) * ((ω k).vertexCount : ℝ) * θ.deltaIn +
              ((k : ℝ) + 1) * ((ω k).vertexCount : ℝ) =
              ((ω k).vertexCount : ℝ) * (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * θ.deltaIn)
              by ring, mul_div_mul_left _ _ hV]
        · simp [hP])
  have htot := (((hasDerivAt_const θ.deltaIn (scenSum θ ω n)).add (h1.sub h2)).add
    (hasDerivAt_const θ.deltaIn (attachLog1 outEdgeDeg θ.p θ.deltaOut ω n isScen23 -
      attachLog2 θ.deltaOut ω n isScen23))).congr_deriv (by simp only [zero_add, add_zero]; rfl)
  refine (hasDerivAt_hrnLogLikelihood_deltaIn θ ω n).unique (htot.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds θ.deltaIn_pos] with x hx
  simp only [hx, ↓reduceDIte, hrnLogLikelihood_eq, scenSum, attachLog1, attachLog2, isScen12,
    isScen23, inEdgeDeg, outEdgeDeg, decide_eq_true_eq, Pi.add_apply, Pi.sub_apply]

private theorem hasDerivAt_attachLogSum_p (deg : HRNState → HRNState → ℕ) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) (ω : ℕ → HRNState) (n : ℕ)
    (P : HRNState → HRNState → Bool) :
    HasDerivAt (fun x : ℝ => attachLog1 deg x δ ω n P) (scorePOne deg p δ ω n P) p :=
  (hasDerivAt_sum_log_ite (n := n) (P := fun k => P (ω k) (ω (k + 1)))
    (f := fun k x => (x * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
      (1 - x) * ((k : ℝ) + 1))
    (a := fun k => (deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1))
    (b := fun k => δ * ((ω k).vertexCount : ℝ) + ((k : ℝ) + 1)) (x := p) fun k _ => by
    have hV : (0 : ℝ) < ((ω k).vertexCount : ℝ) := Nat.cast_pos.mpr (ω k).vertexCount_pos
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hpos : 0 < (p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
        (1 - p) * ((k : ℝ) + 1) := by positivity
    have heq : ((deg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)) * p +
        (δ * ((ω k).vertexCount : ℝ) + ((k : ℝ) + 1)) =
        (p * (deg (ω k) (ω (k + 1)) : ℝ) + δ) * ((ω k).vertexCount : ℝ) +
        (1 - p) * ((k : ℝ) + 1) := by ring
    exact ⟨heq ▸ hpos, fun y => by ring⟩).congr_deriv
    (Finset.sum_congr rfl fun k _ => by
      by_cases hP : P (ω k) (ω (k + 1)) <;> simp [hP]; ring)

private theorem scoreP_eq_raw (θ : HRNParams) (ω : ℕ → HRNState) (n : ℕ) :
    scoreP θ ω n = scorePOne inEdgeDeg θ.p θ.deltaIn ω n isScen12 +
      scorePOne outEdgeDeg θ.p θ.deltaOut ω n isScen23 := by
  have hd1 := hasDerivAt_attachLogSum_p inEdgeDeg θ.p_nonneg θ.p_le_one θ.deltaIn_pos ω n isScen12
  have hd2 := hasDerivAt_attachLogSum_p outEdgeDeg θ.p_nonneg θ.p_le_one θ.deltaOut_pos ω n isScen23
  have htot := (((hasDerivAt_const θ.p (scenSum θ ω n)).add
    (hd1.sub (hasDerivAt_const θ.p (attachLog2 θ.deltaIn ω n isScen12)))).add
    (hd2.sub (hasDerivAt_const θ.p (attachLog2 θ.deltaOut ω n isScen23)))).congr_deriv
    (by simp only [zero_add, sub_zero]; rfl)
  have hF : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (if hx : 0 ≤ x ∧ x ≤ 1 then
        hrnLogLikelihood { θ with p := x, p_nonneg := hx.1, p_le_one := hx.2 } ω n else 0) =
      scenSum θ ω n +
        (attachLog1 inEdgeDeg x θ.deltaIn ω n isScen12 - attachLog2 θ.deltaIn ω n isScen12) +
        (attachLog1 outEdgeDeg x θ.deltaOut ω n isScen23 -
          attachLog2 θ.deltaOut ω n isScen23) := fun x hx1 hx2 => by
    simp only [hx1, hx2, and_self, ↓reduceDIte, hrnLogLikelihood_eq, scenSum, attachLog1,
      attachLog2, isScen12, isScen23, inEdgeDeg, outEdgeDeg, decide_eq_true_eq]
  have hu := uniqueDiffOn_Icc_zero_one θ.p ⟨θ.p_nonneg, θ.p_le_one⟩
  exact ((hasDerivWithinAt_hrnLogLikelihood_p θ ω n).derivWithin hu).symm.trans
    (((htot.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).congr (fun x hx => hF x hx.1 hx.2)
      (hF θ.p θ.p_nonneg θ.p_le_one)).derivWithin hu)

private theorem stepScenario_reverse_applyStep (s : HRNState) (c : StepChoice s) :
    stepScenario s.reverse (applyStep s c).reverse =
      if stepScenario s (applyStep s c) = 1 then 3
      else if stepScenario s (applyStep s c) = 3 then 1 else 2 := by
  have hmem : ∀ i : ↥s.vertexSet, i.1 ≠ s.vertexCount + 1 := fun i => by
    have := (HRNState.mem_vertexSet_iff s i.1).mp i.2; omega
  cases c <;> simp [stepScenario_def, HRNState.edges_reverse, HRNState.vertexCount_reverse, hmem]

private theorem scoreP_eq (θ : HRNParams) {ω : ℕ → HRNState} (hω : IsHRNTraj ω) (n : ℕ) :
    scoreP θ ω n = scorePOne inEdgeDeg θ.p θ.deltaIn ω n isScen12 +
      scorePOne inEdgeDeg θ.swapInOut.p θ.swapInOut.deltaIn
        (fun k => (ω k).reverse) n isScen12 := by
  rw [scoreP_eq_raw]; congr 1
  simp only [scorePOne, HRNParams.swapInOut_p, HRNParams.swapInOut_deltaIn]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨ch, hch⟩ := hω.step k
  simp only [isScen23, isScen12, outEdgeDeg, inEdgeDeg, hch, stepScenario_reverse_applyStep,
    addedEdge_reverse, HRNState.inDegree_reverse, HRNState.vertexCount_reverse]
  cases ch <;> simp

private theorem measurable_range_step_sum (f : ℕ → HRNState → HRNState → ℝ) (n : ℕ) :
    Measurable (fun ω : ℕ → HRNState => ∑ k ∈ Finset.range n, f k (ω k) (ω (k + 1))) := by
  induction n with
  | zero => simp [measurable_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add ((measurable_of_countable (fun p : HRNState × HRNState => f n p.1 p.2)).comp
      (Measurable.prodMk (measurable_pi_apply n) (measurable_pi_apply (n + 1))))

private theorem measurable_scoreDeltaIn (θ : HRNParams) (n : ℕ) :
    Measurable (fun ω : ℕ → HRNState => scoreDeltaIn θ ω n) := by
  simp_rw [scoreDeltaIn_eq]
  exact (measurable_range_step_sum (fun k s s' => if isScen12 s s' then
    (s.vertexCount : ℝ) / ((θ.p * (inEdgeDeg s s' : ℝ) + θ.deltaIn) *
      (s.vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) else 0) n).sub
    (measurable_range_step_sum (fun k s s' => if isScen12 s s' then
      (s.vertexCount : ℝ) / (((k : ℝ) + 1) + (s.vertexCount : ℝ) * θ.deltaIn) else 0) n)

private theorem measurable_scoreP (θ : HRNParams) (n : ℕ) :
    Measurable (fun ω : ℕ → HRNState => scoreP θ ω n) := by
  simp_rw [scoreP_eq_raw, scorePOne]
  exact (measurable_range_step_sum (fun k s s' => if isScen12 s s' then
    ((inEdgeDeg s s' : ℝ) * (s.vertexCount : ℝ) - ((k : ℝ) + 1)) /
      ((θ.p * (inEdgeDeg s s' : ℝ) + θ.deltaIn) * (s.vertexCount : ℝ) +
        (1 - θ.p) * ((k : ℝ) + 1)) else 0) n).add
    (measurable_range_step_sum (fun k s s' => if isScen23 s s' then
      ((outEdgeDeg s s' : ℝ) * (s.vertexCount : ℝ) - ((k : ℝ) + 1)) /
        ((θ.p * (outEdgeDeg s s' : ℝ) + θ.deltaOut) * (s.vertexCount : ℝ) +
          (1 - θ.p) * ((k : ℝ) + 1)) else 0) n)

private theorem tendsto_inv_sum_inDegree_tildeDeltaIn (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) {ω : ℕ → HRNState} (hω : IsHRNTraj ω)
    (hγ : Tendsto (mleGamma ω) atTop (nhds θ.gamma)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
        1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.tildeDeltaIn) else 0) -
      tailIn θ (ω n) n) atTop (nhds 0) := by
  have htd_pos : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hT_eq : ∀ n : ℕ, (n : ℝ)⁻¹ * (∑ m ∈ Finset.range (n + 1),
      ((ω n).inDegGtCount m : ℝ) / ((m : ℝ) + θ.tildeDeltaIn)) =
      ∑' m : ℕ, (((ω n).inDegGtCount m : ℝ) / (n : ℝ)) / ((m : ℝ) + θ.tildeDeltaIn) := fun n => by
    rw [tsum_inDegGtCount_div_eq_sum_range θ hω n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ =>
      -((n : ℝ)⁻¹ + mleGamma ω n - θ.gamma) / θ.tildeDeltaIn) atTop (nhds 0) := by
    simpa using (((hinv.add hγ).sub_const θ.gamma).neg.div_const θ.tildeDeltaIn)
  refine hlim.congr fun n => ?_
  have htel := congrArg (fun x => (n : ℝ)⁻¹ * x) (sum_inv_inDegree_add_const_eq hω n
    (fun m _ => by positivity : ∀ m ≤ n, (m : ℝ) + θ.tildeDeltaIn ≠ 0))
  rw [mul_add, hT_eq n] at htel
  have hgam : (n : ℝ)⁻¹ * ((1 + ∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 3 then (1 : ℝ) else 0) / θ.tildeDeltaIn) =
      ((n : ℝ)⁻¹ + mleGamma ω n) / θ.tildeDeltaIn := by rw [mleGamma_def]; ring
  rw [neg_div, sub_div]; dsimp only [tailIn]; linarith

private theorem sum_ite_scen12_one_div_eq (ω : ℕ → HRNState) (n : ℕ) :
    (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
      if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
        (1 : ℝ) else 0) = mleAlpha ω n + mleBeta ω n := by
  rw [mleAlpha_def, mleBeta_def, ← mul_add, ← Finset.sum_add_distrib]
  simp_rw [← one_div]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : stepScenario (ω k) (ω (k + 1)) = 1 <;>
    by_cases h2 : stepScenario (ω k) (ω (k + 1)) = 2 <;> simp [h1, h2]

private theorem tendsto_zero_of_cesaro_vertex_dev {ω : ℕ → HRNState} {β C : ℝ}
    (hvc : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((ω k).vertexCount : ℝ))
      atTop (nhds (1 - β)⁻¹))
    {g : ℕ → ℝ}
    (hg : ∀ k : ℕ, |g k| ≤ C * |((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) - (1 - β)⁻¹|) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g k) atTop (nhds 0) := by
  let a : ℕ → ℝ := fun k => |((k : ℝ) + 1) / ((ω k).vertexCount : ℝ) - (1 - β)⁻¹|
  have ha : Tendsto a atTop (nhds 0) := by simpa [a] using (hvc.sub_const (1 - β)⁻¹).norm
  have hces : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, a k) / (n : ℝ)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (∑ k ∈ Finset.range N, a k) / ε)
    refine ⟨max N (K + 1), fun n hn => ?_⟩
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have htail : (∑ k ∈ Finset.Ico N n, a k) / (n : ℝ) ≤ ε / 2 := by
      have h1 : ∑ k ∈ Finset.Ico N n, a k ≤ ((n - N : ℕ) : ℝ) * (ε / 2) := by
        simpa using Finset.sum_le_card_nsmul (Finset.Ico N n) a (ε / 2) fun k hk => by
          simpa [Real.dist_eq, a] using (hN k (Finset.mem_Ico.mp hk).1).le
      have h2 : ∑ k ∈ Finset.Ico N n, a k ≤ (n : ℝ) * (ε / 2) :=
        h1.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le n N : ((n - N : ℕ) : ℝ) ≤ (n : ℝ)) (half_pos hε).le)
      exact (div_le_div_of_nonneg_right h2 hn_r.le).trans_eq (mul_div_cancel_left₀ (ε / 2) hn_r.ne')
    have hM : (∑ k ∈ Finset.range N, a k) / (n : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hn_r (by norm_num : (0 : ℝ) < 2)]
      have := (div_lt_iff₀ hε).mp hK
      have : (K : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ K |>.trans ((le_max_right _ _).trans hn))
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg fun k _ => abs_nonneg _) hn_r.le),
      ← Finset.sum_range_add_sum_Ico a ((le_max_left _ _).trans hn), add_div]
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hces.const_mul C) (fun _ => norm_nonneg _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hn_r)]
    have hs : |∑ k ∈ Finset.range n, g k| ≤ C * ∑ k ∈ Finset.range n, a k :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ => hg k).trans_eq (Finset.mul_sum _ _ _).symm)
    exact (mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn_r).le).trans_eq (by ring)

/-- Almost-sure asymptotic equivalence between the normalized exact $\delta_{\mathrm{in}}$ score
$\frac{1}{n}\frac{\partial}{\partial \delta_{\mathrm{in}}}\log L(\bm{\theta} \mid \mathbf{E})$
and $\frac{1}{p}\mathrm{approxScoreDeltaIn}(\bm{\theta}, \omega_n, n)$ along `hrnPathLaw θ`. -/
theorem scoreDeltaIn_div_sub_approxScoreDeltaIn_tendsto_zero_ae (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * scoreDeltaIn θ ω n - (1 / θ.p) * approxScoreDeltaIn θ (ω n) n)
        atTop (nhds 0) := by
  have h1b_pos : 0 < 1 - θ.beta := θ.one_sub_beta_pos hβ
  let c_in : ℝ := (1 - θ.beta) / (1 + θ.deltaIn * (1 - θ.beta))
  filter_upwards [ae_isHRNTraj θ, scoreRemainderIn_div_tendsto_zero_ae θ hp hβ,
    ae_tendsto_natCast_div_vertexCount θ hβ, mleAlpha_tendsto_ae θ, mleBeta_tendsto_ae θ,
    mleGamma_tendsto_ae θ] with ω hω hrem hvc hα hβm hγ
  let gIn : ℕ → ℝ := fun k =>
    if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
      ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * θ.deltaIn) - c_in
    else 0
  have herr : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gIn k) atTop (nhds 0) := by
    refine tendsto_zero_of_cesaro_vertex_dev (C := 1 / θ.deltaIn ^ 2) hvc fun k => ?_
    dsimp only [gIn]; split_ifs
    · let V : ℝ := ((ω k).vertexCount : ℝ); let x : ℝ := ((k : ℝ) + 1) / V
      let x₀ : ℝ := (1 - θ.beta)⁻¹
      have hV : 0 < V := Nat.cast_pos.mpr (ω k).vertexCount_pos
      have hx : 0 < x := by positivity
      have hx₀ : 0 < x₀ := inv_pos.mpr h1b_pos
      have hd : 0 < θ.deltaIn := θ.deltaIn_pos
      have hid : V / (((k : ℝ) + 1) + V * θ.deltaIn) - c_in =
          (x₀ - x) / ((x + θ.deltaIn) * (x₀ + θ.deltaIn)) := by
        have hden1 : ((k : ℝ) + 1) + V * θ.deltaIn ≠ 0 := by positivity
        have hden2 : 1 + θ.deltaIn * (1 - θ.beta) ≠ 0 := by positivity
        dsimp only [c_in, x, x₀]; field_simp [hV.ne', h1b_pos.ne', hden1, hden2]; ring
      rw [hid, abs_div, abs_of_pos (mul_pos (add_pos hx hd) (add_pos hx₀ hd)), abs_sub_comm,
        div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (sq_pos_of_pos hd) (by nlinarith)) (abs_nonneg _)
    · simp only [abs_zero]; positivity
  have hrem' : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * scoreRemainderIn θ ω n) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hrem.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast n, div_eq_inv_mul, mul_comm]
  have hinv_tail := (tendsto_inv_sum_inDegree_tildeDeltaIn θ hp hβ hω hγ).const_mul (1 / θ.p)
  have hmle := ((hα.add hβm).sub_const (θ.alpha + θ.beta)).const_mul c_in
  have hlim := ((hinv_tail.add hrem').sub herr).sub hmle
  simp only [sub_self, mul_zero, add_zero] at hlim
  refine hlim.congr fun n => ?_
  have hsnd : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, gIn k =
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
          ((ω k).vertexCount : ℝ) / (((k : ℝ) + 1) + ((ω k).vertexCount : ℝ) * θ.deltaIn)
        else 0) - c_in * (mleAlpha ω n + mleBeta ω n) := by
    rw [← sum_ite_scen12_one_div_eq ω n, mul_left_comm c_in (n : ℝ)⁻¹, ← mul_sub (n : ℝ)⁻¹]
    refine congrArg ((n : ℝ)⁻¹ * ·) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by dsimp only [gIn]; split_ifs <;> ring
  have hp_eq : c_in * (θ.alpha + θ.beta) =
      (1 / θ.p) * (θ.p * (θ.alpha + θ.beta) * (1 - θ.beta) /
        (1 + θ.deltaIn * (1 - θ.beta))) := by
    dsimp only [c_in]; field_simp [hp.ne']
  rw [hsnd, scoreDeltaIn_eq]
  simp only [inEdgeDeg, isScen12, decide_eq_true_eq]
  rw [scoreDeltaIn_fst_eq θ hp ω n, approxScoreDeltaIn]
  dsimp only [tailIn]
  linear_combination hp_eq

private theorem tendstoInMeasure_div_of_ae_sub (θ : HRNParams)
    (f : ℕ → (ℕ → HRNState) → ℝ) (g : HRNState → ℕ → ℝ) (c : ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) (hrnPathLaw θ))
    (hae : ∀ᵐ ω ∂(hrnPathLaw θ), Tendsto (fun n : ℕ => f n ω - c * g (ω n) n) atTop (nhds 0))
    (hg : MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun n ω => g (ω n) n) Filter.atTop (fun _ => 0)) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ) f Filter.atTop (fun _ => 0) := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω : ℕ → HRNState => f n ω - c * g (ω n) n)
      (hrnPathLaw θ) := fun n =>
    (hf n).sub (measurable_const.mul ((measurable_of_countable (fun s => g s n)).comp
      (measurable_pi_apply n))).aestronglyMeasurable
  have hadd := tendstoInMeasure_add (hrnPathLaw θ) (tendstoInMeasure_of_tendsto_ae hmeas hae)
    (tendstoInMeasure_const_mul (hrnPathLaw θ) c hg)
  simpa only [sub_add_cancel, zero_add, mul_zero] using hadd

/-- Convergence in probability to `0` of the normalized exact $\delta_{\mathrm{in}}$ score
$\frac{1}{n}\frac{\partial}{\partial \delta_{\mathrm{in}}}\log L(\bm{\theta} \mid \mathbf{E})$
under `hrnPathLaw θ`. -/
theorem tendstoInMeasure_scoreDeltaIn_div_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hβ : θ.beta < 1) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => (n : ℝ)⁻¹ * scoreDeltaIn θ ω n)
      Filter.atTop (fun _ => 0) :=
  tendstoInMeasure_div_of_ae_sub θ (fun n ω => (n : ℝ)⁻¹ * scoreDeltaIn θ ω n)
    (approxScoreDeltaIn θ) (1 / θ.p)
    (fun n => (measurable_const.mul (measurable_scoreDeltaIn θ n)).aestronglyMeasurable)
    (scoreDeltaIn_div_sub_approxScoreDeltaIn_tendsto_zero_ae θ hp hβ)
    (tendstoInMeasure_approxScoreDeltaIn_zero θ hp hab hβ)

/-- Almost-sure asymptotic equivalence between the normalized exact $\delta_{\mathrm{out}}$ score
$\frac{1}{n}\frac{\partial}{\partial \delta_{\mathrm{out}}}\log L(\bm{\theta} \mid \mathbf{E})$
and $\frac{1}{p}\mathrm{approxScoreDeltaOut}(\bm{\theta}, \omega_n, n)$ along `hrnPathLaw θ`. -/
theorem scoreDeltaOut_div_sub_approxScoreDeltaOut_tendsto_zero_ae (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * scoreDeltaOut θ ω n - (1 / θ.p) * approxScoreDeltaOut θ (ω n) n)
        atTop (nhds 0) := by
  have hIn : ∀ᵐ η ∂((hrnPathLaw θ).map (fun ω k => (ω k).reverse)),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * scoreDeltaIn θ.swapInOut η n -
          (1 / θ.swapInOut.p) * approxScoreDeltaIn θ.swapInOut (η n) n) atTop (nhds 0) := by
    rw [hrnPathLaw_map_reverse]
    exact scoreDeltaIn_div_sub_approxScoreDeltaIn_tendsto_zero_ae θ.swapInOut
      (θ.swapInOut_p.symm ▸ hp) (θ.swapInOut_beta.symm ▸ hβ)
  filter_upwards [ae_isHRNTraj θ,
    ae_of_ae_map measurable_reversePath.aemeasurable hIn] with ω hω hlim
  exact hlim.congr fun n => by
    rw [scoreDeltaOut_eq_swapInOut_reverse θ hω n, approxScoreDeltaOut_eq_swapInOut, θ.swapInOut_p]

/-- Convergence in probability to `0` of the normalized exact $\delta_{\mathrm{out}}$ score
$\frac{1}{n}\frac{\partial}{\partial \delta_{\mathrm{out}}}\log L(\bm{\theta} \mid \mathbf{E})$
under `hrnPathLaw θ`. -/
theorem tendstoInMeasure_scoreDeltaOut_div_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => (n : ℝ)⁻¹ * scoreDeltaOut θ ω n)
      Filter.atTop (fun _ => 0) := by
  refine tendstoInMeasure_div_of_ae_sub θ (fun n ω => (n : ℝ)⁻¹ * scoreDeltaOut θ ω n)
    (approxScoreDeltaOut θ) (1 / θ.p) (fun n => ?_)
    (scoreDeltaOut_div_sub_approxScoreDeltaOut_tendsto_zero_ae θ hp hβ)
    (tendstoInMeasure_approxScoreDeltaOut_zero θ hp hbg hβ)
  refine ((measurable_const (a := (n : ℝ)⁻¹)).mul
    ((measurable_scoreDeltaIn θ.swapInOut n).comp
      measurable_reversePath)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_isHRNTraj θ] with ω hω
  exact (congrArg ((n : ℝ)⁻¹ * ·) (scoreDeltaOut_eq_swapInOut_reverse θ hω n)).symm

private def approxScorePIn (θ : HRNParams) (s : HRNState) (n : ℕ) : ℝ :=
  (1 / θ.p) * ((θ.alpha + θ.beta) - (θ.tildeDeltaIn + (1 - θ.beta)⁻¹) * tailIn θ s n)

private theorem scorePIn_term_abs_le (θ : HRNParams) (hp : 0 < θ.p) (hβ : θ.beta < 1)
    (s : HRNState) (k d : ℕ) :
    |((d : ℝ) * (s.vertexCount : ℝ) - ((k : ℝ) + 1)) /
        ((θ.p * (d : ℝ) + θ.deltaIn) * (s.vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) -
      (1 / θ.p) * (((d : ℝ) - (1 - θ.beta)⁻¹) / ((d : ℝ) + θ.tildeDeltaIn))| ≤
      (1 / (θ.p ^ 2 * θ.tildeDeltaIn)) *
        |((k : ℝ) + 1) / (s.vertexCount : ℝ) - (1 - θ.beta)⁻¹| := by
  let V : ℝ := (s.vertexCount : ℝ); let D : ℝ := (d : ℝ)
  let u : ℝ := 1 - θ.beta; let K : ℝ := (k : ℝ) + 1
  let den₁ : ℝ := (θ.p * D + θ.deltaIn) * V + (1 - θ.p) * K
  let den₂ : ℝ := (θ.p * D + θ.deltaIn) * u + (1 - θ.p)
  have hV : 0 < V := Nat.cast_pos.mpr s.vertexCount_pos
  have hD : 0 ≤ D := Nat.cast_nonneg d; have hu : 0 < u := θ.one_sub_beta_pos hβ
  have htd : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  have hd : 0 < θ.deltaIn := θ.deltaIn_pos
  have hp0 := θ.p_nonneg; have h1p := θ.one_sub_p_nonneg
  have hden₁ : 0 < den₁ := by dsimp only [den₁]; positivity
  have hden₂ : 0 < den₂ := by dsimp only [den₂]; positivity
  have hid : (D * V - K) / den₁ - (1 / θ.p) * ((D - u⁻¹) / (D + θ.tildeDeltaIn)) =
      ((u⁻¹ - K / V) * (u * V * (D + θ.deltaIn))) / (den₁ * den₂) := by
    have htd_ne : D + θ.tildeDeltaIn ≠ 0 := by positivity
    field_simp [hp.ne', hu.ne', hV.ne', htd_ne, hden₁.ne', hden₂.ne']
    dsimp only [den₁, den₂, u]; rw [θ.tildeDeltaIn_def]; field_simp [hp.ne', hu.ne']; ring
  have hlow₁ : θ.p * (D + θ.deltaIn) * V ≤ den₁ := by
    have : θ.p * θ.deltaIn ≤ θ.deltaIn := mul_le_of_le_one_left hd.le θ.p_le_one
    have : 0 ≤ (1 - θ.p) * K := mul_nonneg h1p (by positivity)
    dsimp only [den₁]; nlinarith
  have hlow₂ : θ.p * u * θ.tildeDeltaIn ≤ den₂ := by
    have hdeq : den₂ = θ.p * u * (D + θ.tildeDeltaIn) := by
      dsimp only [den₂, u]; rw [θ.tildeDeltaIn_def]; field_simp [hp.ne', hu.ne']; ring
    rw [hdeq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfrac_le : (u * V * (D + θ.deltaIn)) / (den₁ * den₂) ≤ 1 / (θ.p ^ 2 * θ.tildeDeltaIn) := by
    rw [div_le_div_iff₀ (mul_pos hden₁ hden₂) (by positivity), one_mul]
    exact (mul_comm _ _).trans_le
      ((mul_le_mul hlow₁ hlow₂ (by positivity) hden₁.le).trans_eq' (by ring))
  rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : 0 < u * V * (D + θ.deltaIn)),
    abs_of_pos (mul_pos hden₁ hden₂), abs_sub_comm, mul_div_assoc, mul_comm |K / V - u⁻¹|]
  exact mul_le_mul_of_nonneg_right hfrac_le (abs_nonneg _)

private theorem scorePIn_div_sub_approxScorePIn_tendsto_zero_ae (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * scorePOne inEdgeDeg θ.p θ.deltaIn ω n isScen12 -
          approxScorePIn θ (ω n) n)
        atTop (nhds 0) := by
  have htd : 0 < θ.tildeDeltaIn := θ.tildeDeltaIn_pos hp hβ
  let K_in : ℝ := θ.tildeDeltaIn + (1 - θ.beta)⁻¹
  filter_upwards [ae_isHRNTraj θ, ae_tendsto_natCast_div_vertexCount θ hβ, mleAlpha_tendsto_ae θ,
    mleBeta_tendsto_ae θ, mleGamma_tendsto_ae θ] with ω hω hvc hα hβm hγ
  let remTerm : ℕ → ℝ := fun k => if isScen12 (ω k) (ω (k + 1)) then
    ((inEdgeDeg (ω k) (ω (k + 1)) : ℝ) * ((ω k).vertexCount : ℝ) - ((k : ℝ) + 1)) /
      ((θ.p * (inEdgeDeg (ω k) (ω (k + 1)) : ℝ) + θ.deltaIn) *
        ((ω k).vertexCount : ℝ) + (1 - θ.p) * ((k : ℝ) + 1)) -
    (1 / θ.p) * (((inEdgeDeg (ω k) (ω (k + 1)) : ℝ) - (1 - θ.beta)⁻¹) /
      ((inEdgeDeg (ω k) (ω (k + 1)) : ℝ) + θ.tildeDeltaIn)) else 0
  have hrem : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, remTerm k)
      atTop (nhds 0) :=
    tendsto_zero_of_cesaro_vertex_dev (C := 1 / (θ.p ^ 2 * θ.tildeDeltaIn)) hvc fun k => by
      dsimp only [remTerm]; split_ifs
      · exact scorePIn_term_abs_le θ hp hβ (ω k) k _
      · simp only [abs_zero]; positivity
  have hinv_tail := (tendsto_inv_sum_inDegree_tildeDeltaIn θ hp hβ hω hγ).const_mul (K_in / θ.p)
  have hmle := ((hα.add hβm).sub_const (θ.alpha + θ.beta)).const_mul (1 / θ.p)
  have hlim := (hrem.add hmle).sub hinv_tail
  simp only [sub_self, mul_zero, add_zero] at hlim
  refine hlim.congr fun n => ?_
  have hdecomp : (n : ℝ)⁻¹ * scorePOne inEdgeDeg θ.p θ.deltaIn ω n isScen12 =
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, remTerm k) +
      (1 / θ.p) * ((mleAlpha ω n + mleBeta ω n) - K_in * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        if stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 then
          1 / (((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.tildeDeltaIn) else 0)) := by
    rw [← sum_ite_scen12_one_div_eq ω n, mul_left_comm K_in (n : ℝ)⁻¹, ← mul_sub (n : ℝ)⁻¹,
      mul_left_comm (1 / θ.p) (n : ℝ)⁻¹, ← mul_add (n : ℝ)⁻¹, scorePOne]
    congr 1; rw [mul_sub, ← mul_assoc]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hP : isScen12 (ω k) (ω (k + 1))
    · have hP' : stepScenario (ω k) (ω (k + 1)) = 1 ∨ stepScenario (ω k) (ω (k + 1)) = 2 := by
        simpa [isScen12] using hP
      simp only [remTerm, inEdgeDeg, K_in, hP, hP', ite_true]
      have hden : ((ω k).inDegree (addedEdge (ω (k + 1))).2 : ℝ) + θ.tildeDeltaIn ≠ 0 := by
        positivity
      field_simp [hp.ne', hden]; ring
    · have hP' : ¬ (stepScenario (ω k) (ω (k + 1)) = 1 ∨
          stepScenario (ω k) (ω (k + 1)) = 2) := by
        simpa [isScen12] using hP
      simp [remTerm, hP, hP']
  rw [hdecomp, approxScorePIn]; dsimp only [K_in]; ring

/-- Almost-sure asymptotic equivalence between the normalized exact $p$-score
$\frac{1}{n}\frac{\partial}{\partial p}\log L(\bm{\theta} \mid \mathbf{E})$ and
`approxScoreP θ (ω n) n` along `hrnPathLaw θ`. -/
theorem scoreP_div_sub_approxScoreP_tendsto_zero_ae (θ : HRNParams) (hp : 0 < θ.p)
    (hβ : θ.beta < 1) :
    ∀ᵐ ω ∂(hrnPathLaw θ),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * scoreP θ ω n - approxScoreP θ (ω n) n)
        atTop (nhds 0) := by
  have hOut : ∀ᵐ η ∂((hrnPathLaw θ).map (fun ω k => (ω k).reverse)),
      Tendsto (fun n : ℕ =>
        (n : ℝ)⁻¹ * scorePOne inEdgeDeg θ.swapInOut.p θ.swapInOut.deltaIn η n isScen12 -
          approxScorePIn θ.swapInOut (η n) n) atTop (nhds 0) := by
    rw [hrnPathLaw_map_reverse]
    exact scorePIn_div_sub_approxScorePIn_tendsto_zero_ae θ.swapInOut
      (θ.swapInOut_p.symm ▸ hp) (θ.swapInOut_beta.symm ▸ hβ)
  filter_upwards [ae_isHRNTraj θ, scorePIn_div_sub_approxScorePIn_tendsto_zero_ae θ hp hβ,
    ae_of_ae_map measurable_reversePath.aemeasurable hOut] with ω hω hin hout
  have hsum := hin.add hout; rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  have happ : approxScoreP θ (ω n) n =
      approxScorePIn θ (ω n) n + approxScorePIn θ.swapInOut (ω n).reverse n := by
    simp only [approxScoreP, approxScorePIn, tailIn, HRNState.inDegGtCount_reverse,
      ← θ.tildeDeltaOut_eq_swapInOut, θ.swapInOut_p, θ.swapInOut_alpha, θ.swapInOut_beta,
      θ.swapInOut_gamma]; ring
  rw [scoreP_eq θ hω n, happ]; ring

/-- Convergence in probability to `0` of the normalized exact $p$-score
$\frac{1}{n}\frac{\partial}{\partial p}\log L(\bm{\theta} \mid \mathbf{E})$ under `hrnPathLaw θ`. -/
theorem tendstoInMeasure_scoreP_div_zero (θ : HRNParams) (hp : 0 < θ.p)
    (hab : 0 < θ.alpha + θ.beta) (hbg : 0 < θ.beta + θ.gamma) (hβ : θ.beta < 1) :
    MeasureTheory.TendstoInMeasure (hrnPathLaw θ)
      (fun (n : ℕ) (ω : ℕ → HRNState) => (n : ℝ)⁻¹ * scoreP θ ω n)
      Filter.atTop (fun _ => 0) :=
  tendstoInMeasure_div_of_ae_sub θ (fun n ω => (n : ℝ)⁻¹ * scoreP θ ω n)
    (approxScoreP θ) 1
    (fun n => (measurable_const.mul (measurable_scoreP θ n)).aestronglyMeasurable)
    (by simpa only [one_mul] using scoreP_div_sub_approxScoreP_tendsto_zero_ae θ hp hβ)
    (tendstoInMeasure_approxScoreP_zero θ hp hab hbg hβ)

end

end Papers.arxiv_2101_04611
