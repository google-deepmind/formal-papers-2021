module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Astudillo, Daniel R. Jiang, Maximilian
   Balandat, Eytan Bakshy, Peter I. Frazier, "Multi-Step Budgeted Bayesian Optimization with
   Unknown Evaluation Costs", arXiv:2111.06537 (v1), https://arxiv.org/abs/2111.06537. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2111_06537.MDP
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Acquisition Functions and Closed-Form Gaussian Identities (Propositions 1 and 2)

This module formalizes the acquisition functions and closed-form Gaussian expectation identities
from Section 4.1 and Supplement Sections 2 and 3 of Raul Astudillo, Daniel R. Jiang, Maximilian
Balandat, Eytan Bakshy, and Peter I. Frazier, *Multi-Step Budgeted Bayesian Optimization with
Unknown Evaluation Costs* (`arXiv:2111.06537v1`), under standard Lean axioms:

1. **Classical Maximization Expected Improvement and Gaussian Expectation Identity**:
   - `Papers.arxiv_2111_06537.improvementDelta`: mean improvement
     $\Delta_{\mathcal{D}}(x) = \mu_{\mathcal{D}}^f(x) - u(\mathcal{D})$.
   - `Papers.arxiv_2111_06537.maxExpectedImprovement`: maximization expected improvement
     $\mathrm{EI}^f(x \mid \mathcal{D}) = \mathbb{E}[(f(x) - u(\mathcal{D}))^+ \mid \mathcal{D}]$
     and exact Bochner integral identity `integral_max_sub_gaussianReal`.
2. **One-Step Marginal Value $Q_1(x \mid \mathcal{D})$ (Proposition 1)**:
   - `Papers.arxiv_2111_06537.oneStepMarginalValue`, `logCostZeta`, `oneStepClosedForm`,
     `oneStepMarginalValue_eq_oneStepClosedForm`, `oneStepMarginalValue_knownCost`, and the
     general probability-space `IndepFun` theorem `prop_bcei_oneStepMarginalValue` expressed
     directly in terms of `MDP.stepReward`, `datasetUtility`, and `datasetCost`.
3. **Closed-Form Expressions for EI-PUC and EI-PUC-CC (Proposition 2)**:
   - `Papers.arxiv_2111_06537.costCoolingExponent`, `eiPucCcExpectation`, `eiPucExpectation`,
     `eiPucCcClosedForm`, `eiPucClosedForm`, `eiPucCcExpectation_eq_eiPucCcClosedForm`,
     `eiPucExpectation_eq_eiPucClosedForm`, known-cost specializations, and the general
     probability-space `IndepFun` theorems `prop_eipuc_cc_closedForm` and `prop_eipuc_closedForm`.

## Source correspondence

* Section 4.1 (Proposition 1) and Supplement Section 2 (Proposition 1):
  `improvementDelta`, `maxExpectedImprovement`, `integral_max_sub_gaussianReal`,
  `oneStepMarginalValue`, `logCostZeta`, `oneStepClosedForm`,
  `oneStepMarginalValue_eq_oneStepClosedForm`, `oneStepMarginalValue_eq_mul_cdf_of_lt`,
  `oneStepMarginalValue_eq_zero_of_le`, `oneStepMarginalValue_eq_expanded_of_pos`,
  `oneStepMarginalValue_knownCost`, `prop_bcei_oneStepMarginalValue`.
* Supplement Section 1 (lines 16–18 and 75) and Supplement Section 3 (Proposition 2):
  `maxExpectedImprovement_zero_zero`, `costCoolingExponent`, `eiPucCcExpectation`,
  `eiPucExpectation`, `eiPucCcClosedForm`, `eiPucClosedForm`,
  `eiPucCcExpectation_eq_eiPucCcClosedForm`, `eiPucExpectation_eq_eiPucClosedForm`,
  `eiPucCcExpectation_knownCost`, `eiPucExpectation_knownCost`,
  `prop_eipuc_cc_closedForm`, `prop_eipuc_closedForm`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_06537

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology NNReal

/-! ## Section 1: Classical Maximization Expected Improvement and Gaussian Integral Identity -/

section MaxExpectedImprovement

/-- Mean improvement $\Delta_{\mathcal{D}}(x) = \mu_{\mathcal{D}}^f(x) - u(\mathcal{D})$ of the
posterior objective mean $\mu_f$ over the current best observed utility $u_{\mathcal{D}}$. -/
def improvementDelta (μf uD : ℝ) : ℝ :=
  μf - uD

/-- Unfolding lemma for `improvementDelta`. -/
lemma improvementDelta_def (μf uD : ℝ) :
    improvementDelta μf uD = μf - uD := by rfl

/-- Mean improvement vanishes when the posterior mean equals the current best utility. -/
@[simp, grind =]
theorem improvementDelta_self (uD : ℝ) :
    improvementDelta uD uD = 0 := by
  simp [improvementDelta_def]

/-- Mean improvement over zero baseline utility equals the posterior mean. -/
@[simp, grind =]
theorem improvementDelta_zero_right (μf : ℝ) :
    improvementDelta μf 0 = μf := by
  simp [improvementDelta_def]

/-- Mean improvement for zero posterior mean equals the negated current best utility. -/
@[simp, grind =]
theorem improvementDelta_zero_left (uD : ℝ) :
    improvementDelta 0 uD = -uD := by
  simp [improvementDelta_def]

/-- Classical maximization Expected Improvement
$\mathrm{EI}^f(x \mid \mathcal{D}) = \mathbb{E}[(f(x) - u(\mathcal{D}))^+ \mid \mathcal{D}]$
for a Gaussian posterior $f(x) \mid \mathcal{D} \sim \mathcal{N}(\mu_f, \sigma_f^2)$ over current
best utility $u_{\mathcal{D}}$. -/
noncomputable def maxExpectedImprovement (uD μf σf : ℝ) : ℝ :=
  expectedImprovement μf uD σf

/-- Unfolding lemma for `maxExpectedImprovement`. -/
lemma maxExpectedImprovement_def (uD μf σf : ℝ) :
    maxExpectedImprovement uD μf σf = expectedImprovement μf uD σf := by rfl

/-- Closed-form expression for `maxExpectedImprovement` when $\sigma_f > 0$:
$\mathrm{EI}^f(x \mid \mathcal{D}) =
\Delta_{\mathcal{D}}(x)\Phi(\Delta_{\mathcal{D}}(x)/\sigma_f) +
\sigma_f \varphi(\Delta_{\mathcal{D}}(x)/\sigma_f)$. -/
theorem maxExpectedImprovement_of_pos {σf : ℝ} (hσ : 0 < σf) (uD μf : ℝ) :
    maxExpectedImprovement uD μf σf =
      improvementDelta μf uD * cdf (gaussianReal 0 1) (improvementDelta μf uD / σf) +
        σf * gaussianPDFReal 0 1 (improvementDelta μf uD / σf) := by
  rw [maxExpectedImprovement_def, expectedImprovement_of_pos hσ, standardizedImprovement_def,
    improvementDelta_def]

/-- Deterministic reduction of `maxExpectedImprovement` when $\sigma_f \le 0$. -/
theorem maxExpectedImprovement_of_nonpos {σf : ℝ} (hσ : σf ≤ 0) (uD μf : ℝ) :
    maxExpectedImprovement uD μf σf = max (μf - uD) 0 := by
  rw [maxExpectedImprovement_def, expectedImprovement_of_nonpos hσ]

/-- At zero posterior standard deviation, `maxExpectedImprovement` reduces to
$\max(\mu_f - u_{\mathcal{D}}, 0)$. -/
@[simp, grind =]
theorem maxExpectedImprovement_zero (uD μf : ℝ) :
    maxExpectedImprovement uD μf 0 = max (μf - uD) 0 :=
  maxExpectedImprovement_of_nonpos le_rfl uD μf

/-- Representation of `maxExpectedImprovement` via the unit expected improvement profile
$\psi_{\mathrm{EI}}(z) = z\Phi(z) + \varphi(z)$ when $\sigma_f > 0$. -/
theorem maxExpectedImprovement_eq_mul_unitExpectedImprovement {σf : ℝ} (hσ : 0 < σf)
    (uD μf : ℝ) :
    maxExpectedImprovement uD μf σf =
      σf * unitExpectedImprovement (improvementDelta μf uD / σf) := by
  rw [maxExpectedImprovement_def, expectedImprovement_eq_mul_unitExpectedImprovement hσ,
    standardizedImprovement_def, improvementDelta_def]

/-- When the posterior mean equals the current best utility ($\mu_f = u_{\mathcal{D}}$) and
$\sigma_f > 0$, `maxExpectedImprovement` equals $\sigma_f (2\pi)^{-1/2}$. -/
@[simp, grind =]
theorem maxExpectedImprovement_self {σf : ℝ} (hσ : 0 < σf) (uD : ℝ) :
    maxExpectedImprovement uD uD σf = σf * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [maxExpectedImprovement_eq_mul_unitExpectedImprovement hσ, improvementDelta_self, zero_div,
    unitExpectedImprovement_zero]

/-- Zero-mean, zero-threshold expected improvement identity
$\mathbb{E}[(\sigma_f Z)^+] = \sigma_f \mathbb{E}[Z^+] = \sigma_f (2\pi)^{-1/2}$ for
$\sigma_f > 0$. -/
theorem maxExpectedImprovement_zero_zero {σf : ℝ} (hσ : 0 < σf) :
    maxExpectedImprovement 0 0 σf = σf * (Real.sqrt (2 * Real.pi))⁻¹ :=
  maxExpectedImprovement_self hσ 0

/-- Nonnegativity of `maxExpectedImprovement` for all $u_{\mathcal{D}}, \mu_f, \sigma_f \in
\mathbb{R}$. -/
theorem maxExpectedImprovement_nonneg (uD μf σf : ℝ) :
    0 ≤ maxExpectedImprovement uD μf σf :=
  expectedImprovement_nonneg μf uD σf

/-- Strict positivity of `maxExpectedImprovement` whenever $\sigma_f > 0$. -/
theorem maxExpectedImprovement_pos (uD μf : ℝ) {σf : ℝ} (hσ : 0 < σf) :
    0 < maxExpectedImprovement uD μf σf :=
  expectedImprovement_pos μf uD hσ

/-- Monotonicity of `maxExpectedImprovement` in the posterior objective mean $\mu_f$. -/
theorem maxExpectedImprovement_mono_mean (uD σf : ℝ) :
    Monotone (fun μf ↦ maxExpectedImprovement uD μf σf) :=
  expectedImprovement_mono_yTarget uD σf

/-- Antitonicity of `maxExpectedImprovement` in the current best utility $u_{\mathcal{D}}$. -/
theorem maxExpectedImprovement_anti_bestUtility (μf σf : ℝ) :
    Antitone (fun uD ↦ maxExpectedImprovement uD μf σf) :=
  expectedImprovement_anti_mean μf σf

/-- Strict monotonicity of `maxExpectedImprovement` in the posterior standard deviation
$\sigma_f$ on $[0, \infty)$. -/
theorem strictMonoOn_maxExpectedImprovement_stdDev (uD μf : ℝ) :
    StrictMonoOn (maxExpectedImprovement uD μf) (Ici 0) :=
  strictMonoOn_expectedImprovement_stdDev μf uD

/-- Under noiseless observations, an already-measured point $o \in \mathcal{D}$ has deterministic
posterior $\sigma_f = 0$ at $\mu_f = o.\mathrm{objective} \le u(\mathcal{D})$, so its expected
improvement is `0`. -/
theorem maxExpectedImprovement_observed_eq_zero {X : Type*} {o : Observation X}
    {D : List (Observation X)} (ho : o ∈ D) :
    maxExpectedImprovement (datasetUtility D) o.objective 0 = 0 := by
  rw [maxExpectedImprovement_zero]
  exact max_eq_right (sub_nonpos.mpr (le_datasetUtility_of_mem ho))

/-- Pushforward of the standard Gaussian measure `gaussianReal 0 1` under the affine reflection
$z \mapsto \mu_f - \sigma_f z$ yields `gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩`. -/
private lemma gaussianReal_zero_one_map_sub_mul (μf σf : ℝ) :
    (gaussianReal 0 1).map (fun z : ℝ ↦ μf - σf * z) =
      gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩ := by
  have hcomp : (fun z : ℝ ↦ μf - σf * z) = (fun w : ℝ ↦ μf - w) ∘ (fun z : ℝ ↦ σf * z) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_sub]
  simp
  rfl

/-- Exact Gaussian measure integral representation of `maxExpectedImprovement` for all
$\sigma_f \ge 0$:
$\int_{\mathbb{R}} \max(y - u_{\mathcal{D}}, 0)\,\mathrm{d}\mathcal{N}(\mu_f, \sigma_f^2)(y) =
\mathrm{EI}^f(x \mid \mathcal{D})$. -/
theorem integral_max_sub_gaussianReal (uD μf : ℝ) {σf : ℝ} (hσ : 0 ≤ σf) :
    (∫ y : ℝ, max (y - uD) 0 ∂(gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩)) =
      maxExpectedImprovement uD μf σf := by
  rw [← gaussianReal_zero_one_map_sub_mul μf σf,
    integral_map (by fun_prop) (by fun_prop),
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero,
    maxExpectedImprovement_def, expectedImprovement_eq_integral_of_nonneg μf uD hσ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hsub : μf - σf * z - uD = μf - (uD + σf * z) := by ring
  rw [smul_eq_mul, hsub, mul_comm]

end MaxExpectedImprovement

/-! ## Section 2: One-Step Marginal Value $Q_1(x \mid \mathcal{D})$ and Proposition 1 -/

section OneStepMarginalValue

/-- Standardized log-cost budget threshold
$\zeta = (\ln(B - s(\mathcal{D})) - \mu_{\mathcal{D}}^{\ln c}(x)) / \sigma_{\mathcal{D}}^{\ln c}(x)$
governing whether a single evaluation fits within the remaining budget $B - s(\mathcal{D})$. -/
noncomputable def logCostZeta (sD B μc σc : ℝ) : ℝ :=
  (Real.log (B - sD) - μc) / σc

/-- Unfolding lemma for `logCostZeta`. -/
lemma logCostZeta_def (sD B μc σc : ℝ) :
    logCostZeta sD B μc σc = (Real.log (B - sD) - μc) / σc := by rfl

/-- One-step marginal value $Q_1(x \mid \mathcal{D}) =
\mathbb{E}_{y, w}[(y - u_{\mathcal{D}})^+ \mathbf{1}_{s_{\mathcal{D}} + e^w \le B}]$ under the
product measure of independent Gaussian posterior distributions
$f(x) \mid \mathcal{D} \sim \mathcal{N}(\mu_f, \sigma_f^2)$ and
$\ln c(x) \mid \mathcal{D} \sim \mathcal{N}(\mu_c, \sigma_c^2)$. -/
noncomputable def oneStepMarginalValue (uD sD B μf σf μc σc : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    max (p.1 - uD) 0 * (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp p.2)
    ∂((gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩).prod
      (gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩))

/-- Unfolding lemma for `oneStepMarginalValue`. -/
lemma oneStepMarginalValue_def (uD sD B μf σf μc σc : ℝ) :
    oneStepMarginalValue uD sD B μf σf μc σc =
      ∫ p : ℝ × ℝ,
        max (p.1 - uD) 0 * (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp p.2)
        ∂((gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩).prod
          (gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩)) := by rfl

/-- Closed-form Budgeted Constrained Expected Improvement expression for the one-step marginal
value $Q_1(x \mid \mathcal{D})$: equals $\mathrm{EI}^f(x \mid \mathcal{D}) \Phi(\zeta)$ when
$s(\mathcal{D}) < B$, and $0$ when $s(\mathcal{D}) \ge B$. -/
noncomputable def oneStepClosedForm (uD sD B μf σf μc σc : ℝ) : ℝ :=
  if sD < B then
    maxExpectedImprovement uD μf σf * cdf (gaussianReal 0 1) (logCostZeta sD B μc σc)
  else
    0

/-- Unfolding lemma for `oneStepClosedForm`. -/
lemma oneStepClosedForm_def (uD sD B μf σf μc σc : ℝ) :
    oneStepClosedForm uD sD B μf σf μc σc =
      if sD < B then
        maxExpectedImprovement uD μf σf * cdf (gaussianReal 0 1) (logCostZeta sD B μc σc)
      else
        0 := by rfl

/-- Formula for `oneStepClosedForm` when $s(\mathcal{D}) < B$. -/
@[simp, grind =]
theorem oneStepClosedForm_of_lt {sD B : ℝ} (h : sD < B) (uD μf σf μc σc : ℝ) :
    oneStepClosedForm uD sD B μf σf μc σc =
      maxExpectedImprovement uD μf σf * cdf (gaussianReal 0 1) (logCostZeta sD B μc σc) := by
  simp [oneStepClosedForm_def, h]

/-- Vanishing of `oneStepClosedForm` when $B \le s(\mathcal{D})$. -/
@[simp, grind =]
theorem oneStepClosedForm_of_le {sD B : ℝ} (h : B ≤ sD) (uD μf σf μc σc : ℝ) :
    oneStepClosedForm uD sD B μf σf μc σc = 0 := by
  simp [oneStepClosedForm_def, not_lt.mpr h]

/-- When $B \le s(\mathcal{D})$, the budget-feasibility indicator
$\mathbf{1}_{s(\mathcal{D}) + e^w \le B}$ vanishes identically for all $w \in \mathbb{R}$. -/
private lemma indicator_add_exp_eq_zero_of_le {sD B : ℝ} (h : B ≤ sD) (w : ℝ) :
    (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w) = 0 := by
  apply indicator_of_notMem
  rw [mem_Iic, not_le]
  linarith [Real.exp_pos w]

/-- When $s(\mathcal{D}) < B$, the budget-feasibility indicator
$\mathbf{1}_{s(\mathcal{D}) + e^w \le B}$ coincides with the half-line indicator
$\mathbf{1}_{w \le \ln(B - s(\mathcal{D}))}$. -/
private lemma indicator_add_exp_eq_indicator_Iic_log_of_lt {sD B : ℝ} (h : sD < B) (w : ℝ) :
    (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w) =
      (Iic (Real.log (B - sD))).indicator (fun _ ↦ (1 : ℝ)) w := by
  have hpos : 0 < B - sD := sub_pos.mpr h
  have hiff : sD + Real.exp w ≤ B ↔ w ≤ Real.log (B - sD) := by
    rw [← le_sub_iff_add_le']
    conv_lhs => rw [← Real.exp_log hpos]
    exact Real.exp_le_exp
  by_cases hw : w ≤ Real.log (B - sD)
  · rw [indicator_of_mem (mem_Iic.mpr (hiff.mpr hw)), indicator_of_mem (mem_Iic.mpr hw)]
  · rw [indicator_of_notMem (by simpa [mem_Iic, hiff] using hw),
      indicator_of_notMem (by simpa [mem_Iic] using hw)]

/-- Exact Gaussian integral of the log-normal budget feasibility indicator
$\mathbf{1}_{s(\mathcal{D}) + e^w \le B}$ for $\sigma_c > 0$: equals $\Phi(\zeta)$ when
$s(\mathcal{D}) < B$ and $0$ otherwise. -/
theorem integral_indicator_add_exp_gaussianReal (sD B μc : ℝ) {σc : ℝ} (hσc : 0 < σc) :
    (∫ w : ℝ, (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w)
      ∂(gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩)) =
      if sD < B then cdf (gaussianReal 0 1) (logCostZeta sD B μc σc) else 0 := by
  set vc : ℝ≥0 := ⟨σc ^ 2, sq_nonneg σc⟩
  have hvc : vc ≠ 0 := by
    intro h0
    have hsq : σc ^ 2 = 0 := congrArg NNReal.toReal h0
    exact (pow_ne_zero 2 hσc.ne') hsq
  by_cases hlt : sD < B
  · simp only [hlt, ↓reduceIte]
    have hfun : (fun w : ℝ ↦ (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w)) =
        (Iic (Real.log (B - sD))).indicator (fun _ ↦ (1 : ℝ)) :=
      funext (indicator_add_exp_eq_indicator_Iic_log_of_lt hlt)
    rw [hfun, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one μc hvc]
    have hsqrt : Real.sqrt (vc : ℝ) = σc := Real.sqrt_sq hσc.le
    rw [hsqrt, logCostZeta_def]
  · simp only [hlt, ↓reduceIte]
    have hle : B ≤ sD := not_lt.mp hlt
    have hfun : (fun w : ℝ ↦ (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w)) =
        fun _ ↦ (0 : ℝ) :=
      funext (indicator_add_exp_eq_zero_of_le hle)
    rw [hfun, integral_zero]

/-- Every real Gaussian measure is $s$-finite. -/
private lemma sfinite_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    SFinite (gaussianReal μ v) := by
  have : SigmaFinite (gaussianReal μ v) := IsFiniteMeasure.toSigmaFinite (gaussianReal μ v)
  infer_instance

/-- Product-measure factorization of the Bochner integral of a separable product $f(y) g(w)$
with respect to a product of two real Gaussian measures. -/
private lemma integral_prod_mul_gaussianReal (μ₁ : ℝ) (v₁ : ℝ≥0) (μ₂ : ℝ) (v₂ : ℝ≥0)
    (f g : ℝ → ℝ) :
    (∫ p : ℝ × ℝ, f p.1 * g p.2 ∂((gaussianReal μ₁ v₁).prod (gaussianReal μ₂ v₂))) =
      (∫ y : ℝ, f y ∂(gaussianReal μ₁ v₁)) * (∫ w : ℝ, g w ∂(gaussianReal μ₂ v₂)) :=
  @integral_prod_mul ℝ ℝ _ _ (gaussianReal μ₁ v₁) (gaussianReal μ₂ v₂)
    (sfinite_gaussianReal μ₂ v₂) (sfinite_gaussianReal μ₁ v₁) ℝ _ f g

/-- Closed-form expression for the one-step marginal value $Q_1(x \mid \mathcal{D})$ under
independent Gaussian posterior distributions on $f(x)$ and $\ln c(x)$:
$Q_1(x \mid \mathcal{D}) = \mathrm{EI}^f(x \mid \mathcal{D}) \Phi(\zeta)$ if
$s(\mathcal{D}) < B$, and $0$ otherwise. -/
theorem oneStepMarginalValue_eq_oneStepClosedForm (uD sD B μf μc : ℝ) {σf σc : ℝ}
    (hσf : 0 ≤ σf) (hσc : 0 < σc) :
    oneStepMarginalValue uD sD B μf σf μc σc =
      oneStepClosedForm uD sD B μf σf μc σc := by
  rw [oneStepMarginalValue_def,
    integral_prod_mul_gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩ μc ⟨σc ^ 2, sq_nonneg σc⟩
      (fun y : ℝ ↦ max (y - uD) 0)
      (fun w : ℝ ↦ (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w)),
    integral_max_sub_gaussianReal uD μf hσf,
    integral_indicator_add_exp_gaussianReal sD B μc hσc,
    oneStepClosedForm_def]
  split_ifs
  · rfl
  · exact mul_zero _

/-- When the evaluation cost $c > 0$ is known ($\sigma_c = 0$ and $\mu_c = \ln c$), the one-step
marginal value equals $\mathrm{EI}^f(x \mid \mathcal{D})$ if $s(\mathcal{D}) + c \le B$ and $0$
otherwise. -/
theorem oneStepMarginalValue_knownCost (uD sD B μf : ℝ) {σf c : ℝ}
    (hσf : 0 ≤ σf) (hc : 0 < c) :
    oneStepMarginalValue uD sD B μf σf (Real.log c) 0 =
      if sD + c ≤ B then maxExpectedImprovement uD μf σf else 0 := by
  rw [oneStepMarginalValue_def,
    integral_prod_mul_gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩ (Real.log c) ⟨0 ^ 2, sq_nonneg 0⟩
      (fun y : ℝ ↦ max (y - uD) 0)
      (fun w : ℝ ↦ (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp w)),
    integral_max_sub_gaussianReal uD μf hσf]
  have hgauss : gaussianReal (Real.log c) ⟨0 ^ 2, sq_nonneg 0⟩ = Measure.dirac (Real.log c) := by
    have hzero : (⟨(0 : ℝ) ^ 2, sq_nonneg (0 : ℝ)⟩ : ℝ≥0) = (0 : ℝ≥0) := Subtype.ext (by norm_num)
    exact (congrArg (gaussianReal (Real.log c)) hzero).trans (gaussianReal_zero_var (Real.log c))
  rw [hgauss, integral_dirac, Real.exp_log hc]
  by_cases hle : sD + c ≤ B
  · rw [indicator_of_mem (mem_Iic.mpr hle), mul_one]; simp [hle]
  · rw [indicator_of_notMem (by simpa [mem_Iic] using hle), mul_zero]; simp [hle]

/-- When the cumulative spent cost is strictly below the budget ($s(\mathcal{D}) < B$), the
one-step marginal value factors as $\mathrm{EI}^f(x \mid \mathcal{D}) \Phi(\zeta)$. -/
theorem oneStepMarginalValue_eq_mul_cdf_of_lt (uD μf μc : ℝ) {sD B σf σc : ℝ}
    (hB : sD < B) (hσf : 0 ≤ σf) (hσc : 0 < σc) :
    oneStepMarginalValue uD sD B μf σf μc σc =
      maxExpectedImprovement uD μf σf * cdf (gaussianReal 0 1) (logCostZeta sD B μc σc) := by
  rw [oneStepMarginalValue_eq_oneStepClosedForm uD sD B μf μc hσf hσc,
    oneStepClosedForm_of_lt hB]

/-- When the budget is already met or exceeded ($B \le s(\mathcal{D})$), the one-step marginal
value $Q_1(x \mid \mathcal{D})$ is identically zero for all posterior parameters. -/
theorem oneStepMarginalValue_eq_zero_of_le (uD μf σf μc σc : ℝ) {sD B : ℝ} (hB : B ≤ sD) :
    oneStepMarginalValue uD sD B μf σf μc σc = 0 := by
  rw [oneStepMarginalValue_def]
  have hfun : (fun p : ℝ × ℝ ↦
      max (p.1 - uD) 0 * (Iic B).indicator (fun _ ↦ (1 : ℝ)) (sD + Real.exp p.2)) =
      fun _ ↦ (0 : ℝ) := by
    ext p
    rw [indicator_add_exp_eq_zero_of_le hB p.2, mul_zero]
  rw [hfun, integral_zero]

/-- Explicit expanded closed-form formula for $Q_1(x \mid \mathcal{D})$ when
$s(\mathcal{D}) < B$, $\sigma_f > 0$, and $\sigma_c > 0$. -/
theorem oneStepMarginalValue_eq_expanded_of_pos (uD μf μc : ℝ) {sD B σf σc : ℝ}
    (hB : sD < B) (hσf : 0 < σf) (hσc : 0 < σc) :
    oneStepMarginalValue uD sD B μf σf μc σc =
      (improvementDelta μf uD * cdf (gaussianReal 0 1) (improvementDelta μf uD / σf) +
        σf * gaussianPDFReal 0 1 (improvementDelta μf uD / σf)) *
        cdf (gaussianReal 0 1) ((Real.log (B - sD) - μc) / σc) := by
  rw [oneStepMarginalValue_eq_mul_cdf_of_lt uD μf μc hB hσf.le hσc,
    maxExpectedImprovement_of_pos hσf, logCostZeta_def]

/-- Nonnegativity of the one-step marginal value $Q_1(x \mid \mathcal{D})$ for all parameters. -/
theorem oneStepMarginalValue_nonneg (uD sD B μf σf μc σc : ℝ) :
    0 ≤ oneStepMarginalValue uD sD B μf σf μc σc := by
  rw [oneStepMarginalValue_def]
  refine integral_nonneg fun p ↦ mul_nonneg (le_max_right _ _) ?_
  exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-- Strict positivity of the one-step marginal value $Q_1(x \mid \mathcal{D})$ whenever
$s(\mathcal{D}) < B$, $\sigma_f > 0$, and $\sigma_c > 0$. -/
theorem oneStepMarginalValue_pos (uD μf μc : ℝ) {sD B σf σc : ℝ}
    (hB : sD < B) (hσf : 0 < σf) (hσc : 0 < σc) :
    0 < oneStepMarginalValue uD sD B μf σf μc σc := by
  rw [oneStepMarginalValue_eq_mul_cdf_of_lt uD μf μc hB hσf.le hσc]
  exact mul_pos (maxExpectedImprovement_pos uD μf hσf)
    (cdf_gaussianReal_pos 0 one_ne_zero _)

/-- **Proposition 1 on an arbitrary probability space**: given any probability space
$(\Omega, \mu)$ representing the posterior distribution given
a nonempty observation dataset $\mathcal{D}$, if $f(x)$ and $\ln c(x)$ are independent Gaussian
random variables (`IndepFun`) with $f(x) \sim \mathcal{N}(\mu_f, \sigma_f^2)$ and
$\ln c(x) \sim \mathcal{N}(\mu_c, \sigma_c^2)$ ($\sigma_f \ge 0$, $\sigma_c > 0$), then the
one-step marginal value expressed via `stepReward` equals `oneStepClosedForm`:
$$\mathbb{E}\bigl[r(\mathcal{D}, \mathcal{D} \cup \{(x, f(x), c(x))\})
  \mathbf{1}_{s(\mathcal{D}) + c(x) \le B}\bigr] =
  \mathrm{EI}^f(x \mid \mathcal{D})\,\Phi(\zeta)\,\mathbf{1}_{s(\mathcal{D}) < B}.$$ -/
theorem prop_bcei_oneStepMarginalValue {X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : List (Observation X)} (hD : D ≠ []) (x : X) (B μf μc : ℝ) {σf σc : ℝ}
    (hσf : 0 ≤ σf) (hσc : 0 < σc)
    {fX logCX : Ω → ℝ} (hfM : AEMeasurable fX μ) (hcM : AEMeasurable logCX μ)
    (hIndep : IndepFun fX logCX μ)
    (hfLaw : μ.map fX = gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩)
    (hcLaw : μ.map logCX = gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩) :
    (∫ ω : Ω,
      stepReward D (D ++ [⟨x, fX ω, Real.exp (logCX ω), Real.exp_pos _⟩]) *
        (Iic B).indicator (fun _ ↦ (1 : ℝ)) (datasetCost D + Real.exp (logCX ω)) ∂μ) =
      oneStepClosedForm (datasetUtility D) (datasetCost D) B μf σf μc σc := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    max (p.1 - datasetUtility D) 0 *
      (Iic B).indicator (fun _ ↦ (1 : ℝ)) (datasetCost D + Real.exp p.2)
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ max (p.1 - datasetUtility D) 0) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦
        (Iic B).indicator (fun _ ↦ (1 : ℝ)) (datasetCost D + Real.exp p.2)) :=
      (measurable_const.indicator measurableSet_Iic).comp
        (measurable_const.add (Real.measurable_exp.comp measurable_snd))
    exact h1.mul h2
  have hcongr : (fun ω : Ω ↦
      stepReward D (D ++ [⟨x, fX ω, Real.exp (logCX ω), Real.exp_pos _⟩]) *
        (Iic B).indicator (fun _ ↦ (1 : ℝ)) (datasetCost D + Real.exp (logCX ω))) =
      fun ω : Ω ↦ F (fX ω, logCX ω) := by
    ext ω
    rw [stepReward_append_singleton_eq_max_sub hD]
  rw [hcongr]
  have hmap := integral_map (hfM.prodMk hcM) hF_meas.aestronglyMeasurable
  rw [← hmap, hIndep.map_prod_eq_prod_map_map hfM hcM, hfLaw, hcLaw]
  exact oneStepMarginalValue_eq_oneStepClosedForm (datasetUtility D) (datasetCost D) B μf μc
    hσf hσc

end OneStepMarginalValue

/-! ## Section 3: Closed-Form Expressions of EI-PUC and EI-PUC-CC (Proposition 2) -/

section CostAwareBaselines

/-- Cost-cooling exponent $\nu = (B - s(\mathcal{D})) / B$ equal to the ratio between the
remaining budget and the initial budget $B$. -/
noncomputable def costCoolingExponent (sD B : ℝ) : ℝ :=
  (B - sD) / B

/-- Unfolding lemma for `costCoolingExponent`. -/
lemma costCoolingExponent_def (sD B : ℝ) :
    costCoolingExponent sD B = (B - sD) / B := by rfl

/-- At the initial state $s(\mathcal{D}) = 0$ with $B \ne 0$, the cost-cooling exponent equals
$\nu = 1$ (recovering standard EI-PUC). -/
@[simp, grind =]
theorem costCoolingExponent_zero_left {B : ℝ} (hB : B ≠ 0) :
    costCoolingExponent 0 B = 1 := by
  rw [costCoolingExponent_def, sub_zero, div_self hB]

/-- When the spent cost equals the budget $B \ne 0$, the cost-cooling exponent vanishes
($\nu = 0$). -/
@[simp, grind =]
theorem costCoolingExponent_self {B : ℝ} (_hB : B ≠ 0) :
    costCoolingExponent B B = 0 := by
  simp [costCoolingExponent_def]

/-- Strict positivity of the cost-cooling exponent $\nu = (B - s(\mathcal{D})) / B$ when
$s(\mathcal{D}) < B$ and $0 < B$. -/
theorem costCoolingExponent_pos {sD B : ℝ} (hlt : sD < B) (hB : 0 < B) :
    0 < costCoolingExponent sD B :=
  div_pos (sub_pos.mpr hlt) hB

/-- Upper bound $\nu \le 1$ on the cost-cooling exponent when $0 \le s(\mathcal{D})$ and
$0 < B$. -/
theorem costCoolingExponent_le_one {sD B : ℝ} (hs : 0 ≤ sD) (hB : 0 < B) :
    costCoolingExponent sD B ≤ 1 := by
  rw [costCoolingExponent_def, div_le_one hB]
  linarith

/-- Expected Improvement per Unit of Cost with Cost Cooling (EI-PUC-CC), defined as the posterior
expectation $\mathbb{E}_{\mathcal{D}}[(f(x) - u_{\mathcal{D}})^+ / c(x)^\nu]$ under independent
Gaussian posteriors $f(x) \mid \mathcal{D} \sim \mathcal{N}(\mu_f, \sigma_f^2)$ and
$\ln c(x) \mid \mathcal{D} \sim \mathcal{N}(\mu_c, \sigma_c^2)$ with $c(x) = \exp(\ln c(x))$. -/
noncomputable def eiPucCcExpectation (ν uD μf σf μc σc : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, max (p.1 - uD) 0 / (Real.exp p.2) ^ ν
    ∂((gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩).prod
      (gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩))

/-- Unfolding lemma for `eiPucCcExpectation`. -/
lemma eiPucCcExpectation_def (ν uD μf σf μc σc : ℝ) :
    eiPucCcExpectation ν uD μf σf μc σc =
      ∫ p : ℝ × ℝ, max (p.1 - uD) 0 / (Real.exp p.2) ^ ν
        ∂((gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩).prod
          (gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩)) := by rfl

/-- Expected Improvement per Unit of Cost (EI-PUC), defined as the special case $\nu = 1$ of
`eiPucCcExpectation`:
$\mathbb{E}_{\mathcal{D}}[(f(x) - u_{\mathcal{D}})^+ / c(x)]$. -/
noncomputable def eiPucExpectation (uD μf σf μc σc : ℝ) : ℝ :=
  eiPucCcExpectation 1 uD μf σf μc σc

/-- Unfolding lemma for `eiPucExpectation`. -/
lemma eiPucExpectation_def (uD μf σf μc σc : ℝ) :
    eiPucExpectation uD μf σf μc σc = eiPucCcExpectation 1 uD μf σf μc σc := by rfl

/-- Closed-form analytical expression for EI-PUC-CC under independent Gaussian posteriors on
$f(x)$ and $\ln c(x)$:
$\mathrm{EI}^f(x \mid \mathcal{D}) \exp(-\nu \mu_c + \nu^2 \sigma_c^2 / 2)$. -/
noncomputable def eiPucCcClosedForm (ν uD μf σf μc σc : ℝ) : ℝ :=
  maxExpectedImprovement uD μf σf * Real.exp (-ν * μc + ν ^ 2 * σc ^ 2 / 2)

/-- Unfolding lemma for `eiPucCcClosedForm`. -/
lemma eiPucCcClosedForm_def (ν uD μf σf μc σc : ℝ) :
    eiPucCcClosedForm ν uD μf σf μc σc =
      maxExpectedImprovement uD μf σf * Real.exp (-ν * μc + ν ^ 2 * σc ^ 2 / 2) := by rfl

/-- Closed-form analytical expression for EI-PUC ($\nu = 1$) under independent Gaussian
posteriors on $f(x)$ and $\ln c(x)$:
$\mathrm{EI}^f(x \mid \mathcal{D}) \exp(-\mu_c + \sigma_c^2 / 2)$. -/
noncomputable def eiPucClosedForm (uD μf σf μc σc : ℝ) : ℝ :=
  maxExpectedImprovement uD μf σf * Real.exp (-μc + σc ^ 2 / 2)

/-- Unfolding lemma for `eiPucClosedForm`. -/
lemma eiPucClosedForm_def (uD μf σf μc σc : ℝ) :
    eiPucClosedForm uD μf σf μc σc =
      maxExpectedImprovement uD μf σf * Real.exp (-μc + σc ^ 2 / 2) := by rfl

/-- At $\nu = 1$, `eiPucCcClosedForm` specializes to `eiPucClosedForm`. -/
@[simp, grind =]
theorem eiPucCcClosedForm_one (uD μf σf μc σc : ℝ) :
    eiPucCcClosedForm 1 uD μf σf μc σc = eiPucClosedForm uD μf σf μc σc := by
  simp [eiPucCcClosedForm_def, eiPucClosedForm_def]

/-- Exact Gaussian expectation of the inverse cooled cost
$\mathbb{E}[c(x)^{-\nu}] =
\int_{\mathbb{R}} \exp(-\nu w)\,\mathrm{d}\mathcal{N}(\mu_c, \sigma_c^2)(w) =
\exp(-\nu \mu_c + \nu^2 \sigma_c^2 / 2)$ via the Gaussian moment generating function. -/
theorem integral_exp_neg_mul_gaussianReal (ν μc σc : ℝ) :
    (∫ w : ℝ, Real.exp (-ν * w) ∂(gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩)) =
      Real.exp (-ν * μc + ν ^ 2 * σc ^ 2 / 2) := by
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := μc) (v := ⟨σc ^ 2, sq_nonneg σc⟩)) (-ν)
  dsimp [mgf] at hmgf
  rw [hmgf]
  congr 1
  change μc * -ν + σc ^ 2 * (-ν) ^ 2 / 2 = -ν * μc + ν ^ 2 * σc ^ 2 / 2
  ring

/-- Closed-form expression for EI-PUC-CC under independent Gaussian posteriors on $f(x)$ and
$\ln c(x)$:
$\mathbb{E}_{\mathcal{D}}[(f(x) - u_{\mathcal{D}})^+ / c(x)^\nu] =
\mathrm{EI}^f(x \mid \mathcal{D}) \exp(-\nu \mu_c + \nu^2 \sigma_c^2 / 2)$. -/
theorem eiPucCcExpectation_eq_eiPucCcClosedForm (ν uD μf μc σc : ℝ) {σf : ℝ} (hσf : 0 ≤ σf) :
    eiPucCcExpectation ν uD μf σf μc σc = eiPucCcClosedForm ν uD μf σf μc σc := by
  rw [eiPucCcExpectation_def]
  have hfun : (fun p : ℝ × ℝ ↦ max (p.1 - uD) 0 / (Real.exp p.2) ^ ν) =
      fun p : ℝ × ℝ ↦ max (p.1 - uD) 0 * Real.exp (-ν * p.2) := by
    ext p
    rw [← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  rw [hfun,
    integral_prod_mul_gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩ μc ⟨σc ^ 2, sq_nonneg σc⟩
      (fun y : ℝ ↦ max (y - uD) 0) (fun w : ℝ ↦ Real.exp (-ν * w)),
    integral_max_sub_gaussianReal uD μf hσf,
    integral_exp_neg_mul_gaussianReal ν μc σc,
    eiPucCcClosedForm_def]

/-- Closed-form expression for EI-PUC ($\nu = 1$) under independent Gaussian posteriors on $f(x)$
and $\ln c(x)$:
$\mathbb{E}_{\mathcal{D}}[(f(x) - u_{\mathcal{D}})^+ / c(x)] =
\mathrm{EI}^f(x \mid \mathcal{D}) \exp(-\mu_c + \sigma_c^2 / 2)$. -/
theorem eiPucExpectation_eq_eiPucClosedForm (uD μf μc σc : ℝ) {σf : ℝ} (hσf : 0 ≤ σf) :
    eiPucExpectation uD μf σf μc σc = eiPucClosedForm uD μf σf μc σc := by
  rw [eiPucExpectation_def, eiPucCcExpectation_eq_eiPucCcClosedForm 1 uD μf μc σc hσf,
    eiPucCcClosedForm_one]

/-- **Proposition 2 on an arbitrary probability space**: for any real
exponent $\nu$ (in particular $\nu > 0$) and independent Gaussian posterior random variables
$f(x) \sim \mathcal{N}(\mu_f, \sigma_f^2)$ and $\ln c(x) \sim \mathcal{N}(\mu_c, \sigma_c^2)$ on
$(\Omega, \mu)$ given a nonempty dataset $\mathcal{D}$,
$$\mathbb{E}_{\mathcal{D}}\bigl[(f(x) - u(\mathcal{D}))^+ / c(x)^\nu\bigr] =
  \mathrm{EI}^f(x \mid \mathcal{D})\exp(-\nu \mu_c + \nu^2 \sigma_c^2 / 2).$$ -/
theorem prop_eipuc_cc_closedForm {X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : List (Observation X)} (hD : D ≠ []) (x : X) (ν μf μc σc : ℝ) {σf : ℝ} (hσf : 0 ≤ σf)
    {fX logCX : Ω → ℝ} (hfM : AEMeasurable fX μ) (hcM : AEMeasurable logCX μ)
    (hIndep : IndepFun fX logCX μ)
    (hfLaw : μ.map fX = gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩)
    (hcLaw : μ.map logCX = gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩) :
    (∫ ω : Ω,
      stepReward D (D ++ [⟨x, fX ω, Real.exp (logCX ω), Real.exp_pos _⟩]) /
        (Real.exp (logCX ω)) ^ ν ∂μ) =
      eiPucCcClosedForm ν (datasetUtility D) μf σf μc σc := by
  let F : ℝ × ℝ → ℝ := fun p ↦ max (p.1 - datasetUtility D) 0 / (Real.exp p.2) ^ ν
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ max (p.1 - datasetUtility D) 0) := by fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ (Real.exp p.2) ^ ν) :=
      (Real.measurable_exp.comp measurable_snd).pow_const ν
    exact h1.div h2
  have hcongr : (fun ω : Ω ↦
      stepReward D (D ++ [⟨x, fX ω, Real.exp (logCX ω), Real.exp_pos _⟩]) /
        (Real.exp (logCX ω)) ^ ν) =
      fun ω : Ω ↦ F (fX ω, logCX ω) := by
    ext ω
    rw [stepReward_append_singleton_eq_max_sub hD]
  rw [hcongr]
  have hmap := integral_map (hfM.prodMk hcM) hF_meas.aestronglyMeasurable
  rw [← hmap, hIndep.map_prod_eq_prod_map_map hfM hcM, hfLaw, hcLaw]
  exact eiPucCcExpectation_eq_eiPucCcClosedForm ν (datasetUtility D) μf μc σc hσf

/-- Special case $\nu = 1$ of Proposition 2 for EI-PUC on an arbitrary probability space. -/
theorem prop_eipuc_closedForm {X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : List (Observation X)} (hD : D ≠ []) (x : X) (μf μc σc : ℝ) {σf : ℝ} (hσf : 0 ≤ σf)
    {fX logCX : Ω → ℝ} (hfM : AEMeasurable fX μ) (hcM : AEMeasurable logCX μ)
    (hIndep : IndepFun fX logCX μ)
    (hfLaw : μ.map fX = gaussianReal μf ⟨σf ^ 2, sq_nonneg σf⟩)
    (hcLaw : μ.map logCX = gaussianReal μc ⟨σc ^ 2, sq_nonneg σc⟩) :
    (∫ ω : Ω,
      stepReward D (D ++ [⟨x, fX ω, Real.exp (logCX ω), Real.exp_pos _⟩]) /
        Real.exp (logCX ω) ∂μ) =
      eiPucClosedForm (datasetUtility D) μf σf μc σc := by
  have h := prop_eipuc_cc_closedForm hD x 1 μf μc σc hσf hfM hcM hIndep hfLaw hcLaw
  simpa only [Real.rpow_one, eiPucCcClosedForm_one] using h

/-- When the evaluation cost $c > 0$ is known ($\sigma_c = 0$ and $\mu_c = \ln c$), EI-PUC-CC
reduces to $\mathrm{EI}^f(x \mid \mathcal{D}) / c^\nu$. -/
theorem eiPucCcExpectation_knownCost (ν uD μf : ℝ) {σf c : ℝ} (hσf : 0 ≤ σf) (hc : 0 < c) :
    eiPucCcExpectation ν uD μf σf (Real.log c) 0 = maxExpectedImprovement uD μf σf / c ^ ν := by
  rw [eiPucCcExpectation_eq_eiPucCcClosedForm ν uD μf (Real.log c) 0 hσf,
    eiPucCcClosedForm_def]
  have hexp : Real.exp (-ν * Real.log c + ν ^ 2 * 0 ^ 2 / 2) = (c ^ ν)⁻¹ := by
    have harg : -ν * Real.log c + ν ^ 2 * 0 ^ 2 / 2 = -(Real.log c * ν) := by ring
    rw [harg, Real.exp_neg, Real.exp_mul, Real.exp_log hc]
  rw [hexp, div_eq_mul_inv]

/-- When the evaluation cost $c > 0$ is known ($\sigma_c = 0$ and $\mu_c = \ln c$), EI-PUC
reduces to the classical value-to-cost ratio $\mathrm{EI}^f(x \mid \mathcal{D}) / c$. -/
theorem eiPucExpectation_knownCost (uD μf : ℝ) {σf c : ℝ} (hσf : 0 ≤ σf) (hc : 0 < c) :
    eiPucExpectation uD μf σf (Real.log c) 0 = maxExpectedImprovement uD μf σf / c := by
  rw [eiPucExpectation_def, eiPucCcExpectation_knownCost 1 uD μf hσf hc, Real.rpow_one]

/-- For a zero-mean Gaussian arm with standard deviation $\varepsilon > 0$ and known evaluation
cost $c = \varepsilon$ over baseline utility $u_{\mathcal{D}} = 0$, the EI-PUC score equals
$\mathbb{E}[Z^+] = (2\pi)^{-1/2}$ independently of $\varepsilon$. -/
theorem eiPucExpectation_lowVarianceArm {ε : ℝ} (hε : 0 < ε) :
    eiPucExpectation 0 0 ε (Real.log ε) 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [eiPucExpectation_knownCost 0 0 hε.le hε, maxExpectedImprovement_zero_zero hε,
    mul_div_cancel_left₀ _ hε.ne']

/-- For a zero-mean unit-variance Gaussian arm with known evaluation cost $c = 1 + \delta > 0$
over baseline utility $u_{\mathcal{D}} = 0$, the EI-PUC score equals
$(2\pi)^{-1/2} / (1 + \delta)$. -/
theorem eiPucExpectation_highVarianceArm {δ : ℝ} (hδ : 0 < 1 + δ) :
    eiPucExpectation 0 0 1 (Real.log (1 + δ)) 0 = (Real.sqrt (2 * Real.pi))⁻¹ / (1 + δ) := by
  rw [eiPucExpectation_knownCost 0 0 zero_le_one hδ, maxExpectedImprovement_zero_zero zero_lt_one,
    one_mul]

/-- In the unbounded-approximation-ratio instance, every low-variance arm ($\sigma_f = \varepsilon$,
$c = \varepsilon$) has strictly larger EI-PUC score than the high-variance arm ($\sigma_f = 1$,
$c = 1 + \delta$) for any $\varepsilon > 0$ and $\delta > 0$. -/
theorem eiPucExpectation_highVarianceArm_lt_lowVarianceArm {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    eiPucExpectation 0 0 1 (Real.log (1 + δ)) 0 <
      eiPucExpectation 0 0 ε (Real.log ε) 0 := by
  have h1δ : 1 < 1 + δ := by linarith
  have hpos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  rw [eiPucExpectation_highVarianceArm (by linarith), eiPucExpectation_lowVarianceArm hε]
  exact div_lt_self hpos h1δ

end CostAwareBaselines

end Papers.arxiv_2111_06537
