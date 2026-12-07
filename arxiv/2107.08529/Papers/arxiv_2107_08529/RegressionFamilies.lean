module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Tsao, "Regression model selection via log-likelihood ratio and constrained minimum criterion",
arXiv:2107.08529 (v2), https://arxiv.org/abs/2107.08529. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Positivity

/-!
# Regression Model Families: Gaussian Linear, Binomial Logistic, and Poisson Log-Linear

Exact log-likelihood functions, log-likelihood ratio identities, link-function inverses and strict
monotonicity, cumulant strict convexity, score-equation global optimality characterizations, and
full-column-rank global maximum-likelihood uniqueness for the three regression families studied in
Section 3 of Min Tsao's paper on regression model selection via log-likelihood ratio and the
constrained minimum criterion:

1. **Gaussian linear regression** ($y = X \beta + \varepsilon$,
   $\varepsilon \sim N(0, \sigma^2 I)$): normalizing-constant cancellation in log-likelihood
   differences, global MLE optimality and strict uniqueness of `multipleOlsEstimate X y`, and exact
   quadratic-form representation of $-2 \{ l(\beta) - l(\hat{\beta}) \}$ around normal-equation
   solutions.
2. **Binomial logistic regression** ($Y_i \sim \mathrm{Binomial}(m, \pi_i)$,
   $\mathrm{logit}(\pi_i) = x_{ri}\beta$): `logisticLink` and `logitLink` inverse identities and
   strict monotonicity, cancellation of $\ln \binom{m}{y_i}$ in log-likelihood differences,
   equivalence with the binomial log-probability sum, strict convexity of
   $\eta \mapsto \ln(1 + \exp(\eta))$, variational equivalence between global MLE optimality and
   the logistic score equations, and strict uniqueness of the global MLE under injective `X.mulVec`.
3. **Poisson log-linear regression** ($Y_i \sim \mathrm{Poisson}(\mu_i)$,
   $\ln(\mu_i) = x_{ri}\beta$): cancellation of $\ln(y_i!)$ in log-likelihood differences,
   variational equivalence between global MLE optimality and the Poisson score equations, and
   strict uniqueness of the global MLE under injective `X.mulVec`.
4. **Multi-observation full-rank witnesses**: concrete 3-observation, 1-predictor (`n = 3, p = 1`)
   exact closed-form MLE witnesses with score-zero verification and strict global uniqueness for
   all three regression families.

## Main declarations

- `Papers.arxiv_2107_08529.gaussianLinearLogLik`,
  `Papers.arxiv_2107_08529.gaussianLinearLogLik_sub_eq`,
  `Papers.arxiv_2107_08529.gaussianLinearLogLik_le_multipleOlsEstimate`,
  `Papers.arxiv_2107_08529.isMaxOn_gaussianLinearLogLik_iff_eq_multipleOlsEstimate`,
  `Papers.arxiv_2107_08529.gaussianLinearLogLikRatio_eq`: Gaussian linear regression
  log-likelihood, global MLE optimality and strict uniqueness of `multipleOlsEstimate`, and
  log-likelihood ratio.
- `Papers.arxiv_2107_08529.logisticLink`, `Papers.arxiv_2107_08529.logitLink`,
  `Papers.arxiv_2107_08529.logisticLink_pos`, `Papers.arxiv_2107_08529.logisticLink_lt_one`,
  `Papers.arxiv_2107_08529.one_sub_logisticLink`,
  `Papers.arxiv_2107_08529.logisticLink_div_one_sub`,
  `Papers.arxiv_2107_08529.logitLink_logisticLink`,
  `Papers.arxiv_2107_08529.logisticLink_logitLink`,
  `Papers.arxiv_2107_08529.strictMono_logisticLink`,
  `Papers.arxiv_2107_08529.strictMonoOn_logitLink`,
  `Papers.arxiv_2107_08529.log_logisticLink`,
  `Papers.arxiv_2107_08529.log_one_sub_logisticLink`: canonical logistic/logit link API.
- `Papers.arxiv_2107_08529.logisticLogLik`, `Papers.arxiv_2107_08529.logisticLogLik_sub_eq`,
  `Papers.arxiv_2107_08529.logisticLogLik_eq_sum_log_prob`,
  `Papers.arxiv_2107_08529.logisticLogLik_eq_sum_log_prob_of_le`,
  `Papers.arxiv_2107_08529.log_one_add_exp_sub_ge`,
  `Papers.arxiv_2107_08529.log_one_add_exp_sub_gt`,
  `Papers.arxiv_2107_08529.logisticLogLik_sub_eq_of_score_eq_zero`,
  `Papers.arxiv_2107_08529.isMaxOn_logisticLogLik_iff_score_eq_zero`,
  `Papers.arxiv_2107_08529.eq_of_isMaxOn_logisticLogLik`: Binomial logistic regression
  log-likelihood, cumulant strict convexity, score-equation optimality equivalence, and global MLE
  uniqueness.
- `Papers.arxiv_2107_08529.poissonLogLik`, `Papers.arxiv_2107_08529.poissonLogLik_sub_eq`,
  `Papers.arxiv_2107_08529.poissonLogLik_sub_eq_of_score_eq_zero`,
  `Papers.arxiv_2107_08529.isMaxOn_poissonLogLik_iff_score_eq_zero`,
  `Papers.arxiv_2107_08529.eq_of_isMaxOn_poissonLogLik`: Poisson log-linear regression
  log-likelihood, score-equation optimality equivalence, and global MLE uniqueness.
- `Papers.arxiv_2107_08529.gaussianLinear_fin_three_one_witness`,
  `Papers.arxiv_2107_08529.logistic_fin_three_one_witness`,
  `Papers.arxiv_2107_08529.poisson_fin_three_one_witness`: concrete 3-observation, 1-predictor
  full-rank exact MLE witnesses for the three regression families.

## Source correspondence

From Min Tsao, "Regression model selection via log-likelihood ratio and constrained minimum
criterion", `arXiv:2107.08529v2` (`main.tex`, Section 3):

- Section 3.1 (Eq. (16), Gaussian linear model $y = X\beta + \varepsilon$):
  `gaussianLinearLogLik`, `gaussianLinearLogLik_sub_eq`,
  `gaussianLinearLogLik_le_multipleOlsEstimate`,
  `isMaxOn_gaussianLinearLogLik_iff_eq_multipleOlsEstimate`,
  `gaussianLinearLogLikRatio_eq`.
- Section 3.2 (Eq. (17), Binomial logistic model $\mathrm{logit}(\pi_i) = x_{ri}\beta$):
  `logisticLink`, `logitLink`, `logitLink_logisticLink`, `logisticLink_logitLink`,
  `strictMono_logisticLink`, `strictMonoOn_logitLink`, `logisticLogLik`, `logisticLogLik_sub_eq`,
  `logisticLogLik_eq_sum_log_prob`, `log_one_add_exp_sub_ge`, `log_one_add_exp_sub_gt`,
  `logisticLogLik_sub_eq_of_score_eq_zero`, `isMaxOn_logisticLogLik_iff_score_eq_zero`,
  `eq_of_isMaxOn_logisticLogLik`.
- Section 3.3 (Eq. (18), Poisson log-linear model $\ln(\mu_i) = x_{ri}\beta$):
  `poissonLogLik`, `poissonLogLik_sub_eq`, `poissonLogLik_sub_eq_of_score_eq_zero`,
  `isMaxOn_poissonLogLik_iff_score_eq_zero`, `eq_of_isMaxOn_poissonLogLik`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2107_08529

/-! ### Gaussian Linear Regression (`y = X β + ε`, `ε ~ N(0, σ² I)`) -/

section GaussianLinear

/-- Log-likelihood of the Gaussian linear regression model `y = X *ᵥ β + ε` with independent
homoscedastic normal errors $\varepsilon_i \sim N(0, \sigma^2)$:
$l(\beta) = -\frac{n}{2}\ln(2\pi\sigma^2) - \frac{1}{2\sigma^2}\sum_{i=1}^n (y_i - (X\beta)_i)^2$.
-/
@[expose] noncomputable def gaussianLinearLogLik {n p : ℕ} (σ : ℝ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℝ) (β : Fin (p + 1) → ℝ) : ℝ :=
  -((n : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
    (1 / (2 * σ ^ 2)) * olsObjective X y β

lemma gaussianLinearLogLik_def {n p : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin (p + 1)) ℝ)
    (y : Fin n → ℝ) (β : Fin (p + 1) → ℝ) :
    gaussianLinearLogLik σ X y β =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        (1 / (2 * σ ^ 2)) * olsObjective X y β := rfl

@[simp, grind =]
lemma gaussianLinearLogLik_apply {n p : ℕ} (σ : ℝ) (X : Matrix (Fin n) (Fin (p + 1)) ℝ)
    (y : Fin n → ℝ) (β : Fin (p + 1) → ℝ) :
    gaussianLinearLogLik σ X y β =
      -((n : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
        (1 / (2 * σ ^ 2)) * olsObjective X y β := rfl

/-- Exact log-likelihood difference in Gaussian linear regression: the normalizing constant
`-((n : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2)` cancels identically. -/
theorem gaussianLinearLogLik_sub_eq {n p : ℕ} (σ : ℝ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℝ) (β₁ β₂ : Fin (p + 1) → ℝ) :
    gaussianLinearLogLik σ X y β₁ - gaussianLinearLogLik σ X y β₂ =
      (1 / (2 * σ ^ 2)) * (olsObjective X y β₂ - olsObjective X y β₁) := by
  rw [gaussianLinearLogLik_def, gaussianLinearLogLik_def]
  ring

/-- Global optimality of the closed-form OLS estimator `multipleOlsEstimate X y` for the
Gaussian linear regression log-likelihood when `0 < σ` and `IsUnit (gramMatrix X).det`. -/
theorem gaussianLinearLogLik_le_multipleOlsEstimate {n p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix (Fin n) (Fin (p + 1)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : Fin n → ℝ) (β : Fin (p + 1) → ℝ) :
    gaussianLinearLogLik σ X y β ≤ gaussianLinearLogLik σ X y (multipleOlsEstimate X y) := by
  rw [← sub_nonneg, gaussianLinearLogLik_sub_eq]
  have hle : olsObjective X y (multipleOlsEstimate X y) ≤ olsObjective X y β :=
    olsObjective_multipleOlsEstimate_le hX y β
  have hcoeff : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
  exact mul_nonneg hcoeff (sub_nonneg.mpr hle)

/-- Strict uniqueness of the global Gaussian linear regression MLE: under `0 < σ` and
`IsUnit (gramMatrix X).det`, `β` maximizes `gaussianLinearLogLik σ X y` over `Set.univ` if and
only if `β = multipleOlsEstimate X y`. -/
theorem isMaxOn_gaussianLinearLogLik_iff_eq_multipleOlsEstimate {n p : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {X : Matrix (Fin n) (Fin (p + 1)) ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : Fin n → ℝ) (β : Fin (p + 1) → ℝ) :
    IsMaxOn (gaussianLinearLogLik σ X y) Set.univ β ↔ β = multipleOlsEstimate X y := by
  rw [← isMinOn_olsObjective_iff_eq_multipleOlsEstimate hX y β]
  have hcoeff : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine ⟨fun hmax β' hmem ↦ ?_, fun hmin β' hmem ↦ ?_⟩
  · have hle : gaussianLinearLogLik σ X y β' ≤ gaussianLinearLogLik σ X y β := hmax hmem
    rw [← sub_nonneg, gaussianLinearLogLik_sub_eq] at hle
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hle hcoeff)
  · change gaussianLinearLogLik σ X y β' ≤ gaussianLinearLogLik σ X y β
    rw [← sub_nonneg, gaussianLinearLogLik_sub_eq]
    exact mul_nonneg hcoeff.le (sub_nonneg.mpr (hmin hmem))

/-- Exact log-likelihood ratio statistic `-2 * (l(β) - l(βhat))` in Gaussian linear regression
around any solution `βhat` of the normal equations `gramMatrix X *ᵥ βhat = Xᵀ *ᵥ y` when
`0 < σ`. -/
theorem gaussianLinearLogLikRatio_eq {n p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix (Fin n) (Fin (p + 1)) ℝ} {y : Fin n → ℝ} {βhat : Fin (p + 1) → ℝ}
    (hβhat : gramMatrix X *ᵥ βhat = Xᵀ *ᵥ y) (β : Fin (p + 1) → ℝ) :
    -2 * (gaussianLinearLogLik σ X y β - gaussianLinearLogLik σ X y βhat) =
      (1 / σ ^ 2) * ∑ i : Fin n, (X *ᵥ (β - βhat)) i ^ 2 := by
  rw [gaussianLinearLogLik_sub_eq, olsObjective_eq_add_of_normalEq hβhat β]
  have hne : σ ≠ 0 := hσ.ne'
  field_simp
  ring

end GaussianLinear

/-! ### Binomial Logistic Regression (`Y_i ~ Binomial(m, π_i)`, `logit(π_i) = x_{ri} β`) -/

section LogisticLink

/-- Standard logistic inverse-link function
$\mathrm{logistic}(\eta) = \frac{\exp(\eta)}{1 + \exp(\eta)}$. -/
@[expose] noncomputable def logisticLink (η : ℝ) : ℝ :=
  Real.exp η / (1 + Real.exp η)

lemma logisticLink_def (η : ℝ) :
    logisticLink η = Real.exp η / (1 + Real.exp η) := rfl

/-- Canonical logit link function
$\mathrm{logit}(\pi) = \ln\!\left(\frac{\pi}{1 - \pi}\right)$ for $\pi \in (0, 1)$. -/
@[expose] noncomputable def logitLink (π : ℝ) : ℝ :=
  Real.log (π / (1 - π))

lemma logitLink_def (π : ℝ) :
    logitLink π = Real.log (π / (1 - π)) := rfl

/-- Positivity of the logistic inverse-link: `0 < logisticLink η` for every `η : ℝ`. -/
lemma logisticLink_pos (η : ℝ) : 0 < logisticLink η := by
  rw [logisticLink_def]
  positivity

/-- Strict upper bound `logisticLink η < 1` for every `η : ℝ`. -/
lemma logisticLink_lt_one (η : ℝ) : logisticLink η < 1 := by
  rw [logisticLink_def, div_lt_one (by positivity)]
  linarith

/-- Complement identity `1 - logisticLink η = 1 / (1 + Real.exp η)`. -/
lemma one_sub_logisticLink (η : ℝ) :
    1 - logisticLink η = 1 / (1 + Real.exp η) := by
  rw [logisticLink_def]
  have h : (1 : ℝ) + Real.exp η ≠ 0 := by positivity
  field_simp
  ring

/-- Odds ratio identity `logisticLink η / (1 - logisticLink η) = Real.exp η`. -/
lemma logisticLink_div_one_sub (η : ℝ) :
    logisticLink η / (1 - logisticLink η) = Real.exp η := by
  rw [one_sub_logisticLink, logisticLink_def]
  have h : (1 : ℝ) + Real.exp η ≠ 0 := by positivity
  field_simp

/-- Left-inverse identity `logitLink (logisticLink η) = η` on `ℝ`. -/
@[simp]
theorem logitLink_logisticLink (η : ℝ) :
    logitLink (logisticLink η) = η := by
  rw [logitLink_def, logisticLink_div_one_sub, Real.log_exp]

/-- Right-inverse identity `logisticLink (logitLink π) = π` for `0 < π` and `π < 1`. -/
theorem logisticLink_logitLink {π : ℝ} (h0 : 0 < π) (h1 : π < 1) :
    logisticLink (logitLink π) = π := by
  have hpos : 0 < π / (1 - π) := div_pos h0 (sub_pos.mpr h1)
  rw [logisticLink_def, logitLink_def, Real.exp_log hpos]
  have hne : (1 : ℝ) - π ≠ 0 := (sub_pos.mpr h1).ne'
  field_simp
  ring

/-- Strict monotonicity of `logisticLink` on `ℝ`. -/
theorem strictMono_logisticLink : StrictMono logisticLink := by
  intro a b hab
  rw [logisticLink_def, logisticLink_def, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_lt_exp.mpr hab]

/-- Strict monotonicity of `logitLink` on `Set.Ioo (0 : ℝ) 1`. -/
theorem strictMonoOn_logitLink : StrictMonoOn logitLink (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rw [← strictMono_logisticLink.lt_iff_lt, logisticLink_logitLink ha.1 ha.2,
    logisticLink_logitLink hb.1 hb.2]
  exact hab

/-- Log-probability identity `Real.log (logisticLink η) = η - Real.log (1 + Real.exp η)`. -/
lemma log_logisticLink (η : ℝ) :
    Real.log (logisticLink η) = η - Real.log (1 + Real.exp η) := by
  rw [logisticLink_def, Real.log_div (Real.exp_pos η).ne' (by positivity), Real.log_exp]

/-- Log-complement identity `Real.log (1 - logisticLink η) = -Real.log (1 + Real.exp η)`. -/
lemma log_one_sub_logisticLink (η : ℝ) :
    Real.log (1 - logisticLink η) = -Real.log (1 + Real.exp η) := by
  rw [one_sub_logisticLink, one_div, Real.log_inv]

end LogisticLink

section LogisticRegression

/-- Log-likelihood of the Binomial logistic regression model $Y_i \sim \mathrm{Binomial}(m, \pi_i)$
with $\mathrm{logit}(\pi_i) = (X \beta)_i$:
$l(\beta) = \sum_{i=1}^n (\ln \binom{m}{y_i} + y_i (X \beta)_i - m \ln(1 + \exp((X \beta)_i)))$. -/
@[expose] noncomputable def logisticLogLik {n p : ℕ} (m : ℕ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    (Real.log ((Nat.choose m (y i) : ℕ) : ℝ) +
      (y i : ℝ) * (X *ᵥ β) i -
      (m : ℝ) * Real.log (1 + Real.exp ((X *ᵥ β) i)))

lemma logisticLogLik_def {n p : ℕ} (m : ℕ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) :
    logisticLogLik m X y β =
      ∑ i : Fin n,
        (Real.log ((Nat.choose m (y i) : ℕ) : ℝ) +
          (y i : ℝ) * (X *ᵥ β) i -
          (m : ℝ) * Real.log (1 + Real.exp ((X *ᵥ β) i))) := rfl

@[simp, grind =]
lemma logisticLogLik_apply {n p : ℕ} (m : ℕ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) :
    logisticLogLik m X y β =
      ∑ i : Fin n,
        (Real.log ((Nat.choose m (y i) : ℕ) : ℝ) +
          (y i : ℝ) * (X *ᵥ β) i -
          (m : ℝ) * Real.log (1 + Real.exp ((X *ᵥ β) i))) := rfl

/-- Exact log-likelihood difference in Binomial logistic regression: the combinatorial constants
`Real.log ((Nat.choose m (y i) : ℕ) : ℝ)` cancel identically. -/
theorem logisticLogLik_sub_eq {n p : ℕ} (m : ℕ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β₁ β₂ : Fin (p + 1) → ℝ) :
    logisticLogLik m X y β₁ - logisticLogLik m X y β₂ =
      ∑ i : Fin n,
        ((y i : ℝ) * ((X *ᵥ β₁) i - (X *ᵥ β₂) i) -
          (m : ℝ) * (Real.log (1 + Real.exp ((X *ᵥ β₁) i)) -
            Real.log (1 + Real.exp ((X *ᵥ β₂) i)))) := by
  rw [logisticLogLik_def, logisticLogLik_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Equivalence between `logisticLogLik` and the canonical Binomial log-probability sum in terms of
`π_i = logisticLink ((X *ᵥ β) i)`. -/
theorem logisticLogLik_eq_sum_log_prob {n p : ℕ} (m : ℕ)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) :
    logisticLogLik m X y β =
      ∑ i : Fin n,
        (Real.log ((Nat.choose m (y i) : ℕ) : ℝ) +
          (y i : ℝ) * Real.log (logisticLink ((X *ᵥ β) i)) +
          ((m : ℝ) - (y i : ℝ)) * Real.log (1 - logisticLink ((X *ᵥ β) i))) := by
  rw [logisticLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [log_logisticLink, log_one_sub_logisticLink]
  ring

/-- Binomial log-probability form of `logisticLogLik` using natural-number trial remainders
`m - y i` guarded by `∀ i, y i ≤ m`. -/
theorem logisticLogLik_eq_sum_log_prob_of_le {n p : ℕ} {m : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) {y : Fin n → ℕ} (hy : ∀ i : Fin n, y i ≤ m)
    (β : Fin (p + 1) → ℝ) :
    logisticLogLik m X y β =
      ∑ i : Fin n,
        (Real.log ((Nat.choose m (y i) : ℕ) : ℝ) +
          (y i : ℝ) * Real.log (logisticLink ((X *ᵥ β) i)) +
          ((m - y i : ℕ) : ℝ) * Real.log (1 - logisticLink ((X *ᵥ β) i))) := by
  rw [logisticLogLik_eq_sum_log_prob]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sub (hy i)]

private lemma log_one_add_exp_sub_eq_log_mix (η η₀ : ℝ) :
    Real.log (1 + Real.exp η) - Real.log (1 + Real.exp η₀) -
        logisticLink η₀ * (η - η₀) =
      Real.log ((1 - logisticLink η₀) * Real.exp (-logisticLink η₀ * (η - η₀)) +
        logisticLink η₀ * Real.exp ((1 - logisticLink η₀) * (η - η₀))) := by
  set p : ℝ := logisticLink η₀
  set δ : ℝ := η - η₀
  have h1p : 1 - p = 1 / (1 + Real.exp η₀) := one_sub_logisticLink η₀
  have hp : p = Real.exp η₀ / (1 + Real.exp η₀) := logisticLink_def η₀
  have hexp_neg : Real.exp (-p * δ) = (Real.exp (p * δ))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have hexp_sub : Real.exp ((1 - p) * δ) = Real.exp δ / Real.exp (p * δ) := by
    have hsub_mul : (1 - p) * δ = δ - p * δ := by ring
    rw [hsub_mul, Real.exp_sub]
  have hexp_η : Real.exp η = Real.exp η₀ * Real.exp δ := by
    have hη : η = η₀ + δ := (add_sub_cancel η₀ η).symm
    rw [hη, Real.exp_add]
  have hpos0 : 0 < 1 + Real.exp η₀ := by positivity
  have hpos1 : 0 < 1 + Real.exp η := by positivity
  have hexp_pos : 0 < Real.exp (p * δ) := Real.exp_pos (p * δ)
  rw [← Real.log_div hpos1.ne' hpos0.ne', ← Real.log_exp (p * δ),
    ← Real.log_div (div_pos hpos1 hpos0).ne' hexp_pos.ne']
  congr 1
  rw [hexp_η, hexp_neg, hexp_sub, h1p, hp]
  field_simp

/-- Strict Bregman divergence positivity for the logistic cumulant generator
$\eta \mapsto \ln(1 + \exp(\eta))$ whenever $\eta \neq \eta_0$. -/
theorem log_one_add_exp_sub_gt {η η₀ : ℝ} (h : η ≠ η₀) :
    logisticLink η₀ * (η - η₀) < Real.log (1 + Real.exp η) - Real.log (1 + Real.exp η₀) := by
  rw [← sub_pos, log_one_add_exp_sub_eq_log_mix]
  apply Real.log_pos
  set p : ℝ := logisticLink η₀
  set δ : ℝ := η - η₀
  have hp0 : 0 < p := logisticLink_pos η₀
  have h1p : 0 < 1 - p := sub_pos.mpr (logisticLink_lt_one η₀)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr h
  have hne : -p * δ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hp0.ne') hδ
  have hlt : -p * δ + 1 < Real.exp (-p * δ) := Real.add_one_lt_exp hne
  have hle : (1 - p) * δ + 1 ≤ Real.exp ((1 - p) * δ) := Real.add_one_le_exp ((1 - p) * δ)
  have hmul1 : (1 - p) * (-p * δ + 1) < (1 - p) * Real.exp (-p * δ) :=
    mul_lt_mul_of_pos_left hlt h1p
  have hmul2 : p * ((1 - p) * δ + 1) ≤ p * Real.exp ((1 - p) * δ) :=
    mul_le_mul_of_nonneg_left hle hp0.le
  linarith

/-- Supporting-hyperplane convexity inequality for the logistic cumulant generator
$\eta \mapsto \ln(1 + \exp(\eta))$ for all $\eta, \eta_0 \in \mathbb{R}$. -/
theorem log_one_add_exp_sub_ge (η η₀ : ℝ) :
    logisticLink η₀ * (η - η₀) ≤ Real.log (1 + Real.exp η) - Real.log (1 + Real.exp η₀) := by
  rcases eq_or_ne η η₀ with rfl | hne
  · simp
  · exact (log_one_add_exp_sub_gt hne).le

private lemma exp_le_one_add_add_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have hle : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ hpos hle
  have hpoly : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [← sub_nonneg]
    have hne : (1 : ℝ) - x ≠ 0 := hpos.ne'
    have heq : 1 + x + 2 * x ^ 2 - (1 - x)⁻¹ = x ^ 2 * (1 - 2 * x) / (1 - x) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) hpos.le
  linarith

private lemma log_one_add_exp_sub_le_sq {η₀ δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    Real.log (1 + Real.exp (η₀ + δ)) - Real.log (1 + Real.exp η₀) -
      logisticLink η₀ * δ ≤ δ ^ 2 := by
  have hsub : Real.log (1 + Real.exp (η₀ + δ)) - Real.log (1 + Real.exp η₀) -
      logisticLink η₀ * δ =
      Real.log ((1 - logisticLink η₀) * Real.exp (-logisticLink η₀ * δ) +
        logisticLink η₀ * Real.exp ((1 - logisticLink η₀) * δ)) := by
    simpa [add_sub_cancel_left] using log_one_add_exp_sub_eq_log_mix (η₀ + δ) η₀
  rw [hsub]
  set p : ℝ := logisticLink η₀
  have hp0 : 0 < p := logisticLink_pos η₀
  have h1p : 0 < 1 - p := sub_pos.mpr (logisticLink_lt_one η₀)
  set S : ℝ := (1 - p) * Real.exp (-p * δ) + p * Real.exp ((1 - p) * δ)
  have hS_pos : 0 < S := by positivity
  have hlog : Real.log S ≤ S - 1 := Real.log_le_sub_one_of_pos hS_pos
  have habs := abs_le.mp hδ
  have hx1 : -p * δ ≤ 1 / 2 := by nlinarith
  have hx2 : (1 - p) * δ ≤ 1 / 2 := by nlinarith
  have hexp1 : Real.exp (-p * δ) ≤ 1 + (-p * δ) + 2 * (-p * δ) ^ 2 :=
    exp_le_one_add_add_two_sq hx1
  have hexp2 : Real.exp ((1 - p) * δ) ≤ 1 + (1 - p) * δ + 2 * ((1 - p) * δ) ^ 2 :=
    exp_le_one_add_add_two_sq hx2
  have hmul1 : (1 - p) * Real.exp (-p * δ) ≤ (1 - p) * (1 + (-p * δ) + 2 * (-p * δ) ^ 2) :=
    mul_le_mul_of_nonneg_left hexp1 h1p.le
  have hmul2 : p * Real.exp ((1 - p) * δ) ≤ p * (1 + (1 - p) * δ + 2 * ((1 - p) * δ) ^ 2) :=
    mul_le_mul_of_nonneg_left hexp2 hp0.le
  have hS_le : S ≤ 1 + 2 * p * (1 - p) * δ ^ 2 := by
    have h1 : S ≤ (1 - p) * (1 + (-p * δ) + 2 * (-p * δ) ^ 2) +
        p * (1 + (1 - p) * δ + 2 * ((1 - p) * δ) ^ 2) := add_le_add hmul1 hmul2
    have h2 : (1 - p) * (1 + (-p * δ) + 2 * (-p * δ) ^ 2) +
        p * (1 + (1 - p) * δ + 2 * ((1 - p) * δ) ^ 2) =
        1 + 2 * p * (1 - p) * δ ^ 2 := by ring
    linarith
  have hp_quad : 2 * p * (1 - p) ≤ 1 := by
    nlinarith [sq_nonneg p, sq_nonneg (1 - p)]
  have h_quad_δ : 2 * p * (1 - p) * δ ^ 2 ≤ δ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg δ) hp_quad
  linarith

private lemma sum_mul_mulVec_sub_eq_zero {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (r : Fin n → ℝ) (β₁ β₂ : Fin (p + 1) → ℝ)
    (hr : ∀ k : Fin (p + 1), ∑ i : Fin n, r i * X i k = 0) :
    ∑ i : Fin n, r i * ((X *ᵥ β₁) i - (X *ᵥ β₂) i) = 0 := by
  have hterm : ∀ i : Fin n,
      r i * ((X *ᵥ β₁) i - (X *ᵥ β₂) i) =
        ∑ k : Fin (p + 1), (β₁ k - β₂ k) * (r i * X i k) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hr]

private lemma mulVec_add_smul_single {n p : ℕ} (X : Matrix (Fin n) (Fin (p + 1)) ℝ)
    (β : Fin (p + 1) → ℝ) (t : ℝ) (k : Fin (p + 1)) (i : Fin n) :
    (X *ᵥ (β + t • Pi.single k 1)) i = (X *ᵥ β) i + t * X i k := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcol : (X *ᵥ Pi.single k (1 : ℝ)) i = X i k := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol]

private lemma eq_zero_of_quadratic_upper_bound {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (g w : Fin n → ℝ)
    (hw : ∀ i : Fin n, 0 ≤ w i)
    (hquad : ∀ k : Fin (p + 1), ∀ t : ℝ,
      (∀ i : Fin n, |t * X i k| ≤ 1 / 2) →
      t * (∑ i : Fin n, g i * X i k) - t ^ 2 * (∑ i : Fin n, w i * X i k ^ 2) ≤ 0) :
    ∀ k : Fin (p + 1), ∑ i : Fin n, g i * X i k = 0 := by
  intro k
  set s : ℝ := ∑ i : Fin n, g i * X i k
  by_contra hs
  set A : ℝ := 1 + ∑ i : Fin n, w i * X i k ^ 2
  set S : ℝ := 1 + ∑ i : Fin n, X i k ^ 2
  have hA_nonneg : 0 ≤ ∑ i : Fin n, w i * X i k ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (X i k))
  have hS_nonneg : 0 ≤ ∑ i : Fin n, X i k ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (X i k)
  have hA_ge : 1 ≤ A := by linarith
  have hS_ge : 1 ≤ S := by linarith
  set D : ℝ := 2 * (A + |s| * S)
  have hD_pos : 0 < D := by positivity
  set t : ℝ := s / D
  have ht_bound : ∀ i : Fin n, |t * X i k| ≤ 1 / 2 := fun i ↦ by
    have hxi_sq : X i k ^ 2 ≤ ∑ j : Fin n, X j k ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (X j k)) (Finset.mem_univ i)
    have hxi_le_S : |X i k| ≤ S := by
      have hsq : |X i k| ^ 2 ≤ S ^ 2 := by
        rw [sq_abs]
        nlinarith
      exact (abs_le_of_sq_le_sq' hsq (by linarith)).2
    rw [abs_mul, abs_div, abs_of_pos hD_pos, div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    have hmul : |s| * |X i k| ≤ |s| * S :=
      mul_le_mul_of_nonneg_left hxi_le_S (abs_nonneg s)
    linarith
  have hle : t * s - t ^ 2 * (∑ i : Fin n, w i * X i k ^ 2) ≤ 0 := hquad k t ht_bound
  have hpos : 0 < t * s - t ^ 2 * (∑ i : Fin n, w i * X i k ^ 2) := by
    have h1 : t * s - t ^ 2 * A ≤ t * s - t ^ 2 * (∑ i : Fin n, w i * X i k ^ 2) := by
      have hltA : ∑ i : Fin n, w i * X i k ^ 2 ≤ A := by linarith
      nlinarith [sq_nonneg t]
    have h2 : t * s - t ^ 2 * A = s ^ 2 * (A + 2 * |s| * S) / D ^ 2 := by
      dsimp [t, D]
      field_simp
      ring
    have hs_sq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    have hnum_pos : 0 < s ^ 2 * (A + 2 * |s| * S) := by positivity
    have hdiv_pos : 0 < s ^ 2 * (A + 2 * |s| * S) / D ^ 2 := div_pos hnum_pos (sq_pos_of_pos hD_pos)
    linarith
  linarith

/-- Exact Bregman-divergence representation of `logisticLogLik m X y βhat - logisticLogLik m X y β`
around any solution `βhat` of the logistic score equations. -/
theorem logisticLogLik_sub_eq_of_score_eq_zero {n p : ℕ} (m : ℕ)
    {X : Matrix (Fin n) (Fin (p + 1)) ℝ} {y : Fin n → ℕ} {βhat : Fin (p + 1) → ℝ}
    (hscore : ∀ k : Fin (p + 1),
      ∑ i : Fin n, ((y i : ℝ) - (m : ℝ) * logisticLink ((X *ᵥ βhat) i)) * X i k = 0)
    (β : Fin (p + 1) → ℝ) :
    logisticLogLik m X y βhat - logisticLogLik m X y β =
      (m : ℝ) * ∑ i : Fin n,
        (Real.log (1 + Real.exp ((X *ᵥ β) i)) - Real.log (1 + Real.exp ((X *ᵥ βhat) i)) -
          logisticLink ((X *ᵥ βhat) i) * ((X *ᵥ β) i - (X *ᵥ βhat) i)) := by
  have hzero :
      ∑ i : Fin n, ((y i : ℝ) - (m : ℝ) * logisticLink ((X *ᵥ βhat) i)) *
        ((X *ᵥ β) i - (X *ᵥ βhat) i) = 0 :=
    sum_mul_mulVec_sub_eq_zero X _ β βhat hscore
  have hadd0 :
      logisticLogLik m X y βhat - logisticLogLik m X y β =
        (logisticLogLik m X y βhat - logisticLogLik m X y β) + 0 := (add_zero _).symm
  rw [hadd0, logisticLogLik_sub_eq, ← hzero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Global MLE characterization for Binomial logistic regression: when `0 < m`, `βhat` maximizes
`logisticLogLik m X y` on `Set.univ` if and only if the logistic score equations vanish at `βhat`.
-/
theorem isMaxOn_logisticLogLik_iff_score_eq_zero {n p : ℕ} {m : ℕ} (hm : 0 < m)
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (βhat : Fin (p + 1) → ℝ) :
    IsMaxOn (logisticLogLik m X y) Set.univ βhat ↔
      ∀ k : Fin (p + 1),
        ∑ i : Fin n, ((y i : ℝ) - (m : ℝ) * logisticLink ((X *ᵥ βhat) i)) * X i k = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun hmax ↦ ?_, fun hscore β _ ↦ ?_⟩
  · refine eq_zero_of_quadratic_upper_bound X
      (fun i ↦ (y i : ℝ) - (m : ℝ) * logisticLink ((X *ᵥ βhat) i))
      (fun _ ↦ (m : ℝ)) (fun _ ↦ hm_pos.le) fun k t ht ↦ ?_
    set β : Fin (p + 1) → ℝ := βhat + t • Pi.single k 1
    have hle_lik : logisticLogLik m X y β - logisticLogLik m X y βhat ≤ 0 :=
      sub_nonpos.mpr (hmax (Set.mem_univ β))
    have hsub : logisticLogLik m X y β - logisticLogLik m X y βhat =
        t * (∑ i : Fin n, ((y i : ℝ) - (m : ℝ) * logisticLink ((X *ᵥ βhat) i)) * X i k) -
          (m : ℝ) * ∑ i : Fin n,
            (Real.log (1 + Real.exp ((X *ᵥ βhat) i + t * X i k)) -
              Real.log (1 + Real.exp ((X *ᵥ βhat) i)) -
              logisticLink ((X *ᵥ βhat) i) * (t * X i k)) := by
      rw [logisticLogLik_sub_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_add_smul_single]
      ring
    have hsum_le :
        ∑ i : Fin n,
          (Real.log (1 + Real.exp ((X *ᵥ βhat) i + t * X i k)) -
            Real.log (1 + Real.exp ((X *ᵥ βhat) i)) -
            logisticLink ((X *ᵥ βhat) i) * (t * X i k)) ≤
          ∑ i : Fin n, (t * X i k) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ log_one_add_exp_sub_le_sq (ht i)
    have hmul_le :
        (m : ℝ) * ∑ i : Fin n,
          (Real.log (1 + Real.exp ((X *ᵥ βhat) i + t * X i k)) -
            Real.log (1 + Real.exp ((X *ᵥ βhat) i)) -
            logisticLink ((X *ᵥ βhat) i) * (t * X i k)) ≤
          t ^ 2 * ∑ i : Fin n, (m : ℝ) * X i k ^ 2 := by
      have hsq_eq : (m : ℝ) * ∑ i : Fin n, (t * X i k) ^ 2 =
          t ^ 2 * ∑ i : Fin n, (m : ℝ) * X i k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [← hsq_eq]
      exact mul_le_mul_of_nonneg_left hsum_le hm_pos.le
    linarith
  · change logisticLogLik m X y β ≤ logisticLogLik m X y βhat
    rw [← sub_nonneg, logisticLogLik_sub_eq_of_score_eq_zero m hscore β]
    refine mul_nonneg hm_pos.le (Finset.sum_nonneg fun i _ ↦ ?_)
    exact sub_nonneg.mpr (log_one_add_exp_sub_ge ((X *ᵥ β) i) ((X *ᵥ βhat) i))

/-- Strict uniqueness of the global MLE for Binomial logistic regression: when `0 < m` and
`Function.Injective X.mulVec`, `logisticLogLik m X y` has at most one global maximizer on
`Set.univ`. -/
theorem eq_of_isMaxOn_logisticLogLik {n p : ℕ} {m : ℕ} (hm : 0 < m)
    {X : Matrix (Fin n) (Fin (p + 1)) ℝ} (hX : Function.Injective X.mulVec)
    (y : Fin n → ℕ) {β₁ β₂ : Fin (p + 1) → ℝ}
    (h₁ : IsMaxOn (logisticLogLik m X y) Set.univ β₁)
    (h₂ : IsMaxOn (logisticLogLik m X y) Set.univ β₂) :
    β₁ = β₂ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hscore₁ := (isMaxOn_logisticLogLik_iff_score_eq_zero hm X y β₁).mp h₁
  have heq_val : logisticLogLik m X y β₁ - logisticLogLik m X y β₂ = 0 :=
    sub_eq_zero.mpr (le_antisymm (h₂ (Set.mem_univ β₁)) (h₁ (Set.mem_univ β₂)))
  rw [logisticLogLik_sub_eq_of_score_eq_zero m hscore₁ β₂, mul_eq_zero] at heq_val
  have hsum_zero :
      ∑ i : Fin n,
        (Real.log (1 + Real.exp ((X *ᵥ β₂) i)) - Real.log (1 + Real.exp ((X *ᵥ β₁) i)) -
          logisticLink ((X *ᵥ β₁) i) * ((X *ᵥ β₂) i - (X *ᵥ β₁) i)) = 0 :=
    heq_val.resolve_left hm_pos.ne'
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ Real.log (1 + Real.exp ((X *ᵥ β₂) i)) - Real.log (1 + Real.exp ((X *ᵥ β₁) i)) -
        logisticLink ((X *ᵥ β₁) i) * ((X *ᵥ β₂) i - (X *ᵥ β₁) i) := fun i _ ↦
    sub_nonneg.mpr (log_one_add_exp_sub_ge ((X *ᵥ β₂) i) ((X *ᵥ β₁) i))
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  have hmulVec_eq : X *ᵥ β₂ = X *ᵥ β₁ := by
    ext i
    by_contra hne
    have hgt := log_one_add_exp_sub_gt hne
    have h0 := hterm_zero i (Finset.mem_univ i)
    linarith
  exact (hX hmulVec_eq).symm

end LogisticRegression

/-! ### Poisson Log-Linear Regression (`Y_i ~ Poisson(μ_i)`, `ln(μ_i) = x_{ri} β`) -/

section PoissonRegression

/-- Log-likelihood of the Poisson log-linear regression model $Y_i \sim \mathrm{Poisson}(\mu_i)$
with $\ln(\mu_i) = (X \beta)_i$:
$l(\beta) = \sum_{i=1}^n \left( y_i (X \beta)_i - \exp((X \beta)_i) - \ln(y_i!) \right)$. -/
@[expose] noncomputable def poissonLogLik {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    ((y i : ℝ) * (X *ᵥ β) i - Real.exp ((X *ᵥ β) i) - Real.log ((y i).factorial : ℝ))

lemma poissonLogLik_def {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) :
    poissonLogLik X y β =
      ∑ i : Fin n,
        ((y i : ℝ) * (X *ᵥ β) i - Real.exp ((X *ᵥ β) i) - Real.log ((y i).factorial : ℝ)) := rfl

@[simp, grind =]
lemma poissonLogLik_apply {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β : Fin (p + 1) → ℝ) :
    poissonLogLik X y β =
      ∑ i : Fin n,
        ((y i : ℝ) * (X *ᵥ β) i - Real.exp ((X *ᵥ β) i) - Real.log ((y i).factorial : ℝ)) := rfl

/-- Exact log-likelihood difference in Poisson log-linear regression: the log-factorial constants
`Real.log ((y i).factorial : ℝ)` cancel identically. -/
theorem poissonLogLik_sub_eq {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (β₁ β₂ : Fin (p + 1) → ℝ) :
    poissonLogLik X y β₁ - poissonLogLik X y β₂ =
      ∑ i : Fin n,
        ((y i : ℝ) * ((X *ᵥ β₁) i - (X *ᵥ β₂) i) -
          (Real.exp ((X *ᵥ β₁) i) - Real.exp ((X *ᵥ β₂) i))) := by
  rw [poissonLogLik_def, poissonLogLik_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma exp_sub_le_two_mul_sq {η₀ δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    Real.exp (η₀ + δ) - Real.exp η₀ - Real.exp η₀ * δ ≤ 2 * Real.exp η₀ * δ ^ 2 := by
  have hexp : Real.exp δ ≤ 1 + δ + 2 * δ ^ 2 := exp_le_one_add_add_two_sq (abs_le.mp hδ).2
  have hpos : 0 ≤ Real.exp η₀ := (Real.exp_pos η₀).le
  have hmul : Real.exp η₀ * (Real.exp δ - 1 - δ) ≤ Real.exp η₀ * (2 * δ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos
  rw [Real.exp_add]
  linarith

/-- Exact Bregman-divergence representation of `poissonLogLik X y βhat - poissonLogLik X y β`
around any solution `βhat` of the Poisson score equations. -/
theorem poissonLogLik_sub_eq_of_score_eq_zero {n p : ℕ}
    {X : Matrix (Fin n) (Fin (p + 1)) ℝ} {y : Fin n → ℕ} {βhat : Fin (p + 1) → ℝ}
    (hscore : ∀ k : Fin (p + 1),
      ∑ i : Fin n, ((y i : ℝ) - Real.exp ((X *ᵥ βhat) i)) * X i k = 0)
    (β : Fin (p + 1) → ℝ) :
    poissonLogLik X y βhat - poissonLogLik X y β =
      ∑ i : Fin n,
        (Real.exp ((X *ᵥ β) i) - Real.exp ((X *ᵥ βhat) i) -
          Real.exp ((X *ᵥ βhat) i) * ((X *ᵥ β) i - (X *ᵥ βhat) i)) := by
  have hzero :
      ∑ i : Fin n, ((y i : ℝ) - Real.exp ((X *ᵥ βhat) i)) * ((X *ᵥ β) i - (X *ᵥ βhat) i) = 0 :=
    sum_mul_mulVec_sub_eq_zero X _ β βhat hscore
  have hadd0 :
      poissonLogLik X y βhat - poissonLogLik X y β =
        (poissonLogLik X y βhat - poissonLogLik X y β) + 0 := (add_zero _).symm
  rw [hadd0, poissonLogLik_sub_eq, ← hzero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Global MLE characterization for Poisson log-linear regression: `βhat` maximizes
`poissonLogLik X y` on `Set.univ` if and only if the Poisson score equations vanish at `βhat`. -/
theorem isMaxOn_poissonLogLik_iff_score_eq_zero {n p : ℕ}
    (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (y : Fin n → ℕ) (βhat : Fin (p + 1) → ℝ) :
    IsMaxOn (poissonLogLik X y) Set.univ βhat ↔
      ∀ k : Fin (p + 1),
        ∑ i : Fin n, ((y i : ℝ) - Real.exp ((X *ᵥ βhat) i)) * X i k = 0 := by
  refine ⟨fun hmax ↦ ?_, fun hscore β _ ↦ ?_⟩
  · refine eq_zero_of_quadratic_upper_bound X
      (fun i ↦ (y i : ℝ) - Real.exp ((X *ᵥ βhat) i))
      (fun i ↦ 2 * Real.exp ((X *ᵥ βhat) i))
      (fun i ↦ by positivity) fun k t ht ↦ ?_
    set β : Fin (p + 1) → ℝ := βhat + t • Pi.single k 1
    have hle_lik : poissonLogLik X y β - poissonLogLik X y βhat ≤ 0 :=
      sub_nonpos.mpr (hmax (Set.mem_univ β))
    have hsub : poissonLogLik X y β - poissonLogLik X y βhat =
        t * (∑ i : Fin n, ((y i : ℝ) - Real.exp ((X *ᵥ βhat) i)) * X i k) -
          ∑ i : Fin n,
            (Real.exp ((X *ᵥ βhat) i + t * X i k) - Real.exp ((X *ᵥ βhat) i) -
              Real.exp ((X *ᵥ βhat) i) * (t * X i k)) := by
      rw [poissonLogLik_sub_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mulVec_add_smul_single]
      ring
    have hsum_le :
        ∑ i : Fin n,
          (Real.exp ((X *ᵥ βhat) i + t * X i k) - Real.exp ((X *ᵥ βhat) i) -
            Real.exp ((X *ᵥ βhat) i) * (t * X i k)) ≤
          t ^ 2 * ∑ i : Fin n, (2 * Real.exp ((X *ᵥ βhat) i)) * X i k ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : Real.exp ((X *ᵥ βhat) i + t * X i k) - Real.exp ((X *ᵥ βhat) i) -
          Real.exp ((X *ᵥ βhat) i) * (t * X i k) ≤
          2 * Real.exp ((X *ᵥ βhat) i) * (t * X i k) ^ 2 :=
        exp_sub_le_two_mul_sq (ht i)
      have hrhs : t ^ 2 * (2 * Real.exp ((X *ᵥ βhat) i) * X i k ^ 2) =
          2 * Real.exp ((X *ᵥ βhat) i) * (t * X i k) ^ 2 := by ring
      linarith
    linarith
  · change poissonLogLik X y β ≤ poissonLogLik X y βhat
    rw [← sub_nonneg, poissonLogLik_sub_eq_of_score_eq_zero hscore β]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hle : ((X *ᵥ β) i - (X *ᵥ βhat) i) + 1 ≤ Real.exp ((X *ᵥ β) i - (X *ᵥ βhat) i) :=
      Real.add_one_le_exp ((X *ᵥ β) i - (X *ᵥ βhat) i)
    have hpos : 0 ≤ Real.exp ((X *ᵥ βhat) i) := (Real.exp_pos ((X *ᵥ βhat) i)).le
    have hmul : Real.exp ((X *ᵥ βhat) i) * (((X *ᵥ β) i - (X *ᵥ βhat) i) + 1) ≤
        Real.exp ((X *ᵥ βhat) i) * Real.exp ((X *ᵥ β) i - (X *ᵥ βhat) i) :=
      mul_le_mul_of_nonneg_left hle hpos
    rw [← Real.exp_add, add_sub_cancel] at hmul
    linarith

/-- Strict uniqueness of the global MLE for Poisson log-linear regression: when
`Function.Injective X.mulVec`, `poissonLogLik X y` has at most one global maximizer on `Set.univ`.
-/
theorem eq_of_isMaxOn_poissonLogLik {n p : ℕ}
    {X : Matrix (Fin n) (Fin (p + 1)) ℝ} (hX : Function.Injective X.mulVec)
    (y : Fin n → ℕ) {β₁ β₂ : Fin (p + 1) → ℝ}
    (h₁ : IsMaxOn (poissonLogLik X y) Set.univ β₁)
    (h₂ : IsMaxOn (poissonLogLik X y) Set.univ β₂) :
    β₁ = β₂ := by
  have hscore₁ := (isMaxOn_poissonLogLik_iff_score_eq_zero X y β₁).mp h₁
  have heq_val : poissonLogLik X y β₁ - poissonLogLik X y β₂ = 0 :=
    sub_eq_zero.mpr (le_antisymm (h₂ (Set.mem_univ β₁)) (h₁ (Set.mem_univ β₂)))
  rw [poissonLogLik_sub_eq_of_score_eq_zero hscore₁ β₂] at heq_val
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ Real.exp ((X *ᵥ β₂) i) - Real.exp ((X *ᵥ β₁) i) -
        Real.exp ((X *ᵥ β₁) i) * ((X *ᵥ β₂) i - (X *ᵥ β₁) i) := fun i _ ↦ by
    have hle : ((X *ᵥ β₂) i - (X *ᵥ β₁) i) + 1 ≤ Real.exp ((X *ᵥ β₂) i - (X *ᵥ β₁) i) :=
      Real.add_one_le_exp ((X *ᵥ β₂) i - (X *ᵥ β₁) i)
    have hmul : Real.exp ((X *ᵥ β₁) i) * (((X *ᵥ β₂) i - (X *ᵥ β₁) i) + 1) ≤
        Real.exp ((X *ᵥ β₁) i) * Real.exp ((X *ᵥ β₂) i - (X *ᵥ β₁) i) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos ((X *ᵥ β₁) i)).le
    rw [← Real.exp_add, add_sub_cancel] at hmul
    linarith
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq_val
  have hmulVec_eq : X *ᵥ β₂ = X *ᵥ β₁ := by
    ext i
    by_contra hne
    have hlt : ((X *ᵥ β₂) i - (X *ᵥ β₁) i) + 1 < Real.exp ((X *ᵥ β₂) i - (X *ᵥ β₁) i) :=
      Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    have hmul : Real.exp ((X *ᵥ β₁) i) * (((X *ᵥ β₂) i - (X *ᵥ β₁) i) + 1) <
        Real.exp ((X *ᵥ β₁) i) * Real.exp ((X *ᵥ β₂) i - (X *ᵥ β₁) i) :=
      mul_lt_mul_of_pos_left hlt (Real.exp_pos ((X *ᵥ β₁) i))
    rw [← Real.exp_add, add_sub_cancel] at hmul
    have h0 := hterm_zero i (Finset.mem_univ i)
    linarith
  exact (hX hmulVec_eq).symm

end PoissonRegression

/-! ### Concrete Multi-Observation Full-Rank Witnesses (`Nontrivial ℝ`) -/

section RegressionFamilyWitnesses

private lemma injective_designMatrixTwo_of_gramDetTwo_ne_zero {ι : Type*} [Fintype ι]
    {f₁ f₂ : ι → ℝ} (hdet : gramDetTwo f₁ f₂ ≠ 0) :
    Function.Injective (designMatrixTwo f₁ f₂).mulVec := by
  rw [← isUnit_det_gramMatrix_iff_injective, det_gramMatrix_designMatrixTwo, isUnit_iff_ne_zero]
  exact hdet

/-- Concrete 3-observation, 1-predictor (`n = 3, p = 1`) full-rank witness for Gaussian linear
regression (`σ = 1`): for `X = designMatrixTwo ![1, 1, 1] ![0, 1, 2]` and `y = ![2, 0, 4]`,
`gramMatrix X` has invertible determinant, `multipleOlsEstimate X y = ![1, 1]`, the residual sum of
squares is `olsObjective X y ![1, 1] = 6 > 0`, and `![1, 1]` is the unique global maximizer of
`gaussianLinearLogLik 1 X y`. -/
theorem gaussianLinear_fin_three_one_witness :
    let X : Matrix (Fin 3) (Fin (1 + 1)) ℝ := designMatrixTwo ![1, 1, 1] ![0, 1, 2]
    let y : Fin 3 → ℝ := ![2, 0, 4]
    let βhat : Fin (1 + 1) → ℝ := ![1, 1]
    IsUnit (gramMatrix X).det ∧
      multipleOlsEstimate X y = βhat ∧
      olsObjective X y βhat = 6 ∧
      (∀ β : Fin (1 + 1) → ℝ, IsMaxOn (gaussianLinearLogLik 1 X y) Set.univ β ↔ β = βhat) := by
  intro X y βhat
  have hdet : gramDetTwo (![1, 1, 1] : Fin 3 → ℝ) ![0, 1, 2] = 6 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hunit : IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_designMatrixTwo, hdet, isUnit_iff_ne_zero]
    norm_num
  have hnorm : gramMatrix X *ᵥ βhat = Xᵀ *ᵥ y := by
    ext j
    fin_cases j <;>
      simp [X, y, βhat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
        gramMatrix_apply] <;>
      norm_num
  have hest : multipleOlsEstimate X y = βhat :=
    ((isMinOn_olsObjective_iff_eq_multipleOlsEstimate hunit y βhat).mp
      ((isMinOn_olsObjective_iff_normalEq X y βhat).mpr hnorm)).symm
  have hobj : olsObjective X y βhat = 6 := by
    rw [olsObjective_def, Fin.sum_univ_three]
    simp [X, y, βhat, designMatrixTwo_mulVec]
    norm_num
  refine ⟨hunit, hest, hobj, fun β ↦ ?_⟩
  rw [isMaxOn_gaussianLinearLogLik_iff_eq_multipleOlsEstimate zero_lt_one hunit y β, hest]

/-- Concrete 3-observation, 1-predictor (`n = 3, p = 1`) full-rank witness for Binomial logistic
regression (`m = 3`): for `X = designMatrixTwo ![1, 1, 1] ![0, 0, 1]` and `y = ![1, 1, 2]`,
`X.mulVec` is injective, `βhat = ![-Real.log 2, 2 * Real.log 2]` solves the exact logistic score
equations (`π = (1/3, 1/3, 2/3)`), and `βhat` is the unique global maximizer of
`logisticLogLik 3 X y`. -/
theorem logistic_fin_three_one_witness :
    let X : Matrix (Fin 3) (Fin (1 + 1)) ℝ := designMatrixTwo ![1, 1, 1] ![0, 0, 1]
    let y : Fin 3 → ℕ := ![1, 1, 2]
    let βhat : Fin (1 + 1) → ℝ := ![-Real.log 2, 2 * Real.log 2]
    Function.Injective X.mulVec ∧
      (∀ k : Fin (1 + 1),
        ∑ i : Fin 3, ((y i : ℝ) - (3 : ℝ) * logisticLink ((X *ᵥ βhat) i)) * X i k = 0) ∧
      (∀ β : Fin (1 + 1) → ℝ, IsMaxOn (logisticLogLik 3 X y) Set.univ β ↔ β = βhat) := by
  intro X y βhat
  have hdet : gramDetTwo (![1, 1, 1] : Fin 3 → ℝ) ![0, 0, 1] = 2 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hinj : Function.Injective X.mulVec :=
    injective_designMatrixTwo_of_gramDetTwo_ne_zero (by rw [hdet]; norm_num)
  have hlink_neg : logisticLink (-Real.log 2) = 1 / 3 := by
    rw [logisticLink_def, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hlink_pos : logisticLink (Real.log 2) = 2 / 3 := by
    rw [logisticLink_def, Real.exp_log (by norm_num)]
    norm_num
  have hη0 : (X *ᵥ βhat) 0 = -Real.log 2 := by simp [X, βhat, designMatrixTwo_mulVec]
  have hη1 : (X *ᵥ βhat) 1 = -Real.log 2 := by simp [X, βhat, designMatrixTwo_mulVec]
  have hη2 : (X *ᵥ βhat) 2 = Real.log 2 := by
    simp [X, βhat]
    ring
  have hscore : ∀ k : Fin (1 + 1),
      ∑ i : Fin 3, ((y i : ℝ) - (3 : ℝ) * logisticLink ((X *ᵥ βhat) i)) * X i k = 0 := by
    intro k
    rw [Fin.sum_univ_three, hη0, hη1, hη2, hlink_neg, hlink_pos]
    fin_cases k <;> simp [X, y] <;> norm_num
  have hmax_hat : IsMaxOn (logisticLogLik 3 X y) Set.univ βhat :=
    (isMaxOn_logisticLogLik_iff_score_eq_zero (by omega) X y βhat).mpr hscore
  refine ⟨hinj, hscore, fun β ↦ ?_⟩
  exact ⟨fun hmax ↦ eq_of_isMaxOn_logisticLogLik (by omega) hinj y hmax hmax_hat,
    fun hβ ↦ hβ ▸ hmax_hat⟩

/-- Concrete 3-observation, 1-predictor (`n = 3, p = 1`) full-rank witness for Poisson log-linear
regression: for `X = designMatrixTwo ![1, 1, 1] ![0, 1, 1]` and `y = ![1, 2, 2]`, `X.mulVec` is
injective, `βhat = ![0, Real.log 2]` solves the exact Poisson score equations (`μ = (1, 2, 2)`),
and `βhat` is the unique global maximizer of `poissonLogLik X y`. -/
theorem poisson_fin_three_one_witness :
    let X : Matrix (Fin 3) (Fin (1 + 1)) ℝ := designMatrixTwo ![1, 1, 1] ![0, 1, 1]
    let y : Fin 3 → ℕ := ![1, 2, 2]
    let βhat : Fin (1 + 1) → ℝ := ![0, Real.log 2]
    Function.Injective X.mulVec ∧
      (∀ k : Fin (1 + 1),
        ∑ i : Fin 3, ((y i : ℝ) - Real.exp ((X *ᵥ βhat) i)) * X i k = 0) ∧
      (∀ β : Fin (1 + 1) → ℝ, IsMaxOn (poissonLogLik X y) Set.univ β ↔ β = βhat) := by
  intro X y βhat
  have hdet : gramDetTwo (![1, 1, 1] : Fin 3 → ℝ) ![0, 1, 1] = 2 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num
  have hinj : Function.Injective X.mulVec :=
    injective_designMatrixTwo_of_gramDetTwo_ne_zero (by rw [hdet]; norm_num)
  have hη0 : (X *ᵥ βhat) 0 = 0 := by simp [X, βhat, designMatrixTwo_mulVec]
  have hη1 : (X *ᵥ βhat) 1 = Real.log 2 := by simp [X, βhat, designMatrixTwo_mulVec]
  have hη2 : (X *ᵥ βhat) 2 = Real.log 2 := by simp [X, βhat, designMatrixTwo_mulVec]
  have hscore : ∀ k : Fin (1 + 1),
      ∑ i : Fin 3, ((y i : ℝ) - Real.exp ((X *ᵥ βhat) i)) * X i k = 0 := by
    intro k
    rw [Fin.sum_univ_three, hη0, hη1, hη2, Real.exp_zero, Real.exp_log (by norm_num)]
    fin_cases k <;> simp [X, y]
  have hmax_hat : IsMaxOn (poissonLogLik X y) Set.univ βhat :=
    (isMaxOn_poissonLogLik_iff_score_eq_zero X y βhat).mpr hscore
  refine ⟨hinj, hscore, fun β ↦ ?_⟩
  exact ⟨fun hmax ↦ eq_of_isMaxOn_poissonLogLik hinj y hmax hmax_hat,
    fun hβ ↦ hβ ▸ hmax_hat⟩

end RegressionFamilyWitnesses

end Papers.arxiv_2107_08529
