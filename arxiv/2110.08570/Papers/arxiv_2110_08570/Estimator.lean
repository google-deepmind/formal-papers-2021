module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ocran, R. Minkah, K. Doku-Amponsah, "A
   Reduced-Bias Weighted least square estimation of the Extreme Value Index", arXiv:2110.08570
   (v1), https://arxiv.org/abs/2110.08570. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance

/-! # Reduced-Bias Weighted Least Squares EVI Estimator: Definitions and Finite-Sample Identities

This module formalizes the foundational definitions and finite-sample algebraic, optimization,
expectation, and variance identities from Sections 1 and 2 of Ocran, Minkah, and Doku-Amponsah,
*A Reduced-bias weighted least squares estimation of the Extreme Value Index*
(`arXiv:2110.08570v2`).

## Main declarations

- `Papers.arxiv_2110_08570.extremeValueCDF`: extreme value distribution function $H_\gamma(x)$
  (equation `(E1)`).
- `Papers.arxiv_2110_08570.IsParetoTypeTail`,
  `Papers.arxiv_2110_08570.IsParetoTypeTailQuantile`,
  `Papers.arxiv_2110_08570.HasSecondOrderSlowVariation`: Pareto-type tail model and second-order
  regular variation condition $(R_\ell)$ (equations `(E2)`--`(E4)`, `(E10)`).
- `Papers.arxiv_2110_08570.weightedLogSpacing`, `Papers.arxiv_2110_08570.hillEstimator`:
  weighted log-spacings $Z_j$ of top order statistics and the Hill estimator $\gamma_k^H$
  (equations `(E5)`, `(E9)`).
- `Papers.arxiv_2110_08570.wlsWeight`, `Papers.arxiv_2110_08570.normWlsWeight`,
  `Papers.arxiv_2110_08570.wlsCovariate`, `Papers.arxiv_2110_08570.wlsS1`,
  `Papers.arxiv_2110_08570.wlsS2`, `Papers.arxiv_2110_08570.wlsDotS`,
  `Papers.arxiv_2110_08570.wlsDDotS`, `Papers.arxiv_2110_08570.wlsSlopeWeight`: linearly
  decreasing weights $W_j$, normalized weights $\tilde{W}_j$, covariates $C_j$, design moments,
  and slope weights $\mathscr{M}_k(C_j)$ (equations `(E13)`, `(WT)`, `(E19)`).
- `Papers.arxiv_2110_08570.wlsLoss`, `Papers.arxiv_2110_08570.wlsSlopeEst`,
  `Papers.arxiv_2110_08570.wlsEviEst`: weighted least squares objective $L_k(\gamma, b; W)$,
  slope estimator $\hat{b}_{n,k}$, and reduced-bias extreme value index estimator
  $\hat{\gamma}_{wls}^+$ (equations `(E12)`, `(BWLS)`, `(RWLSP)`).
- `Papers.arxiv_2110_08570.wlsLoss_ge_wlsLoss_est`,
  `Papers.arxiv_2110_08570.integral_wlsEviEst`, `Papers.arxiv_2110_08570.variance_wlsEviEst`:
  global optimality of $(\hat{\gamma}_{wls}^+, \hat{b}_{n,k})$ for $L_k$, exact unbiasedness
  under the linear regression model, and the exact finite-sample variance formula.

## Source correspondence

- `WLS-April9-2022.tex`, Section 1 (``--``, ``, ``)
  and Section 2.1 (``, ``--``, ``, ``).

## Formalization Notes

None in the definitions and finite-sample algebraic identities; see
`Papers/arxiv_2110_08570/README.md` (`## Formalization Notes`) for asymptotic constant/rate
divergences in ``, ``, and ``.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Extreme Value Distribution, Pareto-Type Tails, and Weighted Log-Spacings -/

/-- Extreme value distribution function $H_\gamma(x) = \exp(-(1 + \gamma x)^{-1/\gamma})$ on
$\{x \in \mathbb{R} \mid 1 + \gamma x > 0\}$ and $0$ for $1 + \gamma x \le 0$ (equation `(E1)`,
extending continuously to $0$ at the left endpoint $1 + \gamma x = 0$ for $\gamma > 0$). -/
noncomputable def extremeValueCDF (γ x : ℝ) : ℝ :=
  if 0 < 1 + γ * x then Real.exp (-((1 + γ * x) ^ (-γ⁻¹))) else 0

theorem extremeValueCDF_def (γ x : ℝ) :
    extremeValueCDF γ x = if 0 < 1 + γ * x then Real.exp (-((1 + γ * x) ^ (-γ⁻¹))) else 0 := by
  unfold extremeValueCDF; rfl

@[simp]
theorem extremeValueCDF_of_pos {γ x : ℝ} (h : 0 < 1 + γ * x) :
    extremeValueCDF γ x = Real.exp (-((1 + γ * x) ^ (-γ⁻¹))) := by
  rw [extremeValueCDF_def, ite_eq_left h]

@[simp]
theorem extremeValueCDF_of_nonpos {γ x : ℝ} (h : 1 + γ * x ≤ 0) :
    extremeValueCDF γ x = 0 := by
  rw [extremeValueCDF_def, ite_eq_right (not_lt.mpr h)]

theorem extremeValueCDF_nonneg (γ x : ℝ) : 0 ≤ extremeValueCDF γ x := by
  rw [extremeValueCDF_def]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem extremeValueCDF_le_one (γ x : ℝ) : extremeValueCDF γ x ≤ 1 := by
  rw [extremeValueCDF_def]
  split_ifs with h
  · rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.rpow_nonneg h.le _)
  · exact zero_le_one

theorem extremeValueCDF_monotone {γ : ℝ} (hγ : 0 < γ) : Monotone (extremeValueCDF γ) := by
  intro x y hxy
  by_cases hx : 0 < 1 + γ * x
  · have hy : 0 < 1 + γ * y := by nlinarith
    rw [extremeValueCDF_of_pos hx, extremeValueCDF_of_pos hy, Real.exp_le_exp, neg_le_neg_iff]
    exact Real.rpow_le_rpow_of_nonpos hx (by nlinarith) (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
  · rw [extremeValueCDF_of_nonpos (not_lt.mp hx)]
    exact extremeValueCDF_nonneg γ y

/-- Pareto-type upper tail representation $\bar{F}(x) = 1 - F(x) = x^{-1/\gamma} \ell_F(x)$ for
$x > 1$ with $\gamma > 0$ and $\ell_F$ slowly varying at infinity (equations `(E2)`--`(E3)`). -/
def IsParetoTypeTail (F : ℝ → ℝ) (γ : ℝ) (ℓ_F : ℝ → ℝ) : Prop :=
  0 < γ ∧ Asymptotics.IsSlowlyVarying ℓ_F ∧ ∀ x : ℝ, 1 < x → 1 - F x = x ^ (-γ⁻¹) * ℓ_F x

theorem isParetoTypeTail_def (F : ℝ → ℝ) (γ : ℝ) (ℓ_F : ℝ → ℝ) :
    IsParetoTypeTail F γ ℓ_F =
      (0 < γ ∧ Asymptotics.IsSlowlyVarying ℓ_F ∧
        ∀ x : ℝ, 1 < x → 1 - F x = x ^ (-γ⁻¹) * ℓ_F x) := by
  unfold IsParetoTypeTail; rfl

/-- Tail quantile function representation $U(x) = x^\gamma \ell_u(x)$ for $x > 1$ with $\gamma > 0$
and $\ell_u$ slowly varying at infinity (equations `(E3)`--`(E4)`). -/
def IsParetoTypeTailQuantile (U : ℝ → ℝ) (γ : ℝ) (ℓ_u : ℝ → ℝ) : Prop :=
  0 < γ ∧ Asymptotics.IsSlowlyVarying ℓ_u ∧ ∀ x : ℝ, 1 < x → U x = x ^ γ * ℓ_u x

theorem isParetoTypeTailQuantile_def (U : ℝ → ℝ) (γ : ℝ) (ℓ_u : ℝ → ℝ) :
    IsParetoTypeTailQuantile U γ ℓ_u =
      (0 < γ ∧ Asymptotics.IsSlowlyVarying ℓ_u ∧ ∀ x : ℝ, 1 < x → U x = x ^ γ * ℓ_u x) := by
  unfold IsParetoTypeTailQuantile; rfl

/-- Box--Cox kernel $k_\rho(\lambda) = (\lambda^\rho - 1) / \rho$ entering the second-order
regular variation condition (equation `(E10)`). -/
noncomputable def boxCoxKernel (ρ lam : ℝ) : ℝ :=
  (lam ^ ρ - 1) / ρ

theorem boxCoxKernel_def (ρ lam : ℝ) : boxCoxKernel ρ lam = (lam ^ ρ - 1) / ρ := by
  unfold boxCoxKernel; rfl

/-- Second-order slow variation assumption $(R_\ell)$ on $\ell_F$: there exists a positive
auxiliary function $b$ regularly varying with index $\rho < 0$ and $b(x) \to 0$ as $x \to \infty$
such that $\log(\ell_F(\lambda x) / \ell_F(x)) / b(x) \to k_\rho(\lambda)$ for all $\lambda \ge 1$
(equation `(E10)`). -/
def HasSecondOrderSlowVariation (ℓ_F b : ℝ → ℝ) (ρ : ℝ) : Prop :=
  ρ < 0 ∧ Asymptotics.IsRegularlyVarying b ρ ∧ (∀ x : ℝ, 1 < x → 0 < b x) ∧
    Tendsto b atTop (𝓝 0) ∧
    ∀ lam : ℝ, 1 ≤ lam →
      Tendsto (fun x : ℝ ↦ (Real.log (ℓ_F (lam * x) / ℓ_F x) - b x * boxCoxKernel ρ lam) / b x)
        atTop (𝓝 0)

theorem hasSecondOrderSlowVariation_def (ℓ_F b : ℝ → ℝ) (ρ : ℝ) :
    HasSecondOrderSlowVariation ℓ_F b ρ =
      (ρ < 0 ∧ Asymptotics.IsRegularlyVarying b ρ ∧ (∀ x : ℝ, 1 < x → 0 < b x) ∧
        Tendsto b atTop (𝓝 0) ∧
        ∀ lam : ℝ, 1 ≤ lam →
          Tendsto
            (fun x : ℝ ↦ (Real.log (ℓ_F (lam * x) / ℓ_F x) - b x * boxCoxKernel ρ lam) / b x)
            atTop (𝓝 0)) := by
  unfold HasSecondOrderSlowVariation; rfl

/-- Weighted log-spacings $Z_{j+1} = (j + 1) \log(X_{n-j, n} / X_{n-j-1, n})$ of the top $k + 1$
order statistics of a sample $X : \mathrm{Fin}\,n \to \mathbb{R}$ (equation `(E5)`). -/
noncomputable def weightedLogSpacing {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (j : Fin k) (hk : k < n) :
    ℝ :=
  ((j : ℝ) + 1) *
    Real.log (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x /
      TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩ x)

theorem weightedLogSpacing_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (j : Fin k) (hk : k < n) :
    weightedLogSpacing x k j hk =
      ((j : ℝ) + 1) *
        Real.log (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x /
          TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩ x) := by
  unfold weightedLogSpacing; rfl

/-- Classical Hill estimator $\gamma_k^H = \frac{1}{k} \sum_{j=1}^k Z_j$ (equation `(E9)`). -/
noncomputable def hillEstimator (k : ℕ) (Z : Fin k → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j : Fin k, Z j

theorem hillEstimator_def (k : ℕ) (Z : Fin k → ℝ) :
    hillEstimator k Z = (k : ℝ)⁻¹ * ∑ j : Fin k, Z j := by
  unfold hillEstimator; rfl

/-! ### WLS Weights, Covariates, Design Moments, and Estimators -/

/-- Linearly decreasing weight $W_{j+1} = 1 - \frac{j + 1}{k + 1}$ for $j \in \mathrm{Fin}\,k$
(equation `(E13)`). -/
noncomputable def wlsWeight (k : ℕ) (j : Fin k) : ℝ :=
  1 - ((j : ℝ) + 1) / ((k : ℝ) + 1)

theorem wlsWeight_def (k : ℕ) (j : Fin k) :
    wlsWeight k j = 1 - ((j : ℝ) + 1) / ((k : ℝ) + 1) := by
  unfold wlsWeight; rfl

/-- Normalized weight $\tilde{W}_{j+1} = W_{j+1} / \sum_{i=1}^k W_i$ (equation `(WT)`). -/
noncomputable def normWlsWeight (k : ℕ) (j : Fin k) : ℝ :=
  wlsWeight k j / ∑ i : Fin k, wlsWeight k i

theorem normWlsWeight_def (k : ℕ) (j : Fin k) :
    normWlsWeight k j = wlsWeight k j / ∑ i : Fin k, wlsWeight k i := by
  unfold normWlsWeight; rfl

/-- Second-order regression covariate $C_{j+1}(\rho) = ((j + 1)/(k + 1))^{-\rho}$
(equation `(E11)`). -/
noncomputable def wlsCovariate (k : ℕ) (ρ : ℝ) (j : Fin k) : ℝ :=
  (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-ρ)

theorem wlsCovariate_def (k : ℕ) (ρ : ℝ) (j : Fin k) :
    wlsCovariate k ρ j = (((j : ℝ) + 1) / ((k : ℝ) + 1)) ^ (-ρ) := by
  unfold wlsCovariate; rfl

/-- Weighted mean covariate $S_1 = \sum_{j=1}^k \tilde{W}_j C_j$. -/
noncomputable def wlsS1 (k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j

theorem wlsS1_def (k : ℕ) (ρ : ℝ) :
    wlsS1 k ρ = ∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j := by
  unfold wlsS1; rfl

/-- Weighted covariate variance $S_2 = \sum_{j=1}^k \tilde{W}_j C_j^2 - S_1^2$. -/
noncomputable def wlsS2 (k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j ^ 2 - wlsS1 k ρ ^ 2

theorem wlsS2_def (k : ℕ) (ρ : ℝ) :
    wlsS2 k ρ = ∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j ^ 2 - wlsS1 k ρ ^ 2 := by
  unfold wlsS2; rfl

/-- Squared-weight first moment $\dot{S} = \sum_{j=1}^k \tilde{W}_j^2 (S_1 - C_j)$. -/
noncomputable def wlsDotS (k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j)

theorem wlsDotS_def (k : ℕ) (ρ : ℝ) :
    wlsDotS k ρ = ∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j) := by
  unfold wlsDotS; rfl

/-- Squared-weight second moment $\ddot{S} = \sum_{j=1}^k \tilde{W}_j^2 (S_1 - C_j)^2$. -/
noncomputable def wlsDDotS (k : ℕ) (ρ : ℝ) : ℝ :=
  ∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2

theorem wlsDDotS_def (k : ℕ) (ρ : ℝ) :
    wlsDDotS k ρ = ∑ j : Fin k, normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2 := by
  unfold wlsDDotS; rfl

/-- WLS slope weight $\mathscr{M}_k(C_j) = \tilde{W}_j (C_j - S_1) / S_2$ (equation `(E19)`). -/
noncomputable def wlsSlopeWeight (k : ℕ) (ρ : ℝ) (j : Fin k) : ℝ :=
  normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) / wlsS2 k ρ

theorem wlsSlopeWeight_def (k : ℕ) (ρ : ℝ) (j : Fin k) :
    wlsSlopeWeight k ρ j = normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) / wlsS2 k ρ := by
  unfold wlsSlopeWeight; rfl

/-- WLS intercept weight $\tilde{W}_j (1 + (S_1^2 - S_1 C_j) / S_2)$ appearing in the linear
representation of $\hat{\gamma}_{wls}^+$. -/
noncomputable def wlsInterceptWeight (k : ℕ) (ρ : ℝ) (j : Fin k) : ℝ :=
  normWlsWeight k j * (1 + (wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ)

theorem wlsInterceptWeight_def (k : ℕ) (ρ : ℝ) (j : Fin k) :
    wlsInterceptWeight k ρ j =
      normWlsWeight k j * (1 + (wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ) := by
  unfold wlsInterceptWeight; rfl

/-- Reciprocal limiting design variance $S(\rho) = (1 - 2\rho)(1 - \rho)^2(2 - \rho)^2 /
(\rho^2(5 - \rho))$. -/
noncomputable def wlsAsympS (ρ : ℝ) : ℝ :=
  (1 - 2 * ρ) * (1 - ρ) ^ 2 * (2 - ρ) ^ 2 / (ρ ^ 2 * (5 - ρ))

theorem wlsAsympS_def (ρ : ℝ) :
    wlsAsympS ρ = (1 - 2 * ρ) * (1 - ρ) ^ 2 * (2 - ρ) ^ 2 / (ρ ^ 2 * (5 - ρ)) := by
  unfold wlsAsympS; rfl

/-- Weighted least squares loss $L_k(\gamma, b; W) = \sum_{j=1}^k W_j (Z_j - \gamma - b C_j)^2$
(equation `(E12)`). -/
noncomputable def wlsLoss (k : ℕ) (ρ γ b : ℝ) (Z : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, wlsWeight k j * (Z j - γ - b * wlsCovariate k ρ j) ^ 2

theorem wlsLoss_def (k : ℕ) (ρ γ b : ℝ) (Z : Fin k → ℝ) :
    wlsLoss k ρ γ b Z = ∑ j : Fin k, wlsWeight k j * (Z j - γ - b * wlsCovariate k ρ j) ^ 2 := by
  unfold wlsLoss; rfl

/-- Weighted least squares slope estimator $\hat{b}_{n,k}$ (equation `(BWLS)`). -/
noncomputable def wlsSlopeEst (k : ℕ) (ρ : ℝ) (Z : Fin k → ℝ) : ℝ :=
  (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * Z j) / wlsS2 k ρ

theorem wlsSlopeEst_def (k : ℕ) (ρ : ℝ) (Z : Fin k → ℝ) :
    wlsSlopeEst k ρ Z =
      (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * Z j) / wlsS2 k ρ := by
  unfold wlsSlopeEst; rfl

/-- Reduced-bias weighted least squares estimator $\hat{\gamma}_{wls}^+$ of the extreme value index
(equation `(RWLSP)`). -/
noncomputable def wlsEviEst (k : ℕ) (ρ : ℝ) (Z : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, normWlsWeight k j * Z j - wlsSlopeEst k ρ Z * wlsS1 k ρ

theorem wlsEviEst_def (k : ℕ) (ρ : ℝ) (Z : Fin k → ℝ) :
    wlsEviEst k ρ Z = ∑ j : Fin k, normWlsWeight k j * Z j - wlsSlopeEst k ρ Z * wlsS1 k ρ := by
  unfold wlsEviEst; rfl

/-! ### Exact Asymptotic Constants -/

/-- Asymptotic limit $2 / ((1 - \rho)(2 - \rho))$ of $S_1$. -/
noncomputable def wlsS1Lim (ρ : ℝ) : ℝ :=
  2 / ((1 - ρ) * (2 - ρ))

theorem wlsS1Lim_def (ρ : ℝ) : wlsS1Lim ρ = 2 / ((1 - ρ) * (2 - ρ)) := by
  unfold wlsS1Lim; rfl

/-- Asymptotic limit $\rho^2 (5 - \rho) / ((1 - 2\rho)(1 - \rho)^2(2 - \rho)^2)$ of $S_2$. -/
noncomputable def wlsS2Lim (ρ : ℝ) : ℝ :=
  ρ ^ 2 * (5 - ρ) / ((1 - 2 * ρ) * (1 - ρ) ^ 2 * (2 - ρ) ^ 2)

theorem wlsS2Lim_def (ρ : ℝ) :
    wlsS2Lim ρ = ρ ^ 2 * (5 - ρ) / ((1 - 2 * ρ) * (1 - ρ) ^ 2 * (2 - ρ) ^ 2) := by
  unfold wlsS2Lim; rfl

/-- Asymptotic limit $-8\rho / (3(1 - \rho)(2 - \rho)(3 - \rho))$ of $k \dot{S}$. -/
noncomputable def wlsDotSLim (ρ : ℝ) : ℝ :=
  -8 * ρ / (3 * (1 - ρ) * (2 - ρ) * (3 - ρ))

theorem wlsDotSLim_def (ρ : ℝ) :
    wlsDotSLim ρ = -8 * ρ / (3 * (1 - ρ) * (2 - ρ) * (3 - ρ)) := by
  unfold wlsDotSLim; rfl

/-- Asymptotic limit of $k \ddot{S}$ for $\rho < 0$. -/
noncomputable def wlsDDotSLim (ρ : ℝ) : ℝ :=
  4 / 3 * wlsS1Lim ρ ^ 2 - 16 * wlsS1Lim ρ / ((1 - ρ) * (2 - ρ) * (3 - ρ)) +
    4 / ((1 - 2 * ρ) * (1 - ρ) * (3 - 2 * ρ))

theorem wlsDDotSLim_def (ρ : ℝ) :
    wlsDDotSLim ρ =
      4 / 3 * wlsS1Lim ρ ^ 2 - 16 * wlsS1Lim ρ / ((1 - ρ) * (2 - ρ) * (3 - ρ)) +
        4 / ((1 - 2 * ρ) * (1 - ρ) * (3 - 2 * ρ)) := by
  unfold wlsDDotSLim; rfl

/-- Exact asymptotic variance factor $\sigma_{wls}^2(\rho)$ of
$\sqrt{k}(\hat{\gamma}_{wls}^+ - \gamma) / \gamma$ for $\rho < 0$. -/
noncomputable def wlsAsympVar (ρ : ℝ) : ℝ :=
  4 / 3 + 2 * wlsS1Lim ρ * wlsDotSLim ρ / wlsS2Lim ρ +
    wlsS1Lim ρ ^ 2 * wlsDDotSLim ρ / wlsS2Lim ρ ^ 2

theorem wlsAsympVar_def (ρ : ℝ) :
    wlsAsympVar ρ =
      4 / 3 + 2 * wlsS1Lim ρ * wlsDotSLim ρ / wlsS2Lim ρ +
        wlsS1Lim ρ ^ 2 * wlsDDotSLim ρ / wlsS2Lim ρ ^ 2 := by
  unfold wlsAsympVar; rfl

/-! ### Exact Weight, Covariate, and Estimator Identities -/

private theorem sum_fin_val_real (k : ℕ) :
    (∑ x : Fin k, (x : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem sum_fin_sub_val_sq_real (k : ℕ) :
    (∑ j : Fin k, ((k : ℝ) - (j : ℝ)) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    have hrew :
        (∑ x : Fin m, ((m : ℝ) + 1 - (x : ℝ)) ^ 2) =
          (∑ x : Fin m, ((m : ℝ) - (x : ℝ)) ^ 2) +
            2 * (∑ x : Fin m, ((m : ℝ) - (x : ℝ))) + (m : ℝ) := by
      have hcard : (m : ℝ) = ∑ _x : Fin m, (1 : ℝ) := by simp
      calc
        (∑ x : Fin m, ((m : ℝ) + 1 - (x : ℝ)) ^ 2)
            = ∑ x : Fin m, (((m : ℝ) - (x : ℝ)) ^ 2 + 2 * ((m : ℝ) - (x : ℝ)) + 1) := by
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x : Fin m, ((m : ℝ) - (x : ℝ)) ^ 2) +
              2 * (∑ x : Fin m, ((m : ℝ) - (x : ℝ))) + ∑ _x : Fin m, (1 : ℝ) := by
              simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ x : Fin m, ((m : ℝ) - (x : ℝ)) ^ 2) +
              2 * (∑ x : Fin m, ((m : ℝ) - (x : ℝ))) + (m : ℝ) := by rw [← hcard]
    have hlin : (∑ x : Fin m, ((m : ℝ) - (x : ℝ))) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_fin_val_real]
      ring
    rw [hrew, ih, hlin]
    ring

/-- Exact sum of unnormalized weights: $\sum_{j=0}^{k-1} W_{j+1} = k / 2$. -/
@[simp]
theorem sum_wlsWeight (k : ℕ) : ∑ j : Fin k, wlsWeight k j = (k : ℝ) / 2 := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [wlsWeight_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_fin_val_real]
  field_simp
  ring

/-- Explicit closed form $\tilde{W}_{j+1} = 2(k - j) / (k(k + 1))$ for $k \ge 1$. -/
theorem normWlsWeight_eq {k : ℕ} (hk : 0 < k) (j : Fin k) :
    normWlsWeight k j = 2 * ((k : ℝ) - (j : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [normWlsWeight_def, sum_wlsWeight, wlsWeight_def]
  field_simp
  ring

/-- Every unnormalized weight satisfies $0 < W_{j+1} \le 1$. -/
theorem wlsWeight_pos (k : ℕ) (j : Fin k) : 0 < wlsWeight k j := by
  rw [wlsWeight_def, sub_pos, div_lt_one (by positivity)]
  have hj : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.isLt
  linarith

theorem wlsWeight_le_one (k : ℕ) (j : Fin k) : wlsWeight k j ≤ 1 := by
  rw [wlsWeight_def]
  have : 0 ≤ ((j : ℝ) + 1) / ((k : ℝ) + 1) := by positivity
  linarith

/-- Normalized weights are strictly positive, bounded by $2 / k$, and sum to $1$. -/
theorem normWlsWeight_pos {k : ℕ} (hk : 0 < k) (j : Fin k) : 0 < normWlsWeight k j := by
  rw [normWlsWeight_def, sum_wlsWeight]
  exact div_pos (wlsWeight_pos k j) (by positivity)

theorem normWlsWeight_le_two_div {k : ℕ} (hk : 0 < k) (j : Fin k) :
    normWlsWeight k j ≤ 2 / (k : ℝ) := by
  rw [normWlsWeight_def, sum_wlsWeight, div_div_eq_mul_div, mul_comm (wlsWeight k j) 2]
  exact div_le_div_of_nonneg_right (by linarith [wlsWeight_le_one k j]) (by positivity)

@[simp]
theorem sum_normWlsWeight {k : ℕ} (hk : 0 < k) : ∑ j : Fin k, normWlsWeight k j = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [normWlsWeight_def, ← Finset.sum_div, sum_wlsWeight]
  exact div_self (by positivity)

/-- Exact sum of squared normalized weights: $\sum_{j=0}^{k-1} \tilde{W}_{j+1}^2 =
2(2k + 1) / (3k(k + 1))$. -/
theorem sum_normWlsWeight_sq {k : ℕ} (hk : 0 < k) :
    ∑ j : Fin k, normWlsWeight k j ^ 2 =
      2 * (2 * (k : ℝ) + 1) / (3 * (k : ℝ) * ((k : ℝ) + 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  calc
    (∑ j : Fin k, normWlsWeight k j ^ 2)
        = (4 / (((k : ℝ) * ((k : ℝ) + 1)) ^ 2)) * ∑ j : Fin k, ((k : ℝ) - (j : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [normWlsWeight_eq hk j]
          field_simp
          ring
    _ = 2 * (2 * (k : ℝ) + 1) / (3 * (k : ℝ) * ((k : ℝ) + 1)) := by
          rw [sum_fin_sub_val_sq_real]
          field_simp
          ring

/-- For $\rho \le 0$, the covariates satisfy $0 < C_{j+1}(\rho) \le 1$, and hence
$0 \le S_1(k, \rho) \le 1$. -/
theorem wlsCovariate_pos (k : ℕ) (ρ : ℝ) (j : Fin k) : 0 < wlsCovariate k ρ j := by
  rw [wlsCovariate_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem wlsCovariate_le_one {k : ℕ} {ρ : ℝ} (hρ : ρ ≤ 0) (j : Fin k) :
    wlsCovariate k ρ j ≤ 1 := by
  rw [wlsCovariate_def]
  refine Real.rpow_le_one (by positivity) ?_ (by linarith)
  rw [div_le_one (by positivity)]
  have hj : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.isLt
  linarith

/-- Lower bound $1 / (k + 1)^{-\rho} \le C_{j+1}(\rho)$ for $\rho \le 0$ and $j \in \mathrm{Fin}\,k$
(Section 1, preceding equation `(Bound)`). -/
theorem inv_le_wlsCovariate {k : ℕ} {ρ : ℝ} (hρ : ρ ≤ 0) (j : Fin k) :
    1 / ((k : ℝ) + 1) ^ (-ρ) ≤ wlsCovariate k ρ j := by
  rw [wlsCovariate_def]
  have hbase : 1 / ((k : ℝ) + 1) ≤ ((j : ℝ) + 1) / ((k : ℝ) + 1) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hpow := Real.rpow_le_rpow (by positivity) hbase (neg_nonneg.mpr hρ)
  rwa [Real.div_rpow zero_le_one (by positivity), Real.one_rpow] at hpow

/-- Regression mean bounds `(Bound)` (`WLS-April9-2022.tex:205`) for $\rho \le 0$ and $b \ge 0$:
$$\gamma + \frac{b}{(k + 1)^{-\rho}} \le \gamma + b C_{j+1}(\rho) \le \gamma + b.$$ -/
theorem mean_bounds_of_wlsCovariate {k : ℕ} {ρ γ b : ℝ} (hρ : ρ ≤ 0) (hb : 0 ≤ b) (j : Fin k) :
    γ + b / ((k : ℝ) + 1) ^ (-ρ) ≤ γ + b * wlsCovariate k ρ j ∧
      γ + b * wlsCovariate k ρ j ≤ γ + b := by
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (inv_le_wlsCovariate hρ j) hb
    rw [mul_one_div] at h1
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (wlsCovariate_le_one hρ j) hb
    linarith

/-- Expectation-level mean bounds `(Bound)` (`WLS-April9-2022.tex:205`) for random
$\hat{\rho} \le 0$ and $\hat{b} \ge 0$:
$$\gamma + \mathbb{E}\!\left[\frac{\hat{b}}{(k + 1)^{-\hat{\rho}}}\right]
\le \gamma + \mathbb{E}\!\left[\hat{b} C_{j+1}(\hat{\rho})\right]
\le \gamma + \mathbb{E}[\hat{b}].$$ -/
theorem integral_mean_bounds_of_wlsCovariate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (γ : ℝ) {ρhat bhat : Ω → ℝ}
    (hρ : ∀ ω, ρhat ω ≤ 0) (hb : ∀ ω, 0 ≤ bhat ω)
    (hint_lo : Integrable (fun ω ↦ bhat ω / ((k : ℝ) + 1) ^ (-ρhat ω)) P)
    (hint_mid : ∀ j : Fin k, Integrable (fun ω ↦ bhat ω * wlsCovariate k (ρhat ω) j) P)
    (hint_hi : Integrable bhat P) (j : Fin k) :
    γ + ∫ ω, bhat ω / ((k : ℝ) + 1) ^ (-ρhat ω) ∂P ≤
      γ + ∫ ω, bhat ω * wlsCovariate k (ρhat ω) j ∂P ∧
    γ + ∫ ω, bhat ω * wlsCovariate k (ρhat ω) j ∂P ≤
      γ + ∫ ω, bhat ω ∂P := by
  constructor
  · have hle : ∀ ω, bhat ω / ((k : ℝ) + 1) ^ (-ρhat ω) ≤ bhat ω * wlsCovariate k (ρhat ω) j :=
      fun ω ↦ by
        have := (mean_bounds_of_wlsCovariate (γ := 0) (hρ ω) (hb ω) j).1
        linarith
    linarith [integral_mono hint_lo (hint_mid j) hle]
  · have hle : ∀ ω, bhat ω * wlsCovariate k (ρhat ω) j ≤ bhat ω := fun ω ↦ by
      have := (mean_bounds_of_wlsCovariate (γ := 0) (hρ ω) (hb ω) j).2
      linarith
    linarith [integral_mono (hint_mid j) hint_hi hle]

theorem wlsS1_nonneg {k : ℕ} (hk : 0 < k) (ρ : ℝ) : 0 ≤ wlsS1 k ρ := by
  rw [wlsS1_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (normWlsWeight_pos hk j).le (wlsCovariate_pos k ρ j).le

theorem wlsS1_le_one {k : ℕ} (hk : 0 < k) {ρ : ℝ} (hρ : ρ ≤ 0) : wlsS1 k ρ ≤ 1 := by
  rw [wlsS1_def]
  calc
    (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j)
        ≤ ∑ j : Fin k, normWlsWeight k j * 1 :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (wlsCovariate_le_one hρ j) (normWlsWeight_pos hk j).le
    _ = 1 := by simp [sum_normWlsWeight hk]

/-- Centered representation $S_2 = \sum_{j=0}^{k-1} \tilde{W}_{j+1} (C_{j+1} - S_1)^2$ for
$k \ge 1$. -/
theorem wlsS2_eq_sum_sq {k : ℕ} (hk : 0 < k) (ρ : ℝ) :
    wlsS2 k ρ = ∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 := by
  have hsum1 : ∑ j : Fin k, normWlsWeight k j = 1 := sum_normWlsWeight hk
  have hexp :
      (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2) =
        (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j ^ 2) -
          2 * wlsS1 k ρ * (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j) +
          wlsS1 k ρ ^ 2 * (∑ j : Fin k, normWlsWeight k j) := by
    calc
      (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2)
          = ∑ j : Fin k,
              (normWlsWeight k j * wlsCovariate k ρ j ^ 2 -
                2 * wlsS1 k ρ * (normWlsWeight k j * wlsCovariate k ρ j) +
                wlsS1 k ρ ^ 2 * normWlsWeight k j) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j ^ 2) -
            2 * wlsS1 k ρ * (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j) +
            wlsS1 k ρ ^ 2 * (∑ j : Fin k, normWlsWeight k j) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hexp, ← wlsS1_def, hsum1, wlsS2_def]
  ring

theorem wlsS2_nonneg {k : ℕ} (hk : 0 < k) (ρ : ℝ) : 0 ≤ wlsS2 k ρ := by
  rw [wlsS2_eq_sum_sq hk ρ]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (normWlsWeight_pos hk j).le (sq_nonneg _)

/-- For $k \ge 2$ and $\rho \ne 0$, the design variance $S_2(k, \rho)$ is strictly positive. -/
theorem wlsS2_pos {k : ℕ} (hk : 2 ≤ k) {ρ : ℝ} (hρ : ρ ≠ 0) : 0 < wlsS2 k ρ := by
  have hk1 : 0 < k := by omega
  rw [wlsS2_eq_sum_sq hk1 ρ]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (normWlsWeight_pos hk1 j).le (sq_nonneg _)) ?_
  by_contra! hall
  have hconst : ∀ j : Fin k, wlsCovariate k ρ j = wlsS1 k ρ := fun j ↦ by
    have hj0 := hall j (Finset.mem_univ j)
    have hmul0 : normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) ^ 2 = 0 :=
      le_antisymm hj0 (mul_nonneg (normWlsWeight_pos hk1 j).le (sq_nonneg _))
    rcases mul_eq_zero.mp hmul0 with hw | hsq
    · exact absurd hw (normWlsWeight_pos hk1 j).ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h01 : wlsCovariate k ρ ⟨0, by omega⟩ = wlsCovariate k ρ ⟨1, by omega⟩ := by
    rw [hconst ⟨0, by omega⟩, hconst ⟨1, by omega⟩]
  simp only [wlsCovariate_def, CharP.cast_eq_zero, zero_add, Nat.cast_one] at h01
  have hlog := congr_arg Real.log h01
  have hp1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hp2 : (0 : ℝ) < (1 + 1) / ((k : ℝ) + 1) := by positivity
  rw [Real.log_rpow hp1, Real.log_rpow hp2] at hlog
  have hneg_rho : -ρ ≠ 0 := neg_ne_zero.mpr hρ
  have hlogs_eq : Real.log (1 / ((k : ℝ) + 1)) = Real.log ((1 + 1) / ((k : ℝ) + 1)) :=
    mul_left_cancel₀ hneg_rho hlog
  have hfrac_eq : 1 / ((k : ℝ) + 1) = (1 + 1) / ((k : ℝ) + 1) :=
    Real.log_injOn_pos hp1 hp2 hlogs_eq
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h12 : (1 : ℝ) = 1 + 1 := (div_left_inj₀ hk_ne).mp hfrac_eq
  linarith

/-! ### Linear Estimator Representations, Orthogonality, and WLS Optimality -/

/-- The slope estimator $\hat{b}_{n,k}$ is the $\mathscr{M}_k(C_j)$-weighted sum of $Z_j$. -/
theorem wlsSlopeEst_eq_sum (k : ℕ) (ρ : ℝ) (Z : Fin k → ℝ) :
    wlsSlopeEst k ρ Z = ∑ j : Fin k, wlsSlopeWeight k ρ j * Z j := by
  rw [wlsSlopeEst_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wlsSlopeWeight_def]
  ring

/-- Alternative linear representation $\hat{\gamma}_{wls}^+ = \sum_{j=0}^{k-1} \tilde{W}_{j+1}
(1 + (S_1^2 - S_1 C_{j+1}) / S_2) Z_{j+1}$ (Section 2.1, p. 6). -/
theorem wlsEviEst_eq_sum (k : ℕ) (ρ : ℝ) (Z : Fin k → ℝ) :
    wlsEviEst k ρ Z = ∑ j : Fin k, wlsInterceptWeight k ρ j * Z j := by
  rw [wlsEviEst_def, wlsSlopeEst_def, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wlsInterceptWeight_def]
  ring

/-- Slope weights sum to $0$ and have inner product $1$ with $C_j$ whenever $S_2 \ne 0$. -/
theorem sum_wlsSlopeWeight {k : ℕ} (hk : 0 < k) (ρ : ℝ) :
    ∑ j : Fin k, wlsSlopeWeight k ρ j = 0 := by
  simp only [wlsSlopeWeight_def, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, sum_normWlsWeight hk, one_mul, ← wlsS1_def, sub_self, zero_div]

theorem sum_wlsSlopeWeight_mul_covariate (k : ℕ) {ρ : ℝ} (hs2 : wlsS2 k ρ ≠ 0) :
    ∑ j : Fin k, wlsSlopeWeight k ρ j * wlsCovariate k ρ j = 1 := by
  have hnum :
      (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * wlsCovariate k ρ j) =
        wlsS2 k ρ := by
    calc
      (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * wlsCovariate k ρ j)
          = ∑ j : Fin k,
              (normWlsWeight k j * wlsCovariate k ρ j ^ 2 -
                wlsS1 k ρ * (normWlsWeight k j * wlsCovariate k ρ j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j ^ 2) -
            wlsS1 k ρ * (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j) := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = wlsS2 k ρ := by rw [← wlsS1_def, wlsS2_def]; ring
  simp only [wlsSlopeWeight_def, div_mul_eq_mul_div, ← Finset.sum_div, hnum]
  exact div_self hs2

/-- Intercept weights sum to $1$ and are orthogonal to $C_j$ whenever $S_2 \ne 0$. -/
theorem sum_wlsInterceptWeight {k : ℕ} (hk : 0 < k) (ρ : ℝ) :
    ∑ j : Fin k, wlsInterceptWeight k ρ j = 1 := by
  have h1 := wlsEviEst_eq_sum k ρ (fun _ ↦ 1)
  simp only [mul_one] at h1
  rw [← h1, wlsEviEst_def, wlsSlopeEst_eq_sum]
  simp only [mul_one, sum_wlsSlopeWeight hk, zero_mul, sub_zero, sum_normWlsWeight hk]

theorem sum_wlsInterceptWeight_mul_covariate (k : ℕ) {ρ : ℝ} (hs2 : wlsS2 k ρ ≠ 0) :
    ∑ j : Fin k, wlsInterceptWeight k ρ j * wlsCovariate k ρ j = 0 := by
  have h1 := wlsEviEst_eq_sum k ρ (wlsCovariate k ρ)
  rw [← h1, wlsEviEst_def, wlsSlopeEst_eq_sum, sum_wlsSlopeWeight_mul_covariate k hs2, one_mul,
    ← wlsS1_def, sub_self]

/-- **Global WLS optimality**: for $k \ge 1$ and $S_2(k, \rho) > 0$, the pair
$(\hat{\gamma}_{wls}^+, \hat{b}_{n,k})$ uniquely minimizes the weighted least squares loss
$L_k(\gamma, b; W)$ over all $(\gamma, b) \in \mathbb{R}^2$. -/
theorem wlsLoss_ge_wlsLoss_est {k : ℕ} (hk : 0 < k) {ρ : ℝ} (hs2 : 0 < wlsS2 k ρ)
    (Z : Fin k → ℝ) (γ b : ℝ) :
    wlsLoss k ρ (wlsEviEst k ρ Z) (wlsSlopeEst k ρ Z) Z ≤ wlsLoss k ρ γ b Z := by
  set γhat := wlsEviEst k ρ Z
  set bhat := wlsSlopeEst k ρ Z
  set dγ := γhat - γ
  set db := bhat - b
  set Wsum := ∑ i : Fin k, wlsWeight k i
  have hWsum : Wsum = (k : ℝ) / 2 := sum_wlsWeight k
  have hWsum_pos : 0 < Wsum := by rw [hWsum]; positivity
  have horth1 : ∑ j : Fin k, normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j) = 0 := by
    have hsplit :
        (∑ j : Fin k, normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j)) =
          (∑ j : Fin k, normWlsWeight k j * Z j) - γhat * (∑ j : Fin k, normWlsWeight k j) -
            bhat * (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j) := by
      calc
        (∑ j : Fin k, normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j))
            = ∑ j : Fin k,
                (normWlsWeight k j * Z j - γhat * normWlsWeight k j -
                  bhat * (normWlsWeight k j * wlsCovariate k ρ j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin k, normWlsWeight k j * Z j) - γhat * (∑ j : Fin k, normWlsWeight k j) -
              bhat * (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j) := by
              simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit, sum_normWlsWeight hk, mul_one, ← wlsS1_def]
    dsimp only [γhat]
    rw [wlsEviEst_def]
    ring
  have horth2 :
      ∑ j : Fin k,
        normWlsWeight k j * wlsCovariate k ρ j * (Z j - γhat - bhat * wlsCovariate k ρ j) = 0 := by
    have hdiff :
        (∑ j : Fin k,
          normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
            (Z j - γhat - bhat * wlsCovariate k ρ j)) =
          (∑ j : Fin k,
            normWlsWeight k j * wlsCovariate k ρ j * (Z j - γhat - bhat * wlsCovariate k ρ j)) -
            wlsS1 k ρ *
              ∑ j : Fin k, normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j) := by
      calc
        (∑ j : Fin k,
          normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
            (Z j - γhat - bhat * wlsCovariate k ρ j))
            = ∑ j : Fin k,
                (normWlsWeight k j * wlsCovariate k ρ j *
                    (Z j - γhat - bhat * wlsCovariate k ρ j) -
                  wlsS1 k ρ *
                    (normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j))) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (∑ j : Fin k,
              normWlsWeight k j * wlsCovariate k ρ j * (Z j - γhat - bhat * wlsCovariate k ρ j)) -
              wlsS1 k ρ *
                ∑ j : Fin k, normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j) := by
              simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    have hcov_orth :
        (∑ j : Fin k,
          normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
            (Z j - γhat - bhat * wlsCovariate k ρ j)) = 0 := by
      have hsplit :
          (∑ j : Fin k,
            normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
              (Z j - γhat - bhat * wlsCovariate k ρ j)) =
            (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * Z j) -
              γhat * (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ)) -
              bhat *
                (∑ j : Fin k,
                  normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * wlsCovariate k ρ j) := by
        calc
          (∑ j : Fin k,
            normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
              (Z j - γhat - bhat * wlsCovariate k ρ j))
              = ∑ j : Fin k,
                  (normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * Z j -
                    γhat * (normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ)) -
                    bhat *
                      (normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
                        wlsCovariate k ρ j)) := by
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * Z j) -
                γhat * (∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ)) -
                bhat *
                  (∑ j : Fin k,
                    normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) *
                      wlsCovariate k ρ j) := by
                simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      have hcenter0 : ∑ j : Fin k, normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_normWlsWeight hk,
          one_mul, ← wlsS1_def, sub_self]
      have hcov_sq :
          (∑ j : Fin k,
            normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * wlsCovariate k ρ j) =
            wlsS2 k ρ := by
        calc
          (∑ j : Fin k,
            normWlsWeight k j * (wlsCovariate k ρ j - wlsS1 k ρ) * wlsCovariate k ρ j)
              = ∑ j : Fin k,
                  (normWlsWeight k j * wlsCovariate k ρ j ^ 2 -
                    wlsS1 k ρ * (normWlsWeight k j * wlsCovariate k ρ j)) := by
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j ^ 2) -
                wlsS1 k ρ * (∑ j : Fin k, normWlsWeight k j * wlsCovariate k ρ j) := by
                simp only [Finset.sum_sub_distrib, Finset.mul_sum]
          _ = wlsS2 k ρ := by rw [← wlsS1_def, wlsS2_def]; ring
      rw [hsplit, hcenter0, mul_zero, sub_zero, hcov_sq]
      dsimp only [bhat]
      rw [wlsSlopeEst_def, div_mul_cancel₀ _ hs2.ne', sub_self]
    rw [hcov_orth, horth1, mul_zero, sub_zero] at hdiff
    exact hdiff.symm
  have hW_eq : ∀ j : Fin k, wlsWeight k j = Wsum * normWlsWeight k j := fun j ↦ by
    rw [normWlsWeight_def, mul_div_cancel₀ _ hWsum_pos.ne']
  have hpyth :
      wlsLoss k ρ γ b Z =
        wlsLoss k ρ γhat bhat Z +
          Wsum * ∑ j : Fin k, normWlsWeight k j * (dγ + db * wlsCovariate k ρ j) ^ 2 := by
    simp only [wlsLoss_def, hW_eq]
    calc
      (∑ j : Fin k, Wsum * normWlsWeight k j * (Z j - γ - b * wlsCovariate k ρ j) ^ 2)
          = ∑ j : Fin k,
              (Wsum * normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j) ^ 2 +
                2 * dγ * Wsum *
                  (normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j)) +
                2 * db * Wsum *
                  (normWlsWeight k j * wlsCovariate k ρ j *
                    (Z j - γhat - bhat * wlsCovariate k ρ j)) +
                Wsum * (normWlsWeight k j * (dγ + db * wlsCovariate k ρ j) ^ 2)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [dγ, db]
            ring
      _ = (∑ j : Fin k, Wsum * normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j) ^ 2) +
            2 * dγ * Wsum *
              (∑ j : Fin k, normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j)) +
            2 * db * Wsum *
              (∑ j : Fin k,
                normWlsWeight k j * wlsCovariate k ρ j *
                  (Z j - γhat - bhat * wlsCovariate k ρ j)) +
            Wsum * (∑ j : Fin k, normWlsWeight k j * (dγ + db * wlsCovariate k ρ j) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ j : Fin k, Wsum * normWlsWeight k j * (Z j - γhat - bhat * wlsCovariate k ρ j) ^ 2) +
            Wsum * (∑ j : Fin k, normWlsWeight k j * (dγ + db * wlsCovariate k ρ j) ^ 2) := by
            rw [horth1, horth2]
            ring
  rw [hpyth]
  have hnonneg :
      0 ≤ Wsum * ∑ j : Fin k, normWlsWeight k j * (dγ + db * wlsCovariate k ρ j) ^ 2 :=
    mul_nonneg hWsum_pos.le
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (normWlsWeight_pos hk j).le (sq_nonneg _))
  linarith

/-! ### Finite-Sample Unbiasedness and Variance under the Regression Model -/

private theorem integrable_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hint : ∀ j : Fin k, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j : Fin k, f j ω) P := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc]
    exact (ih fun j ↦ hint j.castSucc).add (hint (Fin.last m))

private theorem integral_fin_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hint : ∀ j : Fin k, Integrable (f j) P) :
    ∫ ω, ∑ j : Fin k, f j ω ∂P = ∑ j : Fin k, ∫ ω, f j ω ∂P := by
  induction k with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_castSucc]
    rw [integral_add (integrable_fin_sum fun j ↦ hint j.castSucc) (hint (Fin.last m)),
      ih fun j ↦ hint j.castSucc]

/-- **Exact conditional unbiasedness** of $\hat{b}_{n,k}$ under the exponential regression model
$\mathbb{E}[Z_{j+1}] = \gamma + b C_{j+1}(\rho)$ (Section 2.1). -/
theorem integral_wlsSlopeEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 0 < k) {ρ γ b : ℝ} (hs2 : wlsS2 k ρ ≠ 0) {Z : Fin k → Ω → ℝ}
    (hint : ∀ j : Fin k, Integrable (Z j) P)
    (hmean : ∀ j : Fin k, ∫ ω, Z j ω ∂P = γ + b * wlsCovariate k ρ j) :
    ∫ ω, wlsSlopeEst k ρ (fun j ↦ Z j ω) ∂P = b := by
  simp_rw [wlsSlopeEst_eq_sum]
  rw [integral_fin_sum fun j ↦ (hint j).const_mul _]
  simp_rw [integral_const_mul, hmean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_wlsSlopeWeight hk, zero_mul, zero_add]
  have hmul :
      (∑ j : Fin k, wlsSlopeWeight k ρ j * (b * wlsCovariate k ρ j)) =
        b * ∑ j : Fin k, wlsSlopeWeight k ρ j * wlsCovariate k ρ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, sum_wlsSlopeWeight_mul_covariate k hs2, mul_one]

/-- **Exact conditional unbiasedness** of $\hat{\gamma}_{wls}^+$ under the exponential regression
model $\mathbb{E}[Z_{j+1}] = \gamma + b C_{j+1}(\rho)$ (Section 2.1, p. 6). -/
theorem integral_wlsEviEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 0 < k) {ρ γ b : ℝ} (hs2 : wlsS2 k ρ ≠ 0) {Z : Fin k → Ω → ℝ}
    (hint : ∀ j : Fin k, Integrable (Z j) P)
    (hmean : ∀ j : Fin k, ∫ ω, Z j ω ∂P = γ + b * wlsCovariate k ρ j) :
    ∫ ω, wlsEviEst k ρ (fun j ↦ Z j ω) ∂P = γ := by
  simp_rw [wlsEviEst_eq_sum]
  rw [integral_fin_sum fun j ↦ (hint j).const_mul _]
  simp_rw [integral_const_mul, hmean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_wlsInterceptWeight hk]
  have hmul :
      (∑ j : Fin k, wlsInterceptWeight k ρ j * (b * wlsCovariate k ρ j)) =
        b * ∑ j : Fin k, wlsInterceptWeight k ρ j * wlsCovariate k ρ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, sum_wlsInterceptWeight_mul_covariate k hs2, mul_zero, add_zero, one_mul]

/-- Exact sum of squared intercept weights: $\sum_{j=0}^{k-1} \tilde{W}_{j+1}^2
(1 + (S_1^2 - S_1 C_{j+1}) / S_2)^2 = \sum_{j=0}^{k-1} \tilde{W}_{j+1}^2 +
2 S_1 \dot{S} / S_2 + S_1^2 \ddot{S} / S_2^2$. -/
theorem sum_wlsInterceptWeight_sq (k : ℕ) (ρ : ℝ) :
    ∑ j : Fin k, wlsInterceptWeight k ρ j ^ 2 =
      (∑ j : Fin k, normWlsWeight k j ^ 2) +
        2 * wlsS1 k ρ * wlsDotS k ρ / wlsS2 k ρ +
        wlsS1 k ρ ^ 2 * wlsDDotS k ρ / wlsS2 k ρ ^ 2 := by
  simp only [wlsInterceptWeight_def, wlsDotS_def, wlsDDotS_def, Finset.mul_sum]
  calc
    (∑ j : Fin k,
        (normWlsWeight k j *
          (1 + (wlsS1 k ρ ^ 2 - wlsS1 k ρ * wlsCovariate k ρ j) / wlsS2 k ρ)) ^ 2)
        = ∑ j : Fin k,
            (normWlsWeight k j ^ 2 +
              2 * wlsS1 k ρ * (normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j)) /
                wlsS2 k ρ +
              wlsS1 k ρ ^ 2 * (normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2) /
                wlsS2 k ρ ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin k, normWlsWeight k j ^ 2) +
          (∑ j : Fin k,
            2 * wlsS1 k ρ * (normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j))) /
            wlsS2 k ρ +
          (∑ j : Fin k,
            wlsS1 k ρ ^ 2 * (normWlsWeight k j ^ 2 * (wlsS1 k ρ - wlsCovariate k ρ j) ^ 2)) /
            wlsS2 k ρ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_div]

/-- **Exact finite-sample variance identity** (Section 2.1, p. 6): for independent responses
$Z_0, \dots, Z_{k-1}$ with equal variance $\mathrm{Var}(Z_j) = v$,
$$\mathrm{Var}(\hat{\gamma}_{wls}^+) = v \left(\sum_{j=0}^{k-1} \tilde{W}_{j+1}^2 +
\frac{2 S_1 \dot{S}}{S_2} + \frac{S_1^2 \ddot{S}}{S_2^2}\right).$$ -/
theorem variance_wlsEviEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (k : ℕ) (ρ v : ℝ) {Z : Fin k → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hmem : ∀ j : Fin k, MemLp (Z j) 2 P)
    (hvar : ∀ j : Fin k, variance (Z j) P = v) :
    variance (fun ω ↦ wlsEviEst k ρ (fun j ↦ Z j ω)) P =
      v * ((∑ j : Fin k, normWlsWeight k j ^ 2) +
        2 * wlsS1 k ρ * wlsDotS k ρ / wlsS2 k ρ +
        wlsS1 k ρ ^ 2 * wlsDDotS k ρ / wlsS2 k ρ ^ 2) := by
  have hindep_mul : iIndepFun (fun j : Fin k ↦ fun ω ↦ wlsInterceptWeight k ρ j * Z j ω) P :=
    hindep.comp (fun j x ↦ wlsInterceptWeight k ρ j * x) fun _ ↦ measurable_const_mul _
  have hmem_mul : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      MemLp (fun ω ↦ wlsInterceptWeight k ρ j * Z j ω) 2 P := fun j _ ↦
    (hmem j).const_mul _
  have hsum_eq : (fun ω ↦ wlsEviEst k ρ (fun j ↦ Z j ω)) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)), fun ω ↦ wlsInterceptWeight k ρ j * Z j ω := by
    ext ω
    simp [wlsEviEst_eq_sum]
  rw [hsum_eq, IndepFun.variance_sum hmem_mul fun _ _ _ _ hij ↦ hindep_mul.indepFun hij]
  simp_rw [variance_const_mul, hvar, ← Finset.sum_mul, sum_wlsInterceptWeight_sq, mul_comm]

/-! ### Section 1 Connections: Strict Pareto, Burr Table 1, and Hill Telescoping Identity -/

/-- The strict Pareto distribution $\bar{F}(x) = x^{-1/\gamma}$ ($\gamma > 0$) satisfies the
Pareto-type tail representation `(E2)` with $\ell_F \equiv 1$. -/
theorem isParetoTypeTail_strictPareto {γ : ℝ} (hγ : 0 < γ) :
    IsParetoTypeTail (fun x ↦ 1 - x ^ (-γ⁻¹)) γ (fun _ ↦ 1) := by
  rw [isParetoTypeTail_def]
  exact ⟨hγ, Asymptotics.isSlowlyVarying_const zero_lt_one, fun x _ ↦ by ring⟩

/-- The strict Pareto tail quantile function $U(x) = x^\gamma$ ($\gamma > 0$) satisfies `(E4)`
with $\ell_u \equiv 1$. -/
theorem isParetoTypeTailQuantile_strictPareto {γ : ℝ} (hγ : 0 < γ) :
    IsParetoTypeTailQuantile (fun x ↦ x ^ γ) γ (fun _ ↦ 1) := by
  rw [isParetoTypeTailQuantile_def]
  exact ⟨hγ, Asymptotics.isSlowlyVarying_const zero_lt_one, fun x _ ↦ by ring⟩

/-- The Burr distribution $\bar{F}(x) = (1 + x^\tau)^{-\lambda}$ ($\tau, \lambda > 0$, Table 1)
satisfies `(E2)` with $\gamma = (\lambda \tau)^{-1}$ and $\ell_F(x) = (1 + x^{-\tau})^{-\lambda}$.
-/
theorem isParetoTypeTail_burr {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    IsParetoTypeTail (fun x ↦ 1 - (1 + x ^ τ) ^ (-lam)) (lam * τ)⁻¹
      (fun x ↦ (1 + x ^ (-τ)) ^ (-lam)) := by
  rw [isParetoTypeTail_def]
  refine ⟨by positivity, ?_, fun x hx ↦ ?_⟩
  · have hlim : Tendsto (fun x : ℝ ↦ (1 + x ^ (-τ)) ^ (-lam)) atTop (𝓝 1) := by
      have hpow : Tendsto (fun x : ℝ ↦ x ^ (-τ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hτ
      have hbase : Tendsto (fun x : ℝ ↦ 1 + x ^ (-τ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hpow
      have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (-lam)) 1 :=
        Real.continuousAt_rpow_const 1 (-lam) (Or.inl one_ne_zero)
      have hcomp : Tendsto (fun x : ℝ ↦ (1 + x ^ (-τ)) ^ (-lam)) atTop (𝓝 ((1 : ℝ) ^ (-lam))) :=
        hcont.tendsto.comp hbase
      simpa using hcomp
    exact Asymptotics.IsSlowlyVarying.of_tendsto_nhds zero_lt_one hlim
  · have hx0 : 0 < x := by linarith
    have hsub : 1 - (1 - (1 + x ^ τ) ^ (-lam)) = (1 + x ^ τ) ^ (-lam) := by ring
    rw [hsub, inv_inv]
    have hfac : 1 + x ^ τ = x ^ τ * (1 + x ^ (-τ)) := by
      rw [mul_add, mul_one, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, add_comm]
    rw [hfac, Real.mul_rpow (Real.rpow_pos_of_pos hx0 τ).le (by positivity),
      ← Real.rpow_mul hx0.le]
    congr 2
    ring

private theorem tendsto_log_one_add_div_id_pos :
    Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun u : ℝ ↦ (1 + u)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (1 + u)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hpos : 0 < 1 + u := by linarith
    have hneg := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hneg
    have hlow : u / (1 + u) ≤ Real.log (1 + u) := by
      have hsub : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
      linarith
    rw [le_div_iff₀ hu]
    have heq : (1 + u)⁻¹ * u = u / (1 + u) := by ring
    linarith
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    have hup := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    rw [div_le_one hu]
    linarith

/-- The Burr slowly varying function $\ell_F(x) = (1 + x^{-\tau})^{-\lambda}$ ($\tau, \lambda > 0$,
Table 1) satisfies the second-order regular variation condition `(E10)` with auxiliary function
$b(x) = \lambda \tau x^{-\tau}$ and second-order parameter $\rho = -\tau < 0$. -/
theorem hasSecondOrderSlowVariation_burr {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    HasSecondOrderSlowVariation (fun x ↦ (1 + x ^ (-τ)) ^ (-lam))
      (fun x ↦ lam * τ * x ^ (-τ)) (-τ) := by
  rw [hasSecondOrderSlowVariation_def]
  refine ⟨by linarith, ?_, fun x hx ↦ by positivity, ?_, fun c hc ↦ ?_⟩
  · have hconst : Asymptotics.IsRegularlyVarying (fun _ : ℝ ↦ lam * τ) 0 :=
      (Asymptotics.isSlowlyVarying_const (by positivity)).isRegularlyVarying
    simpa using hconst.mul (Asymptotics.isRegularlyVarying_rpow (-τ))
  · simpa using (tendsto_rpow_neg_atTop hτ).const_mul (lam * τ)
  · have hc0 : 0 < c := by linarith
    have h1_u : Tendsto (fun x : ℝ ↦ x ^ (-τ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_rpow_neg_atTop hτ) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact Real.rpow_pos_of_pos hx (-τ)
    have h2_u : Tendsto (fun x : ℝ ↦ c ^ (-τ) * x ^ (-τ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_rpow_neg_atTop hτ).const_mul (c ^ (-τ))) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_pos (Real.rpow_pos_of_pos hc0 (-τ)) (Real.rpow_pos_of_pos hx (-τ))
    have hl1 : Tendsto (fun x : ℝ ↦ Real.log (1 + x ^ (-τ)) / x ^ (-τ)) atTop (𝓝 1) :=
      tendsto_log_one_add_div_id_pos.comp h1_u
    have hl2 :
        Tendsto (fun x : ℝ ↦ Real.log (1 + c ^ (-τ) * x ^ (-τ)) / (c ^ (-τ) * x ^ (-τ)))
          atTop (𝓝 1) :=
      tendsto_log_one_add_div_id_pos.comp h2_u
    have hcomb :
        Tendsto (fun x : ℝ ↦
          (-1 / τ) *
            (c ^ (-τ) * (Real.log (1 + c ^ (-τ) * x ^ (-τ)) / (c ^ (-τ) * x ^ (-τ))) -
              Real.log (1 + x ^ (-τ)) / x ^ (-τ)) -
          boxCoxKernel (-τ) c) atTop (𝓝 0) := by
      have hlim := ((hl2.const_mul (c ^ (-τ))).sub hl1).const_mul (-1 / τ)
      have hsub := hlim.sub (tendsto_const_nhds (x := boxCoxKernel (-τ) c))
      have hval : (-1 / τ) * (c ^ (-τ) * 1 - 1) - boxCoxKernel (-τ) c = 0 := by
        rw [boxCoxKernel_def]
        have hτ0 : τ ≠ 0 := hτ.ne'
        field_simp
        ring
      rwa [hval] at hsub
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hcx : 0 < c * x := mul_pos hc0 hx
    have hpow_mul : (c * x) ^ (-τ) = c ^ (-τ) * x ^ (-τ) := Real.mul_rpow hc0.le hx.le
    have hpos1 : 0 < 1 + x ^ (-τ) := by positivity
    have hpos2 : 0 < 1 + (c * x) ^ (-τ) := by positivity
    rw [Real.log_div (Real.rpow_pos_of_pos hpos2 (-lam)).ne'
        (Real.rpow_pos_of_pos hpos1 (-lam)).ne',
      Real.log_rpow hpos2, Real.log_rpow hpos1, hpow_mul]
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hτ0 : τ ≠ 0 := hτ.ne'
    have hcτ0 : c ^ (-τ) ≠ 0 := (Real.rpow_pos_of_pos hc0 (-τ)).ne'
    have hxτ0 : x ^ (-τ) ≠ 0 := (Real.rpow_pos_of_pos hx (-τ)).ne'
    field_simp
    ring

private theorem sum_succ_mul_sub_reverse (a : ℕ → ℝ) (n k : ℕ) (hk : k < n) :
    (∑ j : Fin k, ((j : ℝ) + 1) * (a (n - (j : ℕ) - 1) - a (n - (j : ℕ) - 2))) =
      (∑ j : Fin k, a (n - (j : ℕ) - 1)) - (k : ℝ) * a (n - k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    have hidx : n - m - 2 = n - (m + 1) - 1 := by omega
    rw [hidx]
    push_cast
    ring

/-- **Telescoping identity for the Hill estimator** (equations `(E5)` and `(E9)`): whenever the top
$k + 1$ order statistics of a sample $x : \mathrm{Fin}\,n \to \mathbb{R}$ ($k < n$) are strictly
positive, the mean of the weighted log-spacings equals the average log-excess over the $(k+1)$-th
top order statistic:
$$\gamma_k^H = \frac{1}{k} \sum_{j=0}^{k-1} Z_{j+1} =
\frac{1}{k} \sum_{j=0}^{k-1} \log\!\left(\frac{X_{n-j, n}}{X_{n-k, n}}\right).$$ -/
theorem hillEstimator_weightedLogSpacing_eq {n k : ℕ} (x : Fin n → ℝ) (hk : k < n)
    (hpos : ∀ i : Fin n, n - k - 1 ≤ (i : ℕ) → 0 < TauCeti.orderStatistic i x) :
    hillEstimator k (fun j : Fin k ↦ weightedLogSpacing x k j hk) =
      (k : ℝ)⁻¹ *
        ∑ j : Fin k,
          Real.log (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x /
            TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ x) := by
  rw [hillEstimator_def]
  congr 1
  let a : ℕ → ℝ := fun m ↦
    if hm : m < n then Real.log (TauCeti.orderStatistic ⟨m, hm⟩ x) else 0
  have hlhs :
      (∑ j : Fin k, weightedLogSpacing x k j hk) =
        ∑ j : Fin k, ((j : ℝ) + 1) * (a (n - (j : ℕ) - 1) - a (n - (j : ℕ) - 2)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedLogSpacing_def]
    have h1 : 0 < TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x :=
      hpos ⟨n - (j : ℕ) - 1, by omega⟩ (by dsimp; omega)
    have h2 : 0 < TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩ x :=
      hpos ⟨n - (j : ℕ) - 2, by omega⟩ (by dsimp; omega)
    rw [Real.log_div h1.ne' h2.ne']
    simp only [a, show n - (j : ℕ) - 1 < n by omega, show n - (j : ℕ) - 2 < n by omega,
      dite_eq_left]
  have hrhs :
      (∑ j : Fin k,
          Real.log (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x /
            TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ x)) =
        (∑ j : Fin k, a (n - (j : ℕ) - 1)) - (k : ℝ) * a (n - k - 1) := by
    have hterm :
        (∑ j : Fin k,
            Real.log (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x /
              TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ x)) =
          ∑ j : Fin k, (a (n - (j : ℕ) - 1) - a (n - k - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : 0 < TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ x :=
        hpos ⟨n - (j : ℕ) - 1, by omega⟩ (by dsimp; omega)
      have h2 : 0 < TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ x :=
        hpos ⟨n - k - 1, by omega⟩ (by dsimp; omega)
      rw [Real.log_div h1.ne' h2.ne']
      simp only [a, show n - (j : ℕ) - 1 < n by omega, show n - k - 1 < n by omega, dite_eq_left]
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hlhs, hrhs, sum_succ_mul_sub_reverse a n k hk]

end Papers.arxiv_2110_08570
