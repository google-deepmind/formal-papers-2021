# Convergence and Stability of the Stochastic Proximal Point Algorithm with Momentum

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Junhyung Lyle Kim, Panos Toulis, and Anastasios Kyrillidis**,
*"Convergence and Stability of the Stochastic Proximal Point Algorithm with Momentum"*
(`arXiv:2111.06171v5`, submitted 2021-11-11, revised 2023-06-26; L4DC 2022 camera-ready).

## Formalization Notes

During formalization of Kim, Toulis, and Kyrillidis, *"Convergence and Stability of the Stochastic Proximal Point Algorithm with Momentum"* (`arXiv:2111.06171v5`, compiled sources `sppam-l4dc2022-final.tex` and `supplement.tex`), five discrepancies and one omitted stability hypothesis were identified between compiled statements in the preprint and the underlying mathematical identities under the paper's standing assumptions. Each discrepancy is accompanied below by a compiling Lean counterexample on genuine carriers and a sharp amended theorem in `namespace Papers.arxiv_2111_06171`.

---

### 1. Complex-Conjugate Stability Condition in Proposition 4

- **Source location**: `sppam-l4dc2022-final.tex`, Section 3, Proposition 4 (lines 338–349); `supplement.tex`, Section A, Proof of Proposition 4 (lines 207–215).
- **Note**: For a positive definite quadratic objective $f(x) = \frac{1}{2} x^\top A x - b^\top x$ with eigenvalues $\lambda_i > 0$, when the eigenmode discriminant
  $$\delta_i = \left(\frac{\beta + 1}{1 + \eta\lambda_i}\right)^2 - \frac{4\beta}{1 + \eta\lambda_i}$$
  satisfies $\delta_i \le 0$, the complex-conjugate eigenvalues of the PPAM transition matrix $R$ have squared modulus $\frac{\beta}{1 + \eta\lambda_i}$. The proof rewrites $\sqrt{\frac{\beta}{1 + \eta\lambda_i}} < 1$ as $\eta > \frac{\beta - 1}{\lambda_i}$ by multiplying through by $1 + \eta\lambda_i$. This algebraic step tacitly assumes $1 + \eta\lambda_i > 0$, which fails when $\beta < 0$ and $\eta < -\frac{1}{\lambda_i}$ (a negative $(\eta, \beta)$ regime explicitly discussed in the paragraph following Proposition 4).
- **Counterexamples**: On the $1 \times 1$ positive definite matrix $A = I_1$ ($\lambda_0 = 1 > 0$) with $b = 0$:
  1. **Failure of sufficiency** (`prop_ppam_unrepaired_not_sufficient` in `QuadraticModel.lean`): At $\beta = -1/2$ and $\eta = -11/8$, we have $1 + \eta\lambda_0 = -3/8 \neq 0$, $\delta_0 = -32/9 \le 0$, and $\eta = -11/8 > -3/2 = (\beta - 1)/\lambda_0$, yet $\frac{\beta}{1 + \eta\lambda_0} = \frac{4}{3} > 1$ and the PPAM trajectory initialized at $x_0 = [1], x_{-1} = [0]$ diverges ($Q_t = (4/3)^t \to \infty$).
  2. **Failure of necessity** (`prop_ppam_unrepaired_not_necessary` in `QuadraticModel.lean`): At $\beta = -1/2$ and $\eta = -2$, we have $1 + \eta\lambda_0 = -1 \neq 0$ and $\delta_0 = -7/4 \le 0$, and PPAM converges to $0$ from every initialization $(x_0, x_{-1})$ because $\frac{\beta}{1 + \eta\lambda_0} = \frac{1}{2} < 1$, yet $\eta = -2 \not> -3/2 = (\beta - 1)/\lambda_0$.
- **Formalization**: Replace $\eta > \frac{\beta - 1}{\lambda_i}$ in the $\delta_i \le 0$ branch with $\frac{\beta}{1 + \eta\lambda_i} < 1$ (`tendsto_ppamIter_iff`), which recovers $\eta > \frac{\beta - 1}{\lambda_i}$ whenever $1 + \eta\lambda_i > 0$ (`tendsto_ppamIter_iff_of_one_add_pos`).

---

### 2. Denominator in the Acceleration Condition (Corollary 7)

- **Source location**: `sppam-l4dc2022-final.tex`, Section 4, Corollary 7 (lines 451–460); compare `supplement.tex`, Section B, Proof of Corollary 7 (lines 421–438).
- **Note**: Comparing the SPPAM contraction factor $\sigma_1$ against the SPPA contraction factor $\frac{1}{1 + 2\eta\mu}$ requires
  $$\left(\frac{1}{1 + 2\eta\mu}\right)^2 - \frac{4}{(1 + \eta\mu)^2(1 + 2\eta\mu)} > \frac{4\beta^2}{(1 + \eta\mu)^2(4 - (1 + \beta)^2)},$$
  which multiplies by $(1 + \eta\mu)^2$ to yield
  $$\frac{4\beta^2}{4 - (1 + \beta)^2} < \frac{\eta^2\mu^2 - 6\eta\mu - 3}{(1 + 2\eta\mu)^2},$$
  as derived in `supplement.tex` (line 435). In `sppam-l4dc2022-final.tex` (line 457), the denominator on the right-hand side is printed as $(1 + \eta\mu)^2$ instead of $(1 + 2\eta\mu)^2$. Because $0 < 1 + \eta\mu < 1 + 2\eta\mu$ for $\eta, \mu > 0$, the main-text inequality is strictly weaker than the true condition whenever $\eta^2\mu^2 - 6\eta\mu - 3 > 0$.
- **Counterexample** (`cor_acc_condition_unrepaired_counterexample` in `ProximalPoint.lean`): At $\mu = 1$, $\eta = 7$, and $\beta = 1/8$ (which also satisfies $\tau < 1/2$ and $\theta < 1$), the main-text inequality evaluates to $\frac{4}{175} < \frac{1}{16}$ (true), whereas $\sigma_1 > \frac{1}{15} = \frac{1}{1 + 2\eta\mu}$.
- **Formalization**: Replace $(1 + \eta\mu)^2$ with $(1 + 2\eta\mu)^2$; `sppamMaxEigenvalue_lt_sppaRate_iff` proves the exact equivalence
  $$\sigma_1 < \frac{1}{1 + 2\eta\mu} \iff \frac{4\beta^2}{4 - (1 + \beta)^2} < \frac{\eta^2\mu^2 - 6\eta\mu - 3}{(1 + 2\eta\mu)^2}$$
  for all $\mu > 0$, $\eta > 0$, and $\beta \in [0, 1)$.

---

### 3. Explicit Stability Hypothesis in Theorem 9

- **Source location**: `sppam-l4dc2022-final.tex`, Section 4, Theorem 9 (lines 515–532); compare `supplement.tex`, Section B, Proof of Theorem 9 (line 521).
- **Note**: The proof of Theorem 9 in `supplement.tex` unrolls the $2 \times 2$ recursion for $T \ge 1$ iterations and evaluates the geometric sum $\sum_{i=1}^{T-1} A^i = (I - A)^{-1}(I - A^T)$ under the Neumann-series stability assumption $|\sigma_{1,2}| < 1$ (explicitly noted at `supplement.tex`, line 521, and justified by Theorem 10). While omitted from the main-text statement of Theorem 9, this condition—equivalently $\theta < 1$, where $\theta = \frac{4}{(1 + \eta\mu)^2} + \frac{4\beta^2}{(1 + \eta\mu)^2(4 - (1 + \beta)^2)}$ (`sppamTheta_lt_one_iff_maxEigenvalue_lt_one`)—is required so that $1 - \theta > 0$ and the bound holds.
- **Formalization**: `sppamIter_lin_conv` and `sppamIter_lin_conv_const` (in `StochasticStability.lean`) make the hypotheses $\theta < 1$ (`sppamTheta η μ β < 1`) and $T \ge 1$ explicit, and `sppamIter_lin_conv_of_tau_lt_half` discharges $\theta < 1$ automatically under the condition $\tau < 1/2$ of Theorem 10.

---

### 4. Initial-Condition Discount Factor Equality (Theorem 10)

- **Source location**: `sppam-l4dc2022-final.tex`, Section 4, Theorem 10 (lines 536–547); compare `supplement.tex`, Section B, Proof of Theorem 10 (lines 713–731).
- **Note**: Under the hypothesis
  $$\tau = \sqrt{\frac{4}{(1 + \eta\mu)^4} + \frac{4\beta^2}{(1 + \eta\mu)^2(4 - (1 + \beta)^2)}} < \frac{1}{2},$$
  Theorem 10 in `sppam-l4dc2022-final.tex` states the exact equality
  $$\frac{2\sigma_1^T}{\sigma_1 - \sigma_2} = \tau^{-1} \cdot \left(\frac{2}{(1 + \eta\mu)^2} + \tau\right)^T = C^T, \quad \text{where } C \in (0, 1).$$
  Because $\frac{2}{(1 + \eta\mu)^2} > 0$, at $T = 1$ the middle expression equals $1 + \frac{2}{\tau(1 + \eta\mu)^2} > 1$ for every $\mu > 0$, $\eta > 0$, and $\beta \in [0, 1)$, so no $C \in (0, 1)$ can satisfy the equality at $T = 1$ (and for general $T$, $\tau^{-1}$ is a constant prefactor rather than a $T$-th power).
- **Counterexample** (`thm_init_discount_unrepaired_counterexample` in `ProximalPoint.lean`): Proves $1 < \tau^{-1}\left(\frac{2}{(1 + \eta\mu)^2} + \tau\right)^1$ for all $\mu, \eta > 0$ and $\beta \in [0, 1)$, and exhibits the concrete case $\mu = 1, \eta = 2, \beta = 0$ where $\tau = \frac{2}{9} < \frac{1}{2}$ holds while no $C \in (0, 1)$ satisfies the $T = 1$ equality.
- **Formalization**: Following `supplement.tex` (lines 723–726), set $C = 2\tau \in (0, 1)$; `init_discount_bound_of_tau_lt_half` and `sppamIter_lin_conv_of_tau_lt_half` prove the sharp geometric upper bounds
  $$\frac{2\sigma_1^T}{\sigma_1 - \sigma_2} \le 2 C^{T-1} \quad \text{and} \quad \frac{2\sigma_1^T}{\sigma_1 - \sigma_2} \le \tau^{-1} C^T$$
  for all $T \ge 1$.

---

### 5. Accelerated SGD Quadratic Stability Interval at $\beta = 0.9$ (Section 4, Eq. (17))

- **Source location**: `sppam-l4dc2022-final.tex`, Section 4, lines 567–596 (evaluating Eq. (17) at $\beta = 0.9$).
- **Note**: In comparing SPPAM against Nesterov's accelerated SGD for strongly convex quadratic objectives at $\beta = 9/10$:
  1. For the first case ($\eta\lambda \ge 1$), the condition $-\psi_{\beta,\eta,\lambda} + \sqrt{\Delta_\lambda} < 2$ is stated to translate to $1 \le \eta\lambda \le \frac{24}{19}$, whereas solving $\frac{19}{10}(\eta\lambda - 1) + \sqrt{\frac{361}{100}(\eta\lambda - 1)^2 + \frac{36}{10}(\eta\lambda - 1)} < 2$ yields $1 \le \eta\lambda < \frac{19}{14}$.
  2. For the third case ($\eta\lambda < \frac{1}{361}$), the condition $\psi_{\beta,\eta,\lambda} + \sqrt{\Delta_\lambda} < 2$ is stated to be lower bounded by $2$ for $\beta = 0.9$, leading to divergence, and the combined convergence interval is stated as $\frac{1}{361} \le \eta\lambda \le \frac{24}{19}$. In fact, for $0 < \eta\lambda < \frac{1}{361}$, writing $s = 1 - \eta\lambda \in \left(\frac{360}{361}, 1\right)$ gives $\left(2 - \frac{19}{10}s\right)^2 - \Delta_\lambda = 4\eta\lambda > 0$, so $\psi_{\beta,\eta,\lambda} + \sqrt{\Delta_\lambda} < 2$ and $\rho_\lambda(\eta, 9/10) < 1$ on the entire open interval $\left(0, \frac{1}{361}\right)$ (reaching $2$ only at $\eta\lambda = 0$).
- **Counterexamples** (`sgdmQuadraticSpectralRadius_unrepaired_counterexamples` in `StochasticStability.lean`): Verifies $\rho_\lambda(\eta, 9/10) < 1$ both at $\eta\lambda = \frac{1}{722} \in \left(0, \frac{1}{361}\right)$ and at $\eta\lambda = \frac{13}{10} \in \left(\frac{24}{19}, \frac{19}{14}\right)$.
- **Formalization**: `sgdmQuadraticSpectralRadius_lt_one_of_pos_lt`, `sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico`, `sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right`, and `sgdmQuadraticSpectralRadius_ge_one_of_le` establish that for $\beta = 9/10$ and $\eta\lambda > 0$, $\rho_\lambda(\eta, 9/10) < 1$ holds if and only if $0 < \eta\lambda < \frac{19}{14}$. The qualitative stability comparison against SPPAM (which satisfies $\tau < 1/2$ on the unbounded ray $\eta\mu \ge 4.81$, proved in `sppamTau_lt_half_of_beta_nine_tenths_sharp`) remains valid.

---

### 6. Scalar Root Bracketing Interval in Algorithm 1

- **Source location**: `sppam-l4dc2022-final.tex`, Section 5, Algorithm 1 (lines 615–632).
- **Note**: For a generalized linear model sample $(a_{i_t}, b_{i_t})$ with mean function $h$, Supplement Section C shows that the implicit SPPAM update $x_t = x_{t-1} + \eta (b_{i_t} - h(\langle a_{i_t}, x_t \rangle)) a_{i_t} + \beta (x_{t-1} - x_{t-2})$ reduces to $x_t = x_{t-1} + \xi_t a_{i_t} + \beta (x_{t-1} - x_{t-2})$ where $\xi_t \in \mathbb{R}$ solves
  $$\xi_t = \eta \left(b_{i_t} - h\left(\xi_t \|a_{i_t}\|_2^2 + (1 + \beta)\langle a_{i_t}, x_{t-1} \rangle - \beta \langle a_{i_t}, x_{t-2} \rangle\right)\right).$$
  Algorithm 1 in the main text defines the residual $r_t = \eta (b_{i_t} - h(\langle a_{i_t}, x_{t-1} \rangle))$ (without the momentum shift) and requires $\xi_t \in B_t$, where $B_t$ is the unordered interval between $0$ and $r_t$. When $\beta \neq 0$, the unique root $\xi_t$ need not belong to $B_t$.
- **Counterexample** (`alg_sppamGlm_interval_counterexample` in `GlmAlgorithm.lean`): For linear regression ($h = \mathrm{id}$) in dimension $p = 1$ with $a = [1]$, $b = 0$, $\eta = 1$, $\beta = 9/10$, $x_{t-1} = [0]$, and $x_{t-2} = [-1]$, we have $r_t = 0$ (so $B_t = \{0\}$), whereas the unique solution is $\xi_t = -9/20 \notin \{0\}$.
- **Formalization**: Define the momentum-shifted residual
  $$\tilde{r}_t = \eta \left(b_{i_t} - h\left((1 + \beta)\langle a_{i_t}, x_{t-1} \rangle - \beta \langle a_{i_t}, x_{t-2} \rangle\right)\right).$$
  For any monotone mean function $h$ and $\eta \ge 0$, `sppamGlmScalarEq_mem_uIcc_shifted` proves that every solution $\xi_t$ lies in `Set.uIcc 0 r̃_t`, reducing to `Set.uIcc 0 r_t` when $\beta = 0$ (`sppamGlmScalarEq_mem_uIcc_of_beta_zero`).

## Source & Attribution

- **Title**: *Convergence and Stability of the Stochastic Proximal Point Algorithm with Momentum*
- **Author(s)**: Junhyung Lyle Kim, Panos Toulis, Anastasios Kyrillidis
- **Copyright**: Copyright © 2021 Junhyung Lyle Kim, Panos Toulis, Anastasios Kyrillidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.06171 (`arXiv:2111.06171v5`, submitted 2021-11-11, revised 2023-06-26); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, standing assumption, lemma, proposition, theorem, corollary, and algorithmic reduction in the compiled TeX manuscript (`sppam-l4dc2022-final.tex`, Sections 1–5, and `supplement.tex`, Sections A–C) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or open-conjecture assumptions. All declarations live inside `namespace Papers.arxiv_2111_06171` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ ι`, `Matrix`, `StrongConvexOn`, `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, `TauCeti.proximalMap`, `MeasureTheory.Filtration`, `MeasureTheory.condExp`, `Measure.infinitePi`, and `Set.uIcc`).

Five statement and formula discrepancies—together with compiling counterexamples on genuine carriers satisfying all standing assumptions of the paper and sharp amended theorems—plus one omitted stability hypothesis in Theorem 9 identified in `arXiv:2111.06171v5` during formalization are documented in `## Formalization Notes`. Empirical runtime plots in Figures 1–2 are numerical illustrations of the analytical regions and generalized linear model reductions proved here.

## Module Architecture

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [QuadraticModel.lean](Papers/arxiv_2111_06171/QuadraticModel.lean) | Section 3, Propositions 1–4, Supplement Section A | `quadObjective`, `strongConvexOn_quadObjective`, `isMinOn_quadObjective_iff_eq`, `gdIter`, `ppaIter`, `gdmIter`, `ppamIter`, `ppamClassicalPair_eq_ppamPair`, `tendsto_gdIter_iff`, `tendsto_ppaIter_iff`, `tendsto_ppaIter_of_pos`, `tendsto_gdmIter_iff`, `tendsto_ppamIter_iff`, `tendsto_ppamIter_iff_of_one_add_pos`, `prop_ppam_unrepaired_not_sufficient`, `prop_ppam_unrepaired_not_necessary` |
| [ProximalPoint.lean](Papers/arxiv_2111_06171/ProximalPoint.lean) | Section 2 variational display, Section 4 (Lemma 6, Corollary 7, Theorem 10), Supplement Lemma 13 | `existsUnique_minimizer_of_strongConvexOn`, `sq_mul_norm_sub_sq_le_norm_gradient_sq`, `isPolyakLojasiewicz_of_strongConvexOn`, `proxPoint`, `proxPoint_eq_tauCeti_proximalMap`, `sppamDetStep_isMinOn_variational`, `norm_proxPoint_sub_le`, `norm_ppamDetStep_sub_sq_le`, `sppamMatrix_spectralRadius_eq`, `sppamMaxEigenvalue_lt_sppaRate_iff`, `cor_acc_condition_unrepaired_counterexample`, `init_discount_bound_of_tau_lt_half`, `thm_init_discount_unrepaired_counterexample` |
| [StochasticStability.lean](Papers/arxiv_2111_06171/StochasticStability.lean) | Section 4 (Theorems 5, 9, and 10; ASGD stability comparison in Eq. (17)), Supplement Section B | `sppamPair`, `sppamIter`, `sppamIter_onestep_bound`, `sppamTheta_lt_one_iff_maxEigenvalue_lt_one`, `sppamIter_lin_conv`, `sppamIter_lin_conv_const`, `sppamIter_lin_conv_of_tau_lt_half`, `sppamTau_lt_half_of_le`, `sgdmQuadraticSpectralRadius_lt_one_of_pos_lt`, `sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico`, `sgdmQuadraticSpectralRadius_lt_one_of_mem_Ico_right`, `sgdmQuadraticSpectralRadius_ge_one_of_le`, `sgdmQuadraticSpectralRadius_unrepaired_counterexamples`, `sppamTau_lt_half_of_beta_nine_tenths_sharp`, `benchmark_sppam_stochastic_quadratic` |
| [GlmAlgorithm.lean](Papers/arxiv_2111_06171/GlmAlgorithm.lean) | Section 5 (Algorithm 1), Supplement Section C | `sppamGlmImplicitStep`, `sppamGlmScalarEq`, `sppamGlmVectorUpdate`, `sppamGlm_vector_iff_scalar`, `existsUnique_sppamGlmScalarEq`, `existsUnique_sppamGlmImplicitStep`, `sppamGlmScalarEq_mem_uIcc_shifted`, `sppamGlmScalarEq_mem_uIcc_of_beta_zero`, `sppamGlmScalarEq_id_iff`, `existsUnique_sppamGlmScalarEq_id`, `existsUnique_sppamGlmScalarEq_exp`, `strongConvexOn_glmLinearErmLoss`, `not_hasLipschitzGrad_glmPoissonLoss`, `alg_sppamGlm_interval_counterexample` |
