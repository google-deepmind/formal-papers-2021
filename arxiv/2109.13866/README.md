# Asynchronous Zeroth-Order Distributed Optimization with Residual Feedback (`arXiv:2109.13866v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies found during the formalization of `arXiv:2109.13866v1` (*Asynchronous Zeroth-Order Distributed Optimization with Residual Feedback*, `root.tex`) under the paper's standing assumptions, together with exact Lean 4 counterexamples and amended theorems proved under standard Lean axioms.

### 1. Finite-Horizon Damping Factor in Appendix Lemma 6 and Section 3 Lemma 5

- **Source locations (`arXiv:2109.13866v1`, `root.tex`)**:
  - Appendix Lemma 6 (`root.tex`, lines 810–821)
  - Section 3 Lemma 5 (`root.tex`, lines 590–614)
- **Note**:
  Given nonnegative numbers $V_0, \dots, V_{T-1}$ satisfying
  $$V_k \le \gamma \left(V_{k-1} + \beta V_{k-2} + \dots + \beta^{k-1} V_0\right) + M \qquad (1 \le k \le T - 1)$$
  with $\gamma, \beta \ge 0$ and $0 < \gamma + \beta < 1$, the first part of Appendix Lemma 6 holds verbatim for $1 \le k \le T - 1$:
  $$V_k \le \gamma(\gamma + \beta)^{k-1} V_0 + \frac{1 - \beta - \gamma(\gamma + \beta)^{k-1}}{1 - (\gamma + \beta)} M.$$
  Summing this bound over $k = 0, \dots, T - 1$ introduces the finite geometric sum $\sum_{k=1}^{T-1} (\gamma + \beta)^{k-1} = \frac{1 - (\gamma + \beta)^{T-1}}{1 - (\gamma + \beta)}$, yielding the exact finite-horizon upper bound
  $$\sum_{k=0}^{T-1} V_k \le \frac{1 - \beta - \gamma(\gamma + \beta)^{T-1}}{1 - (\gamma + \beta)} V_0 + (T - 1)\frac{1 - \beta}{1 - (\gamma + \beta)} M - \frac{\gamma\bigl(1 - (\gamma + \beta)^{T-1}\bigr)}{\bigl(1 - (\gamma + \beta)\bigr)^2} M.$$
  In the printed second display of Appendix Lemma 6 (`root.tex` lines 817–818) and its application in Section 3 Lemma 5 (`root.tex` lines 609–610), the finite-horizon damping factor $1 - (\gamma + \beta)^{T-1}$ is dropped (implicitly passing to the $T \to \infty$ limit) in the subtracted $M$-term, giving $-\frac{\gamma}{(1 - (\gamma + \beta))^2} M$ (along with dropping $-\gamma(\gamma + \beta)^{T-1}$ in the $V_0$ coefficient). Because the subtracted quantity becomes strictly larger whenever $M > 0$ and $0 < \gamma + \beta < 1$, the printed bound can become strictly negative for small $T$ even when $V_k \ge 0$.
- **Lean 4 counterexamples**:
  - [`lemma_6_counterexample`](Papers/arxiv_2109_13866/Errata.lean#L131-L141): proves the negation of the printed finite-horizon inequality for nonnegative sequences $V$ satisfying the exact recurrence (instantiated at $T = 2$, $V_0 = 0$, $V_1 = 1$, $\gamma = 1/2$, $\beta = 0$, $M = 1$, where the left-hand side equals $1$ and the printed upper bound evaluates to $0$).
  - [`lemma_5_counterexample`](Papers/arxiv_2109_13866/Errata.lean#L312-L389) and [`not_forall_lemma_5_unrepaired`](Papers/arxiv_2109_13866/Errata.lean#L394-L422): construct an explicit instance of Algorithm 1 on `UniformBlockEuclidean 10 1` ($N = 10$ agents, local dimension $d = 1$, horizon $T = 2$, uniform selection probability $p_i = 1/10$, $\mu = 1$, $\alpha = 1/8$, and the non-constant $1$-Lipschitz $1$-smooth objective $f(x) = \frac{1}{1000}\cos\langle e_{0,0}, x\rangle$ bounded below by $-1$) satisfying all standing hypotheses where $\sum_{k=0}^{T-1} \mathbb{E}[\|G_{\tilde{\mu}}(x_k)\|^2] \in [0, 1]$ while the printed right-hand side is strictly negative.
- **Amended formal statements**:
  - [`lemma_6_recursive_repaired`](Papers/arxiv_2109_13866/Errata.lean#L103-L112) and [`lemma_6_recursive_nonneg`](Papers/arxiv_2109_13866/Errata.lean#L118-L126) in [`Errata.lean`](Papers/arxiv_2109_13866/Errata.lean).
  - [`lemma_5_recursive_G`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean#L100-L144) and [`lemma_5_recursive_G_nonneg`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean#L150-L187) in [`ConvergenceAnalysis.lean`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean).
  - Dropping the nonnegative damped subtraction recovers $(1 - \beta)/(1 - (\gamma + \beta)) \cdot V_0 + (T - 1)(1 - \beta)/(1 - (\gamma + \beta)) M$, which suffices directly for Theorem 1's $O(d^3 T^{-1/3})$ convergence bound.

### 2. Formalization Notes on the Proof of Theorem 1

- **Source location (`arXiv:2109.13866v1`, `root.tex`, lines 663 and 707–745)**:
  In the proof of Section 3 Theorem 1 (`root.tex`, lines 619–749), equations (29), (32), and (33) sum $\mathbb{E}[f_{\mu_{i_k}}(x_k)] - \mathbb{E}[f_{\mu_{i_k}}(x_{k+1})]$ over $k = 0, \dots, T - 1$ as a telescoping difference $\mathbb{E}[f_{\tilde{\mu}}(x_0)] - \mathbb{E}[f_{\tilde{\mu}}(x_T)]$, although $i_k$ and $i_{k+1}$ are independent random agent draws so $f_{\mu_{i_k}}(x_{k+1})$ and $f_{\mu_{i_{k+1}}}(x_{k+1})$ need not coincide unless the smoothed surrogates are bounded back to $f(x_k) - f(x_{k+1})$ at each step (which shifts the constants by an $O(\mu^2 L_1 \bar{n})$ term that is already absorbed into $O(\bar{n}^3 T^{-1/3})$). Moreover, for the Theorem 1 statement's parameter choice $\alpha = \sqrt{p_{\min}}/T^{2/3}$ and $\mu = 2 L_0 \sqrt{\bar{n}}/T^{1/6}$ (`root.tex` line 620), the proof uses Lemma 2's $(\bar{n} + 3)^{3/2}$ gradient-error bound with a differently scaled schedule (`root.tex` line 736), whereas the theorem statement's schedule satisfies the exact $\gamma \le p_{\min}/2$ condition directly and pairs cleanly with the $O(\mu L_1 \sqrt{\bar{n}})$ smoothed-gradient approximation bound.
- **Formalized proof in [`ConvergenceAnalysis.lean`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean)**:
  Because Theorem 1 itself holds as stated for both schedules, [`ConvergenceAnalysis.lean`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean) proves the non-asymptotic telescoping step directly on the original objective $f(x_k)$ via $L_1$-smoothness of $f$ and the unbiasedness inner-product identity [`lemma_3_inner_grad_eq`](Papers/arxiv_2109_13866/EstimatorUnbiasedness.lean), establishing [`theorem_1`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean) and [`theorem_1_uniform_dim`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean) for the theorem-statement schedule and [`theorem_1_proof_schedule`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean) for the balanced proof schedule under standard Lean axioms.

### 3. Initial Stored-Query Convention and Non-Degeneracy Guards

- **Initial stored queries (`ProblemSetup.lean`, `SimulationModel.lean`)**:
  Algorithm 1 (`root.tex`, lines 281–295) leaves each agent's stored previous query unspecified before that agent's first activation. The formalization initializes `asyncPrevQuery 0 = fun _ ↦ x₀` (and `twoPointAsyncPrevIterate 0 = fun _ ↦ x₀` for the Section 4 two-point comparison), matching the `k = 0` initialization used in the `A_k^i` case analysis of Lemma 4 (`root.tex`, line 379).
- **Non-degeneracy side conditions (`LocalSmoothing.lean`, `EstimatorUnbiasedness.lean`, `SecondMomentBound.lean`, `ConvergenceAnalysis.lean`)**:
  Statements involving `1 / μ_i`, `T^{-1/3}`, `1 / p_{\min}`, or the Theorem 1 parameter schedule `μ = 2 L_0 √d / T^{1/6}` explicitly include the non-degeneracy guards `μ ≠ 0` (or `0 ≤ μ` in gradient-error bounds), `1 ≤ d`, `1 ≤ T`, `0 < pMin p`, and `0 < L₀` so that no statement relies on division by zero or zero-dimension/zero-horizon totalizations.

## Source & Attribution

- **Title**: *Asynchronous Zeroth-Order Distributed Optimization with Residual Feedback*
- **Author(s)**: Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, Michael M. Zavlanos
- **Copyright**: Copyright © 2021 Yi Shen, Yan Zhang, Scott Nivison, Zachary I. Bell, Michael M. Zavlanos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.13866 (`arXiv:2109.13866v1`, submitted 2021-09-28); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled LaTeX of `arXiv:2109.13866v1` (`root.tex`) in Lean 4 inside `namespace Papers.arxiv_2109_13866`. All mathematical assumptions, smoothing and regularity theorems, estimator unbiasedness and second-moment bounds, finite-horizon recurrence bounds and counterexamples, non-asymptotic $O(d^3 T^{-1/3})$ convergence guarantees for Algorithm 1, and the Section 4 distributed logistic-regression benchmark and two-point estimator comparison are formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two finite-horizon summation discrepancies in Section 3 Lemma 5 (`root.tex`, lines 590–614) and Appendix Lemma 6 (`root.tex`, lines 810–821) are formally documented with explicit counterexamples and exact finite-horizon repairs in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2109_13866/Errata.lean). Section 4's empirical convergence curves (`Fig. 1`) are out of scope as floating-point experiment plots; the mathematical logistic-regression objective, exact Lipschitz/smoothness proof, asynchronous two-point trajectory, and benchmark parameters are formalized in [`SimulationModel.lean`](Papers/arxiv_2109_13866/SimulationModel.lean).

## Paper Section Mapping

| Paper Section / Result | Source Location (`root.tex`) | Formalization Module & Main Declarations |
|:--- |:--- |:--- |
| Section 2: Block decision space & projections | Section 2 (`root.tex`, lines 135–174) | [`ProblemSetup.lean`](Papers/arxiv_2109_13866/ProblemSetup.lean): `BlockEuclidean`, `UniformBlockEuclidean`, `blockEmbed`, `blockGradProj` |
| Section 2 Assumption 1 & smoothness equivalence | Assumption 1, Eq. (6) (`root.tex`, lines 143–159) | [`ProblemSetup.lean`](Papers/arxiv_2109_13866/ProblemSetup.lean): `IsSmoothLipschitzBoundedBelow`, `abs_sub_sub_inner_le_of_assumption`, `hasLipschitzGrad_iff_abs_sub_sub_inner_le` |
| Section 2 Definition 1 & Algorithm 1 | Definition 1, Eq. (10), Eq. (11), Algorithm 1 (`root.tex`, lines 200–295) | [`ProblemSetup.lean`](Papers/arxiv_2109_13866/ProblemSetup.lean): `AsyncSampleSpace`, `asyncMeasure`, `selectedAgent`, `samplePerturb`, `asyncState`, `asyncIterate`, `asyncPrevQuery`, `asyncGradEst`, `memLp_two_asyncIterate_and_prevQuery` |
| Section 2: Local Gaussian smoothing & regularity | Eq. (7), Lemma 1 (`root.tex`, lines 163–172) | [`LocalSmoothing.lean`](Papers/arxiv_2109_13866/LocalSmoothing.lean): `localSmooth`, `localSmoothGrad`, `lemma_1_lipschitz`, `lemma_1_hasLipschitzGrad`, `lemma_1_localSmooth_regularity` |
| Section 2 Lemma 2: Approximation errors | Lemma 2, Eq. (8), Eq. (9) (`root.tex`, lines 175–185) | [`LocalSmoothing.lean`](Papers/arxiv_2109_13866/LocalSmoothing.lean): `lemma_2_function_error`, `lemma_2_gradient_error`, `lemma_2_gradient_error_sqrt` |
| Section 3 Lemma 3: Unbiasedness | Lemma 3 (`root.tex`, lines 245–249) | [`EstimatorUnbiasedness.lean`](Papers/arxiv_2109_13866/EstimatorUnbiasedness.lean): `lemma_3_condExp_unbiased_gradient`, `lemma_3_unbiased_gradient`, `lemma_3_inner_grad_eq`, `lemma_3_inner_localSmoothGrad_eq` |
| Section 3 Lemma 4: Second-moment recurrence | Lemma 4, Eq. (12) (`root.tex`, lines 313–325) | [`SecondMomentBound.lean`](Papers/arxiv_2109_13866/SecondMomentBound.lean): `pMin`, `expectedSqNormGradEst`, `expectedSqNormGradEst_zero_le`, `lemma_4_second_moments_agent`, `lemma_4_second_moments` |
| Section 3 Lemma 5: Cumulative second moments | Lemma 5 (`root.tex`, lines 590–614) | [`ConvergenceAnalysis.lean`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean): `lemma_5_recursive_G`, `lemma_5_recursive_G_nonneg` |
| Section 3 Theorem 1: Convergence rate | Theorem 1 (`root.tex`, lines 619–621) | [`ConvergenceAnalysis.lean`](Papers/arxiv_2109_13866/ConvergenceAnalysis.lean): `uniformFinPMF`, `asyncUniformMeasure`, `uniformIterate`, `theorem_1_general_bound`, `theorem_1_schedule_bound`, `theorem_1`, `theorem_1_uniform_dim`, `theorem_1_proof_schedule` |
| Section 4: Logistic feature learning & two-point comparison | Section 4, Eq. (35), Eq. (36), Eq. (37) (`root.tex`, lines 753–794) | [`SimulationModel.lean`](Papers/arxiv_2109_13866/SimulationModel.lean): `logisticLinkProb`, `distributedFeatureLoss`, `distributedFeatureLossGrad`, `isSmoothLipschitzBoundedBelow_distributedFeatureLoss`, `twoPointAsyncState`, `twoPointAsyncIterate`, `twoPointAsyncGradEst`, `integral_twoPointAsyncGradEst_eq`, `section4UniformPMF`, `section4_benchmark_witness` |
| Appendix Lemma 6 & finite-horizon counterexamples | Lemma 6 (`root.tex`, lines 810–821) | [`Errata.lean`](Papers/arxiv_2109_13866/Errata.lean): `lemma_6_recursive_apply_le`, `lemma_6_recursive_repaired`, `lemma_6_recursive_nonneg`, `lemma_6_counterexample`, `lemma_5_counterexample`, `not_forall_lemma_5_unrepaired` |

## Upstream Reusable Components

Reusable Gaussian smoothing, Steinian moment identities, softplus regularity, and convolutional recurrence results sit in upstream libraries:

- `PaperLib.Optimization.FirstOrder.Smoothness`: `TauCeti.HasLipschitzGrad`, quadratic smoothness characterizations, and half-squared-norm smoothness.
- `PaperLib.Analysis.Matrix.DissipativeExponential`: canonical `Real.softplus` and derivative/Lipschitz properties (paired with Mathlib's `Real.sigmoid`).
- `PaperLib.Probability.Moments.GaussianMoments`: standard Gaussian norm moments (`𝔼[‖u‖²] = d`, `𝔼[‖u‖⁴] ≤ (4 + d)²`) and Stein's identity.
- `PaperLib.Optimization.NonsmoothOptimization.SubspaceGaussianSmoothing`: subspace Gaussian smoothing `Optimization.subspaceGaussianSmooth`, `Optimization.subspaceGaussianSmoothGrad`, regularity preservation, Nesterov–Spokoiny approximation bounds, and residual-feedback integral unbiasedness.
- `PaperLib.Optimization.FirstOrder.ConvolutionalRecurrence`: pointwise contraction, exact finite-horizon sum bound, nonnegative sum bound, and counterexample for the undamped convolutional recurrence.
