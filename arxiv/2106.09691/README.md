# Interactive Change Point Detection Using Optimisation Approach and Bayesian Statistics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework for offline change point detection in Rebecca Gedda, Larisa Beilina, and Ruomu Tan, *"Interactive Change Point Detection using optimisation approach and Bayesian statistics applied to real world applications"* (`arXiv:2106.09691v1`, submitted `2021-06-17`). All declarations live inside `namespace Papers.arxiv_2106_09691.ChangePoint` and are verified under standard Lean axioms only.

## Formalization Notes

The notes below record five display-formula discrepancies observed in Section 2 of `arXiv:2106.09691v1` (submitted `2021-06-17`) by Rebecca Gedda, Larisa Beilina, and Ruomu Tan, together with compiling Lean counterexamples and amended formulations.

---

### 1. Initial Segment Omitted in the Optimisation Objective Sum (Equations (2.3)–(2.4))

- **Source location**: Section 2.2, Equations (2.3)–(2.4) (`2_Background_v3.tex:89–98`, `arXiv:2106.09691v1`, submitted `2021-06-17`).
- **Source expression vs. intended expression**: With boundary points $\tau_0 = 0 < \tau_1 < \dots < \tau_K < \tau_{K+1} = T$ defining $K + 1$ non-overlapping segments $S_1, \dots, S_{K+1}$ (Section 2.1, `2_Background_v3.tex:22–26`), Equations (2.3) and (2.4) write the segment-cost sum as
  $$\sum_{j = 1}^{K} c(y_{\tau_j : \tau_{j+1}}),$$
  which sums only $K$ segments ($S_2, \dots, S_{K+1}$) and omits the initial segment $S_1 = [\tau_0, \tau_1]$. In particular, for the zero-change-point segmentation $\mathcal{T} = \emptyset$ ($K = 0$), the literal sum is empty (`0`) regardless of the signal cost $c(y_{0:T})$.
- **Lean counterexample**: `Papers.arxiv_2106_09691.ChangePoint.erratum_opt_problem_missing_first_segment` in [`Optimisation.lean`](Papers/arxiv_2106_09691/Optimisation.lean) evaluates both the literal `sourceSumCost` and the full `K + 1`-segment `segCost` on the length cost `c a b = b - a` and `Segmentation.empty 4`, yielding `sourceSumCost c (Segmentation.empty 4) = 0 ≠ 4 = segCost c (Segmentation.empty 4)`.
- **Amended formalization**: `Papers.arxiv_2106_09691.ChangePoint.segCost` sums over all `K + 1` consecutive pairs `𝒯.segments` (`j = 0, ..., K`), yielding the Bellman optimal-partitioning recursion (`optVal_eq_min_split`) and exact PELT dynamic programming (`peltDP_eq_optVal`).

---

### 2. Missing Initial Prior Factor in $Q^{(k)}(1)$ (Equations (2.19) and (2.21))

- **Source location**: Section 2.3, Equations (2.18)–(2.19) and (2.21) (`2_Background_v3.tex:321–329,345–347`, `arXiv:2106.09691v1`, submitted `2021-06-17`).
- **Source expression vs. intended expression**: Equation (2.19) writes
  $$Q^{(k)}(1) = \sum_{s = 1}^{n - k} P(1, s)\, Q_1^{(k)}(s + 1),$$
  omitting the initial prior factor $\pi_k(s)$, while Equation (2.21) retains $\pi_k(\tau_1)$ in the numerator:
  $$\mathbf{Pr}(\tau_1 \mid y_{1:n}, k) = \frac{P(1, \tau_1)\, Q^{(k)}(\tau_1 + 1)\, \pi_k(\tau_1)}{Q^{(k)}(1)}.$$
  When evaluated with the paper's constant prior $\pi_k(\tau_1) = 1 / n$ and $k = 1$, the resulting single-change-point posterior weights sum to $1 / n \neq 1$ for every $n \ge 2$ and all positive segment likelihoods $P$. (In Equation (2.18), `2_Background_v3.tex:321–324`, the text also prints $P(t, s)$ with an unbound $t$ instead of $P(i, s)$ and reverses the conditioning notation to $\pi_k(\tau_j = i - 1 \mid \tau_{j+1} = s)$ instead of $\pi_k(\tau_{j+1} = s \mid \tau_j = i - 1)$; in Equation (2.21), $Q^{(k)}(\tau_1 + 1)$ corresponds to $Q_1^{(k)}(\tau_1 + 1)$.)
- **Lean counterexample**: `Papers.arxiv_2106_09691.ChangePoint.erratum_Q1_missing_prior_breaks_normalization` in [`Bayesian.lean`](Papers/arxiv_2106_09691/Bayesian.lean) proves that for every strictly positive likelihood table `P` and every `n ≥ 2`, summing the numerator of Equation (2.21) with $\pi_k(\tau_1) = 1 / n$ divided by the unweighted sum (2.19) equals `1 / n ≠ 1`.
- **Amended formalization**: `Papers.arxiv_2106_09691.ChangePoint.backwardQ0` includes the initial prior factor `π_init s`, restoring exact normalization (`sum_condPostFirst_eq_one`), the exact chain-sum identity (`backwardQ0_eq_sum_validChains`), and joint posterior normalization (`sum_jointPost_eq_one`).

---

### 3. Denominator Time-Index Shift in Conditional Posterior for $\tau_j$ (Equation (2.20))

- **Source location**: Section 2.3, Equations (2.20) and (2.22) (`2_Background_v3.tex:339–343,355–357`, `arXiv:2106.09691v1`, submitted `2021-06-17`).
- **Source expression vs. intended expression**: Equation (2.20) writes the denominator as $Q_{j-1}^{(k)}(\tau_{j-1})$ (and $\mathbf{Pr}(y_{\tau_{j-1}:n} \mid \tau_{j-1}, k)$) rather than $Q_{j-1}^{(k)}(\tau_{j-1} + 1)$ (corresponding to $\mathbf{Pr}(y_{\tau_{j-1}+1:n} \mid \tau_{j-1}, k)$, consistent with Equation (2.18) where $Q_{j-1}^{(k)}(i) = \mathbf{Pr}(y_{i:n} \mid \tau_{j-1} = i - 1, k)$). Evaluating the denominator at $\tau_{j-1}$ instead of $\tau_{j-1} + 1$ causes the conditional probabilities over $\tau_j \in \{\tau_{j-1} + 1, \dots, n - k + j - 1\}$ to fail to sum to $1$ and breaks the telescoping factorization in Equation (2.22) (where the upper product index is also printed as $n - 1$ rather than $k$).
- **Lean counterexample**: `Papers.arxiv_2106_09691.ChangePoint.erratum_posteriour_tau_j_index_shift` in [`Bayesian.lean`](Papers/arxiv_2106_09691/Bayesian.lean) shows that for `n = 4`, `k = 2`, `j = 2`, `τ₁ = 1`, `P ≡ 1`, and constant prior `π_step ≡ 1 / 4`, dividing by `backwardQ P π_step 4 2 1 1 = 3 / 4` instead of `backwardQ P π_step 4 2 1 2 = 1 / 2` yields a conditional posterior sum of `2 / 3 < 1`.
- **Amended formalization**: `Papers.arxiv_2106_09691.ChangePoint.condPostNext` uses denominator `backwardQ P π_step n k (j - 1) (τ_prev + 1)`, establishing exact conditional normalization (`sum_condPostNext_eq_one`) and exact telescoping joint factorization over `k` change points (`jointPostFactorized_eq_chainWeight_div_backwardQ0`).

---

### 4. Missing Factor of 2 in the Rand Index Formula (Section 2.4)

- **Source location**: Section 2.4, unnumbered Rand Index display (`2_Background_v3.tex:388–397`, `arXiv:2106.09691v1`, submitted `2021-06-17`).
- **Source expression vs. intended expression**: The sets `GR(\mathcal{T})` and `NGR(\mathcal{T})` are defined over strictly ordered pairs $1 \le s < t \le T$, whose total cardinality is $\binom{T}{2} = T(T - 1) / 2$. The Rand Index display divides the number of agreeing strictly ordered pairs by $T(T - 1)$ instead of $T(T - 1) / 2$:
  $$RI(\hat{\mathcal{T}}, \mathcal{T}^*) := \frac{|GR(\hat{\mathcal{T}}) \cap GR(\mathcal{T}^*)| + |NGR(\hat{\mathcal{T}}) \cap NGR(\mathcal{T}^*)|}{T(T - 1)}.$$
  As a result, the literal formula is identically half of the standard Rand Index and evaluates to $1/2$ ($50\%$) on identical segmentations $\hat{\mathcal{T}} = \mathcal{T}^*$ for all $T \ge 2$, rather than $1$ ($100\%$) as reported in Tables 2–3.
- **Lean counterexample**: `Papers.arxiv_2106_09691.ChangePoint.randIndexSource_eq_half_randIndex` and `Papers.arxiv_2106_09691.ChangePoint.erratum_randIndex_self_eq_half` in [`Metrics.lean`](Papers/arxiv_2106_09691/Metrics.lean) prove that for every `T ≥ 2` and every segmentation `𝒯`, `randIndexSource T 𝒯 𝒯 = 1 / 2`.
- **Amended formalization**: `Papers.arxiv_2106_09691.ChangePoint.randIndex` divides by `(orderedPairs T).card = T * (T - 1) / 2`, yielding `randIndex_le_one`, `randIndex_self` (`= 1` for `T ≥ 2`), exact-recovery characterization (`randIndex_eq_one_iff`), and the metric triangle inequality for `1 - RI` (`one_sub_randIndex_triangle`).

---

### 5. Precision Exceeding 1 Under Unmatched Tolerance True Positives (Equation (2.24))

- **Source location**: Section 2.4, Equation (2.24) (`2_Background_v3.tex:411–416`) and the following unnumbered definition of `TP` (`2_Background_v3.tex:418–420`, `arXiv:2106.09691v1`, submitted `2021-06-17`).
- **Source expression vs. intended expression**: True positives are defined as
  $$\mathrm{TP}(\hat{\mathcal{T}}, \mathcal{T}^*) = \{ \tau^* \in \mathcal{T}^* \mid \exists \hat{\tau} \in \hat{\mathcal{T}} : |\tau^* - \hat{\tau}| < \epsilon \},$$
  with $\mathrm{precision} = |\mathrm{TP}(\hat{\mathcal{T}}, \mathcal{T}^*)| / |\hat{\mathcal{T}}|$. Without either a one-to-one matching constraint or a $2\epsilon$-separation requirement on $\mathcal{T}^*$, a single estimated change point $\hat{\tau}$ can lie within $\epsilon$ of multiple distinct true change points, yielding $|\mathrm{TP}| > |\hat{\mathcal{T}}|$ and $\mathrm{precision} > 1$ (exceeding $100\%$).
- **Lean counterexample**: `Papers.arxiv_2106_09691.ChangePoint.erratum_precision_gt_one` in [`Metrics.lean`](Papers/arxiv_2106_09691/Metrics.lean) proves `precision 2 {5} {4, 6} = 2`, strictly exceeding `1`.
- **Amended formalization**: `Papers.arxiv_2106_09691.ChangePoint.precision_le_one_of_separated` in [`Metrics.lean`](Papers/arxiv_2106_09691/Metrics.lean) proves that whenever distinct elements of `T_star` are separated by at least `2 * ε`, every estimated point matches at most one true change point, so `(truePositives ε T_hat T_star).card ≤ T_hat.card` and `precision ε T_hat T_star ≤ 1`.

---

### Additional Formalization Notes (Regularized Cost Splitting & Conventions)

- **Regularized cost splitting (Section 2.2.2, Equations (2.12)–(2.13), `2_Background_v3.tex:261–269`)**: The Ridge and Lasso segment costs are defined with a fixed segment-independent regularization parameter $\gamma > 0$. Because splitting a segment $(a, b]$ at $c$ into $(a, c]$ and $(c, b]$ adds a second regularization term $\gamma \|\beta\|_2^2$ (or $\gamma \|\beta\|_1$), fixed-$\gamma$ Ridge and Lasso costs do **not** satisfy the PELT zero-constant superadditivity condition $c(a, c) + c(c, b) \le c(a, b)$ when $\gamma > 0$. This is established in [`CostFunctions.lean`](Papers/arxiv_2106_09691/CostFunctions.lean) via `exists_costRidge_split_gt`, `exists_costLasso_split_gt`, and `exists_costLasso_split_gt_of_pos`, alongside the exact additive-parameter and length-scaled superadditivity theorems (`costRidge_superadditive_add_gamma`, `costRidge_lengthScaled_superadditive`, `costLasso_superadditive_add_gamma`, `costLasso_lengthScaled_superadditive`) that satisfy PELT's pruning hypothesis ([`Witnesses.lean`](Papers/arxiv_2106_09691/Witnesses.lean)).
- **Discrete time grid indexing (Section 2.1, `2_Background_v3.tex:17–18`)**: The manuscript writes $t_i \in [0, T],\, i = 0, 1, \dots, n$ alongside $dt = T / (n - 1)$; `CostFunctions.equidistantGrid` resolves this off-by-one to the $n$-point grid $\{0, \dots, n - 1\}$ so that `equidistantGrid T n (n - 1) = T` for $n > 1$.
- **Pre-horizon autoregressive lags (Section 2.2.2, Equation (2.11), `2_Background_v3.tex:246–250`)**: For $t \le j$, `CostFunctions.arCovariate p y t j = y (t - (j + 1))` clamps pre-horizon lag indices to `0` via natural-number subtraction.
- **Joint linear-regression minimization (Section 2.2.2, Equation (2.10), `2_Background_v3.tex:235–240`)**: While the display subscript writes $\min_{\beta \in \mathbb{R}^p}$, the surrounding text treats both the intercept $\beta_j^0$ and slope $\beta_j$ as unknown; `CostFunctions.costLinReg` (and similarly `costRidge`, `costLasso`) minimizes jointly over $(\beta_0, \beta) \in \mathbb{R} \times \mathbb{R}^p$.
- **Strict damping for asymptotic convergence (Section 3.1, `3_Methods_v2.tex:92–95`)**: The damped oscillation model is introduced with $d \ge 0$; asymptotic convergence to $0$ requires strict damping $d > 0$ as stated in `Metrics.tendsto_dampedOscillation_zero`.

## Source & Attribution

- **Title**: *Interactive Change Point Detection using optimisation approach and Bayesian statistics applied to real world applications*
- **Authors / Creators**: Rebecca Gedda (Chalmers University of Technology and ABB Corporate Research Centre), Larisa Beilina (Department of Mathematical Sciences, Chalmers University of Technology and University of Gothenburg), and Ruomu Tan (ABB Corporate Research Centre)
- **Copyright**: Copyright © 2021 Rebecca Gedda, Larisa Beilina, and Ruomu Tan (retained under the source license)
- **Source & Version**: [`arXiv:2106.09691v1`](https://arxiv.org/abs/2106.09691v1) (arXiv `math.NA`, `cs.NA`; submitted `2021-06-17`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — canonical license summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The original work and this adaptation are provided without warranties of any kind in accordance with Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2106_09691/*.lean` and `README.md`) is an AI-generated formalization adapted from the source preprint, translating and formally verifying its mathematical definitions, identities, algorithms, and evaluation metrics in Lean 4 under standard Lean axioms.
- **Non-Endorsement Notice**: No endorsement of this adapted formalization by Rebecca Gedda, Larisa Beilina, Ruomu Tan, Chalmers University of Technology, University of Gothenburg, or ABB Corporate Research Centre is implied.

## Scope

- **Formalized (mathematical content of Sections 2, 3, and 5)**:
  - **Discrete grids, jumps, and parametric cost functions (`CostFunctions.lean`)**: equidistant grids, one-sided jump limits (`HasJumpAt`), half-open segment indices `(a, b]`, $\varepsilon$-ball local extrema (`isLocalExtr_iff_exists_isEpsLocalExtr`), univariate and multivariate $c_{L2}$ (parallel-axis MLE optimality, exact split formula, superadditivity), median-based $c_{L1}$ (order-statistic pairing optimality, superadditivity), univariate and multivariate Gaussian $c_{\mathrm{Normal}}$ (joint $(\mu, \sigma^2)$ MLE optimality, log-determinant trace collapse, superadditivity), linear regression $c_{\mathrm{LinReg}}$, autoregressive $c_{\mathrm{AR}}$ (including $p = 4$), and Tikhonov-regularized $c_{\mathrm{Ridge}}$ and $c_{\mathrm{Lasso}}$ ($\gamma = 0$ reduction, monotonicity in $\gamma$, $c_{L2}$ domination, superadditivity for length-scaled regularization vs. explicit sharpness counterexamples showing fixed-$\gamma > 0$ splitting fails superadditivity, and existence/uniqueness of minimizers).
  - **Optimisation, PELT, and Window-Sliding (`Optimisation.lean`)**: discrete segmentations (`Segmentation`), $K+1$-segment penalized and regularized objectives, Bellman optimal-partitioning recursion (`optVal_eq_min_split`), penalty monotonicity (`optimal_card_anti_penalty`), zero-penalty superadditive optimality and large-penalty uniqueness, PELT pruning soundness (`pelt_pruning_sound`), strict pruning impossibility (`pelt_pruning_strict`), executable PELT dynamic programming exactness (`peltDP_eq_optVal`), window-sliding discrepancy (`winDiscrepancy`), and threshold/distance peak separation (`peakDistance_ge`).
  - **Bayesian inference and Fearnhead's recursion (`Bayesian.lean`)**: measure-theoretic Bayes' formula (`bayes_formula_cond`, `bayes_formula_real`), log-MAP equivalence (`isMaxOn_log_iff_isMaxOn`), parameter-space Bochner-integral marginal segment likelihoods `P(t, s)` (`segLikelihood`) with discrete and continuous Gaussian-kernel specializations, Fearnhead's backward recursion `Q_j^{(k)}(i)` and `Q^{(k)}(1)`, exact path-sum equivalence over all strictly increasing $k$-change-point chains (`backwardQ0_eq_sum_validChains`), conditional posterior normalization (`sum_condPostFirst_eq_one`, `sum_condPostNext_eq_one`), telescoping joint posterior factorization (`jointPostFactorized_eq_chainWeight_div_backwardQ0`, `sum_jointPost_eq_one`), log-posterior sum identity, and quantitative geometric tail truncation bounds (`truncation_tail_bound`).
  - **Evaluation metrics, PAA, and damped oscillations (`Metrics.lean`)**: annotation error (`annotationError`), normalized Rand Index (`randIndex`, bounds, exact-recovery characterization `randIndex_eq_one_iff`, metric triangle inequality `one_sub_randIndex_triangle`), meantime error (`meantimeError`, zero-error subset characterization `meantimeError_eq_zero_iff`, strict-subset drawback witness, Hausdorff upper bound `meantimeError_le_hausdorffDist`), tolerance-based true positives, precision, recall (`recallScore`), and F1-score (`precision_le_one_of_separated`, `perfect_prediction_metrics`), Piecewise Aggregate Approximation (`paa`, sum conservation `paa_sum_eq`, variance contraction `paa_variance_contraction`), and exponential convergence of damped oscillations (`tendsto_dampedOscillation_zero`).
  - **End-to-end bridges and concrete witnesses (`Witnesses.lean`)**: PELT exactness corollaries for `costL2`, `costL1`, `costLinReg`, `costAR`, and length-scaled `costRidge`/`costLasso`; general window-discrepancy separation proving $c_{L2}$ vanishes identically on equal-mean variance shifts while $c_{\mathrm{Normal}}$ is strictly positive on distinct-variance shifts; concrete non-degenerate witnesses on piecewise-constant ($n = 6$, $\mathcal{T}^* = \{2, 4\}$), piecewise-linear ($n = 6$, $\tau = 3$), changing-variance ($n = 8$, $\tau = 4$), and Gaussian-kernel Bayesian ($n = 4$, $k = 2$) signals; and PRONTO multi-variable union aggregation recall monotonicity (`recallScore_le_aggregateChangePoints`).
  - **Statement discrepancies (`## Formalization Notes`)**: five source formula discrepancies documented with compiling Lean counterexamples and amended statements, plus regularized splitting and convention notes.
- **Empirical benchmarks and narrative (Sections 1, 3–6)**:
  - Empirical Python simulations (`ruptures`, `bayesian_changepoint_detection`, `SciPy`) on the six randomized synthetic datasets and the external Zenodo PRONTO multiphase flow dataset (Tables 1–7 and Figures 1–18), along with qualitative narrative on industrial usability, interactive tuning, and future work, are empirical studies and are not formalized.

## Module Structure

| Module | Source correspondence (`arXiv:2106.09691v1`) | Summary |
|:--- |:--- |:--- |
| [`CostFunctions.lean`](Papers/arxiv_2106_09691/CostFunctions.lean) | Section 2.1 (Equation (2.1), Definition 1), Section 2.2.2 (Equations (2.6)–(2.13)) | Time grids, jumps, local extrema, and all 7 parametric cost functions |
| [`Optimisation.lean`](Papers/arxiv_2106_09691/Optimisation.lean) | Sections 2.1, 2.2, 2.2.1 (Equations (2.3)–(2.4), PELT, WIN); Section 3.3; Section 5.4.1 | Segmentations, Bellman DP, penalty monotonicity, PELT pruning and exact DP, WIN discrepancy and peak separation |
| [`Bayesian.lean`](Papers/arxiv_2106_09691/Bayesian.lean) | Section 2.3 (Equations (2.14)–(2.22), truncation rule) | Bayes' theorem, log-MAP, marginal segment likelihoods, Fearnhead's backward recursion, conditional/joint posteriors, truncation bound |
| [`Metrics.lean`](Papers/arxiv_2106_09691/Metrics.lean) | Section 2.4 (Equations (2.23)–(2.24), Rand Index, meantime error); Sections 3.1, 3.3; Section 5.2 | Annotation error, Rand Index, meantime error, Hausdorff distance, precision/recall/F1, PAA, damped oscillations |
| [`Witnesses.lean`](Papers/arxiv_2106_09691/Witnesses.lean) | Sections 2.2–2.4; Sections 3.1–3.2; Sections 4.1.1–4.1.3; Section 5.3.1 | PELT cost-function bridges, $c_{L2}$ vs. $c_{\mathrm{Normal}}$ separation, concrete regime witnesses, multi-signal aggregation |
