# Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ayaka Sakata and Yoshiyuki Kabashima, *Decision Theoretic Cutoff and ROC
Analysis for Bayesian Optimal Group Testing*, `arXiv:2110.10877`
(DOI: `10.1109/tit.2023.3276696`, source file `GT_ROC_IEEE_arxiv.tex`).

## Formalization Notes

In formalizing Ayaka Sakata and Yoshiyuki Kabashima, *Decision Theoretic Cutoff and ROC Analysis
for Bayesian Optimal Group Testing*, `arXiv:2110.10877` (DOI: `10.1109/tit.2023.3276696`,
`GT_ROC_IEEE_arxiv.tex`), eleven minor typographical discrepancies
in display formulas and algorithm pseudocode were identified and repaired in the formalized
definitions and theorems while preserving every theorem conclusion.

### 1. Pairwise AUC Decomposition (Eq. (9)) and Tie Characterization (Remark 1) (Section III-A, Eq. (9), ll. 446--452; Remark 1, ll. 460--466)

- **Printed formula**: In Eq. (9) (ll. 446--452), the pairwise decomposition of
  $\widehat{\mathrm{AUC}}(\bm{\rho}) - \widehat{\mathrm{AUC}}(\bm{s})$ writes the summand
  weight as $\rho_{\sigma(i)}(1 - \rho_{\sigma(j)})$ over ascending order-statistic pairs
  $j < i$ (where $\rho_{\sigma(1)} \le \rho_{\sigma(2)} \le \cdots \le \rho_{\sigma(N)}$).
  In Remark 1 (ll. 460--466), equality
  $\widehat{\mathrm{AUC}}(\bm{s}) = \widehat{\mathrm{AUC}}(\bm{\rho})$ is stated as holding
  whenever $s_{\sigma(i)} \ge s_{\sigma(j)}$ for all $j < i$ (weak monotonicity with respect to
  the ascending ordering of $\bm{\rho}$).
- **Correction**: Pairing $(i, j)$ with $(j, i)$ via
  $\mathbb{I}(s_i > s_j) + \frac{1}{2}\mathbb{I}(s_i = s_j) + \mathbb{I}(s_j > s_i) + \frac{1}{2}\mathbb{I}(s_j = s_i) = 1$
  yields the antisymmetric weight $(\rho_i - \rho_j)$ rather than
  $\rho_{\sigma(i)}(1 - \rho_{\sigma(j)})$ (with constant offset
  $\frac{1}{2}\sum_{i \neq j} \rho_i(1 - \rho_j)$). Moreover, because ties contribute
  $\frac{1}{2} < 1$, equality $\widehat{\mathrm{AUC}}(\bm{s}) = \widehat{\mathrm{AUC}}(\bm{\rho})$
  holds if and only if $\rho_j < \rho_i \Rightarrow s_j < s_i$
  (`Papers.arxiv_2110_10877.groupTestPosteriorAuc_eq_posteriorMarginal_iff` in
  `Papers/arxiv_2110_10877/DecisionTheory.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.exists_monotone_orderStat_posteriorAuc_lt`
  (`Papers/arxiv_2110_10877/DecisionTheory.lean`) exhibits a valid regular pooling instance
  (`disjointPooling42`, $N = 4$) with distinct posterior marginals $\rho_0 > \rho_2$ where a
  constant score vector $s$ satisfies weak order preservation $s_{\sigma(i)} \ge s_{\sigma(j)}$
  for all $j < i$ yet has strictly smaller posterior AUC ($\frac{313}{726} < \frac{533}{726}$).

### 2. Linear Utility Constant Baseline (Section III-B, Eq. (10), l. 495)

- **Printed formula**: Substituting $\mathrm{TN} = 1 - \mathrm{FP}$ and $\mathrm{FN} = 1 - \mathrm{TP}$
  into $U(\bm{x}^{(0)}, \hat{\bm{x}}) = \theta u_{\mathrm{TP}} \mathrm{TP} + \theta u_{\mathrm{FN}} \mathrm{FN} + (1 - \theta) u_{\mathrm{FP}} \mathrm{FP} + (1 - \theta) u_{\mathrm{TN}} \mathrm{TN}$
  is printed in Eq. (10) (l. 495) with constant baseline $(1 - \theta) u_{\mathrm{FP}}$.
- **Correction**: The constant baseline is $\theta u_{\mathrm{TP}} + (1 - \theta) u_{\mathrm{TN}}$
  (`Papers.arxiv_2110_10877.groupTestUtility_eq_add_fnr_fpr` in
  `Papers/arxiv_2110_10877/DecisionTheory.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.groupTestUtility_ne_printed_fp_baseline`
  (`Papers/arxiv_2110_10877/DecisionTheory.lean`) exhibits an explicit instance where
  $U(\bm{x}^{(0)}, \hat{\bm{x}})$ differs from the expression with baseline
  $\theta u_{\mathrm{TP}} + (1 - \theta) u_{\mathrm{FP}}$.

### 3. Posterior False-Positive Rate Denominator (Section III-B, Eq. (17), l. 558)

- **Printed formula**: In the intermediate display for $\widehat{\mathrm{FP}}(\bm{y}, \bm{c}, \hat{\bm{x}})$
  in Eq. (17) (l. 558), the denominator is printed as $N \theta$.
- **Correction**: The denominator is $N(1 - \theta)$, matching the final display on l. 560
  (`Papers.arxiv_2110_10877.groupTestPosteriorFpr` in
  `Papers/arxiv_2110_10877/DecisionTheory.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.posteriorFpr_ne_printed_prevalence_denom`
  (`Papers/arxiv_2110_10877/DecisionTheory.lean`) verifies that at $\theta \neq \frac{1}{2}$ the
  $N\theta$ denominator does not equal $\widehat{\mathrm{FP}}(\bm{y}, \bm{c}, \hat{\bm{x}})$.

### 4. Youden Index Relation to Symmetric Bayes Risk (Section III-B, inline identity on l. 625)

- **Printed formula**: On l. 625, the Youden index $J_Y(\bm{x}^{(0)}, \hat{\bm{x}}) = \mathrm{TP} - \mathrm{FP}$
  is written as $1 - R(\bm{x}^{(0)}, \hat{\bm{x}}; \frac{1}{2}, \frac{1}{2})$.
- **Correction**: Since $R(\bm{x}^{(0)}, \hat{\bm{x}}; \frac{1}{2}, \frac{1}{2}) = \frac{1}{2}(\mathrm{FN} + \mathrm{FP})$
  and $\mathrm{TP} = 1 - \mathrm{FN}$, the exact identity is
  $J_Y(\bm{x}^{(0)}, \hat{\bm{x}}) = 1 - 2 R(\bm{x}^{(0)}, \hat{\bm{x}}; \frac{1}{2}, \frac{1}{2})$
  (`Papers.arxiv_2110_10877.groupTestYouden_eq_one_sub_two_mul_risk` in
  `Papers/arxiv_2110_10877/DecisionTheory.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.groupTestYouden_ne_one_sub_half_risk`
  (`Papers/arxiv_2110_10877/DecisionTheory.lean`) exhibits a non-zero-error configuration where
  $J_Y \neq 1 - R(\bm{x}^{(0)}, \hat{\bm{x}}; \frac{1}{2}, \frac{1}{2})$.

### 5. Disorder Normalization in Replicated Moment Expansion (Section IV, Eq. (42), l. 843)

- **Printed formula**: Expanding $E_{\bm{y}, \bm{c}, \bm{x}^{(0)}}[\cdot]$ into explicit sums
  over $\bm{c}, \bm{y}, \bm{x}^{(0)}$ in Eq. (42) (l. 843) omits the ensemble
  normalization $\frac{1}{\mathcal{D}}$ and $(K, C)$-regular pooling constraint
  $\prod_{j=1}^N \delta(\sum_{\mu \in \mathcal{G}(j)} c_\mu, C)$.
- **Correction**: Including $\frac{1}{\mathcal{D}}$ and the regularity indicator (as restored in
  Appendix C.1 on l. 2020) yields the exact identity formalized in
  `Papers.arxiv_2110_10877.replicaMomentPlus_nat_of_le` and
  `Papers.arxiv_2110_10877.replicaMomentMinus_nat_of_le`
  (`Papers/arxiv_2110_10877/ReplicaMoments.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.unnormalized_replicaMomentPlus_sum_ne`
  (`Papers/arxiv_2110_10877/ReplicaMoments.lean`) proves on `disjointPooling42` ($N = 4, K = 2,
  M = 2, C = 1$) at $k = n = 0$ and $\theta = \frac{1}{4}$ that the unnormalized sum over all
  $\bm{c}$ evaluates to $16 \neq \frac{1}{4} = \mathcal{M}_{0, 0}^+(0)$.

### 6. Conjugate Saddle-Point Kernel $\hat{p}_n(u^{(0)})$ (Appendix C.1, ll. 2147 and 2155)

- **Printed formula**: On ll. 2147 and 2155, $\hat{p}_n(u^{(0)})$ is printed as
  $(1 - \hat{\rho}_n)(1 - u^{(0)}) + (1 - \hat{\rho}_n) u^{(0)}$.
- **Correction**: The second coefficient is $\hat{\rho}_n$, giving
  $(1 - \hat{\rho}_n)(1 - u^{(0)}) + \hat{\rho}_n u^{(0)}$ as used consistently in Eq. (95)
  (l. 2173) and Eq. (96) (l. 2183) (`Papers.arxiv_2110_10877.rsConjugateKernel` in
  `Papers/arxiv_2110_10877/ReplicaMoments.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.rsConjugateKernel_ne_printed`
  (`Papers/arxiv_2110_10877/ReplicaMoments.lean`) verifies at $\hat{\rho}_n = \frac{1}{4}$ and
  $u^{(0)} = 1$ that $\hat{p}_n(1) = \frac{1}{4} \neq \frac{3}{4}$.

### 7. Prefactor and Bracket Placement in $\mathcal{E}_{\mathrm{RS}}$ (Appendix C.1, Eq. (97), ll. 2187--2194)

- **Printed formula**: In Eq. (97), the prefactor $N^{K-1} / K!$ from Eq. (88) (l. 2101) is
  omitted, and the $u_1 = \cdots = u_K = 0$ subtraction term is erroneously placed inside the
  summation $\sum_{u_1, \ldots, u_K}$ rather than outside it.
- **Correction**: Restoring the prefactor $N^{K-1} / K!$ (as also used at $n = 0$ on l. 2219) and
  moving the $u_1 = \cdots = u_K = 0$ subtraction term outside the summation over
  $(u_1, \ldots, u_K)$ matches Eq. (88) (`Papers.arxiv_2110_10877.rsInteractionPrefactor` in
  `Papers/arxiv_2110_10877/ReplicaMoments.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.rsInteractionPrefactor_ne_one`
  (`Papers/arxiv_2110_10877/ReplicaMoments.lean`) verifies at $N = 4, K = 2$ that the restored
  prefactor $N^{K-1}/K! = 2 \neq 1$.

### 8. Negative Conjugate Cavity Sampling in Population Dynamics (Section IV-A, Algorithm 1, l. 1051)

- **Printed pseudocode**: On l. 1051, the negative conjugate cavity sample is written
  $\hat{\mu}_\gamma^- \gets \hat{\pi}_{i^-}^+$.
- **Correction**: Consistent with Eq. (53), the sample is drawn from the negative
  conjugate cavity distribution $\hat{\bm{\pi}}^-$ ($\hat{\mu}_\gamma^- \gets \hat{\pi}_{i^-}^-$),
  as formalized in `Papers.arxiv_2110_10877.pdStep`
  (`Papers/arxiv_2110_10877/ReplicaDensity.lean`).

### 9. Score-Distribution Sampling from Conjugate Cavity Distributions (Section IV-A, Algorithm 1, ll. 1080--1081)

- **Printed pseudocode**: On ll. 1080--1081, evaluating $P_\rho^\pm(\rho)$ draws $C$ components
  from $\pi_{i^\pm}^\pm$.
- **Correction**: Consistent with Eqs. (45)--(46) and l. 1037,
  the $C$ components are drawn from the conjugate cavity distributions $\hat{\bm{\pi}}^\pm$
  ($\hat{\mu}_\gamma^\pm \gets \hat{\pi}_{i^\pm}^\pm$), as formalized in
  `Papers.arxiv_2110_10877.rsScoreDistPlus` and `Papers.arxiv_2110_10877.rsScoreDistMinus`
  (`Papers/arxiv_2110_10877/ReplicaDensity.lean`).

### 10. Empirical Negative-Item F-Cavity Normalization (Section V-B, Eq. (74), l. 1606)

- **Printed formula**: In Eq. (74) (l. 1606), $\pi_{\mathrm{BP,SA}}^{(t)}(m \mid 0)$ is printed
  with prefactor $\frac{1}{N \theta C}$.
- **Correction**: Because negative items ($x_i^{(0)} = 0$) have prior probability $1 - \theta$, the
  normalization factor is $\frac{1}{N (1 - \theta) C}$
  (`Papers.arxiv_2110_10877.empiricalFDistMinus` and
  `Papers.arxiv_2110_10877.expected_empiricalFDistMinus_univ` in
  `Papers/arxiv_2110_10877/StateEvolution.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.printedEmpiricalFDistMinus_expected_univ_ne_one`
  (`Papers/arxiv_2110_10877/StateEvolution.lean`) proves that on `disjointPooling42` at
  $\theta = \frac{1}{4}$ the printed $\frac{1}{N \theta C}$ prefactor yields prior-expected total
  mass $\frac{1 - \theta}{\theta} = 3 \neq 1$.

### 11. Empirical Negative-Item V-Cavity Normalization and Message Subscript (Section V-B, Eq. (76), l. 1610)

- **Printed formula**: In Eq. (76) (l. 1610), $\tilde{\pi}_{\mathrm{BP,SA}}^{(t)}(\tilde{m} \mid 0)$
  is printed with prefactor $\frac{1}{M K \theta}$ and Dirac argument
  $\delta(\tilde{m}_{i \to \nu}^{(t)} - \tilde{m})$.
- **Correction**: The normalization prefactor is $\frac{1}{M K (1 - \theta)}$ and the cavity
  message is $\tilde{m}_{\nu \to i}^{(t)}$ (`Papers.arxiv_2110_10877.empiricalVDistMinus` and
  `Papers.arxiv_2110_10877.expected_empiricalVDistMinus_univ` in
  `Papers/arxiv_2110_10877/StateEvolution.lean`).
- **Counterexample**: `Papers.arxiv_2110_10877.printedEmpiricalVDistMinus_expected_univ_ne_one`
  (`Papers/arxiv_2110_10877/StateEvolution.lean`) proves that on `disjointPooling42` at
  $\theta = \frac{1}{4}$ the printed $\frac{1}{M K \theta}$ prefactor yields prior-expected total
  mass $\frac{1 - \theta}{\theta} = 3 \neq 1$.

## Source & Attribution

- **Title**: *Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing*
- **Author(s)**: Ayaka Sakata, Yoshiyuki Kabashima
- **Copyright**: Copyright © 2023 Ayaka Sakata, Yoshiyuki Kabashima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10877 (`arXiv:2110.10877v1`); DOI: https://doi.org/10.1109/tit.2023.3276696; *IEEE Transactions on Information Theory* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all active theorem-like results of `GT_ROC_IEEE_arxiv.tex`—Theorem 1,
Remark 1 (with the local tie-handling repair documented in `## Formalization Notes`), Theorem 2,
and Corollary 1—together with the Section II generative model, Section III decision theory and
Bayes-factor identities, and finite-$N$, $K = 1$, and pairwise-disjoint ($C \le 1$) operator
identities across Sections IV--V and Appendices A--C (including exact finite-$N$ disorder laws,
Kronecker contour integral representations, $(\bm{y}, \bm{c})$ generating-function identities,
finite-$n$ replica-symmetric Bernoulli-mixture reductions and $n = 0$ saddle-point stationarity,
Borel probability-measure RS cavity and population-dynamics operators, sum-product and matrix-form
belief propagation, exactness of BP on pairwise-disjoint active pools, and exact equivalence
between Bethe-tree state evolution and RS population dynamics). All proofs are machine-checked in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and zero extra axioms.

The non-rigorous large-system ($N \to \infty$) statistical-physics heuristics in Sections IV--V and
Appendix C—specifically the replica saddle-point approximation, $n \to 0$ analytic continuation of
replicated moments, asymptotic self-averaging convergence of single-sample BP cavity distributions,
and empirical Monte Carlo / numerical population-dynamics plots in Figures 2--10—are outside the
scope of formal proof. Eleven minor display and pseudocode discrepancies in the source TeX are
documented with counterexample theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2110_10877/Model.lean` (`Papers.arxiv_2110_10877.Model`): Section II generative
  model (`GroupTestingPool`, `IsRegularPooling`, `regularPoolingCount`, `poolOrState`,
  `TestOutcome`, `poolTestProb`, `groupTestLikelihood`, `bernoulliItemPrior`,
  `groupTestPartition`, `groupTestPosterior`, `posteriorMarginal`, single-step cavity combiners
  `cavityItemCombine` and `cavityPoolCombine`, and non-vacuity benchmarks `disjointPooling42` and
  `tetrahedralPooling63`).
- `Papers/arxiv_2110_10877/DecisionTheory.lean` (`Papers.arxiv_2110_10877.DecisionTheory`):
  Section III Bayesian decision theory (`groupTestSampleAuc`, `groupTestExpectedAuc`,
  `groupTestPosteriorAuc`, optimality of `posteriorMarginal` for AUC, strict-monotone invariance,
  `ρ_i ^ k` invariance, Bayes risk minimization via `optimalCutoff`, Youden index maximization at
  prevalence $\theta$, MPM optimality for MSE, and item-wise Bayes factors `groupTestBayesFactor`).
- `Papers/arxiv_2110_10877/ReplicaMoments.lean` (`Papers.arxiv_2110_10877.ReplicaMoments`):
  Section IV and Appendix C.1 finite-$N$ disorder law (`disorderProb`, `disorderExpectation`),
  Kronecker contour integral representation (`circleIntegral_kroneckerDelta`), $(\bm{y}, \bm{c})$
  generating-function identities (`replicaChannelSum`,
  `sum_prod_groupTestLikelihood_eq_prod_replicaChannelSum`,
  `sum_c_prod_z_sum_y_likelihood_eq_prod_one_add`), sample and disorder-averaged posterior score
  measures (`sampleScoreMeasurePlus`, `sampleScoreMeasureMinus`, `avgScoreMeasurePlus`,
  `avgScoreMeasureMinus`, `distributionalAuc_sampleScoreMeasure`), conditional moments, and
  replicated posterior moment continuations (`replicaMomentPlus`, `replicaMomentMinus`).
- `Papers/arxiv_2110_10877/ReplicaSaddlePoint.lean`
  (`Papers.arxiv_2110_10877.ReplicaSaddlePoint`): Appendix C.1 finite-$n$ replica-symmetric
  Bernoulli-mixture order-parameter reductions (`rsOverlapTerm_rsAnsatz`,
  `sum_rsConjugateOrderParamQ_pow_rsAnsatz`, `rsEntropyTerm_rsAnsatz`,
  `rsInteractionTerm_rsAnsatz`) and $n = 0$ normalization saddle-point stationarity
  (`replicaNormAction`, `saddleQ0`, `saddleQHat0`, and the four
  `hasDerivAt_replicaNormAction_*` theorems).
- `Papers/arxiv_2110_10877/ReplicaDensity.lean` (`Papers.arxiv_2110_10877.ReplicaDensity`):
  Section IV-A--C and Appendices C.2--C.3 Borel probability-measure replica-symmetric cavity
  operators (`rsItemCavityUpdate`, `rsPoolCavityUpdatePlus`, `rsPoolCavityUpdateMinus`), population
  dynamics (`pdStep`, `pdTrajectory`, `IsRsSaddlePoint`), exponential moment-generating series,
  variational log-kernel saddle-point identities, and measure-level ROC superiority
  (`IsRocSuperiorToIndividualTest`).
- `Papers/arxiv_2110_10877/BeliefPropagation.lean` (`Papers.arxiv_2110_10877.BeliefPropagation`):
  Section V-A sum-product belief propagation (`bpItemToPoolStep`, `bpPoolToItemStep`,
  `bpTrajectory`, `bpMarginal`, `bpBayesFactor`), matrix-form BP (`Algorithm 2`,
  `bpMatrixPoolStep`, `bpMatrixItemStep`, `bpMatrixMarginal`), and exactness on pairwise-disjoint
  active pools.
- `Papers/arxiv_2110_10877/StateEvolution.lean` (`Papers.arxiv_2110_10877.StateEvolution`):
  Section V-B edge-conditioned disorder-averaged BP cavity distributions
  (`regularEdgePoolingCount`, `condEdgeDisorderWeight`, `bpFDistPlus`, `bpFDistMinus`,
  `bpVDistPlus`, `bpVDistMinus`), Bethe-tree state evolution (`bpStateEvolStep`,
  `bpStateEvolTrajectory`), exact equivalence to replica-symmetric population dynamics, and
  self-averaging empirical cavity distributions (`empiricalFDistPlus`, `empiricalFDistMinus`,
  `empiricalVDistPlus`, `empiricalVDistMinus`).
