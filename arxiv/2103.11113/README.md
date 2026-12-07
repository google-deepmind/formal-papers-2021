# Exploration Enhancement of Nature-Inspired Swarm-based Optimization Algorithms (`arXiv:2103.11113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, stochastic swarm dynamics, perturbation-projection
constructions, global convergence theorems, heterogeneous and heavy-tailed Student-$t$ extensions,
Differential Evolution modification, benchmark test functions, and evaluation metrics in
`arXiv:2103.11113v1`.

## Source & Attribution

- **Title**: *Exploration Enhancement of Nature-Inspired Swarm-based Optimization Algorithms*
- **Author(s)**: Kwok Pui Choi, Enzio Hai Hong Kam, Tze Leung Lai, Xin T. Tong, and Weng Kee Wong
- **Copyright**: Copyright © 2021 Kwok Pui Choi, Enzio Hai Hong Kam, Tze Leung Lai, Xin T. Tong, and Weng Kee Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11113 (`arXiv:2103.11113v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

For continuous global minimization $\min_{\mathbf{x} \in \mathcal{D}} f(\mathbf{x})$ over a compact
domain $\mathcal{D} \subset \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), classical nature-inspired
swarm algorithms (`PSO`, `BAT`, `CSO`, `DE`) can stagnate prematurely at suboptimal local minima.
Choi, Kam, Lai, Tong, and Wong (`arXiv:2103.11113v1`) formulate three abstract sample-path and
conditional-probability conditions on an adapted swarm trajectory $\{\mathbf{X}(t)\}_{t \ge 0}$:

1. **`(C1)` Domain invariance** (`IsDomainInvariantSwarm`): all swarm agents remain inside
   $\mathcal{D}$ at every iteration.
2. **`(C2)` Conditional exploration** (`IsExploratorySwarm`): there exists $\alpha > 0$ such that
   for every closed Euclidean ball $B \subseteq \mathcal{D}$, on the event
   $\min_i f(\mathbf{x}_i(t)) \ge \max_{\mathbf{x} \in B} f(\mathbf{x})$ some agent enters $B$ at
   step $t + 1$ with $\mathcal{F}_t$-conditional probability at least $\alpha |B|$ (where $|B|$ is
   $d$-dimensional Lebesgue `volume`).
3. **`(C3)` Time improvement** (`IsTimeImprovingSwarm`): $\min_i f(\mathbf{x}_i(t))$ is almost
   surely non-increasing in $t$.

Under `(C1)`–`(C3)`, **Theorem II.1** (``) proves almost-sure convergence
$\min_i f(\mathbf{x}_i(t)) \to \min_{\mathbf{x} \in \mathcal{D}} f(\mathbf{x})$ whenever at least
one global minimizer lies in $\mathrm{int}(\mathcal{D})$. **Proposition II.2** (``)
shows that the **Perturbation-Projection (`PP`)** update
$\mathbf{x}'_i = \chi_{\mathcal{D}}(\chi_{\mathcal{D}}(\tilde{\mathbf{x}}_i) + \mathbf{w}_i)$,
driven by any Borel-measurable nearest-point projection $\chi_{\mathcal{D}}$ onto $\mathcal{D}$ and
innovations $\mathbf{w}_i$ whose Lebesgue density is bounded strictly above $0$ on
$\mathcal{D} - \mathcal{D}$, enforces `(C1)` and `(C2)` simultaneously. Applying `PP` uniformly
(`mPSO`, `mBAT`, `mCSO`, `mDE`) or heterogeneously to a nonempty exploration sub-swarm (`hmPSO`,
`hmBAT`, `hmCSO`, `hmDE`), with either isotropic Gaussian or variance-matched heavy-tailed
multivariate Student-$t$ perturbations, yields almost-sure global convergence across all four
algorithm families (**Propositions III.1–III.3**, **Section IV**, **Section V-C**, **Appendix C**).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2103_11113` and are re-exported by
`Papers/arxiv_2103_11113.lean`. The general compact nearest-point measurable selection construction
lives in `PaperLib/Optimization/VariationalAnalysis/CompactProjection.lean`.

| File | Paper Sections | Key Contents |
| :--- | :--- | :--- |
| `PaperLib/Optimization/VariationalAnalysis/CompactProjection.lean` | Section II-A (`\chi_{\mathcal{D}}`) | Borel-measurable nearest-point projection `CompactProjection.metricProjection` onto arbitrary nonempty compact subsets of metric/normed spaces via Kuratowski–Ryll-Nardzewski measurable selection (`IsNearestPointMap`, `IsMeasurableProjectionOn`), idempotence, 2-approximation, and uniqueness agreement with `GameTheory.hilbertProjection` on convex sets |
| `Papers/arxiv_2103_11113/TestFunctions.lean` | Section II; Appendix A (Table S1) | Min-max duality (`sInf_image_eq_neg_sSup_image_neg`), $\ell^1$ and quadratic $\ell^2$ regularization ball localization (`mem_closedL1Ball_of_isMinOn_l1RegularizedObj`, `mem_closedBall_of_isMinOn_l2RegularizedObj`, counterexample `exists_isMinOn_l2RegularizedObj_notMem_unrooted_closedBall`), `hypercubeBox`, and benchmark functions F27 `sphereFun`, F28 `sumsquareFun`, F16 `rastriginFun` (with strict suboptimal local minima), and F1 `ackleyFun` |
| `Papers/arxiv_2103_11113/ExplorationConvergence.lean` | Section II, Section II-A | `swarmMinVal`, `condProb`, `(C1)` `IsDomainInvariantSwarm`, `(C2)` `IsExploratorySwarm`, `(C3)` `IsTimeImprovingSwarm`, **Theorem II.1** (`ae_tendsto_swarmMinVal_sInf`, `ae_tendsto_swarmMinVal_fin_sInf`), `ppUpdateWith`/`ppUpdate`, `HasUniformLowerDensityOn` (Gaussian & scaled Student-$t$), **Proposition II.2** (`ae_le_condExp_ppUpdateWith_mem`, `isDomainInvariant_and_isExploratory_of_pp`), and canonical filtration infrastructure (`innovationFiltration`, `splitInnovationSigma`) |
| `Papers/arxiv_2103_11113/ModifiedPSO.lean` | Section III-A, Section IV, Section V-C | Classical `psoStep`, `hmPSOStep`, `mPSOStep` on `ParticleSwarm.SwarmState`, `(2n + 1)`-agent `psoEnsemble`, **Proposition III.1** (`mPSO_ae_tendsto_sInf`, `mPSO_pbest_ae_tendsto_sInf`), heterogeneous `hmPSO_ae_tendsto_sInf` & `hmPSO_firstHalf_ae_tendsto_sInf`, heavy-tailed `studentTMPSO_ae_tendsto_sInf`, and Rastrigin local-minimum escape (`psoTrajectory_const_zero_eq`, `mPSO_and_hmPSO_escape_rastrigin_localMin`) |
| `Papers/arxiv_2103_11113/BatDynamics.lean` | Section III-B, Section IV | `BATState`, `batInit`, `batNextVel`, `batProposedPos`, `hmBATCandidate`, `batAcceptPos`, `batStep`, `hmBATStep`, `mBATStep`, `batFirstHalf`, product innovation laws (`mBATStepMeasure`, `mBATMeasure`), `(n + 1)`-agent `batEnsemble`, invariants, and `hmBAT_adapted_batEnsemble` |
| `Papers/arxiv_2103_11113/ModifiedBAT.lean` | Section III-B, Section IV, Section V-A | `(C1)`–`(C3)` for `hmBAT` and `mBAT` (`hmBAT_isDomainInvariant`, `hmBAT_isExploratory`, `hmBAT_isTimeImproving`), **Proposition III.2** (`mBAT_ae_tendsto_sInf`), `hmBAT_ae_tendsto_sInf`, `hmBAT_firstHalf_ae_tendsto_sInf`, Section V-A Rastrigin instantiations (`mBAT_and_hmBAT_from_rastrigin_localMin`), and post-step-3 counterexamples (`postFilterMBAT_not_isTimeImproving`, `postStep3PPBAT_not_isTimeImproving`) |
| `Papers/arxiv_2103_11113/ModifiedCSO.lean` | Section III-C, Section IV | `CSOState`, tournament `csoWinner`/`csoLoser`, `csoStep`, `hmCSOStep`, `mCSOStep`, **Proposition III.3** (`mCSO_ae_tendsto_sInf`), `hmCSO_ae_tendsto_sInf`, `hmCSO_firstHalf_ae_tendsto_sInf`, and Rastrigin local-minimum escape (`mCSO_and_hmCSO_escape_rastrigin_localMin`) |
| `Papers/arxiv_2103_11113/DifferentialEvolution.lean` | Appendix C | Classical `DE/rand/1/bin` (`deDonor`, `deTrial`, `deStep`), `hmDEStep`, `mDEStep`, `(C1)`–`(C3)` verification, almost-sure global convergence (`hmDE_ae_tendsto_sInf`, `mDE_ae_tendsto_sInf`), and Rastrigin/Ackley instantiations |
| `Papers/arxiv_2103_11113/EvaluationMetrics.lean` | Section V-B, Section V-C(ii) | `winningProportion` (with tie-balanced complementarity and positive affine invariance), `pooledRange`, `relativeError`, `overshoot` (with $[0, 1]$ bounds and positive scale/affine invariance), and variance-matched multivariate Student-$t$ perturbations (`studentTScale`, `scaledStudentTMeasure`, `variance_id_scaledStudentT1D`, `scaledStudentTMeasure_eq_withDensity`, `exists_pos_lt_scaledStudentTPDFReal_sub`) |

## Source-to-Lean Theorem Correspondence

| Paper Item (`TCYB-mA-arxiv.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2103_11113`) |
| :--- | :--- |
| Section II (lines 586–589): min-max duality & $\ell^1$ / $\ell^2$ regularization localization | `sInf_image_eq_neg_sSup_image_neg`, `mem_closedL1Ball_of_isMinOn_l1RegularizedObj`, `mem_closedBall_of_isMinOn_l2RegularizedObj` |
| Section II, Conditions `(C1)`, `(C2)`, `(C3)` (lines 608–623) | `IsDomainInvariantSwarm`, `IsExploratorySwarm`, `IsTimeImprovingSwarm` |
| **Theorem II.1** (``, lines 626–656) | `ae_tendsto_swarmMinVal_sInf`, `ae_tendsto_swarmMinVal_fin_sInf` |
| Section II-A, Equations `` & `` (lines 662–687) | `ppUpdateWith`, `ppUpdate`, `HasUniformLowerDensityOn` |
| **Proposition II.2** (``, lines 689–709) | `ae_le_condExp_ppUpdateWith_mem`, `isDomainInvariant_and_isExploratory_of_pp`, `isDomainInvariant_and_isExploratory_of_const_pp`, `isDomainInvariant_and_isExploratory_of_random_pp` |
| Section III-A, PSO steps 1–4, Equation `` & **Proposition III.1** (``, lines 717–783) | `psoStep`, `mPSOStep`, `mPSO_isDomainInvariant`, `mPSO_isExploratory`, `mPSO_isTimeImproving`, `mPSO_ae_tendsto_sInf`, `mPSO_pbest_ae_tendsto_sInf` |
| Section III-B, BAT steps 1–4, Equation `` & **Proposition III.2** (``, lines 786–868) | `batStep`, `mBATStep`, `mBAT_isDomainInvariant`, `mBAT_isExploratory`, `mBAT_isTimeImproving`, `mBAT_ae_tendsto_sInf` |
| Section III-C, CSO steps 1–5, Equation `` & **Proposition III.3** (``, lines 873–938) | `csoStep`, `mCSOStep`, `mCSO_isDomainInvariant`, `mCSO_isExploratory`, `mCSO_isTimeImproving`, `mCSO_ae_tendsto_sInf` |
| Section IV (lines 1018–1032): Heterogeneous PP (`hmPSO`, `hmBAT`, `hmCSO`) | `hmPSOStep`, `hmPSO_ae_tendsto_sInf`, `hmPSO_firstHalf_ae_tendsto_sInf`, `hmBATStep`, `hmBAT_ae_tendsto_sInf`, `hmBAT_firstHalf_ae_tendsto_sInf`, `hmCSOStep`, `hmCSO_ae_tendsto_sInf`, `hmCSO_firstHalf_ae_tendsto_sInf` |
| Section V-B (lines 1058–1101): Winning proportion, relative error, overshoot | `winningProportion`, `winningProportion_add_symm_eq_one`, `relativeError`, `overshoot`, `overshoot_mem_Icc` |
| Section V-C(ii) (lines 1114–1117): Variance-matched Student-$t$ perturbations & `mPSO-t` | `studentTScale`, `scaledStudentTMeasure`, `variance_id_scaledStudentT1D`, `exists_pos_lt_scaledStudentTPDFReal_sub`, `studentTMPSO_ae_tendsto_sInf`, `mPSO_and_hmPSO_escape_rastrigin_localMin` |
| Appendix A, Table S1 (``, lines 1380–1470) | `ackleyFun` (F1), `rastriginFun` & `exists_strict_suboptimal_localMin_rastriginFun` (F16), `sphereFun` (F27), `sumsquareFun` (F28) |
| Appendix C (``, ``, lines 1519–1558): Differential Evolution (`DE`, `mDE`, `hmDE`) | `deDonor`, `deTrial`, `deStep`, `mDEStep`, `hmDEStep`, `mDE_ae_tendsto_sInf`, `hmDE_ae_tendsto_sInf` |

## Scope and Numerical Experiments

- **Numerical simulation figures and tables**: Section V and Appendix B report Monte Carlo simulation
  plots and summary statistics (Figures 1–2 and Supplementary Figures S1–S7) across the 28 numerical
  test functions catalogued in Appendix A (Table S1). All mathematical evaluation metrics used to
  define those curves (`winningProportion`, `relativeError`, `overshoot`), the variance-matched
  heavy-tailed Student-$t$ perturbation family (`scaledStudentTMeasure`), the Appendix C Differential
  Evolution modifications (`mDE`, `hmDE`), and representative unimodal and multi-modal test functions
  from Table S1 (`ackleyFun`, `rastriginFun`, `sphereFun`, `sumsquareFun`) are formalized in Lean,
  while empirical Monte Carlo plot data are numerical experiments rather than mathematical theorems.
- **Statement discrepancies**: Two minor mathematical discrepancies in `arXiv:2103.11113v1` (the
  unrooted vs. rooted Euclidean ball radius for quadratic $\ell^2$ regularization in Section II, and
  the candidate-before-filter vs. post-filter ordering of step `3')` in Section III-B) are
  documented with compiling genuine-carrier counterexamples and sharp proved formulations under
  `## Formalization Notes` below.

## Formalization Notes

All Lean declarations referenced below are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Quadratic $L_2$-Regularization Localization Radius (Section II, `TCYB-mA-arxiv.tex`, line 588)

- **Source statement**: In Section II (`TCYB-mA-arxiv.tex`, lines 587–589, `arXiv:2103.11113v1`),
  for a nonnegative loss function $f$ and regularization parameter $\rho > 0$, the text states that
  minimizing $F(\mathbf{x}) = f(\mathbf{x}) + \rho \|\mathbf{x}\|_1$ (or
  $f(\mathbf{x}) + \rho \|\mathbf{x}\|_2^2$) reduces to minimizing over the closed $L_1$-ball (or
  $L_2$-ball) centered at the origin with radius $f(\mathbf{0}) / \rho$, arguing that
  $F(\mathbf{x}) > F(\mathbf{0})$ for $\mathbf{x} \notin \mathcal{D}$.
- **Discrepancy**: For the linear $\ell^1$ penalty $\rho \|\mathbf{x}\|_1$, the inequality
  $\rho \|\mathbf{x}\|_1 > f(\mathbf{0})$ corresponds to the radius $f(\mathbf{0}) / \rho$. For the
  quadratic $\ell^2$ penalty $\rho \|\mathbf{x}\|_2^2$, the inequality
  $\rho \|\mathbf{x}\|_2^2 > f(\mathbf{0})$ corresponds to the Euclidean radius
  $\sqrt{f(\mathbf{0}) / \rho}$ rather than $f(\mathbf{0}) / \rho$. Whenever
  $0 < f(\mathbf{0}) / \rho < 1$, one has $f(\mathbf{0}) / \rho < \sqrt{f(\mathbf{0}) / \rho}$, and
  a global minimizer of $F$ can lie strictly outside the closed Euclidean ball of radius
  $f(\mathbf{0}) / \rho$.
- **Counterexample and sharp formulation**: In `Papers/arxiv_2103_11113/TestFunctions.lean`,
  `Papers.arxiv_2103_11113.exists_isMinOn_l2RegularizedObj_notMem_unrooted_closedBall` constructs,
  in every positive dimension $d$, the continuous nonnegative function
  $f(\mathbf{x}) = \|\mathbf{x} - \frac{1}{4}\mathbf{e}_0\|_2^2$ with $\rho = 1 > 0$, so
  $f(\mathbf{0}) / \rho = 1 / 16$. Its global minimizer $\mathbf{x}_* = \frac{1}{8}\mathbf{e}_0$
  satisfies $F(\mathbf{x}_*) = 1 / 32 < 1 / 16 = F(\mathbf{0})$ and belongs to
  $\overline{B}_2(\mathbf{0}, \sqrt{f(\mathbf{0}) / \rho}) = \overline{B}_2(\mathbf{0}, 1 / 4)$,
  while $\|\mathbf{x}_*\|_2 = 1 / 8 > 1 / 16$ places $\mathbf{x}_*$ outside
  $\overline{B}_2(\mathbf{0}, f(\mathbf{0}) / \rho)$. The sharp $\ell^1$ and quadratic $\ell^2$
  localization bounds are proved in
  `Papers.arxiv_2103_11113.l1RegularizedObj_lt_of_notMem_closedL1Ball`,
  `Papers.arxiv_2103_11113.mem_closedL1Ball_of_isMinOn_l1RegularizedObj`,
  `Papers.arxiv_2103_11113.l2RegularizedObj_lt_of_notMem_closedBall`, and
  `Papers.arxiv_2103_11113.mem_closedBall_of_isMinOn_l2RegularizedObj`.

### 2. Ordering of Perturbation-Projection Step `3')` Relative to Step `3` in `mBAT` (Section III-B, `TCYB-mA-arxiv.tex`, lines 825–832 vs. lines 857–867)

- **Source statement**: In Section III-B (`TCYB-mA-arxiv.tex`, lines 825–832,
  ``, `arXiv:2103.11113v1`), the prose introduces `mBAT` as applying an
  additional perturbation-projection step `3')` *after* step `3` (the loudness $r_A$ and greedy
  objective comparison filter) and before step `4`
  ($\mathbf{x}^*(t + 1) = \mathbf{x}_{i^*}(t + 1)$, $i^* = \arg\min_i f(\mathbf{x}_i(t + 1))$). In
  the proof of Proposition 3.2 (``, lines 857–867), however, the output of
  `` is denoted $\mathbf{y}_i(t)$ and passed *into* step `3`'s loudness and
  greedy filter, giving
  $\mathbb{P}(\mathbf{x}_i(t + 1) \in B) \ge (1 - r_A)\mathbb{P}(\mathbf{y}_i(t) \in B) \ge \alpha(1 - r_A)|B|$
  (line 863) and step-4 global-best monotonicity $f(\mathbf{x}^*(t + 1)) \le f(\mathbf{x}^*(t))$
  (line 867).
- **Discrepancy**: If equation `` is literally executed after step `3` without
  greedy acceptance filtering before step `4`, all $n$ bat positions are overwritten by unscreened
  Gaussian perturbations at each iteration, so $f(\mathbf{x}^*(t + 1)) = \min_i f(\mathbf{x}_i(t + 1))$
  can strictly exceed $f(\mathbf{x}^*(t))$ with positive probability and the time-improvement
  condition `(C3)` fails.
- **Counterexample and sharp formulation**: In `Papers/arxiv_2103_11113/ModifiedBAT.lean`, for
  every positive dimension $d$, cauldron size $n \ge 1$, frequency range $f_{\min} < f_{\max}$, and
  Gaussian variance $\sigma > 0$,
  `Papers.arxiv_2103_11113.postFilterMBAT_not_isTimeImproving` demonstrates on the compact domain
  $\mathcal{D} = [-1, 1]^d$ (`hypercubeBox d 1`) and continuous objective
  $f(\mathbf{x}) = \|\mathbf{x}\|_2^2$ (`sphereFun d`, whose unique global minimum $0$ lies in
  $\mathrm{int}(\mathcal{D})$) initialized at $\mathbf{X}_0 = \mathbf{0}, \mathbf{V}_0 = \mathbf{0}$
  that the post-step-3 trajectory (`postFilterMBATTrajectory`) violates `IsTimeImprovingSwarm`
  (`(C3)`) under `mBATMeasure`. The companion theorem
  `Papers.arxiv_2103_11113.postStep3PPBAT_not_isTimeImproving` establishes the same `(C3)`
  failure on the alternative literal reading where `` perturbs the output of step
  `3` (`postStep3PPBATTrajectory`, for arbitrary `r₀` and `rA`). Following the candidate-then-filter
  order used in the proof of Proposition 3.2 (`hmBATCandidate` followed by `batAcceptPos` in
  `hmBATStep` and `mBATStep` in `Papers/arxiv_2103_11113/BatDynamics.lean`) preserves `(C1)`–`(C3)`
  and establishes Proposition 3.2 (`Papers.arxiv_2103_11113.mBAT_ae_tendsto_sInf`).
