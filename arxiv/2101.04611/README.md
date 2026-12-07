# Directed Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms (`arXiv:2101.04611v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the directed hybrid random network (HRN) model, degree growth rates,
almost-sure martingale asymptotics, stationary exponential-mixed negative binomial degree
distributions, likelihood/score parameter estimation, Metropolis–Hastings detailed balance, and
five-scenario real-data extensions from Tiandong Wang and Panpan Zhang (`arXiv:2101.04611v2`),
verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Directed Hybrid Random Networks Mixing Preferential Attachment with Uniform Attachment Mechanisms*
- **Author(s)**: Tiandong Wang, Panpan Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.04611 (`arXiv:2101.04611v2`); arXiv cs.SI (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, model dynamics, main theorems (Theorems 1–3 and Appendices A–C),
  exact and approximate maximum-likelihood / score equations, Metropolis–Hastings detailed balance,
  and the five-scenario real-data model extension from `HRN-arxiv.tex`
  (`arXiv:2101.04611v2`) are formalized in `Papers.arxiv_2101_04611` under standard Lean axioms.
- Empirical numerical simulations, Nelder–Mead optimization trajectories, and external KONECT
  network data files in Sections 5–6 are empirical studies rather than mathematical theorems; the
  corresponding parameter tuples and five-scenario likelihood/score equations are instantiated and
  verified formally.
- Six formula, filtration, or convention adjustments in `arXiv:2101.04611v2` (along with the
  non-degeneracy boundary conditions for Theorems 1–3) are resolved and witnessed formally under
  `## Formalization Notes` below.

## Formalization Notes

1. **Scenario weights in the stationary out-degree distribution (`Section 3.3`, Equation (9))**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 3.3 (Theorem 3), Equation (9), lines 502–509.
   - *Mathematical detail*: Equation (9) prints
     $$\tilde{\psi}_m^{\mathrm{out}} = \alpha\,\mathbb{P}\!\left(\mathrm{NB}\!\left(\tilde{\delta}_{\mathrm{out}}, e^{-T_{\mathrm{out}}}\right) = m\right) + \gamma\,\mathbb{P}\!\left(1 + \mathrm{NB}\!\left(1 + \tilde{\delta}_{\mathrm{out}}, e^{-T_{\mathrm{out}}}\right) = m\right),$$
     placing $\alpha$ on the zero-initial-degree term and $\gamma$ on the unit-initial-degree term.
     Under the evolutionary rules in Section 2 (lines 223–226 and 287–330), a
     newcomer added under Scenario 1 ($\alpha$) adds an edge from the newcomer to an existing node
     and therefore begins with out-degree $1$ (and in-degree $0$), whereas a newcomer added under
     Scenario 3 ($\gamma$) adds an edge from an existing node to the newcomer and begins with
     out-degree $0$ (and in-degree $1$). Edge reversal (`HRNState.reverse` / `HRNParams.swapInOut`)
     exchanges in-degrees and out-degrees while swapping $\alpha \leftrightarrow \gamma$ and
     $\delta_{\mathrm{in}} \leftrightarrow \delta_{\mathrm{out}}$, so the stationary out-degree
     proportions carry $\gamma$ on $\mathrm{NB}(\tilde{\delta}_{\mathrm{out}}, e^{-T_{\mathrm{out}}})$
     and $\alpha$ on $1 + \mathrm{NB}(1 + \tilde{\delta}_{\mathrm{out}}, e^{-T_{\mathrm{out}}})$.
   - *Formalization*: In [LimitDistribution.lean](Papers/arxiv_2101_04611/LimitDistribution.lean),
     `Papers.arxiv_2101_04611.limitDegreeProbOut` implements the repaired formula satisfying
     `limitDegreeProbOut_eq_swapInOut` and unit mean `tsum_natCast_mul_limitDegreeProbOut`, and
     `Papers.arxiv_2101_04611.thm_degnum` in [DegreeCounts.lean](Papers/arxiv_2101_04611/DegreeCounts.lean) proves
     convergence in probability to `limitDegreeProbOut`. Meanwhile,
     `Papers.arxiv_2101_04611.limitDegreeProbOutPrinted` records the verbatim printed formula,
     `limitDegreeProbOutPrinted_zero_sub_limitDegreeProbOut_zero` computes the exact difference at
     $m = 0$, `limitDegreeProbOutPrinted_zero_ne_limitDegreeProbOut_zero` proves strict inequality,
     `tsum_natCast_mul_limitDegreeProbOutPrinted` and
     `tsum_natCast_mul_limitDegreeProbOutPrinted_ne_one` prove that its first moment equals
     $1 + (\gamma - \alpha)\lambda_{\mathrm{out}} / (\lambda_{\mathrm{out}} - 1) \ne 1$ whenever
     $\alpha \ne \gamma$ ($p > 0$, $\beta + \gamma > 0$, $\beta < 1$),
     `limitDegreeProbOutPrinted_table1Config2_ne` witnesses both failures on the Table 1
     configuration `table1Config2` ($(\alpha, \beta, \gamma, p, \delta_{\mathrm{in}},
     \delta_{\mathrm{out}}) = (0.8, 0.1, 0.1, 0.8, 1.3, 0.7)$, line 917), and
     `not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_zero` /
     `not_tendstoInMeasure_outDegCount_div_limitDegreeProbOutPrinted_table1Config2` refute
     convergence in probability of $N_0^{\mathrm{out}}(n)/n$ to `limitDegreeProbOutPrinted θ 0`.

2. **Summation limits in the log-likelihood (`Section 4.1`)**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 4.1, lines 588–590.
   - *Mathematical detail*: While the product likelihood $L(\bm{\theta} \mid \mathbf{E})$ on lines
     562–580 runs over all $k = 1, \dots, n$ in every factor, the expanded log-likelihood on lines
     588–590 prints $\sum_{k=1}^{n-1} \mathbb{I}_{\{J_k = 2\}}$ and
     $\sum_{k=2}^{n} \mathbb{I}_{\{J_k = 3\}}$, omitting step $k = n$ in Scenario 2 and step
     $k = 1$ in Scenario 3.
   - *Formalization*: In [Estimation.lean](Papers/arxiv_2101_04611/Estimation.lean), `Papers.arxiv_2101_04611.hrnLogLikelihood`
     sums over all $n$ transitions (`k ∈ Finset.range n`) and satisfies
     `exp_hrnLogLikelihood_eq_hrnLikelihood`, whereas
     `Papers.arxiv_2101_04611.hrnLogLikelihoodPrinted` records the verbatim printed limits,
     `hrnLogLikelihood_sub_printed` proves that for every $n \ge 1$ the difference equals
     $\mathbb{I}_{\{J_n = 2\}}\log \beta + \mathbb{I}_{\{J_1 = 3\}}\log(1 - \alpha - \beta)$,
     `hrnLogLikelihoodPrinted_ne_of_sc2` establishes strict inequality when $0 < \beta < 1$,
     $J_n = 2$, and $J_1 \ne 3$, and `exp_hrnLogLikelihoodPrinted_benchmarkParams_ne` exhibits a
     valid one-step `IsHRNTraj` trajectory under `benchmarkParams` where
     $\exp(\log L_{\mathrm{printed}}) \ne L$.

3. **Factor of $1/p$ in the denominator of $R_{\mathrm{in}}(n)$ (`Section 4.1`)**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 4.1, lines 680, 689, and 692.
   - *Mathematical detail*: After factoring $1/p$ out of the leading sum in the $\delta_{\mathrm{in}}$
     score function (lines 671–674), lines 680, 689, and 692 drop the factor $1/p$ on
     $(1 - p)k / |V_{k-1}|$ in the denominator (while line 687 keeps $((1 - p)/p)$ in the
     numerator). Omitting $1/p$ in $R_{\mathrm{in}}(n)$ invalidates the lines 671–674 score
     decomposition whenever $0 < p < 1$, whereas the line 692 upper bound remains valid for
     $0 < p \le 1$ because $(1 - p) \le (1 - p)/p$.
   - *Formalization*: In [ScoreEquations.lean](Papers/arxiv_2101_04611/ScoreEquations.lean),
     `Papers.arxiv_2101_04611.scoreRemainderIn` includes the factored denominator
     $\delta_{\mathrm{in}}/p + ((1 - p)/p)((k + 1)/|V_k|)$, establishing both
     `scoreDeltaIn_fst_eq` and `scoreRemainderIn_abs_le` (as well as
     `scoreRemainderIn_div_tendsto_zero_ae`). Meanwhile,
     `Papers.arxiv_2101_04611.scoreRemainderInPrinted` records the verbatim line 680 expression,
     `scoreRemainderIn_sub_printed` computes their exact difference, and
     `scoreRemainderInPrinted_decomposition_ne` exhibits a valid `IsHRNTraj` trajectory at $n = 1$
     under `benchmarkParams` refuting the lines 671–674 identity with `scoreRemainderInPrinted`.

4. **Missing factor of $p$ in the approximate score equations (`Section 4.1`, Equations (13) and (14))**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 4.1, lines 699–732, Equations (13) (line 709) and (14) (line 719).
   - *Mathematical detail*: When passing from the score decomposition on lines 671–675 to the
     approximate score equation on lines 699–705 by dropping the leading $1/p$ prefactor on the
     left-hand side without multiplying the right-hand side by $p$, Equations (13) and (14) omit
     the factor $p$ on the second right-hand terms
     $\frac{(\alpha+\beta)(1-\beta)}{1+\delta_{\mathrm{in}}(1-\beta)}$ and
     $\frac{(\beta+\gamma)(1-\beta)}{1+\delta_{\mathrm{out}}(1-\beta)}$. Substituting those
     missing-$p$ equations into the approximate $p$-score equation on lines 725–732 yields
     $-(1 - p)(1 + \beta)/p^2 = 0$ and artificially forces $p = 1$, whereas retaining the factor $p$
     causes the approximate $p$-score equation to vanish identically (`0 = 0`) for all
     $\bm{\theta}$ with $p > 0$ and $\beta < 1$.
   - *Formalization*: In [ApproxScore.lean](Papers/arxiv_2101_04611/ApproxScore.lean),
     `Papers.arxiv_2101_04611.approxScoreDeltaIn` and
     `Papers.arxiv_2101_04611.approxScoreDeltaOut` retain the factor $p$ and converge in
     probability to $0$ (`tendstoInMeasure_approxScoreDeltaIn_zero`,
     `tendstoInMeasure_approxScoreDeltaOut_zero`), and `approxScoreP_eq_zero_of_approxScoreEqs`
     proves that `approxScoreP` vanishes identically under the corrected system. Conversely,
     `Papers.arxiv_2101_04611.approxScoreDeltaInPrinted` and
     `Papers.arxiv_2101_04611.approxScoreDeltaOutPrinted` record the verbatim printed residuals,
     `not_tendstoInMeasure_approxScoreDeltaInPrinted_zero` and
     `not_tendstoInMeasure_approxScoreDeltaInPrinted_benchmarkParams_zero` refute convergence in
     probability to $0$ for $0 < p < 1$, and `approxScoreP_eq_neg_one_sub_p_mul_of_printed` /
     `approxScoreP_eq_of_printedApproxScoreEqs` verify the $p = 1$ collapse of the printed system.

5. **Non-degeneracy parameters in Theorems 1–3 (`Section 3`, `p > 0`, `β < 1`, `α + β > 0`, `β + γ > 0`)**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 3, Theorems 1–3 (lines 380–512).
   - *Mathematical detail*: Theorems 1–3 implicitly assume non-degenerate hybrid attachment (`p > 0`,
     $\beta < 1$, and $\alpha + \beta > 0$ / $\beta + \gamma > 0$ for the respective exponential
     mixing rates $\lambda_{\mathrm{in}}, \lambda_{\mathrm{out}}$); in particular, at pure uniform
     attachment $p = 0$ with $\beta < 1$ and $\alpha + \beta > 0$, $C_1 = 0$ whereas
     $\mathbb{E}[D_1^{\mathrm{in}}(n)] \sim \frac{\alpha + \beta}{1 - \beta} \log n$ grows
     logarithmically rather than staying bounded. These non-degeneracy assumptions are stated
     explicitly on `thm_focus`, `thm_mtg`, and `thm_degnum` and witnessed unconditionally on
     `benchmarkParams` in [Witnesses.lean](Papers/arxiv_2101_04611/Witnesses.lean).

6. **Filtration for the stopped degree submartingales (`Section 3.2`, Equations (6) and (7))**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 3.2, Equations (6)–(7), lines 410–429.
   - *Mathematical detail*: Equations (6)–(7) define the stopped processes
     $$M_{n+1}^{\mathrm{in}} := \frac{D_i^{\mathrm{in}}(S_i + n + 1) + \delta_{\mathrm{in}}}{\prod_{k=0}^{n}\left(1 + \frac{p(\alpha + \beta)}{S_i + k + 1 + \delta_{\mathrm{in}}|V_{S_i + k}|}\right)}, \qquad M_{n+1}^{\mathrm{out}} := \frac{D_i^{\mathrm{out}}(S_i + n + 1) + \delta_{\mathrm{out}}}{\prod_{k=0}^{n}\left(1 + \frac{p(\beta + \gamma)}{S_i + k + 1 + \delta_{\mathrm{out}}|V_{S_i + k}|}\right)},$$
     indexed from the vertex-creation stopping time $S_i := \inf\{n \ge 0 : |V_n| = i\}$, and
     describe them on lines 417–418 as sub-martingales with respect to $(\mathcal{F}_n)_{n \ge 0}$.
     For any vertex $i \ge 2$, however, $S_i \ge i - 1$ is random and $D_i^{\mathrm{in}}(S_i + n)$
     is not $\mathcal{F}_n$-measurable; rather, matching Appendices A and B, the submartingale
     property holds with respect to the birth-shifted stopping-time filtration
     $(\mathcal{F}_{S_i + n})_{n \ge 0}$.
   - *Formalization*: In [MartingaleConvergence.lean](Papers/arxiv_2101_04611/MartingaleConvergence.lean),
     `Papers.arxiv_2101_04611.birthShiftedFiltration i` constructs the stopped filtration
     $(\mathcal{F}_{S_i + n})_{n \ge 0}$ via `isStoppingTime_birthTime_add i n`, and
     `submartingale_stoppedInDegSubmartingale` / `submartingale_stoppedOutDegSubmartingale` prove
     that `stoppedInDegSubmartingale θ i` and `stoppedOutDegSubmartingale θ i` are submartingales
     with respect to `birthShiftedFiltration i` (with `ae_tendsto_stoppedInDegSubmartingale` and
     `ae_tendsto_stoppedOutDegSubmartingale` establishing their almost-sure convergence).

7. **Metropolis–Hastings proposal ratio and flat-prior convention (`Section 4.2`)**:
   - *Source location*: `HRN-arxiv.tex` (`arXiv:2101.04611v2`),
     Section 4.2, lines 806–833.
   - *Mathematical detail*: Lines 808–809 state that "the likelihood function
     $L(\bm{\theta} \mid \mathbf{E})$ is the posterior distribution of $\bm{\theta}$" (omitting the
     prior density $\pi(\bm{\theta}; \bm{\psi})$ introduced on lines 806–808), which is valid up to
     normalization under a flat (non-informative) prior on the constrained parameter domain. In
     addition, after defining $Q(\bm{\theta}^{\mathrm{prop}} \mid \bm{\theta}^{(t)})$ as the
     proposal density governing the transition from current state $\bm{\theta}^{(t)}$ to candidate
     $\bm{\theta}^{\mathrm{prop}}$ (lines 816–819), lines 824–828 write the general acceptance
     rate with the proposal ratio inverted as
     $$a(\bm{\theta}^{\mathrm{prop}} \mid \bm{\theta}^{(t)}) = \min\left\{\frac{L(\bm{\theta}^{\mathrm{prop}} \mid \mathbf{E})\,Q(\bm{\theta}^{\mathrm{prop}} \mid \bm{\theta}^{(t)})}{L(\bm{\theta}^{(t)} \mid \mathbf{E})\,Q(\bm{\theta}^{(t)} \mid \bm{\theta}^{\mathrm{prop}})}, 1\right\}.$$
     Detailed balance for a general (possibly asymmetric) proposal requires the reverse-transition
     density in the numerator and the forward-transition density in the denominator, together with
     the explicit prior factor:
     $$a(\bm{\theta}' \mid \bm{\theta}) = \min\left\{\frac{\pi(\bm{\theta}')\,L(\bm{\theta}' \mid \mathbf{E})\,Q(\bm{\theta} \mid \bm{\theta}')}{\pi(\bm{\theta})\,L(\bm{\theta} \mid \mathbf{E})\,Q(\bm{\theta}' \mid \bm{\theta})}, 1\right\}.$$
     When $Q$ is symmetric ($Q(\bm{\theta}' \mid \bm{\theta}) = Q(\bm{\theta} \mid \bm{\theta}')$)
     and $\pi$ is flat, both forms reduce to $\min\{L(\bm{\theta}' \mid \mathbf{E}) /
     L(\bm{\theta} \mid \mathbf{E}), 1\}$.
   - *Formalization*: In [MCMC.lean](Papers/arxiv_2101_04611/MCMC.lean),
     `Papers.arxiv_2101_04611.mhAcceptanceRatio` and
     `Papers.arxiv_2101_04611.mhAcceptanceRatio5` implement the standard Hastings ratio
     `min ((target θ' * Q θ' θ) / (target θ * Q θ θ')) 1` (where `Q θ θ'` denotes the forward
     proposal density from `θ` to `θ'`), `mh_detailed_balance`, `mh_detailed_balance_posterior`,
     and `isReversible_hrnPosteriorMHKernel` / `invariant_hrnPosteriorMHKernel` establish detailed
     balance and posterior stationarity for any nonnegative measurable `prior` and `Q`, and
     `mhAcceptanceRatio_posterior_eq_sym` / `mhAcceptanceRatio_posterior_randomWalk_eq_sym` verify
     the reduction to `mhAcceptanceRatioSym` under explicit flat-prior and symmetric-proposal
     hypotheses.

## Module Map

- [Papers/arxiv-2101.04611.lean](Papers/arxiv_2101_04611/): root export module re-exporting all
  submodules in `Papers.arxiv_2101_04611`.
- [Model.lean](Papers/arxiv_2101_04611/Model.lean): directed multigraph state space `HRNState`, parameter space
  `HRNParams`, three-scenario one-step transition mechanism (`StepChoice`, `applyStep`,
  `hrnStepPMF`), homogeneous Markov path law `hrnPathLaw`, almost-sure trajectory invariants
  `IsHRNTraj`, and edge-reversal duality `hrnPathLaw_map_reverse` (Section 2).
- [VertexProcess.lean](Papers/arxiv_2101_04611/VertexProcess.lean): exact binomial law $|V_n| - 1 \sim \mathrm{Bin}(n, 1 - \beta)$,
  Chernoff concentration bounds, $O(n^{-2})$ and $O(n^{-1})$ inverse moments, almost-sure
  scaling limits, and vertex-creation stopping times $S_i$ (Sections 2–4, Appendices A–B).
- [ExpectedDegrees.lean](Papers/arxiv_2101_04611/ExpectedDegrees.lean): one-step conditional degree increments and uniform
  $O(n^{C_1})$ / $O(n^{C_2})$ upper bounds for expected in- and out-degrees (`thm_focus`,
  Theorem 1, Section 3.1 and Appendix A).
- [DegreeSubmartingales.lean](Papers/arxiv_2101_04611/DegreeSubmartingales.lean): deterministic-time normalizing product
  scales (`prodScaleIn`, `prodScaleOut`) and normalized in-degree submartingale
  `inDegSubmartingale`, uniform $L^1$ bound, and almost-sure martingale convergence (Section 3.2
  and Appendix B).
- [MartingaleConvergence.lean](Papers/arxiv_2101_04611/MartingaleConvergence.lean): stopped submartingales
  `stoppedInDegSubmartingale` and `stoppedOutDegSubmartingale` along `birthShiftedFiltration`,
  almost-sure product-scale asymptotics, and almost-sure convergence
  $(D_i^{\mathrm{in}}(n)/n^{C_1}, D_i^{\mathrm{out}}(n)/n^{C_2}) \to (\zeta_i, \xi_i)$
  (`thm_mtg`, Theorem 2, Section 3.2 and Appendix B).
- [LimitDistribution.lean](Papers/arxiv_2101_04611/LimitDistribution.lean): exponential-mixed negative binomial law
  `expMixedNBMeasure`, negative binomial probability-generating function, stationary degree
  proportions `limitDegreeProbIn` and `limitDegreeProbOut`, master recurrences, unit-mean
  identities, and the pure preferential-attachment correspondence `purePAParams` /
  `hrnPathLaw_eq_purePAParams_of_beta_zero` (Theorem 3, Section 3.3).
- [ExpectedDegreeCounts.lean](Papers/arxiv_2101_04611/ExpectedDegreeCounts.lean): one-step conditional expectation
  recurrence and $O_m(n^{-1/2})$ convergence $\mathbb{E}[N_m^{\mathrm{in}}(n)]/n \to
  \tilde{\psi}_m^{\mathrm{in}}$ and $\mathbb{E}[N_m^{\mathrm{out}}(n)]/n \to
  \tilde{\psi}_m^{\mathrm{out}}$ (Section 3.3 and Appendix C).
- [CoupledSampler.lean](Papers/arxiv_2101_04611/CoupledSampler.lean): uniform-$[0, 1)$ interval samplers (`uniform01`,
  `coupledSample`), atom-level coupling `coupledInAtom` for in-attachment choices, and joint
  one-step sampler `pairStepSampler` (Section 3.3 and Appendix C).
- [DegreeCoupling.lean](Papers/arxiv_2101_04611/DegreeCoupling.lean): Markovian path coupling (`runPair`) establishing
  the uniform $O(\log(n + 2))$ conditional expected degree-count sensitivity bound across
  one-step transitions (Section 3.3 and Appendix C).
- [DegreeCounts.lean](Papers/arxiv_2101_04611/DegreeCounts.lean): bounded martingale differences, variance bound for
  $N_m^{\mathrm{in}}(n)$, and convergence in probability $N_m^{\mathrm{in}}(n)/n \to_p
  \tilde{\psi}_m^{\mathrm{in}}$ and $N_m^{\mathrm{out}}(n)/n \to_p
  \tilde{\psi}_m^{\mathrm{out}}$ (`thm_degnum`, Theorem 3, Section 3.3 and Appendix C).
- [Estimation.lean](Papers/arxiv_2101_04611/Estimation.lean): exact path likelihood and log-likelihood, closed-form MLEs
  $(\hat{\alpha}^{\mathrm{MLE}}, \hat{\beta}^{\mathrm{MLE}}, \hat{\gamma}^{\mathrm{MLE}})$,
  global likelihood maximality, and almost-sure strong consistency (Section 4.1).
- [ScoreEquations.lean](Papers/arxiv_2101_04611/ScoreEquations.lean): exact score functions for
  $(\delta_{\mathrm{in}}, \delta_{\mathrm{out}}, p)$, remainder $R_{\mathrm{in}}(n)$ score
  decomposition and Cesàro convergence, and finite-$n$ degree-tail telescoping identities
  (Section 4.1).
- [ApproxScore.lean](Papers/arxiv_2101_04611/ApproxScore.lean): degree-tail approximate score equations for
  $(\delta_{\mathrm{in}}, \delta_{\mathrm{out}}, p)$, convergence in probability of the corrected
  residuals, non-convergence of the printed missing-$p$ equations, and analysis of the $p = 1$
  collapse (Section 4.1).
- [RealData.lean](Papers/arxiv_2101_04611/RealData.lean): five-scenario real-data HRN extension ($J_n \in \{1, \dots, 5\}$),
  exact likelihood and closed-form scenario MLEs, strong consistency, score invariance under
  Scenarios 4–5, and Dutch Wikipedia talk (`wikiParams5`, `wikiPAParams5`) and Facebook wall post
  (`fbParams5`) empirical estimates (Section 6).
- [MCMC.lean](Papers/arxiv_2101_04611/MCMC.lean): Metropolis–Hastings acceptance ratios, symmetric random-walk reduction,
  pointwise detailed balance, canonical `ProbabilityTheory.mhKernel` bridge with posterior
  reversibility/stationarity, five-scenario MCMC, and non-degenerate witnesses (Sections 4.2 and 6).
- [Witnesses.lean](Papers/arxiv_2101_04611/Witnesses.lean): canonical `DirectedMultigraph` bridge and unconditional,
  non-degenerate joint-hypothesis witnesses for Theorems 1–3 and the five-scenario trajectory
  (Sections 2, 3, and 5).
