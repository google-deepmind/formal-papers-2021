# Mitigating Long Queues and Waiting Times with Service Resetting

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Mitigating long queues and waiting times with service resetting* (`arXiv:2111.02097v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no new axioms or `sorry`s.

## Source & Attribution

- **Title**: *Mitigating long queues and waiting times with service resetting*
- **Author(s)**: Ofek Lauber Bonomo, Arnab Pal, Shlomi Reuveni
- **Copyright**: Copyright © 2021 Ofek Lauber Bonomo, Arnab Pal, Shlomi Reuveni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02097 (`arXiv:2111.02097v1`); DOI: https://doi.org/10.1093/pnasnexus/pgac070; PNAS Nexus, Volume 1, Issue 3, July 2022, pgac070
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections 2–7 and Appendix A of `arXiv:2111.02097v1` are formalized in `namespace Papers.arxiv_2111_02097` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on canonical queueing, special-function, and probability-distribution carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 2 & Appendix A (`Basic.lean`)**: tail-integral expectation formula via `ProbabilityTheory.survivalFun`, squared coefficient of variation `coeffVarSq`, Pollaczek–Khinchin mean queue length `mg1MeanQueueLength` and waiting/sojourn time formulas (using `ProbabilityTheory.mg1MeanWaitFormula`, `mg1MeanResponseTime`, `mg1TrafficIntensity`, `mg1StationaryWait`), strict monotonicity in utilization $\rho \in [0, 1)$ and $CV^2$, blowup as $\rho \to 1^-$, and $CV \lessgtr 1$ comparisons against $M/M/1$.
- **Section 3 & Appendix A (`GeneralRestart.lean`)**: general renewal equation `IsRestartRenewal`, conditioned Laplace transform, conditioned minimum densities, and first/second moment formulas via `ProbabilityTheory.cond`, product-measure completion and truncation identities, and an explicit i.i.d. renewal-series realization (`restartCycleCount`, `restartTotalTime`, `isRestartRenewal_of_iid`).
- **Section 4 & Appendix A.1 (`PoissonResetting.lean`)**: Poissonian resetting at rate $r > 0$ via `ProbabilityTheory.expMeasure`, Laplace-transform expressions for $\langle S_r \rangle$ and $\langle S_r^2 \rangle$ bridged to `IsRestartRenewal`, small-rate asymptotic expansion $\lim_{r \to 0^+} (\langle S_r \rangle - \langle S \rangle)/r = -\frac{\langle S \rangle^2}{2}(CV^2 - 1)$, beneficial ($CV^2 > 1$) and detrimental ($CV^2 < 1$) slow-resetting regimes, universal relation $CV_{r^*}^2 = 1$ at stationary points, and end-to-end queue-length reduction relative to the unrestarted $M/G/1$ queue.
- **Sections 5, 7 & Appendix A.2 (`SharpResetting.lean`)**: sharp (deterministic) resetting at period $\tau > 0$ bridged to `IsRestartRenewal`, truncated moment formulas via `ProbabilityTheory.survivalFun`, first-order stationarity condition, the universal fluctuation bound $CV_{\tau^*}^2 \le 1$ at any global minimum, mean and queue-length dominance over optimal Poissonian resetting via Fubini integration, and Kingman's $G/G/1$ heavy-traffic waiting-time comparisons via `ProbabilityTheory.kingmanWaitingApprox`.
- **Section 6 (`Examples.lean`)**: explicit evaluation on log-normal (`TauCeti.Probability.logNormalMeasure`, `TauCeti.Real.erfc`) and Pareto (`ProbabilityTheory.paretoMeasure`, `Real.upperIncompleteGamma`) service-time distributions, parameter determination from prescribed mean, moment divergence regimes, resetting moment formulas, Poissonian and sharp stationarity equations (including $\mathcal{S} = 0$ and $\mathcal{G} = \tau^*$), and concrete Pareto and sharp-resetting global-optimality witnesses.

Descriptive figures and numerical root-finding plots (Figures 1–7, e.g. numerical approximations $r^* \simeq 2.092$, $\tau^* \simeq 0.501$ for the inverse Gaussian illustration and numerical roots $r^* \simeq 0.885$, $\tau^* \simeq 0.857$, $r^* \simeq 0.034$, $\tau^* \simeq 1.990$ for log-normal and Pareto plots) are illustrative visualizations of the general analytical equations proved here.

## Modules

- `Papers/arxiv_2111_02097.lean`: root export module.
- `Papers/arxiv_2111_02097/Basic.lean`: survival function, $CV^2$, tail expectation, Pollaczek–Khinchin formulas and monotonicity.
- `Papers/arxiv_2111_02097/GeneralRestart.lean`: general renewal equation under restart, conditioned moments, product identities, and i.i.d. construction.
- `Papers/arxiv_2111_02097/PoissonResetting.lean`: Poissonian service resetting, small-$r$ expansion, $CV_{r^*} = 1$, and queue-length reduction.
- `Papers/arxiv_2111_02097/SharpResetting.lean`: sharp resetting, $CV_{\tau^*} \le 1$, Poissonian dominance, and Kingman's $G/G/1$ comparison.
- `Papers/arxiv_2111_02097/Examples.lean`: log-normal and Pareto service-time examples and intended-domain witnesses.
- `## Formalization Notes`: statement discrepancies (`None.`).
