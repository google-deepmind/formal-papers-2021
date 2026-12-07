# On the Reception Process of Molecular Communication-Based Drug Delivery (`arXiv:2112.12485v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the queuing-theoretic molecular communication reception model and
admissible drug-release bounds from Roya Paridar, Nader Mokari, Eduard Jorswieck, and Mohammad
Reza Javan (*On the Reception Process of Molecular Communication-Based Drug Delivery*).

## Source & Attribution

- **Title**: *On the Reception Process of Molecular Communication-Based Drug Delivery*
- **Author(s)**: Roya Paridar, Nader Mokari, Eduard Jorswieck, Mohammad Reza Javan
- **Copyright**: Copyright © 2021 Roya Paridar, Nader Mokari, Eduard Jorswieck, Mohammad Reza Javan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12485 (`arXiv:2112.12485v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, algebraic derivations, integral and asymptotic evaluations, birth-death
stationary equations, release-rate bounds, and comparative monotonicity theorems from Sections II–V
and Appendix A of `Queuing_theory.tex` (`arXiv:2112.12485v1`) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical
simulation plots in Section V (Figs. 6–13) are not executed as numeric tables; instead, all
analytical monotonicity, positivity, asymptotic, and comparative inequalities underlying those
figures are proved symbolically for general positive parameters.

## Module Map

- `Papers/arxiv_2112_12485.lean`: top-level module export.
- `Papers/arxiv_2112_12485/Defs.lean`: core definitions (`bcskWaveform`,
  `diffusionImpulseResponse`, `diffusionConcentrationSum`, `diffusionConcentration`, `enterRate`,
  `mm11StationaryZero`, `mm11StationaryOne`, `rejectionProb`, `rejectionRate`,
  `activeOnlyRejectionRate`, `mmNrNmUnbindingRate`, `mmNrNmRejectionRate`, `mmNrNmDeathRate`,
  `receptionSpaceVolume`, `receptionCapacity`, `occupancyFactor`, `effectiveConcentration`,
  `minReleaseRate`, `noRejectionMinReleaseRate`, `maxReleaseRate`, `IsAdmissibleReleaseRate`,
  `rejectionRateActive`, `rejectionRateOther`) and unfolding/simplification API.
- `Papers/arxiv_2112_12485/DiffusionChannel.lean`: BCSK waveform periodicity and bounds
  (Section II); FTC integral evaluation of the 3D diffusion impulse response via
  `TauCeti.Real.erfc`, positivity, steady-state limit $\lambda$, and monotonicity in $Q$ and $R$
  (Section III.B.1).
- `Papers/arxiv_2112_12485/QueuingModel.lean`: $M/M/1/1$ detailed balance, uniqueness, flow
  conservation, and closed-form quadratic rejection rate $\gamma$ (Section III.B.2);
  $M/M/N_r/N_m$ triangular sums, monotonicity in occupancy state $i$ and receptor count $N_r$, and
  normalized stationary distribution (Sections III.A, III.B.4, V.C); spherical-shell volume
  packing and Binomial-to-Poisson arrival limit (Section III.C); Appendix A small-$\Delta t$
  exponential unbinding Taylor asymptotics.
- `Papers/arxiv_2112_12485/ReleaseBounds.lean`: occupancy-concentration inversion, feasibility
  ceiling $f < K^+/(K^+ + 1)$, equivalence between coupled occupancy targets and the lower release
  bound $Q_{\min}/\Delta t$, capacity upper bound $Q_{\max}/\Delta t$, and admissible dosage
  interval characterization (Section IV).
- `Papers/arxiv_2112_12485/ParameterAnalysis.lean`: monotonicity and large-$\mu$ limit of
  $\gamma$, comparison $\gamma \ge \gamma'$ and growth of $\gamma - \gamma'$ in $\lambda$,
  monotonicity of $Q_{\min}/\Delta t$ and $Q_{\max}/\Delta t$ in $R$ and $f$, interval narrowing
  in $f$, strict comparison $Q_{\min} > Q^{[28]}_{\min}$, and decomposition $\gamma = \gamma_a +
  \gamma_b$ (Section V).
- `## Formalization Notes`: source discrepancy notes.
