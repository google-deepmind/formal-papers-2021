# Modeling the interplay between seasonal flu outcomes and individual vaccination decisions (`arXiv:2101.07926v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the coupled seasonal influenza SIR and behavioral vaccination decision model from Irena Papst, Kevin P. O'Keeffe, and Steven H. Strogatz, *Modeling the interplay between seasonal flu outcomes and individual vaccination decisions* (`arXiv:2101.07926v1`).

## Scope

All definitions, intermediate lemmas, main dynamical theorems, and concrete parameter witnesses in `Papers.arxiv_2101_07926` (and the supporting Kermack–McKendrick SIR leaf `PaperLib.Analysis.ODE.KermackMcKendrick`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the Appendix (`r = 0`), the characterization of Region I (asymptotic convergence to $p^* = 1/(2 - s) < p_{\mathrm{crit}}$) requires the one-step non-overshoot guard $p_1 = G_{\mathcal{R}_0, 0, s}(p_0) < p_{\mathrm{crit}}$ in addition to $p_0 < p_{\mathrm{crit}}$ and $s < s_{\mathrm{crit}}$; for the paper's baseline $\mathcal{R}_0 = 1.4$ (`7 / 5`), this guard holds automatically whenever $p_0 < p_{\mathrm{crit}}$ and $s < s_{\mathrm{crit}}$, whereas for larger $\mathcal{R}_0$ (such as $\mathcal{R}_0 = 2, s = 13/20, p_0 = 0$) the first epidemic springs coverage into $[p_{\mathrm{crit}}, 1]$. See `## Formalization Notes` for the exact details and formal witness.

Numerical parameter-plane heatmaps and time-series plots in Figures 2–6 are represented via exact analytical region criteria and verified rational parameter witnesses rather than floating-point plotting routines.

## Module Map

- [`Papers/arxiv_2101_07926.lean`](Papers/arxiv_2101_07926/): Root umbrella re-exporting all paper modules.
- [`Papers/arxiv_2101_07926/DecisionModel.lean`](Papers/arxiv_2101_07926/DecisionModel.lean):
  - Decision-tree seven-leaf outcome partition (`decisionTree_prob_sum_eq_one`, `decisionTree_vaccinate_eq`; Section 2 & Figure 1).
  - Effective reproduction number `effectiveReproduction` ($\mathcal{R}_{\mathrm{eff}} = \mathcal{R}_0(1 - sp)$) and critical vaccination threshold `herdImmunityThreshold` ($p_{\mathrm{crit}} = s^{-1}(1 - \mathcal{R}_0^{-1})$; Section 3.3).
  - Susceptible attack fraction `infectedSusceptibleFrac` ($f(\phi(sp)) = \phi(sp)/(1 - sp)$ for $sp < 1$, continuously extended by $0$ at $sp = 1$) and discrete vaccination map `vaccinationMap` ($G_{\mathcal{R}_0, r, s}$; Section 3.5, Equations (3.7)–(3.8)).
  - Continuity on $[0, 1]$, forward invariance of $[0, 1]$ (`vaccinationMap_mem_unitInterval`, `vaccinationOrbit_mem_unitInterval`), and fixed-point residual decompositions (`vaccinationMap_sub_self`, `vaccinationMap_zero_cost_sub_self`; Appendix Equations (A1)–(A3)).
- [`Papers/arxiv_2101_07926/PositiveCost.lean`](Papers/arxiv_2101_07926/PositiveCost.lean):
  - Impossibility of lasting herd immunity for $r \in (0, 1]$: absence of fixed points in $[p_{\mathrm{crit}}, 1]$ (`no_fixedPoint_ge_herdImmunityThreshold`), exact $(1 - r)^m$ geometric decay inside $[p_{\mathrm{crit}}, 1]$ (`herdImmunity_consecutive_decay`), finite-time exit below $p_{\mathrm{crit}}$ (`exists_drop_below_herdImmunityThreshold`), and sub-threshold bound on any convergent trajectory (`tendsto_vaccinationOrbit_lt_herdImmunityThreshold`).
  - Existence and uniqueness of the sub-threshold period-1 fixed point in $(0, \min(1, p_{\mathrm{crit}}))$ (`existsUnique_fixedPoint_positive_cost`, `fixedPoint_positive_cost_bounds`, `existsUnique_fixedPoint_zero_efficacy`; Region I, Figure 2).
  - Existence of biennial period-2 oscillations $(p_1^*, p_2^*)$ straddling $p_{\mathrm{crit}}$ under one-step overshoot (`exists_periodTwo_oscillation_of_overshoot`; Region II, Figure 2) and concrete witness at $\mathcal{R}_0 = 7/5, r = 11/20, s = 9/10$ (`fig3_overshoot_and_periodTwo_witness`; Figure 3).
  - Arbitrarily long transient residence above $p_{\mathrm{crit}}$ as $r \to 0^+$ (`transient_herdImmunity_length_arbitrarily_long`; Figure 4).
- [`Papers/arxiv_2101_07926/NoCostCriteria.lean`](Papers/arxiv_2101_07926/NoCostCriteria.lean):
  - Fixed-point classification for $r = 0$ (`vaccinationMap_zero_cost_fixedPoint_iff`), invariant fixed-point interval $[p_{\mathrm{crit}}, 1]$ (`herdImmunityInterval_fixed_and_trapped`), $p^* = 1/(2 - s)$, and critical vaccine efficacy $s_{\mathrm{crit}} = 1 - 1/(2\mathcal{R}_0 - 1)$ (Appendix Equations (A3)–(A7)).
  - Immediate herd immunity in Region II (`regionII_stays_at_initial`) and one-step springboard overvaccination in Region III (`regionIII_springboard_herdImmunity`).
  - Global monotone convergence $p_n \uparrow p_{\mathrm{crit}}$ in Region IV (`regionIV_monotone_tendsto_herdImmunityThreshold`) via strict antitonicity of $f \mapsto \frac{-\ln(1-f)-f}{f^2}(1 - (2-s)f)$.
  - Global convergence $p_n \to p^*$ in Region I (`regionI_tendsto_subthresholdFixedPoint`), unconditional specialization at $\mathcal{R}_0 = 7/5$ (`regionI_seven_fifths_unconditional`; Figure 5), Figure 6 trajectory witnesses (`fig6_springboard_and_optimal_witness`), and the $\mathcal{R}_0 = 2, s = 13/20, p_0 = 0$ counterexample (`appendix_regionI_overshoot_counterexample`).
- `## Formalization Notes`: Documentation of the Appendix Region I basin-of-attraction boundary condition.

## Formalization Notes

Reference source: `Papst_etal_2021_flu-vaccine-decisions.tex` (`arXiv:2101.07926v1`).

### 1. Basin of Attraction of $p^*$ in Region I for Costless Vaccination ($r = 0$, Appendix)

- **Compiled location**: `Papst_etal_2021_flu-vaccine-decisions.tex`, Appendix (*Analytical criteria for long-term behavior in model with no cost ($r = 0$)*), paragraph starting *"Numerical simulations suggest that $p^*$ is stable..."* (line 297).
- **Statement in source**: When $r = 0$ and $s < s_{\mathrm{crit}} = 1 - 1/(2\mathcal{R}_0 - 1)$, the sub-threshold fixed point $p^* = 1/(2 - s)$ is stated to have basin of attraction $[0, p_{\mathrm{crit}})$, and Region I is characterized as all $(p_0, s)$ satisfying $p_0 < p_{\mathrm{crit}}$ and $s < s_{\mathrm{crit}}$, with trajectories remaining below $p_{\mathrm{crit}}$ for all $n \ge 0$ and converging to $p^*$.
- **Note**: For general $\mathcal{R}_0 > 1$, the inequalities $p_0 < p_{\mathrm{crit}}$ and $s < s_{\mathrm{crit}}$ alone do not prevent the first epidemic from propelling $p_1 = G_{\mathcal{R}_0, 0, s}(p_0)$ into the invariant herd-immunity interval $[p_{\mathrm{crit}}, 1]$ (Region III). Specifically, whenever $\phi(0) > \frac{2\mathcal{R}_0 - 1}{2\mathcal{R}_0}$ (which occurs for $\mathcal{R}_0$ sufficiently large, e.g., $\mathcal{R}_0 = 2$), choosing $s < s_{\mathrm{crit}}$ sufficiently close to $s_{\mathrm{crit}}$ and $p_0$ sufficiently close to $0$ yields $p_1 \ge p_{\mathrm{crit}}$, so the trajectory enters $[p_{\mathrm{crit}}, 1]$ at $n = 1$ and remains fixed at $p_1 > p_{\mathrm{crit}}$ rather than converging to $p^*$.
- **Counterexample (`appendix_regionI_overshoot_counterexample` in `Papers/arxiv_2101_07926/NoCostCriteria.lean`)**: Take $\mathcal{R}_0 = 2$, $r = 0$, $s = 13/20$, and $p_0 = 0$. Here
  $$p_{\mathrm{crit}} = \frac{1}{s}\left(1 - \frac{1}{\mathcal{R}_0}\right) = \frac{10}{13}, \qquad s_{\mathrm{crit}} = 1 - \frac{1}{2\mathcal{R}_0 - 1} = \frac{2}{3}, \qquad p^* = \frac{1}{2 - s} = \frac{20}{27},$$
  so $p_0 = 0 < 10/13 = p_{\mathrm{crit}}$ and $s = 13/20 < 2/3 = s_{\mathrm{crit}}$. However, $p_1 = G_{2, 0, 13/20}(0) = \phi(0) = 1 + \frac{1}{2}W_0(-2e^{-2}) > 39/50 > 10/13 = p_{\mathrm{crit}}$, so $p_n = p_1 > p_{\mathrm{crit}}$ for all $n \ge 1$ and $p_n \not\to p^*$.
- **Repair (`regionI_tendsto_subthresholdFixedPoint` and `regionI_seven_fifths_unconditional` in `Papers/arxiv_2101_07926/NoCostCriteria.lean`)**: Adding the one-step non-overshoot guard $p_1 = G_{\mathcal{R}_0, 0, s}(p_0) < p_{\mathrm{crit}}$ (matching the symmetric guard already stated by the authors for Region IV in the following paragraph, line 299) yields the exact characterization of Region I for all $\mathcal{R}_0 > 1$: every trajectory with $p_0 < p_{\mathrm{crit}}$, $s < s_{\mathrm{crit}}$, and $p_1 < p_{\mathrm{crit}}$ satisfies $p_n < p_{\mathrm{crit}}$ for all $n \ge 0$ and converges to $p^* = 1/(2 - s)$ as $n \to \infty$. Moreover, for the paper's seasonal influenza parameter $\mathcal{R}_0 = 1.4$ (`7 / 5`, Figure 5), $\phi(0) < 3/5 < 9/14 < p_{\mathrm{crit}}$ holds for every $s \in (0, s_{\mathrm{crit}})$, so $p_1 < p_{\mathrm{crit}}$ holds automatically whenever $p_0 < p_{\mathrm{crit}}$ and $s < s_{\mathrm{crit}}$.

## Source & Attribution

- **Title**: Modeling the interplay between seasonal flu outcomes and individual vaccination decisions
- **Authors / Creators**: Irena Papst, Kevin P. O'Keeffe, Steven H. Strogatz
- **Source**: [https://arxiv.org/abs/2101.07926](https://arxiv.org/abs/2101.07926) (`arXiv:2101.07926v1`, submitted 2021-01-19)
- **Copyright**: Copyright © 2021 Irena Papst, Kevin P. O'Keeffe, Steven H. Strogatz (the authors)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Distributed under `CC BY 4.0` without warranties of any kind (see `CC BY 4.0` Section 5 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arXiv:2101.07926v1`). Mathematical definitions, propositions, and proofs were translated and formalized in Lean 4; no endorsement by the original authors is implied.
