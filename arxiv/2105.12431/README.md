# Dynamic Games of Social Distancing during an Epidemic: Analysis of Asymmetric Solutions (`arXiv:2105.12431v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuum-player epidemic social distancing dynamic game studied by Ioannis Kordonis, Athanasios-Rafail Lagos, and George P. Papavassilopoulos (`arXiv:2105.12431v1`, `dynamicGame_.tex`).

## Formalization Notes

Source: Ioannis Kordonis, Athanasios-Rafail Lagos, George P. Papavassilopoulos, *Dynamic Games of Social Distancing during an Epidemic: Analysis of Asymmetric Solutions*, `arXiv:2105.12431v1` (`dynamicGame_.tex`).

- **Corollary 2 (Section 4.2, equations (17)–(18))**: When the sorted upper-action fractions $\rho_{k_0} \le \dots \le \rho_{k_{N-1}}$ have ties ($\rho_{k_n} = \rho_{k_{n+1}}$), the corresponding canonical actions in equation (16) coincide ($\bar{v}^n = \bar{v}^{n+1}$). In that case, an unguarded single-term formula for $\mu(\{i \text{ of type } j : u^i = \bar{v}^n\})$ only captures one layer rather than the union of matching layers, and equation (18) would be ambiguous if $\bar{v}^n$ is matched to a single index. In the formalization, `type_action_measure_eq` and `reconstructDist` sum the layer masses over all $n$ with $\bar{v}^n = v^l$, while `type_canonicalAction_measure_eq` states the single-layer identity under the explicit non-duplication hypothesis `huniq` ($\bar{v}^m = \bar{v}^n \implies m = n$).
- **Appendix A.1 (equations (20)–(21))**: To establish global Lipschitz continuity of the $L^1([0, 1), \mathbb{R}^2)$ step vector field `satStepField` on the full Banach space (before $[0, 1]^2$-invariance is proved), the internal step field `satStepFun` clamps $(S^i, I^a)$ to $[0, 1]$ via `clampUnit`. Since every solution remains in $[0, 1]^2$ (`invariant_unit_simplex_of_isIndividualDynamicsSol`), `exists_isIndividualDynamicsSol` recovers an exact solution of the unmodified ODE system (1).

## Source & Attribution

- **Title**: *Dynamic Games of Social Distancing during an Epidemic: Analysis of Asymmetric Solutions*
- **Author(s)**: Ioannis Kordonis, Athanasios-Rafail Lagos, George P. Papavassilopoulos
- **Copyright**: Copyright © 2021 Ioannis Kordonis, Athanasios-Rafail Lagos, George P. Papavassilopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12431 (`arXiv:2105.12431v1`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theoretical definition, lemma, proposition, corollary, example, and proof in Sections 2–4 and Appendices A.1–A.7 of `arXiv:2105.12431v1` is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 & Appendix A.1**: standing Assumptions 1–5 (`GameParams`), concrete parameter instantiations from the paper's single-type and six-type parameter sets (`paperSymmetricParams`, `paperSixTypeParams`), continuous-time mean actions (`meanActionAt`, `ubarAt`), continuous-time player payoff (3) (`contPayoff`), equivalence with `playerCost` (`contPayoff_eq_playerCost`, `contPayoff_deviation_eq_playerCost`) and auxiliary cost $\tilde{J}^i$ (`isMinOn_playerCost_iff_isMinOn_auxCost`), terminal susceptible probability formula (`terminal_susceptible_eq`), strict infection positivity (`IfStep_pos`), and global existence, $[0, 1]^2$-invariance, and uniqueness of solutions to the continuum infection ODE system (`exists_isIndividualDynamicsSol`, `invariant_unit_simplex_of_isIndividualDynamicsSol`, `unique_isIndividualDynamicsSol`).
- **Section 3 & Appendices A.2–A.3**: Proposition 1 (i)–(v) on extreme bang-bang optimal controls $\tilde{U} = \{u_m, u_M\}^N$, equivalence with the 1-dimensional composite problem $\min_A \{-b^i e^{-A} + f(A)\}$, continuity/antitonicity/convexity/piecewise-affinity of $f$, the $\le N + 1$ minimizer bound (`ncard_minimizers_auxCost_le`), and ratio-threshold characterization (`exists_threshold_of_isMinOn_auxCost`); Corollary 1 on exact $(N + 1)$-grid threshold optimization (`sInf_auxCost_eq_sInf_thresholdGrid`, `sInf_playerCost_eq_sInf_thresholdGrid`); and Proposition 2 (i)–(iii) on antitonicity in $b^i$ and comparability for equal $b^i$.
- **Section 4.1 & Appendix A.4**: strategy-distribution product simplex `DistSet`, continuity Lemma 2 (`continuousOn_IfStepDist`, `continuousOn_ubarStepDist`, `continuousOn_costVec`), Proposition 3 (i)–(iii) characterizing Nash equilibria via nonlinear complementarity (`isNashEquilibrium_iff_isNCPSolution`) and variational inequalities (`isNashEquilibrium_iff_isVariationalInequalitySol`) and establishing equilibrium existence (`exists_isNashEquilibrium`) and joint non-vacuity (`exists_gameParams_isNashEquilibrium_pos`), and the exact continuum-to-distribution bridge (`InducesDist`, `sol_eq_stateS_stateI_of_inducesDist`, `contPayoff_eq_of_inducesDist`, `exists_admissibleProfile_inducesDist`, `isNashEquilibrium_iff_ae_isMinOn_playerCost`, `ae_le_contPayoff_deviation_of_isNashEquilibrium`, `exists_admissibleProfile_sol_nash`).
- **Section 4.2 & Appendices A.5–A.7**: active-action chain structure (`isChain_activeActionSet_of_isNashEquilibrium`), Lemma 1 proving that maximal chains in $\tilde{U}$ have length $N + 1$ and count $N!$ (`card_eq_of_isMaxChainExtreme`, `card_maxChainsExtreme`, `card_activeActionSet_le_of_isNashEquilibrium`), Proposition 4 (i)–(iv) on nested upper-action sets and almost-everywhere canonical layer actions, Corollary 2 on strategy reconstruction $\tilde{\pi}(\rho)$ (`reconstructDist`) with support bound $\le M + N + 1$ (`card_support_reconstructDist_le`) and continuity (`continuousOn_reconstructDist`), Example 1 (`example1_canonicalActions`, `example1_layerMass`), and Proposition 5 reducing Nash equilibrium characterization and existence to zeros of the continuous nonnegative merit function $H(\rho)$ on $[0, 1]^N$ (`isNashEquilibrium_reconstructDist_iff_reducedMerit_eq_zero`, `exists_reducedMerit_eq_zero`).

**Scope boundary**: The numerical multi-start local-search simulations and trajectory figures in Section 5 (Figures 3–10) are empirical numerical illustrations rather than mathematical theorems and are not formalized, though their parameter configurations are formalized as non-vacuity witnesses in `Model.lean`.

## Module Map

- `Papers/arxiv_2105_12431.lean`: root export module importing all formalization components.
- `Papers/arxiv_2105_12431/Model.lean`: Section 2 parameters, admissible profiles, continuous-time mean actions, and cost-minimization equivalence.
- `Papers/arxiv_2105_12431/Dynamics.lean`: Section 2 and Appendix A.1 individual ODE definitions, continuous-time payoff equivalence (3), terminal susceptible formula, and saturated $L^1([0, 1), \mathbb{R}^2)$ vector field.
- `Papers/arxiv_2105_12431/DynamicsExistence.lean`: global existence of $[0, 1]^2$-valued solutions to the continuum infection ODE system.
- `Papers/arxiv_2105_12431/DynamicsWellPosedness.lean`: Carathéodory joint measurability, global $[0, 1]^2$-invariance, strict infection positivity (`IfStep_pos`), and global uniqueness of solutions to the continuum infection ODE system.
- `Papers/arxiv_2105_12431/PlayerOptimization.lean`: Section 3 Proposition 1, Corollary 1, and Proposition 2.
- `Papers/arxiv_2105_12431/DistributionDynamics.lean`: Section 4.1 strategy simplex, coupled $2 M \cdot 2^N + 1$ ODE system, and Lemma 2.
- `Papers/arxiv_2105_12431/NashEquilibrium.lean`: Section 4.1 Proposition 3 Nash equilibrium NCP and variational inequality characterizations and existence theorem.
- `Papers/arxiv_2105_12431/StrategyChain.lean`: Section 4.2 active-action chains, Lemma 1, and Proposition 4.
- `Papers/arxiv_2105_12431/ReducedOrder.lean`: Section 4.2 Corollary 2 strategy reconstruction $\tilde{\pi}(\rho)$, Example 1, and Proposition 5.
- `Papers/arxiv_2105_12431/ContinuumBridge.lean`: continuum-to-distribution ODE and payoff (3) identification, distribution realization by measurable profiles, continuum Nash equilibrium equivalence, and continuum Nash equilibrium existence.
