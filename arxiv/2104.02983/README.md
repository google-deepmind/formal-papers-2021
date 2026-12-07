# Optimal Fire Allocation in a Combat Model of Mixed NCW Type (`arXiv:2104.02983v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mixed Network-Centric Warfare (NCW) nonlinear Lanchester combat model and first-stage optimal fire allocation theorem from Vu, Nguyen, Nguyen, Ta, and Nguyen (`arXiv:2104.02983v1`).

## Source & Attribution

- **Title**: *Optimal fire allocation in a combat model of mixed NCW type*
- **Author(s)**: My A. Vu, Nam H. Nguyen, Hanh Le T. Nguyen, Anh N. Ta, Mong H. Nguyen
- **Copyright**: Copyright © 2021 University of Guilan (`http://jmm.guilan.ac.ir`); copyright retained by the original copyright holders / authors
- **Source**: https://arxiv.org/abs/2104.02983 (`arXiv:2104.02983v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the continuous-time Stage-1 optimal fire allocation problem for the mixed NCW Lanchester system `(B vs {(R, N), A})`, in which a Blue force $B$ engages a Red armed force $R$ supported by a supply unit $N$ together with an independent Red force $A$:

- **Nonlinear Lanchester ODE & Simplex of Allocations**: The constant fire allocation simplex $\mathcal{P} = \{(\pi_1, \pi_2, \pi_3) \in [0, 1]^3 : \pi_1 + \pi_2 + \pi_3 = 1\}$ identified with the canonical standard `2`-simplex `Convexity.StdSimplex ℝ (Fin 3)`, linear supply-modulated attrition $f_\alpha(N) = \alpha_d^N + (\alpha_c^N - \alpha_d^N) N / N_0$, threatening rates $b_1 = \alpha_c^N \beta_R$, $b_2 = \beta_N (\alpha_c^N - \alpha_d^N) R_0 / N_0$, $b_3 = \gamma_A \beta_A$, local existence and uniqueness of ODE solutions, and explicit closed-form solutions for pure fire allocations.
- **Integral Reduction & Multiobjective Scalarization**: Reduction via cumulative firepower $X(t) = \int_0^t B(s)\,ds$ to the quadratic second-order ODE $X''(t) = -C_1 X(t)^2 + C_2 X(t) - C_3$, the cubic first-integral energy identity, Pareto efficiency of $\Pi^*$ for $\min_{\Pi \in \mathcal{P}} (C_1, -C_2)$, and weighted-sum scalarization across $\lambda \in [0, 1]$ and all five strict threatening-rate orderings.
- **Pointwise and Strict First-Stage Optimality**: Proof that concentrating all fire on the entity with largest threatening rate maximizes $B(t)$ at every instant $t \in [0, T]$ of the first stage among all admissible constant allocations $\Pi \in \mathcal{P}$ (with strict inequality $B(t) < B^*(t)$ on $(0, T]$ whenever $C_1(\Pi) > 0$ or $C_2(\Pi) < C_2(\Pi^*)$ and $B > 0$), together with the steady-force observation once $R$ and $A$ are eliminated. Multi-stage switching into Stages 2 and 3 invokes the external two-force results of Lin–MacKay and Kim et al.
- **Numerical Benchmark Cases**: Exact verification of all three numerical engagements from Section 3 (threatening rates, optimal first-stage allocations, non-strict and strict superiority over contrasting allocations, and non-vacuous joint first-stage trajectory existence).

## Formalization Notes

Three discrepancies in `BvsARN.tex` (`arXiv:2104.02983v1`) are documented in [Formalization Notes](#formalization-notes) and proved in `Papers/arxiv_2104_02983/Errata.lean` and `Papers/arxiv_2104_02983/Optimality.lean`:

1. **Independence of $X(t_0)$ from $\Pi$ in the proof of Theorem 1** (`BvsARN.tex` lines 221–224): resolved via direct second-order differential inequality comparison (`second_order_linear_ineq_nonneg`), leaving Theorem 1's statement valid as printed.
2. **Printed inequality $b_1 > b_2$ in Case 1 Stage 2 discussion** (`BvsARN.tex` line 318): refuted (`erratum_first_example_stage2_printed_ineq_false`) and repaired (`erratum_first_example_repaired_ineq`).
3. **Printed threatening rates and ordering $b_2 > b_1 > b_3$ in Case 2** (`BvsARN.tex` line 341): refuted (`erratum_second_example_printed_ineq_false`) and repaired (`erratum_second_example_repaired_ineq`).

The following discrepancies were identified when formalizing `BvsARN.tex` (`arXiv:2104.02983v1`):

1. **Dependence of the cumulative firepower integral $X(t_0)$ on the fire allocation $\Pi$ (Section 2.2, Proof of Theorem 1, `BvsARN.tex` lines 221–224)**
   - **Source text**: After integrating the second-order ODE $X''(t) = -C_1 X(t)^2 + C_2 X(t) - C_3$ to obtain
     $$B(t) = \sqrt{-\frac{2}{3} C_1 X(t)^3 + C_2 X(t)^2 - 2 C_3 X(t) + C_4},$$
     the proof states: *"In the stage under consideration, at any time $t = t_0$, $X(t_0)$ is a positive constant. Therefore, it is observed that the smaller $C_1$ and the greater $C_2$ make $B(t_0)$ greater."*
   - **Discrepancy**: The cumulative firepower $X(t_0) = \int_0^{t_0} B(s)\,ds$ depends on the chosen fire allocation $\Pi$. Along genuine solutions of the ODE system (for example, with the parameters of Section 3.1), changing $\Pi$ from $(1, 0, 0)$ to $(0, 1, 0)$ strictly increases $X(t_0)$ for every $t_0 > 0$ in the first stage. Moreover, treating $X(t_0)$ as an independent positive parameter in $E(C_1, C_2, X) = -\frac{2}{3} C_1 X^3 + C_2 X^2 - 2 C_3 X + B_0^2$ does not preserve order when both $C_2$ and $X$ increase, because $\partial E / \partial X = 2(C_2 X - C_3) < 0$ near $X = 0$.
   - **Formal counterexamples**: `exists_cumFire_strictly_varies_with_allocation` and `energy_cubic_not_monotone_in_independent_cumFire` in `Papers/arxiv_2104_02983/Errata.lean`.
   - **Repaired derivation**: The conclusion of Theorem 1 remains valid as stated. Comparing $u(t) = X_{\Pi^*}(t) - X_\Pi(t)$ directly via the second-order linear differential inequality
     $$u''(t) - C_2(\Pi^*) u(t) = (C_2(\Pi^*) - C_2(\Pi)) X_\Pi(t) + C_1(\Pi) X_\Pi(t)^2 \ge 0, \qquad u(0) = u'(0) = 0,$$
     establishes both $u(t) \ge 0$ and $u'(t) = B_{\Pi^*}(t) - B_\Pi(t) \ge 0$ throughout the first stage (`second_order_linear_ineq_nonneg` in `Papers/arxiv_2104_02983/Scalarization.lean` and `isOptimalThreatAllocation_maximizes_B` / `optimalAllocation_maximizes_B` in `Papers/arxiv_2104_02983/Optimality.lean`).

2. **Printed threatening-rate inequality in Case 1 Stage 2 discussion (Section 3.1, `BvsARN.tex` line 318)**
   - **Source text**: For the parameters of Table 1 ($\alpha_c^N = 0.4$, $\alpha_d^N = 0.15$, $\gamma_A = 0.2$, $\beta_R = 0.5$, $\beta_N = 0.3$, $\beta_A = 0.2$, $B_0 = 170$, $R_0 = 120$, $N_0 = 20$, $A_0 = 50$), line 315 gives $b_1 = 0.2$, $b_2 = 0.45$, $b_3 = 0.04$ with $b_2 > b_1 > b_3$, while line 318 writes: *"For the second stage, $B$ will concentrate on $R$ since $b_1 > b_2$."*
   - **Discrepancy**: In Case 1, $b_1 = 1/5 < 9/20 = b_2$, so $b_1 > b_2$ is false; after $N$ is eliminated at the end of Stage 1, the Stage-2 comparison between disconnected $R$ (rate $\alpha_d^N \beta_R = 3/40 = 0.075$) and $A$ (rate $b_3 = 1/25 = 0.04$) satisfies $\alpha_d^N \beta_R > b_3$ (as well as $b_1 > b_3$).
   - **Formal disproof and repair**: `erratum_first_example_stage2_printed_ineq_false` and `erratum_first_example_repaired_ineq` in `Papers/arxiv_2104_02983/Errata.lean`.

3. **Printed threatening-rate inequality in Case 2 (Section 3.2, `BvsARN.tex` line 341)**
   - **Source text**: For the parameters of Table 2 ($\alpha_c^N = 0.4$, $\alpha_d^N = 0.15$, $\gamma_A = 0.2$, $\beta_R = 0.5$, $\beta_N = 0.2$, $\beta_A = 0.2$, $B_0 = 170$, $R_0 = 120$, $N_0 = 50$, $A_0 = 50$), line 341 prints `$b_1 = 0.2;\ b_2 = 0.12;\ b_2 = 0.04$` and writes *"Since $b_2 > b_1 > b_3$, the optimal fire allocation for the first stage is $\Pi^* = (1, 0, 0)$."*
   - **Discrepancy**: The third value $0.04 = \gamma_A \beta_A$ is $b_3$ rather than $b_2$, and the printed ordering $b_2 > b_1 > b_3$ ($0.12 > 0.2 > 0.04$) is reversed; the true ordering is $b_1 > b_2 > b_3$ ($0.2 > 0.12 > 0.04$), under which $\Pi^* = (1, 0, 0)$ holds by the first case of Theorem 1.
   - **Formal disproof and repair**: `erratum_second_example_printed_ineq_false` and `erratum_second_example_repaired_ineq` in `Papers/arxiv_2104_02983/Errata.lean`.

## Module Map

| Source Section (`BvsARN.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Root export & documentation | `Papers/arxiv_2104_02983.lean` | Umbrella export of all formalization modules |
| Sections 2.1–2.2: Core model structures & predicates | `Papers/arxiv_2104_02983/Defs.lean` | `CombatEngagement`, `allocR`, `allocN`, `allocA`, `admissibleAllocations`, `attritionFunc`, `threatRates`, `optimalAllocation`, `IsOptimalThreatAllocation`, `IsMixedNCWTrajOn`, `IsFirstStageTrajOn`, `pureTrajB` |
| Section 2.1: Mixed NCW ODE properties & closed-form trajectories | `Papers/arxiv_2104_02983/Model.lean` | `admissibleAllocations_def`, `admissibleAllocations_eq_setOf`, `attritionFunc_nonneg`, `optimalAllocation_isOptimalThreatAllocation`, `isMixedNCWTrajOn_eqOn`, `exists_local_isMixedNCWTrajOn`, `exists_firstStage_isMixedNCWTrajOn`, `isMixedNCWTrajOn_pureTraj` |
| Section 2.2: Bi-objective & weighted scalarization | `Papers/arxiv_2104_02983/Scalarization.lean` | `biobjCost`, `isEfficient_biobjCost`, `isMinOn_weightedObj_biobjCost`, `weightedScalarObj`, `weightedScalarObj_ge_optimal`, `second_order_linear_ineq_nonneg` |
| Section 2.2: Integral reduction & Theorem 1 | `Papers/arxiv_2104_02983/Optimality.lean` | `cumFire`, `R_eq_sub_cumFire`, `N_eq_sub_cumFire`, `A_eq_sub_cumFire`, `hasDerivAt_B_eq_quadratic`, `sq_B_eq_cubic`, `isOptimalThreatAllocation_maximizes_B`, `isOptimalThreatAllocation_strictly_maximizes_B`, `optimalAllocation_maximizes_B`, `exists_optimalFirstStage_maximizes_B`, `B_const_of_R_eq_zero_A_eq_zero` |
| Section 3: Numerical benchmark cases 1–3 | `Papers/arxiv_2104_02983/Experiments.lean` | `case1Engagement`, `case1_optimal_beats_allocR`, `case1_optimal_strictly_beats_allocR`, `case2Engagement`, `case2_optimal_beats_mixed`, `case2_optimal_strictly_beats_mixed`, `case3Engagement`, `case3_optimal_beats_allocR`, `case3_optimal_beats_allocN`, `case3_optimal_strictly_beats_allocR`, `case3_optimal_strictly_beats_allocN` |
| Sections 2.2, 3.1 & 3.2: Errata counterexamples & repairs | `Papers/arxiv_2104_02983/Errata.lean` | `exists_cumFire_strictly_varies_with_allocation`, `energy_cubic_not_monotone_in_independent_cumFire`, `erratum_first_example_stage2_printed_ineq_false`, `erratum_first_example_repaired_ineq`, `erratum_second_example_printed_ineq_false`, `erratum_second_example_repaired_ineq` |
