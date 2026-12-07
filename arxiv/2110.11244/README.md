# Three-Phase Infeasibility Analysis for Distribution Grid Studies (`arXiv:2110.11244v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Elizabeth Foster, Amritanshu Pandey, and Larry Pileggi, *Three-Phase Infeasibility Analysis for Distribution Grid Studies* (`arXiv:2110.11244v2`, DOI `10.1016/j.epsr.2022.108486`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following modeling and source notes apply to `arXiv:2110.11244v2` in this formalization:

### 1. Inequality Multiplier Sign in the Split-Source $L_1$ Lagrangian and Stationarity Equations

- **Source location**: `Methodology.tex`, Subsection III-D (*L1 Norm Formulation*), Equations `(11)` (lines 118–128), `(12a)`–`(12d)` (lines 131–138), and `(14)` (line 144).
- **Note**: For the nonnegative split-source variables $i_{f,R+}^\Omega, i_{f,R-}^\Omega, i_{f,I+}^\Omega, i_{f,I-}^\Omega \ge 0$ (`(13)`, line 141) with nonnegative inequality multipliers $\mu_{R+}^\Omega, \mu_{R-}^\Omega, \mu_{I+}^\Omega, \mu_{I-}^\Omega \ge 0$ (`(14)`, line 144), the Lagrangian `(11)` adds the inequality multiplier terms with a plus sign:
  $$\mathcal{L} = \dots + (\mu_{R+}^\Omega)^T i_{f,R+}^\Omega + (\mu_{R-}^\Omega)^T i_{f,R-}^\Omega + (\mu_{I+}^\Omega)^T i_{f,I+}^\Omega + (\mu_{I-}^\Omega)^T i_{f,I-}^\Omega.$$
  Differentiating `(11)` with respect to the split currents yields `(12a)`–`(12d)`:
  $$1 - \lambda_R^\Omega + \mu_{R+}^\Omega = 0, \qquad 1 + \lambda_R^\Omega + \mu_{R-}^\Omega = 0,$$
  $$1 - \lambda_I^\Omega + \mu_{I+}^\Omega = 0, \qquad 1 + \lambda_I^\Omega + \mu_{I-}^\Omega = 0.$$
  Summing the first two equations gives $2 + \mu_{R+}^\Omega + \mu_{R-}^\Omega = 0$, which cannot hold when $\mu_{R+}^\Omega, \mu_{R-}^\Omega \ge 0$ on any nonempty network.
- **Lean 4 counterexample and formalization**:
  - `literalSplitL1Lagrangian` and `IsLiteralSplitL1StationaryDualFeasible` (`Papers/arxiv_2110_11244/L1Defs.lean`) formalize the literal equations as written, and `not_isLiteralSplitL1StationaryDualFeasible` (`L1Defs.lean`), `not_fderiv_literalSplitL1Lagrangian_eq_zero_and_dual_nonneg` (`Papers/arxiv_2110_11244/SplitL1Calculus.lean`), and the concrete three-phase counterexample `exists_repaired_vs_literal_lagrangian_threePhase` (`SplitL1Calculus.lean`) prove that the literal stationarity conditions are jointly unsatisfiable with $\mu \ge 0$.
  - Subtracting the inequality multiplier pairing ($-\mu^T i_f$, corresponding to standard inequality constraints $-i_{f,\bullet\pm}^\Omega \le 0$ with $\mu_{\bullet\pm}^\Omega \ge 0$) yields `repairedSplitL1Lagrangian` (`L1Defs.lean`), which matches `NonlinearProgram.lagrangian` (`splitL1NLP_lagrangian_eq`, `splitL1PQNLP_lagrangian_eq`) and produces the standard KKT stationarity conditions $1 - \lambda_R^\Omega - \mu_{R+}^\Omega = 0$, $1 + \lambda_R^\Omega - \mu_{R-}^\Omega = 0$, $1 - \lambda_I^\Omega - \mu_{I+}^\Omega = 0$, $1 + \lambda_I^\Omega - \mu_{I-}^\Omega = 0$ (`IsRepairedSplitL1BranchStationary`, `SplitL1Calculus.lean`), implying $|\lambda_R^\Omega| \le 1$ and $|\lambda_I^\Omega| \le 1$ (`abs_dual_le_one_of_isRepairedSplitL1BranchStationary`, `Papers/arxiv_2110_11244/L1Sparsity.lean`).

### 2. Dual-Variable Diode Limiting Heuristic in Algorithm 1

- **Source location**: `Implementation.tex`, line 6 and Algorithm 1, line 22.
- **Note**: For the split-source $L_1$ formulation, `Implementation.tex` cites diode limiting (`[diode]`) to mitigate large Newton steps among inequality dual variables so that they remain within their feasible space ($\mu \ge 0$), without giving a closed-form formula in the manuscript.
- **Lean 4 formalization**: `Papers/arxiv_2110_11244/Algorithm.lean` states the manuscript's feasible-orthant step-limiting invariant abstractly (`IsDualFeasibleStep`) and models the dual-variable step safeguard (`diodeLimitStepSize`, `diodeLimitUpdate_strict_pos`, `diodeLimitUpdate_nonneg`) via standard interior-point fraction-to-the-boundary damping (`Optimization.InteriorPoint.stepToBoundary`).

## Source & Attribution

- **Title**: *Three-Phase Infeasibility Analysis for Distribution Grid Studies*
- **Author(s)**: Elizabeth Foster, Amritanshu Pandey, Larry Pileggi
- **Copyright**: Copyright © 2021 Elizabeth Foster, Amritanshu Pandey, Larry Pileggi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11244 (`arXiv:2110.11244v2`); DOI: https://doi.org/10.1016/j.epsr.2022.108486
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical formulations, optimality theory, algorithmic invariants, and analytical benchmark models in `arXiv:2110.11244v2` under standard Lean axioms:

- **Equivalent Circuit Formulation (ECF) & General TPIA** (`Defs.lean`, `ZeroSlackEquivalence.lean`, `SubsetTPIA.lean`): three-phase AC distribution networks (`ACNetwork`), rectangular KCL residuals `(1)`–`(4)`, general slack-current injection `(5)`, unconditional TPIA solvability under arbitrary operating conditions, exact equivalence with three-phase power flow (`IsTPFSolution`, `IsPQTPFSolution`) when feasible, and candidate-subset restriction (Section III-B, including slack-bus exclusion and subset monotonicity).
- **Least-Squares TPIA Calculus, KKT Necessity & Spread** (`ECFDifferentiability.lean`, `LeastSquaresStationarity.lean`, `LeastSquares.lean`): $C^\infty$ and Fréchet differentiability of ECF currents and KCL residuals, unconditional Linear Independence Constraint Qualification (LICQ), unique Lagrange multiplier necessity ($i_{f,R}^\Omega = \lambda_R^\Omega$, $i_{f,I}^\Omega = \lambda_I^\Omega$, hence $|\lambda_k^\Omega| > 0 \iff |i_{f,k}^\Omega| > 0$), and off-diagonal admittance coupling preventing $1$-sparse local minimizers on coupled infeasible networks.
- **Nonsmooth vs. Smooth Split-Source $L_1$ TPIA & Sparsity** (`L1Defs.lean`, `L1Formulation.lean`, `SplitL1Calculus.lean`, `L1KKT.lean`, `L1Sparsity.lean`, `L1SparsityWitnesses.lean`): exact equivalence between nonsmooth $L_1$ TPIA and the four-branch nonnegative split-source reformulation ($i_f = i_{f,+} - i_{f,-}$, $i_{f,\pm} \ge 0$), automatic branch complementarity at local minimizers, unconditional Mangasarian–Fromovitz constraint qualification (MFCQ) with an explicit three-phase saddle-node witness where MFCQ holds without LICQ, dual box bounds $|\lambda| \le 1$, strict-interior dual screening ($|\lambda| < 1 \implies i_f = 0$), and perturbed complementary slackness threshold bounds ($O(\varepsilon / \delta)$).
- **Algorithm 1 & Missing-Power Restoration** (`RestorationDefs.lean`, `MissingPower.lean`, `Algorithm.lean`): complex power–current inversion identities, passive-network infeasibility bounds, missing-power battery restoration (`restoredNetwork`), KKT residual verification (`NonlinearProgram.kktResidual`) and Taylor Newton KKT linearization for both least-squares and split-source $L_1$ (PQ-bus and variable-$Q$), dual-variable feasibility step safeguards (`IsDualFeasibleStep`, `diodeLimitStepSize`), warm-start residual identities, and thresholded current truncation ($\epsilon_{If} = 10^{-3}$).
- **Unbalanced 4-Bus Analytical Benchmarks** (`FourBusNetworks.lean`, `FourBusOptimality.lean`, `FourBusBenchmarks.lean`): exact analytical solutions on a mutually coupled unbalanced 4-bus three-phase network demonstrating $1$-of-$4$ node localization under $L_1$ TPIA (`5 / 2`) versus all-$4$-of-$4$ node spread under least-squares TPIA (`5 / 3`), single-node battery restoration, and joint intended-domain `HasLICQ`, `IsKKTPoint`, and `HasMFCQ` satisfiability.
- **Numerical Feeder Simulations**: The large-scale solver timing and iteration tables on PNNL taxonomy feeders (`R1-12.47-3`, `R2-25.00-1`, `R3-12.47-3`, `R4-12.47-1`) and the IEEE 8500-node feeder in Section V (`Table I` and heatmaps) are empirical software benchmarks in SUGAR-D / GridLAB-D rather than closed-form mathematical theorems and are not formalized.

## Module Inventory

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2110_11244.Defs` | `ThreePhase`, `SplitBranch`, `ACNetwork`, ECF currents/KCL residuals, TPF predicates, general & L2 TPIA |
| `Papers.arxiv_2110_11244.L1Defs` | Nonsmooth & split-source $L_1$ TPIA, literal vs. repaired Lagrangians |
| `Papers.arxiv_2110_11244.RestorationDefs` | `phasorMag`, `maxPhaseCurrentMag`, `thresholdedInfeasibleNodeCount`, `restoredNetwork` |
| `Papers.arxiv_2110_11244.ZeroSlackEquivalence` | Unconditional TPIA solvability and zero-slack TPF equivalences |
| `Papers.arxiv_2110_11244.MissingPower` | Complex power identities, passive-network bounds, and battery restoration |
| `Papers.arxiv_2110_11244.SubsetTPIA` | Candidate-subset TPIA, subset monotonicity, and slack-bus exclusion |
| `Papers.arxiv_2110_11244.ECFDifferentiability` | Diagonal Jacobians, $C^\infty$ smoothness, and Fréchet derivatives of ECF equations |
| `Papers.arxiv_2110_11244.LeastSquaresStationarity` | Adjoint network stationarity and Fréchet derivatives of `leastSquaresLagrangian` |
| `Papers.arxiv_2110_11244.LeastSquares` | Unconditional LICQ, KKT necessity (`i_f = λ`), and off-diagonal admittance spread |
| `Papers.arxiv_2110_11244.L1Formulation` | Nonsmooth vs. split-source $L_1$ minimizer equivalences and branch complementarity |
| `Papers.arxiv_2110_11244.SplitL1Calculus` | Split-$L_1$ smoothness, repaired vs. literal Lagrangian stationarity, and counterexample |
| `Papers.arxiv_2110_11244.L1KKT` | Split-$L_1$ KKT characterization, unconditional MFCQ, and MFCQ-without-LICQ witness |
| `Papers.arxiv_2110_11244.L1Sparsity` | Dual box bounds, sign locking, strict-interior screening, and perturbed KKT bounds |
| `Papers.arxiv_2110_11244.L1SparsityWitnesses` | Concrete coupled three-phase KKT screening and interior-point witnesses |
| `Papers.arxiv_2110_11244.Algorithm` | Algorithm 1 KKT residual check, Newton step linearization, diode limiting, warm start |
| `Papers.arxiv_2110_11244.FourBusNetworks` | Unbalanced coupled 4-bus network models, nominal TPF, and overloaded infeasibility |
| `Papers.arxiv_2110_11244.FourBusOptimality` | Exact 4-bus $L_1$ ($1$-of-$4$ localization) and least-squares ($4$-of-$4$ spread) optima |
| `Papers.arxiv_2110_11244.FourBusBenchmarks` | Single-node 4-bus battery restoration and joint LICQ/KKT/MFCQ satisfiability |
