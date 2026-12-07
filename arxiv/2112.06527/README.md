# Recursive Construction of a Nash Equilibrium in a Two-Player Nonzero-Sum Stopping Game with Asymmetric Information (`arXiv:2112.06527`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical and typographical discrepancies observed while formalizing Royi Jacobovic, *Recursive Construction of a Nash Equilibrium in a Two-Player Nonzero-Sum Stopping Game with Asymmetric Information* (`main.tex`, `arXiv:2112.06527`). All counterexamples below are formally proved in Lean 4 under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), universally over any sequences satisfying `IsGameRecursion` and for the canonical sequences `tauSeq`, `nuSeq`, `thetaSeq`, `thetaStar`, on explicit finite-horizon `Bool` fair-coin probability spaces satisfying every standing assumption of Section 2, with joint standing-hypothesis non-vacuity established in `Papers.arxiv_2112_06527.nonvacuity_stopping_game_hypotheses`.

### 1. Lemma 3 — Recursive Stopping-Time Measurability and Monotonicity (`main.tex:406-409`)

- **Compiled claim (Lemma 3, `main.tex:406-409`, `arXiv:2112.06527`)**: For each $n \ge 1$, $\tau_n \in \mathcal{T}(\mathbb{F})$ and $\nu_n \in \mathcal{T}(\mathbb{G}^\tau)$ (written with $\mathbb{G}^\tau$ in place of $\mathbb{G}^{\tau_{n-1}}$ at line 408), and both sequences $(\tau_n)_{n \ge 1}$ and $(\nu_n)_{n \ge 1}$ are $P$-a.s. nonincreasing.
- **Discrepancies**:
  1. **Typographical index discrepancy (`main.tex:408`)**: The filtration $\mathbb{G}^\tau$ uses an unindexed symbol $\tau$; the proof at `main.tex:427` indicates $\mathbb{G}^{\tau_n}$ / $\mathbb{G}^{\tau_{n-1}}$, as $\nu_{n+1}$ is built from $W^{2,n}$ adapted to $\mathbb{G}^{\tau_n}$.
  2. **Failure of stopping-time measurability and monotonicity for $\tau_n$ at $n = 3$ (without Eq. (8))**: Under the standing Section 2 assumptions alone (no $Y^1 \le X^1$ hypothesis is in force in Subsection 2.2 or Section 3.2; see `main.tex:156`), Player 1's step payoff against $\nu_2$ uses $Y^1_{\nu_2}$ when $\tau \ge \nu_2$, rather than $X^1_{\nu_2}$. Consequently $\widetilde{\tau}_3$ can exceed $\tau_2$ on part of the space and fail $\mathcal{F}_0$-measurability on $\{\tau_3 \le 0\}$.
     - **Lean counterexample**: `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_tau` and `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_tau_canonical` (`T = 3`, `Bool` fair-coin space with `stepFiltration`, where $\tau_2 \equiv 0$, $\nu_2(\text{true}) = 1$, $\nu_2(\text{false}) = 2$, and $\tau_3(\text{true}) = 0, \tau_3(\text{false}) = 1$, violating both `IsStoppingTime` and $\tau_3 \le \tau_2$ a.s.).
  3. **Failure of stopping-time measurability and monotonicity for $\nu_n$ at $n = 3$ (even under strict $Y^1 < X^1$)**: Even though $\{\nu_2 < \tau_2\} = \Omega$ is $\mathcal{G}_0$-measurable here ($\nu_2 \equiv 0$ while $\tau_2(\text{true}) = 1, \tau_2(\text{false}) = 2$), $\tau_2$ itself is not $\mathcal{G}_0$-measurable. Consequently, at step $n = 2$ Player 2's continuation payoff against $\tau_2$ forces $\nu_3(\text{true}) = 0$ and $\nu_3(\text{false}) = 1$, so $\{\nu_3 \le 0\} = \{\text{true}\}$ is not measurable with respect to $\mathcal{G}_0^{\tau_2} = \bot$ (nor $\mathcal{G}_0 = \bot$) and $\nu_3 \le \nu_2$ a.s. fails.
     - **Lean counterexample**: `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_nu` and `Papers.arxiv_2112_06527.disproof_lemma_monotonicity_stopping_nu_canonical` (`T = 3` under strict $Y^1 < X^1$).

### 2. Lemma 4 — Stepwise Best-Response Optimality (`main.tex:430-441`)

- **Compiled claim (Lemma 4, `main.tex:430-441`, `arXiv:2112.06527`)**: For every $n \ge 2$, (1) $J_1(\tau, \nu_n) \le J_1(\tau_n, \nu_n)$ for all $\tau \in \mathcal{T}(\mathbb{F})$, and (2) $J_2(\tau_n, \nu) \le J_2(\tau_n, \nu_n)$ for all $\nu \in \mathcal{T}(\mathbb{G})$.
- **Note**: In the asymmetric-timing step definition (`main.tex:173-186`), $\tau_2$ is computed as a best response to $\nu_1 = T$ (rather than $\nu_2$), while $\nu_2$ is computed as a best response to $\tau_1 = T$ (rather than $\tau_2$). Both inequalities (1) and (2) fail at $n = 2$, even when $Y^1 < X^1$, $Y^2 < X^2$, and $\mathcal{G}_1 < \mathcal{F}_1$ hold strictly.
  - On `T = 1` with `stepFiltration`, `constBotFiltration`, and strict $Y^1 < X^1, Y^2 < X^2$, the recursion yields $\tau_2 \equiv 1$ and $\nu_2 \equiv 0$, so stopping at $\tau' \equiv 0$ strictly improves Player 1's expected payoff against $\nu_2$ ($0 > -1$), giving a counterexample to Part (1).
  - On `T = 2` with `stepFiltration`, `constBotFiltration`, and strict $Y^1 < X^1, Y^2 < X^2$, the recursion yields $\tau_2 \equiv 1$ and $\nu_2 \equiv 1$, where simultaneous stopping at $t = 1$ gives Player 2 payoff $Y^2_1 = 0$, whereas $\nu' \equiv 0$ gives $X^2_0 = 5 > 0$, giving a counterexample to Part (2).
- **Lean counterexample**: `Papers.arxiv_2112_06527.disproof_lemma_step_optimality_part1`, `Papers.arxiv_2112_06527.disproof_lemma_step_optimality_part2`, `Papers.arxiv_2112_06527.disproof_lemma_step_optimality`, and `Papers.arxiv_2112_06527.disproof_lemma_step_optimality_canonical`.

### 3. Proposition 1 — Equilibrium Properties of $(\tau^*, \nu^*)$ (`main.tex:189-203`)

- **Compiled claim (Proposition 1, `main.tex:189-203`, `arXiv:2112.06527`)**: Pointwise limits $\tau^* = \lim_{n \to \infty} \tau_n$ and $\nu^* = \lim_{n \to \infty} \nu_n$ exist and satisfy (1) $\tau^*, \nu^* \in \mathcal{T}(\mathbb{F})$, (2) $J_1(\tau, \nu^*) \le J_1(\tau^*, \nu^*)$ for all $\tau \in \mathcal{T}(\mathbb{F})$, and (3) $J_2(\tau^*, \nu) \le J_2(\tau^*, \nu^*)$ for all $\nu \in \mathcal{T}(\mathbb{G})$.
- **Note**: Even on finite-horizon games where the sequences stabilize for all $n \ge 2$ at $\mathbb{F}$-stopping times $(\tau^*, \nu^*) = (1, 0)$ (so part (1) holds), both best-response inequalities (2) and (3) fail on a `T = 2` game with strict $Y^1 < X^1$ and $\mathcal{G}_1 < \mathcal{F}_1$ (where $\tau' \equiv 0$ strictly improves $J_1$ against $\nu^*$, and $\nu' \equiv 1$ gives Player 2 payoff $Y^2_1 = 100 > 5 = X^2_0$), and (2) already fails on the `T = 1` game with strict $Y^1 < X^1$ and $Y^2 < X^2$.
- **Lean counterexample**: `Papers.arxiv_2112_06527.disproof_prop_hamadene`, `Papers.arxiv_2112_06527.disproof_prop_hamadene_canonical`, and `Papers.arxiv_2112_06527.disproof_prop_hamadene_strict`.

### 4. Eq. (22) and Corollary 1 — Representation of $\nu^*$ and Stopping Equivalence (`main.tex:218, 221-225`)

- **Compiled claim (Eq. (22) and Corollary 1, `main.tex:218, 221-225`, `arXiv:2112.06527`)**:
  $$\nu^* = \inf_{n \ge 1} \{\theta_{n+1} : \theta_{n+1} < \tau_n\} \wedge T \quad P\text{-a.s.},$$
  and $\nu^* < \tau^* \iff \theta^* < \tau^*$ $P$-a.s.
- **Note**: The derivation at `main.tex:457-462` deduces stabilization of $(\tau_n)$ after an index $n'$ satisfying $\theta_{n'+1} < \tau_{n'}$ by assuming $(\tau_n)$ and $(\nu_n)$ are nonincreasing. On a `T = 3` fair-coin game with strict $Y^1 < X^1$ and $\mathcal{G}_1 < \mathcal{F}_1$, all limits $\tau^*, \nu^*$ exist everywhere ($\tau_n$ and $\nu_n$ are constant for $n \ge 4$), $\theta_2 \equiv 0 < 3 = \tau_1$, and $\theta^* \equiv 0$, so the infimum formula in Eq. (22) evaluates identically to $0$. However, $\tau^*(\text{true}) = 1$ while $\nu^*(\text{true}) = 2$, so both Eq. (22) and the equivalence $\nu^* < \tau^* \iff \theta^* < \tau^*$ fail on the positive-measure event $\{\text{true}\}$ (measure $1/2$).
- **Lean counterexample**: `Papers.arxiv_2112_06527.disproof_cor_equivalence` and `Papers.arxiv_2112_06527.disproof_cor_equivalence_canonical`.

### 5. Theorem 2 — Pure-Strategy Nash Equilibrium (`main.tex:228-230`)

- **Compiled claim (Theorem 2, `main.tex:228-230`, `arXiv:2112.06527`)**: Under Eq. (8) ($X^1_t \ge Y^1_t$ for all $0 \le t \le T$, $P$-a.s.), $(\tau^*, \theta^*)$ is a pure-strategy Nash equilibrium in $\Gamma$.
- **Note**: Because the upstream claims in Proposition 1, Eq. (22), and Corollary 1 do not hold in general under Eq. (8), $(\tau^*, \theta^*) = (1, 0)$ fails to be a Nash equilibrium both on the `T = 1` game with strict $Y^1 < X^1, Y^2 < X^2, \mathcal{G}_1 < \mathcal{F}_1$, and on the `T = 2` game with strict $Y^1 < X^1, \mathcal{G}_1 < \mathcal{F}_1$ (where both players possess strictly profitable deviations $\tau' \equiv 0$ and $\nu' \equiv 1$ against $(\tau^*, \theta^*)$).
- **Lean counterexample**: `Papers.arxiv_2112_06527.disproof_thm_equilibrium` and `Papers.arxiv_2112_06527.disproof_thm_equilibrium_canonical`.

Downstream results not formalized (depending on Lemma 3, Lemma 4, Proposition 1, Eq. (22), and Corollary 1): positive proofs of the convergence step (lines 447–454) and conditional/positive proofs of Proposition 1, Eq. (22), Corollary 1, and Theorem 2, all of which are directly refuted above.

## Source & Attribution

- **Title**: *Recursive Construction of a Nash Equilibrium in a Two-Player Nonzero-Sum Stopping Game with Asymmetric Information*
- **Author(s)**: Royi Jacobovic
- **Copyright**: Copyright © 2022 Royi Jacobovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.06527 (`arXiv:2112.06527v3`); DOI: https://doi.org/10.1137/21m1465044; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory formalizes Royi Jacobovic's discrete-time finite-horizon two-player nonzero-sum stopping game with asymmetric information (`main.tex`, `arXiv:2112.06527`) in Lean 4 under the **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using shared canonical carriers (`MeasureTheory.familyEssInf`, `ProbabilityTheory.snellEnvelope`, `ProbabilityTheory.IsAdmissibleStoppingTime`, and `ProbabilityTheory.stoppedValue`).

All sound definitions and positive results in the source paper are formalized in full:
- Section 2 (`main.tex:112-149`): class-$\mathcal{D}$ integrability (`IsClassD`), game stopping times (`IsGameStoppingTime`), payoff processes (`payoff1`, `payoff2`), expected utilities (`expectedUtility1`, `expectedUtility2`), pure-strategy Nash equilibrium (`IsNashEquilibrium`), enlarged filtration (`enlargedFiltration`), and standing-hypothesis non-vacuity (`Papers.arxiv_2112_06527.nonvacuity_stopping_game_hypotheses`).
- Lemma 2 (`main.tex:256-293`): generating $\pi$-system and event partition characterization of $\mathcal{G}_t^\tau$ (`measurableSet_enlargedFiltration_iff`).
- Theorem 1 (`main.tex:163-169, 296-401`): $\mathcal{G}_t^\tau$ conditional expectation decomposition (Eq. (52)) and existence of an optimal $\mathbb{G}$-stopping time $\hat{\nu}_t \in \mathcal{T}_t(\mathbb{G})$ attaining the $\mathcal{G}_t^\tau$-essential supremum (Eq. (10), `thm_best_response_player2`).
- Recursive definitions (`main.tex:171-186, 204-212`) and Eq. (21) (`main.tex:212-215`): `player1Value`, `player2Value`, `condValueV`, `tauTilde`, `tauSeq`, `nuTilde`, `nuSeq`, `thetaSeq`, `thetaStar`, `IsGameRecursion`, and the a.s. identity $\widetilde{\nu}_{n+1} = \theta_{n+1} \wedge \tau_n$ (`tilde_nu_ae_eq_theta_min_tau_of_spec`, `tilde_nu_ae_eq_theta_min_tau`).
- Lemma 1 (`main.tex:233-240, 464-469`): $\Gamma_\epsilon$ equilibrium reduction under $X^1_t \ge Y^1_t$ (`lemma_auxiliary_gamma_eps`).

**Scope note**: Several recursive, step-optimality, equivalence, and Nash-equilibrium statements in `main.tex` do not hold as written under the paper's standing assumptions (even with strict payoff dominance $Y^1 < X^1, Y^2 < X^2$ and strict information asymmetry $\mathcal{G}_1 < \mathcal{F}_1$). Rather than deriving downstream statements from those premises, this formalization provides explicit finite-horizon counterexamples under standard Lean axioms and omits conditional proofs of strictly dependent downstream statements; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2112_06527.lean`: root aggregator exporting all nine leaf modules in `namespace Papers.arxiv_2112_06527`.
- `Papers/arxiv_2112_06527/GameDefs.lean`: Section 2 game model, `IsClassD`, stopping times, payoffs, `IsNashEquilibrium`, `enlargedFiltration`, and `familyEssSup`.
- `Papers/arxiv_2112_06527/EnlargedFiltration.lean`: `enlargedFiltrationPiSystem`, $\pi$-system proof, and event partition (Lemma 2).
- `Papers/arxiv_2112_06527/BestResponse.lean`: `condExp_enlargedFiltration_payoff2`, `thm_best_response_player2` (Theorem 1).
- `Papers/arxiv_2112_06527/RecursiveConstruction.lean`: hitting times, `player1Value`, `player2Value`, `condValueV`, `tauTilde`, `tauSeq`, `nuTilde`, `nuSeq`, `thetaSeq`, `thetaStar`, sound stopping-time results, `IsGameRecursion`, and `isGameRecursion_canonical`.
- `Papers/arxiv_2112_06527/EquilibriumReduction.lean`: `tilde_nu_ae_eq_theta_min_tau_of_spec`, `tilde_nu_ae_eq_theta_min_tau` (Eq. (21)), and `lemma_auxiliary_gamma_eps` (Lemma 1).
- `Papers/arxiv_2112_06527/RefutedWitnessHelpers.lean`: `fairCoin`, `stepFiltration`, `constBotFiltration`, exact essential-supremum evaluators, and counterexample processes.
- `Papers/arxiv_2112_06527/RefutedClaims.lean`: `nonvacuity_stopping_game_hypotheses` and monotonicity/stopping-time disproofs (`disproof_lemma_monotonicity_stopping_tau`, `disproof_lemma_monotonicity_stopping_nu` + `_canonical`).
- `Papers/arxiv_2112_06527/RefutedHamadene.lean`: step-optimality and Hamadene disproofs (`disproof_lemma_step_optimality`, `disproof_prop_hamadene`, `disproof_prop_hamadene_strict` + `_canonical`).
- `Papers/arxiv_2112_06527/RefutedEquilibrium.lean`: Eq. (22), Corollary 1, and Theorem 2 disproofs (`disproof_cor_equivalence`, `disproof_thm_equilibrium` + `_canonical`).
