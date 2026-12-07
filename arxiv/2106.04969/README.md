# Feedback Capacity Formulas of AGN Channels Driven by Nonstationary ARMA Noise

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.04969v1` (*Feedback Capacity Formulas of AGN Channels Driven by Nonstationary Autoregressive Moving Average Noise*, by Stelios Louka, Christos Kourtellaris, and Charalambos D. Charalambous), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing the compiled source `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex` (`arXiv:2106.04969v1`, *Feedback Capacity Formulas of AGN Channels Driven by Nonstationary Autoregressive Moving Average Noise*, by Stelios Louka, Christos Kourtellaris, and Charalambos D. Charalambous). Compiling counterexamples and amended formulations are proved in `Papers/arxiv_2106_04969/Errata.lean`, `Papers/arxiv_2106_04969/RiccatiStability.lean`, `Papers/arxiv_2106_04969/AdmissibleCapacity.lean`, and `Papers/arxiv_2106_04969/ClosedFormCapacity.lean`.

### 1. Theorem 2.2 (1)–(2): Stabilizing Condition on the $K_Z^\infty = 0$ Boundary

- **Location**: `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`, Section 2.2, Theorem 2.2 parts (1) and (2) (lines 782–785).
- **Note**:
  1. Part (1) states that for $K_1^o = 0$, under detectability of $\{A, C\}$ and unit-circle controllability of $\{A^*, B^{*,1/2}\}$, the DRE sequence converges to an ARE solution $K^\infty$ if and only if $\{A^*, B^{*,1/2}\}$ is stabilizable. The statement omits the requirement that the limit $K^\infty$ be *stabilizing* ($|F(K^\infty, \Lambda^\infty, K_Z^\infty)| < 1$). Along the boundary $K_Z^\infty = 0$ with $|\Lambda^\infty - a| > 1$ and $\Lambda^\infty + c - a \neq 0$, the zero-initialized DRE remains identically $K_t^o = 0$ and converges to the non-stabilizing ARE solution $K^\infty = 0$, even though stabilizability fails.
  2. Part (2) states that under the same hypotheses there exists a unique stabilizing nonnegative ARE solution $K^\infty \ge 0$ if and only if $\{A^*, B^{*,1/2}\}$ is stabilizable. In the same boundary regime ($K_Z^\infty = 0$, $|\Lambda^\infty - a| > 1$, $\Lambda^\infty + c - a \neq 0$), there *does* exist a unique positive stabilizing ARE solution $K^\infty = K_W ((\Lambda^\infty - a)^2 - 1) / (\Lambda^\infty + c - a)^2 > 0$ alongside the non-stabilizing solution $K^\infty = 0$; uniqueness holds when quantified over *all* nonnegative ARE solutions (or together with stability of every ARE solution).
- **Counterexample (`thm_ric_part1_counterexample`, `thm_ric_part2_counterexample`)**:
  Take $(a, c, K_W, \Lambda^\infty, K_Z^\infty) = (0, 1/2, 1, 2, 0)$. Here $\{A, C\} = \{1/2, 5/2\}$ is detectable and $\{A^*, B^{*,1/2}\} = \{-2, 0\}$ is unit-circle controllable ($|-2| = 2 \neq 1$), while stabilizability fails ($|-2| \not< 1$). Yet `tiDreSeq 0 (1/2) 1 0 2 0 k = 0` for all $k$, converging to the non-stabilizing ARE solution $K^\infty = 0$ ($|F(0, 2, 0)| = 2 > 1$), and $K^\infty = 12/25 > 0$ is the unique stabilizing nonnegative ARE solution ($|F(12/25, 2, 0)| = 1/2 < 1$).
- **Formalized statement**:
  - `tendsto_tiDreSeq_zero_stabilizing_iff` (`RiccatiStability.lean`): convergence of the zero-initialized DRE to a *stabilizing* ARE solution holds if and only if $\{A^*, B^{*,1/2}\}$ is stabilizable.
  - `existsUnique_isARESol_iff` and `existsUnique_isARESol_and_stabilizing_iff` (`RiccatiStability.lean`): existence of a unique nonnegative ARE solution (and stability of every nonnegative ARE solution) holds if and only if $\{A^*, B^{*,1/2}\}$ is stabilizable.

### 2. Theorem 2.3: Nonemptiness at $\kappa = 0$ and Non-Attainment of the Supremum

- **Location**: `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`, Section 2.3, Theorem 2.3 (lines 813–829).
- **Note**:
  1. Theorem 2.3 writes "provided there exists $\kappa > 0$ such that ${\cal P}^\infty(\kappa)$ is non-empty." In fact, ${\cal P}^\infty(\kappa)$ is nonempty for all $\kappa \ge 0$ (including $\kappa = 0$), as witnessed by $(a, 0) \in {\cal P}^\infty(\kappa)$ with $K^\infty = 0$.
  2. The theorem expresses $C^\infty(\kappa)$ in terms of a maximizing element $(\Lambda^\infty, K_Z^\infty) \in {\cal P}^\infty(\kappa)$. When $|c| > 1$, $a \neq c$, and $0 < \kappa \le \kappa_{\min}^*$, maximizing sequences approach the boundary $K_Z^\infty \downarrow 0$ with $|\Lambda^\infty - a| > 1$ (specifically, at $(a, c, K_W, \kappa) = (0, 2, 1, 1/6)$, $|\Lambda^\infty - a| \to \lambda^* \approx 1.406 > 1$, where stabilizability fails on the boundary $K_Z^\infty = 0$), so no maximum element exists inside ${\cal P}^\infty(\kappa)$.
- **Counterexamples (`thmf_zero_power_nonempty_counterexample`, `thmf_no_maximizer_counterexample`)**:
  - At $(a, c, K_W, \kappa) = (0, 2, 1, 0)$, ${\cal P}^\infty(0)$ is nonempty and every admissible pair achieves `tiFeedbackCapacity 0 2 1 0 = 0`.
  - At $(a, c, K_W, \kappa) = (0, 2, 1, 1/6)$, $\kappa > 0$ and ${\cal P}^\infty(1/6)$ is nonempty, yet no pair $p \in {\cal P}^\infty(1/6)$ maximizes `tiRate 0 2 1` over ${\cal P}^\infty(1/6)$.
- **Formalized statement**:
  - `thmf_capacity_eq_sSup` (`AdmissibleCapacity.lean`): $C^\infty(\kappa)$ equals the `sSup` of Cesàro information limits over ${\cal P}^\infty(\kappa)$ for all $\kappa \ge 0$, agreeing with the maximum whenever a maximizer exists (`thmf_eq_max_of_attained`).

### 3. Theorem 2.4: Minimal Power Threshold $\kappa_{\min}$, Parameter Regimes A–B, and Line 860

- **Location**: `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`, Section 2.3, Theorem 2.4 (Regimes A and B, the $\kappa_{\min}$ threshold) and line 860 (lines 838–860).
- **Discrepancies**:
  1. **Sign discrepancy in the $\kappa_{\min}$ threshold of Theorem 2.4**: Solving $K_Z^{\infty,*} = 0$ in the $K_Z^{\infty,*}$ formula of Theorem 2.4 (Eq. (II.52)) yields a quadratic in $\kappa$ whose larger root has rational term $c^2 + ac^3 - 2ac = -(2ac - ac^3 - c^2)$ and factor $|1 - ac|$ multiplying the radical. The printed $\kappa_{\min}$ expression in Theorem 2.4 has the opposite sign on $2ac - ac^3 - c^2$ (and omits the absolute value on $1 - ac$).
  2. **Unnecessary regime restrictions (Regimes A and B)**: Theorem 2.4 restricts $(a, c)$ to printed Regimes A and B (excluding $c = \pm\sqrt{2}$ as well as parameters outside those intervals). In fact, the closed-form solution $(\Lambda^{\infty,*}, K_Z^{\infty,*})$ is admissible with $K^{\infty,*} > 0$, $K_Z^{\infty,*} > 0$, and attains `evaCapacityFormula` for *all* $|c| > 1$, $a \neq c$, $K_W > 0$, and $\kappa > \kappa_{\min}^*(a, c, K_W)$.
  3. **Existence of beneficial feedback strategies outside Regimes A and B or for $\kappa \le \kappa_{\min}$ (line 860)**: Line 860 states that on the complements of Regimes A and B or for $\kappa \le \kappa_{\min}$, no feedback strategy exists. Whenever $K_W > 0$, $\kappa > 0$, $a \neq c$, and $ac \neq 1$ (including $|c| \le 1$ and $0 < \kappa \le \kappa_{\min}^*$), there exist admissible feedback strategies $(\Lambda^\infty, K_Z^\infty) \in {\cal P}^\infty(\kappa)$ with $\Lambda^\infty \neq 0$ achieving strictly higher rate than the i.i.d. nonfeedback strategy $(0, \kappa)$.
- **Counterexamples (`paperKappaMin_counterexample`, `theo_eva_outside_regimes_counterexample`, `theo_eva_sqrt_two_counterexample`, `theo_eva_complement_feedback_gain_counterexample`)**:
  - At $(a, c, K_W, \kappa) = (0, 2, 1, 1/6)$ inside printed Regime A, $\kappa_{\min}^{\mathrm{printed}} < 1/6 < \kappa_{\min}^*$ and $K_Z^{\infty,*}(0, 2, 1, 1/6) = -1/2 < 0$.
  - At $(a, c, K_W, \kappa) = (1, 2, 1, 1)$ (outside Regimes A and B) and at $(a, c, K_W, \kappa) = (0, \sqrt{2}, 1, 2)$ (excluded from Regime A), $\kappa > \kappa_{\min}^*$ holds and $(\Lambda^{\infty,*}, K_Z^{\infty,*})$ attains `tiFeedbackCapacity = evaCapacityFormula`.
  - At $(a, c, K_W, \kappa) = (0, 1/2, 1, 1)$ ($|c| < 1$) and $(a, c, K_W, \kappa) = (0, 2, 1, 1/6)$ ($0 < \kappa \le \kappa_{\min}^*$), `tiRate a c kW (0, κ) < tiFeedbackCapacity a c kW κ`.
- **Formalized statement**:
  - `trueKappaMin`, `theo_eva_repaired`, `unique_maximizer_theo_eva`, `tiRate_zero_lt_tiFeedbackCapacity_iff`, and `tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one` (`ClosedFormCapacity.lean`).

## Source & Attribution

- **Title**: *Feedback Capacity Formulas of AGN Channels Driven by Nonstationary Autoregressive Moving Average Noise*
- **Author(s)**: Stelios Louka, Christos Kourtellaris, Charalambos D. Charalambous
- **Copyright**: Copyright © 2021 Stelios Louka, Christos Kourtellaris, Charalambos D. Charalambous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.04969 (`arXiv:2106.04969v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex` (`arXiv:2106.04969v1`, Sections 1–2 up to `\end{document}`).
- **Mathematical coverage**:
  - State-space reformulation of first-order $\mathrm{ARMA}(a,c)$ Gaussian noise ($c \neq a$) and its $\mathrm{AR}(c)$ and $\mathrm{MA}(a)$ specializations (`Defs.lean`).
  - Finite-horizon equivalence between Cover–Pombra strictly causal Gaussian feedback policies and sequential generalized Kalman-filter policies, together with initial-state independence of $n$-FTFI capacity (`SequentialModel.lean`, `CoverPombra.lean`, `FiniteHorizon.lean`).
  - Scalar generalized difference and algebraic Riccati convergence, detectability, unit-circle controllability, and stabilizability (`RiccatiStability.lean`).
  - Time-invariant feedback capacity as a Cesàro limit independent of initial noise state, its variational `sSup` characterization, and asymptotic second-order / Gaussian stationarity of $(X_t, I_t)$ for all $a, c \in \mathbb{R}$ and of $(S_t, V_t, X_t, Y_t)$ for $|c| < 1$ (`AdmissibleCapacity.lean`, `AsymptoticStationarity.lean`).
  - Closed-form feedback capacity formulas in the unstable pole regime $|c| > 1$ above the sharp minimal power threshold $\kappa_{\min}^*$, uniqueness of the optimal strategy, strict superiority over i.i.d. nonfeedback inputs whenever $ac \neq 1$, and degenerate white-noise ($c = a$) and zero-power ($\kappa = 0$) reductions (`ClosedFormCapacity.lean`).
  - Closed-form nonfeedback achievable rates for i.i.d. Gaussian inputs, operational Cover–Pombra achievability, vanishing rate of zero-innovation feedback policies, and analytical comparison with Butman's bound on unstable $\mathrm{AR}(c)$ channels (`NonFeedbackRate.lean`). Numerical simulation plots (Figures 1.1–1.3 in the preprint) are represented through their exact analytical formulas and asymptotic comparisons rather than plot graphics.

## Module Map

- `Papers/arxiv_2106_04969.lean`: top-level import module re-exporting all submodules in `Papers.arxiv_2106_04969`.
- `Papers/arxiv_2106_04969/Defs.lean`: deterministic $\mathrm{ARMA}(a,c)$ state-space equivalence, Kalman-Riccati recursions, detectability/stabilizability predicates, Joseph form, monotonicity, contraction, and single-step Riccati identities.
- `Papers/arxiv_2106_04969/RiccatiStability.lean`: global convergence of the time-invariant DRE from any $K_0 \ge 0$ to the unique stabilizing ARE solution and repaired boundary equivalences at $K_Z = 0$.
- `Papers/arxiv_2106_04969/AdmissibleCapacity.lean`: admissible strategy sets ${\cal P}^\infty$ and ${\cal P}^\infty(\kappa)$, sum-of-squares and uniform bounds, Cesàro convergence independent of initial covariance, and variational `sSup` characterization.
- `Papers/arxiv_2106_04969/SequentialModel.lean`: finite-horizon sequential Gaussian model, conditional expectation optimality of the Kalman filter, independent Gaussian innovations, average power, and differential entropy.
- `Papers/arxiv_2106_04969/CoverPombra.lean`: Cover–Pombra strictly causal Gaussian input model and Hilbert-space innovation reduction.
- `Papers/arxiv_2106_04969/FiniteHorizon.lean`: achievability embedding of sequential policies into Cover–Pombra policies, uniform finite-horizon bounds, and Theorem 2.1 finite-horizon capacity equivalence.
- `Papers/arxiv_2106_04969/NonFeedbackRate.lean`: closed-form nonfeedback i.i.d. rate, operational achievability, zero-innovation degeneracy, and comparison against Butman's quartic bound on unstable $\mathrm{AR}(c)$ channels.
- `Papers/arxiv_2106_04969/AsymptoticStationarity.lean`: measure-theoretic Cesàro bridge from finite-horizon moments and entropies to `tiFeedbackCapacity` and asymptotic stationarity of $(X_t, I_t)$ and $(S_t, V_t, X_t, Y_t)$.
- `Papers/arxiv_2106_04969/ClosedFormCapacity.lean`: closed-form feedback capacity formulas, optimal strategy parameters, sharp minimal power threshold $\kappa_{\min}^*$, unique maximizer theorem, and strict feedback gain characterization.
- `Papers/arxiv_2106_04969/Errata.lean`: compiling counterexamples on genuine carriers for the source statement discrepancies in `arXiv:2106.04969v1`.

## Source Formalization Notes

Three statements in `arXiv:2106.04969v1` require boundary or algebraic refinements so that they hold unconditionally as stated; see `## Formalization Notes` and `Papers/arxiv_2106_04969/Errata.lean` for details, counterexamples, and amended formulations.
