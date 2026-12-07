# A Globally Convergent Distributed Jacobi Scheme for Block-Structured Nonconvex Constrained Optimization Problems (`arXiv:2112.09027v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` for detailed derivations of the four minor statement
discrepancies in `arXiv:2112.09027v1` and their repairs, verified by the following theorems in
`Papers/arxiv-2112.09027/ErrataWitnesses.lean`:

- `Papers.arxiv_2112_09027.exists_counterexample_off_by_one_phi1_at_K_eq_one`
- `Papers.arxiv_2112_09027.exists_counterexample_complexity_without_energy_bound`
- `Papers.arxiv_2112_09027.exists_counterexample_printed_dualPerturbX_sign`
- `Papers.arxiv_2112_09027.exists_joint_nonvacuity_and_counterexample_rho_uniform_eps5`

### Source & Attribution

- **Title**: *A Globally Convergent Distributed Jacobi Scheme for Block-Structured Nonconvex Constrained Optimization Problems*
- **Author(s)**: Anirudh Subramanyam, Youngdae Kim, Michel Schanen, François Pacaud, Mihai Anitescu
- **Copyright**: Copyright © 2021 Anirudh Subramanyam, Youngdae Kim, Michel Schanen, François Pacaud, Mihai Anitescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09027 (`arXiv:2112.09027`, `arXiv:2112.09027v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

### Overview

During the Lean 4 formalization of `arXiv:2112.09027v1`, four minor statement discrepancies were
identified in the compiled LaTeX source (`algorithm.tex`, `global_convergence.tex`, and
`local_convergence.tex`). None of the four affects the paper's main mathematical conclusions: each
arises from an index boundary, an implicit initialization convention, a sign transcription typo, or
a quantifier-ordering shorthand that is straightforwardly repaired so that all main-text and
appendix results hold in full.

For each item below, `Papers/arxiv-2112.09027/ErrataWitnesses.lean` provides a concrete
counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, and
`Quot.sound`) satisfying the paper's standing and local assumptions, alongside the sharp repaired
statement proved in the main formalization modules.

---

### 1. Off-by-One Lyapunov Index $\Phi^1 - \Phi^K$ vs. $\Phi^0 - \Phi^K$ at $K = 1$

- **Source locations (`arXiv:2112.09027v1`)**:
  - Lemma 4 (`global_convergence.tex:150`)
  - Proposition 2 (`global_convergence.tex:204`)
  - Theorem 1 (`algorithm.tex:65`, dual residual bound at `algorithm.tex:75`)
- **Note**:
  Lemma 2 (`global_convergence.tex:26`) establishes the per-step Lyapunov decrease for $\Delta \Phi^k = \Phi^k - \Phi^{k-1}$ for all $k \ge 1$, where $\Phi^0 := \mathcal{L}(x^0, z^0, \lambda^0) + \frac{\tau_z}{4}\|\Delta z^0\|^2$ (`algorithm.tex:61`). Summing $\Delta \Phi^k$ over $k \in \{1, \dots, K\}$ telescopes to $\Phi^K - \Phi^0 = -(\Phi^0 - \Phi^K)$ rather than $-(\Phi^1 - \Phi^K)$. At $K = 1$, $\Phi^1 - \Phi^1 = 0$, so the printed $\Phi^1 - \Phi^K$ upper bounds in Lemma 4, Proposition 2, and Theorem 1 force $\|\Delta z^1\| = 0$, $\|A_t \Delta x_t^1\| = 0$, and $\delta_t(x_t^1, \lambda^1) = 0$ even when the first proximal Jacobi step moves nontrivially. (By contrast, Proposition 1 at `global_convergence.tex:161` uses $\Phi^1 - \hat\Phi$ for the primal residual $\pi^j$ and holds literally for all $K \ge 1$ via $\Phi^0 - \Phi^K$ on the increment term or square completion; when $K \ge 2$, restricting the average to $k \in \{2, \dots, K\}$ also yields $\Phi^1 - \Phi^K$ with denominator $K - 1$.)
- **Counterexample in Lean**:
  - `Papers.arxiv_2112_09027.exists_counterexample_off_by_one_phi1_at_K_eq_one` (`Papers/arxiv-2112.09027/ErrataWitnesses.lean`)
- **Amended statements in Lean**:
  - `Papers.arxiv_2112_09027.BlockProblem.exists_delta_x_delta_z_bounds` and `Papers.arxiv_2112_09027.BlockProblem.exists_delta_x_delta_z_bounds_from_one` (`Papers/arxiv-2112.09027/GlobalConvergence.lean`, using $\Phi^0 - \Phi^K$ for $K \ge 1$ and $\Phi^1 - \Phi^K$ over $j \in \{2, \dots, K\}$ with factor $(K - 1)^{-1}$ for $K \ge 2$)
  - `Papers.arxiv_2112_09027.BlockProblem.exists_dual_residual_bound` (`Papers/arxiv-2112.09027/GlobalConvergence.lean`)
  - `Papers.arxiv_2112_09027.BlockProblem.global_convergence_bounds` (`Papers/arxiv-2112.09027/AdaptiveTuning.lean`, proving both the literal $\Phi^1 - \hat\Phi$ primal bound of Proposition 1 and the repaired $\Phi^0 - \Phi^K$ dual bound for all $K \ge 1$)

---

### 2. Initial Lyapunov Energy Bound in the $O(\varepsilon^{-4}) \to O(\varepsilon)$ Complexity Claim

- **Source location (`arXiv:2112.09027v1`)**:
  - Theorem 1 (`algorithm.tex:77`)
- **Formalization note**:
  Under the $\varepsilon$-dependent parameter schedule $\theta = \varepsilon^{-2}$, $\rho = 64 \varepsilon^{-2}$, $\tau_x = 256(T - 1)\varepsilon^{-2}$, $\tau_z = 2\varepsilon^{-2}$ (`algorithm.tex:79`), the initial Lyapunov value $\Phi^0 = \sum_t f_t(x_t^0) + \frac{\theta}{2}\|z^0\|^2 + (\lambda^0)^\top(A x^0 + z^0 - b) + \frac{\rho}{2}\|A x^0 + z^0 - b\|^2 + \frac{\tau_z}{4}\|\Delta z^0\|^2$ depends on $\varepsilon$. If $(x^0, z^0, \lambda^0)$ is allowed to vary arbitrarily with $\varepsilon$ (or if $A x^0 + z^0 \ne b$ so that $\frac{\rho}{2}\|A x^0 + z^0 - b\|^2 = \Theta(\varepsilon^{-2})$), $\Phi^0 - \hat\Phi$ can grow as $\Omega(\varepsilon^{-2})$, preventing $O(\varepsilon)$ stationarity in $O(\varepsilon^{-4})$ steps. In particular, on a disconnected compact constraint set $X_0 = \{0, 1\}$, initializing at an isolated infeasible point $x_0^0 = 1$ with $z^0 = -1$ and $\lambda^0 = \theta$ yields a stationary Algorithm 1 fixed point with constant primal residual $\pi(x^k) = 1$ for all $k \ge 0$ because $\Phi^0 = \frac{1}{2}\varepsilon^{-2}$. Making explicit either an $\varepsilon$-uniform bound $\Phi^0 \le M_0$ (achieved, for instance, by setting the auxiliary slack to $z^0 = b - A x^0$ when $b - A x^0 = O(\varepsilon)$, or by any primal-feasible initialization $A x^0 = b$, $z^0 = 0$, $\|\lambda^0\| \le M_\lambda$) yields the stated $O(\varepsilon^{-4}) \to O(\varepsilon)$ rate.
- **Counterexample in Lean**:
  - `Papers.arxiv_2112_09027.exists_counterexample_complexity_without_energy_bound` (`Papers/arxiv-2112.09027/ErrataWitnesses.lean`)
- **Amended statements in Lean**:
  - `Papers.arxiv_2112_09027.BlockProblem.global_convergence_complexity_of_lyapunovZero_le` (`Papers/arxiv-2112.09027/AdaptiveTuning.lean`, explicit $O(\varepsilon)$ bound at $K \ge \lceil \varepsilon^{-4} \rceil$ under $\Phi^0 \le M_0$)
  - `Papers.arxiv_2112_09027.BlockProblem.global_convergence_complexity_of_isFeasible_init` (`Papers/arxiv-2112.09027/AdaptiveTuning.lean`, corollary for any feasible $x^0$ with $z^0 = 0$ and bounded $\lambda^0$)

---

### 3. Sign of the $\rho A_t^\top \Delta z^k$ Term in Equation (15b) and Lemma 6

- **Source locations (`arXiv:2112.09027v1`)**:
  - Equation (15b) (`algorithm.tex:153`)
  - Lemma 6 (`local_convergence.tex:51`)
- **Note**:
  Equation (15b) (`algorithm.tex:153`) prints
  $$d_t^k := \rho A_t^\top A_{\ne t}\Delta x_{\ne t}^k - \rho A_t^\top \Delta z^k - \tau_x A_t^\top A_t \Delta x_t^k.$$
  In the proof of Lemma 6 (`local_convergence.tex:62`), the first-order optimality condition of the $x_t$-subproblem contains
  $$A_t^\top \lambda^{k-1} + \rho A_t^\top(A_t x_t^k + A_{\ne t} x_{\ne t}^{k-1} + z^{k-1} - b) + \tau_x A_t^\top A_t \Delta x_t^k.$$
  Substituting $\lambda^{k-1} = \lambda^k - \rho(A x^k + z^k - b)$ gives
  $$A_t^\top \lambda^k - \rho A_t^\top A_{\ne t}\Delta x_{\ne t}^k - \rho A_t^\top \Delta z^k + \tau_x A_t^\top A_t \Delta x_t^k = A_t^\top \lambda^k - \bigl(\rho A_t^\top A_{\ne t}\Delta x_{\ne t}^k + \rho A_t^\top \Delta z^k - \tau_x A_t^\top A_t \Delta x_t^k\bigr),$$
  so matching $\nabla f_t(x_t^k) + \nabla c_t(x_t^k)\mu_t^k + A_t^\top \lambda^k - d_t^k = 0$ (`local_convergence.tex:69`) requires $+\rho A_t^\top \Delta z^k$ rather than $-\rho A_t^\top \Delta z^k$ in $d_t^k$. Indeed, the paper's own contraction derivation in Proposition 3 (`local_convergence.tex:297`) uses $+\rho (\Delta z^k)^\top A_t (x_t^k - x_t^*)$, confirming that the minus sign in Equation (15b) is a typographical slip. With the printed minus sign, $(x^1, z^1)$ fails the KKT stationarity condition of $S(p^1, d^1)$ by $2\rho A_t^\top \Delta z^1 \ne 0$.
- **Counterexample in Lean**:
  - `Papers.arxiv_2112_09027.exists_counterexample_printed_dualPerturbX_sign` (`Papers/arxiv-2112.09027/ErrataWitnesses.lean`, using `BlockProblem.printedDualPerturbX`)
- **Amended definitions and theorems in Lean**:
  - `Papers.arxiv_2112_09027.BlockProblem.dualPerturbX` (`Papers/arxiv-2112.09027/AdaptiveTuning.lean`, defined with $+\rho A_t^\top \Delta z^k$)
  - `Papers.arxiv_2112_09027.BlockEqProblem.iterates_eq_perturbed_sensitivity` (`Papers/arxiv-2112.09027/LocalPrelims.lean`, Lemma 6)

---

### 4. Dependence of $\varepsilon_5$ on $(\rho, \tau_x, \tau_z)$ in Lemma 9

- **Source location (`arXiv:2112.09027v1`)**:
  - Lemma 9 (`local_convergence.tex:163`)
- **Note**:
  Lemma 9 writes "There exist $\rho_3, \varepsilon_5 > 0$ such that for all $\rho > \rho_3$ and $k \ge 1$ where $(D x^{k-1}, z^{k-1}, \lambda^{k-1}) \in B_{\varepsilon_5}((D x^*, z^*, \lambda^*))$, we have $(x^k, z^k, \mu^k, \lambda^k) \in B_{\min\{\varepsilon_2, \varepsilon_3\}}((x^*, z^*, \mu^*, \lambda^*))$." As noted at the start of the proof (`local_convergence.tex:171`), the subproblem solution map $G$ is constructed "for fixed choices of $\rho, \theta, \tau_x, \tau_z$ in Algorithm 1": because the augmented Lagrangian penalty $\rho(A_t x_t^k + A_{\ne t} x_{\ne t}^{k-1} + z^{k-1} - b)$ scales initial slack/coupling perturbations by $\rho$, a fixed nonzero perturbation $z^0 - z^* = (\delta, 0)$ of size $<\varepsilon_5$ produces a subproblem multiplier shift $\|\mu^1 - \mu^*\| \ge (\rho - \theta)\delta \to \infty$ as $\rho \to \infty$. Reversing the quantifier order so that $\varepsilon_5 > 0$ is chosen after fixing $\rho > \rho_3$ and $\tau_x, \tau_z > 0$ matches the proof of Lemma 9 and suffices for Proposition 3 (`local_convergence.tex:264`) and Theorem 2 (`algorithm.tex:158`), where $\varepsilon' > 0$ is chosen for fixed $\rho > \bar{\rho}$, $\tau_x > 0$, and $\tau_z > 0$.
- **Counterexample and joint `(A1)–(A9)` non-vacuity witness in Lean**:
  - `Papers.arxiv_2112_09027.exists_joint_nonvacuity_and_counterexample_rho_uniform_eps5` (`Papers/arxiv-2112.09027/ErrataWitnesses.lean`)
- **Amended statements in Lean**:
  - `Papers.arxiv_2112_09027.BlockEqProblem.exists_subproblem_sensitivity` (`Papers/arxiv-2112.09027/SubproblemSensitivity.lean`, Lemma 9 with $\varepsilon_5$ chosen after $(\rho, \tau_x, \tau_z)$)
  - `Papers.arxiv_2112_09027.BlockEqProblem.local_convergence_prop` and `Papers.arxiv_2112_09027.BlockEqProblem.local_convergence_thm` (`Papers/arxiv-2112.09027/LocalConvergence.lean`, Proposition 3 and Theorem 2)

---

### 5. Explicit Hypotheses in Proposition 3 ($\lambda^0 = -\theta z^0$) and Theorem 2 ($C_0$ Energy Bound)

- **Source locations (`arXiv:2112.09027v1`)**:
  - Proposition 3 (`local_convergence.tex:264-270`)
  - Theorem 2 (`algorithm.tex:158-174`)
- **Formalization notes**:
  - **Proposition 3 (`BlockEqProblem.local_convergence_prop`)**: The proof of Proposition 3 (`local_convergence.tex:266, 337`) telescopes using $\Delta z^0 = -\tau_z^{-1}(\lambda^0 + \theta z^0) = 0$. The formalization makes this initialization condition `(seq 0).lam = -(θ • (seq 0).z)` ($\lambda^0 = -\theta z^0$) explicit, matching Theorem 2 (`algorithm.tex:168`).
  - **Theorem 2 (`BlockEqProblem.local_convergence_thm`)**: While $\delta_t(x_t^*, \lambda^*) = 0$ holds unconditionally under (A5)–(A7), obtaining the $\varepsilon$-dependent primal residual rate $\pi(x^*) = \|z^*\| = O(\varepsilon)$ at $\theta = \varepsilon^{-2}$ requires an $\varepsilon$-uniform upper bound `hEnergy`: $\sum_{t=1}^T f_t(x_t^*) + \frac{\theta}{2}\|z^*\|^2 \le C_0$, which yields $\pi(x^*) \le \sqrt{2\max\{C_0 - \hat\Phi, 0\}}\,\varepsilon$. For any global minimizer $(x^*, z^*)$ of the quadratic penalty problem (2), this bound holds automatically with $C_0 = \sum_{t=1}^T f_t(x_{\mathrm{feas}, t})$ by Assumption (A4), formalized in the companion corollary `BlockEqProblem.local_convergence_thm_of_isGlobalMin`.

## Source & Attribution

- **Title**: *A Globally Convergent Distributed Jacobi Scheme for Block-Structured Nonconvex Constrained Optimization Problems*
- **Author(s)**: Anirudh Subramanyam, Youngdae Kim, Michel Schanen, François Pacaud, Mihai Anitescu
- **Copyright**: Copyright © 2021 Anirudh Subramanyam, Youngdae Kim, Michel Schanen, François Pacaud, Mihai Anitescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09027 (`arXiv:2112.09027`, `arXiv:2112.09027v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

This directory formalizes `arXiv:2112.09027v1` in Lean 4 inside `namespace Papers.arxiv_2112_09027`.
The paper develops and analyzes a distributed proximal Jacobi augmented Lagrangian algorithm for
linearly coupled block-structured nonconvex optimization problems
$$\min_{x_1, \dots, x_T}\; \sum_{t=1}^T f_t(x_t) \quad \text{subject to} \quad x_t \in X_t \;\; (t \in [T]), \quad \sum_{t=1}^T A_t x_t = b,$$
relaxing the coupling constraint via a quadratic slack penalty $\frac{\theta}{2}\|z\|^2$ on
$\sum_{t=1}^T A_t x_t + z = b$ and solving block-separable proximal augmented Lagrangian subproblems
in parallel.

- **Global convergence** (§1, §2.1, §2.2, §2.4, Appendix A): Under compact block sets $X_t$, $C^2$
  objectives $f_t$, full row rank of $A = [A_1 \cdots A_T]$, and feasibility (`(A1)–(A4)`), every
  Algorithm 1 trajectory decreases a proximal augmented Lagrangian Lyapunov sequence $\Phi^k$
  bounded below by $\hat\Phi = \min_{x \in X} \sum_t f_t(x_t)$ whenever $\eta_x, \eta_z > 0$,
  achieving $O(\varepsilon)$-approximate Mordukhovich limiting-normal-cone stationarity in
  $O(\varepsilon^{-4})$ iterations (improved to $O(\varepsilon^{-2})$ for the penalized formulation
  in Remark 1), together with adaptive parameter stabilization for Algorithm 2.
- **Local convergence** (§2.3, Appendix B): Under equality-constrained $C^2$ block descriptions
  $X_t = \{x_t \mid c_t(x_t) = 0\}$, full-row-rank Jacobian LICQ, second-order sufficiency,
  subproblem LICQ, and regular local-minimizer selection (`(A5)–(A9)`), parametric nonlinear
  programming sensitivity of $S(p, d)$ combined with augmented-Lagrangian lower and envelope upper
  bounds yields single-step contraction in a weighted condensed norm on $(D(x - x^*), z - z^*,
  \lambda - \lambda^*)$ and Q-sublinear convergence in $\|\cdot\|_\dagger$ to an
  $\varepsilon$-approximate second-order local minimizer $x^*$.
- **Sections without formal claims**: Section 3 (`experiments.tex:2`) reports numerical experiments
  on multi-period AC optimal power flow test cases, and Section 4 (`conclusion.tex:2`)
  gives concluding remarks; neither contains mathematical definitions or theorems.

---

## Module Architecture

- `Papers/arxiv-2112.09027.lean`: Umbrella entry point re-exporting all submodules below.
- `Papers/arxiv-2112.09027/Defs.lean`: Problem formulation `BlockProblem`, standing assumptions
  `HasStandingAssumptions` (`(A1)–(A4)`), Mordukhovich stationarity `IsStationary`, primal and dual
  residuals `primalResidual` and `dualResidual`, augmented Lagrangians `augLag` and `blockAugLag`,
  Algorithm 1 (`IsJacobiStep`, `IsJacobiSeq`), Lyapunov function `lyapunov`, sequence `lyapunovSeq`,
  lower bound `lyapunovLowerBound`, and positivity weights `etaX`, `etaZ`.
- `Papers/arxiv-2112.09027/GlobalConvergence.lean`: Constructive existence of Algorithm 1 steps and
  infinite trajectories (`exists_isJacobiStep`, `exists_isJacobiSeq`), increment sequences, and
  Appendix A Lemmas 1–4 and Propositions 1–2.
- `Papers/arxiv-2112.09027/AdaptiveTuning.lean`: Main-text Theorem 1 (`global_convergence_bounds`,
  `global_convergence_complexity_of_lyapunovZero_le`,
  `global_convergence_complexity_of_isFeasible_init`), Remark 1
  (`penalized_stationarity_complexity_inv_sq`), perturbation vectors (`primalPerturb`,
  `dualPerturbX`, `dualPerturbZ`), and Algorithm 2 (`AdaptiveTuningConfig`, `AdaptiveTuningState`,
  invariants, finite stabilization, and approximate stationarity).
- `Papers/arxiv-2112.09027/LocalPrelims.lean`: Equality-constrained block problem `BlockEqProblem`,
  full Lagrangians `fullLagrangian` and `penalizedLagrangian`, constraint Jacobian
  `constraintJacobian`, Assumptions `(A5)–(A9)`, Remark 2 (`posDef_proximal_dominates_gram`),
  perturbed nonlinear program `perturbedNLP`, Lemma 5 (`exists_perturbed_nlp_sensitivity`),
  subproblem multiplier uniqueness (`existsUnique_subproblem_mult`), and Lemma 6
  (`iterates_eq_perturbed_sensitivity`).
- `Papers/arxiv-2112.09027/LocalBounds.lean`: Normed-space Debreu quadratic-form lemma
  (`exists_quadForm_add_norm_sq_pos_on_subspace`), Lemma 7 (`exists_augmented_lower_bound`), and
  Lemma 8 (`exists_perturbed_upper_bound`, `perturbed_upper_bound_at_iterate`).
- `Papers/arxiv-2112.09027/SubproblemSensitivity.lean`: Condensed carrier `CondensedVec` and map
  `condensedState`, Lemma 9 (`exists_subproblem_sensitivity`), Lemma 10
  (`tendsto_perturbations_zero`), and Lemma 11 (`weightedOpR` and inner-product identities).
- `Papers/arxiv-2112.09027/LocalConvergence.lean`: Weighted norms `starNorm` and `daggerNorm`,
  single-step contraction Equation (18) (`local_contraction_step`), Proposition 3
  (`local_convergence_prop`), exact vanishing `dualResidual_xStar_eq_zero`, and Theorem 2
  (`local_convergence_thm`, `local_convergence_thm_of_isGlobalMin`).
- `Papers/arxiv-2112.09027/ErrataWitnesses.lean`: Counterexamples to the four minor source statement
  discrepancies documented in `## Formalization Notes` and joint non-vacuity witnesses
  for `(A1)–(A9)` on coupled unit circles $S^1 \times S^1$.
- **Reusable shared infrastructure (`PaperLib`)**:
  `PaperLib/Optimization/NonlinearProgramming/ParametricSensitivity.lean`
  (`PaperLib.Optimization.NonlinearProgramming.ParametricSensitivity`) formalizes parametric
  equality-constrained nonlinear programming sensitivity on finite-dimensional normed spaces under
  LICQ and SSOSC (Fiacco 1976, Theorem 2.1) together with the parametric optimal-value envelope
  derivative theorem (Bertsekas 2014, Proposition 1.28).

---

## Source-to-Lean Correspondence

| Source Item (`arXiv:2112.09027v1`) | Location | Lean Declaration(s) in `Papers.arxiv_2112_09027` | Notes |
|:--- |:--- |:--- |:--- |
| Block problem (1), feasibility, coupling operators $A, A_{\ne t}, D$ | `introduction.tex:8`, `introduction.tex:122` | `BlockProblem`, `BlockProblem.IsFeasible`, `BlockProblem.couplingMap`, `BlockProblem.couplingMapExcept`, `BlockProblem.blockDiagMap` | Euclidean block spaces `BlockVec n`, `DualVec m` |
| Quadratic penalty problem (2) | `introduction.tex:49` | `BlockEqProblem.basePenalizedObj`, `BlockEqProblem.HasPenalizedLICQ`, `BlockProblem.penalized_stationarity_complexity_inv_sq` | Slack penalty $\sum_t f_t(x_t) + \frac{\theta}{2}\|z\|^2$ |
| Standing Assumptions (A1)–(A4) | `introduction.tex:140` | `BlockProblem.HasStandingAssumptions`, `BlockProblem.surjective_couplingMap_iff_linearIndependent_rows` | Compact $X_t \ne \emptyset$, $C^2$ $f_t$, full-row-rank $A$, feasible $x$ |
| Stationarity (3a)–(3b) & residuals $\pi, \delta_t$ (4a)–(4b) | `introduction.tex:150`, `introduction.tex:158` | `BlockProblem.IsStationary`, `BlockProblem.primalResidual`, `BlockProblem.dualResidual`, `BlockProblem.isStationary_iff_residuals_zero` | Limiting normal cone `VariationalAnalysis.innerLimitingNormalCone` |
| Augmented Lagrangians $\mathcal{L}$ (5) & $\mathcal{L}(x_t; \cdot)$ (6) | `introduction.tex:169`, `introduction.tex:178` | `BlockProblem.augLag`, `BlockProblem.blockAugLag`, `BlockProblem.augLag_blockUpdate`, `BlockProblem.augLag_sub_augLag_eq_blockAugLag_sub` | Exact single-block difference identity |
| Algorithm 1: Basic distributed proximal Jacobi scheme | `algorithm.tex:6` | `BlockIterate`, `BlockProblem.IsJacobiStep`, `BlockProblem.IsJacobiSeq`, `BlockProblem.exists_isJacobiStep`, `BlockProblem.exists_isJacobiSeq` | Includes constructive existence of warm-started trajectories |
| Candidate Lyapunov function $\Phi$, $\Phi^k$, $\hat\Phi$, $\Delta x^k, \Delta z^k, \Delta \lambda^k, \Delta \Phi^k$ | `algorithm.tex:48`, `algorithm.tex:56`, `algorithm.tex:60` | `BlockProblem.lyapunov`, `BlockProblem.lyapunovSeq`, `BlockProblem.lyapunovLowerBound`, `deltaX`, `deltaZ`, `deltaLam`, `BlockProblem.deltaPhi`, `BlockProblem.exists_isMinOn_sum_f` | Attained minimum $\hat\Phi$ on compact $X$ |
| Weights $\eta_x, \eta_z$ & Theorem 1 (Global convergence) | `algorithm.tex:65` | `etaX`, `etaZ`, `BlockProblem.global_convergence_bounds`, `BlockProblem.global_convergence_complexity_of_lyapunovZero_le`, `BlockProblem.global_convergence_complexity_of_isFeasible_init` | Dual bound uses $\Phi^0 - \Phi^K$; complexity makes $\Phi^0 \le M_0$ explicit (see `## Formalization Notes` §§1–2) |
| Remark 1 ($O(\varepsilon^{-2})$ iteration complexity) | `algorithm.tex:91` | `BlockProblem.penalized_stationarity_complexity_inv_sq` | $O(\varepsilon^{-2})$ stationarity for the penalized formulation |
| Full Lagrangians $\Lambda, \Lambda_\theta$ (13)–(14) & Assumptions (A5)–(A9) | `algorithm.tex:101`, `algorithm.tex:107` | `BlockEqProblem`, `BlockEqProblem.fullLagrangian`, `BlockEqProblem.penalizedLagrangian`, `BlockEqProblem.constraintJacobian`, `BlockEqProblem.HasEqualityConstraints`, `BlockEqProblem.HasPenalizedLICQ`, `BlockEqProblem.HasPenalizedSSOSC`, `BlockEqProblem.HasSubproblemLICQ`, `BlockEqProblem.HasRegularSubproblemSelection`, `injective_toEuclideanLin_iff_linearIndependent_cols` | Multiplier uniqueness proved in `existsUnique_penalized_kkt_of_hasPenalizedLICQ` |
| Remark 2 (Positive-definite proximal weight $P_t \succeq A_t^\top A_t$) | `algorithm.tex:141` | `posDef_proximal_dominates_gram` | Coercivity, injectivity, and seminorm dominance |
| Perturbations $p^k, d_t^k, d_z^k$ (15a)–(15c) | `algorithm.tex:150` | `BlockProblem.primalPerturb`, `BlockProblem.dualPerturbX`, `dualPerturbZ`, `BlockProblem.dualPerturb`, `BlockProblem.perturbParam` | Repaired $+\rho A_t^\top \Delta z^k$ sign in `dualPerturbX` (see `## Formalization Notes` §3) |
| Theorem 2 (Local convergence) | `algorithm.tex:158` | `BlockEqProblem.local_convergence_thm`, `BlockEqProblem.local_convergence_thm_of_isGlobalMin`, `BlockEqProblem.dualResidual_xStar_eq_zero` | Q-sublinear $\|\cdot\|_\dagger$ monotonicity, $\pi(x^*) \le \sqrt{2\max\{C_0 - \hat\Phi, 0\}}\,\varepsilon = O(\varepsilon)$ (under `hEnergy`, or unconditionally at global minimizers via `local_convergence_thm_of_isGlobalMin`), $\delta_t(x_t^*, \lambda^*) = 0$, and strict second-order sufficiency on $\ker J(x^*)$ |
| Algorithm 2: Adaptive distributed proximal Jacobi scheme | `algorithm.tex:185` | `AdaptiveTuningConfig`, `AdaptiveTuningState`, `AdaptiveTuningConfig.initState`, `AdaptiveTuningConfig.nextState`, `AdaptiveTuningConfig.ShouldStop`, `BlockProblem.IsAdaptiveJacobiSeq`, `AdaptiveTuningConfig.stateInvariant_nextState`, `etaX_at_cap`, `etaZ_at_omega_thirty_two`, `BlockProblem.not_lyapunov_trigger_of_eta_nonneg`, `AdaptiveTuningConfig.eventually_const_state_of_theta_const`, `BlockProblem.exists_stationary_of_adaptive_stabilized` | Formalizes transition rules, parameter bounds, stabilization, and stationarity |
| Lemma 1 ($\lambda^k = -\theta z^k - \tau_z \Delta z^k$) | `global_convergence.tex:12` | `BlockProblem.lam_eq_neg_theta_z_sub_tauZ_deltaZ`, `BlockProblem.deltaLam_eq` | Holds for all $k \ge 0$ |
| Lemma 2 (Lyapunov descent) | `global_convergence.tex:26` | `BlockProblem.lyapunov_descent` | One-step decrease bound for all $k \ge 1$ |
| Lemma 3 ($\Phi^k \ge \hat\Phi$ and monotonicity) | `global_convergence.tex:112` | `BlockProblem.lyapunovSeq_ge_lowerBound` | Includes $\Phi^k \le \Phi^{k-1}$ when $\eta_x, \eta_z \ge 0$ |
| Lemma 4 (Increment bounds for $\Delta z^j$ and $A_t \Delta x_t^j$) | `global_convergence.tex:150` | `BlockProblem.exists_delta_x_delta_z_bounds`, `BlockProblem.exists_delta_x_delta_z_bounds_from_one` | Uses $\Phi^0 - \Phi^K$ for $K \ge 1$ and $\Phi^1 - \Phi^K$ for $K \ge 2$ (see `## Formalization Notes` §1) |
| Proposition 1 (Primal residual bound) | `global_convergence.tex:161` | `BlockProblem.exists_primal_residual_bound`, `thirty_two_mul_lt_of_etaZ_pos` | Proves $\rho > 32\theta$ and the literal $\Phi^1 - \hat\Phi$ bound for all $K \ge 1$ |
| Proposition 2 (Dual residual bound) | `global_convergence.tex:204` | `BlockProblem.exists_dual_residual_bound`, `BlockProblem.subproblem_stationarity_mem_neg_normalCone`, `BlockProblem.dualResidual_le_of_step` | Uses $\Phi^0 - \Phi^K$ for $K \ge 1$ (see `## Formalization Notes` §1) |
| Perturbed NLP $S(p, d)$ & Lemma 5 (Sensitivity of $S(p, d)$) | `local_convergence.tex:9`, `local_convergence.tex:25` | `BlockEqProblem.perturbedNLP`, `BlockEqProblem.exists_perturbed_nlp_sensitivity` | Instantiates `Optimization.exists_parametric_contDiff_localMinOn_of_licq_ssosc` |
| Lemma 6 (Iterates match sensitivity trajectory) | `local_convergence.tex:51` | `BlockEqProblem.existsUnique_subproblem_mult`, `BlockEqProblem.iterates_eq_perturbed_sensitivity` | Uses repaired `dualPerturbX` (see `## Formalization Notes` §3) |
| Lemma 7 (Augmented Lagrangian lower bound) | `local_convergence.tex:83` | `exists_quadForm_add_norm_sq_pos_on_subspace`, `BlockEqProblem.exists_augmented_lower_bound` | Radius $\varepsilon_3 > 0$ independent of $\rho > \rho_1$ |
| Lemma 8 (Perturbed optimal-value upper bound) | `local_convergence.tex:123` | `BlockEqProblem.exists_perturbed_upper_bound`, `BlockEqProblem.perturbed_upper_bound_at_iterate` | Radius $\varepsilon_4 > 0$ independent of $\rho > \rho_2$ |
| Lemma 9 (Subproblem sensitivity) | `local_convergence.tex:163` | `BlockProblem.diagMap`, `BlockProblem.condensedState`, `BlockEqProblem.exists_subproblem_sensitivity` | Radius $\varepsilon_5 > 0$ chosen after $(\rho, \tau_x, \tau_z)$ (see `## Formalization Notes` §4) |
| Lemma 10 ($p^k \to 0$ and $d^k \to 0$) | `local_convergence.tex:216` | `BlockProblem.tendsto_perturbations_zero` | Summability of $\|\Delta z^k\|^2$ and $\|A_t \Delta x_t^k\|^2$ implies $(p^k, d^k) \to 0$ |
| Lemma 11 (Polarization identities & operator $R$) | `local_convergence.tex:227` | `two_inner_eq_norm_add_sq_sub`, `two_inner_sub_eq_norm_sub_sq`, `weightedOpR`, `inner_weightedOpR`, `inner_weightedOpR_symm`, `inner_weightedOpR_self`, `two_inner_weightedOpR_sub`, `inner_weightedOpR_bounds`, `BlockProblem.sum_norm_sq_sub_coupling_eq_weightedOpR` | Spectral bounds $\tilde\eta_x \|u\|^2 \le \langle u, R u\rangle \le (\rho + \tau_x)\|u\|^2$ |
| Contraction (18) & Proposition 3 (Local convergence to $(x^*, z^*, \mu^*, \lambda^*)$) | `local_convergence.tex:264`, `local_convergence.tex:325` | `starNorm`, `daggerNorm`, `starNormSq_bounds`, `BlockEqProblem.local_contraction_step`, `BlockEqProblem.local_convergence_prop` | Non-circular strong induction on condensed iterates |

---
