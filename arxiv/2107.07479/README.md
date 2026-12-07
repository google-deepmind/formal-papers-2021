# NPASA: An Algorithm for Nonlinear Programming — Motivation and Global Convergence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **James Diffenderfer** and **William W. Hager**, *"NPASA: An algorithm for
nonlinear programming -- Motivation and Global Convergence"*, `arXiv:2107.07479v1` (2021).

## Source & Attribution

- **Title**: *NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence*
- **Author(s)**: James Diffenderfer, William W. Hager
- **Copyright**: Copyright © 2021 James Diffenderfer, William W. Hager (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07479 (`arXiv:2107.07479v1`, submitted 2021-07-15); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, algorithms, lemmas, corollaries, and theorems of
`arXiv:2107.07479v1` (`paper.tex`: Sections 1–7 and Appendix A; single arXiv version) are formalized
inside `namespace Papers.arxiv_2107_07479` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no open-conjecture
hypotheses. Four domain, regularity, and algorithmic clarifications for statements in
`arXiv:2107.07479v1`, each paired with compiling Lean counterexamples satisfying the paper's
standing assumptions and repaired theorems, are documented in [Formalization Notes](#formalization-notes).

## Mathematical Overview

NPASA solves nonlinear programs of the form
\[
  \min_{\bm{x} \in \mathbb{R}^n} f(\bm{x}) \quad \text{subject to} \quad
  \bm{h}(\bm{x}) = \bm{0}, \quad \bm{r}(\bm{x}) = \bm{A}\bm{x} - \bm{b} \le \bm{0},
\]
over the convex polyhedron $\Omega = \{\bm{x} \in \mathbb{R}^n : \bm{A}\bm{x} \le \bm{b}\}$ by
alternating between:

1. **Phase One (Global Step, GS)**: safeguarded augmented-Lagrangian minimization of
   $\mathcal{L}_{q_k}(\bm{x}, \bm{\bar{\lambda}}_{k-1})$ over $\Omega$ via a modified Polyhedral
   Active Set Algorithm (Modified PASA), updating $\bm{\lambda}_k = \bm{\bar{\lambda}}_{k-1} + 2 q_k \bm{h}(\bm{x}_k)$
   and reconstructing polyhedral KKT multipliers $\bm{\mu}(\bm{x}_k, 1)$ to drive the multiplier
   error $E_{m,0}$ below $\theta E_c$; and
2. **Phase Two (Local Step, LS)**: balanced reduction of the constraint residual $E_c(\bm{x}) = \|\bm{h}(\bm{x})\|^2$
   via a perturbed Newton polyhedral projection scheme with Armijo backtracking (Constraint Step),
   followed by dual-primal updates of $(\bm{\nu}, \bm{\eta}', \bm{z})$ reducing the multiplier
   estimator $E_{m,1}$ (Multiplier Step).

Under compactness of $\Omega$, $\mathcal{C}^1$ regularity of $(f, \bm{h})$, Modified PASA
subproblem assumptions `(G1)`–`(G2)` on Phase One calls `(H1)`, and `LICQ` at subsequential limit
points `(H2)`, NPASA satisfies $\liminf_{k \to \infty} E_1(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}_k) = 0$.

## Section-to-Module Mapping

| Source section & items (`arXiv:2107.07479v1`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| §1, Appendix A (Definition A.1, Theorem A.2, Definition A.3) & §2 (Lemma 2.1) | `Papers/arxiv-2107.07479/Defs.lean` | `NLProblem`, `NLProblem.HasLICQ`, `NLProblem.IsKKT`, `NLProblem.exists_isKKT_of_isLocalMinOn_hasLICQ`, `NLProblem.HasStrictComplementarity`, `NLProblem.HasSOSC`, `NLProblem.error0`, `NLProblem.error1`, `NLProblem.errorMult1_le_errorMult0`, `NLProblem.error1_le_error0` |
| §2 KKT multiplier projection & Hoffman bound | `Papers/arxiv-2107.07479/MultiplierProjection.lean` | `NLProblem.projKKTMultipliers`, `NLProblem.hoffman_kktMultipliers_bound`, `not_error1_bound_unbounded_multipliers`, `not_error0_bound_unbounded_multipliers`, `activeSet_zero_rhs_typo_counterexample` |
| §2 Theorem 2.2 & Corollary 2.3 | `Papers/arxiv-2107.07479/ErrorBounds.lean` | `NLProblem.exists_error1_bound_nhds`, `NLProblem.exists_error0_bound_nhds` |
| §2 Smoothness of $E_0^2$ & Lemma 2.4 | `Papers/arxiv-2107.07479/ErrorSmoothness.lean` | `NLProblem.contDiffOn_error0_sq`, `not_differentiableAt_error1_of_scs_witness`, `not_contDiffAt_two_error0_sq_and_error1_sq_of_contDiff_two`, `NLProblem.contDiffAt_one_error1_sq_of_scs`, `NLProblem.contDiffAt_two_error1_sq_of_scs`, `NLProblem.contDiffAt_two_error1_of_scs_of_ne_kkt` |
| §4.1 Lemma 4.1, Theorem 4.2, Lemma 4.3 | `Papers/arxiv-2107.07479/PhaseOne.lean` | `NLProblem.pasaProj`, `NLProblem.pasaMultiplier`, `NLProblem.errorMult0_pasaMultiplier_div_eq`, `NLProblem.errorMult0_pasaMultiplier_div_anti`, `NLProblem.tendsto_error0_error1_of_augLag_seq`, `NLProblem.exists_subseq_error0_error1_eq_zero_of_isCompact` |
| §4.2 Assumptions `(G1)`–`(G2)` & Theorem 4.4 | `Papers/arxiv-2107.07479/GradientProjection.lean` | `NLProblem.HasBoundG1`, `NLProblem.HasLipschitzGradG2`, `NLProblem.hasBoundG1_and_hasLipschitzGradG2_of_isCompact`, `NLProblem.pasaLocalError`, `NGPATrace`, `NGPATrace.liminf_errorMult0_eq_zero` |
| §3.2 Algorithm 4 & §4.2 Theorem 4.5 | `Papers/arxiv-2107.07479/ModifiedPASA.lean` | `NLProblem.activeFaceStep`, `NLProblem.activeFaceStep_spec_of_hasLipschitzGradG2`, `ModifiedPASATrace`, `ModifiedPASATrace.modifiedPASA_terminates_or_liminf_errorMult0_eq_zero`, `ModifiedPASATrace.modifiedPASA_of_isCompact_contDiff`, `ModifiedPASATrace.ofInitialWithShrink`, `ModifiedPASATrace.ofInitial` |
| §5.1 Theorem 5.1 & Steps 2a–2c subproblems | `Papers/arxiv-2107.07479/PhaseTwoBase.lean` | `wp`, `yp`, `wInf`, `tendsto_wp_wInf`, `feasibility_detection_rate`, `isBigO_wp_sub_wInf`, `NLProblem.step2aSet`, `NLProblem.step2bSet`, `NLProblem.step2cSet` |
| §5.2 Perturbed Newton Constraint Step & Lemma 5.2 | `Papers/arxiv-2107.07479/ConstraintStep.lean` | `NLProblem.wBarNext`, `NLProblem.yNext`, `NLProblem.ConstraintArmijo`, `NLProblem.constraintStep_armijo_contraction`, `NLProblem.tendsto_h_zero_of_constraintStep` |
| §5.3 Multiplier Step & Lemma 5.3 | `Papers/arxiv-2107.07479/MultiplierStep.lean` | `fourCycleNLP`, `not_multiplierStep_fixed_penalty_four_cycle`, `NLProblem.multiplierStep_subseq_of_linear_decrease`, `NLProblem.multiplierStep_subseq_of_step_zero`, `NLProblem.multiplierStep_subseq` |
| §3.1 Algorithms 1–3 & §6 Theorem 6.1 | `Papers/arxiv-2107.07479/GlobalConvergence.lean` | `NLProblem.exists_globalStep_minimizer_of_isCompact`, `ModifiedPASATrace.exists_branch_or_liminf_error1_eq_zero`, `LocalStepTrace`, `NPASATrace`, `NPASATrace.liminf_error1_eq_zero`, `NPASACoupledRun.SubproblemG1G2`, `NPASACoupledRun.liminf_error1_eq_zero` |
| Intended-domain joint non-vacuity witnesses | `Papers/arxiv-2107.07479/NPASAWitness.lean` | `nonlinearBoxNLP`, `exists_npasaTrace_nonlinearBoxNLP`, `exists_localStepTrace_nonlinearBoxNLP`, `exists_npasaCoupledRun_nonlinearBoxNLP` |
| Deterministic `.outer` non-vacuity witness | `Papers/arxiv-2107.07479/NPASASkewWitness.lean` | `skewBoxNLP`, `exists_outer_npasaCoupledRun_skewBoxNLP` |
| §3.1 Algorithm 3 vs. §6 Theorem 6.1 counterexamples | `Papers/arxiv-2107.07479/NPASACounterexamples.lean` | `stagnationNLP`, `intervalNLP`, `not_npasa_literal_penalty_stagnation`, `not_npasa_literal_branch_and_penalty` |
| Umbrella module | `Papers/arxiv-2107.07479.lean` | Re-exports all fourteen leaf modules |

## Formalization Notes

### Source Clarifications and Errata (`arXiv:2107.07479v1`)

This note records four mathematical clarifications encountered while formalizing the compiled
source of James Diffenderfer and William W. Hager, *"NPASA: An algorithm for nonlinear programming
-- Motivation and Global Convergence"*, `arXiv:2107.07479v1` (submitted `2021-07-15`; single posted
version). Each item cites the compiled LaTeX location, states the discrepancy in mathematical
terms, points to a Lean counterexample satisfying the paper's standing assumptions, and identifies
the corresponding repaired statement proved in `Papers/arxiv-2107.07479/`.

---

### 1. Primal-Dual Neighborhood Requirement in Theorem 2.2 and Corollary 2.3

- **Compiled source location**: `arXiv:2107.07479v1`, Section 2 (`global-error-estimators.tex`,
  lines 118–125, Theorem 2.2, and lines 208–215, Corollary 2.3).
- **Source statement**: Theorem 2.2 states that if $f, \bm{h} \in \mathcal{C}^2$ at a local
  minimizer $\bm{x}^*$ where the KKT conditions and second-order sufficient optimality conditions
  hold at $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$, then there exist a neighborhood $\mathcal{N}$
  of $\bm{x}^*$ and a constant $c$ such that
  \[
    \|\bm{x} - \bm{x}^*\| + \|\bm{\lambda} - \hat{\bm{\lambda}}\| + \|\bm{\mu} - \hat{\bm{\mu}}\|
      \le c \, E_1(\bm{x}, \bm{\lambda}, \bm{\mu})
  \]
  for all $\bm{x} \in \mathcal{N}$ (with $(\bm{\lambda}, \bm{\mu})$ unconstrained), and
  Corollary 2.3 states the analogous bound with $E_0(\bm{x}, \bm{\lambda}, \bm{\mu})$ for all
  $(\bm{x}, \bm{\lambda}, \bm{\mu}) \in \mathcal{D}_0$ with $\bm{x} \in \mathcal{N}$ (referencing
  Theorem 3.1 of Hager and Zhang, *SIAM J. Optim.* 24 (2014), where the neighborhood constrains the
  full primal-dual triple $(\bm{x}, \bm{\lambda}, \bm{\mu})$ near $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$).
- **Mathematical discrepancy**: When $(\bm{\lambda}, \bm{\mu})$ is allowed to range over all of
  $\mathbb{R}^\ell \times \mathbb{R}_{\ge 0}^m$ without a dual neighborhood bound, an inactive
  polyhedral constraint $r_j(\bm{x}^*) < 0$ with row vector $\bm{a}_j = \bm{0}$ (a redundant
  strictly inactive inequality $0 \cdot \bm{x} - 1 \le 0$) or cancelling dual directions allows
  $\mu_j \to +\infty$ while $\nabla_x \mathcal{L}(\bm{x}^*, \bm{\lambda}^*, \bm{\mu})$ stays zero
  and $\Phi_j(-r_j(\bm{x}^*), \mu_j) = \min(1, \mu_j) = 1$ stays bounded. Even when no zero row is
  present, on a compact box $[-1, 1]^2 \subset \mathbb{R}^2$ with smooth objective, sending an
  inactive-face multiplier $\mu_j \to +\infty$ along cancelling dual directions makes
  $\|\bm{\mu} - \hat{\bm{\mu}}\|$ grow faster than $E_1$ or $E_0$ unless
  $(\bm{x}, \bm{\lambda}, \bm{\mu})$ is restricted to a neighborhood of
  $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$.
- **Counterexamples in Lean**:
  `Papers.arxiv_2107_07479.not_error1_bound_unbounded_multipliers` and
  `Papers.arxiv_2107_07479.not_error0_bound_unbounded_multipliers` in
  `Papers/arxiv-2107.07479/MultiplierProjection.lean` construct a $C^\infty$ nonlinear program on a
  nonempty compact polyhedron satisfying `IsLocalMinOn`, `HasLICQ`, `IsKKT`,
  `HasStrictComplementarity`, and `HasSOSC` for which no neighborhood of $\bm{x}^*$ alone and
  constant $c$ satisfy the stated global-in-$(\bm{\lambda}, \bm{\mu})$ inequality.
- **Repaired statements**: `NLProblem.exists_error1_bound_nhds` and
  `NLProblem.exists_error0_bound_nhds` in `Papers/arxiv-2107.07479/ErrorBounds.lean` establish the
  error bounds on a primal-dual neighborhood $\mathcal{N} \in \mathcal{N}(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$
  (matching Theorem 3.1 of Hager and Zhang, 2014).

---

### 2. Regularity Order and Square-Root Singularity in Section 2 and Lemma 2.4

- **Compiled source location**: `arXiv:2107.07479v1`, Section 2 (`global-error-estimators.tex`,
  lines 230–233, prose before Lemma 2.4 and Lemma 2.4 itself).
- **Source statement**: Line 230 remarks that if $f, \bm{h} \in \mathcal{C}^t(\mathcal{B})$ for a
  positive integer $t$, then $E_0(\bm{x}, \bm{\lambda}, \bm{\mu})^2 \in \mathcal{C}^t(\mathcal{B})$,
  and Lemma 2.4 states that if $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$ is a KKT point satisfying
  strict complementary slackness (\textbf{SCS}) and $f, \bm{h} \in \mathcal{C}^2$ near $\bm{x}^*$,
  then $E_1(\bm{x}, \bm{\lambda}, \bm{\mu}) \in \mathcal{C}^2$ on a neighborhood $\mathcal{N}$ of
  $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$.
- **Mathematical discrepancy**: Two standard calculus effects occur simultaneously:
  1. Because $E_1(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*) = 0$ and $E_1 = \sqrt{E_{m,1} + E_c}$ takes
     an outer Euclidean square root, unsquared $E_1$ behaves like a norm around
     $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$ and is not Fréchet differentiable at the KKT point
     itself (smoothness at $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$ holds for the squared estimator
     $E_1^2$, and for $E_1$ on punctured neighborhoods where $E_1 \ne 0$).
  2. Both $E_0^2$ and $E_1^2$ contain $\|\nabla_x \mathcal{L}(\bm{x}, \bm{\lambda}, \bm{\mu})\|^2$,
     which already differentiates $f$ and $\bm{h}$ once, so $\mathcal{C}^{t+1}$ regularity of
     $(f, \bm{h})$ is required for $\mathcal{C}^t$ regularity of $E_0^2$ and $E_1^2$ (in particular,
     $f, \bm{h} \in \mathcal{C}^2$ gives $E_1^2 \in \mathcal{C}^1$, while
     $f, \bm{h} \in \mathcal{C}^3$ gives $E_1^2 \in \mathcal{C}^2$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2107_07479.not_differentiableAt_error1_of_scs_witness` in
    `Papers/arxiv-2107.07479/ErrorSmoothness.lean` constructs a $C^\infty$ problem on the nonempty
    compact interval $[-1, 1] \subset \mathbb{R}^1$ satisfying `IsLocalMinOn`, `HasLICQ`,
    `HasStrictComplementarity`, and `HasSOSC` at $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$, and
    proves `¬ DifferentiableAt ℝ (fun p ↦ P.error1 p.1 p.2.1 p.2.2) (xStar, lamStar, μStar)`.
  - `Papers.arxiv_2107_07479.not_contDiffAt_two_error0_sq_and_error1_sq_of_contDiff_two` in
    `Papers/arxiv-2107.07479/ErrorSmoothness.lean` constructs a $\mathcal{C}^2$ problem on the
    nonempty compact interval $[-1, 1] \subset \mathbb{R}^1$ satisfying `IsLocalMinOn`, `HasLICQ`,
    `IsKKT`, `HasStrictComplementarity`, and `HasSOSC` at $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$,
    for which $E_1^2$ fails to be $\mathcal{C}^2$ at $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$,
    $E_1$ fails to be $\mathcal{C}^2$ at non-KKT points arbitrarily close to
    $(\bm{x}^*, \bm{\lambda}^*, \bm{\mu}^*)$, and $E_0^2$ fails to be $\mathcal{C}^2$ on any open
    primal neighborhood intersected with $\mathcal{D}_0$.
- **Repaired statements**: `NLProblem.contDiffOn_error0_sq`,
  `NLProblem.contDiffAt_one_error1_sq_of_scs` (under $\mathcal{C}^2$ data),
  `NLProblem.contDiffAt_two_error1_sq_of_scs` (under $\mathcal{C}^3$ data), and the punctured
  neighborhood smoothness theorems `NLProblem.contDiffAt_one_error1_of_scs_of_ne_kkt` and
  `NLProblem.contDiffAt_two_error1_of_scs_of_ne_kkt` in
  `Papers/arxiv-2107.07479/ErrorSmoothness.lean`.

---

### 3. Penalty-Update Hypothesis in Lemma 5.3 (Multiplier Step Subsequential Stationarity)

- **Compiled source location**: `arXiv:2107.07479v1`, Section 5.3 (`global-phase-two.tex`,
  lines 371–378, Lemma 5.3).
- **Source statement**: Lemma 5.3 states that if $f, \bm{h} \in \mathcal{C}^1(\Omega)$ and $\Omega$
  is compact, then the Multiplier Step iterates $\{\bm{z}_i\}$ admit a convergent subsequence
  $\bm{z}_{n_i} \to \bm{z}^*$, and if (\textbf{LICQ}) holds at $\bm{z}^*$, there exists
  $\bm{\nu}^*$ such that $\min_{\bm{\eta} \ge \bm{0}} E_{m,1}(\bm{z}^*, \bm{\nu}^*, \bm{\eta}) = 0$
  (citing Lemma 6.2 of Hager, *SIAM J. Control Optim.* 31 (1993)).
- **Mathematical discrepancy**: In Algorithm 2 (`global-npasa.tex`, line 80), the penalty rule in
  Step 2c is left informal (*"Increase $p_i$ if necessary"*), whereas Lemma 6.2 of Hager (1993)
  relies either on linear decrease of the multiplier error or on an adaptive penalty/step-decay
  mechanism forcing $\|\bm{z}_{i+1} - \bm{z}_i\| \to 0$. If Steps 2a–2c are iterated with a fixed
  penalty $p_i = p \ge 1$ and without Algorithm 2's linear-decrease guard
  $E_{m,1}(\bm{z}_{i+1}, \bm{\nu}_{i+1}, \bm{\eta}_{i+1}') \le \delta E_{m,1}(\bm{z}_i, \bm{\nu}_i, \bm{\eta}_i')$,
  the linearized constraint $\nabla \bm{h}(\bm{z}_i)(\bm{z} - \bm{z}_i) = \bm{0}$ allows finite
  chord steps across $\Omega$ whose penalized Lagrangian curvature offsets $\nabla_x \mathcal{L}$,
  producing a periodic orbit of non-stationary points all satisfying (\textbf{LICQ}).
- **Counterexample in Lean**:
  `Papers.arxiv_2107_07479.not_multiplierStep_fixed_penalty_four_cycle` in
  `Papers/arxiv-2107.07479/MultiplierStep.lean` constructs `fourCycleNLP` on the nonempty compact
  box $\Omega = [-1, 1]^2$ with $f, \bm{h} \in \mathcal{C}^\infty$, $\gamma = 1/64 \in (0, 1)$, and
  $p_i = 2 \ge 1$, where Steps 2a and 2c have unique global minimizers cycling through
  $(1, 0) \to (0, 1) \to (-1, 0) \to (0, -1) \to (1, 0)$, every cluster point satisfies `HasLICQ`,
  and $\min_{\bm{\eta} \ge \bm{0}} E_{m,1}(\bm{z}^*, \bm{\nu}^*, \bm{\eta}) > 0$ for every
  $\bm{\nu}^*$.
- **Repaired statements**: `NLProblem.multiplierStep_subseq_of_linear_decrease` (under Algorithm 2's
  explicit guard $E_{m,1}(\bm{z}_{i+1}, \bm{\nu}_{i+1}, \bm{\eta}_{i+1}') \le \delta E_{m,1}(\bm{z}_i, \bm{\nu}_i, \bm{\eta}_i')$
  with $\delta < 1$), `NLProblem.multiplierStep_subseq_of_step_zero` (under bounded penalty
  $0 \le p_i \le P_{\max}$ and vanishing primal step $\bm{z}_{i+1} - \bm{z}_i \to \bm{0}$), and the
  combined theorem `NLProblem.multiplierStep_subseq` in
  `Papers/arxiv-2107.07479/MultiplierStep.lean`.

---

### 4. Penalty Placement, Loop Guard, and Branching Test in Algorithm 3 vs. Theorem 6.1

- **Compiled source location**: `arXiv:2107.07479v1`, Section 3.1 (`global-npasa.tex`,
  lines 187–207, Algorithm 3) vs. Section 6 (`global-convergence.tex`, lines 3–7, 9–14,
  Theorem 6.1, and compiled proof lines 17–32, 49–99).
- **Source statement**: In Algorithm 3 (`NPASA`), line 187 places the penalty update
  $q_k \gets \max\{\varphi, e_{k-1}^{-1}\} q_{k-1}$ before entering the Phase 1 `while` loop
  (leaving $q_{k+1} = q_k$ inside the loop at line 190), lines 188 and 198 guard both loops with
  `while E_{m,1}(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}(\bm{x}_k, 1)) > \varepsilon` (respectively
  `E_{m,1}(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}_k) > \varepsilon`), and line 192 branches from
  Phase 1 to Phase 2 when $E_{m,1}(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}_k) \le \theta E_c(\bm{x}_{k-1})$.
  By contrast, the global convergence proof in Section 6 assumes $q_k$ grows by at least
  $\max\{\varphi, e_{k-1}^{-1}\}$ at every outer Phase 1 step (`global-convergence.tex`,
  lines 73–76, invoked also in Case 2 at line 32), seeks $E_1 \le \varepsilon$ rather than
  $E_{m,1} \le \varepsilon$, and relies on
  $E_{m,0}(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}_k) \le \theta E_c(\bm{x}_k)$ (`global-convergence.tex`,
  lines 58–61).
- **Mathematical discrepancy**: Three literal discrepancies arise between the pseudocode in
  Algorithm 3 and the analysis in Theorem 6.1:
  1. **Penalty stagnation inside Phase 1 (`lines 187, 190`)**: updating $q_k$ only upon entering
     the Phase 1 `while` loop leaves $q_k$ constant on subsequent outer Phase 1 iterates; with a
     nonconvex objective $f$ and bounded safeguarded multiplier $\bm{\nu}_k$, Modified PASA can
     generate an infinite sequence of Phase 1 iterates satisfying the earliest Modified-PASA exit
     criterion $E_{m,0} \le \theta E_c$, while $E_{m,1}(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}(\bm{x}_k, 1))
     \ge 9/49 > \varepsilon$ keeps the literal Phase 1 loop (`line 188`) running for all
     $0 \le \varepsilon < 9/49$ and $E_{m,1}(\bm{x}_{k+1}, \bm{\lambda}_{k+1}, \bm{\mu}_{k+1}) >
     \theta E_c(\bm{x}_k)$ prevents Phase 1$\to$2 branching (`line 192`), satisfying `(H1)` and
     `(H2)` while $\liminf_{k \to \infty} E_1 > 0$.
  2. **Premature loop termination on $E_{m,1} > \varepsilon$ (`lines 188, 198`)**: when
     $(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}_k)$ has zero multiplier error $E_{m,1} = 0$ at an
     infeasible point ($E_c > 0$), `while E_{m,1} > ε` halts immediately for every $\varepsilon \ge 0$
     despite $E_1 > 0$.
  3. **Lagged and inequivalent Phase 1→2 branching (`line 192`)**: starting from a feasible iterate
     $\bm{x}_0$ ($E_c(\bm{x}_0) = 0$), the Modified PASA Phase 1 exit condition
     $E_{m,0}(\bm{x}_1) \le \theta E_c(\bm{x}_1)$ can hold strictly while $E_{m,1}(\bm{x}_1) > 0 =
     \theta E_c(\bm{x}_0)$, violating the lagged test $E_{m,1}(\bm{x}_1) \le \theta E_c(\bm{x}_0)$;
     moreover, when $\bm{x}$ is interior to $\Omega$ and the projected gradient step hits
     $\partial\Omega$, $E_{m,1} \le \theta E_c < E_{m,0}$ can hold strictly.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2107_07479.not_npasa_literal_penalty_stagnation` in
    `Papers/arxiv-2107.07479/NPASACounterexamples.lean` constructs `stagnationNLP` on $\Omega =
    [-5, 5]$ ($f(x) = -x_0^2$, $h(x) = [x_0]$, $f, \bm{h} \in \mathcal{C}^\infty$, `HasLICQ` on
    $\mathcal{F} = \{0\}$ and everywhere on $(-5, 5)$) with $\theta = 1/4$, $\varphi = 2$,
    $\bar{\lambda} = 3/2$, $q_0 = 1$, $q_1 = 2$, and $q_{k+1} = q_k$ for $k \ge 1$. Each outer
    step runs `ModifiedPASATrace.ofInitial` ($\eta = 4/7$, $\delta = 1/4$) to its earliest
    Modified-PASA stopping iterate `u_2 = x_{k+1}`, keeps $E_{m,1}(\bm{x}_k, \bm{\lambda}_k,
    \bm{\mu}(\bm{x}_k, 1)) \ge 9 / 49 > \varepsilon$ (`line 188`, $0 \le \varepsilon < 9/49$) and
    $E_{m,1}(\bm{x}_{k+1}, \bm{\lambda}_{k+1}, \bm{\mu}_{k+1}) > \theta E_c(\bm{x}_k)$ (`line 192`)
    for all $k \ge 0$, satisfies `(H1)` and `(H2)` at both cluster points $\pm 1 \in (-5, 5)$, and
    yields $\liminf_{k \to \infty} E_1 = \sqrt{5} / 2 > 0$.
  - `Papers.arxiv_2107_07479.not_npasa_literal_branch_and_penalty` in
    `Papers/arxiv-2107.07479/NPASACounterexamples.lean` constructs `intervalNLP 2 1` on
    $\Omega = [0, 2]$ witnessing: (a) premature exit under `while E_{m,1} > ε` at $x_1 = [3/4]$
    ($E_{m,1} = 0 \le \varepsilon$ for all $\varepsilon \ge 0$ while $E_1 = 1/4$), (b) failure of
    $E_{m,1}(x_1) \le \theta E_c(x_0) = 0$ from feasible $x_0 = [1]$ at the Modified-PASA exit
    iterate $u_4 = [25/32]$ where $E_{m,0} \le \theta E_c(x_1)$ holds, and (c) strict separation
    $E_{m,1} = 1/8 \le \theta E_c < 1/4 = E_{m,0}$ at the interior point $x = [1/4]$.
- **Repaired statements**: `NPASATrace`, `NPASATrace.liminf_error1_eq_zero`,
  `NPASACoupledRun.ofInitial`, and `NPASACoupledRun.liminf_error1_eq_zero` in
  `Papers/arxiv-2107.07479/GlobalConvergence.lean` incorporate the per-outer-step penalty update
  $q_{k+1} = \max\{\varphi, e_k^{-1}\} q_k$ and the current-iterate Phase 1→2 branching condition
  $E_{m,0}(\bm{x}_k, \bm{\lambda}_k, \bm{\mu}_k) \le \theta E_c(\bm{x}_k)$ used in Theorem 6.1.

---

### Typographical Note (Resolved in Definitions)

In Section 1.1 (`global-introduction.tex`, line 80), the active set is written
$\mathcal{A}(\bm{x}) := \{i : \bm{a}_i^{\intercal} \bm{x} = 0\}$, omitting the right-hand side
$b_i$ of $\bm{r}(\bm{x}) = \bm{A}\bm{x} - \bm{b} \le \bm{0}$ (compare KKT complementary slackness
$r_i(\bm{x}^*) \mu_i^* = 0$ in `appendix.tex`, line 27). In `Defs.lean`, `NLProblem.activeSet` uses
the standard polyhedral definition $\{i \mid r_i(\bm{x}) = 0\}$ so that KKT necessity
(`NLProblem.exists_isKKT_of_isLocalMinOn_hasLICQ`) holds for general nonzero $\bm{b}$ (see also
`activeSet_zero_rhs_typo_counterexample` in `MultiplierProjection.lean`).
