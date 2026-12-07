# Constrained Optimization in the Presence of Noise (`arXiv:2110.04355`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the equality-constrained noise-tolerant sequential quadratic programming
(SQP) method and global convergence theory of Oztoprak, Byrd, and Nocedal (`arXiv:2110.04355`).

## Formalization Notes

The notes below record three minor statement discrepancies identified while formalizing
`ConDFO.tex` (`arXiv:2110.04355`, staged unversioned;
DOI: `10.1137/21m1450999`). Each item is accompanied by a concrete counterexample on
`NoisyNLP 1 2` (`1 = m < n = 2`) in `Papers/arxiv_2110_04355/Counterexamples.lean` satisfying all
standing smoothness, bounded-noise, and trajectory-regularity assumptions of the paper, together
with the exact amended statement used in the formalization. None of these items alter the
statement or hypotheses of the main global convergence theorem (`noisySQP_global_convergence`).

---

### 1. Euclidean vs. $\ell_1$ Norm on the Normal Step in Lemma 3.4 (``, `\eqref{vbound}`)

- **Source location (`arXiv:2110.04355`)**: Section 3.1, Lemma 3.4 (``), equation
  `\eqref{vbound}` (`ConDFO.tex`, lines 454–476).
- **Source statement**: For $v_k = -\tilde J_k^\top (\tilde J_k \tilde J_k^\top)^{-1} \tilde c_k$
  and $\delta = 1 / (\gamma - \epsilon_J)$, Lemma 3.4 writes
  $$\|v_k\|_1 \le \delta \|\tilde c_k\|_1 \le \delta (\|c_k\|_1 + \epsilon_c),$$
  citing `\eqref{mudef}`, which bounds the Euclidean operator norm
  $\|\tilde J_k^\top (\tilde J_k \tilde J_k^\top)^{-1}\|_2 \le \delta$ (and implicitly drawing the
  singular-value and Hessian conditions $\sigma_{\min}(J_k) \ge \gamma > \epsilon_J$ and
  $\beta_k > 0$ from Assumption 3.3).
- **Note**: Because $\|v_k\|_1$ can exceed $\|v_k\|_2$ by up to $\sqrt{n}$ on
  $\mathbb{R}^n$, the Euclidean operator-norm bound `\eqref{mudef}` implies
  $\|v_k\|_2 \le \delta \|\tilde c_k\|_2 \le \delta \|\tilde c_k\|_1 \le \delta (\|c_k\|_1 + \epsilon_c)$,
  whereas $\|v_k\|_1$ can strictly exceed both $\delta \|\tilde c_k\|_1$ and
  $\delta (\|c_k\|_1 + \epsilon_c)$ when $n \ge 2$.
- **Formal counterexample**: `vboundDiscrepancyNLP`, `vboundDiscrepancyNLP_normalStep_l1Norm_gt_noisy`,
  `vboundDiscrepancyNLP_normalStep_l1Norm_gt_exact`, and `exists_normalStep_l1Norm_gt_delta_bound`
  (`Papers/arxiv_2110_04355/Counterexamples.lean`). On `NoisyNLP 1 2` with $\gamma = 1$,
  $\epsilon_J = 1/6$ ($\delta = 6/5$), $x_0 = (3/5, 4/5)$,
  $\tilde J(x_0) = \begin{pmatrix} 3/5 & 4/5 \end{pmatrix}$, $\tilde c(x_0) = c(x_0) = (1)$, and
  $\epsilon_c = 1/20$ along a non-constant trajectory satisfying `HasLipschitzSmoothness`,
  `HasBoundedNoise`, `IsAlgorithmTrajectory`, and `HasTrajectoryRegularity`, one has
  $$\|v_0\|_1 = \frac{7}{5} > \frac{63}{50} = \delta (\|c_0\|_1 + \epsilon_c) > \frac{6}{5} = \delta \|\tilde c_0\|_1.$$
- **Resolution in Lean**: `normalStep_l2Norm_le_l2Norm`, `normalStep_l2Norm_le_noisy`, and
  `normalStep_l2Norm_le` (`Papers/arxiv_2110_04355/DescentBounds.lean`) prove the Euclidean bounds
  $\|v_k\|_2 \le \delta \|\tilde c_k\|_2 \le \delta \|\tilde c_k\|_1 \le \delta (\|c_k\|_1 + \epsilon_c)$
  with explicit Assumption 3.3 hypotheses $\sigma_{\min}(J_k) \ge \gamma > \epsilon_J$ and
  $\beta_k > 0$. Because every downstream proof in Sections 3.1–3.4 uses only $\|v_k\|_2$ (to
  establish `\eqref{dkbound}` for $\|d_k\|_2$ and orthogonality $\|d_k\|_2^2 = \|v_k\|_2^2 + \|u_k\|_2^2$),
  `sqpStep_l2Norm_le`, `sqpStep_l2Norm_sq_le`, Lemma 3.5, and Theorems 3.8 and 3.11 hold unchanged.

---

### 2. Unit Backtracking Cap $\alpha_k \le 1$ in Theorem 3.8 (``, `\eqref{alphabound}`)

- **Source location (`arXiv:2110.04355`)**: Section 3.3, Theorem 3.8 (``), equations
  `\eqref{alphabound}`–`\eqref{armijo-R}` (`ConDFO.tex`, lines 672–730).
- **Source statement**: Theorem 3.8 states that if $x_k$ ($k \ge k_0$) satisfies `\eqref{critical11}`
  and `\eqref{critical2}`, then any steplength satisfying $\alpha_k < \hat\alpha_k$ satisfies the
  relaxed Armijo condition `\eqref{armijo-R}`. Line 697 of the proof invokes convexity of
  $s \mapsto \ell(x_k; s)$ to write $\ell(x_k; \alpha d_k) \le \alpha \ell(x_k; d_k)$.
- **Note**: Since $\ell(x_k; 0) = 0$, convexity of $\ell(x_k; \cdot)$ gives
  $\ell(x_k; \alpha d_k) \le (1 - \alpha)\ell(x_k; 0) + \alpha \ell(x_k; d_k) = \alpha \ell(x_k; d_k)$
  for $\alpha \in [0, 1]$ (`exactModel_convex_le`). When $L = L_f + \bar\pi \|L_c\|_1$ is small,
  the threshold $\hat\alpha_k$ in `\eqref{alphabound}` can exceed $1$; for $\alpha_k \in (1, \hat\alpha_k)$,
  the piecewise-linear term $\|c_k + \alpha_k J_k d_k\|_1$ overshoots zero and rebounds, so
  `\eqref{armijo-R}` can fail. (In addition, dividing by $L/2$ in `\eqref{alphabound}` requires
  $L > 0$, whereas $L = 0$ is handled directly without division.)
- **Formal counterexample**: `overshootDiscrepancyNLP`, `overshootDiscrepancyNLP_lt_alphaHat`,
  `overshootDiscrepancyNLP_not_relaxedArmijo`, and `exists_lt_alphaHat_not_relaxedArmijo_of_one_lt`
  (`Papers/arxiv_2110_04355/Counterexamples.lean`). On `NoisyNLP 1 2` with
  $f(x) = \frac{1}{200} x_1^2$, $c(x)_0 = x_0$, $L_f = 1/100$, $L_c = 0$, $\bar\pi = \beta_0 = 1$,
  $\tau = \nu = \theta_2 = 1/2$, $\theta_1 = 3/4$, and $x_0 = (10, 0)$ along a trajectory
  satisfying all standing assumptions as well as `\eqref{critical11}` and `\eqref{critical2}`,
  $\hat\alpha_0 > 2$, yet $\alpha_0 = 2$ violates `\eqref{armijo-R}`.
- **Resolution in Lean**: `relaxedArmijo_of_lt_alphaHat` (under $0 < L$) and the denominator-free
  `relaxedArmijo_of_quad_bound` (for all $0 \le L$) in `Papers/arxiv_2110_04355/DescentBounds.lean`
  include the unit backtracking bound $0 \le \alpha \le 1$. Because backtracking halving starts at
  $\alpha = 1$ (`IsBacktrackingStep.le_one`), `alphaBar` caps $\bar\alpha \le 1$ (`alphaBar_le_one`)
  and `alphaBar_le_backtrackingStep` and Theorem 3.11 (`noisySQP_global_convergence`) follow
  without any extra hypothesis.

---

### 3. Small-Step Line-Search Acceptance at the Exact Boundary $\epsilon_R = 2(\epsilon_f + \pi_k \epsilon_c)$ Under Discontinuous Noise

- **Source location (`arXiv:2110.04355`)**: Section 2, Algorithm 1 (``, Steps
  6–7, equation `\eqref{relaxed}`) and accompanying prose (`ConDFO.tex`, lines 283–298).
- **Source statement**: Algorithm 1 sets $\epsilon_R = 2(\epsilon_f + \pi_k \epsilon_c)$ and
  chooses $\alpha_k > 0$ satisfying `\eqref{relaxed}`, noting (`ConDFO.tex`, line 298) that the
  line search cannot fail because `\eqref{relaxed}` is satisfied for sufficiently small $\alpha_k$
  by definition of $\epsilon_R$.
- **Note**: Assumption 3.2 (``) bounds the pointwise errors
  $|\tilde f(x) - f(x)| \le \epsilon_f$ and $\|\tilde c(x) - c(x)\|_1 \le \epsilon_c$ without
  requiring continuity of $\tilde f$ or $\tilde c$. If the evaluation noise jumps from
  $(-\epsilon_f, -\epsilon_c)$ at $x_k$ to $(+\epsilon_f, +\epsilon_c)$ for $\alpha > 0$, the noise
  jump alone consumes the entire boundary margin $\epsilon_R = 2(\epsilon_f + \pi_k \epsilon_c)$,
  and noisy derivative errors can make the exact directional derivative strictly larger than
  $\nu \tilde\ell(x_k; d_k)$, causing `\eqref{relaxed}` to fail for every $\alpha > 0$.
- **Formal counterexample**: `discontinuousArmijoNLP`, `discontinuousArmijoNLP_not_relaxedArmijo_of_pos`,
  and `exists_discontinuous_no_pos_step_relaxedArmijo` (`Papers/arxiv_2110_04355/Counterexamples.lean`).
  On `NoisyNLP 1 2` with $f(x) = \frac{1}{2}(x_0^2 + x_1^2)$, $c(x)_0 = x_0 + 2$,
  $\epsilon_f = \epsilon_c = \epsilon_g = 1$, $\epsilon_J = 1/2$, $\beta_0 = \pi_0 = 1$,
  $\tau = 1/2$, $\nu = 3/4$, and $x_0 = 0$ satisfying `HasLipschitzSmoothness`, `HasBoundedNoise`,
  `HasTrajectoryRegularity`, and `\eqref{pichoice}`, the boundary-relaxed Armijo inequality with
  $\epsilon_R = 2(\epsilon_f + \pi_0 \epsilon_c) = 4$ fails for all $\alpha > 0$.
- **Resolution in Lean**: `Papers/arxiv_2110_04355/Algorithm.lean` establishes finite termination
  of halving backtracking both when $\tilde f, \tilde c$ are continuous at $x_k$ and
  $\epsilon_R > 0$ (`exists_backtrackingStep_of_continuousAt`) and for arbitrary discontinuous
  bounded noise under any strict margin $\epsilon_R > 2(\epsilon_f + \pi_k \epsilon_c)$
  (`exists_backtrackingStep_of_strict_relaxation`, matching `\eqref{erdef}` in Section 3.3), while
  `IsAlgorithmTrajectory` models any sequence generated by accepted backtracking steps (consistent
  with Theorem 3.11's hypothesis *"Suppose that Algorithm 1 generates a sequence $\{x_k\}$"*).

## Source & Attribution

- **Title**: *Constrained Optimization in the Presence of Noise*
- **Author(s)**: Figen Oztoprak, Richard Byrd, Jorge Nocedal
- **Copyright**: Copyright © 2023 Figen Oztoprak, Richard Byrd, Jorge Nocedal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04355 (`arXiv:2110.04355v1`, staged unversioned in `ConDFO.tex`); DOI: https://doi.org/10.1137/21m1450999; *SIAM Journal on Optimization* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, algorithmic construction, intermediate lemma, corollary, and theorem
in Sections 1–3 of `ConDFO.tex` (`arXiv:2110.04355`) is formalized inside
`namespace Papers.arxiv_2110_04355` and verified strictly **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or unproved
conjecture hypotheses. Section 4 (*Numerical Experiments*) reports empirical Python runs on three
CUTEst benchmark problems (`HS7`, `BT11`, `HS40`) and contains no mathematical propositions or
theorems.

Three minor statement discrepancies encountered during formalization are documented with concrete
machine-checked counterexamples in `## Formalization Notes` and `Counterexamples.lean`; none of
them affect the validity or hypotheses of the main global convergence theorem
(`noisySQP_global_convergence`).

## Mathematical Overview & Shared Foundations

The paper studies the equality-constrained nonlinear program

$$\min_{x \in \mathbb{R}^n} f(x) \quad \text{subject to} \quad c(x) = 0 \in \mathbb{R}^m$$

when an SQP method with scalar Hessian approximations $H_k = \beta_k I$ ($\beta_k \in [b_l, b_u]$)
only observes noisy evaluations $\tilde f, \tilde c, \tilde g, \tilde J$ satisfying uniform error
bounds $\epsilon_f, \epsilon_c, \epsilon_g, \epsilon_J > 0$. By relaxing the $\ell_1$-merit Armijo
condition by $\epsilon_R = 2(\epsilon_f + \pi_k \epsilon_c)$, the algorithm guarantees eventual
stabilization of the penalty parameter $\pi_k \equiv \bar\pi$, a uniform positive lower bound
$\bar\alpha > 0$ on backtracking steplengths outside a noise-dominated critical region $C_1$,
entry into $C_1$ in finitely many iterations, permanent confinement to an enlarged merit level set
$C_2$ (with extended-real supremum $w \in \mathbb{R} \cup \{+\infty\}$), and infinitely many
revisits to $C_1$.

All statements are built on standard `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Primal/constraint spaces `Fin n → ℝ`, `EuclideanSpace ℝ (Fin n)` (`WithLp 2`), `PiLp 1`,
  matrices `Matrix (Fin m) (Fin n) ℝ`, Fréchet derivatives `fderiv ℝ`, singular values
  `LinearMap.singularValues`, positive definiteness `Matrix.PosDef`, constrained optimality
  `IsMinOn`, and extended reals `EReal`.
- `PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection` (`Optimization.kerProjector`),
  `PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm`, and
  `PaperLib.Optimization.NonlinearProgramming.MeritFunction` for orthogonal null-space
  projectors, full-row-rank Gram invertibility, and Lipschitz Fréchet remainder bounds.
- `TauCeti.Analysis.InnerProductSpace.Projection.Gap` and
  `TauCeti.Analysis.InnerProductSpace.SingularValues` for subspace gap / Stewart projection
  perturbation identities and finite-dimensional singular-value characterizations.

## Module Architecture

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2110_04355.lean` | Umbrella module re-exporting all five submodules. |
| `Papers/arxiv_2110_04355/MatrixBounds.lean` | $\ell_1$, $\ell_2$, $\ell_\infty$, and $(1,2)$ operator norms; smallest singular value `sigmaMin`; perturbed right-inverse and Stewart tangential-projector bounds; KKT optimality and unique QP solution of the orthogonal SQP step decomposition $d_k = v_k + u_k$. |
| `Papers/arxiv_2110_04355/DescentBounds.lean` | `NoisyNLP`, exact Fréchet gradient/Jacobian, exact/noisy $\ell_1$ merit functions and linear models, standing assumptions (`HasLipschitzSmoothness`, `HasBoundedNoise`, `HasTrajectoryRegularity`), Lemma 3.4 step bounds, Lemma 3.5 & Corollaries 3.6–3.7 model decrease, and Theorem 3.8 relaxed Armijo acceptance. |
| `Papers/arxiv_2110_04355/Algorithm.lean` | Penalty update rule `penaltyUpdate`, eventual stabilization `IsPenaltySequence.exists_stabilizes`, noisy model nonpositivity `noisyModel_sqpStep_nonpos`, backtracking line search `IsBacktrackingStep` with termination theorems, and full trajectory specification `IsAlgorithmTrajectory`. |
| `Papers/arxiv_2110_04355/Convergence.lean` | Uniform steplength lower bound `alphaBar`, KKT stationarity equivalence `stationarityMeasure_eq_zero_iff`, critical sets `criticalRegion` ($C_1$) and `criticalLevelSet` ($C_2$), one-step exact merit decrease `exactMerit_decrease_of_not_mem_criticalRegion`, Theorem 3.11 (`noisySQP_global_convergence`), and nonlinear noisy non-vacuity witness `convergenceWitnessNLP`. |
| `Papers/arxiv_2110_04355/Counterexamples.lean` | Three concrete counterexamples on `NoisyNLP 1 2` satisfying all standing assumptions, accompanying `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Source item (`ConDFO.tex`) | Lean declaration(s) |
|:--- |:--- |
| Problem `\eqref{problem}`–`\eqref{hdef}`, QP subproblem `\eqref{kkt}`–`\eqref{lincons}` & KKT `\eqref{kkt-qp}`, orthogonal decomposition `\eqref{ddecomp}`–`\eqref{projection}` | `NoisyNLP`, `leastSquaresMultiplier`, `normalStep`, `tangentialStep`, `sqpStep`, `normalStep_dotProduct_tangentialStep`, `sqpStep_satisfies_kkt`, `sqpStep_isUnique_qpMinimizer` |
| Penalty update `\eqref{updatepi}` & eventual stabilization `\eqref{k0}` | `penaltyUpdate`, `IsPenaltySequence`, `IsPenaltySequence.exists_stabilizes` |
| Algorithm 1 (``) & relaxed Armijo `\eqref{relaxed}` | `RelaxedArmijo`, `IsBacktrackingStep`, `exists_backtrackingStep_of_continuousAt`, `exists_backtrackingStep_of_strict_relaxation`, `IsAlgorithmTrajectory` |
| Assumptions 3.1–3.3 (``–``), right-inverse bound `\eqref{mudef}`, merit descent `\eqref{plinear}`–`\eqref{bb}` | `HasLipschitzSmoothness`, `HasBoundedNoise`, `HasTrajectoryRegularity`, `l2_opNorm_rightInverse_perturbed_le`, `exactMerit_descent_lemma`, `exactMerit_descent_lemma_unit` |
| Stewart projection perturbation `\eqref{marina}` | `l2_opNorm_tangentialProj_sub_le` |
| Lemma 3.4 (``, `\eqref{vbound}`–`\eqref{dkbound}`): normal, tangential & full SQP step bounds | `normalStep_l2Norm_le_l2Norm`, `normalStep_l2Norm_le_noisy`, `normalStep_l2Norm_le`, `tangentialStep_l2Norm_le`, `sqpStep_l2Norm_le`, `sqpStep_l2Norm_sq_le` |
| Lemma 3.5 (``), Corollaries 3.6 (``) & 3.7 (``), KKT stationarity `\eqref{psi}` | `exactModel_sqpStep_le`, `pointwiseError`, `exactModel_sqpStep_le_of_critical1`, `stationarityMeasure`, `stationarityMeasure_eq_zero_iff`, `exactModel_sqpStep_le_of_critical11`, `exactModel_sqpStep_le_neg_mul_stationarityMeasure` |
| Model discrepancy `\eqref{bwon0}`–`\eqref{bwon}`, Theorem 3.8 (``, `\eqref{alphabound}`–`\eqref{armijo-R}`), uniform steplength bound `\eqref{lowalpha}` | `abs_noisyModel_sub_exactModel_le_pointwise`, `globalModelError`, `abs_noisyModel_sub_exactModel_le`, `alphaHat`, `relaxedArmijo_of_quad_bound`, `relaxedArmijo_of_lt_alphaHat`, `alphaBar`, `alphaBar_le_backtrackingStep` |
| Definitions 3.9 (``, `\eqref{kind}`) & 3.10 (``), global error bound `\eqref{ebar}` | `globalErrorBound`, `pointwiseError_le_globalErrorBound`, `criticalThreshold`, `criticalRegion`, `criticalMeritSup`, `criticalLevelSet`, `criticalRegion_subset_criticalLevelSet`, `mem_criticalLevelSet_iff_of_bddAbove` |
| Theorem 3.11 (``): exact merit decrease `\eqref{lsdecrease}`–`\eqref{bikn}` & global convergence | `theta_mul_stationarity_mul_sqpStep_sq_le`, `exactMerit_decrease_of_not_mem_criticalRegion`, `exactMerit_sub_le_paper_lsdecrease_of_third_le_nu`, `global_convergence_of_stabilized_penalty`, `noisySQP_global_convergence` |
| Intended-domain nonlinear noisy witness | `convergenceWitnessNLP`, `convergenceWitnessIter`, `convergenceWitnessNLP_nonlinear_constraint`, `convergenceWitnessNLP_oracles_ne_exact`, `convergenceWitnessNLP_satisfies_mainth_hypotheses` |
