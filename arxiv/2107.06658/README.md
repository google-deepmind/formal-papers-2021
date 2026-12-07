# A Framework for Machine Learning of Model Error in Dynamical Systems (`arXiv:2107.06658v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, variational normal equations, ergodic learning
theory, universal continuous-time ODE/RNN approximation theorems, and invariant-manifold
conservation laws from `arXiv:2107.06658v3`.

## Formalization Notes

The notes below record minor statement discrepancies and formalization choices noted while
formalizing Matthew E. Levine and Andrew M. Stuart, *A Framework for Machine Learning of Model Error
in Dynamical Systems* (`arXiv:2107.06658v3`, `main.tex`). Each item below identifies the exact
compiled LaTeX location in `arXiv:2107.06658v3`, explains the mathematical point, and links the
corresponding Lean 4 declarations.

### 1. Assumption 6 (Section 5.3.1, line 1747) — `f^\dag` vs `m^\dag` and Theorem 5.4 generalizations

- **Compiled source location (`arXiv:2107.06658v3`)**: `main.tex`,
  Section 5.3.1, Assumption 6 (line 1747; used in Theorem 5.4, lines 1764–1781, and proved in
  Section 8.2 / Appendix, lines 3132–3217).
- **Observation**: Line 1747 displays the uniform approximation condition as
  $$\sup_{x, y \in B(0, \rho_T)} \|f^\dag(x, y) - f_1(x, y; \theta)\| \le \delta,$$
  whereas the augmented ODE Eq. (4.3) has right-hand side
  $\dot{x} = f_0(x) + f_1(x, r; \theta)$ and the true system Eq. (2.8) has
  $\dot{x} = f^\dag(x, y) = f_0(x) + m^\dag(x, y)$. In Section 8.2 (line 3145), the authors' proof
  writes the intended condition
  $$\|m^\dag(x, y) - f_1(x, y; \theta_m)\| \le \delta_o$$
  so that $f_0(x)$ cancels when subtracting the two systems (note also that Section 8.2 line 3139
  writes $B(0, 2\rho_T)$ in the proof text while line 1747 states $B(0, \rho_T)$). If $f_1$
  approximates $f^\dag$ instead of $m^\dag$ whenever $f_0 \neq 0$, the mechanistic term $f_0(x)$ is
  counted twice in $\dot{x}_\delta = f_0(x_\delta) + f_1(x_\delta, r_\delta; \theta)$.
- **Formal counterexample**: `Papers.arxiv_2107_06658.counterexample_Aapprox_fDag_typo` in
  `Papers/arxiv_2107_06658/RNNGeneral.lean` constructs the constant-velocity system $d_x = d_y = 1$,
  $f_0(x) = 1$, $m^\dag(x, y) = 0$, $g^\dag(x, y) = 0$ (so $f^\dag(x, y) = 1$) with $f_1 \equiv 1$
  and $f_2 \equiv 0$, satisfying literal Assumptions 3–6 with zero approximation error on $B(0, 3)$
  ($\rho_T = 3$), while $\dot{x} = 1$ and $\dot{x}_\delta = 2$ diverge by at least $1/2$ on
  $[0, 1]$ for every initialization $(x_\delta(0), r_\delta(0))$.
- **Amended formalization**: `Papers.arxiv_2107_06658.general_ode_universal_approx` in
  `Papers/arxiv_2107_06658/RNNGeneral.lean` formalizes Theorem 5.4 with `f₁` approximating `m†` (and
  `f₂` approximating `g†`) directly on `Metric.ball 0 ρT` (matching line 1747 of Assumption 6) by
  shrinking the initial condition $u_0 = (1 - \alpha) z_0$ so that the shrunk true orbit retains a
  uniform compact margin inside $B(0, \rho_T)$, and pivoting Gronwall stability on the fixed true
  vector field `coupledRHS`. In addition, `general_ode_universal_approx` strictly generalizes
  Theorem 5.4 by allowing separate parameter dimensions `(n₁, θ₁)` for `f₁` and `(n₂, θ₂)` for
  `f₂`, and allowing arbitrary parameter-dependent Lipschitz constants `Lf₁ n θ`, `Lf₂ n θ` while
  dropping redundant $C^1$ regularity hypotheses on `f₁` and `f₂`.

### 2. Assumption 8 (Section 5.3.2, lines 1847–1852) — Non-constant activation and Lipschitz regularity

- **Compiled source location (`arXiv:2107.06658v3`)**: `main.tex`,
  Section 5.3.2, Assumption 8 (lines 1847–1852), Theorem 5.6 (lines 1865–1884), and Section 8.3
  (Appendix, lines 3220–3350).
- **Observation**: Assumption 8 asks that $\sigma_0 \in C^1(\mathbb{R}; \mathbb{R})$
  be bounded and monotonic with bounded first derivative, without explicitly excluding constant
  functions such as $\sigma_0 \equiv 0$. A constant activation satisfies all stated clauses of
  Assumption 8, yet forces $\dot{r}_\delta = \sigma(A r_\delta + B x_\delta + c)$ to be constant
  so that $r_\delta(t)$ is affine and $\dot{x}_\delta = f_0(x_\delta) + C r_\delta(t)$ cannot
  approximate general hidden dynamics, nor satisfy universal two-layer neural-network approximation
  invoked in Section 8.3 (line 3226).
- **Formal counterexample**:
  `Papers.arxiv_2107_06658.counterexample_Asigma_constant_activation` in
  `Papers/arxiv_2107_06658/RNNLinearCoupling.lean` verifies that $\sigma_0 \equiv 0$ satisfies
  `IsBoundedMonotoneC1 σ₀` while for $d_x = d_y = 1$, $f_0 = 0$, $m^\dag(x, y) = y$, and
  $g^\dag(x, y) = 1$ ($x(t) = t^2 / 2$ from $(0, 0)$), no linear-coupling RNN of any hidden
  dimension $d_r$ and initialization can achieve $\sup_{t \in [0, 1]} \|x(t) - x_\delta(t)\| \le
  1/32$.
- **Amended formalization**: `Papers.arxiv_2107_06658.linearCoupling_rnn_universal_approx` in
  `Papers/arxiv_2107_06658/RNNLinearCoupling.lean` adds only the non-constancy hypothesis
  `∃ t₁ t₂ : ℝ, σ₀ t₁ ≠ σ₀ t₂` on `σ₀`, and strictly generalizes regularity by mollifying `mDag`
  via `mollify_lipschitz_contDiff2` so no extra differentiability hypotheses beyond global
  Lipschitz continuity in Assumption 7 are needed; `witness_linearCoupling_rnn` instantiates all
  hypotheses with `Real.tanh`.

### 3. Eq. (5.4) (Section 5.1.2) — Discrete-Time Tikhonov Objective

- **Compiled source location (`arXiv:2107.06658v3`)**: `main.tex`, Section 5.1.2, Eq. (5.4).
- **Observation & repair**: Eq. (5.4) prints $C\phi(x(t))$ inside the discrete sum over $k = 0, \dots, K-1$ as a typographical slip for $C\phi(x_k)$ (formalized as `C.toEuclideanLin (φ k)` in `discreteTikhonovLoss`). Furthermore, Eq. (5.4) omits the $1/2$ factor on its empirical sum while retaining $\lambda/2$ on $\|C\|_F^2$, yielding the exact normal equation $(2 Z_K + \lambda I) (C^\ast)^T = 2 Y_K$ proved in `Papers.arxiv_2107_06658.existsUnique_globalMinimizer_discreteTikhonovLoss`.

### 4. Identifier Alignment with Compiled Theorem Numbers

- The Lean declaration `Papers.arxiv_2107_06658.theorem_5_1_excess_risk_gen_error` in `Papers/arxiv_2107_06658/LearningTheory.lean` formalizes compiled **Theorem 5.2** (Section 5.2).
- The Lean declarations `lemma_A1_theta_asymptotics` and `lemma_A2_excess_gen_bounds` formalize compiled **Lemma 8.1** and **Lemma 8.2** (Section 8.1 / Appendix).

## Source & Attribution

- **Title**: *A Framework for Machine Learning of Model Error in Dynamical Systems*
- **Authors**: Matthew E. Levine and Andrew M. Stuart
- **Copyright**: Copyright © 2021 Matthew E. Levine and Andrew M. Stuart (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2107.06658](https://arxiv.org/abs/2107.06658) (`arXiv:2107.06658v3`, submitted 14 July 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical deed [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" without warranties of any
  kind, as set forth in Section 5 of the CC BY 4.0 Legal Code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2107_06658/`,
  together with this `README.md`, are an AI-generated formalization adapted from `arXiv:2107.06658v3`
  that translates the paper's definitions, statements, and proofs into Lean 4 (including statement
  clarifications documented in `## Formalization Notes`). No endorsement by, or affiliation with,
  Matthew E. Levine or Andrew M. Stuart is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2107_06658` are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and
zero open-conjecture hypotheses:

- **Formalized sections**: continuous-time Markovian and multiscale ODE model-error formulations
  (Sections 2.1, 2.3, and 4.3: Eq. (2.2), Eq. (2.8), Eq. (4.3)), statistical population and
  trajectory `L²` losses (Section 3: Eq. (3.2)–(3.4)), Section 5.1 & Section 8.5 / Appendix
  (continuous- and discrete-time Tikhonov-regularized random-feature linear inverse problems,
  Eq. (5.2)–(5.4) and Eq. (8.18)), Section 5.2 & Section 8.1 / Appendix (ergodic consistency,
  Central Limit Theorem, Law of the Iterated Logarithm, excess risk and generalization error rates
  in Theorem 5.2 and Lemmas 8.1–8.2), Section 5.3.1 & Section 8.2 / Appendix (perturbed ODE
  Gronwall bound, Theorem 5.4, and Remark 5.5), Section 5.3.2 & Section 8.3 / Appendix
  (invariant-manifold differential identity Eq. (5.18), vector-valued Cybenko/Hornik two-layer
  approximation with surjective output weights, block-matrix continuous-time RNN lifting, and
  Theorem 5.6), and Section 6.4 Examples 1–2 (exact 4D Lorenz '63 invariant-manifold conservation
  laws).
- **Out-of-scope and empirical sections**: discrete-time Markovian and non-Markovian equations
  (Eq. (2.4)–(2.6), Eq. (2.10)–(2.12), Eq. (4.2), and Eq. (4.9)–(4.10)), optimization and
  data-assimilation training objectives (Eq. (4.1) and Eq. (4.5)–(4.7)), continuous-time delay
  equations (Eq. (4.8)), explicit `tanh` random-feature sampling construction (Section 8.4), and
  the numerical simulation experiments in Section 6 (Sections 6.1–6.3 and empirical training curves
  in Section 6.4 for Lorenz '63 and multiscale Lorenz '96) are outside formal theorem scope.
- **Statement clarifications**: Minor typographical and missing-assumption items in
  `arXiv:2107.06658v3` (the `f†` vs `m†` symbol in Assumption 6, implicit non-constancy of `σ₀` in
  Assumption 8, and the `φ(x(t))` vs `φ_k` and `1/2` factor in Eq. (5.4)) are documented with
  formal counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2107.06658v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 3 & 5.2 (Statistical losses, linear hypothesis class, Assumptions 1–2) | `Papers/arxiv_2107_06658/Defs.lean` | `linearModel`, `linearHypothesisClass`, `populationLoss`, `empiricalLoss`, `excessRisk`, `generalizationError`, `popGram`, `empGram`, `thetaInf`, `thetaT`, `auxExcessVec`, `auxGenErr`, `IsHolderContinuous`, `IsErgodicFlowCLTLIL`, `IsHolderInvertibleBasis` |
| Sections 2.3, 4.3, & 5.3 (Coupled multiscale ODEs, augmented ODEs, linear-coupling RNN definitions) | `Papers/arxiv_2107_06658/MultiscaleODE.lean` | `coupledRHS`, `coupledSol`, `generalAugmentedRHS`, `generalAugmentedSol`, `HasBallBound`, `IsUniformApproximatorOn`, `IsBoundedMonotoneC1`, `entrywiseActivation`, `LinearCouplingRNN`, `errorTimeDerivField`, `augmentedInvariantRHS` |
| Section 5.1.1 & Section 8.5 (Eq. (8.18), covariance matrices & Frobenius algebra) | `Papers/arxiv_2107_06658/RandomFeatureCov.lean` | `outerProd`, `vecOuterProd`, `matrixTimeAvg`, `rfCovMatrix`, `rfCrossMatrix`, `frobeniusInner`, `frobeniusNormSq`, `frobeniusNormSq_add_sub`, `posSemidef_rfCovMatrix`, `posDef_rfCovMatrix_add_smul_one` |
| Section 5.1.1 & Section 8.5 (Eq. (5.2)–(5.3)) | `Papers/arxiv_2107_06658/ContinuousTikhonov.lean` | `tikhonovLoss`, `tikhonovLoss_add_sub`, `isGlobalMin_tikhonovLoss_iff`, `existsUnique_globalMinimizer_tikhonovLoss` |
| Section 5.1.2 (Eq. (5.4), discrete-time Tikhonov regression) | `Papers/arxiv_2107_06658/DiscreteTikhonov.lean` | `discreteRfCovMatrix`, `discreteRfCrossMatrix`, `discreteTikhonovLoss`, `posSemidef_discreteRfCovMatrix`, `existsUnique_globalMinimizer_discreteTikhonovLoss` |
| Section 5.2 (Eq. (5.8)–(5.9), linear normal equations) | `Papers/arxiv_2107_06658/NormalEquations.lean` | `popGram_transpose`, `empGram_transpose`, `populationLoss_linearModel_add_sub`, `existsUnique_globalMinimizer_populationLoss_linearModel`, `empiricalLoss_linearModel_add_sub`, `existsUnique_globalMinimizer_empiricalLoss_linearModel` |
| Section 5.2 & Section 8.1 (Cramér–Wold multivariate Gaussian CLT & Slutsky helpers) | `Papers/arxiv_2107_06658/CramerWold.lean` | `exists_multivariateGaussian_of_forall_inner_clt`, `tendstoInDistribution_congr_ae_eventually_eq_real`, `tendstoInDistribution_matrix_toEuclideanLin_of_tendsto_ae_real`, `tendstoInDistribution_smul_of_tendsto_ae_real` |
| Section 5.2 & Section 8.1 (Hölder attractor extensions & Birkhoff ergodic measurability) | `Papers/arxiv_2107_06658/HolderFlow.lean` | `exists_isHolderContinuous_eqOn_of_contDiff`, `exists_isHolderContinuous_eqOn_inner`, `exists_isHolderContinuous_eqOn_finset_sum`, `IsErgodicFlowCLTLIL.ae_tendsto_timeAvg`, `measurable_thetaT_flow`, `exists_lil_abs_bound_of_eqOn_attractor` |
| Section 5.2 & Section 8.1 (Lemma 8.1) | `Papers/arxiv_2107_06658/Asymptotics.lean` | `tendsto_matrix_inv_of_isUnit`, `eventually_isUnit_matrix_of_tendsto`, `thetaT_sub_thetaInf_eq`, `lemma_A1_theta_asymptotics` |
| Section 5.2 & Section 8.1 (Lemma 8.2 & excess-risk nonnegativity) | `Papers/arxiv_2107_06658/ExcessRiskBounds.lean` | `lemma_A2_excess_gen_bounds`, `excessRisk_nonneg_of_ergodic` |
| Section 5.2 (Theorem 5.2) | `Papers/arxiv_2107_06658/LearningTheory.lean` | `theorem_5_1_excess_risk_gen_error` |
| Section 5.2 (Planar rotation ergodic non-vacuity witness on `S¹ ⊆ ℝ²`) | `Papers/arxiv_2107_06658/ErgodicWitness.lean` | `witness_ergodic_learning_theory` |
| Section 5.3.1 & Section 8.2 (Theorem 5.4, Remark 5.5) | `Papers/arxiv_2107_06658/RNNGeneral.lean` | `norm_sub_globalSolution_le_of_uniform_approx`, `general_ode_universal_approx`, `general_ode_embed_excess_dim`, `counterexample_Aapprox_fDag_typo`, `witness_general_ode_approx` |
| Section 5.3.2, Section 6.4 Examples 1–2, Section 8.3 (Eq. (5.16)–(5.18)) | `Papers/arxiv_2107_06658/InvariantManifold.lean` | `contDiff_errorTimeDerivField`, `hasDerivAt_error_discrepancy_augmented`, `coupledSol_lifted_solves_augmented`, `l63_example1_conservation`, `l63_example2_conservation`, `exists_surjective_twoLayerNN_approx` |
| Section 8.3 (RNN lifting, mollification, & Gronwall bootstrap) | `Papers/arxiv_2107_06658/LinearCouplingLift.lean` | `lipschitzWith_entrywiseActivation`, `exists_lipschitzWith_linearCouplingRNN_rhs`, `linearCouplingRNNOfTwoLayer`, `linearCouplingRNNOfTwoLayer_projects_to_approx`, `norm_sub_le_of_local_lipschitz_bootstrap`, `mollify_lipschitz_contDiff2`, `local_lipschitz_errorTimeDerivField` |
| Section 5.3.2 & Section 8.3 (Theorem 5.6, constant-activation counterexample, `Real.tanh` witness) | `Papers/arxiv_2107_06658/RNNLinearCoupling.lean` | `linearCoupling_rnn_universal_approx`, `counterexample_Asigma_constant_activation`, `witness_linearCoupling_rnn` |
