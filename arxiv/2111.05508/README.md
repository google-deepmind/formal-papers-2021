# Training Generative Adversarial Networks with Adaptive Composite Gradient (`arXiv:2111.05508v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, spectral stability analysis, and
convergence theorems from Huiqing Qi, Fang Li, Shengli Tan, and Xiangyun Zhang, *Training
Generative Adversarial Networks with Adaptive Composite Gradient* (`arXiv:2111.05508v1`).

## Formalization Notes

The following discrepancies between the compiled source `ACG.tex`
(`arXiv:2111.05508v1`) and exact mathematical statements were identified and resolved during
formalization:

1. **Step-size inequality sign and implicit $|\tau| < 1$ hypothesis in Proposition 5.5 (eq. (18), `ACG.tex` line 520 & Appendix A.3 line 965)**:
   - *Source statement*: Assumes
     $0 < \alpha + \beta_1 \le \frac{1}{\sqrt{\lambda_{\max}(A^{\mathrm{T}} A)}}$ together with
     $$|\alpha + \beta_1| + |2\beta_1(1 + \gamma)| \le \frac{(\alpha + \beta_1)^2 \sqrt{\lambda_{\min}(A^{\mathrm{T}} A)}}{10},$$
     and omits any explicit bound on the extrapolation contraction factor $\tau$ appearing in the
     iteration matrix $F$ (eq. (16)).
   - *Discrepancy*: Whenever $0 < \lambda_{\min}(A^{\mathrm{T}} A) \le \lambda_{\max}(A^{\mathrm{T}} A)$
     and $0 < \alpha + \beta_1 \le \frac{1}{\sqrt{\lambda_{\max}(A^{\mathrm{T}} A)}}$, we have
     $(\alpha + \beta_1)\sqrt{\lambda_{\min}(A^{\mathrm{T}} A)} \le 1$, so the right-hand side is
     at most $\frac{\alpha + \beta_1}{10} < \alpha + \beta_1 \le |\alpha + \beta_1| + |2\beta_1(1 + \gamma)|$.
     No real parameters satisfy both inequalities simultaneously
     (`Papers.arxiv_2111_05508.erratum_prop55_printed_hypotheses_empty` in
     `Papers/arxiv_2111_05508/SpectralAnalysis.lean`). Furthermore, because $\tau$ is an eigenvalue
     of $F$, the bound $|\tau| < 1$ (used implicitly in Appendix A.3) is strictly necessary for
     $\rho(F) < 1$ (`Papers.arxiv_2111_05508.acgBlockMatrix_not_spectralRadius_lt_one_of_one_le_abs_tau`).
   - *Formalization resolution*: In Appendix A.3 (the unnumbered display immediately preceding
     eq. (A.14), line 967), the argument uses only
     $|t| = |(\alpha + \beta_1) - 2\beta_1(1 + \gamma)|\xi \le s^2 / 10$ together with $|\tau| < 1$.
     Replacing the left-hand side by $|(\alpha + \beta_1) - 2\beta_1(1 + \gamma)|$ and making
     $|\tau| < 1$ explicit renders the hypotheses jointly satisfiable (verified by
     `Papers.arxiv_2111_05508.acg_bilinear_nonvacuity_witness` on a $2 \times 2$ non-diagonal
     matrix with distinct eigenvalues $1$ and $9$ and singular $F$ at $\tau = 0$) while preserving
     $\rho(F) < 1$ and linear convergence of $\Delta_t$ (`acgBlockMatrix_spectralRadius_lt_one`,
     `acgBlockMatrix_spectralRadius_lt_one_of_isUnit`, `acg_bilinear_lyapunov_linear_convergence`,
     `acg_bilinear_case2_lyapunov_linear_convergence`).

2. **Typographical index on the right-hand side of eq. (23) (`ACG.tex` line 582)**:
   - *Source statement*: Prints
     $$W_{t+1} = W_{t+1} - (\alpha + \beta_1) g(W_t) + \beta_1(1 + \gamma) g(W_{t-1}) - \beta_2 \bar{W}_{t+s}.$$
   - *Discrepancy*: Having $W_{t+1}$ on both sides cancels $W_{t+1}$ and forces $g(W_t) = 0$
     (e.g., at $\alpha = 1, \beta_1 = 0, \beta_2 = 0$; verified in
     `Papers.arxiv_2111_05508.erratum_f17_literal_false` in
     `Papers/arxiv_2111_05508/GeneralGameConvergence.lean`).
   - *Formalization resolution*: The first term on the right-hand side is $W_t$, matching the
     composite gradient update eq. (5) (`acg_three_term_identity`, `acgGeneralStep_case2_eq`).

3. **Potential-game, momentum-schedule, and iterate hypotheses in Section 5.2 & Remark 4.1 (`ACG.tex` lines 540–586)**:
   - *Source statement*: Claims that whenever every player loss $\ell_i$ belongs to
     $\mathscr{F}_L^{1,1}$, the general $n$-player ACG update in Case 2 reduces to Nesterov's
     Accelerated Gradient (NAG) method eq. (19) with constant parameters $(\alpha, \beta)$
     and inherits its $\mathscr{O}(1/t^2)$ convergence bound at $W_t$.
   - *Discrepancy*:
     1. Even for two-player games whose individual losses are jointly $C^2$, $1$-strongly convex,
        and $3$-smooth with a global Nash equilibrium at $(0, 0)$ — such as
        $\ell_1(x, y) = x^2 + xy + y^2$ and $\ell_2(x, y) = x^2 - xy + y^2$ — the simultaneous
        gradient $g(x, y) = (2x + y, 2y - x)$ has nonzero skew-symmetric Hessian part
        (`gameHessianSkew g 0 0 1 = 1`) and is not the gradient of any scalar potential $\Phi$
        (`Papers.arxiv_2111_05508.erratum_general_game_not_potential` in
        `Papers/arxiv_2111_05508/GeneralGameConvergence.lean`).
     2. Nesterov's accelerated scheme achieving $\mathscr{O}(1/t^2)$ uses the time-varying
        momentum schedule $\beta_t = (\theta_t - 1) / \theta_{t+1}$ and evaluates the objective gap
        at the primal gradient iterate $x_t = Y_{t-1} - L^{-1} g(Y_{t-1})$ rather than the
        extrapolated iterate $Y_t$.
   - *Formalization resolution*: Formalized the algebraic three-term correspondence
     (`acg_eq_nag_of_param_match`, `acgGeneralStep_eq_nag_of_param_match`), existence of admissible
     time-varying parameter schedules (`exists_acg_nag_param_schedule`), and the
     $\mathscr{O}(1/t^2)$ / $\mathscr{O}(1/t)$ rates for `acgGeneralStep` trajectories under the
     potential-game assumption $g = \nabla \Phi$ with $\Phi \in \mathscr{F}_L^{1,1}$
     (`acg_potential_game_accelerated_rate`, `acg_potential_game_case1_rate`).

4. **Vacuous stability inequality in Definition 5.7 (`ACG.tex` lines 541–543)**:
   - *Source statement*: Defines $W^*$ to be a Local Nash Equilibrium (fixed point) when
     $g(W^*) = 0$, and then adds: "We say that it is stable if $g(W^*) \ge 0$, unstable if
     $g(W^*) \le 0$."
   - *Discrepancy*: Whenever $g(W^*) = 0$, both $0 \le g(W^*)$ and $g(W^*) \le 0$ hold
     simultaneously (`Papers.arxiv_2111_05508.erratum_localNashFixedPoint_stability_vacuous` in
     `Papers/arxiv_2111_05508/Defs.lean`), so those inequalities cannot distinguish stable from
     unstable fixed points.
   - *Formalization resolution*: `IsLocalNashFixedPoint` formalizes the fixed-point condition
     $g(W^*) = 0$, and `erratum_localNashFixedPoint_stability_vacuous` records the simultaneous
     holding of both inequalities at every fixed point.

5. **Zero-sum min-max saddle vs. stationary fixed point in Section 6.1 toy games $g_2, g_3$ (eq. (24), `ACG.tex` lines 596–606, 642, 646)**:
   - *Source statement*: Writes $\min_{\theta} \max_{\phi} (3\theta^2 + \phi^2 + 4\theta\phi)$
     for $g_2$ and $\min_{\theta} \max_{\phi} (\theta^2 + \phi^2 - 4\theta\phi)$ for $g_3$ in
     Section 6.1.
   - *Discrepancy*: Because $\phi \mapsto +\phi^2$ is convex rather than concave, the origin
     $(0, 0)$ is a stationary fixed point of the simultaneous gradient field
     (`isLocalNashFixedPoint_toyQuadGame2`, `isLocalNashFixedPoint_toyQuadGame3`) and is not a
     global zero-sum min-max Nash equilibrium (`not_isNashEquilibrium_toyQuadGame2`,
     `not_isNashEquilibrium_toyQuadGame3` in `Papers/arxiv_2111_05508/GeneralGameConvergence.lean`).
   - *Formalization resolution*: Formalized the exact printed payoffs `toyQuadGame2` and
     `toyQuadGame3`, their simultaneous-gradient fixed points at $(0, 0)$, and disproofs of global
     zero-sum Nash equilibrium at $(0, 0)$.

6. **Minor notation typos in `ACG.tex`**:
   - Line 273 (eq. (3)): prints $\ell_1(w^1, w^2) = -(w^1)^{\mathrm{T}} A w^2$ instead of
     $\ell_2(w^1, w^2) = -(w^1)^{\mathrm{T}} A w^2$.
   - Line 613: prints $\ell_1(x, y, z) = -xz - yz + \frac{1}{10} z^2$ instead of $\ell_3(x, y, z)$.
   - Appendix A.3 lines 954 and 958: print $(1-s)^2$ instead of $(1-s^2)^2$ inside
     $\sqrt{(1-s^2)^2 + 4t^2}$.

## Source & Attribution

- **Title**: *Training Generative Adversarial Networks with Adaptive Composite Gradient*
- **Author(s)**: Huiqing Qi, Fang Li, Shengli Tan, Xiangyun Zhang
- **Copyright**: Copyright © 2021 Huiqing Qi, Fang Li, Shengli Tan, Xiangyun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05508 (`arXiv:2111.05508v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2111_05508` and are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

### Formalized Content (`ACG.tex`, `arXiv:2111.05508v1`)

1. **Game Formulations, Projections & ACG Algorithms (`Papers/arxiv_2111_05508/Defs.lean`)**:
   - Differentiable $n$-player games (Definition 2.1, `MultiPlayerGame`), simultaneous
     gradient (`simultaneousGrad`), Nash equilibrium stationarity
     (`simultaneousGrad_eq_zero_of_isNashEquilibrium`), game Hessian (eq. (2),
     `gameHessian`), generalized Helmholtz symmetric/skew-symmetric decomposition
     (`gameHessian_eq_symm_add_skew`), and Symplectic Gradient Adjustment (`sgaField`).
   - Zero-sum bilinear games (eq. (3), `bilinearPayoff`, `bilinearZeroSumLoss`),
     `MultiPlayerGame 2` and `GameTheory.zeroSumPayoff` instantiations
     (`bilinearMultiPlayerGame`, `neg_bilinearZeroSumLoss_eq_zeroSumPayoff`,
     `isNashEquilibrium_bilinearZeroSumLoss_zero`), Hamiltonian Hessian vanishing
     (`gameHessianSymm_bilinearJointGrad`), and affine bilinear equilibrium centering (eq. (6),
     `affineBilinearPayoff`, `affineBilinearPayoff_sub_equilibrium`).
   - Orthogonal projection onto a vector (`vecProj`, `vecProj_eq_starProjection`) and
     Proposition 5.3 (Appendix A.1, `proj_eq_smul`).
   - Least-squares trajectory extrapolation (`IsLeastSquaresExtrapolationCoeff`, `extrapolateStep`,
     `extrapolateIter`), companion matrix (`companionMatrix`,
     `companionMatrix_zero_spectralRadius_lt_one`), and Adaptive Composite Gradient Algorithms 1 and 2
     (Algorithm 1, eq. (5), Algorithm 2, `acgBilinearStep`, `acgGeneralStep`).
   - Smoothness and strong-convexity classes $\mathscr{F}_L^{1,1}$ and $\mathscr{F}_{\mu, L}^{1,1}$
     (Definition 5.6, `IsSmoothConvexClass`, and canonical
     `Optimization.IsSmoothStronglyConvex` bridge `isSmoothStronglyConvex_coe_iff_bregman`), plus
     fixed-point local Nash equilibria (Definition 5.7, `IsLocalNashFixedPoint`,
     `erratum_localNashFixedPoint_stability_vacuous`).

2. **Bilinear Convergence & OMD Complexity (`Papers/arxiv_2111_05508/BilinearConvergence.lean`)**:
   - Theorem 5.1: linear convergence to `0` of $x_{k+1} = F x_k$ when
     $\rho(F) < 1$ (`linear_convergence_of_spectralRadius_lt_one` and
     `linear_convergence_of_spectralRadius_lt_one_fintype`, generalized without requiring
     nonsingularity of $F$).
   - Theorem 5.2: non-asymptotic $\mathscr{O}((\lambda_{\max}/\lambda_{\min})
     \log(4\sqrt{2}\delta/\varepsilon))$ convergence bound for Optimistic Mirror Descent on
     invertible bilinear games (`omd_bilinear_convergence`, `omd_bilinear_convergence_exact`,
     `omd_bilinear_convergence_prodNorm`).
   - Case 1 reduction (`ACG.tex`, lines 438–454): equivalence of Algorithm 1 in Case 1 with OMD
     (`acgBilinearStep_case1_eq_omdStep`, `acgBilinearStep_case1_simultaneousGrad_eq_omdStep`) and
     full Case 1 convergence on zero-sum bilinear and affine bilinear games
     (`acg_bilinear_case1_convergence`, `acg_affine_bilinear_case1_convergence`).

3. **Spectral Analysis of the $6d \times 6d$ Iteration Matrix (`Papers/arxiv_2111_05508/SpectralAnalysis.lean`)**:
   - Composite gradient reduction (eq. (15)) and $6d \times 6d$ block matrix $F$
     (eq. (16), `acgBlockMatrix`, `acgBilinear_reduced_step_eq_mulVec`).
   - Proposition 5.4 (Appendix A.2): sixth-order characteristic polynomial
     factorization (`acgBlockMatrix_sub_scalar_det`) and spectrum characterization
     (`acgBlockMatrix_mem_spectrum_iff`, generalized without assuming nonsingularity of $A$).
   - Proposition 5.5 (Appendix A.3): eigenvalue modulus bound $\|\lambda\| < 1$
     (`acgBlockMatrix_norm_eig_lt_one`), spectral radius bound $\rho(F) < 1$
     (`acgBlockMatrix_spectralRadius_lt_one`, `acgBlockMatrix_spectralRadius_lt_one_of_isUnit`),
     linear convergence of the Lyapunov energy $\Delta_t$ (`acg_bilinear_lyapunov_linear_convergence`,
     `acg_bilinear_case2_lyapunov_linear_convergence`), sharpness when $|\tau| \ge 1$
     (`acgBlockMatrix_not_spectralRadius_lt_one_of_one_le_abs_tau`), and a $2 \times 2$
     non-diagonal non-vacuity witness with singular $F$ at $\tau = 0$
     (`acg_bilinear_nonvacuity_witness`) under the amended condition documented in `## Formalization Notes`.

4. **General $n$-Player Games, Nesterov Equivalence & Toy Games (`Papers/arxiv_2111_05508/GeneralGameConvergence.lean`)**:
   - Theorem 5.8 (eqs. (19)–(20)): Nesterov's accelerated gradient $\mathscr{O}(1/t^2)$
     convergence rate (`nesterov_accelerated_gradient_rate`).
   - Three-term momentum identities (eqs. (22)–(23), `nag_three_term_identity`,
     `acg_three_term_identity`), `acgGeneralStep` Case 1/Case 2 reductions
     (`acgGeneralStep_case1_eq`, `acgGeneralStep_case2_eq`), parameter-matching equivalence
     (`acg_eq_nag_of_param_match`, `acgGeneralStep_eq_nag_of_param_match`), time-varying schedule
     existence (`exists_acg_nag_param_schedule`), and potential-game $\mathscr{O}(1/t^2)$ and
     $\mathscr{O}(1/t)$ convergence rates (Remark 4.1, `acg_potential_game_accelerated_rate`,
     `acg_potential_game_case1_rate`).
   - Section 6.1 analytical toy games ($g_1, g_2, g_3$, and the 3-player game) analyses
     (`isNashEquilibrium_toyBilinear`, `isLocalNashFixedPoint_toyQuadGame2`,
     `isLocalNashFixedPoint_toyQuadGame3`, `not_isNashEquilibrium_toyQuadGame2`,
     `not_isNashEquilibrium_toyQuadGame3`, `toyThreePlayerGame`,
     `isNashEquilibrium_toyThreePlayerLoss`, `simultaneousGrad_toyThreePlayerGame_zero`).

### Empirical Experiments

Sections 6.2–6.3 of the source preprint report empirical neural-network training experiments
(mixtures of Gaussians, MNIST, Fashion-MNIST, CIFAR-10, and CelebA) and runtime plots rather than
mathematical theorems; every mathematical definition, algorithm, theorem, proposition, remark, and
analytical toy-game analysis in `ACG.tex` is formalized above. Discrepancies in the source preprint
resolved during formalization are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2111_05508.lean`: root umbrella module re-exporting all submodules.
- `Papers/arxiv_2111_05508/Defs.lean`: game definitions, bilinear games, projections, extrapolations,
  companion matrices, ACG Algorithms 1 & 2, smoothness classes, and fixed-point local Nash equilibria.
- `Papers/arxiv_2111_05508/BilinearConvergence.lean`: linear convergence under $\rho(F) < 1$, OMD
  complexity, and Case 1 trajectory convergence for bilinear and affine bilinear games.
- `Papers/arxiv_2111_05508/SpectralAnalysis.lean`: $6d \times 6d$ matrix $F$, characteristic
  polynomial factorization, spectral radius bound, Case 2 Lyapunov convergence, sharpness, $2 \times 2$
  non-vacuity check, and unsatisfiability proof for the printed inequality.
- `Papers/arxiv_2111_05508/GeneralGameConvergence.lean`: Nesterov $\mathscr{O}(1/t^2)$ rate,
  `acgGeneralStep` Case 1/Case 2 reductions, time-varying NAG schedules, Section 6.1 toy games, and
  general-game formalization notes counterexamples.
