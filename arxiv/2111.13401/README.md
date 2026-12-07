# Formalization of `arXiv:2111.13401` (*A Learned-SVD approach for Regularization in Diffuse Optical Tomography*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document four mathematical formula discrepancies observed in the compiled LaTeX
source of `arXiv:2111.13401v2` (*A Learned-SVD approach for Regularization in Diffuse Optical
Tomography*, by Alessandro Benfenati, Giuseppe Bisazza, and Paola Causin), together with compiled
Lean counterexamples on genuine carriers satisfying all standing assumptions and the repaired
theorems proved in this formalization.

### 1. Linear SVD Bridge Arrow Label in the Commutative Diagram (`lSVD.tex`, Eq. ``, line 51)

- **Source location**: `lSVD.tex`, Section 4, Eq. ``
  (line 51), `arXiv:2111.13401v2`.
- **Note**: In the diagram connecting the data latent representation $\mathbf{z}_y$ downward
  to the signal latent representation $\mathbf{z}_\mu$, the vertical arrow $\mathbf{z}_y \to
  \mathbf{z}_\mu$ is labeled with $\Sigma$ on one side and $\mathbf{S}$ (the forward singular value
  matrix) on the other, whereas the accompanying text (lines 19, 42, and Remark 2 ``)
  specifies that the inverse bridge mimics $\mathbf{S}^{-1}$ (or the Tikhonov filter
  $f_\alpha(\mathbf{S})$). Applying $\mathbf{V}\mathbf{S}\mathbf{U}^\top$ to $\mathbf{y} =
  \mathbf{J}\mathbf{x}$ scales singular components by $\sigma_i^2$ rather than recovering
  $\mathbf{x}$.
- **Counterexample**: `DiffuseOpticalTomography.erratum_lsvd_diagram_S_not_inverse` in
  `Papers/arxiv_2111_13401/LearnedSVD.lean` constructs the invertible $2 \times 2$ matrix
  $J = \mathrm{diag}(2, 1)$ with canonical compact SVD $(I_2, (2, 1), I_2)$ and shows that using
  $\mathbf{S}$ (`f = id`) maps $J(1, 0) = (2, 0)$ to $(4, 0) \ne (1, 0)$, whereas $\mathbf{S}^{-1}$
  (`f = Inv.inv`) recovers $(1, 0)$ exactly.
- **Amended statements**: `DiffuseOpticalTomography.linearLearnedSVD_reconstruct_mulVec_eq_self`,
  `DiffuseOpticalTomography.linearLearnedSVD_reconstruct_mulVec_eq_self_of_rank_eq`, and
  `DiffuseOpticalTomography.isMin_tikhonovObj_linearLearnedSVD` in
  `Papers/arxiv_2111_13401/LearnedSVD.lean`.

### 2. Subgradient Base Point in the Bregman Divergence Formula (`numexp.tex`, Section 5.3, line 95)

- **Source location**: `numexp.tex`, Section 5.3 ("Bregman approach"),
  displayed equation at lines 93–96, `arXiv:2111.13401v2`.
- **Note**: The Bregman divergence is written as
  $$D_{\mathcal{R}}^{\mathbf{p}}(\boldsymbol{\xi}, \boldsymbol{\eta}) = \mathcal{R}(\boldsymbol{\xi}) - \mathcal{R}(\boldsymbol{\eta}) - \langle \mathbf{p}, \boldsymbol{\xi} - \boldsymbol{\eta} \rangle, \qquad \mathbf{p} \in \partial \mathcal{R}(\boldsymbol{\xi}),$$
  with $\mathbf{p}$ taken in the subdifferential at the first argument $\boldsymbol{\xi}$ rather
  than the second argument $\boldsymbol{\eta}$ (whereas the immediately following lines 99–101
  correctly write $\mathbf{p}^k \in \partial \mathcal{R}(\boldsymbol{\delta\mu}_a^k)$ for
  $D_{\mathcal{R}}^{\mathbf{p}^k}(\boldsymbol{\delta\mu}_a, \boldsymbol{\delta\mu}_a^k)$).
  Whenever $\mathbf{p} \in \partial \mathcal{R}(\boldsymbol{\xi})$ for a convex functional
  $\mathcal{R}$, the subgradient inequality forces
  $D_{\mathcal{R}}^{\mathbf{p}}(\boldsymbol{\xi}, \boldsymbol{\eta}) \le 0$, and it can be strictly
  negative.
- **Counterexample**: `DiffuseOpticalTomography.subgradBregmanDiv_nonpos_of_mem_hilbertSubdiff_left`
  and `DiffuseOpticalTomography.erratum_bregmanDiv_subdiff_base_neg` in
  `Papers/arxiv_2111_13401/Bregman.lean` prove nonpositivity for every convex functional and exhibit
  the convex continuous $\ell_1$ regularizer $R(x) = |x|$ on $\mathbb{R}$ with $p = 1 \in \partial R(1)$,
  $\xi = 1$, and $\eta = -1$, yielding $D_R^1(1, -1) = -2 < 0$.
- **Amended statements**: `Optimization.subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff` (with
  $p \in \partial R(\eta)$) and `DiffuseOpticalTomography.mem_hilbertSubdiff_of_isScaledBregmanTraj`
  in `Papers/arxiv_2111_13401/Bregman.lean`.

### 3. Forward-Backward Proximal Subproblem Arguments (`numexp.tex`, Section 5.3, line 114)

- **Source location**: `numexp.tex`, Section 5.3 ("Bregman approach"),
  displayed equation at lines 113–115, `arXiv:2111.13401v2`.
- **Note**: The forward-backward iteration is printed as
  $$\mathbf{x}^{k+1} \gets \arg\min_{\mathbf{x}} f_0(\mathbf{x}^k) + \frac{1}{2\gamma}\|\mathbf{x} - (\mathbf{x}^k - \gamma \nabla f_1(\mathbf{x}))\|_2^2,$$
  evaluating the nonsmooth term at the fixed iterate $\mathbf{x}^k$ instead of the optimization
  variable $\mathbf{x}$ (and evaluating $\nabla f_1$ at $\mathbf{x}$ instead of $\mathbf{x}^k$).
  Because $f_0(\mathbf{x}^k)$ is constant in $\mathbf{x}$, the minimization ignores $f_0$ completely
  and does not yield soft thresholding when $f_0$ is the $\ell_1$ penalty. (Line 116 also prints
  $f_0(\cdot) = \|\cdot\|_1$ without the factor $\alpha$, whereas Eq. `` and
  Algorithm 1 line 128 use $\alpha \|\cdot\|_1$ and $\mathrm{soft}_{\gamma\alpha}$.)
- **Counterexample**: `DiffuseOpticalTomography.erratum_fb_subproblem_ignores_f0` in
  `Papers/arxiv_2111_13401/Bregman.lean` takes $f_0(z) = |z|$, $f_1 = 0$, $x_k = 1$, and
  $\gamma = 1/2$, proving that the literal objective has unique minimizer $x = 1$, whereas the
  proximal objective with $f_0(x)$ has unique minimizer $\mathrm{soft}_{1/2}(1) = 1/2 \ne 1$.
- **Amended statements**: `DiffuseOpticalTomography.proximal_le_forall_iff_eq_bregmanInnerFBStep`
  and `DiffuseOpticalTomography.bregmanInnerFBStep_eq_iff_isBregmanInnerL1Min` in
  `Papers/arxiv_2111_13401/Bregman.lean`.

### 4. Missing Regularization Weight $\alpha$ on $\mathbf{p}^k$ in Algorithm 1 (`numexp.tex`, Algorithm 1 ``, line 127)

- **Source location**: `numexp.tex`, Section 5.3, Algorithm 1
  (``), line 127, `arXiv:2111.13401v2`.
- **Note**: The inner subproblem in Eq. `` (lines 103–104) minimizes
  $$\frac{1}{2}\|\mathbf{J}\boldsymbol{\delta\mu}_a - \mathbf{y}\|_2^2 + \alpha \|\boldsymbol{\delta\mu}_a\|_1 - \alpha \langle \mathbf{p}^k, \boldsymbol{\delta\mu}_a \rangle,$$
  whose smooth part $f_1(\mathbf{x}) = \frac{1}{2}\|\mathbf{J}\mathbf{x} - \mathbf{y}\|_2^2 -
  \alpha \langle \mathbf{p}^k, \mathbf{x} \rangle$ has gradient
  $\nabla f_1(\mathbf{x}) = \mathbf{J}^\top(\mathbf{J}\mathbf{x} - \mathbf{y}) - \alpha \mathbf{p}^k$,
  giving the forward step
  $\mathbf{z}^l = (\mathbf{I} - \gamma \mathbf{J}^\top \mathbf{J})\mathbf{x}^\star + \gamma(\mathbf{J}^\top \mathbf{y} + \alpha \mathbf{p}^k)$.
  Line 127 of Algorithm 1 omits the factor $\alpha$ in front of $\mathbf{p}^k$, printing
  $\mathbf{z}^l \gets (\mathbf{I} - \gamma \mathbf{J}^\top \mathbf{J})\mathbf{x}^\star + \gamma(\mathbf{J}^\top \mathbf{y} + \mathbf{p}^k)$.
  Whenever $\alpha \ne 1$ and $\mathbf{p}^k \ne \mathbf{0}$, fixed points of the unscaled step fail
  to minimize Eq. ``.
- **Counterexample**: `DiffuseOpticalTomography.erratum_bregman_missing_alpha_suboptimal` in
  `Papers/arxiv_2111_13401/Bregman.lean` sets $m = n = 1$, $J = 1$, $y = [2]$, $\alpha = 2$,
  $p = [1] \in \partial\|\cdot\|_1([1])$, and $\gamma = 1/2$, proving that $[1]$ is a fixed point
  of the unscaled update `unscaledBregmanFBStep` with objective value $1/2$, whereas the unique
  global minimizer of Eq. `` (and unique fixed point of the repaired update
  `bregmanInnerFBStep`) is $[2]$ with objective value $0$.
- **Amended statements**: `DiffuseOpticalTomography.bregmanInnerFBStep`,
  `DiffuseOpticalTomography.bregmanInnerFBStep_eq_iff_isBregmanInnerL1Min`,
  `DiffuseOpticalTomography.exists_isBregmanInnerL1Min_and_tendsto_bregmanInnerFBStep`,
  `DiffuseOpticalTomography.tendsto_bregmanInnerFBStep_of_matrixScaledBregmanTraj`, and
  `DiffuseOpticalTomography.exists_matrixScaledBregmanTraj_l1` in
  `Papers/arxiv_2111_13401/Bregman.lean`.

*(Minor typographical note outside the four items above: in `lSVD.tex` Eq. (19), line 33, the signal
decoder is printed as $\widehat{\boldsymbol{\mu}}_a = \phi_d^\mu(\boldsymbol{\mu}_a)$ rather than
$\phi_d^\mu(\mathbf{z}_\mu)$, and in `numexp.tex` line 81 the Elastic-Net fidelity term omits the
exponent $2$ on $\|\mathbf{J}\boldsymbol{\delta\mu}_a - \mathbf{y}\|$; both are consistent with
the intended definitions in Eq. ``, `setting.tex` Eq. (4), and `numexp.tex`
line 99, which the formalization follows.)*

## Source & Attribution

- **Title**: *A Learned-SVD approach for Regularization in Diffuse Optical Tomography*
- **Authors**: Alessandro Benfenati, Giuseppe Bisazza, Paola Causin
- **Copyright**: Copyright © 2021 Alessandro Benfenati, Giuseppe Bisazza, and Paola Causin (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2111.13401](https://arxiv.org/abs/2111.13401) (`arXiv:2111.13401v2`, first submitted 2021-11-26, revised `v2` 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and provided as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2111_13401/` (and `Papers/arxiv_2111_13401.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint, translating and formally proving its mathematical definitions, derivations, and variational/spectral properties in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

This directory formalizes the mathematical framework, PDE derivations, variational regularization
theory, spectral filtering, Learned-SVD architecture, and benchmark geometry of `arXiv:2111.13401v2`
in Lean 4 under the namespace `DiffuseOpticalTomography`, exported via the umbrella module
`Papers.arxiv_2111_13401` ([`Papers/arxiv_2111_13401.lean`](Papers/arxiv_2111_13401/)).

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) only; zero external `megatheorem` axioms and zero
  open-conjecture assumptions are used.
- **Scope boundary**: All mathematical definitions, derivations, spectral representations,
  regularization well-posedness and convergence theorems, neural architecture regularity/range
  properties, and benchmark domain/metric definitions from Sections 2–5 are formalized. The
  empirical MATLAB neural-network training runs, FEM synthetic data generation, and empirical
  test-set statistics reported in Section 5 (Table I and Figures 3–5) are experimental numerical
  simulations outside the scope of formal proof.

## Section-to-Module Mapping

| Source Section & Labels | Contents | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`setting.tex`, ``–``) | Abstract CW-DOT parameter-to-state map, Banach/Hilbert least-squares discrepancy, variational and normal-equation optimality | [`Setting.lean`](Papers/arxiv_2111_13401/Setting.lean): `IsPhysicsDrivenForwardMap`, `leastSquaresDiscrepancy`, `IsLeastSquaresMinimizer`, `isLeastSquaresMinimizer_iff_variational`, `isLeastSquaresMinimizer_iff_normal_eq` |
| Section 3.1–3.2 (`variational.tex`, ``–``) | Admissible optical parameter space $Q$, diffusion coefficient approximation bounds, steady-state diffusion PDE, exact zero-error Robin/Fresnel BC transfer, exact nonlinear Rytov exponential linearization identity, and 2D planar witnesses | [`Setting.lean`](Papers/arxiv_2111_13401/Setting.lean): `admissibleOpticalBox`, `admissibleOpticalParams`, `diffusionCoeff`, `approxDiffusionCoeff`, `approxDiffusionCoeff_sub_diffusionCoeff_div`, `diffusionOp`, `robinBoundaryOp`, `modifiedHelmholtzOp`, `rytovField`, `diffusionOp_rytovField`, `modifiedHelmholtzOp_mul_of_rytovField`, `inner_gradient_eq_zero_and_robinBoundaryOp_mul_eq_zero`, `exists_planar_rytov_pde_and_robin_witness` |
| Section 3.3 & Section 5.3 Elastic Net (`variational.tex`, ``–``; `numexp.tex` §5.3) | Discrete Rytov sensitivity matrix, Green's-function source-detector reciprocity, Elastic-Net / Tikhonov / Lasso variational existence, strict-convexity uniqueness ($0 \le \vartheta < 1$), pure-Lasso non-uniqueness sharpness ($\vartheta = 1$), normal equations, ISTA convergence, and concrete 2D DOT witness | [`Variational.lean`](Papers/arxiv_2111_13401/Variational.lean): `rytovSensitivityMatrix`, `rytovSensitivityMatrix_swap_apply`, `discreteRegularizedObj`, `elasticNetPenalty`, `elasticNetObj`, `IsElasticNetMin`, `exists_isElasticNetMin`, `existsUnique_isElasticNetMin`, `isElasticNetMin_zero_iff_normal_eq`, `isElasticNetMin_collinearLassoDesign_nonunique`, `elasticNetIstaStep`, `exists_isElasticNetMin_and_tendsto_elasticNetIstaStep`, `existsUnique_isElasticNetMin_exampleSensitivityMatrix` |
| Section 4 & Section 5.2 (`lSVD.tex`, ``, ``; `numexp.tex` §5.2) | Tikhonov SVD spectral filter $f_\alpha(\sigma) = \sigma / (\sigma^2 + \alpha)$, unique optimality and universal stability, truncated SVD filtering, generalized `LearnedSVD` architecture, linear SVD realization, Lipschitz error decomposition, and 1-layer `tanh`/`sigmoid` + 7-layer `tanh` bridge neural instantiation | [`LearnedSVD.lean`](Papers/arxiv_2111_13401/LearnedSVD.lean): `tikhonovFilter`, `tikhonovObj`, `svdFilteredSol`, `tikhonov_normal_eq_svdFilteredSol`, `existsUnique_isMin_tikhonovObj`, `vecL2NormSq_svdFilteredSol_tikhonovFilter_le`, `tsvdFilter`, `LearnedSVD`, `linearLearnedSVD`, `isMin_tikhonovObj_linearLearnedSVD`, `linearLearnedSVD_reconstruct_mulVec_eq_self`, `LearnedSVD.dist_reconstruct_le`, `TanhMLP`, `neuralLearnedSVD`, `witnessNeuralLearnedSVD`, `witnessNeuralLearnedSVD_properties` |
| Section 5.1, 5.3 Bregman, & 5.4 (`numexp.tex`, ``, ``) | Scaled Bregman iteration monotonicity, exact-solution Bregman-distance descent, $O(1/N)$ residual decay, add-back equivalence, unconditional outer-loop $\ell_1$ trajectory existence, soft thresholding, unconditional inner Forward-Backward $\ell_1$ solver convergence, 2D semidisk domain with 19 interior sources and 20 boundary detectors, and ACR/TPR metrics | [`Bregman.lean`](Papers/arxiv_2111_13401/Bregman.lean): `bregmanInnerObj`, `IsScaledBregmanTraj`, `antitone_residual_norm_of_isScaledBregmanTraj`, `antitone_subgradBregmanDiv_of_isScaledBregmanTraj`, `residual_norm_sq_le_mul_div_of_isScaledBregmanTraj`, `paperSoftThreshold_eq_softThreshold`, `bregmanInnerFBStep`, `bregmanInnerFBStep_eq_iff_isBregmanInnerL1Min`, `tendsto_bregmanInnerFBStep_of_matrixScaledBregmanTraj`, `exists_matrixScaledBregmanTraj_l1`, `exists_nontrivial_matrixScaledBregmanTraj_l1`, `semidiskDomain`, `benchmarkDetectorPos_mem_frontier_semidiskDomain`, `benchmarkSourcePos_mem_semidiskDomain`, `avgContrastRecovery`, `truePositiveRatio` |
