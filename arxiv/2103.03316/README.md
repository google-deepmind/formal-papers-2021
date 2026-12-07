# Time-Dependent Stochastic Basis Adaptation for Uncertainty Quantification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the mathematical framework, basis-adaptation derivations,
domain-decomposition formulations, constitutive equations, and sparse-grid collocation counts from
`arXiv:2103.03316v1`.

## Source & Attribution

- **Title**: *Time-dependent stochastic basis adaptation for uncertainty quantification*
- **Authors**: Ramakrishna Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky
- **Source**: [https://arxiv.org/abs/2103.03316](https://arxiv.org/abs/2103.03316)
  (`arXiv:2103.03316v1`, dated 2021-03-04)
- **Copyright**: Copyright © 2021 Ramakrishna Tipireddy, Panos Stinis, and Alexandre M.
  Tartakovsky (Pacific Northwest National Laboratory, operated by Battelle for the U.S. Department
  of Energy under Contract DE-AC05-76RL01830), retained under the Creative Commons Attribution 4.0
  International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided "as-is" and without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_03316/*.lean`)
  together with `README.md` and `formalization.yaml` constitute an AI-generated mathematical
  formalization adapted and translated into Lean 4 from the preprint `arXiv:2103.03316v1`. No
  endorsement by, or affiliation with, the original authors, Battelle, Pacific Northwest National
  Laboratory, the University of Illinois Urbana-Champaign, or the U.S. Department of Energy is
  implied.

## Scope Disclosure

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - **Section 2 (`UniformHermiteCounterexample.lean`, `StochasticExpansions.lean`)**: general
    time-dependent SPDE operator and boundary formulation (Eqs. (1)–(2)), log-normal random
    diffusivity $a(x, \omega) = \exp(g(x, \omega))$ (`TauCeti.Probability.logNormalMeasure`),
    truncated Karhunen–Loève (KL) expansion (Eq. (3)) associated with the Fredholm covariance
    integral eigenvalue equation (Eq. (4)) and $L^2(D)$ spatial orthonormality (Eq. (5)) together
    with exact mean, covariance, variance, Gaussian-process, and log-normal marginal and
    covariance identities (`isGaussianProcess_truncatedKL`, `hasLaw_lognormalTruncatedKL`,
    `covariance_lognormalField_of_isGaussianProcess`), uniform-law impossibility results
    (`not_orthonormal_mvHermite_uniform_pi`, `not_gaussian_bounded`,
    `not_gaussian_truncatedKL_uniform`), and truncated multivariate Hermite polynomial chaos (PC)
    expansions (Eqs. (6)–(8)) along product standard Gaussian random vectors
    (`TauCeti.gaussianHermitePiBasis` and `ProbabilityTheory.HasLaw.gaussianVectorHermite`) with
    exact expectation, Parseval $L^2$-norm, and variance formulas (`covariance_fieldTruncatedPC`,
    `variance_fieldTruncatedPC`).
  - **Section 3 (`BasisAdaptationDefs.lean`, `BasisAdaptation.lean`,
    `BasisAdaptationGaussian.lean`, `SynthesisWitness.lean`)**: linear-order PC surrogate (Eq. (9),
    `linearPC_eq_truncatedPCEval`), non-overlapping spatial domain decomposition (Eq. (10)) and
    subdomain indicator restriction (Eq. (11)), subdomain covariance kernel (Eq. (12), proved PSD via
    `IsCovarianceKernel`), unconditional spectral construction of the sorted Hilbert KL eigensystem
    $(\mu_i^s(t), \phi_i^s(t, \cdot))$ from the symmetric positive semidefinite spatial Gram matrix
    (`Matrix.gram ℝ`) together with its concrete $L^2(D_s, \mu)$ Fredholm integral-operator bridge
    (Eq. (14)) and a.e. PC-to-KL bridge (`ae_linearPC_eq_kl_reconstruction`), exact derivation of
    the time-dependent linear basis-adaptation map $\eta_i^s(t) = \sum_{j=1}^d a_{ij}^s(t) \xi_j$
    (Eqs. (15)–(16)), row orthonormality of $A^s(t)$, pushforward invariance of the product standard
    Gaussian law under reduced adaptation matrices (`hasLaw_reducedAdapt_pi_gaussianReal`),
    orthonormality of the multivariate Hermite chaos basis in $\boldsymbol{\eta}^s(t)$
    (`orthonormal_reducedAdapt_hermite`), stochastic $L^2(P)$ orthonormality, exact Hilbert KL
    reconstruction (Eq. (13)), exact $r$-term tail-eigenvalue truncation residual $\sum_{i \ge r}
    \mu_i^s(t)$ (`truncation_energy_eq_tail_sum`, `integral_kl_reduced_error_norm_sq_gaussian`), and
    a genuine Hilbert-KL analytical separation theorem between time-dependent and fixed basis
    adaptation (`timeVarying_vs_fixed_basis_separation_hilbertKL`).
  - **Section 4.1 & Section 5.1 (`LinearDiffusionDD.lean`, `LinearDiffusionBenchmark.lean`)**:
    classical 1D linear time-dependent diffusion PDE (Eqs. (17)–(18)) and its subdomain restriction
    (Eqs. (19)–(21)), the $0$/$1$ interface superposition principle (both the `0 ∉ I` scalar-weight
    continuous-time formulation, `linearDiffusion_dd_global_gluing_withInit` for nonzero compatible
    basis initialization, continuous-time time-varying interface traces
    `IsLinearDiffusionInterfaceMatched`, and unconditional semi-discrete time-stepped scalar
    superposition `IsLinearDiffusionStepSol` / `linearDiffusionStep_dd_global_gluing`), equivalence
    between interior interface flux continuity and a tridiagonal (`Matrix.IsTridiagonal`) linear
    algebraic system (`fluxContinuity_iff_interfaceLinearSystem`,
    `subdomainSuperposition_fluxContinuity_iff`, `linearDiffusionStep_fluxContinuity_iff`),
    piecewise global subdomain gluing (`linearDiffusion_dd_global_gluing`,
    `IsLinearDiffusionInterfaceMatched.glue_global_properties`,
    `linearDiffusionStep_dd_global_gluing`), dynamic $L^2$ and spatial Dirichlet energy dissipation
    (`hasDerivAt_l2_energy_linearDiffusion_diff`), Section 5.1 boundary/initial conditions (Eqs.
    (26)–(27)), exponential covariance kernel on the Gaussian log-field $g$ and induced log-normal
    diffusivity process and covariance (`exists_linearBenchmark_lognormal_process`,
    `linearBenchmark_lognormal_cov`), the Figure 1 four-subdomain partitions of $(0, 1]$ and
    $(0, 1)$ (`linearBenchmarkFourSubdomains`, `linearBenchmarkFourSubdomainsOpen`,
    `linearBenchmarkNodes`), and the exact harmonic-resistance steady state
    (`linearDiffusionSteadyState`, `isLinearDiffusionSol_steadyState`).
  - **Section 4.2 & Section 5.2 (`RichardsEquation.lean`, `RichardsBenchmark.lean`)**: classical 1D
    nonlinear Richards diffusion PDE (Eqs. (22)–(23)), van Genuchten water-retention and van
    Genuchten–Mualem hydraulic conductivity constitutive equations (Eqs. (24)–(25)) with positivity,
    saturation bounds, and strict monotonicity, formal proofs that both the nonlinear Richards flux
    operator and PDE solutions violate linear superposition (`richards_superposition_fails`,
    `richards_pde_superposition_fails`), iterative subdomain interface-matching equivalence
    (`IsRichardsInterfaceMatched`, `isRichardsInterfaceMatched_fixedPoint_iff`) and global
    piecewise gluing (`glueRichardsSubdomains`, `IsRichardsInterfaceMatched.glue_global_properties`),
    hydrostatic equilibrium solutions (`isRichardsSol_hydrostatic`), and the Section 5.2
    exponential-covariance log-normal hydraulic conductivity process
    (`exists_richardsBenchmark_lognormal_process`).
  - **Section 5 (`SparseGridCost.lean`, `SynthesisWitness.lean`)**: Smolyak sparse-grid
    collocation point count hierarchy (`smolyakGridCount`) with dimension/level monotonicity,
    closed-form polynomial formulas, canonical equivalence with `SparseGrid.smolyakPointCount` for
    levels $1 \le L \le 4$ (`smolyakGridCount_eq_smolyakPointCount_of_le_four`) verifying the exact
    simulation counts $21$ ($d = 10$, level $2$), $781$ ($r = 5$, level $5$), $3124 = 4 \times 781$,
    and $8761$ ($d = 10$, level $5$), plus joint non-degenerate intended-domain synthesis witnesses
    across all sections (`exists_intendedDomain_basisAdaptation_witness`,
    `exists_fourSubdomain_interface_steadyState_witness`,
    `exists_transient_linearDiffusion_dd_witness`, `exists_section5_stochastic_benchmarks_witness`,
    `exists_richards_fixedPoint_nonvacuity_witness`).
- **Outside formalization scope**:
  - Empirical floating-point PDE discretizations, iterative solver trajectories, kernel-density
    PDF curves, and space-time error colormaps reported in Figures 2–6 of Section 5, together with
    narrative background and future-work remarks in Section 1 and Section 6.

## Formalization Notes

- **Section 2.1 (`main.tex` lines 88, 95–98, 107, and 120–124, `arXiv:2103.03316v1`) — Uniform input
  variables vs. Gaussian log-field and Hermite polynomial chaos orthonormality**:
  - Lines 88 and 95–98 introduce $g(x, \omega)$ as a Gaussian random field approximated by the
    truncated Karhunen–Loève expansion (Eq. (3)), and lines 120–124 state that
    $\{\psi_i(\boldsymbol{\xi})\}$ are multivariate Hermite polynomials that are orthonormal in
    $L^2(P)$ (Eq. (8)). In between, line 107 states that the input random variables $\xi_i$ are
    uniformly distributed. Under any non-degenerate uniform distribution $[a, b]$ ($a < b$),
    multivariate probabilists' Hermite polynomials fail $L^2$-orthonormality (the orthogonal Askey
    family for uniform laws is normalized Legendre polynomials, not Hermite polynomials), and
    finite linear combinations of bounded uniform random variables cannot follow any non-degenerate
    Gaussian law.
  - **Formalized counterexamples**:
    - `Papers.arxiv_2103_03316.integral_uniform_hermiteOne_sq_ne_one` verifies that under
      $\mathrm{Unif}[-1, 1]$, $H_1(x) = x$ has squared $L^2$ norm $\frac{1}{3} \ne 1$.
    - `Papers.arxiv_2103_03316.integral_unitVarUniform_hermiteTwo_sq_ne_one` and
      `Papers.arxiv_2103_03316.exists_zeroMean_unitVar_uniform_law` verify that even under the
      zero-mean unit-variance uniform law $\mathrm{Unif}[-\sqrt{3}, \sqrt{3}]$ (satisfying
      $\mathbb{E}[\xi] = 0$ and $\mathbb{E}[\xi^2] = 1$), the normalized degree-2 Hermite polynomial
      $(x^2 - 1)/\sqrt{2}$ has squared $L^2$ norm $\frac{2}{5} \ne 1$.
    - `Papers.arxiv_2103_03316.not_orthonormal_hermite_uniform`,
      `Papers.arxiv_2103_03316.not_orthonormal_hermite_uniform_measure`, and
      `Papers.arxiv_2103_03316.not_orthonormal_mvHermite_uniform_pi` show that no non-degenerate
      product uniform measure makes the multivariate probabilists' Hermite basis orthonormal.
    - `Papers.arxiv_2103_03316.not_gaussian_bounded` and
      `Papers.arxiv_2103_03316.not_gaussian_truncatedKL_uniform` verify that finite KL linear
      combinations of bounded uniform coordinates cannot realize any non-degenerate Gaussian
      marginal law.
  - **Formalized resolution**:
    - Exact Hermite polynomial chaos orthonormality (`inner_gaussianVectorHermite_eq_delta`,
      `integral_gaussianVectorHermite_mul_eq_delta`), Parseval identity (`norm_sq_truncatedPC`),
      Gaussianity of the truncated KL expansion (`isGaussianProcess_truncatedKL`), log-normal
      marginal and covariance formulas (`hasLaw_lognormalTruncatedKL`,
      `covariance_lognormalField_of_isGaussianProcess`), and Gaussian subspace invariance under basis
      adaptation (`HilbertKLBasis.hasLaw_reducedAdapt_pi_gaussianReal`,
      `HilbertKLBasis.orthonormal_reducedAdapt_hermite`) are proved for the product standard
      Gaussian law $\bigotimes_{i} \mathcal{N}(0, 1)$, matching $g(x, \omega)$ being Gaussian and
      Eq. (8). Second-moment formulas (`integral_truncatedKL`, `cov_truncatedKL`,
      `var_truncatedKL`, `HilbertKLBasis.adaptedVar_orthonormal_L2`) are proved in full generality
      for arbitrary zero-mean $L^2$-orthonormal input variables.
- **Section 4.1 (`main.tex` lines 206–242, Eqs. (17)–(21), especially line 236) — Scalar vs.
  time-varying vs. time-stepped interface weights**:
  - Line 236 presents the $0$/$1$ subdomain superposition ansatz $u_s = v_0 + \alpha_L \phi_L +
    \alpha_R \phi_R$ using scalar interface weights $\alpha_k \in \mathbb{R}$. For continuous-time
    parabolic diffusion (`IsLinearDiffusionSol`) with zero initial data on `(1, 0)` and `(0, 1)`
    Dirichlet basis functions (`φL t xL = 1`, `φL 0 = 0`), any spatial solution must be continuous
    at `(0, xL)`, forcing `0 ∉ I` (`not_mem_zero_of_zeroInit_sol`). Accordingly,
    `linearDiffusion_superposition_zeroInit` and `linearDiffusion_dd_global_gluing` take the
    non-vacuity guard `(0 : ℝ) ∉ I` (while `linearDiffusion_dd_global_gluing_withInit` drops this
    guard when `φLInit, φRInit` satisfy the `(1, 0)`/`(0, 1)` boundary values at $t = 0$).
  - For genuine transient continuous-time problems on arbitrary time intervals $I$ including $t = 0$,
    `Section TransientInterfaceDD` formalizes time-varying interface traces `α : Fin m → ℝ → ℝ`
    and one-sided fluxes `linearDiffusionFluxWithin` (`IsLinearDiffusionInterfaceMatched`,
    `IsLinearDiffusionSol.toIsLinearDiffusionInterfaceMatched`, and
    `IsLinearDiffusionInterfaceMatched.glue_global_properties`).
  - Complementarily, `Section SemiDiscreteStepDD` formalizes a single implicit time-step /
    Helmholtz BVP `c * u - ∂_x(a ∂_x u) = rhs` (`IsLinearDiffusionStepSol`), where scalar $0$/$1$
    superposition (`linearDiffusionStep_superposition`), tridiagonal flux matching
    (`linearDiffusionStep_fluxContinuity_iff`), and global gluing
    (`linearDiffusionStep_dd_global_gluing`) hold unconditionally at each time step with
    step-dependent scalar weights $\alpha_k$. Both regimes are instantiated in
    `exists_transient_linearDiffusion_dd_witness`.
- **Section 5.1 (`main.tex` lines 277, 296–297, Eqs. (26)–(27)) — Log-field covariance kernel and
  four-subdomain partition geometry**:
  - Line 296 specifies $a_0 = 0.5$, $\sigma_a = 0.25$, and exponential correlation kernel with
    correlation length $0.2$ alongside the log-normal diffusivity relation $a(x, \omega) =
    \exp(g(x, \omega))$. Consistent with Section 2 and Section 5.2, `linearBenchmarkExpCorr`
    applies the exponential covariance kernel ($\ell = 0.2$) to the underlying Gaussian log-field
    $g$ with variance $\sigma_g^2 = \log(5/4)$, `exists_linearBenchmark_lognormal_process` constructs
    the joint Gaussian/log-normal process achieving $a_0 = 0.5$ and $\sigma_a = 0.25$, and
    `linearBenchmark_lognormal_cov` establishes the induced two-point diffusivity covariance
    $\operatorname{Cov}[a(x_1), a(x_2)] = 0.25\,(\exp(C_g(x_1, x_2)) - 1)$.
  - For the spatial domain $x \in (0, 1)$ (`main.tex` line 277), `linearBenchmarkFourSubdomains`
    partitions $(0, 1]$ into half-open cells `(s/4, (s+1)/4]` while
    `linearBenchmarkFourSubdomainsOpen` partitions the exact open domain `(0, 1)` into `(0, 1/4]`,
    `(1/4, 1/2]`, `(1/2, 3/4]`, `(3/4, 1)` with exact union, pairwise disjointness, and identical
    restricted Lebesgue measure (`volume_restrict_linearBenchmarkFourSubdomainsOpen_eq`).

## Module Map

| Paper section | Lean module | Contents |
| :--- | :--- | :--- |
| Section 2.1 | `Papers/arxiv_2103_03316/UniformHermiteCounterexample.lean` | Uniform-measure Hermite orthonormality and bounded-KL Gaussianity counterexamples |
| Section 2 | `Papers/arxiv_2103_03316/StochasticExpansions.lean` | SPDE operator/boundary predicates, log-normal random fields and covariances, truncated KL moments/Gaussianity, and multivariate Hermite PC expansions |
| Section 3 | `Papers/arxiv_2103_03316/BasisAdaptationDefs.lean` | Core definitions and `@[simp]`/`_def` API for linear PC surrogates, domain decomposition, subdomain covariance, and `HilbertKLBasis` |
| Section 3 | `Papers/arxiv_2103_03316/BasisAdaptation.lean` | Subdomain Gram matrix PSD, unconditional `HilbertKLBasis` existence, exact adaptation matrix derivation, $L^2(P)$ orthonormality, and KL reconstruction |
| Section 3 | `Papers/arxiv_2103_03316/BasisAdaptationGaussian.lean` | Pushforward invariance of product standard Gaussian law, reduced-dimension Hermite chaos orthonormality, truncation residual energy, and time-varying vs. fixed basis separation |
| Section 4.1 | `Papers/arxiv_2103_03316/LinearDiffusionDD.lean` | 1D linear diffusion PDE, $0$/$1$ interface superposition (`0 ∉ I` guard & nonzero-init variant), transient time-varying DD (`IsLinearDiffusionInterfaceMatched`), semi-discrete time-stepped DD (`IsLinearDiffusionStepSol`), tridiagonal (`Matrix.IsTridiagonal`) interface linear system, and global subdomain gluing |
| Section 5.1 | `Papers/arxiv_2103_03316/LinearDiffusionBenchmark.lean` | Dynamic $L^2$ and spatial Dirichlet energy dissipation, §5.1 benchmark data, Figure 1 four-subdomain partitions of $(0, 1]$ and $(0, 1)$, log-normal diffusivity process and covariance, and steady state |
| Section 4.2 | `Papers/arxiv_2103_03316/RichardsEquation.lean` | 1D Richards equation, van Genuchten water retention and hydraulic conductivity bounds/monotonicity, hydrostatic solution, and nonlinearity counterexamples |
| Section 4.2 & 5.2 | `Papers/arxiv_2103_03316/RichardsBenchmark.lean` | Iterative Richards DD interface matching (`IsRichardsInterfaceMatched`), piecewise gluing (`glueRichardsSubdomains`), and §5.2 exponential-covariance log-normal process |
| Section 5 | `Papers/arxiv_2103_03316/SparseGridCost.lean` | Smolyak sparse-grid collocation cardinality recurrences, canonical `SparseGrid.smolyakPointCount` bridge, and verification of $21$, $781$, $3124$, and $8761$ simulation counts |
| Sections 2–5 synthesis | `Papers/arxiv_2103_03316/SynthesisWitness.lean` | Concrete $L^2(D_s, \mu)$ Fredholm eigenvalue and linear-PC bridges plus joint Gaussian, transient and steady-state 4-subdomain DD, and §5 benchmark witnesses |
