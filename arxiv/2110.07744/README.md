# Constrained Covariance Steering Based Tube-MPPI (`arXiv:2110.07744v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, dynamics, chance-constraint reformulations,
and control algorithm from Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and
Evangelos A. Theodorou, *"Constrained Covariance Steering Based Tube-MPPI"* (`arXiv:2110.07744v2`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
*"Constrained Covariance Steering Based Tube-MPPI"* (`arXiv:2110.07744v2`), together with their
formal counterexamples and repairs in `Papers/arxiv_2110_07744/`.

1. **Supporting-hyperplane tangency boundary inclusion (Section V-B, `main-algorithm.tex`, line 71)**
   - **Original statement**: In Section V-B ("Half-space Generation", `main-algorithm.tex`, line 71),
     the supporting hyperplane $\mathcal{H}_{\ell,j} := \{p \in \mathbb{R}^2 \mid a_{\ell,j}^{\mathrm{T}} p - b_{\ell,j} = 0\}$
     is stated to satisfy
     $$a_{\ell,j}^{\mathrm{T}} p_\ell - b_{\ell,j} \ge 0 \implies p_\ell \notin \mathcal{O}_j,$$
     where Section II-B (`problem.tex`, line 45) defines the $j$-th spherical obstacle as the closed
     Euclidean ball $\mathcal{O}_j := \{p \in \mathbb{R}^n \mid \|p - s_j\|_2 \le r_j\}$.
   - **Why this fails on the boundary**: By construction (`main-algorithm.tex`, lines 77–89),
     $\mathcal{H}_{\ell,j}$ is tangent to $\mathcal{O}_j$ at the boundary projection point
     $z_{\ell,j} = s_j + r_j a_{\ell,j}$ (for $p_\ell \ne s_j$ and $r_j \ge 0$). At $p = z_{\ell,j}$,
     one has $a_{\ell,j}^{\mathrm{T}} p - b_{\ell,j} = 0 \ge 0$, yet $\|p - s_j\|_2 = r_j \le r_j$, so
     $p \in \mathcal{O}_j$.
   - **Formal counterexample**: `Papers.arxiv_2110_07744.exists_mem_safeClosedHalfSpace_and_mem_closedBall`
     in `Papers/arxiv_2110_07744/HalfSpaceAndChanceConstraint.lean` constructs an explicit planar
     instance ($s = (0, 0)$, $r = 1$, $p_{\mathrm{ref}} = (2, 0) \notin \mathcal{O}$, $p = (1, 0)$)
     satisfying $a^{\mathrm{T}} p - b \ge 0$ and $p \in \mathcal{O}$ simultaneously.
   - **Formalization**:
     - Replacing $\ge 0$ with strict inequality $a_{\ell,j}^{\mathrm{T}} p - b_{\ell,j} > 0$
       excludes the closed obstacle ball $\mathcal{O}_j$
       (`Papers.arxiv_2110_07744.notMem_closedBall_of_mem_safeOpenHalfSpace`).
     - Retaining the weak inequality $a_{\ell,j}^{\mathrm{T}} p - b_{\ell,j} \ge 0$ excludes the open
       obstacle ball $\{p \mid \|p - s_j\|_2 < r_j\}$
       (`Papers.arxiv_2110_07744.notMem_ball_of_mem_safeClosedHalfSpace`).
     - When $p_\ell$ has a multivariate Gaussian distribution with strictly positive directional
       variance $a_{\ell,j}^{\mathrm{T}} \Sigma_{p_\ell} a_{\ell,j} > 0$, the supporting hyperplane
       $\mathcal{H}_{\ell,j}$ has probability zero, so the chance-constraint bound
       $\mathbb{P}(p_\ell \notin \mathcal{O}_j) \ge \mathbb{P}(a_{\ell,j}^{\mathrm{T}} p_\ell - b_{\ell,j} \ge 0)$
       holds identically
       (`Papers.arxiv_2110_07744.measureReal_safeClosedHalfSpace_le_compl_closedBall_of_pos_var`).

2. **Matrix factor typo in Eq. (11c) (Section V-C, `main-algorithm.tex`, line 127)**
   - **Original statement**: Eq. (11c) (`main-algorithm.tex`, line 127)
     writes
     $$\bm{\zeta} = \begin{bmatrix} (\mathbf{G}_0 + \mathbf{G}_{\bm{u}} \bm{\mathcal{H}}) & (\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{w}} \bm{\mathcal{K}}) \end{bmatrix} \mathbf{R}.$$
   - **Correction**: Comparing with the closed-loop state covariance formula Eq. (8b)
     (`covariance-steering.tex`, line 53),
     $\mathrm{var}_{\bm{x}} = (\bm{\Gamma} + \mathbf{G}_{\bm{u}} \bm{\mathcal{H}}) \Sigma_0 (\bm{\Gamma} + \mathbf{G}_{\bm{u}} \bm{\mathcal{H}})^{\mathrm{T}} + (\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}}) \mathbf{W} (\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}})^{\mathrm{T}}$,
     the second block must be $(\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}})$ rather than
     $(\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{w}} \bm{\mathcal{K}})$ (which also ensures dimensional
     compatibility when state and input dimensions differ and yields $\bm{\zeta} \bm{\zeta}^{\mathrm{T}} = \mathrm{var}_{\bm{x}}$).
   - **Formalization**: `Papers.arxiv_2110_07744.ccsZetaMatrix` and
     `Papers.arxiv_2110_07744.ccsZetaMatrix_mul_transpose_eq_cov` in
     `Papers/arxiv_2110_07744/CCSAndAlgorithm.lean` use the corrected factor
     $(\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}})$.

## Source & Attribution

- **Title**: *Constrained Covariance Steering Based Tube-MPPI*
- **Author(s)**: Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, Evangelos A. Theodorou
- **Copyright**: Copyright © 2021 Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, Evangelos A. Theodorou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07744 (`arXiv:2110.07744v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All declarations in `Papers/arxiv_2110_07744/*.lean` live inside
`namespace Papers.arxiv_2110_07744` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Discrete-time stochastic and nominal linear dynamics, planar 4-state 2-input agent model and
    forward-Euler double-integrator specialization, finite-horizon MPPI trajectory objective, and
    spherical obstacle safe trajectory feasibility (Section II).
  - MPPI importance-weighted control update law, baseline-shifted Boltzmann weights, convex-hull
    and translation-invariance properties, and time-shift warm-start operator (Section III).
  - Concatenated state transition matrices, affine disturbance-feedback policy parametrization,
    closed-loop mean and covariance formulas, and joint multivariate Gaussian law pushforward
    (Section IV).
  - Geometric supporting-hyperplane half-space generation, exact deterministic second-order cone
    reformulation of multivariate Gaussian half-space chance constraints (Proposition 1), stochastic
    vs. deterministic CCS objective equivalence, disturbance covariance over-approximation safety
    guarantee, and Algorithm 1 (`CCSMPPI`) loop state, covariance propagation, and reset invariants
    (Section V).
  - Experimental hard-indicator obstacle cost, smooth and hard-indicator circular-track running
    costs, standard normal quantile bound at $P_{\mathrm{fail}} = 0.01$, and infinite-horizon
    cumulative failure asymptotics (Section VI).
- **Non-theorem experimental reporting**: Numerical simulation trajectories and empirical Monte
  Carlo summary statistics in Section VI (Figures 1–2 and Table I of `experiments.tex`) are
  simulation plots/tables rather than mathematical claims and are outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2110_07744/ProblemStatement.lean`: Discrete-time stochastic and nominal linear
  dynamics (Eq. (1)), planar double integrator, trajectory objective
  (Eq. (2)), spherical obstacles, and safe trajectory feasibility
  (Problem (3), Eqs. (3a)–(3b)).
- `Papers/arxiv_2110_07744/MPPIAndTrackCosts.lean`: MPPI importance-weighted control update law
  (Section III, Eq. (4)), shift warm start, and experimental obstacle and circular-track running costs
  (Eqs. (12a)–(12b)).
- `Papers/arxiv_2110_07744/HalfSpaceAndChanceConstraint.lean`: Supporting hyperplane generation
  (Eq. (9)), Proposition 1 Gaussian chance
  constraint equivalence and second-order cone reformulation, boundary counterexample, and
  infinite-horizon failure asymptotics.
- `Papers/arxiv_2110_07744/CovarianceSteering.lean`: State transition matrix expansion,
  concatenated system equations (Eq. (7a)), disturbance-feedback
  parametrization (Eq. (6), Eq. (7b)), closed-loop mean and
  covariance identities (Eqs. (8a)–(8d)), and Gaussian law pushforward.
- `Papers/arxiv_2110_07744/CCSAndAlgorithm.lean`: Equivalence of stochastic and deterministic CCS
  objectives (Eq. (10a) and Eq. (11a)), deterministic SOCP chance-constraint
  reformulation (Eq. (10d) and Eqs. (11b)–(11c)),
  disturbance covariance over-approximation safety guarantee (Section V-D), and Algorithm 1
  (`CCSMPPI`).
