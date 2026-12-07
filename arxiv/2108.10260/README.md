# Proportional-Integral Projected Gradient Method for Conic Optimization (`arXiv:2108.10260v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Proportional-Integral Projected Gradient Method for Conic Optimization*
by Yue Yu, Purnanand Elango, Ufuk Topcu, and Behçet Açıkmeşe (`arXiv:2108.10260v2`).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in the compiled source of
Yue Yu, Purnanand Elango, Ufuk Topcu, and Behçet Açıkmeşe, *Proportional-Integral Projected Gradient
Method for Conic Optimization* (`arXiv:2108.10260v2`), together with their compiling counterexamples
in `Papers/arxiv_2108_10260/Errata.lean` and the amended theorems proved in
`Papers/arxiv_2108_10260/Convergence.lean` and `Papers/arxiv_2108_10260/OptimalControl.lean`.

### 1. Ergodic Primal-Dual Gap Weights in Theorem 2 (`method/method.tex:131–149`, `appendix/thm2.tex:29–43`)

- **Compiled statement**: In `Theorem \ref{thm: strongly convex}` (`method/method.tex:137, 144–145`
  and `appendix/thm2.tex:39`), under `Assumption \ref{asp: opt}` with `0 < μ ≤ λ`, `‖H‖_2^2 < σ`,
  `α_j = 2 / ((j + 2) μ + 2 λ)`, and `β_j = (j + 2) μ / (2 σ)` (`j = 1, ..., k` in `1`-based
  indexing), the ergodic primal-dual averages `(z̄^k, w̄^k)` are defined with weights `(j + 2)` and
  normalization `2 / (k (k + 5))`, and it is stated that for all `z ∈ D` and `w ∈ K°`,
  `L(z̄^k, w) - L(z, w̄^k) ≤ 4 λ V^1(z, w) / (μ k (k + 5))`.
- **Source of discrepancy**: In the telescoping proof (`appendix/thm2.tex:19–35`), multiplying step
  `j` by `j + 2 κ` (where `κ = λ / μ ≥ 1` in `1`-based indexing) yields the weighted sum
  `∑_{j=1}^k (j + 2 κ) (L(z^{j+1}, w) - L(z, w^{j+1})) ≤ 2 κ V^1(z, w)`.
  At the saddle point `(z, w) = (z⋆, w⋆)`, every term `L(z^{j+1}, w⋆) - L(z⋆, w^{j+1})` is
  nonnegative, so `j + 2 ≤ j + 2 κ` gives the stated `(j + 2)`-weighted inequality at `(z⋆, w⋆)`.
  At arbitrary `(z, w) ∈ D × K°`, however, individual terms `L(z^{j+1}, w) - L(z, w^{j+1})` can
  take negative values, so replacing `j + 2 κ` with `j + 2` when `κ > 1` does not preserve the
  upper bound.
- **Compiling counterexamples**:
  - `Papers.arxiv_2108_10260.erratum_stronglyConvex_gap_nonnegOrthant` (`Errata.lean`): on
    `EuclideanSpace ℝ (Fin 1)` with `K = ℝ_+`, `D = ℝ`, `f(z) = (1/2) z^2 + 20 z`, `H = I_1`,
    `g = -1`, `μ = 1`, `λ = 70`, `σ = 2 > ‖H‖_2^2 = 1`, and `(z^1, v^1) = (0, 0) ∈ D × K°`, all
    standing assumptions hold (`z⋆ = -1`, `w⋆ = -19`), yet at `k = 25` and `(z, w) = (0, 0) ∈ D × K°`
    we have `V^1(0, 0) = 0` while `L(z̄^{25}, 0) - L(0, w̄^{25}) > 0`.
  - `Papers.arxiv_2108_10260.erratum_stronglyConvex_gap_bot` (`Errata.lean`): analogous equality-
    constrained (`K = {0}`) counterexample with `f(z) = (1/2) z^2 + 10 z`, `μ = 1`, `λ = 50`,
    `σ = 2`, and `k = 23`.
- **Formalized resolution**:
  - `Papers.arxiv_2108_10260.ConicProblem.pipg_stronglyConvex_rate` (`Convergence.lean`) defines
    the ergodic primal-dual averages with the proof's telescoping weights `(j + 2 κ)` (sum
    `k (k + 1 + 4 κ) / 2`) and proves both the unchanged `O(1/k^3)` constraint-violation bound on
    `z̃^k` and the `O(1/k^2)` gap bound
    `L(ẑ^k, w) - L(z, ŵ^k) ≤ 4 λ V^1(z, w) / (k ((k + 1) μ + 4 λ))` for all `z ∈ D` and `w ∈ K°`
    (which reduces identically to `(j + 2)` weights and `4 λ V^1(z, w) / (μ k (k + 5))` when
    `κ = 1`).
  - `Papers.arxiv_2108_10260.ConicProblem.pipg_stronglyConvex_saddlePoint_gap` (`Convergence.lean`)
    additionally proves the verbatim `(j + 2)`-weighted bound `4 λ V^1(z⋆, w⋆) / (μ k (k + 5))` at
    the saddle point `(z⋆, w⋆)`.

### 2. Linear Cost Vector in the MPC-to-Conic Reduction (`appendix/matrix.tex:11, 16–18` vs `experiment/experiment.tex:33`)

- **Compiled statement**: Section 4.1 (`\eqref{mpc: cost}`, `experiment/experiment.tex:33`) defines
  the optimal control objective
  `(1/2) ∑_{t=0}^{τ-1} (‖x_{t+1} - x̂_{t+1}‖_Q^2 + ‖u_t - û_t‖_R^2)`.
  In `Appendix \ref{app: matrices}` (`appendix/matrix.tex:11, 16–18`), the condensed objective is
  written as `f(z) = (1/2) zᵀ P z + ⟨p, z⟩` with `P = blkdiag(I_τ ⊗ Q, I_τ ⊗ R)` and
  `p = [x̂_1ᵀ ... x̂_τᵀ û_1ᵀ ... û_τᵀ]ᵀ`.
- **Source of discrepancy**: Expanding `(1/2) ‖z - ẑ‖_P^2` where
  `ẑ = [x̂_1ᵀ ... x̂_τᵀ û_0ᵀ ... û_{τ-1}ᵀ]ᵀ` gives `(1/2) zᵀ P z - ⟨P ẑ, z⟩ + (1/2) ẑᵀ P ẑ`.
  Writing `p = [x̂_1ᵀ ... x̂_τᵀ û_1ᵀ ... û_τᵀ]ᵀ` omits the `-P` weighting factor (in addition to
  shifting input reference subscripts from `0, ..., τ - 1` to `1, ..., τ` and omitting the constant
  `(1/2) ẑᵀ P ẑ`), changing both the objective values and the constrained minimizer when `ẑ ≠ 0`
  even for constant reference trajectories (`û_t ≡ û`).
- **Compiling counterexample**:
  `Papers.arxiv_2108_10260.erratum_appendix_mpc_quadratic_mismatch` (`Errata.lean`) constructs an
  explicit `MPCProblem` (`τ = 1`, `n_x = n_u = p_x = p_u = 1`, `Q = 2 I_1 ≻ 0`, `R = 3 I_1 ≻ 0`,
  `x_0 = 0`, `x_1 = u_0`, and constant reference `x̂_1 = 1`, `û_t ≡ 1`) and shows that
  `(x_1, u_0) = (1, 1)` is optimal for `M` with tracking cost `0`, whereas the unadjusted
  `ConicProblem` with `p_raw = M.refStackedVec = [1, 1]` evaluates to `9/2` at `(1, 1)` and attains
  its global constrained minimum at `(-2/5, -2/5)` with value `-2/5`.
- **Formalized resolution**:
  `Papers.arxiv_2108_10260.MPCProblem.toConicProblem` (`OptimalControl.lean`) defines
  `p = -P ẑ` with `0`-based `û_0, ..., û_{τ-1}` and includes the constant `(1/2) ⟨ẑ, P ẑ⟩`, proving
  exact objective equality (`MPCProblem.toConicProblem_obj_eq_mpcObj`) and exact optimality
  equivalence (`MPCProblem.isOptimal_toConicProblem_iff`).

## Source & Attribution

- **Title**: *Proportional-Integral Projected Gradient Method for Conic Optimization*
- **Author(s)**: Yue Yu, Purnanand Elango, Ufuk Topcu, Behçet Açıkmeşe
- **Copyright**: Copyright © 2021 Yue Yu, Purnanand Elango, Ufuk Topcu, Behçet Açıkmeşe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10260 (`arXiv:2108.10260v2`, submitted 2021-08-23); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2108_10260` and depend exclusively on
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no conditional conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 2 & Appendices A–C (`Preliminaries.lean`)**: Bregman divergence, `μ`-strong convexity,
    `λ`-smoothness, three-point identity (`\eqref{eqn: 3pt}`), law-of-cosines identity
    (`\eqref{eqn: los}`), weighted Jensen inequality (`Lemma \ref{lem: Jensen}`), variational
    optimality (`Lemma \ref{lem: set optimal}`), conic optimization problem `\eqref{opt: conic}`
    and slack reformulation `\eqref{opt: slack}`, polar-cone Moreau decomposition and convexity of
    squared cone distance `d_K(y) = (1/2) ‖π_{K°}[y]‖²`, Lagrangian saddle points, and KKT
    primal-dual gap sufficiency (`Proposition \ref{prop: kkt}`).
  - **Section 3.1 (`Algorithms.lean`)**: PIPG (`Algorithm \ref{alg: PIPG}`), proportional-integral
    feedback identities when `K = {0}` (`\eqref{alg: pro-integ}`, `\eqref{alg: integral}`) and
    projected gradient specialization when `H = 0`, constant-step and varying-step PDHG
    (`Algorithm \ref{alg: PDHGc}`, `Algorithm \ref{alg: PDHGv}`), slack-variable PIPGeq
    (`Algorithm \ref{alg: PIPGeq}`), ADMM (`Algorithm \ref{alg: ADMM}`), and the exact trajectory
    bijection between constant-step PIPG and PDHGc.
  - **Section 3.2 & Appendices B–D (`Convergence.lean`)**: key one-step PIPG inequality
    (`Lemma \ref{lem: iteration}`), convex `O(1/k)` primal-dual gap and `O(1/k)` constraint
    violation (`Theorem \ref{thm: convex}`), PDHGc `O(1/k)` corollary, strongly convex `O(1/k^3)`
    constraint violation and `(j + 2 κ)`-weighted `O(1/k^2)` arbitrary-`(z, w)` primal-dual gap
    (`Theorem \ref{thm: strongly convex}`), verbatim `(j + 2)`-weighted `O(1/k^2)` saddle-point gap,
    and concrete non-degenerate assumption witnesses.
  - **Section 4.1, Section 4.2.1 & Appendix E (`OptimalControl.lean`)**: bidirectional affine
    zero-order hold continuous-to-discrete equivalence (`\eqref{sys: CT ATI}`, `\eqref{sys: DT ATI}`,
    `\eqref{eqn: ZOH}`), finite-horizon constrained `MPCProblem` (`\eqref{opt: mpc}`), condensed
    conic reduction (`Appendix \ref{app: matrices}`), exact feasibility and optimality equivalences,
    eigenvalue bounds `0 < μ ≤ λ` when `Q, R ≻ 0`, PIPG convergence specialized to MPC, and
    product-set Euclidean projection splitting (`experiment/experiment.tex:176–186`).
  - **Sections 4.1.1–4.1.2 & Appendix F (`ControlExamples.lean`)**: `N`-mass spring chain dynamics,
    box state/input sets, and the `N = 4, τ = 30` `oscillatingMassesMPC` instance; 3DoF quadrotor
    dynamics, thrust second-order-cone/ball set, state set, cylindrical obstacle halfspace
    inner-approximation soundness (`\eqref{eqn: halfspace}` implies `\eqref{eqn: nonconvex 2}`),
    the `Appendix \ref{app: param}` proof that `r̂_t ≠ o^i` and at most one obstacle is active so
    `r̃_t` is uniquely well-defined and outside all open obstacle disks, and the `τ = 30`
    `quadrotorMPC` instance.
  - **Statement discrepancies (`Errata.lean` & `## Formalization Notes`)**: two statement discrepancies in
    `arXiv:2108.10260v2` (`Theorem \ref{thm: strongly convex}` ergodic gap weights away from the
    saddle point when `κ > 1`, and `Appendix \ref{app: matrices}` linear cost vector `p`) are
    documented in `## Formalization Notes` with compiling counterexamples on `ConicProblem` and `MPCProblem`
    carriers alongside their amended statements.
- **Empirical benchmark boundary**: Monte Carlo solver runtime and empirical residual plots over
  100 random Gaussian initializations against commercial Mosek in Section 4.2.2 (`subsec: numerics`)
  are numerical experiments rather than mathematical theorems and are outside theorem scope.

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2108_10260.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2108_10260/Preliminaries.lean` | Bregman divergence, cone distance, Lagrangian, and KKT sufficiency |
| `Papers/arxiv_2108_10260/Algorithms.lean` | PIPG, PDHGc, PDHGv, PIPGeq, ADMM, and PID / PDHGc equivalences |
| `Papers/arxiv_2108_10260/Convergence.lean` | One-step PIPG contraction, convex `O(1/k)` and strongly convex `O(1/k^2)–O(1/k^3)` rates |
| `Papers/arxiv_2108_10260/OptimalControl.lean` | Affine ZOH discretization, `MPCProblem` conic reduction, and product projection splitting |
| `Papers/arxiv_2108_10260/ControlExamples.lean` | Oscillating masses, quadrotor path planning, obstacle halfspace soundness, and `r̃_t` uniqueness |
| `Papers/arxiv_2108_10260/Errata.lean` | Compiling counterexamples for the two discrepancies recorded in `## Formalization Notes` |
