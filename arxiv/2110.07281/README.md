# Screen & Relax: Accelerating the Resolution of Elastic-Net by Safe Identification of the Solution Support (`arXiv:2110.07281v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Théo Guyard, Cédric Herzet, and Clément Elvira, *"Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the solution support"* (`arXiv:2110.07281v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source of Théo Guyard, Cédric Herzet, and Clément Elvira, *"Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the solution support"* (`arXiv:2110.07281v2`, `paper-elasticnet.tex`), together with the corresponding repairs and machine-checked counterexamples in [`Papers/arxiv_2110_07281/Errata.lean`](Papers/arxiv_2110_07281/Errata.lean).

### 1. Sign Discrepancy in the Relaxing Offset Vector `b` (Section 4, Eq. (17b))

- **Compiled source statement**: In Section 4, Eq. (17b) (`sections/relaxing.tex`, line 54), the affine relation $x_J = B x_{\overline{J}} + b$ minimizing $P(x)$ with respect to $x_J \in \mathbb{R}^{n - n_r}$ is stated with
  $$b \triangleq -(A_J^T A_J + \varepsilon I)^{-1}(A_J^T y - \lambda_J).$$
- **Mathematical analysis**: Differentiating $P(x) = \frac{1}{2}\|y - A_J x_J - A_{\overline{J}} x_{\overline{J}}\|_2^2 + \lambda_J^T x_J + \lambda_{\overline{J}}^T x_{\overline{J}} + \frac{\varepsilon}{2}(\|x_J\|_2^2 + \|x_{\overline{J}}\|_2^2)$ with respect to $x_J$ yields the stationarity equation
  $$(A_J^T A_J + \varepsilon I) x_J + A_J^T A_{\overline{J}} x_{\overline{J}} = A_J^T y - \lambda_J,$$
  so $x_J = B x_{\overline{J}} + b$ holds with $B = -(A_J^T A_J + \varepsilon I)^{-1} A_J^T A_{\overline{J}}$ and the **positive** sign
  $$b = +(A_J^T A_J + \varepsilon I)^{-1}(A_J^T y - \lambda_J).$$
  This also matches Eq. (6) (Section 2, `sections/target_problem.tex`, lines 49–57) when $J = \mathcal{J}^\star$ and $x_{\overline{J}} = \mathbf{0}$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2110_07281.erratum_relaxVec_sign_counterexample`](Papers/arxiv_2110_07281/Errata.lean) exhibits the 1-dimensional unit-atom instance $A = [1]$, $y = [2]$, $\lambda = [1]$, $\varepsilon = 1$, $J = \{0\}$, where $x^\star = [1/2] > 0$, the repaired offset `relaxVec A y lam eps J` equals $[1/2] = x^\star_J$, and the negated expression $-[1/2] = [-1/2]$ differs from $x^\star_J$ while increasing $P(x)$ from $7/4$ to $11/4$.
  - Repair: `Papers.arxiv_2110_07281.relaxVec` in [`Papers/arxiv_2110_07281/SafeRelaxing.lean`](Papers/arxiv_2110_07281/SafeRelaxing.lean) defines $b = (A_J^T A_J + \varepsilon I)^{-1}(A_J^T y - \lambda_J)$, and `Papers.arxiv_2110_07281.primalObj_blockLift_eq`, `inner_min_relax`, `relaxReduced_minimizer_eq`, and `primalMinimizer_relax_coupling` prove the resulting decomposition and optimality identities.

### 2. Strict Complementary Slackness for Finite-Time Support Identification (Section 6)

- **Compiled source statement**: In Section 6 (`sections/results.tex`, lines 41–43), the text states without qualification that perfect identification of all zero and non-zero components of $x^\star$ always occurs after a finite number of iterations when safe spheres satisfy $c^{(t)} \to u^\star$ and $r^{(t)} \to 0$ as $t \to \infty$.
- **Mathematical analysis**: For active coordinates $\ell \in \mathcal{J}^\star$ ($x^\star(\ell) > 0$), KKT optimality gives $\langle a_\ell, u^\star \rangle > \lambda_\ell$, so the strict margin $\langle a_\ell, u^\star \rangle - \lambda_\ell > 0$ guarantees $\langle a_\ell, c^{(t)} \rangle - r^{(t)} > \lambda_\ell$ for all sufficiently large $t$. For an inactive coordinate $\ell \notin \mathcal{J}^\star$ ($x^\star(\ell) = 0$), KKT optimality gives $\langle a_\ell, u^\star \rangle \leq \lambda_\ell$. On the boundary $\langle a_\ell, u^\star \rangle = \lambda_\ell$, the screening inequality $\langle a_\ell, c^{(t)} \rangle + r^{(t)} \leq \lambda_\ell$ reduces at $c^{(t)} = u^\star$ to $r^{(t)} \leq 0$, which fails whenever $r^{(t)} > 0$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2110_07281.erratum_boundary_screening_counterexample`](Papers/arxiv_2110_07281/Errata.lean) exhibits the 1-dimensional unit-atom instance $A = [1]$, $y = [1]$, $\lambda = [1]$, $\varepsilon = 1$, where $x^\star = [0]$, $u^\star = [1]$, and $\langle a_0, u^\star \rangle = \lambda_0 = 1$. With $c^{(t)} = u^\star$ and $r^{(t)} = 1/(t + 1) > 0$, we have $c^{(t)} \to u^\star$, $r^{(t)} \to 0$, and $u^\star \in \mathcal{S}(c^{(t)}, r^{(t)})$ for all $t \in \mathbb{N}$, yet both `screenedSet` and `relaxedSet` remain empty for every $t$.
  - Repair: `Papers.arxiv_2110_07281.eventually_exact_support_identification` in [`Papers/arxiv_2110_07281/AlgorithmAndGap.lean`](Papers/arxiv_2110_07281/AlgorithmAndGap.lean) assumes strict complementary slackness $\langle a_\ell, u^\star \rangle \neq \lambda_\ell$ for all $\ell$ (alongside unit-norm atoms, $c^{(t)} \to u^\star$, and $r^{(t)} \to 0$) and proves finite-time exact identification $J_t = \mathcal{J}^\star$, $I_t = \overline{\mathcal{J}^\star}$, and $I_t \cup J_t = \mathrm{univ}$.

### 3. Notation Order in Algorithm 1 Initialization (Algorithm 1, line 9)

- In Algorithm 1 (`sections/ts.tex`, line 9), the initialization line prints $(A_r, \lambda_r, y_r, M) \leftarrow (A, y, \lambda, I)$, transposing $y$ and $\lambda$ on the right-hand side relative to the left-hand side. In [`Papers/arxiv_2110_07281/AlgorithmAndGap.lean`](Papers/arxiv_2110_07281/AlgorithmAndGap.lean), `reducedLam_empty` and `reducedObs_empty` verify the intended initial identities $\lambda_r = \lambda$ and $y_r = y$ at $(I, J) = (\emptyset, \emptyset)$.

## Source & Attribution

- **Title**: *Screen & Relax: Accelerating the resolution of Elastic-net by safe identification of the solution support*
- **Author(s)**: Théo Guyard, Cédric Herzet, Clément Elvira
- **Copyright**: Copyright © 2021 Théo Guyard, Cédric Herzet, Clément Elvira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07281 (`arXiv:2110.07281v2`); arXiv math.OC (2021; v2 updated 2022-02-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all analytical formulations, equivalences, tests, and algorithm invariants in `paper-elasticnet.tex`:
  - Standard unconstrained Elastic-Net reduction to non-negative Elastic-Net (Eqs. (1) and (2-$\mathcal{P}$)), dual problem (Eq. (3-$\mathcal{D}$)), exact duality gap identity, strong duality, KKT optimality equivalence (Eqs. (4)–(5)), unique primal/dual optimizers, and closed-form active-support solution (Eq. (6)).
  - Symmetric positive-definite matrix-weighted quadratic norms `‖x‖_M² = xᵀ M x` and unique solvability of weighted reduced Elastic-Net subproblems (Eqs. (18a) and (22a)).
  - Safe screening (Section 3): constrained primal equivalence (Eq. (8)), dimension-reduced subproblem (Eqs. (9a)–(9b)), ideal primal-dual test (Eq. (10)), safe Euclidean spheres (Eq. (11)), and the safe sphere screening rule (Eq. (12)).
  - Safe relaxing (Section 4): partially unconstrained primal equivalence (Eq. (14)), exact bilevel quadratic decomposition (Eqs. (15)–(17b)), reduced weighted subproblem and affine coupling (Eqs. (18a)–(19d)), ideal relaxing test (Eq. (20)), and the safe sphere relaxing rule (Eq. (21)).
  - Combined Screen & Relax (Section 5): disjointness of safe screening and relaxing sets, combined primal equivalence, reduced weighted subproblem on `(I ∪ J)ᶜ` (Eqs. (22a)–(22c)), linear-algebraic collapse when `I ∪ J = univ`, and a concrete 3-dimensional witness with nonempty `I`, `J`, and `(I ∪ J)ᶜ`.
  - Algorithm 1 invariants and GAP safe spheres (Algorithm 1, Section 6): monotone support growth, safety invariance, `λ ≥ λ_max` vanishing threshold, strong concavity of the dual objective and GAP safe sphere inclusion (`u⋆ ∈ S(u, √(2 gap(x, u)))`), and finite-time exact support identification under strict complementary slackness.
- **Non-theorem boundary**: Empirical runtime and Dolan–Moré performance-profile benchmarks (Section 6, Figure 1) on synthetic random dictionaries are numerical experiments rather than mathematical theorems and are outside the scope of this formalization.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2110_07281.lean`](Papers/arxiv_2110_07281/) | Root umbrella module exporting the entire formalization |
| [`Papers/arxiv_2110_07281/Problem.lean`](Papers/arxiv_2110_07281/Problem.lean) | Primal/dual formulations, unconstrained Elastic-Net reduction, KKT optimality, strong duality, and active-support closed form |
| [`Papers/arxiv_2110_07281/WeightedProblem.lean`](Papers/arxiv_2110_07281/WeightedProblem.lean) | Matrix-weighted quadratic norm `‖x‖_M²`, coercivity, and unique minimizer of weighted reduced subproblems |
| [`Papers/arxiv_2110_07281/SafeScreening.lean`](Papers/arxiv_2110_07281/SafeScreening.lean) | Safe screening subsets, reduced screening subproblem, ideal screening test, and safe sphere screening rule |
| [`Papers/arxiv_2110_07281/SafeRelaxing.lean`](Papers/arxiv_2110_07281/SafeRelaxing.lean) | Safe relaxing subsets, bilevel decomposition, reduced weighted subproblem, ideal relaxing test, and safe sphere relaxing rule |
| [`Papers/arxiv_2110_07281/ScreenAndRelax.lean`](Papers/arxiv_2110_07281/ScreenAndRelax.lean) | Combined Screen & Relax reduction on `(I ∪ J)ᶜ`, exact-support linear-algebraic collapse, and 3D non-vacuity witness |
| [`Papers/arxiv_2110_07281/AlgorithmAndGap.lean`](Papers/arxiv_2110_07281/AlgorithmAndGap.lean) | Algorithm 1 safety/monotonicity invariants, `λ ≥ λ_max` threshold, GAP safe spheres, and finite-time identification |
| [`Papers/arxiv_2110_07281/Errata.lean`](Papers/arxiv_2110_07281/Errata.lean) | Machine-checked counterexamples for the statement discrepancies documented in `## Formalization Notes` |
