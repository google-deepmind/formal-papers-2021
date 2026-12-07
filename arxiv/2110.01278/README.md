# An AO-ADMM Approach to Constraining PARAFAC2 on All Modes (`arXiv:2110.01278v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithmic update derivations of
`arXiv:2110.01278v3` in `namespace Papers.arxiv_2110_01278`.

## Formalization Notes

**Paper**: Marie Roald, Carla Schenker, Vince D. Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen,
and Evrim Acar, *"An AO-ADMM approach to constraining PARAFAC2 on all modes"*, `arXiv:2110.01278v3`
(SIAM J. Math. Data Sci. 4 (2022), 1191–1222, DOI: https://doi.org/10.1137/21M1450033).

### 1. Scalar factor `0.5` in the Table 2 graph Laplacian proximal formula

- **Source location**: `main.tex`, line 435, Table 2
  (``), row 2 ("Graph Laplacian regularization").
- **Statement comparison**: Under the paper's proximal operator definition (`main.tex:224`,
  ``),
  $$\mathrm{prox}_g(\mathbf{x}) = \operatorname*{arg\,min}_{\mathbf{y}} \left(g(\mathbf{y}) + \frac{1}{2}\|\mathbf{x} - \mathbf{y}\|_2^2\right),$$
  evaluating $g(\mathbf{y}) = \mathbf{y}^{\mathsf{T}}\mathbf{L}\mathbf{y}$ for a symmetric positive
  semidefinite graph Laplacian $\mathbf{L}$ yields the first-order optimality equation
  $$2\mathbf{L}\mathbf{y} + (\mathbf{y} - \mathbf{x}) = \mathbf{0} \iff (\mathbf{L} + 0.5\mathbf{I})\mathbf{y} = 0.5\mathbf{x},$$
  whose unique solution is $0.5(\mathbf{L} + 0.5\mathbf{I})^{-1}\mathbf{x} = (2\mathbf{L} + \mathbf{I})^{-1}\mathbf{x}$.
  Table 2 (`main.tex:435`) prints $(\mathbf{L} + 0.5\mathbf{I})^{-1}\mathbf{x}$, omitting the
  numerator scalar $0.5$.
- **Counterexample and amended statement**: In
  `Papers/arxiv_2110_01278/ProximalPenalties.lean`:
  - `Papers.arxiv_2110_01278.graphLaplacian_unscaled_formula_counterexample` constructs the
    connected 2-vertex unit-weight path graph (`W` symmetric, entrywise non-negative, and zero on
    the diagonal, so `L = graphLaplacianMatrix W` is positive semidefinite and non-zero) and input
    vector `x = (1, 1) ≠ 0`, verifying that the true unit-step proximal point is `(1, 1)` whereas
    `(L + 0.5 • 1)⁻¹ *ᵥ x = (2, 2)` does not minimize
    `y ↦ yᵀ L y + (1 / 2) ∑_i (y_i - x_i)²`.
  - `Papers.arxiv_2110_01278.graphLaplacianProx_isUniqueMin` and
    `Papers.arxiv_2110_01278.graphLaplacianProx_rho_one` prove unique global optimality of the
    amended formula `graphLaplacianProx L ρ x = (L + (ρ / 2) • 1)⁻¹ *ᵥ ((ρ / 2) • x)` for all
    `ρ > 0` and specialize to `0.5 • ((L + 0.5 • 1)⁻¹ *ᵥ x) = (2 • L + 1)⁻¹ *ᵥ x` at `ρ = 1`.

## Source & Attribution

- **Title**: *An AO-ADMM approach to constraining PARAFAC2 on all modes*
- **Author(s)**: Marie Roald, Carla Schenker, Vince D. Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar
- **Copyright**: Copyright © 2021 Marie Roald, Carla Schenker, Vince D. Calhoun, Tülay Adalı, Rasmus Bro, Jeremy E. Cohen, Evrim Acar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01278 (`arXiv:2110.01278v3`); DOI: https://doi.org/10.1137/21M1450033; SIAM J. Math. Data Sci. 4 (2022) 1191-1222
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**:
  - **PARAFAC2 model & constraint geometry (Sections 2–3)**: CP and ragged-slice PARAFAC2 models,
    closedness of the constant-cross-product set $\mathcal{P}$ (`Proposition 3.1`), equivalence and
    topological properness of the Kiers–Ten Berge–Bro column-orthonormal blueprint parametrization
    ($\mathbf{B}_k = \mathbf{P}_k \mathbf{\Delta}_{\mathbf{B}}$), existence of global Frobenius
    metric projections onto $\mathcal{P}$, left-Stiefel orbit symmetry and bilevel infimum/minimum
    reductions, exact rank-1 average-sphere projection, sign indeterminacy, noisy normal-equation
    slice estimation and column-wise signal-to-noise ratio ($\mathrm{cwSNR}$) error bounds,
    unregularized ALS Procrustes / CP reduction, and flexible-coupling penalty properties.
  - **AO-ADMM framework & closed-form updates (Sections 4.1–4.5)**: Scaled ADMM augmented
    Lagrangian completing-the-square identities and Moreau–Yosida / proximal operator reductions,
    block-coordinate equivalences for the regularized PARAFAC2 objective, three-way consensus
    splitting and unique global optimality of the closed-form $\mathbf{B}_k$ normal-equation update,
    orthogonal Procrustes SVD optimality and weighted-centroid monotonic descent for projecting onto
    $\mathcal{P}$, coupled-matrix-factorization (CMF) and ridge-augmented updates for $\mathbf{A}$,
    vectorized Khatri–Rao / Hadamard normal equations and unique closed-form updates for
    $\mathbf{D}_k$, and trace-Hessian penalty parameter heuristics.
  - **Proximable penalties & homogeneous regularization scaling (Sections 4.7 & 5)**: Non-negative
    orthant thresholding, discrete total variation seminorm, graph Laplacian quadratic penalty and
    repaired proximal operator (see `## Formalization Notes`), discrete unimodal and non-negative unimodal
    constraint sets (peak characterization, resolvent non-emptiness, non-convexity, and explicit
    proximal non-uniqueness), PARAFAC2 scale indeterminacy, linear change-of-variables equivalence
    of scaled homogeneous regularization problems (`Theorem 4.1`), constrained PARAFAC2
    ridge-scaling equivalence, ragged two-component intended-domain witness, and structural
    invariances and bounds for relative SSE, factor match score ($\mathrm{FMS}$), and triple cosine.
- **Empirical boundary**: Numerical simulation trajectories, real chemometric / neuroimaging
  dataset experiments, and wall-clock timing comparisons in Section 5 are empirical evaluations
  outside formal theorem scope; all mathematical metrics and invariances defined in Section 5 are
  formalized.

## Module Overview

| File | Summary |
|:--- |:--- |
| `Papers/arxiv_2110_01278.lean` | Root umbrella re-exporting all modules in `namespace Papers.arxiv_2110_01278`. |
| `Papers/arxiv_2110_01278/Defs.lean` | Core tensor/matrix models, constraint sets, metrics, objectives, ADMM update maps, and penalty heuristics. |
| `Papers/arxiv_2110_01278/ConstraintGeometry.lean` | Closedness of $\mathcal{P}$, properness of the blueprint parametrization, projection existence, orbit symmetry, and rank-1 sphere projection. |
| `Papers/arxiv_2110_01278/Recoverability.lean` | Sign indeterminacy, noisy normal-equation recovery and $\mathrm{cwSNR}$ error bound, ALS Procrustes/CP reduction, flexible coupling, and $\mathrm{FMS}$/$\mathrm{relSSE}$ bounds. |
| `Papers/arxiv_2110_01278/AdmmSubproblems.lean` | Scaled ADMM proximal reductions, AO block-coordinate equivalences, $\mathbf{B}_k$ consensus splitting and update optimality, and alternating projection onto $\mathcal{P}$. |
| `Papers/arxiv_2110_01278/CmfUpdates.lean` | Closed-form CMF and ridge updates for $\mathbf{A}$, Khatri–Rao / Hadamard updates for $\mathbf{D}_k$, and trace-based $\rho$ heuristics. |
| `Papers/arxiv_2110_01278/ProximalPenalties.lean` | Non-negativity, total variation, graph Laplacian (repaired proximal map + counterexample), and unimodal / non-negative unimodal constraints. |
| `Papers/arxiv_2110_01278/RegularizationScaling.lean` | Unregularized scale indeterminacy, `Theorem 4.1` homogeneous regularization scaling equivalence, PARAFAC2 ridge-scaling corollary, and ragged rank-2 witness. |
| `## Formalization Notes` | Factual note and compiling 2-vertex counterexample for the scalar factor `0.5` in Table 2 (`main.tex:435`). |
