# Riemannian Thresholding Methods for Row-Sparse and Low-Rank Matrix Recovery (`arXiv:2103.02356v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems in Henrik Eisenmann, Felix Krahmer, Max Pfeffer, and André Uschmajew, *Riemannian thresholding methods for row-sparse and low-rank matrix recovery* (`arXiv:2103.02356v2`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `main_arxiv.tex` of Henrik Eisenmann, Felix Krahmer, Max Pfeffer, and André Uschmajew, *Riemannian thresholding methods for row-sparse and low-rank matrix recovery* (`arXiv:2103.02356v2`, updated 2022-09-30).

### 1. Local Convergence Radius in Corollary 2.5

- **Source location**: `main_arxiv.tex`, Section 2.3, Corollary 2.5 (lines 346–352) and proof (line 365).
- **Formalization note**: Dividing by $\|\mathbf{I} - \mathbf{A}^* \mathbf{A}\|$ in Corollary 2.5 requires $0 < \|\mathbf{I} - \mathbf{A}^* \mathbf{A}\|$; when $\mathbf{A}^* \mathbf{A} = \mathbf{I}$, Algorithm 1 with $\alpha_\ell = 1$ recovers $X^*$ in a single step ($X_1 = X^*$) for every starting point $X_0$ ([`local_linear_convergence_iht_of_adjoint_comp_eq_id`](Papers/arxiv_2103_02356/LocalConvergence.lean)). Moreover, at the non-strict boundary $\|X_0 - X^*\|_F \le \frac{\mu}{2 \|\mathbf{I} - \mathbf{A}^* \mathbf{A}\|}$, the intermediate point $Y = X_0 - \mathbf{A}^*\mathbf{A}(X_0 - X^*)$ satisfies $\|Y - X^*\|_F \le \frac{\mu}{2}$ (non-strict), so the proof requires the $\le \frac{\mu}{2}$ local projection optimality theorem ([`quasiProj_mem_metricProjSet_lowRankRowSparseSet_of_norm_sub_le`](Papers/arxiv_2103_02356/QuasiOptimalProj.lean), proved for $s \ge 1$) rather than only the strict $< \frac{\mu}{2}$ statement of Lemma 2.4; [`local_linear_convergence_iht`](Papers/arxiv_2103_02356/LocalConvergence.lean) establishes the full non-strict bound and [`exists_local_convergence_iht_boundary_witness`](Papers/arxiv_2103_02356/LocalConvergence.lean) verifies joint satisfiability at equality.

### 2. Minor Proof Typography (Statements Unaffected)

- **Proposition 2.6 proof (`main_arxiv.tex`, line 391)**: The restricted operator norm $\|\mathbf{P}_{T_{X^*}\mathcal{M}_{k,S^*}}(\mathbf{I} - \mathbf{A}^*\mathbf{A})\mathbf{P}_{T_{X^*}\mathcal{M}_{k,S^*}}\|$ is printed with subscript $F$ instead of the operator norm; the statement (`line 371`) specifies spectral norm (`tangentSubspaceOpNorm` in [`AsymptoticRate.lean`](Papers/arxiv_2103_02356/AsymptoticRate.lean)).
- **Proposition 3.3 proof (`main_arxiv.tex`, lines 460–462)**: Displays $\mathbf{A}\mathbf{A}^*$ instead of $\mathbf{A}^*\mathbf{A}$ in the intermediate expansion before reverting to $\mathbf{A}^*\mathbf{A}$ on line 469 ([`asymptotic_rate_riemIht`](Papers/arxiv_2103_02356/AsymptoticRate.lean)).
- **Proposition 3.4 proof (`main_arxiv.tex`, line 567)**: Omits the trailing vector factor $\mathbf{y}_i$ in $\mathbf{x}_\ell^* = \frac{\|\mathbf{y}_i\| - \mu}{\|\mathbf{y}_i\|}\mathbf{y}_i$, whereas Equation `(3.6)` at line 552 includes $\mathbf{y}_i$ ([`sub_rowSoftThreshold_mem_subdifferential`](Papers/arxiv_2103_02356/SoftThresholding.lean)).

## Source & Attribution

- **Title**: *Riemannian thresholding methods for row-sparse and low-rank matrix recovery*
- **Author(s)**: Henrik Eisenmann, Felix Krahmer, Max Pfeffer, André Uschmajew
- **Copyright**: Copyright © 2021 Henrik Eisenmann, Felix Krahmer, Max Pfeffer, André Uschmajew (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02356 (`arXiv:2103.02356v2`, submitted 2021-03-03, updated 2022-09-30); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

Every declaration in this formalization lives inside `namespace Papers.arxiv_2103_02356` and is exported by [`Papers/arxiv_2103_02356.lean`](Papers/arxiv_2103_02356/). Empirical plots and runtime tables in Section 4 (`Figures 1–5`, `Table 2`) are numerical experiments without formal theorem statements and are excluded, while all analytical constructions in Section 4.2 (circular-convolution blind deconvolution, DFT diagonalization, Khatri–Rao representation, and reality of `A^* A`) are formalized in full.

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| [`QuasiOptimalProj.lean`](Papers/arxiv_2103_02356/QuasiOptimalProj.lean) | Sections 1, 2, 2.1, 2.3 | Constraint sets `\mathcal{N}_s`, `\mathcal{M}_k`, `\mathcal{M}_{k,s}`, exact projection (`Proposition 2.1`), quasi-optimal projections `\mathbf{P}_{k,s} = \mathbf{T}_k \circ \mathbf{H}_s` and `\hat{\mathbf{P}}_{k,s} = \mathbf{H}_s \circ \mathbf{T}_k` (`Proposition 2.2`, `Remark 2.3`), `3 × 2` `\sqrt{2}`-attainment witness, and the `\mu / 2` local optimality neighborhood (`Lemma 2.4`). |
| [`IHTAlgorithms.lean`](Papers/arxiv_2103_02356/IHTAlgorithms.lean) | Sections 2, 2.2, 3.1 | Least-squares objective `f(X) = \frac{1}{2} \|\mathbf{A}(X) - y\|^2`, Frobenius adjoint and Fréchet gradient, Algorithm 1 (`\mathbf{P}_{k,s}`-IHT with constant and Armijo backtracking steps), and Algorithm 2 (Riemannian IHT with tangent-space gradient projection and Armijo backtracking). |
| [`LocalConvergence.lean`](Papers/arxiv_2103_02356/LocalConvergence.lean) | Section 2.3 | Restricted Isometry Property (`\delta_{k,s}`-RIP) on `\mathcal{M}_{k,s}`, subspace spectral-norm bound, local linear convergence of Algorithm 1 (`Corollary 2.5`, including the non-strict boundary `\|X_0 - X^*\|_F \le \mu / (2 \|\mathbf{I} - \mathbf{A}^* \mathbf{A}\|)`), exact one-step recovery when `\mathbf{A}^* \mathbf{A} = \mathbf{I}`, and a `3 × 2` boundary witness at `\|X_0 - X^*\|_F = \mu / (2 \|\mathbf{I} - \mathbf{A}^* \mathbf{A}\|)`. |
| [`TangentLinearization.lean`](Papers/arxiv_2103_02356/TangentLinearization.lean) | Sections 2.3, 3.1 | Fixed-support low-rank tangent space `T_{X^*} \mathcal{M}_{k,S^*}`, commutation `D_{S^*} \mathbf{P}_{T_{X^*} \mathcal{M}_k} = \mathbf{P}_{T_{X^*} \mathcal{M}_k} D_{S^*} = \mathbf{P}_{T_{X^*} \mathcal{M}_{k,S^*}}`, Wedin singular-subspace perturbation bounds on tangent projectors, and quadratic first-order linearization of `\mathbf{P}_{\mathcal{M}_k}` and `\mathbf{P}_{k,s}`. |
| [`AsymptoticRate.lean`](Papers/arxiv_2103_02356/AsymptoticRate.lean) | Sections 2.3, 3.1 | Tangent-space restricted operator norm `\delta \le \delta_{2k,s}`, asymptotic convergence rate `\limsup_{\ell \to \infty} \|X_{\ell+1} - X^*\|_F / \|X_\ell - X^*\|_F \le \delta` for Algorithm 1 (`Proposition 2.6`) and Algorithm 2 (`Proposition 3.3`), and a joint `3 × 2` (`k = 1 < s = 2`) benchmark witness. |
| [`RankOneBlindDeconv.lean`](Papers/arxiv_2103_02356/RankOneBlindDeconv.lean) | Sections 3.2, 4.2 | Factored tangent-space projection of rank-one measurements (`Equation (3.3)`), circular convolution `w * z`, unitary DFT diagonalization `y = F(w * z) = \sqrt{m}\operatorname{diag}(FBu)FCv`, Khatri–Rao factorization (`Equation (4.1)`), and proof that `\mathbf{A}^* \mathbf{A}` maps real matrices to real matrices. |
| [`SoftThresholding.lean`](Papers/arxiv_2103_02356/SoftThresholding.lean) | Section 3.3 | Mixed `(1,2)`-norm penalty `g(X) = \|X\|_{1,2}`, convexity, non-differentiability at matrices with a zero row, subdifferential characterization, closed-form ambient and manifold `\mathcal{M}_k` proximal operators via row soft-thresholding `\mathbf{S}_{1,2}^\mu` (`Proposition 3.4`), and Riemannian proximal gradient iteration (`Algorithm 3`, `Remark 3.5`). |
