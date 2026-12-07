# Cardinality-Constrained Distributionally Robust Portfolio Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, *Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454v2`).

## Formalization Notes

Source: Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, *Cardinality-constrained Distributionally Robust Portfolio Optimization*, `arXiv:2112.12454v2` (`main_arxiv.tex`).

### 1. Domain of the Extended Lower-Level Dual Value Function at the Origin (Section 3.1, line 422)

- **Source location**: `main_arxiv.tex`, Section 3.1, line 422:
  > In accordance with Theorem 2, we can extend the definition of $f(\bm z)$ to the optimal objective value of Problem (10) for real-valued $\bm z \in [0,1]^N.$ As in Bertsimas and Cory-Wright (2018), the function $f(\bm z)$ is convex in $\bm z\in [0,1]^N$...
- **Note**: At $\bm z = \bm 0 \in [0, 1]^N$ (for $N \ge 1$), the quadratic term $-\frac{\gamma}{2}\bm z^\top (\bm \omega \circ \bm \omega)$ in the dual objective (10a) vanishes identically for every $\bm \omega \in \mathbb{R}^N$. Given any Slater-feasible dual tuple $(\bm \omega_0, \bm B_0, \bm \beta_0, \bm \eta_0, \bm \lambda_0, \pi_0)$ and any $t \ge 0$, shifting $\bm \omega' = \bm \omega_0 + t\bm 1$ and $\pi' = \pi_0 + t$ preserves all constraints of Problem (10) while increasing the objective value $-\sum_{\ell \in [L]} \eta_0^{(\ell)} b^{(\ell)} + \pi_0 + t$ without upper bound. Consequently, Problem (10) has no finite real optimal value at $\bm z = \bm 0$.
- **Formalized counterexample**: `Papers.arxiv_2112_12454.not_bddAbove_lowerDualObj_zero` in [`LowerLevelConvexity.lean`](Papers/arxiv_2112_12454/LowerLevelConvexity.lean) proves under all standing assumptions (`1 ≤ N`, `1 ≤ L`, $\hat{\bm \Sigma} \succ \bm O$, $\kappa_1 > 0$, $\kappa_2 > 0$, $\gamma > 0$) that the feasible objective set of Problem (10) at $\bm z = \bm 0$ is not bounded above in $\mathbb{R}$.
- **Formalization**: Excluding the origin and restricting $\bm z$ to the convex punctured hypercube $\{ \bm z \in [0, 1]^N \mid \bm z \neq \bm 0 \}$ (which contains every binary selection vector $\bm z \in \mathcal{Z}_N^k$ whenever $k \ge 1$) restores boundedness above (`bddAbove_lowerDualObj_of_ne_zero`), convexity of $f(\bm z)$ (`convexOn_lowerDualVal`), and the cutting-plane linear underestimator (`lowerDualVal_ge_add_subgradient`) in [`LowerLevelConvexity.lean`](Papers/arxiv_2112_12454/LowerLevelConvexity.lean).

## Source & Attribution

- **Title**: *Cardinality-constrained Distributionally Robust Portfolio Optimization*
- **Author(s)**: Ken Kobayashi, Yuichi Takano, Kazuhide Nakata
- **Copyright**: Copyright © 2021 Ken Kobayashi, Yuichi Takano, Kazuhide Nakata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12454 (`arXiv:2112.12454v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, theorems, and algorithmic convergence results in Sections 2–4 and Appendices A–B of `arXiv:2112.12454v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms. Section 5 and Appendix C contain empirical computational benchmarks and historical stock-return experiments rather than mathematical theorems and are not formalized. One domain-boundary discrepancy at the origin $z = 0 \in [0, 1]^N$ in Section 3.1 is documented with a formal counterexample and amended statement in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2112_12454.lean`](Papers/arxiv_2112_12454/) | Umbrella | Re-exports all formalization modules under `Papers.arxiv_2112_12454`. |
| [`PortfolioSetup.lean`](Papers/arxiv_2112_12454/PortfolioSetup.lean) | Sections 2.1–2.3 | Portfolio simplex $\mathcal{X}$, $\ell_0$-norm cardinality constraint, binary selection set $\mathcal{Z}_N^k$, sample mean $\hat{\mu}$ and covariance $\hat{\Sigma}$, Delage–Ye moment uncertainty set $\mathcal{D}(\hat{\mu}, \hat{\Sigma}, \kappa_1, \kappa_2)$, LMI characterization, piecewise-linear utility $u(y)$, and worst-case expected loss. |
| [`Formulation.lean`](Papers/arxiv_2112_12454/Formulation.lean) | Section 2.4 | Weak and strong Delage–Ye moment duality on general measurable spaces, MISDO reformulation (7), continuity of worst-case expected loss, and global minimizer existence. |
| [`BilevelDuality.lean`](Papers/arxiv_2112_12454/BilevelDuality.lean) | Section 3.1 & Appendix A | Diagonal selection matrix $Z = \mathrm{Diag}(z)$, equivalence between MISDO and the bilevel formulation (8)–(9), weak duality, and primal/dual Slater strict feasibility. |
| [`LowerLevelConvexity.lean`](Papers/arxiv_2112_12454/LowerLevelConvexity.lean) | Section 3.1 & Appendix A | Strong SDO duality and primal/dual attainment (Theorem 2), convexity of $f(z)$ on $[0, 1]^N \setminus \{0\}$, subgradient cuts (11)–(12), and unboundedness of the dual problem at $z = 0$. |
| [`CuttingPlane.lean`](Papers/arxiv_2112_12454/CuttingPlane.lean) | Section 3.2 | Initial relaxation $\mathcal{F}_1$, surrogate master problem (14), strict cut-off (15), cutting-plane algorithm (Algorithm 1), and finite convergence in at most $\binom{N}{k}$ iterations with $\varepsilon$-optimality (Theorem 3). |
| [`MatrixCompletion.lean`](Papers/arxiv_2112_12454/MatrixCompletion.lean) | Section 4.1 & Appendix B | Active/inactive index partitions, reduced lower-level dual SDO (17), Schur-complement matrix inequality (Lemma 4), and positive semidefinite matrix completion (Lemma 5). |
| [`ReductionEquivalence.lean`](Papers/arxiv_2112_12454/ReductionEquivalence.lean) | Section 4.2 | Equivalence of full and reduced lower-level dual problems and optimal solution recovery (Theorem 6), minimum-norm property of $\bar{\omega}$ (Remark 2), $\kappa_1 = 0$ equivalence (Remark 3), revised Step 2 of Algorithm 1, and linearly constrained portfolio sets $\mathcal{X}'$ (Remark 4). |
