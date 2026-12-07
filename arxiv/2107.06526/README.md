# Taylor Expansion of Homogeneous Functions (`arXiv:2107.06526v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joachim Paulusch and Sebastian Schlütter, *"Taylor Expansion of homogeneous functions"* (`arXiv:2107.06526v4`).

## Scope

All definitions, intermediate identities, Theorem 1, Corollary 2, and the positive-semidefinite quadratic square-root example of Remark 3 from `arXiv:2107.06526v4` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem 1 and Corollary 2 are proved without the redundant assumptions $b \in U$, $[a, b] \subseteq U$, or $1 \le m$, and Theorem 1 is also established in normed-space generality (`taylorThm_normed`) before specialization to `EuclideanSpace ℝ (Fin n)` (`taylorThm`).

## Source & Attribution

- **Title:** Taylor Expansion of homogeneous functions
- **Creators:** Joachim Paulusch, Sebastian Schlütter
- **Identifier:** `arXiv:2107.06526v4` (<https://arxiv.org/abs/2107.06526>)
- **Copyright:** Original paper copyright (c) 2021 the author(s)
- **License:** CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties
- **Adaptation & non-endorsement notice:** This directory contains an AI-generated Lean 4 translation and formalization of the mathematical statements and proofs of `arXiv:2107.06526v1`. No endorsement by the original authors is implied.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`, `arXiv:2107.06526v4`) | Lean Declaration (`Papers.arxiv_2107_06526`) | Module |
|:--- |:--- |:--- |
| Display (1): $d^m f(x; t) = \sum_{k \in \{1,\ldots,n\}^m} D_k f(x) t_{k_1}\cdots t_{k_m}$ | `directionalDiff`, `partialIteratedDeriv`, `directionalDiff_eq_sum_partialIteratedDeriv` | `Defs.lean` |
| Display (2): $T^{(m)} f(a; b-a) = f(a) + \sum_{k=1}^m \frac{1}{k!} d^k f(a; b-a)$ | `taylorPoly`, `taylorPoly_eq_sum_range`, `taylorPoly_eq_taylorWithinEval` | `Defs.lean` |
| Footnote 1: positive homogeneity $f(\lambda x) = \lambda^m f(x)$ on $U$ | `PosHomogeneousOn`, `PosHomogeneousOn.pow` | `Defs.lean` |
| Display (4) / ``: higher-order Euler identity | `iteratedFDeriv_smul_of_posHomogeneousOn`, `euler_iteratedFDeriv_cons`, `euler_iteratedFDeriv_snoc` | `EulerSymmetry.lean` |
| Display (5): permutation symmetry of $k$-th order derivatives | `iteratedFDeriv_comp_perm` | `EulerSymmetry.lean` |
| Display (7): iterated Euler reduction $D^k f(a) = \frac{1}{(m-k)!} D^m f(a)(\cdot, a, \ldots, a)$ | `padRight`, `euler_iteratedFDeriv_padRight` | `EulerSymmetry.lean` |
| Displays (8)–(9): multilinear binomial expansion in $(b - a)$ | `twoPointTuple`, `symmetric_multilinear_padRight_sub` | `TaylorHomogeneous.lean` |
| Displays (10)–(11): alternating binomial double-sum identity | `alternating_choose_double_sum_eq` | `TaylorHomogeneous.lean` |
| Theorem 1 (``), display (3) | `taylorThm_normed`, `taylorThm` | `TaylorHomogeneous.lean` |
| Corollary 2 (``) | `taylorCor` | `TaylorHomogeneous.lean` |
| Remark 3: $f(x) = \sqrt{x^\top R x}$ for positive semidefinite $R$ | `psdQuadraticForm`, `psdQuadraticSqrt`, `psdQuadraticPosSet`, `taylorCor_psdQuadraticSqrt`, `nonvacuous_unitNorm2D_taylorCor` | `TaylorHomogeneous.lean` |

## Module Layout

- `Papers/arxiv_2107_06526.lean`: top-level module re-exporting all submodules.
- `Papers/arxiv_2107_06526/Defs.lean`: directional differentials, partial derivatives, Taylor polynomials, and positive homogeneity.
- `Papers/arxiv_2107_06526/EulerSymmetry.lean`: symmetry of iterated Fréchet derivatives and Euler's theorem for homogeneous functions.
- `Papers/arxiv_2107_06526/TaylorHomogeneous.lean`: multilinear binomial expansion, combinatorial sum collapse, Theorem 1, Corollary 2, and Remark 3.
