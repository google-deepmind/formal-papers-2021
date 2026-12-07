# An Optimal Constraint for QUBO Models (`arXiv:2101.02730v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of Clark Alexander, *An Optimal Constraint for
QUBO Models*, `arXiv:2101.02730v1` (2021).

## Source & Attribution

- **Title**: *An Optimal Constraint for QUBO Models*
- **Author(s)**: Clark Alexander
- **Copyright**: Copyright © 2021 Clark Alexander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02730 (`arXiv:2101.02730v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, algebraic identities, quadratic penalty characterizations, repaired exact penalty
theorems, and analytical positive-definite portfolio covariance benchmarks in Sections 1–4 of
`arXiv:2101.02730v1` are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2101_02730`:

- **Shared Carriers & Definitions** ([`Defs.lean`](Papers/arxiv_2101_02730/Defs.lean)):
  - Canonical QUBO objectives and optimality predicates (`IsBinaryVec`, `quboObjective`,
    `homQuboObjective`, `IsQuboOptimal`, `IsHomQuboOptimal`), together with
    `symmetrizeMatrix`, `reducedMatrix`, `toIsingSpin`, `ofIsingSpin`, `toIsingSpinEquiv`,
    `isingCouplingMatrix`, `isingOffsetVec`, `isingConstOffset`, `firstMVec`, `allOnesMatrix`,
    `constraintMatrix`, `singleParamConstraintMatrix`, `IsConstrainedQuboOptimal`,
    `IsHomQuboMax`, `constraintViolationPenalty`, `absEntrySum`, and `exampleCovariance30`.
- **Sections 1–2 & Section 3 Norm Setup** ([`ElementaryProperties.lean`](Papers/arxiv_2101_02730/ElementaryProperties.lean)):
  - Unconstrained minimum at $x = 0$ for positive-semidefinite matrices and unique unconstrained
    minimum at $x = 0$ for positive-definite matrices (`homQuboObjective_nonneg_of_posSemidef`,
    `isHomQuboOptimal_zero_of_posSemidef`, `homQuboObjective_pos_of_posDef`,
    `isHomQuboOptimal_iff_eq_zero_of_posDef`).
  - Matrix symmetrization $\frac{1}{2}(A + A^T)$ and back-and-forth equivalence with upper and
    lower triangular QUBO matrices (`homQuboObjective_symmetrizeMatrix`,
    `isQuboOptimal_symmetrizeMatrix_iff`, `toUpperTriangular`, `toLowerTriangular`,
    `symmetrizeMatrix_toUpperTriangular`, `symmetrizeMatrix_toLowerTriangular`,
    `homQuboObjective_toUpperTriangular`, `homQuboObjective_toLowerTriangular`,
    `isHermitian_of_isSymm`).
  - Lemma 2 single-matrix reduction $\tilde{A} = A + \mathrm{diag}(B)$ absorbing the linear term
    onto the diagonal via $x_i^2 = x_i$ on $\{0, 1\}^N$, together with a symmetric traceless
    $2 \times 2$ witness whose reduced matrix has nonzero trace
    (`quboObjective_eq_homQuboObjective_reducedMatrix`,
    `isQuboOptimal_iff_isHomQuboOptimal_reducedMatrix`,
    `exists_traceless_symm_reducedMatrix_trace_ne_zero`).
  - Equation (5) Ising spin transformation $z_i = 2 x_i - 1$ between $\{0, 1\}^N$ and
    $\{-1, 1\}^N$ and Hamiltonian decomposition $x^T A x = z^T J z + C \cdot z + \mathrm{const}$
    with $J = \frac{1}{4} A$ (`homQuboObjective_eq_ising_form`, `isHomQuboOptimal_ofIsingSpin_iff`).
  - Canonical `PiLp 1` and `EuclideanSpace` norm identities $\|x\|_2^2 = \|x\|_1 = \sum_i x_i$ on
    $\{0, 1\}^N$ and exact feasibility $M \le N$ for $\|x\|_1 = M$
    (`l2Norm_sq_eq_l1Norm_of_isBinaryVec`, `exists_isBinaryVec_l1Norm_eq_nat_iff`).
- **Section 3 — The Constraint Matrix** ([`ConstraintMatrix.lean`](Papers/arxiv_2101_02730/ConstraintMatrix.lean)):
  - Two-parameter and single-parameter constraint matrices $C = \alpha J_N + \beta I_N$ and
    $C(\alpha) = \alpha (J_N - 2 M I_N)$, block-entry formulas, parameter line
    $M = -\beta / (2\alpha)$, and binary square-completion
    $x^T C(\alpha) x = \alpha ((\|x\|_1 - M)^2 - M^2)$ (`optimalParamLine_iff`,
    `constraintMatrix_eq_singleParamConstraintMatrix`,
    `homQuboObjective_singleParamConstraintMatrix_of_isBinaryVec`,
    `homQuboObjective_singleParamConstraintMatrix_eq_penalty`).
  - Constant-cardinality slice equivalence (`isConstrainedSliceMin_add_constraintMatrix_iff`), pure
    constraint global minimization for $\alpha > 0$ (`isHomQuboOptimal_constraintMatrix_iff`) and
    maximization for $\alpha < 0$ (`isHomQuboMax_constraintMatrix_iff`), and strict monotonicity of
    the off-slice violation penalty in $\alpha$ (`constraintViolationPenalty_strictMono_alpha`).
  - Statement note and exact penalty threshold repair for Theorem 3 (see [Formalization Notes](#formalization-notes)):
    standing-assumption-compliant positive-definite counterexamples for small $\alpha > 0$
    (`exists_posDef_symm_not_optimal_size_for_small_alpha`,
    `not_forall_small_alpha_optimal_l1Norm_eq`, `not_forall_small_alpha_exists_optimal_l1Norm_eq`),
    repaired exact threshold theorems (`isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum`,
    `isHomQuboMax_add_constraintMatrix_iff_of_lt_neg_entrySum`,
    `exists_alpha_threshold_optimal_constrained_size`,
    `exists_alpha_threshold_posDef_optimal_nonzero_size`), and non-vacuity witnesses
    (`nonvacuity_constrained_qubo_witness`, `nonvacuity_posDef_threshold_witness`).
- **Section 4 — Examples & Portfolio Covariance Benchmark**
  ([`PortfolioBenchmark.lean`](Papers/arxiv_2101_02730/PortfolioBenchmark.lean)):
  - Empirical simulated-annealing histogram plots in Figures 1–4 (500 heuristic runs per $\alpha$,
    whose image files are not included in the arXiv `.tex` source) are numerical illustrations
    rather than formal theorems. The Algorithm 1 matrix constructions
    (`homQuboObjective_symmetrizeMatrix_add_singleParamConstraintMatrix`,
    `homQuboObjective_algorithm1_half`) and the $30 \times 30$ positive-definite covariance model
    selecting $M = 8$ assets (Example 5) are formalized analytically via `exampleCovariance30`:
    its unconstrained optimum is uniquely $x = 0$, $\alpha = 0.1$ fails to select $8$ assets,
    $\alpha = 1 / 4$ is the sharp threshold boundary
    (`not_optimal_size_eight_only_exampleCovariance30_alpha_quarter`), and every $\alpha > 1 / 4$
    (in particular all $\alpha \ge 2$) selects $M = 8$ assets globally
    (`isHomQuboOptimal_exampleCovariance30_add_constraint_iff`,
    `isHomQuboOptimal_exampleCovariance30_add_constraint_of_two_le`).

## Module Map

| Source section | Lean module |
| :--- | :--- |
| Umbrella re-export | [`Papers/arxiv-2101.02730.lean`](Papers/arxiv_2101_02730/) |
| Shared QUBO & constraint carriers | [`Papers/arxiv-2101.02730/Defs.lean`](Papers/arxiv_2101_02730/Defs.lean) |
| Sections 1–2 & Section 3 norm setup | [`Papers/arxiv-2101.02730/ElementaryProperties.lean`](Papers/arxiv_2101_02730/ElementaryProperties.lean) |
| Section 3 (constraint matrix & threshold theorems) | [`Papers/arxiv-2101.02730/ConstraintMatrix.lean`](Papers/arxiv_2101_02730/ConstraintMatrix.lean) |
| Section 4 (Algorithm 1 & $30 \times 30$ benchmark) | [`Papers/arxiv-2101.02730/PortfolioBenchmark.lean`](Papers/arxiv_2101_02730/PortfolioBenchmark.lean) |
| Statement notes & counterexamples | [Formalization Notes](#formalization-notes) |

## Formalization Notes

This document records statement discrepancies identified while formalizing Clark Alexander,
*An Optimal Constraint for QUBO Models*, `arXiv:2101.02730v1` (submitted 2021-01-07).

---

### 1. Section 3, Theorem 3 (`QUBOconstraint.tex`, lines 138–186, `arXiv:2101.02730v1`)

### Source statement

In Section 3 (p. 3, lines 138–150 of `QUBOconstraint.tex` in `arXiv:2101.02730v1`), Theorem 3
states that for a real symmetric $N \times N$ matrix $A$ (with target size $1 \le M \le N$ from
line 129), adding
$$
C = \alpha J_N + \beta I_N
$$
to $A$ produces a QUBO with optimal binary vector $x \in \{0, 1\}^N$ of size $\|x\|_1 = M$ when
$$
M = \frac{-\beta}{2\alpha},
$$
adding qualitatively that *"the larger $\alpha$ the stronger the pull toward $\|x\|_1 = M$."* In
the proof (lines 155–170), Equation (8) replaces $\min_x x^T (A + C) x$ by
$\min_{\|x\|_1 = M} x^T C x$ (and minimizes $x^T C x$ alone for $\alpha > 0$), without imposing a
lower bound on $\alpha$ relative to $A$.

### Discrepancy

While $\alpha > 0$ and $M = -\beta / (2\alpha)$ are necessary and sufficient for $x^T C x$ alone to
attain its global binary minimum at $\|x\|_1 = M$ (`isHomQuboOptimal_constraintMatrix_iff`), and
while adding $C$ preserves relative ordering among vectors already on the slice $\|x\|_1 = M$
(`isConstrainedSliceMin_add_constraintMatrix_iff`), an arbitrarily small $\alpha > 0$ need not
force global binary minimizers of $x^T (A + C) x$ to have $\ell^1$ norm $M$. When $\alpha > 0$ is
smaller than the variation of $x^T A x$ across different cardinalities, a vector $x$ with
$\|x\|_1 \ne M$ can achieve a strictly lower value of $x^T (A + C) x$.

### Counterexample under the paper's standing assumptions

Take $N = 2$, $M = 1$ (so $1 \le M \le N$), the symmetric strictly positive-definite matrix
$A = 4 I_2$, $\alpha = 1 > 0$, and $\beta = -2$, which satisfies $M = -\beta / (2\alpha) = 1$. On
$x \in \{0, 1\}^2$,
$$
x^T (A + \alpha J_2 + \beta I_2) x = 4 \|x\|_1 + \|x\|_1^2 - 2 \|x\|_1 = \|x\|_1^2 + 2 \|x\|_1,
$$
which evaluates to $0$ at $x = (0, 0)$, to $3$ on the target slice $\|x\|_1 = 1$, and to $8$ at
$x = (1, 1)$. Consequently, the unique global QUBO minimizer is $x = 0$, with $\|x\|_1 = 0 \ne 1$.
This counterexample (and the $N = 30, M = 8, \alpha = 0.1$ portfolio covariance witness from
Section 4) is formalized in [`ConstraintMatrix.lean`](Papers/arxiv_2101_02730/ConstraintMatrix.lean) and
[`PortfolioBenchmark.lean`](Papers/arxiv_2101_02730/PortfolioBenchmark.lean):

- `Papers.arxiv_2101_02730.exists_posDef_symm_not_optimal_size_for_small_alpha`
- `Papers.arxiv_2101_02730.not_forall_small_alpha_optimal_l1Norm_eq`
- `Papers.arxiv_2101_02730.not_forall_small_alpha_exists_optimal_l1Norm_eq`
- `Papers.arxiv_2101_02730.not_optimal_size_eight_exampleCovariance30_alpha_tenth`

### Repaired statement

Requiring $\alpha$ to exceed an explicit threshold $\alpha_0(A) \ge 0$ — for instance
$\alpha > 2 \sum_{i,j} |A_{ij}|$ — ensures that the integrality penalty
$\alpha (\|x\|_1 - M)^2 \ge \alpha$ strictly dominates any decrease in $x^T A x$ off the slice
$\|x\|_1 = M$. For every $\alpha > \alpha_0$ and $\beta = -2\alpha M$, the global QUBO minimizers
of $A + \alpha J_N + \beta I_N$ over $\{0, 1\}^N$ are precisely the constrained minimizers of
$y^T A y$ on $\{y \in \{0, 1\}^N \mid \|y\|_1 = M\}$, and every such minimizer satisfies
$\|x\|_1 = M$:

- `Papers.arxiv_2101_02730.isHomQuboOptimal_add_constraintMatrix_iff_of_gt_entrySum`
- `Papers.arxiv_2101_02730.isHomQuboMax_add_constraintMatrix_iff_of_lt_neg_entrySum`
- `Papers.arxiv_2101_02730.exists_alpha_threshold_optimal_constrained_size`
- `Papers.arxiv_2101_02730.exists_alpha_threshold_posDef_optimal_nonzero_size`
