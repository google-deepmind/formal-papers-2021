# `arxiv-2112.10119`: Explicit Multivariate Approximations from Cell-Average Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergio Amat, David Levin, Juan Ruiz-Alvarez, and
Dionisio F. Yáñez, *Explicit multivariate approximations from cell-average data*
(`arXiv:2112.10119v1`).

## Source & Attribution

- **Title**: *Explicit multivariate approximations from cell-average data*
- **Author(s)**: Sergio Amat, David Levin, Juan Ruiz-Alvarez, Dionisio F. Yáñez
- **Copyright**: Copyright © 2021 Sergio Amat, David Levin, Juan Ruiz-Alvarez, Dionisio F. Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10119v1 (`arXiv:2112.10119v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, proofs, repaired statements, worked examples, non-vacuity witnesses, and
counterexamples are formalized in Lean 4 under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms,
building on canonical `Mathlib` types (`Polynomial ℝ`, `MvPolynomial (Fin k) ℝ`, `Matrix`,
`ContDiffOn`, `taylorWithinEval`, `MeasureTheory.integral`, `MeasureTheory.convolution`) and
shared `PaperLib` foundations (`BSpline.cardinalBasis`, `BSpline.speleersWeight`,
`BSpline.speleersLinear`, `BSpline.speleersFunctional`, `BSpline.speleersQuasiInterp`,
`BSpline.cellAverage`, `BSpline.cellAveragePoly`,
`BSpline.speleersFunctional_succ_cellAverage_eq_of_deg_le`, and `centralFactorialSecond`).

Three statements in `main.tex` contain statement or indexing discrepancies (the outer half-width
domain containment in Proposition 2.4, the even-degree summation upper bound in Equation (34),
and the right-hand side stencil in Corollary 3.8). Each is refuted by a formal counterexample
under standard Lean axioms and repaired with full proofs of the corrected statement and all
downstream results; see [Formalization Notes](#formalization-notes) for details.

## Module Map

- [`Defs.lean`](Papers/arxiv_2112_10119/Defs.lean): centered even finite differences `centralEvenDiff`, cell-average
  linear system `cellAvgMatrix`/`cellAvgRhsVec`/`cellAvgCoeff`, reconstruction operators
  `cellAvgApprox`/`multiCellAvgApprox`, central factorial numbers `centralFactorialFirst`,
  Speleers weight formulas `speleersWeightFormula`/`speleersWeightPaperLiteral`, operator norm
  `speleersNorm`, and univariate/multivariate $q$-average kernels and operators
  (`qKernel`, `qAverage`, `qQuasiInterp`, `multiSpeleersLinear`, `multiQuasiInterp`,
  `multiQQuasiInterp`).
- [`CellAvgPoint1D.lean`](Papers/arxiv_2112_10119/CellAvgPoint1D.lean): Section 2.1 combinatorial identities (`lema1`,
  `cor2`), lower unitriangularity and unique solvability of `M_m a_m = b_m` (Proposition 2.3),
  explicit `m = 5` example (Example 2.1), polynomial exactness up to degree `2m + 1`
  (`cellAvgApprox_poly_eq`, Corollary 2.5), and equivalence with local polynomial cell-average
  interpolation (`cellAvgApprox_eq_of_cellAverage_eq`, Proposition 2.6).
- [`CellAvgTaylor1D.lean`](Papers/arxiv_2112_10119/CellAvgTaylor1D.lean): univariate cell-average Taylor expansion
  (`cellAverage_taylor`) and truncated central-difference error bounds / $O(h^{2m+2})$ asymptotics
  (`centralEvenDiff_cellAverage_taylor_bound`, `centralEvenDiff_cellAverage_taylor`).
- [`CellAvgError1D.lean`](Papers/arxiv_2112_10119/CellAvgError1D.lean): exact Peano/Rolle mean-value remainder
  representation (`cellAvgApprox_error_eq_iteratedDeriv`), sharp repaired $O(h^{2m+2})$
  (Proposition 2.4) and $m = 5$ $O(h^{12})$ error estimates, domain-margin counterexample
  (`exists_cellAvgApprox_erratum_counterexample`), and non-vacuity witness.
- [`CentralFactorialWeights.lean`](Papers/arxiv_2112_10119/CentralFactorialWeights.lean): proof that the repaired
  central-factorial formula equals `BSpline.speleersWeight` for all degrees `p` and nodes `j`
  (`speleersWeightFormula_eq_speleersWeight`), odd-degree agreement and even-degree
  counterexamples (`exists_speleersWeightPaperLiteral_ne`,
  `exists_qQuasiInterp_paperLiteral_not_repro`), and full verification of Table 1 (`1 ≤ p ≤ 7`)
  weights and $\ell^\infty$ norms (`speleersWeight_table_one`, `speleersNorm_table_one`).
- [`UnivariateQuasiInterp.lean`](Papers/arxiv_2112_10119/UnivariateQuasiInterp.lean): Sections 3.1–3.2 convolution
  identities for $q \ge 1$ (`q + 1`, with `q = 0` point evaluation handled directly in
  `qAverage`/`qQuasiInterp`; Lemma 3.2: `convolution_cardinalBasis_qKernel`,
  `convolution_qKernelScaled`, `convolution_shifted_cardinalBasis_qKernelScaled`), main coefficient
  invariance theorem (Theorem 3.3 `speleersLinear_qAverage_poly_eq`, Corollary 3.4
  `speleersLinear_qAverage_eq_qAverage`), all four stencil examples (Example 3.1), operator
  equivalence (Corollary 3.5) and polynomial reproduction (Corollary 3.6 `qQuasiInterp_poly_eq`),
  explicit $O(h^{p+1})$ error convergence (Theorem 3.7: `qQuasiInterp_error_bound`,
  `qQuasiInterp_isBigO`), point-value specialization (Proposition 3.1
  `speleersQuasiInterp_poly_and_error`), and non-vacuity witness.
- [`CellAvgMultiD.lean`](Papers/arxiv_2112_10119/CellAvgMultiD.lean): Section 2.2 and Appendix A coordinate Fubini
  factorizations (`multiCellAverage_succ_outer`/`_inner`,
  `multiCellAvgApprox_succ_outer`/`_inner`) and exact reproduction of tensor-product polynomials
  $\Pi_k^{(2\mathbf{m}+\mathbf{1})}$ in $k$D (Corollary 2.7 `multiCellAvgApprox_poly_eq`) and
  2D (Corollary A.1 `cellAvgApprox2D_poly_eq`).
- [`CellAvgErrorMultiD.lean`](Papers/arxiv_2112_10119/CellAvgErrorMultiD.lean): sharp $k$D and 2D cell-average error
  bounds and anisotropic/uniform asymptotics (`multiCellAvgApprox_error_bound_of_le`,
  `multiCellAvgApprox_isBigO`, `multiCellAvgApprox_isBigO_uniform`, `cellAvgApprox2D_isBigO`,
  `cellAvgApprox2D_isBigO_uniform`), explicit 2D (`m = (1, 1)`, `m = (2, 1)`) and 3D (`m = (1, 1, 1)`,
  Example 2.2) stencil examples, and non-vacuity witness.
- [`MultivariateQuasiInterp.lean`](Papers/arxiv_2112_10119/MultivariateQuasiInterp.lean): Section 3.3 tensor-product
  factorizations, exactness of $Q_{\mathbf{p}}$ and $Q^q_{\mathbf{p}}$ on $\Pi^{\mathbf{p}}$,
  repaired Corollary 3.8 (`multiSpeleersLinear_qAverage_eq`), Corollary 3.8 RHS-typo
  counterexample (`exists_multiSpeleersLinear_paperLiteral_ne`), Corollary 3.9
  (`multiQQuasiInterp_eq_multiQuasiInterp`), 2D `(2, 2)` example (Example 3.2
  `example_multi_p2_q1`), Corollary 3.10 $O(h^{\min_l p_l + 1})$ convergence
  (`multiQQuasiInterp_error_bound`, `multiQQuasiInterp_isBigO`), and non-vacuity witness.
- [Formalization Notes](#formalization-notes): detailed comparison of source discrepancies, Lean
  counterexamples, and repaired formulations.

## Formalization Notes

Source: Sergio Amat, David Levin, Juan Ruiz-Alvarez, and Dionisio F. Yáñez,
*Explicit multivariate approximations from cell-average data*, `arXiv:2112.10119v1`
(`main.tex`; the third author is listed as Juan Ruiz in `main.tex`).

The items below document statement and typographical discrepancies in the compiled preprint
together with verified Lean 4 counterexamples and sharp repaired formulations proved under
standard Lean axioms.

### 1. Domain containment in the 1D and multivariate cell-average error bounds

- **Source location**: Proposition 2.4 (`main.tex:297-305`, `arXiv:2112.10119v1`), and similarly
  Section 2.2 (`main.tex:377-378`) and Appendix A (`main.tex:864-922`).
- **Discrepancy**: Proposition 2.4 assumes $[a - mh, a + mh] \subset \Omega$
  (for $1 \le m$, $h > 0$, and a closed interval $\Omega$), whereas the reconstruction operator
  $\sum_{r=0}^m a_r \Delta^{2r} \bar{f}(a)$ evaluates cell averages $\bar{f}(a \pm mh)$ integrating
  over $[a \pm mh - h/2, a \pm mh + h/2]$. Consequently, $[a - mh, a + mh] \subset \Omega$ does
  not control $f$ or its derivatives on the outer half-width intervals of width $h/2$ outside
  $[a - mh, a + mh]$.
- **Lean counterexample**: `Papers.arxiv_2112_10119.exists_cellAvgApprox_erratum_counterexample`
  in `Papers/arxiv_2112_10119/CellAvgError1D.lean` takes $m = 1$, $a = 0$, $h = 1$,
  $\Omega = [-1, 1]$, and $f(x) = (\max(0, x - 1))^5 + (\max(0, -x - 1))^5 \in C^4(\mathbb{R})$,
  which vanishes identically on $\Omega$ (so $\|f^{(4)}\|_{\infty,\Omega} = 0$) while
  $|f(0) - \sum_{r=0}^1 a_r \Delta^{2r}\bar{f}(0)| = 1/4608 > 0$.
- **Repaired formalization**: `cellAvgApprox_error_eq_iteratedDeriv`,
  `cellAvgApprox_error_bound_of_le`, `cellAvgApprox_error_bound`, and `cellAvgApprox_isBigO`
  (`Papers/arxiv_2112_10119/CellAvgError1D.lean`) prove the sharp $O(h^{2m+2})$ bound under the
  repaired interval containment $[a - (m + 1/2)h, a + (m + 1/2)h] \subseteq \Omega$, and
  `exists_cellAvgApprox_nonvacuity` exhibits a concrete witness on $f(x) = x^4$.
- **Related multivariate notation notes**: In Section 2.2 (`main.tex:377-383`) and Appendix A
  (`main.tex:864-922`), the multivariate domain containment likewise requires the outer cell
  half-widths `stencilBox` ($\prod_{l=1}^k [s_l - (m_l + 1/2)h_l, s_l + (m_l + 1/2)h_l] \subseteq \Omega$),
  display `main.tex:378` omits the volume factor $(\prod_{l=1}^k h_{x_l})^{-1}$ present in the 1D
  and 2D definitions (`main.tex:105, 866`), and Appendix A prints
  $O(h_x^{2m^x+1}) + O(h_y^{2m^y+1})$ (and omits `2` in $\Delta^{j,y}$ at `main.tex:918-920`,
  `1/h_y` at `main.tex:950`, and prints $a_{i_n}$, $2m_0^{x_j}+2$ at `main.tex:383`) instead of
  the sharp exponents $2m^x+2, 2m^y+2$ (`main.tex:906`).
  `Papers/arxiv_2112_10119/CellAvgMultiD.lean` and
  `Papers/arxiv_2112_10119/CellAvgErrorMultiD.lean` formalize the normalized cell average,
  `stencilBox` containment, and sharp $2m_l+2$ coordinate error rates.

### 2. Upper summation limit in the Speleers stencil weight formula

- **Source location**: Equation (34) (`main.tex:450-452`, `arXiv:2112.10119v1`), and the base-case
  line `main.tex:472`.
- **Discrepancy**: Equation (34) prints the upper summation bound for $l$ as
  $\lfloor (p + 1)/2 \rfloor - 1$. While this agrees with $\lfloor p/2 \rfloor$ when $p$ is odd,
  for even $p$ it omits the $l = p/2$ summand, contradicting the values tabulated in Table 1
  (`main.tex:480-493`) and the $p = 2$ example in Example 3.1 (`main.tex:627-634`).
- **Lean counterexamples**: In `Papers/arxiv_2112_10119/CentralFactorialWeights.lean`:
  - `Papers.arxiv_2112_10119.exists_speleersWeightPaperLiteral_ne` verifies that for $p = 2$,
    the literal formula gives $c_{2,0}^{\text{lit}} = 1 \neq 5/4$ and
    $c_{2,1}^{\text{lit}} = 0 \neq -1/8$.
  - `Papers.arxiv_2112_10119.exists_qQuasiInterp_paperLiteral_not_repro` verifies that the
    resulting literal operator fails quadratic polynomial reproduction on $P(x) = x^2$ at $h = 1$,
    $x = 0$, giving $1/4 \neq 0$.
- **Repaired formalization**: `speleersWeightFormula` (`Papers/arxiv_2112_10119/Defs.lean`) uses
  the sharp upper limit $\lfloor p / 2 \rfloor$; `speleersWeightFormula_eq_speleersWeight` proves
  agreement with `BSpline.speleersWeight` for all $p \in \mathbb{N}$ and $j \in \mathbb{Z}$,
  `speleersWeightPaperLiteral_eq_of_odd` verifies agreement of the literal formula for odd $p$,
  and `speleersWeight_table_one` / `speleersNorm_table_one` verify all entries of Table 1 for
  $1 \le p \le 7$. (In addition, the base-case display for $t(i,1)$ at `main.tex:472` writes $m$
  as the upper limit and summand variable in place of $i$, formalized with $i$ in
  `centralFactorialFirst`.)

### 3. Right-hand side stencil in the multivariate invariance corollary

- **Source location**: Corollary 3.8 (`main.tex:776-782`, `arXiv:2112.10119v1`).
- **Discrepancy**: Equation (56) (`main.tex:779`) prints the right-hand side as
  $L_{\mathbf{p}}(f^q_{\mathbf{n},\mathbf{p}})$, applying $q$-average data to the order-$\mathbf{p}$
  functional, instead of the point-value data $L_{\mathbf{p}}(f_{\mathbf{n},\mathbf{p}})$ used in
  Theorem 3.3, Corollary 3.9 (`main.tex:792-798`), and Example 3.2 (`main.tex:799-810`).
  (In addition, `main.tex:777` writes $n \in \mathbb{Z}$ for $\mathbf{n} \in \mathbb{Z}^k$.)
- **Lean counterexample**: `Papers.arxiv_2112_10119.exists_multiSpeleersLinear_paperLiteral_ne`
  in `Papers/arxiv_2112_10119/MultivariateQuasiInterp.lean` refutes the literal printed identity at
  $k = 2$, $\mathbf{p} = (2, 2)$, $q = 1$, $h = 1$, $\mathbf{n} = (0, 0)$, and
  $P(x, y) = x^2 + y^2$, where the left-hand side equals $-1/2$ while the literal right-hand side
  evaluates to $-1/3$.
- **Repaired formalization**: `multiSpeleersLinear_qAverage_eq` and
  `multiSpeleersLinear_qAverage_eq_qAverage` (`Papers/arxiv_2112_10119/MultivariateQuasiInterp.lean`)
  prove the repaired identity with point-value data on the right-hand side, and
  `multiQQuasiInterp_eq_multiQuasiInterp`, `example_multi_p2_q1`, `multiQQuasiInterp_poly_eq`,
  `multiQQuasiInterp_error_bound`, and `multiQQuasiInterp_isBigO` establish all downstream
  Section 3.3 results.
