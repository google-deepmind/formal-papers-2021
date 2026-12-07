# Formalization of *A Multilevel Approach to Stochastic Trace Estimation* (`arXiv:2103.10516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Eric Hallman and Devon Troester,
*A Multilevel Approach to Stochastic Trace Estimation* (`main.tex`,
`arXiv:2103.10516v1`). All declarations live strictly in `namespace Papers.arxiv_2103_10516`.

## Source & Attribution

- **Title**: *A Multilevel Approach to Stochastic Trace Estimation*
- **Author(s)**: Eric Hallman, Devon Troester
- **Copyright**: Copyright © 2021 Eric Hallman, Devon Troester (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10516 (`arXiv:2103.10516v1`); published in *Linear Algebra and its Applications* (DOI: https://doi.org/10.1016/j.laa.2021.12.010)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2103_10516/HutchinsonTriangle.lean`: spectral functional-calculus trace formula
  (Equation (1.1)), isotropic and Rademacher Hutchinson unbiasedness (Theorem 2.1 and Equation (2.1)),
  all-$\varepsilon$ and $\varepsilon \le 1/2$ positive semidefinite Rademacher sample-complexity
  bounds plus compiling $\varepsilon > 1/2$ counterexample (Theorem 2.3), and graph triangle
  counting with isotropic and Rademacher control-variate variance reduction (Example 2.2 and Section 5.4).
- `Papers/arxiv_2103_10516/ChebyshevRecurrence.lean`: Chebyshev matrix recurrences
  (Equation (2.2)), Chebyshev-Lobatto nodal interpolation (Equation (2.3)),
  affine spectral rescaling $[a, b] \to [-1, 1]$, and three-term / $\lceil n / 2 \rceil$-matvec
  symmetric recurrences.
- `Papers/arxiv_2103_10516/ChebyshevLevels.lean`: multilevel Monte Carlo expectation telescoping
  (Equation (2.5)), variance-target and fixed-budget optimal sample allocations
  (Equations (2.6)–(2.8)), Chebyshev level decomposition (Equations (3.1)–(3.2)), and
  dynamic-programming optimal level selection (Equation (3.3), Theorem 3.1, and Equation (3.4)).
- `Papers/arxiv_2103_10516/MultilevelBounds.lean`: block-diagonal Frobenius and operator norm
  identities, Cortinovis–Kressner zero-diagonal Rademacher quadratic-form tail bound
  (Theorem 4.1, Equation (4.4)), main multilevel error bound and $(\varepsilon, \delta)$ sample
  allocation (Theorem 4.2, Equations (4.5)–(4.6)), cost comparison,
  and non-degenerate `Fin 3` multilevel witness.
- `Papers/arxiv_2103_10516/ChebyshevMultilevel.lean`: equivalence of Equations (4.1) and (4.3)
  via Equation (4.2), deterministic spectral polynomial trace
  error bound (§5.2), combined $(\varepsilon + d\eta, \delta)$ `cfc f A` concentration bound, and an
  end-to-end joint intended-domain witness on `Fin 3` with $f(x) = \sqrt{24x + 25}$.

## Formalization Notes

- **Theorem 2.3 (`main.tex:84-88`, `arXiv:2103.10516v1`) — small-deviation regime $\varepsilon \le 1/2$**:
  When quoting Roosta-Khorasani and Ascher (2015, Theorem 1), Theorem 2.3 states that for SPSD
  $\mathbf{A}$ and any $(\varepsilon, \delta) > 0$, $|\Gamma_m - \mathrm{tr}(\mathbf{A})| \le \varepsilon \mathrm{tr}(\mathbf{A})$
  holds with failure probability at most $\delta$ whenever $m \ge 6 \varepsilon^{-2} \ln(2/\delta)$,
  omitting the sub-Gaussian regime condition $\varepsilon \le 1/2$. Because a centered Rademacher
  quadratic form has a sub-gamma (sub-exponential large-deviation) tail, the purely quadratic
  threshold $6 \varepsilon^{-2} \ln(2/\delta)$ does not hold for all $\varepsilon > 0$: taking
  $d = 8$, the rank-$1$ SPSD all-ones matrix $\mathbf{A} = \mathbf{1}\mathbf{1}^T \in \mathbb{R}^{8 \times 8}$
  ($\mathrm{tr}(\mathbf{A}) = 8$), $m = 1$, $\varepsilon = 13/2$, and $\delta = 2 e^{-7}$ satisfies
  $6 \varepsilon^{-2} \ln(2/\delta) = 168/169 \le 1 = m$, while on both monochromatic Rademacher
  vectors $\mathbf{z} = \pm \mathbf{1}$ we have $|\Gamma_1 - \mathrm{tr}(\mathbf{A})| = 56 > 52 = \varepsilon \mathrm{tr}(\mathbf{A})$,
  yielding failure probability at least $2 \cdot 2^{-8} = 1/128 > 2 e^{-7} = \delta$.
  This counterexample is proved under standard Lean axioms in
  `Papers.arxiv_2103_10516.exists_posSemidef_rademacher_hutchinson_counterexample_of_gt_half`
  (`Papers/arxiv_2103_10516/HutchinsonTriangle.lean`). We formalize both the unconditional
  all-$\varepsilon > 0$ sub-gamma bound $m \ge (4\varepsilon^{-2} + 4\varepsilon^{-1})\ln(2/\delta)$
  (`Papers.arxiv_2103_10516.measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef_all_eps`)
  and the sharp $\varepsilon \le 1/2$ refinement restoring $m \ge 6\varepsilon^{-2}\ln(2/\delta)$
  (`Papers.arxiv_2103_10516.measureReal_abs_hutchinsonSampleEst_sub_trace_gt_le_delta_rademacher_posSemidef`
  and `Papers.arxiv_2103_10516.one_sub_delta_le_measureReal_abs_hutchinsonSampleEst_sub_trace_le_rademacher_posSemidef`).
- **Display-equation notation clarifications (`arXiv:2103.10516v1`)**:
  - Equation `(2.5)` (`main.tex:114`) omits $\mathbb{E}[\cdot]$ around $P_1$;
    formalized with the exact expectation telescoping identity in
    `Papers.arxiv_2103_10516.mlmc_telescoping_expectation`.
  - Equation `(2.8)` (`main.tex:128`) prints lower index $k = 0$ instead of
    $k = 1$ (matching `(2.7)` and the LHS); formalized over the consistent $L$-level index set in
    `Papers.arxiv_2103_10516.mlmcTotalCost_mlmcVarTargetSample_eq`.
  - The Section 4 single-level cost remark (`main.tex:247`) omits the $\log(2/\delta)$ factor from
    the preceding multilevel cost display `(4.7)` (`main.tex:245`); formalized with the exact
    `Real.log (2 / δ)` factor in `Papers.arxiv_2103_10516.sum_multilevelSampleAllocation_cost_one_level`.

## Scope Notes

Section 5 (*Numerical experiments*, `main.tex` lines 254–468) reports MATLAB 2020b benchmark plots
and tables on SuiteSparse and SNAP matrices (`plots/*.png`, Tables 5.1–5.5); these empirical
benchmark outputs are outside theorem proving, while every mathematical identity stated in Section 5
(the polynomial-vs-sampling spectral error splitting of Section 5.2 and the graph triangle counting
and control-variate identities of Section 5.4) is formalized in Lean 4.
