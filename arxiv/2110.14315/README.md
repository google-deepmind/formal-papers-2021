# An exact, unconditional, nuisance-agnostic test for contingency tables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, exact recurrences, normalization identities, p-value constructions, and Monte Carlo simplex-spacing properties from Miguel Araujo-Voces and Víctor Quesada, *An exact, unconditional, nuisance-agnostic test for contingency tables* (`arXiv:2110.14315v1`, `mtest.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`mtest.tex`, `arXiv:2110.14315v1`) during formalization in Lean 4, together with the verified counterexamples and amended statements.

### 1. General $d \times m$ Boundary Probability (Supplementary Material, Proof 3)

- **Source location**: `mtest.tex`, Supplementary Material, subsection *Proofs*, Proof 3, lines 255–260 (`arXiv:2110.14315v1`).
- **Compiled statement**: For a $d \times m$ contingency table ($d \ge 1$) with column marginals $n_1, \dots, n_m \in \mathbb{N}$, zero counts in rows $1, \dots, d - 1$, and counts $n_1, \dots, n_m$ in row $d$, Proof 3 states:
  $$P\begin{pmatrix} 0 & \cdots & 0 \\ \vdots & \ddots & \vdots \\ 0 & \cdots & 0 \\ n_1 & \cdots & n_m \end{pmatrix} = \frac{(d - 1)!}{1 + \sum_{i=1}^m n_i}.$$
- **Note**: Let $N = \sum_{j=1}^m n_j$. Evaluating the $(d - 1)$-fold iterated simplex integral in line 258 requires $(d - 1)$ successive integrations of $l_{d-1}^N$ over $0 \le l_{d-1} \le l_{d-2} \le \cdots \le l_1 \le 1$:
  $$\int_0^1 \int_0^{l_1} \cdots \int_0^{l_{d-2}} l_{d-1}^N \, dl_{d-1} \cdots dl_2 \, dl_1 = \frac{1}{(N + 1)(N + 2)\cdots(N + d - 1)} = \frac{N!}{(N + d - 1)!}.$$
  Line 259 divides only by $1 + N$ (treating the outer $d - 2$ integrals as endpoint evaluations rather than repeated integrations). The stated formula agrees with the exact value when $d = 2$ (recovering Proof 1), but fails for $d \ge 3$ whenever $N \ge 1$ (and exceeds $1$ for $d \ge 4, N = 1$, as well as for all $d \ge 3, N = 0$ where the claimed value $(d - 1)! \ge 2$ exceeds $1$).
- **Counterexample**: Take $d = 3$ (`d + 1 = 3` rows, so `d = 2` in 0-indexed notation), $m = 1$, and $n_1 = 1$, corresponding to the $3 \times 1$ contingency table $\begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix}$. Under the definition in line 219–220,
  $$P\begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix} = 2! \int_0^1 \int_0^{l_1} l_2 \, dl_2 \, dl_1 = \frac{1}{3},$$
  whereas $\frac{(3 - 1)!}{1 + 1} = 1 \ne \frac{1}{3}$. This counterexample is formalized in `Papers.arxiv_2110_14315.erratum_proof3_counterexample` (`Papers/arxiv_2110_14315/GeneralTable.lean`).
- **Formalized statement**: For all $d_{\mathrm{rows}} = d + 1 \ge 1$ and column marginals $n_1, \dots, n_m \in \mathbb{N}$ with $N = \sum_{j=1}^m n_j$,
  $$P\begin{pmatrix} 0 & \cdots & 0 \\ \vdots & \ddots & \vdots \\ 0 & \cdots & 0 \\ n_1 & \cdots & n_m \end{pmatrix} = \frac{(d_{\mathrm{rows}} - 1)! \, N!}{(d_{\mathrm{rows}} - 1 + N)!} = \binom{d_{\mathrm{rows}} - 1 + N}{d_{\mathrm{rows}} - 1}^{-1}.$$
  Formalized in `Papers.arxiv_2110_14315.twoSidedDByMProb_allLastRowTable` and `Papers.arxiv_2110_14315.twoSidedDByMProb_allLastRowTable_eq_inv_choose` (`Papers/arxiv_2110_14315/GeneralTable.lean`).

### 2. Minor Typographical Notes in Intermediate Expressions

- **Simplex integration limits before change of variables (Supplementary Material, *Definitions*, lines 212–213)**: In the $(\theta_1, \dots, \theta_{d-1})$ coordinates on the simplex $\theta_i \ge 0$, $\sum_{i=1}^{d-1} \theta_i \le 1$, the integration bounds for $\theta_k$ ($2 \le k \le d - 1$) are $\int_0^{1 - \sum_{r=1}^{k-1} \theta_r}$, rather than $\int_{1 - \sum_{r=1}^{k-1} \theta_r}^1$ as typeset in lines 212–213. Under the substitution $l_i = 1 - \sum_{r=1}^i \theta_r$ in line 216, the subsequent display in lines 219–220 has the exact limits $\int_0^1 \cdots \int_0^{l_1} \cdots \int_0^{l_{d-2}}$, which we formalize directly.
- **Dummy summation index in Proof 2 (line 250)**: Line 250 typesets `(1 + s_i)\ssum{f_j}` in the penultimate intermediate expression; the theorem statement at line 100 and line 236 has the exact denominator `(s_j + 1)\ssum{f_i}`, formalized in `Papers.arxiv_2110_14315.twoSidedTwoByMProb_step`.

## Source & Attribution

- **Title**: *An exact, unconditional, nuisance-agnostic test for contingency tables*
- **Author(s)**: Miguel Araujo-Voces, Víctor Quesada
- **Copyright**: Copyright © 2021 Miguel Araujo-Voces, Víctor Quesada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.14315 (`arXiv:2110.14315v1`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2110_14315` and are exported through `Papers/arxiv_2110_14315.lean`:

- `Papers/arxiv_2110_14315/TwoByM.lean`: Two-sided $2 \times m$ m-test model (`twoSidedTwoByMCondProb`, `twoSidedTwoByMProb`), closed-form Euler beta and factorial evaluations (`twoSidedTwoByMProb_eq_beta`, Note 5.3; `twoSidedTwoByMProb_eq_factorial`), base boundary value (`twoSidedTwoByMProb_zero_left`, Proof 1), iterative recurrence (`twoSidedTwoByMProb_step`, Proof 2, Note 2.1), and normalization over fixed column marginals (`sum_twoSidedTwoByMProb_eq_one`).
- `Papers/arxiv_2110_14315/OneSided.lean`: One-sided $2 \times 2$ m-test unnormalized and normalized probabilities (`oneSidedTwoByTwoProb`, `oneSidedTwoByTwoNormProb`), regularized incomplete beta representation (`oneSidedTwoByTwoProb_eq_integral_regularizedIncompleteBeta`), boundary value (`oneSidedTwoByTwoProb_zero_right`, Proof 5), both iterative recurrences (`oneSidedTwoByTwoProb_step_left`, `oneSidedTwoByTwoProb_step_right`, Proofs 6–7, Notes 6.3 and 7.4), grid monotonicity (`oneSidedTwoByTwoProb_mono_grid`), and normalization (`sum_oneSidedTwoByTwoNormProb_eq_one`).
- `Papers/arxiv_2110_14315/GeneralTable.lean`: Iterated simplex integral (`iteratedSimplexIntegral`, closed form `iteratedSimplexIntegral_eq`), general $(d + 1) \times m$ two-sided m-test probability (`twoSidedDByMProb`), row/column permutation invariances, $2 \times m$ specialization (`twoSidedDByMProb_two_rows`), corrected all-in-last-row boundary formula (`twoSidedDByMProb_allLastRowTable`, repairing Proof 3) together with an explicit $3 \times 1$ counterexample (`erratum_proof3_counterexample`), row-shift recurrences (`twoSidedDByMProb_step_rows01`, `twoSidedDByMProb_step_rows`, Proof 4, Note 4.2), and normalization (`sum_twoSidedDByMProb_eq_one`).
- `Papers/arxiv_2110_14315/PValues.lean`: Exact two-sided $2 \times m$, two-sided $(d + 1) \times m$, and one-sided $2 \times 2$ p-value definitions (`twoSidedTwoByMPValue`, `twoSidedDByMPValue`, `oneSidedTwoByTwoPValue`), positivity and unit-interval bounds, corner evaluation (`oneSidedTwoByTwoPValue_zero_right`), and the sorted-uniform simplex-spacing construction (`sortedUniformSpacings_mem_stdSimplex`) used in the paper's Monte Carlo procedure.

## Mathematical Scope

This formalization covers all analytical definitions, recurrence relations, normalization theorems, exact p-value definitions, and Monte Carlo probability-simplex constructions in `arXiv:2110.14315v1`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Software engineering details of the R/`Rcpp` implementation and empirical simulation benchmarks (Sections "Implementation", "Test power", and Figure 2) are outside the mathematical scope of formal proof. See [Formalization Notes](#formalization-notes) for the statement discrepancy resolved in Supplementary Material Proof 3.
