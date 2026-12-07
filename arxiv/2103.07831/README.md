# On Taylor Series of Zeros with General Base Function (`arXiv:2103.07831v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Taylor series of zeros with general base function*
- **Author(s)**: Mario DeFranco
- **Copyright**: Copyright © 2021 Mario DeFranco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07831 (`arXiv:2103.07831v1`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes 100% of the compiled mathematical definitions, lemmas, theorems,
propositions, and proofs of `main.tex` (`arXiv:2103.07831v1`,
lines 1–837 up to `\end{document}`), including unconditional proofs of all five cited Section 2.2
preliminary theorems (`\ref{fall identity}`, `\ref{Newton series}`, `\ref{t main}`,
`\ref{t deriv set}`, and `\ref{t nu}`). Every declaration resides strictly inside
`namespace Papers.arxiv_2103_07831`, carries zero `sorry`s, and depends solely on **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Four minor typographical and statement discrepancies in the compiled source are documented and
verified via explicit counterexamples and repaired theorems under standard Lean axioms in
[Formalization Notes](#formalization-notes). Section 5 of the paper lists open research directions without formal
claims and is not formalized.

## Canonical Upstream Carriers Used

- `PaperLib.Geometry.Complex.RiemannDomain`: `Complex.ExpRiemannDomain`, bridged via
  `LogSurface.equivExpRiemannDomain`.
- `PaperLib.Analysis.Analytic.PartialDeriv`: `MultiIndex` and `partialDerivVec`, underlying
  `partialDerivTuple` and `partialDerivMultiset`.
- `PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor`:
  `Complex.holomorphicTaylorCoeff` and Taylor series uniqueness.
- `TauCeti.Analysis.Complex.ImplicitFunction`:
  `TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt`, proving holomorphic
  implicit root existence (`exists_holomorphic_implicit_zero` and
  `exists_twoTerm_implicit_zero`).
- `PaperLib.Combinatorics.Enumerative.IntegerBinomial`: `Combinatorics.zChoose`,
  integer-indexed binomial coefficients underlying `taylorZeroCoeffF`.
- `TauCeti.RingTheory.Polynomial.Pochhammer` and Mathlib (`Finpartition`, `Ring.choose`,
  `descPochhammer`, `PowerSeries.{Derivative,Log,Binomial}`, `Analytic.{IteratedFDeriv,Binomial}`,
  `ForwardDiff`, `Algebra.adjoin`, `Equiv.Perm`, `Nat.multinomial`).

## Module Map

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2103_07831` (`Papers/arxiv_2103_07831.lean`) | Root | Public re-export of all nine submodules |
| `Papers/arxiv_2103_07831/LogSurface.lean` | §1 (lines 82–175) | `LogSurface` manifold, `complexExponentPoly`, `perturbedBaseFun`, `baseTaylorCoeff`, `partialDerivTuple`, `partialDerivMultiset`, `exists_holomorphic_implicit_zero` |
| `Papers/arxiv_2103_07831/Partitions.lean` | §2.1–§2.2 (lines 187–342) | `OrderedSetPartition`, `setPartitionsNat`, `setPartitionsFin`, `multisetPartOfSetPart`, `PartsEquiv`, `CompSeq`, `fallingFactorial_add`, `ringChoose_add`, `newton_series_eval` |
| `Papers/arxiv_2103_07831/DerivationIdentity.lean` | §2.2 (lines 357–367) | `derivSetLeft`, `sum_powerset_iterate_derivation_prod`, `sum_subset_Icc_iterate_derivation_prod`, `sum_powerset_iterate_powerSeries_derivative_prod` (`\ref{t deriv set}`) |
| `Papers/arxiv_2103_07831/NuIdentity.lean` | §2.2 & §3 (lines 370–421) | `sum_fallingFactorial_choose_eq_mul_sum_*` (`\ref{t nu}`), `taylorZeroCoeffF`, `taylorZeroCoeffFInt`, `hasSum_taylorZeroCoeffF`, `taylorZeroCoeffF_eq_tsum` |
| `Papers/arxiv_2103_07831/FaaDiBruno.lean` | §3 (lines 430–450, 657–664) | `partialDerivMultiset_comp`, `partialDerivMultiset_{base,cpow,perturbedBaseFun}_comp`, `implicit_zero_deriv_one_eq_neg_div`, `implicit_zero_deriv_eq` |
| `Papers/arxiv_2103_07831/ProductIdentity.lean` | §3 (lines 530–646) | `sum_orderedSetPartition_prod_taylorZeroCoeffF`, `sum_setPartitionsNat_prod_taylorZeroCoeffF`, `sum_setPartitionsFin_prod_taylorZeroCoeffF_multiset` (`\ref{t F prod}`) |
| `Papers/arxiv_2103_07831/TaylorCoeffTheorem.lean` | §3 (lines 423–526) | `partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF`, `partialDerivTuple_implicit_zero_eq_taylorZeroCoeffF`, `holomorphicTaylorCoeff_implicit_zero_eq_taylorZeroCoeffF`, `partialDerivTuple_implicit_zero_eq_tsum` (`\ref{t phi F}`) |
| `Papers/arxiv_2103_07831/Integrality.lean` | §3 (lines 649–686) | `taylorCoeffSubring`, `partialDerivMultiset_div_prod_factorial_mem`, `partialDerivTuple_div_prod_factorial_mem*`, `holomorphicTaylorCoeff_mem_adjoin_int` (`\ref{t Taylor int}`) |
| `Papers/arxiv_2103_07831/TransformRule.lean` | §1, §2.2 & §4 (lines 156–173, 343–355, 688–771) | `twoTermBaseSurface`, `exists_twoTerm_implicit_zero`, `partialDeriv*_twoTerm_implicit_zero*` (`\ref{t main}`), `MultiIndexDecompArray`, `arrayPermCount`, `partialDerivTuple_twoTerm_transform`, `eventuallyEq_pow_twoTerm_transform` (`\ref{t phi transform}`) |

## Non-Vacuity Witnesses

- `Papers.arxiv_2103_07831.exists_holomorphic_implicit_zero_witness` (`LogSurface.lean`):
  explicit implicit zero on the non-principal sheet $n = 1$ for $g(z) = z - 1$,
  $\alpha = (1, 0, 1)$, and non-integer exponent $\gamma = (1/2)$.
- `Papers.arxiv_2103_07831.implicit_zero_deriv_one_witness` (`FaaDiBruno.lean`):
  first-order implicit derivative evaluation at sheet $n = 1$.
- `Papers.arxiv_2103_07831.taylorZeroCoeffF_witness_two` (`TaylorCoeffTheorem.lean`):
  order-$2$ witness of `\ref{t phi F}` on sheet $n = 1$ for $\boldsymbol{\gamma} = (1/3, -1/2)$
  and $\mathbf{n} = (1, 1)$.
- `Papers.arxiv_2103_07831.partialDerivTuple_div_prod_factorial_mem_witness_two`
  (`Integrality.lean`): order-$2$ witness of `\ref{t Taylor int}` on sheet $n = 1$ for
  $\boldsymbol{\gamma} = (1, -2)$ and $\mathbf{n} = (1, 1)$.
- `Papers.arxiv_2103_07831.twoTerm_transform_sheet_one_witness` (`TransformRule.lean`):
  witness of the two-term transformation rule `\ref{t phi transform}` on sheet $n = 1$ in
  dimension $d = 2$ with $\beta_1 = 1/2$, $\beta_2 = 2/3$, and $\boldsymbol{\gamma} = (1/5, 1/7)$.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for detailed citations and counterexamples:

1. Denominator exponent typo $\sum_{i \ge 2} \mu_2$ vs $\sum_{i \ge 2} \mu_i$ at `main.tex:415,468`
   (`taylorZeroCoeffF_line_415_mu2_typo_counterexample`).
2. Missing $\Sigma \mathbf{n} \ge 1$ condition at $\mathbf{n} = \mathbf{0}$ in `\ref{t Taylor int}`
   at `main.tex:651–653` (`not_mem_adjoin_int_at_zero_multiIndex`).
3. Overcounting by $\mathrm{perm}(\mathbf{v})$ in `\eqref{m coefficient}` at `main.tex:752`
   (`m_coeff_line_752_perm_overcount_counterexample`).
4. Omitted $\beta_1^{-1}$ factor in the `\ref{t nu}` application at `main.tex:764`
   (`t_nu_line_764_omitted_inv_counterexample`).

This file records minor typographical and statement discrepancies encountered while formalizing
Mario DeFranco, *On Taylor series of zeros with general base function* (`arXiv:2103.07831v1`,
compiled source `main.tex`, lines 1–837). Each discrepancy is
verified on genuine mathematical objects satisfying all standing hypotheses of the paper via a
zero-`sorry` counterexample theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), paired with the exact repaired formulation used in downstream
proofs.

### 1. Typographical exponent $\sum_{i \ge 2} \mu_2$ vs $\sum_{i \ge 2} \mu_i$ in $F(x, r, a)$

- **Source location**: `main.tex`, lines 415 and 468
  (`arXiv:2103.07831v1`).
- **Discrepancy**: In the definition of $F(x, r, a)$ (line 415) and the intermediate expansion in
  the proof of Theorem `\ref{t phi F}` (line 468), the exponent of $c_1$ in the denominator is
  printed as $r + 1 + \sum_{i \ge 2} \mu_2$ (respectively $|I| - 1 + \sum_{i \ge 2} \mu_2$),
  whereas later lines in the same proof (lines 500 and 507) and Theorem `\ref{t F prod}`
  (Section 3, lines 566, 568, and 572) consistently match the summation index to the composition
  variable (`|I| - 1 + \sum_{i \ge 2} \mu_i` at line 500, `|I| - 1 + \sum_{i \ge 2} \nu_i` at
  line 507, `|w^c| + \sum_{i \ge 2} \mu_i'` at line 566, `|w| + \sum_{i \ge 2} \mu_i` at
  line 568, and `M + 1 + \sum_{i \ge 2} \nu_i` at line 572).
- **Verified counterexample (`Papers.arxiv_2103_07831.taylorZeroCoeffF_line_415_mu2_typo_counterexample`,
  `TaylorCoeffTheorem.lean`)**: For $d = 1$, $g(z) = 2(z - 1) + (z - 1)^3$,
  $\alpha = (1, 0, 0) \in L$, $\gamma = (0)$, and $I = [0, 0, 0]$, all standing hypotheses hold
  ($c_1 = 2$, $c_2 = 0$, $c_3 = 1$), and $\partial(\phi, I) = 3/8$. Under the literal exponent
  $r + 1 + \sum_{i \ge 2} \mu_2$ (whether interpreted over $2 \le i \le r + 1$ or as an infinite
  series over $i \ge 2$), the unique contributing composition $\mu_0 = e_1 + e_3 \in C(2)$ has
  $\mu_0(2) = 0$, giving $3/4 \ne 3/8$.
- **Formalized repair**: `Papers.arxiv_2103_07831.taylorZeroCoeffF` (`NuIdentity.lean`) uses
  `r + 1 + compTailSum μ`, i.e. $r + 1 + \sum_{i \ge 2} \mu_i$, under which both
  `partialDerivMultiset_implicit_zero_eq_taylorZeroCoeffF` (`TaylorCoeffTheorem.lean`) and
  `sum_orderedSetPartition_prod_taylorZeroCoeffF` (`ProductIdentity.lean`) hold unconditionally.

### 2. Missing $\Sigma \mathbf{n} \ge 1$ hypothesis at $\mathbf{n} = \mathbf{0}$ in Theorem `\ref{t Taylor int}`

- **Source location**: `main.tex`, lines 651–653
  (`arXiv:2103.07831v1`, Theorem `\ref{t Taylor int}`, `\eqref{Taylor int}`).
- **Discrepancy**: The theorem statement omits $\Sigma \mathbf{n} \ge 1$, though the proof
  (line 656) begins its induction at the base case $\Sigma \mathbf{n} = 1$. When
  $\mathbf{n} = \mathbf{0}$, the left-hand side equals $\partial_{\mathbf{0}}(\phi^1)(\mathbf{0}) / 1
  = \alpha^1$, while the right-hand side is
  $\alpha^0 \mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}] = \mathbb{Z}[(\alpha^1)^{-1}, c_1^{-1}]$,
  which need not contain $\alpha^1$.
- **Verified counterexample (`Papers.arxiv_2103_07831.not_mem_adjoin_int_at_zero_multiIndex`,
  `Integrality.lean`)**: For $d = 1$, $\alpha = (1/2, 0, 0) \in L$, $g(z) = z - 1/2$, and
  $\gamma_1 = 1$, all standing hypotheses hold ($\alpha^1 = 1/2$, $c_1 = 1$), yet at
  $\mathbf{n} = \mathbf{0}$ we have $\alpha^1 = 1/2 \notin \mathbb{Z}[2, 1] = \mathbb{Z}$.
- **Formalized repair**: `partialDerivTuple_div_prod_factorial_mem` and
  `holomorphicTaylorCoeff_mem_adjoin_int` (`Integrality.lean`) include the sharp hypothesis
  `1 ≤ ∑ i : Fin d, n i`, matching the inductive base case in the source proof.

### 3. Overcounting by $\mathrm{perm}(\mathbf{v})$ in `\eqref{m coefficient}`

- **Source location**: `main.tex`, line 752
  (`arXiv:2103.07831v1`, `\eqref{m coefficient}` inside the proof of Theorem `\ref{t phi transform}`).
- **Discrepancy**: The set $V(k, \mathbf{m})$ consists of ordered $k \times d$ arrays
  $\mathbf{v} = (v_{i,j})$ with nonzero rows summing to $\mathbf{m}$. Summing over all ordered
  $\mathbf{v} \in V(k, \mathbf{m})$ while retaining the row-permutation factor
  $\mathrm{perm}(\mathbf{v})$ counts each unordered row-multiset class $\mathrm{perm}(\mathbf{v})$
  times instead of once. Consequently, the numerical value of `\eqref{m coefficient}` differs from
  the subsequent display `\eqref{may write m coeff}` (line 760), which divides out the redundant
  permutation multiplicity when switching to $\mathrm{Parts}(I, k)$ and dividing by $k!$.
- **Verified counterexample (`Papers.arxiv_2103_07831.m_coeff_line_752_perm_overcount_counterexample`,
  `TransformRule.lean`)**: For $d = 1$, $k = 2$, $\mathbf{m} = (3)$, $I = [0, 0, 0]$,
  $\beta_1 = 1$, $\beta_2 = 1/2$, and $\gamma = (1)$, the two ordered decompositions $(1, 2)$ and
  $(2, 1)$ each carry $\mathrm{perm}(\mathbf{v}) = 2$, yielding $24 \ne 12$ between the $k = 2$
  summands of line 752 ($24$) and line 760 ($12$, where the unweighted partition sum is $6$),
  after factoring out $\alpha_2 \alpha_1^{\sum m_i \gamma_i} / \prod_i m_i!$.
- **Formalized repair**: `card_filter_partsEquiv_mul_eq_arrayPermCount` (`TransformRule.lean`)
  proves the exact orbit-counting identity relating `PartsEquiv`-equivalence classes in
  `setPartitionsFin I.length k` to `arrayPermCount` and column multinomials, and
  `partialDerivTuple_cpow_twoTerm_eq_partition_sum` reaches line 760 directly to prove Theorem
  `\ref{t phi transform}`.

### 4. Omitted factor $\beta_1^{-1}$ in the Theorem `\ref{t nu}` application at line 764

- **Source location**: `main.tex`, line 764
  (`arXiv:2103.07831v1`, inside the proof of Theorem `\ref{t phi transform}`).
- **Discrepancy**: When rewriting the falling-factorial partition sum using Theorem `\ref{t nu}`,
  line 764 writes $\sum_{i \in I} \gamma_i$ in place of $\beta_1^{-1} \sum_{i \in I} \gamma_i$
  inside the descending Pochhammer polynomial on the right-hand side; the factor $\beta_1^{-1}$ is
  restored in the next displayed formula at line 768.
- **Verified counterexample (`Papers.arxiv_2103_07831.t_nu_line_764_omitted_inv_counterexample`,
  `TransformRule.lean`)**: For $d = 1$, $k = 1$, $I = [0, 0]$, $\beta_1 = 2$, and $\gamma = (1)$,
  the left-hand side of line 764 evaluates to $1/2$ while the right-hand side without $\beta_1^{-1}$
  evaluates to $3/2$.
- **Formalized repair**: `twoTerm_transform_partition_sum_eq` (`TransformRule.lean`) applies
  `sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin` (`NuIdentity.lean`) with
  $x_m = \beta_1^{-1} \gamma_{I(m)}$, yielding the exact factor $\beta_1^{-1}$ of line 768 and
  completing the unconditional proof of Theorem `\ref{t phi transform}`.
