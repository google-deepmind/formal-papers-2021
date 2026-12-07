# Recurrent Sums and Partition Identities (`arXiv:2101.09089v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Recurrent Sums and Partition Identities* by Roudy El Haddad.

## Formalization Notes

Source: Roudy El Haddad, *Recurrent Sums and Partition Identities*, `arXiv:2101.09089`
(`arXiv:2101.09089v1`), `Recurrent_Sums.tex` (*Notes on Number
Theory and Discrete Mathematics*, 28(2), 167–199, 2022).

Throughout `arXiv:2101.09089v1`, the symbol $\mathbb{N}$ denotes the non-negative integers
$\{0, 1, 2, \dots\}$ (used explicitly for order $m = 0$ in Section 1 Eq. (3) and in the proof of
Theorem 4.7 (``) at L1507). Under that convention, two statements in
Section 4.5.2 require minor parameter adjustments.

### 1. Theorem 4.4 (``, `Recurrent_Sums.tex` L1365–1374): $p \ge 1$ required

- **Source statement**: Quantifies over all $m, p \in \mathbb{N}$ for the identity
  $$\sum_{N_m=1}^{\infty} \cdots \sum_{N_1=1}^{N_2} \frac{1}{N_m^{2p} \cdots N_1^{2p}}
  = \sum_{\sum i \cdot y_{k,i} = m} \prod_{i=1}^m \frac{1}{(y_{k,i})!\, i^{y_{k,i}}} (\zeta(2ip))^{y_{k,i}}
  = (-1)^{pm} (2\pi)^{2pm} \sum_{\sum i \cdot y_{k,i} = m} \prod_{i=1}^m \frac{(-1)^{y_{k,i}}}{(y_{k,i})!} \left(\frac{B_{2ip}}{(2i)(2ip)!}\right)^{y_{k,i}},$$
  although the section introduction (L1361) describes positive even arguments of the zeta function.
- **Discrepancy at $p = 0$**: When $p = 0$ and $m = 1$, the finite partial sums
  $\sum_{N_1=1}^n 1 / N_1^0 = n$ diverge to $+\infty$ as $n \to \infty$ and therefore do not
  converge to any real limit (whereas the right-hand side evaluates via $B_0 = 1$ to $-1/2$).
- **Counterexample in Lean**: `Papers.arxiv_2101_09089.recurrent_even_pseries_diverges_at_zero`
  and `Papers.arxiv_2101_09089.recurrent_even_pseries_not_tendsto_at_zero` in
  `Papers/arxiv_2101_09089/ZetaSeries.lean`.
- **Formalization**: Requiring $1 \le p$ ensures convergence for all $m \in \mathbb{N}$; proved
  in `Papers.arxiv_2101_09089.multipleZetaStar_replicate_even_eq_partition_zeta` and
  `Papers.arxiv_2101_09089.multipleZetaStar_replicate_even_eq_partition_bernoulli`.

### 2. Corollary 4.4 (unlabeled in `.tex`, `Recurrent_Sums.tex` L1451–1460): typographical factor $p$ on the left-hand side

- **Source statement**: States, for any $m \in \mathbb{N}$,
  $$\sum_{\sum i \cdot y_{k,i} = m} \prod_{i=1}^m \frac{(-1)^{y_{k,i}}}{(y_{k,i})!} \left(\frac{B_{2ip}}{(2i)(2ip)!}\right)^{y_{k,i}}
  = \left(\frac{1}{2^{2m-1}} - 1\right) \frac{B_{2m}}{(2m)!},$$
  while the accompanying proof (L1458–1460) substitutes $p = 1$ into Theorem 4.4
  (``) and equates it with Theorem 4.5 (``).
- **Discrepancy for $p \ne 1$**: Retaining $p$ as a free parameter fails already at $m = 1, p = 2$,
  where the left-hand side is $-B_4 / (2 \cdot 4!) = \frac{1}{1440}$ and the right-hand side is
  $(\frac{1}{2} - 1) B_2 / 2! = -\frac{1}{24}$.
- **Counterexample in Lean**:
  `Papers.arxiv_2101_09089.sum_partition_bernoulli_even_free_p_counterexample` in
  `Papers/arxiv_2101_09089/ZetaSeries.lean`.
- **Formalization**: Setting $p = 1$ in the left-hand summand yields an identity valid for all
  $m \in \mathbb{N}$ (using integer powers $2^{2m - 1}$ at $m = 0$), proved in
  `Papers.arxiv_2101_09089.sum_partition_bernoulli_even`.

## Source & Attribution

- **Title**: *Recurrent Sums and Partition Identities*
- **Author(s)**: Roudy El Haddad
- **Copyright**: Copyright © 2021 Roudy El Haddad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09089 (`arXiv:2101.09089`, version `arXiv:2101.09089v1`); DOI: https://doi.org/10.7546/nntdm.2022.28.2.167-199; *Notes on Number Theory and Discrete Mathematics*, 28(2), 167–199 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and worked mathematical example in
`arXiv:2101.09089v1` is formalized inside `namespace Papers.arxiv_2101_09089` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems
or unproved conjecture hypotheses. Two minor parameter discrepancies in Section 4.5.2 (requiring
$1 \le p$ for convergence in Theorem 4.4 (``), and setting $p = 1$ in
Corollary 4.4) are documented with verified counterexamples and adjusted formulations in
`## Formalization Notes`.

## Shared Mathematical Carriers

Statements are formulated on canonical upstream carriers:

- Integer partitions: `Nat.Partition m` (`Mathlib.Combinatorics.Enumerative.Partition.Basic`)
- Unsigned Stirling numbers of the first kind: `Nat.stirlingFirst` (`Mathlib.Combinatorics.Enumerative.Stirling`)
- Incomplete and complete exponential Bell polynomials: `Combinatorics.incompleteBellPoly` and `Combinatorics.completeBellPoly` (`PaperLib.Combinatorics.Enumerative.ExponentialBell`)
- Finite set partitions and symmetric groups: `Finpartition` (`Mathlib.Order.Partition.Finpartition`) and `Equiv.Perm (Fin m)` (`Mathlib.Data.Fintype.Perm`)
- Bernoulli numbers and Riemann zeta function: `bernoulli` (`Mathlib.NumberTheory.Bernoulli`) and `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`)
- Multiple harmonic star sums and multiple zeta star values: `MultipleZeta.unsignedHarmonicStar` and `MultipleZeta.multipleZetaStar` (`PaperLib.NumberTheory.MultipleZeta.Basic`, `MultipleHarmonic`, `EulerSum`, `EvenTwoProduct`)

## Module Map

- `Papers/arxiv_2101_09089.lean`: top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2101_09089/Defs.lean`: Section 1 (`recurrentSum`, `sameRecurrentSum`, `recurrentSum_eq_sum_monotone`, `invRecurrentSum`, `outerRecurrentSum`, `hornerVariation`, `hornerVariationFrom`) and Section 4.1 (`partitionEquivMultiplicityVec`).
- `Papers/arxiv_2101_09089/Variation.lean`: Section 2 upper-bound variation formulas (`recurrentSum_succ_succ_top`, `recurrentSum_variation`, `sameRecurrentSum_variation`, `recurrentSum_eq_hornerVariation`, `recurrentSum_variation_from`, `recurrentSum_eq_hornerVariationFrom`, and specializations).
- `Papers/arxiv_2101_09089/Inversion.lean`: Section 3 summation-order inversion formulas (`sum_Icc_mul_sum_Icc_comm`, `recurrentSum_eq_invRecurrentSum`, `recurrentSum_pull_innermost`, `recurrentSum_partial_inversion`, `recurrentSum_pull_innermost_to`, and equal-sequence corollaries).
- `Papers/arxiv_2101_09089/PartitionIdentities.lean`: Section 4.2 part-size bounds (`partition_part_lt_of_card_eq`), Stirling–Bell evaluations (`incompleteBellPoly_factorial_eq_stirlingFirst`, `sum_partition_weight_card_eq`, `sum_partition_weight`), binomial-shifted partition identities (`sum_partition_choose_weight_card_eq`, `sum_partition_choose_weight`), and Bell-polynomial power-sum representations (`partition_sum_eq_sum_incompleteBellPoly`, `partition_sum_eq_completeBellPoly`).
- `Papers/arxiv_2101_09089/Reduction.lean`: Sections 4.2–4.3 equal-sequence Reduction Theorem (`reduction_theorem`, `reduction_theorem_one`), binomial-coefficient partition identity (`sum_partition_choose_formula` and $n = 1, 2, 3$ specializations), and explicit formulas for orders $m = 1, 2, 3, 4$ (`sameRecurrentSum_one_reduction` through `sameRecurrentSum_four_reduction`).
- `Papers/arxiv_2101_09089/GeneralReduction.lean`: Section 4.4 set-partition multiplicity count (`card_finpartition_with_shape`), fiber-partition isotropy and cycle-refinement identity (`sum_finpartition_le_fiberPartition_eq_card_isotropy`), the General Reduction Theorem (`general_reduction_theorem`, `general_reduction_grouped`, `general_reduction_weighted_avg`, `general_reduction_same_seq`), and explicit expansions for $m = 2, 3$ (`general_reduction_two`, `general_reduction_three_expanded`).
- `Papers/arxiv_2101_09089/Faulhaber.lean`: Section 4.5.1 Faulhaber's formula (`faulhaber_formula`, `faulhaber_formula_div`), the recurrent Faulhaber formula (`recurrent_faulhaber_powerSum`, `recurrent_faulhaber_bernoulli`, `recurrent_faulhaber_bernoulli_div`), $p = 1$ corollary, and closed-form polynomial evaluations for $m = 2, 3$.
- `Papers/arxiv_2101_09089/ZetaSeries.lean`: Section 4.5.2 recurrent even $p$-series (`multipleZetaStar_replicate_even_eq_partition_zeta`, `multipleZetaStar_replicate_even_eq_partition_bernoulli`), even zeta evaluations $\zeta(2)$ through $\zeta(16)$, closed-form $\zeta^\star(\{2\}^m)$ identities (`multipleZetaStar_replicate_two_eq_zeta`, `multipleZetaStar_replicate_two_eq_bernoulli`), Bernoulli partition identity (`sum_partition_bernoulli_even`), limit $\lim_{m \to \infty} \zeta^\star(\{2\}^m) = 2$ (`tendsto_multipleZetaStar_replicate_two`), $m = 4$ expansion, divergence of $\sum_{m=0}^\infty \zeta^\star(\{2\}^m)$ (`tendsto_sum_multipleZetaStar_replicate_two_atTop`, `not_summable_multipleZetaStar_replicate_two`), and statement-discrepancy counterexamples.
