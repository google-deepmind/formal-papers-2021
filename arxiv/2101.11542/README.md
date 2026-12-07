# On Erdős's Method for Bounding the Partition Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization (under standard Lean axioms) of:

> Asaf Cohen Antonir and Asaf Shapira, *On Erdős's Method for Bounding the Partition Function*, `arXiv:2101.11542` (`arXiv math.NT (2021)`).

## Source & Attribution

- **Title**: *On Erd\H{o}s's Method for Bounding the Partition Function*
- **Author(s)**: Asaf Cohen Antonir, Asaf Shapira
- **Copyright**: Copyright © 2021 Asaf Cohen Antonir, Asaf Shapira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11542 (`arXiv:2101.11542v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Every definition, algebraic and analytic identity, recurrence, main theorem, asymptotic corollary, and concluding sharpness remark in the compiled source is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorem axioms, and zero unformalized sections. Subset-restricted partition counts $p_S(n)$ are modeled directly by `Nat.Partition.restrictedCount S n`, unrestricted partition counts $p(n)$ by `Fintype.card n.Partition`, and all paper-specific declarations live inside `namespace Papers.arxiv_2101_11542`.

For a modulus $m \ge 1$ and a set of residues $R \subseteq \{0, 1, \dots, m - 1\}$, let $A(m, R)$ be the set of positive integers $a \ge 1$ with $a \bmod m \in R$, and let $A^+(m, R) = A(m, R) \setminus R = \{a \in \mathbb{N} \mid a \ge m \text{ and } a \bmod m \in R\}$:

1. **Shifted residue-class partition upper bound (Theorem 1, ``)**: The number $p_{A^+}(n)$ (`Nat.Partition.restrictedCount (shiftedResidueParts m R) n`) of integer partitions of $n$ into summands from $A^+(m, R)$ satisfies
   $$p_{A^+}(n) \le \exp\!\left(\pi \sqrt{\frac{2 n |R|}{3 m}}\right) \quad \text{and} \quad \log p_{A^+}(n) \le \pi \sqrt{\frac{2 n |R|}{3 m}}$$
   for all $n \in \mathbb{N}$ (`restrictedCount_shiftedResidueParts_le_exp`, `log_restrictedCount_shiftedResidueParts_le_of_pos`, `log_restrictedCount_shiftedResidueParts_le`).
2. **Erdős's classical partition upper bound (`` and Footnote 2)**: Specializing Theorem 1 to $m = 1$ and $R = \{0\}$ identifies $p_{A^+}(n)$ with $p(n) = |\mathrm{Partition}(n)|$ and yields
   $$p(n) \le \exp\!\left(\pi \sqrt{\frac{2 n}{3}}\right) \quad \text{and} \quad \log p(n) \le \pi \sqrt{\frac{2 n}{3}}$$
   for all $n \in \mathbb{N}$ (`restrictedCount_shiftedResidueParts_one_zero`, `card_partition_le_exp`, `log_card_partition_le`).
3. **Nathanson's explicit and asymptotic upper bounds (``)**: Splitting $A(m, R) = R^+ \sqcup A^+(m, R)$ with $R^+ = R \setminus \{0\}$ and bounding $p_{R^+}(n') \le (n' + 1)^{|R|}$ gives the explicit upper bound
   $$p_A(n) \le (n + 1)^{|R| + 1} \exp\!\left(\pi \sqrt{\frac{2 n |R|}{3 m}}\right)$$
   and the $(1 + o(1))$ asymptotic upper bound
   $$\log p_A(n) \le (1 + E_n) \pi \sqrt{\frac{2 n |R|}{3 m}} \quad \text{with } E_n \to 0 \text{ as } n \to \infty$$
   (`restrictedCount_residueParts_le_pow_mul_exp`, `log_restrictedCount_residueParts_le_add`, `exists_tendsto_zero_log_restrictedCount_residueParts_le`, `eventually_log_restrictedCount_residueParts_le`, `eventually_restrictedCount_residueParts_le_exp`).

## Source Correspondence

| Source Location (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2101_11542.*`) |
| --- | --- |
| Sec. 1, Eq. `(1)` (``, lines 149–151) & Footnote 2 (line 163) | `restrictedCount_shiftedResidueParts_one_zero`, `card_partition_le_exp`, `log_card_partition_le` |
| Sec. 1, Eq. `(2)` (``, lines 155–157, 169–176) | `nonzeroResidues`, `restrictedCount_nonzeroResidues_le`, `restrictedCount_residueParts_eq_sum`, `restrictedCount_residueParts_le_pow_mul_exp`, `log_restrictedCount_residueParts_le_add_of_pos`, `log_restrictedCount_residueParts_le_add`, `exists_tendsto_zero_log_restrictedCount_residueParts_le`, `eventually_log_restrictedCount_residueParts_le`, `eventually_restrictedCount_residueParts_le_exp` |
| Sec. 1, Defs. of $A, A^+$ & Theorem 1 (``, lines 153, 162–167) | `residueParts`, `shiftedResidueParts`, `shiftedResidueParts_eq_diff`, `restrictedCount_shiftedResidueParts_le_exp`, `log_restrictedCount_shiftedResidueParts_le_of_pos`, `log_restrictedCount_shiftedResidueParts_le`, `intendedDomain_witness_mod_four` |
| Sec. 2, Eq. `(3)` (``, lines 186–194) | `shiftedSingleResidueParts`, `shiftedSingleResiduePartsEquiv`, `shiftedResiduePartsEquiv`, `hasSum_shiftedSingleResidue_term`, `tsum_shiftedSingleResidue_term`, `tsum_mul_pow_shiftedSingleResidueParts`, `tsum_mul_pow_shiftedResidueParts` |
| Sec. 2, Eq. `(4)` (``, lines 195–214) | `lt_exp_half_sub_exp_neg_half`, `exp_neg_div_one_sub_exp_neg_sq_eq`, `exp_neg_div_one_sub_exp_neg_sq_lt`, `hasDerivAt_shiftedResidueNum`, `shiftedResidueNum_deriv_nonpos`, `shiftedResidueNum_le`, `shiftedResidueKernel_le` |
| Sec. 2, Eq. `(5)` (``, lines 216–219) | `summable_mul_exp_neg_shiftedResidueParts`, `tsum_mul_exp_neg_shiftedResidueParts_le` |
| Sec. 2, Eq. `(6)` (``, lines 221–230) | `partitionCountExact`, `partitionCountAtLeast`, `mul_restrictedCount_eq_finsum_exact`, `sum_mul_partitionCountExact_eq_sum_atLeast`, `partitionCountAtLeast_eq_restrictedCount_sub`, `mul_restrictedCount_eq_finsum`, `mul_restrictedCount_eq_sum_filter` |
| Sec. 2, Inductive proof & Basel sum (lines 232–241) | `sqrt_sub_le`, `summable_succ_inv_sq`, `tsum_succ_inv_sq`, `restrictedCount_shiftedResidueParts_le_exp` |
| Sec. 2, Odd-parts counterexample (lines 243–248) | `oddResidueKernel_one_gt`, `exists_oddResidueKernel_gt`, `not_forall_oddResidueKernel_le` |

## Module Structure

- `Papers/arxiv_2101_11542.lean`: top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2101_11542/Defs.lean`: Section 1 and Section 2 combinatorial foundations — residue-class summand sets `residueParts`, `shiftedResidueParts`, `shiftedSingleResidueParts`, and `nonzeroResidues` with arithmetic-progression equivalences (`shiftedSingleResiduePartsEquiv`, `shiftedResiduePartsEquiv`); specialization of `Nat.Partition.restrictedCount` for finite residue bounds (`restrictedCount_nonzeroResidues_le`) and disjoint residue-class convolution (`restrictedCount_residueParts_eq_sum`); and the double-counting proof of Equation `(6)` (``), $n \cdot p_S(n) = \sum_{s \in S \cap [1, n]} s \sum_{1 \le k \le n / s} p_S(n - s k)$ (`mul_restrictedCount_eq_finsum`, `mul_restrictedCount_eq_sum_filter`).
- `Papers/arxiv_2101_11542/AnalyticEstimates.lean`: Section 2 analytic ingredients — closed-form weighted geometric series on single residue progressions (`` core); hyperbolic and exponential kernel bounds $e^{x/2} - e^{-x/2} > x$ and $e^{-x} / (1 - e^{-x})^2 < 1 / x^2$; derivative monotonicity of $(r + m) e^{-r x} - r e^{-(m + r) x}$ and the single-residue kernel bound `` (`shiftedResidueKernel_le`); the concluding counterexample showing $(e^{-x} + e^{-3x}) / (1 - e^{-2x})^2 > 1 / (2 x^2)$ at $x = 1$ (`oddResidueKernel_one_gt`, `not_forall_oddResidueKernel_le`); square-root concavity (`sqrt_sub_le`), the Basel identity $\sum_{k=1}^\infty 1 / k^2 = \pi^2 / 6$ (`tsum_succ_inv_sq`), and $\log(n + 1) / \sqrt{n} \to 0$ (`tendsto_log_add_one_div_sqrt_atTop`).
- `Papers/arxiv_2101_11542/ErdosBound.lean`: Section 1 and Section 2 main results — shifted generating-series identity `` (`tsum_mul_pow_shiftedResidueParts`), exponential moment bound `` (`tsum_mul_exp_neg_shiftedResidueParts_le`), inductive proof of Theorem 1 (``), Erdős's classical bound (``), Nathanson's explicit and $(1 + o(1))$ bounds (``), and non-degenerate multi-residue witnesses (`intendedDomain_witness_mod_four`).
