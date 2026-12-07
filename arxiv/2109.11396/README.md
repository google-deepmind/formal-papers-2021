# On the maximum of the weighted binomial sum $2^{-r}\sum_{i=0}^r\binom{m}{i}$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of S. P. Glasby and G. R. Paseman, *"On the maximum of the weighted binomial sum $2^{-r}\sum_{i=0}^r\binom{m}{i}$"*.

## Formalization Notes

1. **Inverted intermediate inequality in the proof of Theorem 2 (`main.tex`, lines 1023–1031)**:
   In Section 5 (`arXiv:2109.11396v2`), for $m = 3r_0 - k$ with $k \in \{1, 2\}$ and $r_0 \ge 1$, the source writes
   $$\binom{m}{r_0 - 1} = \binom{3r_0 - k}{r_0 - 1} = \frac{3r_0 - k}{2r_0 - k + 1}\binom{3r_0 - k - 1}{r_0 - 1} = \left(\frac{3}{2} + \frac{k - 3}{2(2r_0 - k + 1)}\right)\binom{3r_0 - k - 1}{r_0 - 1} > \frac{3}{2}\binom{3r_0 - k - 1}{r_0 - 1}$$
   and deduces $\binom{m}{r_0 - 1} \ge \left(\frac{3}{2}\right)^{3-k}\binom{3r_0 - 3}{r_0 - 1}$ for $k \in \{1, 2, 3\}$ and $r_0 \ge 1$. Because $k - 3 < 0$ for $k \in \{1, 2\}$ while $2(2r_0 - k + 1) > 0$ for all $r_0 \ge 1$, the correction term $\frac{k - 3}{2(2r_0 - k + 1)}$ is strictly negative. Thus the strict inequality holds in the opposite direction:
   $$\binom{m}{r_0 - 1} < \frac{3}{2}\binom{m - 1}{r_0 - 1} \qquad (k \in \{1, 2\},\; r_0 \ge 1),$$
   and the deduced lower bound $\binom{m}{r_0 - 1} \ge \left(\frac{3}{2}\right)^{3-k}\binom{3r_0 - 3}{r_0 - 1}$ fails strictly in the opposite direction for all $k \in \{1, 2\}$ and $r_0 \ge 1$ (e.g., at $m = 5$, $r_0 = 2$, $k = 1$, where $m \notin \{0, 1, 3, 6, 9, 12\}$ and $\binom{5}{1} = 5 < \frac{27}{4} = (3/2)^2 \binom{3}{1}$).

   - **Formalized counterexample and reversals**: `Papers.arxiv_2109_11396.source_proof_step_counterexample`, `Papers.arxiv_2109_11396.choose_rZero_sub_one_lt_step`, and `Papers.arxiv_2109_11396.choose_rZero_sub_one_lt_pow_mul` in [`Bounds.lean`](Papers/arxiv_2109_11396/Bounds.lean).
   - **Amended proof of Eq. (2)**: The theorem statement Eq. (2) remains true as stated, because for fixed $k \in \{1, 2, 3\}$ the correction factor $(1 + O(1/r_0))$ absorbs the $O(1/r_0)$ gap between the exact ratio and $3/2$. The repaired lower asymptotic is proved via $\binom{m}{r_0 + 1} / \left(4 \left(\frac{3}{2}\right)^{3-k} \binom{3(r_0 - 1)}{r_0 - 1}\right) \to 1$ (`tendsto_choose_rZero_succ_div_four_mul_pow`) and directly via comparison with $\binom{3r_0}{r_0}$ (`tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow` in [`Bounds.lean`](Papers/arxiv_2109_11396/Bounds.lean) and `tendsto_weightedBinomSum_rZero_mul_sqrt_mul_pow` in [`Main.lean`](Papers/arxiv_2109_11396/Main.lean)).

### Typographical Notes

- In the proof of Lemma 9(b) (`main.tex`, line 731), the boundary case $k = i - 1$ is printed as "$a_{i-1,i} = -\binom{i+4}{2} < -\binom{i+2}{2} = b_{i,i-1} < 0$" instead of $a_{i,i-1} = -\binom{i+4}{2} < -\binom{i+1}{2} = b_{i,i-1} < 0$; the intended inequality holds for all $i \ge 2$ (`polyA_coeff_le_of_odd` in [`PolynomialCoeff.lean`](Papers/arxiv_2109_11396/PolynomialCoeff.lean)).

## Source & Attribution

- **Title**: *On the Maximum of the Weighted Binomial Sum $2^{-r}\sum_{i=0}^r\binom{m}{i}$*
- **Authors**: S. P. Glasby and G. R. Paseman
- **Copyright Notice**: Original paper copyright © 2021–2022 S. P. Glasby and G. R. Paseman (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: [arXiv:2109.11396v2](https://arxiv.org/abs/2109.11396) (`arXiv:2109.11396v2`, updated 2022-03-06); published in *The Electronic Journal of Combinatorics* (2022-04-01), DOI [https://doi.org/10.37236/10751](https://doi.org/10.37236/10751).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the licensed material is offered as-is and as-available without representations or warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2109_11396/*.lean` and `Papers/arxiv_2109_11396/README.md`) is an AI-generated adaptation that translates the mathematical definitions, lemmas, theorems, tables, and proofs from the source LaTeX into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, numerical tables, intermediate lemmas, main maximality and uniqueness theorems, and optimal asymptotic bounds across Sections 1–5 of the compiled source (`main.tex`, `arXiv:2109.11396v2`) are formalized unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2109_11396` (entry point [`Main.lean`](Papers/arxiv_2109_11396/Main.lean)).

The formalization establishes all compiled theorems unconditionally, including:
- Global maximality at $r_0(m) = \lfloor m/3 \rfloor + 1$ for $m \notin \{0, 3, 6, 9, 12\}$ and uniqueness for $m \notin \{0, 1, 3, 6, 9, 12\}$ (Theorem 1), along with the $m = 1$ tie $f_1(0) = f_1(1) = 1$ and the unique maximum at $r_0(m) - 1$ for $m \in \{0, 3, 6, 9, 12\}$;
- Strict increase on $\{0, \dots, r_0\}$ for $m \notin \{0, 1, 3, 6, 9, 12\}$ (Theorem 6) and strict decrease on $\{r_0, \dots, m\}$ for $m \ge 2$ (Theorem 8);
- The normalized prefix-sum limit $\lim_{s \to \infty} \sum_{i=0}^s \binom{3s}{i} / \binom{3s}{s} = 2$ (Remark 7);
- Optimal explicit bounds and exact asymptotics $f_m(r_0) < \frac{3}{\sqrt{\pi m}} (3/2)^m$ and $\lim_{m \to \infty} f_m(r_0) \sqrt{m} (2/3)^m = 3 / \sqrt{\pi}$ (Theorem 2). The asymptotic lower-bound proof repairs an inverted intermediate inequality in the source proof (`main.tex`, lines 1023–1031; see `## Formalization Notes`).

## Source-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Section 2 (Lemma 4 defs, Eqs. (3)–(5)) | [`Basic.lean`](Papers/arxiv_2109_11396/Basic.lean) | `rZero`, `binomPrefixSum`, `weightedBinomSum`, `prefixRatio`, `chooseRatio`, `ratioX`, `tailSumS`, `headSumT` |
| Section 2 (Lemmas 3, 4, 5), Table 2 | [`Unimodality.lean`](Papers/arxiv_2109_11396/Unimodality.lean) | `weightedBinomSum_lt_succ_iff`, `binomPrefixSum_lt_choose_succ_of_le`, `weightedBinomSum_succ_lt_iff`, `choose_succ_lt_binomPrefixSum_pred_of_le`, `chooseRatio_lt_prefixRatio`, `prefixRatio_succ_lt`, `existsUnique_turningIndex`, `weightedBinomSum_unimodal_exists`, `weightedBinomSum_strictMonoOn_rZero_sub_one`, `sum_choose_sub_gt_iff_headSumT_gt`, `binomPrefixSum_lt_iff_tailSumS_lt`, `table_rZero_values` |
| Section 4 (Eq. (6), (Ra), (Rb), Lemma 9) | [`PolynomialCoeff.lean`](Papers/arxiv_2109_11396/PolynomialCoeff.lean) | `polyB`, `polyA`, `polyB_coeff_pred`, `polyA_coeff_pred`, `polyA_coeff_le_of_even`, `polyA_coeff_le_of_odd`, `polyA_coeff_neg`, `polyB_eval_nat_pos`, `polyA_eval_lt`, `polyA_eval_nat_neg` |
| Table 1 ($6 \le m \le 15$), Section 2 small-$m$ claims, Section 3 (Theorem 6, Remark 7 upper bound) | [`Increasing.lean`](Papers/arxiv_2109_11396/Increasing.lean) | `natFloor_weightedBinomSum_eq`, `intFloor_weightedBinomSum_eq`, `table_data_floors`, `weightedBinomSum_rZero_lt_pred_of_mem`, `weightedBinomSum_one_tie`, `binomPrefixSum_three_mul_lt_choose_succ`, `weightedBinomSum_rZero_sub_one_lt_rZero`, `weightedBinomSum_strictMonoOn_rZero`, `choose_three_mul_succ_eq`, `binomPrefixSum_three_mul_div_choose_lt`, `binomPrefixSum_three_mul_div_choose_lt_two` |
| Section 4 (Lemma 10, Theorem 8) | [`Decreasing.lean`](Papers/arxiv_2109_11396/Decreasing.lean) | `sum_Icc_sub_gt_choose_succ`, `choose_three_mul_pred_succ_lt_binomPrefixSum`, `weightedBinomSum_rZero_succ_lt`, `weightedBinomSum_strictAntiOn_rZero` |
| Section 5 (Eq. (8), Eq. (9)) | [`Stirling.lean`](Papers/arxiv_2109_11396/Stirling.lean) | `binaryEntropyConst`, `binaryEntropyConst_eq_exp_binEntropy`, `choose_lt_binaryEntropy_div_sqrt_mul_exp`, `choose_lt_binaryEntropy_div_sqrt`, `binaryEntropy_div_sqrt_mul_exp_lt_choose`, `abs_choose_div_binaryEntropy_sub_one_lt`, `ash_choose_bounds`, `stirling_choose_isBigO_of_mul_eq`, `stirling_choose_tendsto`, `stirling_choose_isEquivalent`, `stirling_choose_isBigO` |
| Section 5 ($p=1/3$ constants, algebraic steps for Theorem 2, step counterexample) | [`Bounds.lean`](Papers/arxiv_2109_11396/Bounds.lean) | `binaryEntropyConst_one_third`, `choose_rZero_succ_eq`, `lower_bound_of_weightedBinomSum_succ_lt`, `two_div_two_pow_mul_choose_lt`, `tendsto_choose_rZero_succ_div_four_mul_pow`, `tendsto_choose_rZero_succ_div_two_pow_mul_sqrt_mul_pow`, `source_proof_step_counterexample`, `choose_rZero_sub_one_lt_step`, `choose_rZero_sub_one_lt_pow_mul` |
| Section 1 Theorems 1 & 2, Remark 7 lower bound & limit | [`Main.lean`](Papers/arxiv_2109_11396/Main.lean) | `weightedBinomSum_lt_rZero_of_ne`, `weightedBinomSum_le_rZero`, `max_weightedBinomSum_eq_rZero`, `weightedBinomSum_lt_rZero_sub_one_of_mem`, `weightedBinomSum_le_rZero_sub_one_of_mem`, `binomPrefixSum_three_mul_div_choose_gt`, `tendsto_binomPrefixSum_three_mul_div_choose`, `weightedBinomSum_rZero_bounds`, `weightedBinomSum_rZero_lt_three_div_sqrt`, `tendsto_weightedBinomSum_rZero_mul_sqrt_mul_pow`, `weightedBinomSum_rZero_optimal_bounds` |
