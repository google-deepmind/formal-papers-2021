# Formalization of `arXiv:2103.14478v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of H. V. Dedania and J. G. Patel, *"The Operator norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$"* (`arXiv:2103.14478v1`, `Latest_Draft_HVD+JGP.tex`).

## Formalization Notes

The notes below record statement and calculation discrepancies identified in `Latest_Draft_HVD+JGP.tex` (`arXiv:2103.14478v1`, H. V. Dedania and J. G. Patel, *"The Operator norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$"*) during formalization, together with their Lean 4 counterexamples and amended formulations.

### 1. Witness choice $r = 1/2$ in the Solution to Example 2.6 on $\mathbb{N}_\wedge$ (lines 217–221)

- **Source statement**: In the Solution to Example 2.6, to show that the weight $\omega$ on $\mathbb{N}_\wedge = (\mathbb{N}_+, \min)$ fails the F-property on $F = \{1, 3\}$, lines 217–221 take $r = 1/2$, asserting $r \widetilde{\omega}_1(1) > 2$ and $\omega(3 \wedge 4)/\omega(4) = 8$.
- **Note**: With $\widetilde{\omega}_1(1) = 4$ (`nextWeight_minExWeight_one`) and $\widetilde{\omega}_1(3) = 32$ (`nextWeight_minExWeight_three`), at $r = 1/2$ and $s = 4$ one actually has
  $$r \widetilde{\omega}_1(1) = \frac{1}{2} \cdot 4 = 2 = \frac{4}{2} = \frac{\omega(1 \wedge 4)}{\omega(4)} \quad\text{and}\quad r \widetilde{\omega}_1(3) = \frac{1}{2} \cdot 32 = 16 \le 32 = \frac{64}{2} = \frac{\omega(3 \wedge 4)}{\omega(4)},$$
  so $s = 4$ satisfies both inequalities for $r = 1/2$. Choosing $r = 3/4 \in (0, 1)$ gives $r \widetilde{\omega}_1(1) = 3$ and $r \widetilde{\omega}_1(3) = 24$, which has no common witness $s \in \mathbb{N}_+$ and refutes the F-property.
- **Lean formalization**: `Papers.arxiv_2103_14478.minExWeight_half_witness` (verifying $s = 4$ succeeds for $r = 1/2$) and `Papers.arxiv_2103_14478.not_hasFProperty_minExWeight` (proving `¬ HasFProperty minExWeight` via $r = 3/4$).

### 2. Operator-norm calculation for $\delta_1 + \delta_3$ in the Solution to Example 2.6 on $\mathbb{N}_\wedge$ (lines 225–231)

- **Source statement**: In the Solution to Example 2.6 (lines 225–231), the solution bounds $\|(\delta_1 + \delta_3) * f\|_\omega \le 11$ for all $f \in \ell^1(\mathbb{N}_\wedge, \omega)$ with $\|f\|_\omega \le 1$, concluding $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} \le 11 < 36 = \|\delta_1 + \delta_3\|_{\widetilde{\omega}_1}$.
- **Note**: While the coordinate-$1$ expansion in line 225 is exact ($f(1) + \sum_{n=1}^\infty f(n)$, since $1 \wedge n = 1$ for all $n \ge 1$ and $3 \wedge 1 = 1$), the final bounding step at lines 228–229 bounds $\sum_{n=3}^\infty |f(n)| \omega(3)$ by $\|f\|_\omega$, which fails at $n = 4$ because $\omega(3) = 64 > 2 = \omega(4)$. Evaluating at $f = \frac{1}{2}\delta_4$ gives $\|f\|_\omega = 1$ and $\|(\delta_1 + \delta_3) * f\|_\omega = \frac{1}{2}(\omega(1) + \omega(3)) = 34 > 11$. The strict inequality $\|\delta_1 + \delta_3\|_{\omega\mathrm{op}} < \|\delta_1 + \delta_3\|_{\widetilde{\omega}_1}$ remains true with exact values $34 < 36$.
- **Lean formalization**: `Papers.arxiv_2103_14478.minExElement_opNorm_gt_eleven`, `Papers.arxiv_2103_14478.minExElement_opNorm_eq` (`= 34`), and `Papers.arxiv_2103_14478.minExElement_opNorm_lt_nextWeight` (`34 < 36`).

### 3. Missing F-property / $\liminf$ condition in Corollary 2.7(ii) (lines 239, 252–254)

- **Source statement**: Corollary 2.7(ii) states that if $S$ is a dense subsemigroup of $(0, \infty)$ and $\omega$ is a weight on $S$ satisfying $\omega(s) \le \limsup_{t \to 0^+} \frac{\omega(s+t)}{\omega(t)}$ for all $s \in S$, then $\widetilde{\omega}_1 = \omega$ and $\|\cdot\|_\omega$ is a regular norm on $\ell^1(S, \omega)$.
- **Note**: The proof correctly deduces $\widetilde{\omega}_1 = \omega$ (`nextWeight_eq_of_le_limsup`), so $\|f\|_{\omega\mathrm{op}} = \|f\|_{\widetilde{\omega}_1}$ would yield regularity *provided* $\omega$ satisfies the F-property (Theorem 2.5(iii)). However, $\omega(s) \le \limsup_{t \to 0^+} \omega(s+t)/\omega(t)$ alone does not imply the F-property or regularity: on $S = (0, \infty)$, selecting four $\mathbb{Q}$-linearly independent positive reals $e_1, e_2, e_3, e_4$ gives a $\{1, 2, 4\}$-valued semigroup weight $\omega$ satisfying $\omega(s) \le \limsup_{t \to 0^+} \omega(s+t)/\omega(t)$ and $\widetilde{\omega}_1 = \omega$ everywhere, yet failing the F-property and having $\|\delta_{e_1} + \delta_{e_2}\|_{\omega\mathrm{op}} \le 6 < 8 = \|\delta_{e_1} + \delta_{e_2}\|_\omega$. Regularity holds when $\omega$ additionally satisfies `HasFProperty` or when $\limsup$ is strengthened to $\liminf$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2103_14478.cor20_ii_counterexample`.
  - Amended theorems: `Papers.arxiv_2103_14478.regularNormedAlgebra_of_le_limsup_of_hasFProperty` and `Papers.arxiv_2103_14478.regularNormedAlgebra_of_le_liminf`.

### 4. Norm evaluations for $\sum_{k=1}^n \delta_{x_k}/\omega(x_k)$ in Theorem 2.8 (line 264)

- **Source statement**: In the proof that $\ell^p(X, \omega)$ is not regular when $X$ is infinite, line 264 defines $f_n = \sum_{k=1}^n \frac{\delta_k}{\omega(k)}$ and writes $\|f_n\|_{p\omega\mathrm{op}} = \|f_n\|_\infty = 1$ and $\|f_n\|_{p\omega} = n$ for each $n \in \mathbb{N}$.
- **Note**: For distinct points $x_1, \dots, x_n \in X$,
  $$\|f_n\|_{p\omega} = \left(\sum_{k=1}^n \left(\omega(x_k) \cdot \frac{1}{\omega(x_k)}\right)^p\right)^{1/p} = n^{1/p} < n \quad (p > 1,\; n \ge 2),$$
  and $\|f_n\|_{p\omega\mathrm{op}} = \|f_n\|_\infty = \max_{1 \le k \le n} \omega(x_k)^{-1} \le 1$ (strictly less than $1$ whenever $\omega(x_k) > 1$ for all $1 \le k \le n$). Since $1 \le p < \infty$, one still has $\|f_n\|_{p\omega\mathrm{op}} \le 1 < n^{1/p} = \|f_n\|_{p\omega}$ for all $n \ge 2$, so the non-regularity conclusion holds intact.
- **Lean formalization**: `Papers.arxiv_2103_14478.PointwiseWeightedLp.norm_sum_inv_weight_single` (proving `(#u : ℝ) ^ (1 / p)`), `Papers.arxiv_2103_14478.PointwiseWeightedLp.norm_sum_inv_weight_single_lt_card` (`< #u` for `1 < p`, `2 ≤ #u`), `Papers.arxiv_2103_14478.PointwiseWeightedLp.opNorm_mul_sum_inv_weight_single_lt_one` (`< 1` when `ω > 1` on `u`), and `Papers.arxiv_2103_14478.PointwiseWeightedLp.not_regularNormedAlgebra_of_infinite`.

### 5. Right vs. left cancellativity of $\mathbb{N}_l$ in Section 3, Example (5) (line 273)

- **Source statement**: For $\mathbb{N}_l = \mathbb{N}$ with multiplication $m \cdot n = m$, line 273 states "Then $\mathbb{N}_l$ is not right cancellative. However, the norm $\|\cdot\|_1$ is regular on $\ell^1(\mathbb{N})$."
- **Note**: Under $m \cdot n = m$, $m \cdot k = n \cdot k \iff m = n$, so $\mathbb{N}_l$ *is* right cancellative and instead fails *left* cancellativity ($1 \cdot 1 = 1 = 1 \cdot 2$ while $1 \neq 2$). The identity $f * \delta_1 = f$ and regularity of $\|\cdot\|_1$ on $\ell^1(\mathbb{N}_l)$ hold as stated.
- **Lean formalization**: `Papers.arxiv_2103_14478.LeftZeroPNat.instIsRightCancelMul`, `Papers.arxiv_2103_14478.LeftZeroPNat.not_isLeftCancelMul`, and `Papers.arxiv_2103_14478.example5_constOne_leftZeroPNat_regularNormedAlgebra`.

## Source & Attribution

- **Title**: *The Operator Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$*
- **Author(s)**: H. V. Dedania, J. G. Patel
- **Copyright**: Copyright © 2021 H. V. Dedania, J. G. Patel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14478v1 (`arXiv:2103.14478v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

Every compiled definition, proposition, lemma, theorem, corollary, worked example, and Section 3 example in `Latest_Draft_HVD+JGP.tex` (`arXiv:2103.14478v1`) is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s:

- **Shared carrier**: Weighted discrete semigroup convolution algebras $\ell^1(S, \omega)$ are built on the canonical carrier `DiscreteConvolution.WeightedSemigroupAlgebra` in `PaperLib/Analysis/BanachAlgebra/WeightedConvolution.lean`, and pointwise weighted $\ell^p$ spaces use `SequenceSpace.WeightedLp` from `PaperLib/Analysis/SequenceSpace/WeightedLp.lean`.
- **Formalization notes & counterexamples**: Minor calculation slips and a missing hypothesis in Corollary 2.7(ii) in the preprint are documented with compiling Lean 4 counterexamples and amended statements in `## Formalization Notes`.

## Module Structure & Mathematical Inventory

| Module | Source Reference | Key Declarations (`Papers.arxiv_2103_14478.*`) |
|:--- |:--- |:--- |
| `PaperLib/Analysis/BanachAlgebra/WeightedConvolution.lean` | Section 1 (lines 68–73) | `DiscreteConvolution.IsSemigroupWeight`, `DiscreteConvolution.WeightedSemigroupAlgebra`, `opNorm_mul_eq_sSup_unitClosedBall`, `regularNormedAlgebra_iff_opNorm_mul_eq_norm` |
| `Papers/arxiv_2103_14478/IteratedWeights.lean` | Definition 2.1 (lines 75–77), Proposition 2.2(i)–(v) (lines 79–88) | `nextWeight`, `iterWeight`, `iterWeight_isSemigroupWeight`, `iterWeight_succ_le`, `iterWeight_antitone`, `iterStepIncl`, `iterIncl`, `iterPrevIncl`, `denseRange_iterStepIncl`, `iterSeminorm`, `iterSeminorm_mul_le`, `spectralLimit`, `tendsto_iterWeight_rpow_spectralLimit`, `spectralLimit_iterWeight_succ_eq`, `tendsto_iterWeight_succ_iff` |
| `Papers/arxiv_2103_14478/OperatorNormFProperty.lean` | Section 2 faithfulness (lines 70, 73), Lemma 2.3 (lines 115–121), Definition 2.4 (F-property, lines 123–127), Theorem 2.5(i)–(v) (lines 129–138) | `weightedAlgebra_faithful`, `leftRegular_injective`, `opNorm_mul_eq_of_dense`, `opNorm_mul_eq_of_denseRange`, `HasFProperty`, `hasFProperty_const`, `hasFProperty_of_one_eq_one`, `iterWeight_opNorm_mul_single`, `iterWeight_opNorm_mul_le`, `iterWeight_hasFProperty_iff`, `iterWeight_regularNormedAlgebra`, `constOne_regularNormedAlgebra` |
| `Papers/arxiv_2103_14478/MinSemigroupExample.lean` | Example 2.6 & Solution on $\mathbb{N}_\wedge$ (lines 201–232) | `MinPNat`, `MinPNat.not_isRightCancelMul`, `MinPNat.weightedAlgebra_faithful`, `minExWeight`, `nextWeight_minExWeight_one`, `nextWeight_minExWeight_three`, `minExWeight_half_witness`, `not_hasFProperty_minExWeight`, `minExElement_norm_nextWeight`, `minExElement_opNorm_gt_eleven`, `minExElement_opNorm_eq`, `minExElement_opNorm_lt_nextWeight` |
| `Papers/arxiv_2103_14478/OrderAndPointwise.lean` | Ordered semigroups (line 234), Corollary 2.7(i)–(ii) (lines 236–254) | `hasFProperty_of_monotone_ratio`, `hasFProperty_of_antitone_ratio`, `nextWeight_eq_of_le_limsup`, `regularNormedAlgebra_of_le_limsup_of_hasFProperty`, `hasFProperty_of_le_liminf`, `regularNormedAlgebra_of_le_liminf`, `cor20_ii_counterexample` |
| `Papers/arxiv_2103_14478/PointwiseWeightedLp.lean` | Pointwise $\ell^p(X, \omega)$ & Theorem 2.8 (lines 256–265) | `PointwiseWeightedLp`, `norm_sum_inv_weight_single`, `norm_sum_inv_weight_single_lt_card`, `opNorm_mul_sum_inv_weight_single_lt_one`, `opNorm_mul_eq_iSup_norm`, `not_regularNormedAlgebra_of_infinite` |
| `Papers/arxiv_2103_14478/Examples.lean` | Section 3 Examples `(1)`–`(5)` (lines 267–274) | `posRatAddSubsemigroup`, `expNegSqPosRat`, `example1_regularNormedAlgebra`, `expNegSqPNat`, `iterWeight_expNegSqPNat`, `hasFProperty_iterWeight_expNegSqPNat`, `opNorm_mul_iterWeight_expNegSqPNat`, `not_equivalent_iterSeminorm_expNegSqPNat`, `not_regularNormedAlgebra_expNegSqPNat`, `PosRat`, `ratDenWeight`, `ratDenWeight_add_inv_prime`, `nextWeight_ratDenWeight_eq`, `example3_regularNormedAlgebra`, `example4_constOne_minPNat_regularNormedAlgebra`, `LeftZeroPNat`, `LeftZeroPNat.instIsRightCancelMul`, `LeftZeroPNat.not_isLeftCancelMul`, `example5_constOne_leftZeroPNat_regularNormedAlgebra` |
| `Papers/arxiv_2103_14478.lean` | Root entry point | Re-exports all six formalized paper modules |
