# Linear Programming Bounds for Almost-Balanced Binary Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Venkatesan Guruswami and Andrii Riazanov, *"Linear Programming Bounds for Almost-Balanced Binary Codes"* (`arXiv:2107.07672v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` (`arXiv:2107.07672v1`). Compiling Lean counterexamples and amended theorems are formalized in `Papers/arxiv_2107_07672/Errata.lean`.

### 1. Theorem 1 (`main.tex:340–342`): Omitted Upper Bound $d \le n / 2$

- **Source location**: `main.tex`, Theorem 1, lines 340–342.
- **Note**: Theorem 1 states that for even $n$ and $d$ with $d \ge \frac{n - \sqrt{n}}{2} + 1$,
  $$B_{LP}(n, d) = \frac{4d(n - d)}{n - (n - 2d)^2},$$
  omitting the upper bound $d \le n / 2$ (which is explicitly stated in Lemma 2 at `main.tex:478–481`, line 480, and invoked in the proof of Theorem 1 at `main.tex:643`). For even $d > n / 2$, the Gray–Rankin expression is positive for $n / 2 < d < (n + \sqrt{n}) / 2$ (e.g., at $(n, d) = (6, 4)$ it evaluates to $+16$), has a zero denominator when $d = (n + \sqrt{n}) / 2$ (e.g., undefined division by zero at $(n, d) = (16, 10)$), becomes negative for $(n + \sqrt{n}) / 2 < d < n$, and evaluates to $0$ at $d = n$, whereas $B_{LP}(n, d) \ge 1$ for every $n$ and $d$.
- **Counterexample**: At $(n, d) = (4, 4)$, both $n$ and $d$ are even and $d = 4 \ge \frac{4 - \sqrt{4}}{2} + 1 = 2$. The right-hand side evaluates to $\frac{4 \cdot 4 \cdot (4 - 4)}{4 - (4 - 8)^2} = 0$, whereas $B_{LP}(4, 4) = 1$ (realized by $a_0 = 1, a_k = 0$ for $k \ge 1$, and dual vector $\beta_0 = 1, \beta_k = 0$ for $k \ge 1$). See `erratum_thm_B_bounds_counterexample_4_4` in `Papers/arxiv_2107_07672/Errata.lean`.
- **Formalized statement**: Adding the hypothesis $2d \le n$ ($d \le n / 2$) yields `almostBalancedLPBound_eq_grayRankin` (`erratum_thm_B_bounds_repaired`).

### 2. Proof of Lemma 2 (`main.tex:492`): Coincident Assignment When $d = n / 2$

- **Source location**: `main.tex`, proof of Lemma 2, line 492.
- **Note**: In the proof of Lemma 2, the optimal primal vector is written as
  $$\alpha_0 = 1, \qquad \alpha_d = \alpha_{n-d} = -\frac{\binom{n}{2}}{2 K_2(d)}, \qquad \alpha_k = 0 \text{ otherwise.}$$
  At the upper boundary $d = n / 2$ of the interval $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$ (which occurs whenever $n = 4m^2$ with $m \ge 1$), the indices $d$ and $n - d$ coincide ($d = n - d = n / 2$). Assigning $\alpha_{n/2} = -\binom{n}{2} / (2 K_2(n / 2))$ instead of summing the two contributions halves the weight at $k = n / 2$ and fails to attain $B_{LP}(n, n / 2)$.
- **Counterexample**: At $(n, d) = (4, 2)$ ($d = n / 2$, $\frac{4 - \sqrt{4}}{2} + 1 = 2$), $\binom{4}{2} = 6$ and $K_2(2) = -2$, so the unsummed assignment gives $\alpha_0 = 1$, $\alpha_2 = -\frac{6}{2(-2)} = \frac{3}{2}$, and $\alpha_1 = \alpha_3 = \alpha_4 = 0$, whose total sum is $\frac{5}{2} \ne 4 = B_{LP}(4, 2)$. See `erratum_lem_optimal_unsummed_primal_counterexample_4_2` in `Papers/arxiv_2107_07672/Errata.lean`.
- **Formalized statement**: Defining $\alpha_{n/2} = -\binom{n}{2} / K_2(n / 2)$ when $d = n - d$ (`largeDistPrimalVec`) restores primal feasibility and equality with $\boldsymbol{\beta}(0) = B_{LP}(n, d)$ (`isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec`, `erratum_lem_optimal_repaired`).

### 3. Lemma 5 (`main.tex:692–702`): Omitted Even-Parity Assumption on $d$ and Index Typo

- **Source location**: `main.tex`, Lemma 5, lines 692–702.
- **Note**: Lemma 5 states primal feasibility of Samorodnitsky's reflected vector $a_0, \dots, a_n$ without stating that $d$ is even (an assumption present in Samorodnitsky's construction so that $(-1)^d = 1$ when relating $K_d(n - 2)$ to $K_d(2)$). When $d$ is odd, the MacWilliams inequality at $s = n$ (for even $n$) or $s = n - 2$ can fail because $-d K_d(s) = +d |K_d(s)|$ reinforces rather than cancels the positive contribution. In addition, line 697 contains a minor index typo writing $a_k = 0$ for $0 \le k \le d - 1$ (contradicting $a_0 = 1$ on line 696), which is formalized as $1 \le k \le d - 1$.
- **Counterexample**: At $(n, d) = (120, 31)$, $d = 31$ is odd with $2 \le d$ and $2d = 62 < 120 = n$, yet at $s = 120$ we have
  $$\sum_{k=0}^{120} a_k K_{120}(k) = 1 - 2\varepsilon \left(\sum_{k=0}^{30} (-1)^k \binom{120}{k} + 31\binom{120}{31}\right) < 0,$$
  violating primal feasibility. See `erratum_lem_bal_Samor_odd_d_counterexample_120_31` in `Papers/arxiv_2107_07672/Errata.lean`.
- **Formalized statement**: Restricting Lemma 5 to even $d$ with $2 \le d$ and $2d < n$ (which suffices for Theorem 2 by choosing $d'_n = 2(\lfloor \delta n \rfloor / 2 + 1) \ge \lfloor \delta n \rfloor$) yields `isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec` (`erratum_lem_bal_Samor_repaired`).

## Source & Attribution

- **Title**: *Linear Programming Bounds for Almost-Balanced Binary Codes*
- **Author(s)**: Venkatesan Guruswami, Andrii Riazanov
- **Copyright**: Copyright © 2021 Venkatesan Guruswami, Andrii Riazanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07672 (`arXiv:2107.07672v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every compiled definition, lemma, proposition, theorem, and corollary in Sections 1–4 of `arXiv:2107.07672v1` (`main.tex`, lines 140–779), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Almost-Balanced & Self-Complementary Codes (Section 1)**:
   - Formalization of almost-balanced binary codes (`IsAlmostBalancedCode`: all pairwise Hamming distances lie in $[d, n - d]$), maximum cardinality $B(n, d)$ (`maxAlmostBalancedCodeCard`), asymptotic rate $R^{\mathrm{bal}}(\delta)$ (`almostBalancedCodeRate`), and self-complementary codes (`IsSelfComplementaryCode`).
   - Two-way correspondence between almost-balanced codes of distance $d$ and self-complementary codes of distance $d$, including the exact factor-of-2 extremal cardinality translation (`card_and_dist_selfComplementaryUnion`, `exists_almostBalanced_of_selfComplementary`, `IsSelfComplementaryCode.card_le_two_mul_maxAlmostBalancedCodeCard`, and `exists_isSelfComplementaryCode_card_eq_two_mul`).
2. **Krawtchouk Polynomials & Delsarte's Linear Programs (Section 2)**:
   - Real Krawtchouk polynomials $K_s(x)$ (`krawtchoukPoly`), reflection/reciprocity symmetries, binomial orthogonality, and the three-term recurrence (`krawtchoukPoly_three_term`).
   - Delsarte's primal LP $(\mathcal{BP})$ (`IsAlmostBalancedLPPrimalFeasible`), dual LP $(\mathcal{BD})$ (`IsAlmostBalancedLPDualFeasible`), weak duality (`sum_le_eval_dualPoly_zero_of_feasible`), optimal LP value $B_{LP}(n, d)$ (`almostBalancedLPBound`), and the code-to-LP upper bounds $B(n, d) \le B_{LP}(n, d)$ and $R^{\mathrm{bal}}(\delta) \le R^{\mathrm{bal}}_{LP}(\delta)$.
3. **Exact Value of $B_{LP}(n, d)$ in the Large-Distance Regime (Section 3)**:
   - Even-coordinate projection of dual LP vectors (`evenCoords`, Lemma 1, `eval_dualPoly_zero_evenCoords_le`, and Corollary 1 `eq_zero_of_odd_of_isOptimal_dual`).
   - Recursive Krawtchouk magnitude bounds at $x = d$ (Lemma 3, Lemma 4).
   - Explicit primal/dual feasible and optimal solutions (`largeDistPrimalVec`, `largeDistDualVec`, `isOptimal_largeDistDualVec`, Lemma 2), the exact Gray–Rankin formula
     $$B_{LP}(n, d) = \frac{4d(n - d)}{n - (n - 2d)^2}$$
     for even $n, d$ with $\frac{n - \sqrt{n}}{2} + 1 \le d \le n / 2$ (Theorem 1), the implied Gray–Rankin upper bound on self-complementary codes (`IsSelfComplementaryCode.card_le_two_mul_grayRankin`), and the concrete witness $B_{LP}(36, 16) = 64$.
4. **Asymptotic Samorodnitsky-Type LP Lower Bound (Section 4)**:
   - Simple real zeros and strict interlacing of binary Krawtchouk polynomials (`exists_strictMono_interlacing_roots_krawtchoukPoly`), non-asymptotic MRRW root lower bound (`krawtchoukSmallestRoot_ge_mrrw_lower`), root monotonicity in $n$ and $d$, and Samorodnitsky's Krawtchouk sum inequality (`samorodnitsky_krawtchouk_sum_bound`).
   - Primal feasibility of Samorodnitsky's reflected vector (`samorodnitskyPrimalVec`, Lemma 5) and the asymptotic lower bound
     $$R^{\mathrm{bal}}_{LP}(\delta) \ge \frac{R_{GV}(\delta) + R_{MRRW}(\delta)}{2}$$
     for all $\delta \in (0, 1/2)$ (Theorem 2).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_07672/Defs.lean` | Sections 1–2 | `IsAlmostBalancedCode`, `maxAlmostBalancedCodeCard`, `card_and_dist_selfComplementaryUnion`, `exists_almostBalanced_of_selfComplementary`, `IsSelfComplementaryCode.card_le_two_mul_maxAlmostBalancedCodeCard`, `exists_isSelfComplementaryCode_card_eq_two_mul`, `krawtchoukPoly`, `IsAlmostBalancedLPPrimalFeasible`, `IsAlmostBalancedLPDualFeasible`, `almostBalancedLPBound`, `almostBalancedCodeRate_le_almostBalancedLPRate` |
| `Papers/arxiv_2107_07672/LargeDistanceLP.lean` | Section 3 | `evenCoords`, `isAlmostBalancedLPDualFeasible_evenCoords` (Lemma 1), `eq_zero_of_odd_of_isOptimal_dual` (Corollary 1), `abs_krawtchouk_succ_le_of_le` (Lemma 3), `abs_krawtchouk_three_le` (Lemma 4), `isAlmostBalancedLPPrimalFeasible_largeDistPrimalVec` & `isOptimal_largeDistDualVec` (Lemma 2), `almostBalancedLPBound_eq_grayRankin` (Theorem 1), `IsSelfComplementaryCode.card_le_two_mul_grayRankin`, `almostBalancedLPBound_witness_36_16` |
| `Papers/arxiv_2107_07672/KrawtchoukZeros.lean` | Section 4 (roots) | `exists_strictMono_interlacing_roots_krawtchoukPoly`, `krawtchoukSmallestRoot`, `krawtchoukSmallestRoot_lt_half`, `krawtchoukSmallestRoot_ge_mrrw_lower`, `krawtchoukSmallestRoot_lt_succ_n`, `krawtchoukSmallestRoot_anti_degree`, `samorodnitsky_krawtchouk_sum_bound` |
| `Papers/arxiv_2107_07672/AsymptoticLowerBound.lean` | Section 4 (main) | `samorodnitskyPrimalVec`, `isAlmostBalancedLPPrimalFeasible_samorodnitskyPrimalVec` (Lemma 5), `almostBalancedLPBound_anti_right`, `eventually_half_pow_le_sum_central_choose`, `tendsto_almostBalancedLPRate_ge_avg_gv_mrrw` (Theorem 2) |
| `Papers/arxiv_2107_07672/Errata.lean` | Formalization notes & repairs | `erratum_thm_B_bounds_counterexample_4_4`, `erratum_lem_optimal_unsummed_primal_counterexample_4_2`, `erratum_lem_bal_Samor_odd_d_counterexample_120_31` |
