# Chasing the Threshold Bias of the 3-AP Game

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2109.03083v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, and Weian Yin, *Chasing the Threshold Bias of the 3-AP Game*, `arXiv:2109.03083v2` (2022-01-12), https://arxiv.org/abs/2109.03083.

All results in Sections 1–3 (including Theorem 1.1 and Claims 3.1–3.3) hold as stated in `arXiv:2109.03083v2`. In Section 4 (*Concluding remarks*), two brief remarks require minor boundary adjustments when stated for arbitrary finite parameters; both are documented below alongside compiling counterexamples and proved sharp formulations in `Papers/arxiv_2109_03083/Variants.lean`.

### 1. Pair-Degree of Cyclic `3`-APs in `ℤ/nℤ` (`main.tex`, Section 4, line 416)

- **Compiled source statement**: In discussing the upper bound of equation `(14)` (Section 4, lines 410–416), line 416 remarks that the Kusch–Rué–Spiegel–Szabó pair-degree strategy applies because *"every pair of integers is in at most three $3$-AP's, which is true both in $[n]$ and $\mathbb{Z}/n\mathbb{Z}$."*
- **Note**: In $\mathbb{Z}/n\mathbb{Z}$, a pair of distinct elements $u, v$ can complete a $3$-term arithmetic progression via the two endpoint extensions $2v - u$ and $2u - v$ together with solutions $w \in \mathbb{Z}/n\mathbb{Z}$ to the midpoint congruence $2w \equiv u + v \pmod{n}$. When $n$ is odd, $2$ is a unit in $\mathbb{Z}/n\mathbb{Z}$, so there is a unique midpoint and the pair-degree is indeed at most $3$. When $n \ge 8$ is even and $u \equiv v \pmod{2}$, however, $2w \equiv u + v \pmod{n}$ has two distinct solutions in $\mathbb{Z}/n\mathbb{Z}$, giving pair-degree $4$.
- **Counterexample**: `Papers.arxiv_2109_03083.cyclicThreeAP_pairDegree_eight_eq_four` proves on `ZMod 8` that $(0 : \mathbb{Z}/8\mathbb{Z})$ and $(2 : \mathbb{Z}/8\mathbb{Z})$ belong to exactly $4$ three-element cyclic $3$-APs: $\{0, 1, 2\}$, $\{0, 2, 4\}$, $\{0, 2, 5\}$, and $\{0, 2, 6\}$.
- **Formalized resolution**: `pairDegree_cyclicThreeAP_le_three_of_odd` and `cyclicThreeAPThresholdBias_le_sqrt_three_mul_of_odd` establish pair-degree $\le 3$ and $q_c^*(n) \le \sqrt{3n}$ (together with the full chain `cyclicThreeAPThresholdBias_chain_of_odd`) for all odd $n$, while `pairDegree_cyclicThreeAP_le_four` and `cyclicThreeAPThresholdBias_le_two_mul_sqrt` establish pair-degree $\le 4$ and $q_c^*(n) \le 2\sqrt{n}$ (`cyclicThreeAPThresholdBias_chain`) for all $n \ge 1$.

### 2. Asymptotic `(1 + o(1))` Factor in the `k`-AP Beck Lower Bound (`main.tex`, Section 4, line 420)

- **Compiled source statement**: Lines 419–422 state that
  $$q_k^*(n) \ge \left(\frac{n}{k(k-1)^2}\right)^{1/(k-1)}$$
  follows from Theorem 2 of Beck (*Remarks on positional games. I*, Acta Math. Acad. Sci. Hungar. 40 (1982), 65–71).
- **Note**: Beck's pair-degree criterion for $(1, q)$-biased $k$-uniform games (`Combinatorics.makerWinsBiased_of_pairDegree`) requires $|\mathcal{G}| (q + 1)^3 > d_2 |B| q^2 (q + 1)^k$, and the number of $k$-APs in $[n]$ is at most $\lfloor (n - 1)/(k - 1) \rfloor n < n^2 / (2(k - 1))$ rather than $\ge n^2 / (2(k - 1))$. Because of the $(q + 1)$ vs. $q$ discretization and finite-board boundary term, the unadjusted finite-$n$ inequality without a $(1 + o(1))$ factor (which is included in the analogous Schur-game equation `(15)` on line 427) does not hold verbatim for all $(k, n)$.
- **Counterexample**: `Papers.arxiv_2109_03083.kAPThresholdBias_counterexample_unadjusted` proves for $k = 24$ and $n = 12697$ (`k ≥ 2`, non-empty hypergraph on `board 12697`) that Breaker wins at bias $q = 1$ via the biased Erdős–Selfridge criterion, giving $q_{24}^*(12697) = 1 < (12697 / (24 \cdot 23^2))^{1/23} = (12697 / 12696)^{1/23}$.
- **Formalized resolution**: `Papers.arxiv_2109_03083.kAPThresholdBias_lower_asymptotic` proves the sharp asymptotic Beck bound $q_k^*(n) \ge (1 + o(1)) \left(\frac{n}{k(k-1)^2}\right)^{1/(k-1)}$ for every $k \ge 2$ from the explicit finite-$n$ lower bound `(((n - (k - 1)) / (k * (k - 1)^2)) ^ (1 / (k - 1)) - 1 ≤ kAPThresholdBias k n)`.

## Source & Attribution

- **Title**: *Chasing the Threshold Bias of the 3-AP Game*
- **Author(s)**: Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, Weian Yin
- **Copyright**: Copyright © 2021 Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, Weian Yin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03083 (`arXiv:2109.03083`, formalized version `arXiv:2109.03083v2`, 2022-01-12); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, intermediate claim, main theorem, and Section 4 variant bound in `arXiv:2109.03083v2` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses:

- **Biased Maker–Breaker Foundations** (`PaperLib.Combinatorics.PositionalGame.BiasedMakerBreaker` and `PaperLib.Combinatorics.PositionalGame.BiasedCriteria`): general $(p, q)$-biased Maker–Breaker game semantics, Continuation Principle, No-Skip Lemma, bias monotonicity, threshold bias $q^*(B, \mathcal{F})$, board-embedding monotonicity, strategy invariant principles, the biased Erdős–Selfridge criterion, Beck's pair-degree Maker criterion, and the Kusch–Rué–Spiegel–Szabó pair-degree Breaker criterion.
- **Section 1 & Main Theorem (Theorem 1.1)** (`Papers/arxiv_2109_03083/Defs.lean`, `Papers/arxiv_2109_03083/UpperBound.lean`, `Papers/arxiv_2109_03083/Main.lean`): hypergraph formulations of the $k$-AP and $3$-AP games on $[n]$, the baseline Kusch–Rué–Spiegel–Szabó bounds $\sqrt{n/12 - 1/6} \le q^*(n) \le \sqrt{3n}$ (`krss_threeAPThresholdBias_bounds`), the main asymptotic bounds $(1 + o(1))\sqrt{n / (3 + \frac{3}{2}\sqrt{3})} \le q^*(n) \le \sqrt{2n} + O(1)$ (`threeAPThresholdBias_bounds`), the explicit all-$n$ sandwich $\sqrt{n / (3 + \frac{3}{2}\sqrt{3})} - 2 \le q^*(n) \le \sqrt{2n} + 5$ (`threeAPThresholdBias_explicit_bounds`), the abstract bound with denominator $5.6$ (`threeAPThresholdBias_abstract_bounds`), and the multiplicative-gap comparison (`multiplicative_gap_bounds`).
- **Section 2 Lower Bound** (`Papers/arxiv_2109_03083/LowerBound.lean`): four-interval decomposition $[n] = J_1 \cup J_2 \cup J_3 \cup J_4$, reflection threat sets $A_i = \{2y - i, 2i - y \mid y \in M\}$, the double-counting inequalities, Maker's two-stage greedy-reflection strategy (`biasedMakerWins_threeAP_of_doubleCounting`, `makerWins_threeAP_of_lowerBound`), and the resulting threshold-bias lower bounds (`threeAPThresholdBias_ge_sqrt_sub_two`, `threeAPThresholdBias_lower_asymptotic`).
- **Section 3 Upper Bound** (`Papers/arxiv_2109_03083/UpperBound.lean`): three-interval partition $[n] = I_1 \cup I_2 \cup I_3$ and board reflection $x \mapsto n + 1 - x$, middle-occupied threat bounds (Claims 3.1 and 3.2 and Figure 1: `claim_middle_threats_le_two`, `claim_opposite_side_threats_eq_zero`), middle-filling turn bound $t^* \le q/3$ (Claim 3.3: `claim_middle_fill_turn_le`, `claim_middle_fill_turn_sqrt_bound`), derivative and antitonicity of the auxiliary function $f(x)$ on $[0, 1]$ (`deriv_upperBoundAuxFun`, `antitoneOn_upperBoundAuxFun`, `upperBoundAuxFun_le_sqrt_two`), Breaker's two-phase strategy (`breakerWins_threeAP_of_ge_sqrt_two_mul_add`), and the upper bounds (`threeAPThresholdBias_le_sqrt_two_mul_add_five`, `threeAPThresholdBias_upper_asymptotic`).
- **Section 4 Variants & Finite Evaluations** (`Papers/arxiv_2109_03083/Variants.lean`, `Papers/arxiv_2109_03083/Main.lean`): cyclic $3$-AP game on $\mathbb{Z}/n\mathbb{Z}$ (`threeAPThresholdBias_le_cyclicThreeAPThresholdBias`, `cyclicThreeAPThresholdBias_chain_of_odd`, `cyclicThreeAPThresholdBias_chain`), general $k$-AP Beck lower bound (`kAPThresholdBias_lower_asymptotic`), Schur game bounds $(1 + o(1))\sqrt{n/8} \le q_s^*(n) \le \sqrt{2n}$ (`schurThresholdBias_bounds`), concrete finite-board evaluations (`threeAPThresholdBias_three`, `threeAPThresholdBias_five`, `schurThresholdBias_three`, `two_le_schurThresholdBias_eleven`, `threeAPThresholdBias_board_hundred_bounds`), and Section 4 boundary notes documented in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_03083/Defs.lean` | Board `[n]`, `k`-AP / `3`-AP / cyclic `3`-AP / Schur hypergraphs, threshold biases, threats, and optimization constants |
| `Papers/arxiv_2109_03083/LowerBound.lean` | Section 2 Maker greedy-reflection strategy, double counting, and lower bound |
| `Papers/arxiv_2109_03083/UpperBound.lean` | Baseline KRSS bounds, Section 3 threat geometry, auxiliary function analysis, and two-phase Breaker strategy |
| `Papers/arxiv_2109_03083/Variants.lean` | Section 4 cyclic `3`-AP, `k`-AP, and Schur variants, small-board evaluations, and counterexamples |
| `Papers/arxiv_2109_03083/Main.lean` | Unified Theorem 1.1, explicit all-`n` bounds, Section 4 inequality chains, and finite-board non-vacuity checks |
| `## Formalization Notes` | Formalization notes and counterexamples for two Section 4 boundary remarks |
