# Telescoping Filter: A Practical Adaptive Filter (`arXiv:2107.02866`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Telescoping Filter: A Practical Adaptive Filter*
- **Author(s)**: David J. Lee, Samuel McCauley, Shikha Singh, Max Stein
- **Copyright**: Copyright (c) 2021 David Lee, Samuel McCauley, Shikha Singh, and Max Stein
- **Source**: https://arxiv.org/abs/2107.02866 (`arXiv:2107.02866v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical analysis of the Telescoping Adaptive Filter (TAF) and its arithmetic coding primitives from David J. Lee, Samuel McCauley, Shikha Singh, and Max Stein, *Telescoping Filter: A Practical Adaptive Filter* (`arXiv:2107.02866`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All core definitions, the non-adaptive false-positive rate guarantee (including a formal bridge to `Cslib.DataStructure.ApproximateMembership.spec`), the exact `n = 1` adaptive boundary, the exact `k = 0` and round-robin hash-selector distributions, the expected hash-selector space/Shannon-entropy bound of Theorem 4 (proved unconditionally for both predetermined and adaptive queries), and the Appendix C arithmetic coding interval and bit-shift results are proved in full.

At the same time, formalization revealed that three literal headline claims in Section 4 (`main.tex:526-647`) are false under the paper's standing assumptions (`main.tex:344`):
1. the adaptive false-positive guarantee of **Theorem 1** (`thm:fprate`) fails for all `n ≥ 2` (both conditionally and unconditionally at a fixed step);
2. the `k > 0` upper bound of **Lemma 2** (`lem:hashprob`) fails both without repetitions and asymptotically; and
3. the `k ≥ 1` upper bound of **Corollary 3** (`cor:hashprobcor`) fails both concretely and asymptotically.

Each refuted claim is formally disproved in Lean 4 under all standing and local assumptions, paired with intended-domain standing-hypothesis non-vacuity witnesses, and the adaptive false-positive clause of Theorem 4 that depends on Theorem 1 is omitted rather than wrapped conditionally.

## Formalization Notes

1. **Theorem 1 (`thm:fprate`, `main.tex:526-559`, `arXiv:2107.02866`):**
   In the proof of Theorem 1 (`main.tex:556`), after observing that a repeated query $x_i = x_j$ colliding with $y \in \mathcal{S}$ requires a soft collision $q(x_j) = q(y)$ and a fresh remainder collision (probability $\varepsilon$), the paper concludes $\Pr[\text{hard collision}(x_i, y)] \le \varepsilon \cdot \Pr[q(x_j) = q(y)] = \varepsilon / n$.
   For predetermined (non-adaptive) query sequences, $x_j$ is independent of the quotient hash $q$, so $\Pr[q(x_j) = q(y)] = 1/n$ holds and the union bound yields false-positive probability at most $\varepsilon$ (`Papers.arxiv_2107_02866.nonAdaptive_falsePositive_prob_le`, bridged to the `Cslib` oblivious approximate-membership contract in `Papers.arxiv_2107_02866.nonAdaptive_satisfies_cslib_spec`).
   For an adaptive adversary when $n \ge 2$, however, observing a false positive on $x$ conditions on $x$ having a soft collision with *at least one* element of $\mathcal{S}$ (and when two elements of $\mathcal{S}$ share a quotient, $x$ soft-collides with multiple elements simultaneously). Re-querying $x$ immediately after a false positive therefore incurs a conditional false-positive probability strictly larger than $\varepsilon$ for every $n \ge 2$, $m \ge 2$ ($\varepsilon = 1/m$), and $K \ge 2$ (`Papers.arxiv_2107_02866.thm_fprate_refuted_conditional`, with standing-hypothesis witness `Papers.arxiv_2107_02866.witness_thm_fprate_refuted_conditional`). Moreover, a simple 4-step deterministic adaptive adversary (`Papers.arxiv_2107_02866.firstFPAdversary`) querying strictly outside $\mathcal{S}$ that probes fresh elements until its first false positive and then immediately re-queries that element converts this conditional bias into an *unconditional* step-4 false-positive probability of $265031/1048576 \approx 0.252753 > 1/4$ at $n = 2 = 2^1, \varepsilon = 1/4 = 2^{-2} < 1/2$ (`Papers.arxiv_2107_02866.thm_fprate_refuted_unconditional_eps_quarter`, with standing-hypothesis witness `Papers.arxiv_2107_02866.witness_thm_fprate_refuted_unconditional`) and $2141/4096 \approx 0.522705 > 1/2$ at $n = 2, \varepsilon = 1/2$ (`Papers.arxiv_2107_02866.thm_fprate_refuted_unconditional_eps_half`). At the exact boundary $n = 1$, no quotient correlation can occur and the adaptive guarantee holds unconditionally (`Papers.arxiv_2107_02866.adaptive_falsePositive_prob_le_of_card_one`).

2. **Lemma 2 (`lem:hashprob`, `main.tex:565-625`) and Corollary 3 (`cor:hashprobcor`, `main.tex:630-647`, `arXiv:2107.02866`):**
   In the proof of Lemma 2 (`main.tex:607-610`), equation `(eq:atl)` sums over subsets of $i$ colliding unique queries without accounting for the number of ordered compositions/assignments of $k$ hard-collision increments across those $i$ queries, and treats the union bound as an equality when differencing $\Pr[v(y) \ge k] - \Pr[v(y) \ge k+1]$ (`main.tex:614-622`).
   Because $j \ge 2$ soft-colliding queries in $Q$ produce a hard collision at each selector level with probability $1 - (1 - \varepsilon)^j \approx j \varepsilon$ (rather than $\varepsilon$), repeating $Q$ yields an exact binomial-geometric mixture (`Papers.arxiv_2107_02866.selector_eq_prob_of_rounds`) whose tail decays like $(1 - (1 - \varepsilon)^2)^k \ge ((3/2)\varepsilon)^k$, eventually outgrowing both Lemma 2 and Corollary 3 (which decay like $O(\varepsilon^k)$) for every $n \ge 1, m \ge 2, |Q| \ge 2$ (`Papers.arxiv_2107_02866.lem_hashprob_and_cor_refuted_asymptotic`). Even with zero repetitions at $k = 1$, Lemma 2's $(1 - \varepsilon)$ factor undercounts $\Pr[v(0) = 1]$: for $n = 2, \varepsilon = 1/4, c = 1 < 3$, exact evaluation gives $7/32 > 3/16$ (`Papers.arxiv_2107_02866.lem_hashprob_refuted_no_rep`), and for $n = 2, \varepsilon = 1/8 = 2^{-3} < 1/2, c = 2 < 7, k = 3$ (four rounds), $\Pr[v(0) = 3]$ exceeds both Corollary 3 ($1/96$) and Lemma 2 ($7/1024$) (`Papers.arxiv_2107_02866.lem_hashprob_and_cor_refuted_concrete`, with standing-hypothesis witness `Papers.arxiv_2107_02866.witness_selector_laws_and_refutations`).
   For $k = 0$, the exact formula $(1 - \varepsilon/n)^{cn}$ and strict upper bound $e^{-c\varepsilon}$ hold whenever $y$ is already in $\mathcal{S}$ prior to all queries (`Papers.arxiv_2107_02866.selector_eq_zero_prob`, `Papers.arxiv_2107_02866.selector_eq_zero_prob_lt_exp`); if $y$ is inserted *after* the queries via interleaved insertions (`main.tex:567`), then $v(y) = 0$ with probability $1$ (`Papers.arxiv_2107_02866.lem_hashprob_zero_refuted_interleaved`).

3. **Theorem 4 (`thm:aqfspace`, `main.tex:656-704`, `arXiv:2107.02866`):**
   Although the paper's proof of Theorem 4 invokes Lemma 2 and Corollary 3 (and contains algebraic simplifications at `main.tex:674, 676, 696, 700` using natural-log inequalities with base-2 logs), the **expected space / Shannon entropy conclusion**
   $$H_2(v(y)) \le \frac{1}{e} + \frac{b}{(b-1)^2}$$
   is genuinely true for all $\varepsilon = 1/m$ with $m \ge 4$ (covering every inverse power of $2$ with $\varepsilon < 1/2$), all $b \ge 2$, and any query pool $Q$ of size $|Q| \le n / (b\sqrt{\varepsilon})$—even under arbitrary query repetitions, interleaved insertions, and arbitrary adaptive adversaries restricted to $Q$.
   We prove this directly without Lemma 2 or Corollary 3 by coupling $v(y)$ pointwise to the deterministic ceiling `Papers.arxiv_2107_02866.selectorCeiling` (whose expectation satisfies $\mathbb{E}[\text{ceiling}] \le (1 + \frac{1}{n(m-1)})^{|Q|} - 1 \le e^{2/(3b)} - 1$), applying the geometric maximum-entropy theorem (`Papers.arxiv_2107_02866.entropy_le_geomEntropy`), and establishing the analytic inequality `Papers.arxiv_2107_02866.geomEntropy_exp_two_div_three_le` via Padé approximation and sum-of-squares positivity (`Papers.arxiv_2107_02866.thm_aqfspace_entropy_bound`, `Papers.arxiv_2107_02866.thm_aqfspace_entropy_bound_adaptive`, and the combined non-adaptive statement `Papers.arxiv_2107_02866.thm_aqfspace_nonAdaptive`).
   Downstream results not formalized (depend on Theorem 1 (`thm:fprate`)): the adaptive "sustained false-positive rate of $\varepsilon$" clause of Theorem 4 (`thm:aqfspace`, `main.tex:656-661`).

## Modules and Main Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2107_02866.*`) | Status |
| :--- | :--- | :--- |
| §2–§4 TAF model, soft/hard collisions (`main.tex:344-523`) | `HashFn`, `FilterState`, `SoftCollision`, `HardCollision`, `queryBool`, `insertElem`, `adapt`, `runOps`, `AdaptiveAdversary`, `runAdaptive`, `queryBool_eq_true_of_mem` (`Defs.lean`) | Formalized |
| §4 Uniform hash model (`main.tex:514`) | `uniformHashLaw`, `hashProb`, `hashExpect`, `hashProb_selectorCeiling_eq`, `expect_selectorCeiling_le` (`UniformHash.lean`) | Formalized |
| Theorem 1 (`thm:fprate`, `main.tex:526-559`) — non-adaptive & `n = 1` | `nonAdaptive_hardCollision_prob_le`, `nonAdaptive_falsePositive_prob_le`, `nonAdaptive_satisfies_cslib_spec`, `adaptive_falsePositive_prob_le_of_card_one` (`FalsePositiveRate.lean`) | Formalized (valid scope) |
| Theorem 1 (`thm:fprate`, `main.tex:526-559`) — adaptive `n ≥ 2` | `thm_fprate_refuted_conditional` (`FalsePositiveRate.lean`), `firstFPAdversary_prob_eq`, `thm_fprate_refuted_unconditional_eps_quarter`, `thm_fprate_refuted_unconditional_eps_half` (`AdaptiveRefutation.lean`) | Refuted |
| Lemma 2 (`lem:hashprob`, `main.tex:565-625`) & Corollary 3 (`cor:hashprobcor`, `main.tex:630-647`) — `k = 0` & round-robin | `selector_eq_zero_prob`, `selector_eq_zero_prob_lt_exp`, `selector_eq_prob_of_rounds` (`HashSelectorProb.lean`) | Formalized (valid scope) |
| Lemma 2 (`lem:hashprob`, `main.tex:565-625`) & Corollary 3 (`cor:hashprobcor`, `main.tex:630-647`) — `k > 0` & interleaved `k = 0` | `lem_hashprob_refuted_no_rep`, `lem_hashprob_and_cor_refuted_concrete`, `lem_hashprob_and_cor_refuted_asymptotic`, `lem_hashprob_zero_refuted_interleaved` (`HashSelectorProb.lean`) | Refuted |
| Theorem 4 (`thm:aqfspace`, `main.tex:656-704`) — expected space/entropy & non-adaptive | `entropy_le_geomEntropy`, `geomEntropy_mono`, `geomEntropy_exp_two_div_three_le`, `thm_aqfspace_entropy_bound`, `thm_aqfspace_entropy_bound_adaptive`, `thm_aqfspace_nonAdaptive` (`SpaceAnalysis.lean`) | Formalized (entropy bound + non-adaptive; adaptive FP clause omitted as downstream of refuted Theorem 1) |
| Appendix C.1 Fixed-length arithmetic coding (`main.tex:1119-1133`) | `arithEncodeInterval_width`, `arithEncodeInterval_subset_unit`, `arithEncodeInterval_disjoint`, `arithEncodeMidpoint_injective`, `arithEncodeInterval_negLog2_width` (`ArithmeticCoding.lean`) | Formalized |
| Appendix C.3 Bit-shift floor identity (`main.tex:1176-1177`) | `bitShiftFloorMul`, `bitShiftFloorMul_eq` (`ArithmeticCoding.lean`) | Formalized |
| Appendix C.4 EAF two-step subdivision (`main.tex:1191-1196`) | `eafSubinterval`, `eafSubinterval_in_range`, `eafSubinterval_disjoint` (`ArithmeticCoding.lean`) | Formalized |
| Non-vacuity witnesses | `witness_nonAdaptive_theorem1`, `witness_nonAdaptive_cslib_spec`, `witness_adaptive_card_one`, `witness_thm_fprate_refuted_conditional`, `witness_thm_fprate_refuted_unconditional`, `witness_selector_laws_and_refutations`, `witness_thm_aqfspace`, `witness_arithmetic_coding` (`Witnesses.lean`) | Formalized |

### Upstream `Cslib` / `CslibFrontier` Declarations Reused

- `Cslib.Probability.PMF.uniformOfFintype` and `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal` (`CslibFrontier.Probability.PMF.Uniform`)
- `Cslib.Probability.PMF.toOuterMeasure_biUnion_finset`, `Cslib.Probability.PMF.toOuterMeasure_toReal_mono`, `Cslib.Probability.PMF.toOuterMeasure_toReal_le_one`, `Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le`, `Cslib.Probability.PMF.toOuterMeasure_toReal_compl`, `Cslib.Probability.PMF.sum_toReal`, and `Cslib.Probability.PMF.map_apply_toReal` (`CslibFrontier.Probability.PMF.{Event,Map,ToReal}`)
- `Cslib.Probability.PMF.entropy`, `Cslib.Probability.PMF.entropy_eq_sum`, and `Cslib.Probability.PMF.entropy_eq_zero_of_subsingleton_support` (`CslibFrontier.Probability.Entropy`)
- `Cslib.DataStructure.ApproximateMembership.spec`, `Op`, `Label`, `ValidOpSeq`, `activeSetBefore`, `NoFalseNegatives`, and `FalsePositiveAt` (`CslibFrontier.DataStructure.ApproximateMembership.Spec`)
