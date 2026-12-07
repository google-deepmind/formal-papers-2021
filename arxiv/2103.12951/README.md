# Goal Seeking Quadratic Unconstrained Binary Optimization (`arXiv:2103.12951v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, definitions, lemmas, and algorithmic invariants
from Amit Verma and Mark Lewis, *Goal Seeking Quadratic Unconstrained Binary Optimization*
(`arXiv:2103.12951v2`), built on canonical `Mathlib` and `PaperLib` carriers (`Matrix`,
`UnitCommitment.IsBinaryVec`, `Optimization.Qubo.quboObj`, and `hammingDist`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Monotonicity direction and logarithmic derivative of the local-optima estimator (Section 2,
   Lemma 1 and Equations (2)–(4), `targetQv8a.tex`, lines 177–195)**:
   - **Source statement**: Lemma 1 states that as the neighborhood radius $l$ increases, the
     estimate of the number of local optima increases. The proof substitutes the binomial-tail
     upper bound of Equation (3) into Equation (2),
     $$M(n, l) = \frac{2^n}{\sum_{i=0}^l \binom{n}{i}},$$
     obtaining the exponential expression
     $$\tilde{M}(n, l) = 2 \exp\!\left(-\frac{(n - 2l - 2)^2}{4(n - l - 1)}\right)$$
     in Equation (4), and states that $\frac{d}{dl}\log \tilde{M}(n, l)$ is a positive multiple of
     $[n - (l + 1)][n - (2l + 2)][n - 2l]$, concluding that $M(n, l)$ is increasing in $l$ for
     $n \ge 2l + 2$.
   - **Note**:
     1. *Direction of monotonicity of $M(n, l)$*: Because $\sum_{i=0}^l \binom{n}{i}$ is strictly
        increasing in $l$ for $0 \le l \le n$, its reciprocal $M(n, l) = 2^n / \sum_{i=0}^l
        \binom{n}{i}$ is **strictly decreasing** in $l$, not increasing. Equation (3) upper-bounds
        the denominator, so Equation (4) provides a *lower bound* $\tilde{M}(n, l) \le M(n, l)$
        whose slack shrinks as $l$ approaches $(n - 2)/2$; consequently, $\tilde{M}(n, l)$
        increases on $0 \le l \le (n - 2)/2$ even though $M(n, l)$ itself strictly decreases.
     2. *Logarithmic derivative factor*: Differentiating
        $\log \tilde{M}(n, l) = \log 2 - \frac{(n - 2l - 2)^2}{4(n - l - 1)}$ with respect to $l$
        yields
        $$\frac{d}{dl}\log \tilde{M}(n, l) = \frac{(n - 2l - 2)(3n - 2l - 2)}{4(n - l - 1)^2},$$
        whose numerator factors as $(n - 2l - 2)(3n - 2l - 2)$ rather than
        $(n - (l + 1))(n - (2l + 2))(n - 2l)$ (which agrees in sign on $0 \le l \le (n - 2)/2$).
   - **Formalized counterexample & repairs (`Papers/arxiv_2103_12951/Landscape.lean`)**:
     - Counterexample (`lemma1_counterexample`): for $n = 4$, $l_1 = 0$, $l_2 = 1$,
       $M(4, 0) = 16$ while $M(4, 1) = 16/5 < 16$.
     - Exact estimator repair (`localOptimaEstimate_strictAnti`,
       `two_le_localOptimaEstimate_of_two_mul_add_two_le`): $M(n, l)$ is strictly decreasing in $l$
       on $\{0, \dots, n\}$ and satisfies $M(n, l) \ge 2$ whenever $2l + 2 \le n$.
     - Lower-bound proxy repair (`deriv_log_lovaszLocalOptimaBound`,
       `lovaszLocalOptimaBound_strictMonoOn`): $\tilde{M}(n, l)$ has logarithmic derivative
       $\frac{(n - 2l - 2)(3n - 2l - 2)}{4(n - l - 1)^2}$ for $l \ne n - 1$ and is strictly
       increasing in $l$ on $\{l \in \mathbb{R} \mid 0 \le l \text{ and } 2l + 2 \le n\}$.

2. **Interval endpoint ordering (Section 2, Lemma 2, `targetQv8a.tex`, lines 197–209)**:
   - For the interval achievement function $AF(x) = (x'Qx - lb)(x'Qx - ub) \le 0$ to be
     equivalent to $x'Qx \in [lb, ub]$, the interval endpoints must satisfy $lb \le ub$ (if
     $lb > ub$, $[lb, ub]$ is empty whereas $(y - lb)(y - ub) \le 0$ holds on $[ub, lb]$).
     `GoalVariant.WellFormed` records this standard interval ordering hypothesis `lb ≤ ub` in
     `lemma2_interval` and `lemma2_goalAF_nonpos_iff`.

3. **Mean Hamming distance pair-count normalization (Section 4, `targetQv8a.tex`, line 329)**:
   - Section 4 writes the mean Hamming distance of a solution set $S$ as
     $\sum_{x, y \in S}^{x \neq y} h(x, y) / \binom{|S|}{2}$, which pairs an ordered-pair numerator
     (having $|S|(|S| - 1)$ nonzero terms) with an unordered-pair denominator $\binom{|S|}{2} =
     |S|(|S| - 1)/2$. To match the standard average pairwise Hamming distance (so that a
     two-element set $\{x, \mathrm{oneFlip}(x, i)\}$ has mean Hamming distance $1$, as in
     `meanHammingDist_pair_oneFlip`), `meanHammingDist` normalizes `orderedPairHammingSum S` by
     $|S|(|S| - 1)$.

## Source & Attribution

- **Title**: *Goal Seeking Quadratic Unconstrained Binary Optimization*
- **Author(s)**: Amit Verma, Mark Lewis
- **Copyright**: Copyright © 2021 Amit Verma, Mark Lewis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.12951 (`arXiv:2103.12951v2`); arXiv cs.AI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical statements and proofs in `targetQv8a.tex` are
formalized inside `namespace Papers.arxiv_2103_12951` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems.
Empirical runtime and solution-count benchmark tables (Section 4, Tables 1–2) are outside the
scope of deductive formalization.

### Module Structure

- [`Papers/arxiv_2103_12951.lean`](Papers/arxiv_2103_12951/): Root umbrella importing all submodules.
- [`Papers/arxiv_2103_12951/Defs.lean`](Papers/arxiv_2103_12951/Defs.lean):
  - Exact goal-seeking achievement function `exactAF Q t x = (xᵀ Q x - t)^2` and interval
    goal-seeking achievement function `intervalAF Q lb ub x = (xᵀ Q x - lb)(xᵀ Q x - ub)`, quartic
    expansions (`exactAF_expand`, `intervalAF_expand`), completed-square identity
    (`intervalAF_eq_sq_sub`), and global lower bound `-((ub - lb) / 2)^2` achieved at the
    midpoint `(lb + ub) / 2`.
  - Rosenberg quadratization penalty `rosenbergPenalty M xᵢ xⱼ z` and its exact binary enforcement
    characterization (`rosenbergPenalty_nonneg`, `rosenbergPenalty_eq_zero_iff`).
  - One-flip neighborhood `oneFlip` and exact $O(n)$ incremental QUBO objective update
    `oneFlipDelta` (`qubo_oneFlip_sub_eq_oneFlipDelta`, `exactAF_oneFlip_eq`,
    `intervalAF_oneFlip_eq`).
  - Landscape local-optima estimators `hammingBallCard`, `localOptimaEstimate` (Equation (2)),
    and `lovaszLocalOptimaBound` (Equation (4)).
  - Deterministic model of the Tabu Search heuristic (Algorithm 1): `TabuState`, `nonTabuIndices`,
    `bestNonTabuIndex`, `updateTenure`, `tabuStep`, `tabuSearchLoop`, and `tabuSearch`.
  - Mean Hamming distance diversity metric `meanHammingDist` and multi-target achievement
    functions `weightedMultiGoalAF` and `twoTargetExactAF`.
- [`Papers/arxiv_2103_12951/Landscape.lean`](Papers/arxiv_2103_12951/Landscape.lean):
  - Exact cardinality of Hamming balls in $\{0, 1\}^n$ (`card_hammingBall_eq_hammingBallCard`,
    connecting Equations (1) and (2)).
  - Concrete counterexample `lemma1_counterexample` ($n = 4, l_1 = 0, l_2 = 1$) and adjusted formulations
    for Section 2, Lemma 1 (`localOptimaEstimate_strictAnti`,
    `two_le_localOptimaEstimate_of_two_mul_add_two_le`, `deriv_log_lovaszLocalOptimaBound`, and
    `lovaszLocalOptimaBound_strictMonoOn`). See `## Formalization Notes`.
- [`Papers/arxiv_2103_12951/TabuSearch.lean`](Papers/arxiv_2103_12951/TabuSearch.lean):
  - Proof of Section 2, Lemma 2 (`lemma2_exact`, `lemma2_interval`, `lemma2_goalAF_nonpos_iff`):
    $AF(x^*) \le 0$ if and only if $x^*$ is a satisficing binary vector.
  - Algorithm 1 soundness and non-starvation invariants (`tabuSearch_isBinaryVec`,
    `tabuSearch_goalAF_nonpos`, `tabuSearch_sound`, `tabuSearchLoop_validTenureSchedule`,
    `tabuStep_hammingDist_eq_one`, `tabuStep_best_nonTabu`).
  - Integer open-to-closed interval equivalence (`int_open_interval_iff_closed`), mean Hamming
    distance bounds (`meanHammingDist_nonneg`, `meanHammingDist_le_dim`,
    `meanHammingDist_pair_oneFlip`), multi-target characterizations
    (`weightedMultiGoalAF_nonpos_iff`, `twoTargetExactAF_nonpos_iff`), and concrete $3 \times 3$
    symmetric QUBO witnesses (`sampleExactSat_witness`, `sampleIntervalSat_witness`,
    `sampleTabuSearch_mem`).
