# Efficient QUBO Transformation for Higher Degree Pseudo Boolean Functions (`arXiv:2107.11695`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, worked examples, and QUBO reduction theorems in Amit Verma, Mark Lewis, and Gary Kochenberger, *Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions* (`arXiv:2107.11695`, source `max3satv5.tex`).

## Formalization Notes

The following two statements in Section 3 (``) of Amit Verma, Mark Lewis, and Gary Kochenberger, *Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions* (`arXiv:2107.11695`, `max3satv5.tex`), require additional hypotheses in general. Both the valid regimes and explicit counterexamples are formalized in [`PenaltyBound.lean`](Papers/arxiv_2107_11695/PenaltyBound.lean).

### 1. Frequency Dominance in Minimum Pair Covers (Section 3, Lemma 1)

- **Source location**: `arXiv:2107.11695` (`max3satv5.tex`, Section 3, Lemma 1, lines 190–196).
- **Statement in source**: Lemma 1 asserts that in order to minimize the number of auxiliary variables, a quadratic subterm $x_i x_j$ is always included in an optimal cover whenever its frequency count $f(x_i x_j)$ strictly exceeds $f(x_i x_k)$ and $f(x_j x_k)$ in every cubic term $x_i x_j x_k$ containing $x_i x_j$.
- **Note**:
  - When $f(x_i x_j) \le 2$, the exchange argument holds: any minimum pair cover that omits $p = \{x_i, x_j\}$ must use at most two distinct pairs $q_1, q_2$ to cover the at most two triples containing $p$, and since $f(q_1), f(q_2) < f(p) \le 2$, each of $q_1, q_2$ covers only its single triple and can be replaced by $p$ without increasing the cover size (`Papers.arxiv_2107_11695.mem_of_isMinimumPairCover_of_pairFreq_le_two`).
  - When $f(x_i x_j) \ge 3$, a competing pair $q_r$ inside a triple $e_r \supset p$ can have frequency $2$ by also covering an external triple $e'_r \not\supset p$. Consider the 6-triple instance on 8 variables (`lemma1CounterTriples` in `PenaltyBound.lean`):
    $$C = \{\{1,2,3\},\, \{1,2,4\},\, \{1,2,5\},\, \{1,3,6\},\, \{1,4,7\},\, \{1,5,8\}\}.$$
    Here $f(x_1 x_2) = 3$, whereas in the three triples containing $\{1, 2\}$ the competing pairs have frequencies $f(x_1 x_3) = f(x_1 x_4) = f(x_1 x_5) = 2$ and $f(x_2 x_3) = f(x_2 x_4) = f(x_2 x_5) = 1$, so $\{1, 2\}$ strictly dominates every competing pair in every triple it belongs to. However, $\{\{1, 3\}, \{1, 4\}, \{1, 5\}\}$ is a valid pair cover of cardinality $3$, whereas any pair cover containing $\{1, 2\}$ must still cover the disjoint triples $\{1, 3, 6\}$, $\{1, 4, 7\}$, and $\{1, 5, 8\}$ using three further pairs and therefore has cardinality at least $4$.
- **Formalization**:
  - Valid regime ($f(p) \le 2$): `Papers.arxiv_2107_11695.mem_of_isMinimumPairCover_of_pairFreq_le_two`.
  - Counterexample ($f(p) = 3$): `Papers.arxiv_2107_11695.lemma1CounterTriples` and `Papers.arxiv_2107_11695.lemma1Counterexample_not_mem_optimal`.

### 2. Mixed-Sign Cubic Coefficients in the Penalty Lower Bound (Section 3, Equation `(3)`)

- **Source location**: `arXiv:2107.11695` (`max3satv5.tex`, Section 3, Equations `(2)`–`(3)`, `` and ``, lines 205–212).
- **Statement in source**: Equation `(2)` defines $M_{LB}$ as the maximum over binary assignments with positive Rosenberg penalty denominator of
  $$\frac{\sum_{i < j < k} a_{ijk}(x_i x_j x_k - y_{ij} x_k)}{\sum_{i < j} (x_i x_j - 2 x_i y_{ij} - 2 x_j y_{ij} + 3 y_{ij})},$$
  and Equation `(3)` simplifies this to
  $$M_{LB} = \max_{x_i x_j = y_{ij}} \max\Big(\sum_k a_{ijk},\; -\sum_k a_{ijk}\Big).$$
- **Note**:
  - For a fixed auxiliary pair $p = \{i, j\}$ with $x_i = x_j = 1$ and $y_{ij} = 0$, the third variables $x_k \in \{0, 1\}$ may be chosen independently for each cubic term assigned to $p$, so setting $x_k = 1$ when $a_{ijk} > 0$ and $x_k = 0$ when $a_{ijk} < 0$ yields $\sum_{k : a_{ijk} > 0} a_{ijk}$ (and symmetrically $-\sum_{k : a_{ijk} < 0} a_{ijk}$ when $x_i + x_j = 1$ and $y_{ij} = 1$). The true supremum of Equation `(2)` is therefore
    $$M_{\mathrm{true}} = \max_{p} \max\Big(\sum_{k : a_{ijk} > 0} a_{ijk},\; -\sum_{k : a_{ijk} < 0} a_{ijk}\Big)$$
    (`Papers.arxiv_2107_11695.nlpRatio_le_exactPenaltyBound` and `Papers.arxiv_2107_11695.exists_binary_nlpRatio_eq_pairPenaltyThreshold`).
  - Equation `(3)` agrees with $M_{\mathrm{true}}$ whenever all cubic coefficients assigned to each auxiliary pair $p$ have the same sign (`exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign`), such as in Equation `(4)` where all coefficients are $+1$. When positive and negative coefficients share the same auxiliary pair—for example $x_1 x_2 x_3 - x_1 x_2 x_4$ covered by $y_{12}$—Equation `(3)` gives $\max(1 - 1, -(1 - 1)) = 0$, whereas at $(x_1, x_2, x_3, x_4, y_{12}) = (1, 1, 1, 0, 0)$ the ratio in Equation `(2)` equals $1$ (and $M = 0$ fails to enforce $y_{12} = x_1 x_2$).
- **Formalization**:
  - Exact Equation `(2)` bound and attainment: `Papers.arxiv_2107_11695.exactPenaltyBound`, `Papers.arxiv_2107_11695.nlpRatio_le_exactPenaltyBound`, `Papers.arxiv_2107_11695.exists_binary_nlpRatio_eq_pairPenaltyThreshold`.
  - Uniform-sign equivalence: `Papers.arxiv_2107_11695.exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign`.
  - Mixed-sign counterexample: `Papers.arxiv_2107_11695.mixedSignTerms`, `Papers.arxiv_2107_11695.mixedSign_paperPenaltyBound_lt_exactPenaltyBound`.

## Source & Attribution

- **Title**: *Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions*
- **Author(s)**: Amit Verma, Mark Lewis, Gary Kochenberger
- **Copyright**: Copyright © 2021 Amit Verma, Mark Lewis, Gary Kochenberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11695 (`arXiv:2107.11695v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2107_11695` and are re-exported by [`Papers/arxiv_2107_11695.lean`](Papers/arxiv_2107_11695/):

- [`Rosenberg.lean`](Papers/arxiv_2107_11695/Rosenberg.lean) (Sections 1–2):
  - `quboMaxObj`, `IsQUBOMaxSol`, `upperTriangularize`, `quboMaxObj_upperTriangularize_eq_of_isBinaryVec`, `exists_isQUBOMaxSol`: QUBO maximization objective $c + x^T Q x$ on binary vectors (`UnitCommitment.IsBinaryVec`) and upper-triangular matrix normalization.
  - `rosenbergPenalty`, `rosenbergPenalty_mem_values`, `rosenbergPenalty_nonneg`, `rosenbergPenalty_eq_zero_iff`, `abs_sub_mul_le_rosenbergPenalty`: exact properties of the Rosenberg quadratization penalty $p(x, y, z) = xy - 2xz - 2yz + 3z$ on $\{0, 1\}^3$.
  - `CubicTerm`, `PairCoverAssignment`, `cubicObj`, `rosenbergObj`, `exactPenaltyBound`, `isMax_rosenbergObj_iff_of_gt`: cubic pseudo-Boolean objectives, pair-cover variable substitutions, the exact penalty threshold $M_{\mathrm{true}}$, and global optimality equivalence when $M > M_{\mathrm{true}}$.
- [`PenaltyBound.lean`](Papers/arxiv_2107_11695/PenaltyBound.lean) (Section 3):
  - `nlpNumerator`, `nlpDenominator`, `nlpRatio`, `nlpRatio_le_exactPenaltyBound`, `exists_binary_nlpRatio_eq_pairPenaltyThreshold`: exact characterization of the supremum of the nonlinear fractional program in Equation `(2)` over binary assignments with positive denominator.
  - `paperPenaltyBound`, `paperPenaltyBound_le_exactPenaltyBound`, `exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign`, `eq4_penaltyBound_eq_four`, `mixedSign_paperPenaltyBound_lt_exactPenaltyBound`: Equation `(3)`, its equivalence with Equation `(2)` when coefficients sharing an auxiliary variable have uniform sign, the worked example in Equation `(4)` ($M_{LB} = 4$), and a mixed-sign counterexample.
  - `IsPairCover`, `IsMinimumPairCover`, `pairFreq`, `IsStrictlyDominantPair`, `mem_of_isMinimumPairCover_of_pairFreq_le_two`, `lemma1Example_frequencies_and_optimal_cover`, `lemma1Counterexample_not_mem_optimal`: auxiliary-variable pair-cover model for Lemma 1, proof in the regime $\mathrm{pairFreq}(p) \le 2$, the 6-term worked example, and a 6-term counterexample at $\mathrm{pairFreq}(p) = 3$.
- [`Max3SAT.lean`](Papers/arxiv_2107_11695/Max3SAT.lean) (Sections 2 and 4):
  - `ThreeClause`, `ThreeClause.isSatisfied`, `ThreeClause.rewardPoly`, `rewardPoly_eq_zeroNeg`, `rewardPoly_eq_oneNeg`, `rewardPoly_eq_twoNeg`, `rewardPoly_eq_threeNeg`, `sum_rewardPoly_boolToRealVec`: the four cubic clause reward polynomials `(i)–(iv)` and exact equality of their sum with the number of satisfied clauses.
  - `exampleClauses`, `exampleQMatrix`, `exampleOptVec`, `exampleQMatrix_eq_penalized_obj`, `exampleOptVec_isQUBOMaxSol`: complete formalization of the Subsection 2.1 example, its $5 \times 5$ upper-triangular QUBO matrix $Q$, and global optimality of $(0, 1, 1, 1, 0)$ with objective value $4$.
  - `Max3SATCubicDecomp`, `compiledRawQUBOMatrix`, `compiledUpperTriangularQUBO`, `quboMaxObj_compiledUpperTriangularQUBO_eq`, `algo1_max_qubo_iff_max_sat`: end-to-end compilation of a Max 3-SAT instance into an upper-triangular QUBO matrix (Algorithm 1) and proof that maximizing the compiled QUBO recovers the maximum number of satisfied clauses.

## Scope

- Every definition, lemma, theorem, worked example, and counterexample in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.
- Two claims in Section 3 of `arXiv:2107.11695` hold under natural side conditions and admit counterexamples in full generality; both the valid regimes and explicit counterexamples are formalized in `PenaltyBound.lean` and documented in `## Formalization Notes`.
- Section 5 (`Computational Experiments`, Tables 1–2) reports empirical runtime and heuristic solver statistics on SATLIB benchmark instances rather than mathematical theorems and is outside the mathematical scope of the formalization.
