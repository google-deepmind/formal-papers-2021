# A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

- **Authors**: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling Cheng
- **Title**: *A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations*
- **Preprint**: `arXiv:2104.09925v1` (https://arxiv.org/abs/2104.09925)

## Formalization Notes

The notes below record statement discrepancies in the compiled source
`bounds_paper.tex` (`arXiv:2104.09925v1`), together with their
formal counterexamples and amended statements in `Papers.arxiv_2104_09925`.

### 1. Theorem 4 (``, Section V, line 181, eq. (12)) — Omitted `+` Sign in Per-Group Entropy Bound

- **Source location**: `bounds_paper.tex`, lines 177–194
  (`arXiv:2104.09925v1`, Section V, Theorem 4 ``).
- **Printed statement**: Equation (12) (line 181) is typeset as
  \[
    R_T \ge \sum_{i=1}^k H(X_{i,1}) \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1}),
  \]
  without an addition sign between $H(X_{i,1})$ and $\sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})$.
- **Discrepancy explanation**: In the proof of Theorem 4 (lines 188–193, eq. (13)), the authors
  apply Theorem 1 (``) to each group $T_i$ to obtain the additive per-group
  bound
  \[
    R_{i,1} + R_{i,2} + \cdots + R_{i,|T_i|}
    \ge H(X_{i,1}) + \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})
  \]
  and then sum these bounds over $i = 1, \dots, k$. In the displayed statement of Theorem 4,
  however, the `+` sign inside the $i$-th summand was omitted, turning each group's sum into a
  product $H(X_{i,1}) \cdot \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})$:
  1. When $0 < H(X_{i,1}) \le 1$ and $\sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1}) > 0$
     (e.g. on correlated binary sensors), the printed product is strictly smaller than the joint
     Shannon entropy $H(X_1, \dots, X_N)$, so a total rate equal to the printed expression is
     unachievable by any Slepian–Wolf admissible rate allocation.
  2. When $H(X_{i,1}) > 2$ and $\sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1}) > 2$
     (e.g. on correlated sources over `Bool × Fin 8` with $H(X_{i,1}) = 4 \log 2$ and
     $H(X_{i,2} \mid X_{i,1}) = 3 \log 2$), the printed product exceeds the joint entropy
     $14 \log 2$ (14 bits), and there exists a Slepian–Wolf admissible rate allocation $R$ with
     $\mathrm{totalRate}(R) < \mathrm{printedDisjointProductBound}(X, P, T)$, directly refuting
     the literal `≥` inequality in eq. (12).
- **Formal counterexamples** (all under standard Lean axioms in
  `Papers/arxiv_2104_09925/ErrataCounterexamples.lean` and
  `Papers/arxiv_2104_09925/ErrataDirectRefutations.lean`):
  - **Direct `≥`-refutation**: `Papers.arxiv_2104_09925.exists_printedDisjointProductBound_gt_admissible_totalRate`
    (in nats) and `Papers.arxiv_2104_09925.exists_printedDisjointProductBoundBits_gt_admissible_totalRate`
    (in base-2 bits, both in `ErrataDirectRefutations.lean`) construct a four-node, two-group
    correlated system over `Bool × Fin 8`
    ($N = 4, k = 2$, $T_0 = \{0, 1\}$, $T_1 = \{2, 3\}$) satisfying `IsDisjointMarkovGrouping X P T`,
    $I(X_0; X_1) = I(X_2; X_3) = \log 2 > 0$, $H(X_1 \mid X_0) = H(X_3 \mid X_2) = 3 \log 2 > 0$,
    and exhibit an admissible allocation $R$ (`disjointCornerPoint`) with
    $\mathrm{totalRate}(R) = 14 \log 2 < 24 (\log 2)^2 = \mathrm{printedDisjointProductBound}(X, P, T)$
    (and $14 < 24$ in bits).
  - **Binary unachievability**: `Papers.arxiv_2104_09925.exists_printedDisjointProductBound_counterexample`
    (in nats) and `Papers.arxiv_2104_09925.exists_printedDisjointProductBoundBits_counterexample`
    (in base-2 bits, in `ErrataCounterexamples.lean`) show on a four-node correlated binary (`Bool`)
    system that no admissible rate allocation achieves total rate at or below the printed threshold.
- **Formalized statement**: Restoring the `+` sign from equation (13) yields
  \[
    R_T \ge \sum_{i=1}^k \left(H(X_{i,1}) + \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})\right),
  \]
  formalized and proved in `Papers/arxiv_2104_09925/DisjointGrouping.lean` as
  `Papers.arxiv_2104_09925.disjointTotalRateBound_eq_shannonEntropyRVReal`,
  `Papers.arxiv_2104_09925.disjointTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_disjointCornerPoint`, and
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le` (and in
  base-2 bits in `Papers/arxiv_2104_09925/SectionVBits.lean` as
  `Papers.arxiv_2104_09925.disjointTotalRateBoundBits_le_totalRate` and
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_bits_of_disjointTotalRateBoundBits_le`).

### 2. Lemma 2 (``, Section V, line 203, eq. (14)) — Omitted `+` Sign in Per-Group Markov Entropy Bound

- **Source location**: `bounds_paper.tex`, lines 199–209
  (`arXiv:2104.09925v1`, Section V, Lemma 2 ``).
- **Printed statement**: Equation (14) (line 203) is typeset as
  \[
    R_T \ge \sum_{i=1}^k H(X_{i,1}) \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}),
  \]
  again omitting the `+` sign between $H(X_{i,1})$ and $\sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1})$.
- **Discrepancy explanation**: The proof of Lemma 2 (lines 207–209) states that the result follows
  along the same line of reasoning as Theorem 4 (``), applying Lemma 1
  (``, eq. (8),
  $R_T \ge H(X_1) + \sum_{i=2}^N H(X_i \mid X_{i-1})$) within each disjoint group $T_i$ and
  summing over $i = 1, \dots, k$. As in Theorem 4, omitting the `+` sign turns each group's sum
  into a product that both is unachievable on binary sources and directly fails `totalRate R ≥ printed`
  on sources with $H(X_{i,1}) > 2$ and $H(X_{i,2} \mid X_{i,1}) > 2$.
- **Formal counterexamples**:
  - **Direct `≥`-refutation** (`Papers/arxiv_2104_09925/ErrataDirectRefutations.lean`):
    `Papers.arxiv_2104_09925.exists_printedDisjointProductBound_gt_admissible_totalRate` (nats)
    and `Papers.arxiv_2104_09925.exists_printedDisjointProductBoundBits_gt_admissible_totalRate`
    (bits) witness an admissible allocation $R$ on the same `Bool × Fin 8`
    `IsDisjointMarkovGrouping X P T` system with
    $\mathrm{totalRate}(R) < \mathrm{printedDisjointMarkovProductBound}(X, P, T)$ (and `< printedDisjointMarkovProductBoundBits` in bits).
  - **Binary unachievability** (`Papers/arxiv_2104_09925/ErrataCounterexamples.lean`):
    `Papers.arxiv_2104_09925.exists_printedDisjointProductBound_counterexample` (nats) and
    `Papers.arxiv_2104_09925.exists_printedDisjointProductBoundBits_counterexample` (bits) on
    binary sources.
- **Formalized statement**: Restoring the `+` sign from Lemma 1 yields
  \[
    R_T \ge \sum_{i=1}^k \left(H(X_{i,1}) + \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1})\right),
  \]
  formalized and proved in `Papers/arxiv_2104_09925/DisjointMarkovGrouping.lean` as
  `Papers.arxiv_2104_09925.disjointMarkovTotalRateBound_eq_shannonEntropyRVReal`,
  `Papers.arxiv_2104_09925.disjointMarkovTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_disjointMarkovCornerPoint`,
  `Papers.arxiv_2104_09925.totalRate_disjointMarkovCornerPoint`, and
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_disjointMarkovTotalRateBound_le`
  (and in base-2 bits in `Papers/arxiv_2104_09925/SectionVBits.lean` as
  `Papers.arxiv_2104_09925.disjointMarkovTotalRateBoundBits_le_totalRate` and
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_bits_of_disjointMarkovTotalRateBoundBits_le`).

### 3. Theorem 3 (`Section V`, lines 152–166) — Thresholding Weak Correlation Creates a Strict Converse Gap

- **Source location**: `bounds_paper.tex`, lines 152–166
  (`arXiv:2104.09925v1`, Section V, Theorem 3).
- **Note on formalization**: When weak pairwise correlation $0 < f_C(X_i, X_j) < \tau$ is zeroed
  out in the thresholded adjacency matrix $\boldsymbol{C}$ (`thresholdCorrMatrix fC τ`), the
  converse inequality $R_T \ge H(X_1) + \sum_{i=2}^N H(X_i \mid \mathcal{X}_{S_i})$ fails in
  general: the right-hand side is strictly *larger* than the joint Shannon entropy and can exceed
  admissible total rates (the paper's proof assumes conditional independence of non-neighbors given
  $S_i$). In `Papers/arxiv_2104_09925/CategorisedGrouping.lean` and
  `Papers/arxiv_2104_09925/SectionVBits.lean`, we prove:
  1. the unconditional upper inequality
     $H(X_1, \dots, X_N) \le \mathrm{graphCorrTotalRateBound}(X, P, \boldsymbol{C})$ together with
     Slepian–Wolf corner-point achievability (`graphCorrCornerPoint`);
  2. the exact converse lower bound `graphCorrTotalRateBound_le_totalRate` under the explicit graph
     conditional independence hypothesis `HasGraphCondIndep X P C`; and
  3. explicit strict-gap witnesses (`exists_thresholdCorrMatrix_strict_gap` in nats and
     `exists_thresholdCorrMatrix_strict_gap_bits` in bits) exhibiting an admissible rate allocation
     achieving total rate strictly below the thresholded bound.

## Source & Attribution

- **Title**: *A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations*
- **Author(s)**: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling Cheng
- **Copyright**: Copyright © 2021 Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.09925 (`arXiv:2104.09925v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, and theorems from `arXiv:2104.09925v1` are formalized and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in both
natural-logarithm entropy units (nats) and base-2 entropy units (bits/symbol). No external
megatheorem axioms or open conjectures are used.

In Section V (``):
- For Theorem 3 (thresholded correlation adjacency matrix $\boldsymbol{C}$ and lower-triangular
  correlation neighbor sets $S_i$), we prove both the unconditional conservative relationship
  $H(X_1, \dots, X_N) \le H(X_1) + \sum_{i=2}^N H(X_i \mid \mathcal{X}_{S_i})$ together with
  Slepian–Wolf corner-point achievability of any total rate at or above the right-hand side, and
  the exact converse total-rate lower bound under graph conditional independence
  (`HasGraphCondIndep`), together with concrete two-node witnesses (`exists_thresholdCorrMatrix_strict_gap`
  in nats and `exists_thresholdCorrMatrix_strict_gap_bits` in bits) where thresholding positive
  weak correlation $0 < f_C(X_1, X_0) < \tau$ yields an admissible rate allocation achieving
  strictly less than `graphCorrTotalRateBound` / `graphCorrTotalRateBoundBits`.
- For Theorem 4 (``) and Lemma 2 (``),
  where the displayed formulas in `arXiv:2104.09925v1` omit the `+` operator between $H(X_{i,1})$
  and $\sum_{j=2}^{|T_i|} H(X_{i,j} \mid \dots)$ that appears in equation (13) of the paper's
  proof, we prove the repaired additive bounds alongside both unachievability witnesses on binary
  sources and direct `≥`-refutation counterexamples on `Bool × Fin 8` sources (documented in
  `## Formalization Notes`).

## Section-to-Module Mapping

| Source section (`arXiv:2104.09925v1`) | Lean module | Main results |
|:--- |:--- |:--- |
| Section II (``) & Section III (``) | `Papers.arxiv_2104_09925.RateRegion` | $N$-node Slepian–Wolf admissible rate region (`IsSlepianWolfAdmissible`, `slepianWolfRegion`, `convex_slepianWolfRegion`, `2^N - 1` constraints), two-node rate region (`isSlepianWolfAdmissible_two_iff`, eqs. `\ref{eq:Rx}`–`\ref{eq:Rx+Ry}`) and strict inclusion in `sharedRateRegion` (Fig. 1), three-node rate region (`isSlepianWolfAdmissible_three_iff`, eq. `\ref{eq:multi-node}`), total rate (`totalRate`, Fig. 2) and joint-entropy lower bound (`shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible`), plus `coordBlock` congruence/monotonicity |
| Sections II–III (prefix conditioning & bit scaling) | `Papers.arxiv_2104_09925.PrefixRateBounds` | Sequential chain rule (`shannonEntropyRVReal_eq_add_sum_erase_zero`), subset-prefix conditioning admissibility (`isSlepianWolfAdmissible_of_subset_prefix_le`, `exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le`), and base-2 bit-rate scaling (`shannonEntropyRVBits`, `condEntropyRVBits`) |
| Section IV (``): Theorem 1 (``), dominant-face remark, Lemma 1 (``) | `Papers.arxiv_2104_09925.SingleGrouping` | Sequential chain-rule bound and corner point (`idealTotalRateBound`, `idealTotalRateBound_le_totalRate`, `idealCornerPoint`, `isSlepianWolfAdmissible_idealCornerPoint`), permuted dominant-face corner points (`slepianWolfDominantFace`, `idealCornerPointPerm`), discrete Markov-chain bound and corner point (`markovTotalRateBound`, `markovTotalRateBound_le_totalRate`, `markovCornerPoint`, Fig. 3), and base-2 bit-rate counterparts |
| Section IV (``): Theorem 2 (``) | `Papers.arxiv_2104_09925.CombinedGrouping` | Combined regular-and-Markov predicate and bound (`IsCombinedRegularMarkov`, `combinedRegularMarkovBound`, `combinedRegularMarkovBound_le_totalRate`), corner-point achievability (`combinedRegularMarkovCornerPoint`), and base-2 bit-rate counterparts |
| Section IV (``): Theorem 2 connected witness | `Papers.arxiv_2104_09925.CombinedGroupingWitness` | Concrete 5-node witness (`exists_nontrivial_combinedRegularMarkov_witness`) satisfying `IsCombinedRegularMarkov X P 2 1` where every consecutive pair `(X i, X (i+1))` is correlated (`¬ IndepFun`) while failing `IsDiscreteMarkovChain X P` |
| Section V (``): Thresholded matrix $\boldsymbol{C}$ & Theorem 3 | `Papers.arxiv_2104_09925.CategorisedGrouping` | Thresholded correlation matrix (`thresholdCorrMatrix`, `lowerCorrNeighbors`), Theorem 3 lower-triangular neighbor bound (`graphCorrTotalRateBound`, `shannonEntropyRVReal_le_graphCorrTotalRateBound`, `graphCorrCornerPoint`, `HasGraphCondIndep`, `graphCorrTotalRateBound_le_totalRate`), and strict-gap witness (`exists_thresholdCorrMatrix_strict_gap`) |
| Section V (``): Amended Theorem 4 (``, Fig. 4) | `Papers.arxiv_2104_09925.DisjointGrouping` | Increasing group enumeration (`groupNodeIndex`, `groupSources`), repaired additive disjoint grouping bound (`IsDisjointGrouping`, `disjointTotalRateBound`, `disjointTotalRateBound_le_totalRate`, `disjointCornerPoint`, `exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le`) |
| Section V (``): Amended Lemma 2 (``) | `Papers.arxiv_2104_09925.DisjointMarkovGrouping` | Repaired additive disjoint Markov bound (`IsDisjointMarkovGrouping`, `disjointMarkovTotalRateBound`, `disjointMarkovTotalRateBound_le_totalRate`, `disjointMarkovCornerPoint`, `exists_isSlepianWolfAdmissible_of_disjointMarkovTotalRateBound_le`), and 4-node 2-group witness |
| Section V base-2 bit-rate forms | `Papers.arxiv_2104_09925.SectionVBits` | Base-2 (bits/symbol) bounds and achievability for Theorem 3, Theorem 4, and Lemma 2 (`graphCorrTotalRateBoundBits`, `disjointTotalRateBoundBits`, `disjointMarkovTotalRateBoundBits`) plus `exists_thresholdCorrMatrix_strict_gap_bits` |
| Section V formalization notes: printed formulas & binary unachievability | `Papers.arxiv_2104_09925.ErrataCounterexamples` | Literal printed multiplicative formulas (`printedDisjointProductBound`, `printedDisjointProductBoundBits`, `printedDisjointMarkovProductBound`, `printedDisjointMarkovProductBoundBits`) and binary unachievability witnesses (`exists_printedDisjointProductBound_counterexample`, `exists_printedDisjointProductBoundBits_counterexample`) |
| Section V formalization notes: direct `≥`-refutations | `Papers.arxiv_2104_09925.ErrataDirectRefutations` | Direct `≥`-refutation witnesses on `Bool × Fin 8` sources (`exists_printedDisjointProductBound_gt_admissible_totalRate`, `exists_printedDisjointProductBoundBits_gt_admissible_totalRate`) constructing an admissible allocation with `totalRate R < printed` |
