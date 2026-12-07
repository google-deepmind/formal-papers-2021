# Revisiting the Auction Algorithm for Weighted Bipartite Perfect Matchings (`arXiv:2101.07155v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Megha Khosla and Avishek Anand,
*Revisiting the Auction Algorithm for Weighted Bipartite Perfect Matchings*
(`arXiv:2101.07155v1`, 2021).

## Formalization Notes

The following mathematical discrepancies were identified during the Lean 4 formalization of
Megha Khosla and Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
Matchings* (`arXiv:2101.07155v1`, `approach.tex` and `intro.tex`).
Each entry below cites the compiled source location, describes the counterexample proving the
literal printed statement false under the paper's standing assumptions, and points to the sharp
amended theorem proved in Lean 4 under standard Lean axioms.

---

### 1. Stopping Threshold Factor `n / 2` in `Procedure 2` (`approach.tex:36, 70`)

- **Source text**: `Procedure 2` (`MatchVertex`, line 70) and the prose on line 36 discard a left
  vertex `u` whenever `L(v) > (n / 2) * (w^{max} - w^{min} + ε)`, claiming that every label
  remains within this bound whenever a left-perfect matching exists.
- **Note**: For `n = |V| ≥ 3`, the maximum right-vertex label in a bipartite graph with a
  left-perfect matching can reach `(n - 1) * (w^{max} - w^{min} + ε)` along a path of length
  `2n - 1`, exceeding `(n / 2) * (w^{max} - w^{min} + ε)`.
- **Counterexample (`Papers.arxiv_2101_07155.paper_threshold_half_n_counterexample`)**:
  On a connected bipartite path graph `G : SimpleGraph (Fin 4 ⊕ Fin 4)` admitting a left-perfect
  matching, with `ε = 1` and edge weights in `[0, 1/10]`, `paperThreshold G w 1 = 11 / 5` discards
  one left vertex (`auctionDiscarded = 1`) and fails to return a perfect matching.
- **Formal repair**: Under `B ≥ (Fintype.card V : ℝ) * (wMax G w - wMin G w + ε)` (and
  `sufficientThreshold G w 1 = 33 / 10` in the `Fin 4 ⊕ Fin 4` witness), `auctionDiscarded = 0`
  and `auctionMatching` covers all of `U` (`auctionDiscarded_eq_zero_of_hasLeftPerfectMatching` in
  `LabelsAndOptimality.lean`). Note that on complete bipartite graphs (`Theorem 1(2)`) and on
  sufficiently large `(1 + η)`-expanders (`Theorem 1(1)`), `paperThreshold` does guarantee zero
  discards (`completeBipartite_discarded_eq_zero`, `theorem_one_complete_paperThreshold`,
  `theorem_one_sparse_arbitrary_weights_paperThreshold`).

### 2. Terminal Vertex Index and Length Range in `Lemma 1` (`approach.tex:141, 145`)

- **Source text**: Line 141 considers an even-length alternating path
  `B_t = (v_1, u_2, v_2, ..., u_{t/2 + 1}, v_{t/2 + 1})` for `4 ≤ t ≤ 2n - 4`, and `Lemma 1`
  (`approach.tex:145`) writes `L_p(v_{t/2})` on the left-hand side of the label inequality.
- **Note**: The last vertex of `B_t` is `v_{t/2 + 1}`, not the penultimate right vertex
  `v_{t/2}`, and the inequality holds starting at `t = 2` (`k = 1` alternating pair) and without
  the upper cap `t ≤ 2n - 4`. At `t = 4`, `L_p(v_2)` need not satisfy the 4-edge path bound.
- **Counterexample (`Papers.arxiv_2101_07155.lemma_one_index_counterexample`)**:
  On a connected bipartite graph `G : SimpleGraph (Fin 4 ⊕ Fin 4)` admitting a left-perfect
  matching, after `p = 3` moves with `t = 4` (`ε = 1`, `B = 100`), the penultimate vertex label
  is `L_3(v_2) = 22 > 3 = rhs`, while the terminal vertex label satisfies `L_3(v_3) = 3 ≤ 3`.
- **Formal repair (`lemma_one`, `lemma_one_iterate` in `LabelsAndOptimality.lean`)**: Proved
  for every even length `2k ≥ 2` (`1 ≤ k`) and the true terminal vertex `vs (Fin.last k)`.

### 3. Unweighted Shortest-Path Distance vs Alternating-Path Distance in `Corollary 1` (`approach.tex:162`)

- **Source text**: `Corollary 1` (`approach.tex:162`) defines `d_{P-1}(v)` as the length of the
  shortest unweighted path in `G` from `v` to a free vertex and asserts
  `L_{P-1}(v) ≤ (d_{P-1}(v) / 2) * (w^{max} - w^{min} + ε)`.
- **Note**: `Lemma 1` applies only along *alternating* paths (where every backward step uses
  an edge currently in the matching `M_p`). An unweighted shortest path in `G` to a free vertex
  need not be alternating, and `L_{P-1}(v)` can exceed `(d_{P-1}(v) / 2) * (w^{max} - w^{min} + ε)`.
- **Counterexample (`Papers.arxiv_2101_07155.corollary_one_unweighted_dist_counterexample`)**:
  On a connected bipartite graph `G : SimpleGraph (Fin 3 ⊕ Fin 3)` admitting a left-perfect
  matching, at the pre-final state (`m = 3`, `P = 4`, `ε = 1`), vertex `v = 1` has unweighted
  graph distance `G.dist (Sum.inr 1) (Sum.inr 0) = 2` to free vertex `0`, while
  `((2 : ℝ) / 2) * (1 - 0 + 1) = 2 < 4 = s_prev.label 1`.
- **Formal repair (`corollary_one_alternating`, `label_le_of_leftPerfect` in
  `LabelsAndOptimality.lean`)**: Proved using alternating right-to-right paths (`IsAlternatingRightPath`)
  to a free vertex, yielding the global bound `(Fintype.card V - 1) * (w^{max} - w^{min} + ε)`.

### 4. `OPT_G + nε` Approximation Claim Without a Left-Perfect Matching (`approach.tex:7–8, 199–201`)

- **Source text**: `Theorem 1` (`approach.tex:7–8`) states that for any weighted bipartite graph
  `G = (U ∪ V, E)` with `|U| ≤ |V| = n` and arbitrary weights, letting `OPT_G` denote the minimum
  weight of a maximum-cardinality matching, the Auction algorithm returns a maximum-cardinality
  matching of weight at most `OPT_G + nε`.
- **Note**: When `G` admits no left-perfect matching, the Auction algorithm can discard a
  light left vertex and output a maximum-cardinality matching whose weight exceeds `OPT_G + nε` by
  an arbitrarily large amount. (Notice `approach.tex:4` and `approach.tex:193–194` note that the
  approximation analysis assumes a perfect matching exists, whereas the theorem statement on lines
  `7–8` omits this hypothesis.)
- **Counterexample (`Papers.arxiv_2101_07155.non_perfect_matching_approx_counterexample`)**:
  Connected `Fin 4 ⊕ Fin 4` bipartite graph (`|U| = 4 ≤ 4 = |V|`, no left-perfect matching) with
  `ε = 1` where `OPT_G = 0` is attained by a size-3 maximum matching, while both `paperThreshold`
  and `sufficientThreshold` produce a size-3 maximum matching of weight `99 > 0 + 4 * 1`.
- **Formal repair (`lemma_two`, `lemma_two_perfect`, `theorem_one_complete`,
  `theorem_one_sparse_arbitrary_weights`)**: The `OPT_G + nε` (and sharper `OPT_G + |U| * ε`)
  guarantee holds whenever `G` admits a left-perfect matching (and `auctionDiscarded = 0`).

### 5. Missing `+ ε` Term and Proof Typos in `Theorem 1` Runtime Bounds (`intro.tex:47`, `approach.tex:4, 12, 14, 182–186`)

- **Source text**: `Theorem 1(1),(2)` (`approach.tex:12, 14, 186`; `intro.tex:47`) write
  `(w^{max} - w^{min}) / ε` without the `+ ε` additive term in the numerator. In addition, the
  proof on `approach.tex:182` writes `P ≥ ∑_{v ∈ V} L_{P-1}(v) + 1` (reversing the `≤` direction
  and omitting the `1 / ε` factor included on line 183) and applies the unweighted shortest-path
  distance bound (`Corollary 1` + `Theorem 2`) directly to arbitrary-weight sparse graphs.
- **Note**: When `w^{max} = w^{min}` (constant weights), `(w^{max} - w^{min}) / ε = 0`,
  whereas every non-trivial graph executes at least `|U|` moves and `∑_u deg(u)` comparisons.
- **Counterexample (`Papers.arxiv_2101_07155.runtime_omitted_eps_counterexample` in
  `CompleteAndGeneralBounds.lean`)**: On `K_{2,2}` (`Fin 2 ⊕ Fin 2`) with `w ≡ 0`, `ε = 1`,
  and either `B = paperThreshold G w 1` or `B = 2`, `wMax G w - wMin G w = 0`, yet
  `2 ≤ auctionMoves` and `4 ≤ auctionComparisons`, giving a counterexample to every bound of the form
  `C * n^2 * (wMax - wMin) / ε`.
- **Formal repair**: All runtime theorems include `+ ε` (`(wMax - wMin + ε) / ε`): `exists_prev_move_state` proves `(P : ℝ) ≤ (1 / ε) * (∑ v, L_{P-1}(v)) + 1`, `theorem_one_complete` and `theorem_one_complete_paperThreshold` prove `O(n^2 (wMax - wMin + ε) / ε)` on complete bipartite graphs, and `theorem_one_sparse_arbitrary_weights` proves the arbitrary-weight `O(n (wMax - wMin + ε) / ε)` move and `O(k n (wMax - wMin + ε) / ε)` comparison bounds on subcritical sparse random $k$-left-regular graphs (`m(n) ≤ α n` with `0 ≤ α < c^*_k`) via `(1 + η)` bipartite expansion (`exists_expansion_prob_tendsto`) and alternating-layer label decay (`expander_sum_label_le`).

### 6. Cited `Theorem 2` (`approach.tex:174–178`): Unweighted `LSA` Move Bound vs. Distance Sum

- **Source text**: `Theorem 2` (`approach.tex:174–178`) cites Khosla (2013) and Anand–Khosla (2016)
  for the bound `∑_{v ∈ V} d_{P-1}(v) = O(n)` with probability `1 - n^{-δ}` and in expectation,
  where `d_{P-1}(v)` is the unweighted shortest-path distance to a free vertex after move `P - 1`.
- **Note**: In `PaperLib`, `SimpleGraph.KLeftRegularConfig.exists_lsa_linear_bound` proves the
  unweighted Local Search Allocation (`LSA`) move-count bound `lsaMoves ≤ C * n` with probability
  `1 - n^{-δ}` and in expectation (corresponding to the reverse-direction inequality
  `lsaMoves ≤ ∑_{v ∈ V} L_{P-1}(v) + 1 ≤ (1/2) ∑_{v ∈ V} d^{alt}_{P-1}(v) + 1`), rather than bounding
  `∑_{v ∈ V} d_{P-1}(v)`. Moreover, on the positive-probability bad event where a connected
  component has no free vertex, the literal unweighted distance `d_{P-1}(v)` to a free vertex is
  undefined/infinite, whereas `lsaMoves` remains finite and linearly bounded in expectation.
- **Formalization**: `theorem_one_sparse_const_weight` uses `exists_lsa_linear_bound` directly
  via the constant-weight reduction (`auctionMoves_const_weight_eq_lsaMoves`), while the
  arbitrary-weight `theorem_one_sparse_arbitrary_weights` bypasses `Theorem 2` entirely and
  proves the `O(n (w^{max} - w^{min} + ε) / ε)` move bound via `(1 + η)` bipartite expansion
  (`exists_expansion_prob_tendsto`) and alternating-layer label decay (`expander_sum_label_le`).

## Source & Attribution

- **Title**: *Revisiting the Auction Algorithm for Weighted Bipartite Perfect Matchings*
- **Author(s)**: Megha Khosla, Avishek Anand
- **Copyright**: Copyright © 2021 Megha Khosla, Avishek Anand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07155 (`arXiv:2101.07155v1`); arXiv cs.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2101_07155/` reside inside `namespace Papers.arxiv_2101_07155`, built on canonical bipartite graph and random $k$-left-regular configuration carriers in `Mathlib` and `PaperLib.Combinatorics.RandomBipartite`.

- **Full formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: Every deterministic definition, algorithm invariant, `Proposition 1`, `Proposition 2`, repaired `Lemma 1`, repaired `Corollary 1`, zero-discard completeness, `Lemma 2` ($\varepsilon$-optimality), `Theorem 1(2)` (complete bipartite graphs), arbitrary-graph `Remark`, deterministic `(1 + η)`-expander layer bounds, constant-weight equivalence with unweighted Local Search Allocation (`LSA`), small-set `5/4`-expansion (`tendsto_small_set_expansion_prob`), weighted non-vacuity witnesses (`weighted_bipartite_nonvacuity`, `expander_weighted_witness`), all counterexamples in `ErrataCounterexamples` and `CompleteAndGeneralBounds`, and the asymptotic almost-sure and expected linear runtime bounds for sparse random $k$-left-regular bipartite graphs (`theorem_one_sparse_const_weight`, `theorem_one_sparse_const_weight_tendsto`, `theorem_one_sparse_arbitrary_weights`, `theorem_one_sparse_arbitrary_weights_paperThreshold`, via `SimpleGraph.KLeftRegularConfig.exists_lsa_linear_bound` and `SimpleGraph.KLeftRegularConfig.exists_expansion_prob_tendsto`) depend strictly on standard Lean axioms.
- **Source repairs and scope notes**: Compiled `main.tex` terminates at line 111 (`\end{document}`), comments out `\input{experiments}` and `\input{conclusion}`, and contains no figures. Five compiled statement discrepancies (threshold factor `n/2` vs `n`, `Lemma 1` vertex index and length range, `Corollary 1` unweighted vs alternating-path distance, missing left-perfect matching assumption in `Theorem 1`, and missing additive `+ ε` term plus reversed `P` inequality in `Theorem 1`), plus a note on cited `Theorem 2`, are documented with compiling counterexamples and proved repairs in `## Formalization Notes`. For sparse random $k$-left-regular graphs (`k ≥ 3`), the subcritical density hypothesis `|U| < c^*_k n` is formalized cleanly as `∀ᶠ n, (m n : ℝ) ≤ α * n` for any fixed `0 ≤ α < cuckooThreshold k`.

## Module Map

### Paper Modules (`Papers.arxiv_2101_07155`)

- [`Algorithm.lean`](Papers/arxiv_2101_07155/Algorithm.lean): Edge weight extrema (`wMax`, `wMin`), stopping thresholds (`paperThreshold`, `sufficientThreshold`), deterministic Gauss-Seidel Auction transition semantics (`AuctionState`, `chooseBest`, `updateLabel`, `auctionStep`, `AuctionTraceStep`, `auctionRun`), state invariants (`AuctionInv`), termination (`auctionRun_pending_eq_nil`), `Proposition 1` (`proposition_one`), `Proposition 2` (`proposition_two`), pre-final state bound (`exists_prev_move_state`), matching extraction (`auctionMatching`), and constant-weight reduction to `LSA` (`auctionMoves_const_weight_eq_lsaMoves`, `auctionDiscarded_const_weight_eq_lsaDiscarded`, `auctionMatching_const_weight_eq_lsaMatching`).
- [`LabelsAndOptimality.lean`](Papers/arxiv_2101_07155/LabelsAndOptimality.lean): Alternating right-to-right paths (`IsAlternatingRightPath`), repaired `Lemma 1` (`lemma_one`, `lemma_one_iterate`), repaired `Corollary 1` (`corollary_one_alternating`), global label upper bounds (`label_le_of_leftPerfect`, `chooseBest_label_le_of_leftPerfect`), zero-discard completeness (`auctionDiscarded_eq_zero_of_exists_injective`, `auctionDiscarded_eq_zero_of_hasLeftPerfectMatching`), and `Lemma 2` ($\varepsilon$-optimality: `lemma_two_of_discarded_eq_zero`, `lemma_two`, `lemma_two_perfect`).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2101_07155/ErrataCounterexamples.lean): Compiling bipartite counterexamples for the `Lemma 1` index/range typo, `Corollary 1` unweighted shortest-path distance, `Procedure 2` half-`n` stopping threshold, and non-perfect-matching `OPT_G + nε` failure (`Fin 4 ⊕ Fin 4`).
- [`CompleteAndGeneralBounds.lean`](Papers/arxiv_2101_07155/CompleteAndGeneralBounds.lean): Exact neighbor-comparison trace cost (`auctionStepComparisons`, `auctionComparisons`, `auctionComparisons_le_of_degree_le`, `auctionComparisons_eq_of_degree_eq`), `Theorem 1(2)` on complete bipartite graphs (`theorem_one_complete`, `theorem_one_complete_paperThreshold`), arbitrary bipartite `Remark` (`remark_arbitrary_graph_runtime`, `remark_arbitrary_graph_runtime_real`), sparse random constant-weight `Theorem 1(1)` (`theorem_one_sparse_const_weight`, `theorem_one_sparse_const_weight_tendsto`), omitted `+ ε` counterexample (`runtime_omitted_eps_counterexample`), and weighted `K_{3,3}` non-vacuity (`weighted_bipartite_nonvacuity`).
- [`SparseExpanderBounds.lean`](Papers/arxiv_2101_07155/SparseExpanderBounds.lean): Alternating-layer decay on `(1 + η)`-expanders (`expanderBadSet`, `expander_badSet_card_mul_le`, `expander_sum_label_le`, `expander_discarded_eq_zero`, `expander_auction_bounds`, `expander_auction_bounds_paperThreshold`), concrete `5 / 4`-expander witness (`expander_weighted_witness`), and arbitrary-weight sparse `Theorem 1(1)` (`theorem_one_sparse_arbitrary_weights`, `theorem_one_sparse_arbitrary_weights_paperThreshold`).
- `## Formalization Notes`: Source discrepancies, counterexamples, and formal repairs.

### Reusable Background Modules (`PaperLib.Combinatorics.RandomBipartite`)

- `PaperLib.Combinatorics.RandomBipartite.Basic`: `SimpleGraph.KSubset`, `SimpleGraph.KLeftRegularConfig`, `SimpleGraph.HasLeftPerfectMatching`, Hall characterizations, and uniform random $k$-left-regular measures `ProbabilityTheory.kLeftRegularMeasure`.
- `PaperLib.Combinatorics.RandomBipartite.Threshold`: Cuckoo hashing density threshold `SimpleGraph.cuckooThreshold` (`0 < c^*_k < 1`, bounds for `k = 3`).
- `PaperLib.Combinatorics.RandomBipartite.LocalSearchAllocation`: Deterministic unweighted `LSA` semantics (`SimpleGraph.LSAState`, `SimpleGraph.lsaStep`, `SimpleGraph.lsaRun`), deterministic invariants and base-case/sharpness theorems, and `SimpleGraph.KLeftRegularConfig.exists_lsa_linear_bound` under standard Lean axioms.
- `PaperLib.Combinatorics.RandomBipartite.Expansion`: Bipartite vertex expansion (`SimpleGraph.HasBipartiteExpansion`), Hall implication, `5 / 4` small-set expansion (`tendsto_small_set_expansion_prob`), and subcritical `(1 + η)`-expansion (`exists_expansion_prob_tendsto`) under standard Lean axioms.

## Correspondence with Source Paper (`approach.tex`)

| Compiled Item | Location | Lean Declaration(s) | Status |
|:--- |:--- |:--- |:--- |
| `Algorithm 1` & `Procedure 2` | `approach.tex:49–82` | `auctionStep`, `AuctionTraceStep`, `auctionRun`, `auctionMatching`, `paperThreshold`, `sufficientThreshold` | Amended threshold (`n` vs `n/2`; see `## Formalization Notes`) |
| `Proposition 1` | `approach.tex:101–111` | `proposition_one` | Faithful |
| `Proposition 2` | `approach.tex:113–136` | `proposition_two` | Faithful |
| `Lemma 1` | `approach.tex:141–159` | `IsAlternatingRightPath`, `lemma_one`, `lemma_one_iterate` | Repaired index `v_{t/2+1}` and `t = 2k ≥ 2` (`## Formalization Notes`) |
| `Corollary 1` | `approach.tex:161–167` | `corollary_one_alternating`, `label_le_of_leftPerfect` | Repaired alternating-path distance (`## Formalization Notes`) |
| `Theorem 2` | `approach.tex:174–178` | `KLeftRegularConfig.exists_lsa_linear_bound` | Proves unweighted `lsaMoves ≤ C * n` bound (`## Formalization Notes`) |
| `Lemma 2` | `approach.tex:199–231` | `lemma_two_of_discarded_eq_zero`, `lemma_two`, `lemma_two_perfect` | Faithful (left-perfect matching explicit) |
| `Theorem 1(2)` (complete graphs) | `approach.tex:14, 185–186` | `completeBipartite_discarded_eq_zero`, `theorem_one_complete`, `theorem_one_complete_paperThreshold` | Repaired `+ ε` additive term (`## Formalization Notes`) |
| `Remark` (arbitrary graphs) | `approach.tex:188` | `remark_arbitrary_graph_runtime`, `remark_arbitrary_graph_runtime_real` | Faithful (`O(n^2 d (w^{max} - w^{min} + ε) / ε)`) |
| `Theorem 1(1)` (sparse constant weight) | `approach.tex:11–12` | `theorem_one_sparse_const_weight`, `theorem_one_sparse_const_weight_tendsto` | Proved via `Theorem 2` (`LSA` reduction) |
| `Theorem 1(1)` (sparse arbitrary weights) | `approach.tex:7–12, 181–184` | `expander_auction_bounds`, `theorem_one_sparse_arbitrary_weights`, `theorem_one_sparse_arbitrary_weights_paperThreshold` | Proved via `(1+η)`-expansion; repaired `+ ε` and left-perfect assumption (`## Formalization Notes`) |
| Weighted non-vacuity | — | `weighted_bipartite_nonvacuity`, `expander_weighted_witness` | Standard Lean axioms |
