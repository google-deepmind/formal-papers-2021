# The Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Michael Haythorpe and Alex Newcombe, *The Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles*, `arXiv:2103.01406v2` (`2021-03-01`), `sdresultsels.tex`.

All counterexamples and sharp amended theorems listed below compile in Lean 4 under `namespace Papers.arxiv_2103_01406` and **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Prism Graph $P_2 \mathbin{\square} C_3$ (Theorem 20 and Section 5, Lemmas 11–15)

- **Source statement**: Theorem 20 states for all $n \ge 3$ that $\gamma_s(P_2 \mathbin{\square} C_n) = 3n / 4$ when $n \equiv 0 \pmod{8}$ and $\lceil (3n + 1) / 4 \rceil$ otherwise (giving $\lceil (3 \cdot 3 + 1) / 4 \rceil = 3$ at $n = 3$). In Section 5, Lemma 11 (unlabelled, line 315) asserts for arbitrary $k$ that no two neighbouring copies of $P_2$ have the same type when $|S| = \lceil (3k - 3) / 4 \rceil$, Lemma 13 asserts that any type-`2` copy forces $k \equiv 0 \pmod{4}$ and type-`0` neighbours, and Lemma 15 asserts that $|S| = \lceil (3k - 3) / 4 \rceil$ forces $k \equiv 0 \pmod{4}$.
- **Counterexample**: At $k = n = 3$, $S = \{(0, 0), (1, 0)\}$ is a secure dominating set of $P_2 \mathbin{\square} C_3$ of cardinality $2 = \lceil (3 \cdot 3 - 3) / 4 \rceil < 3$:
  - Its two empty columns (`1` and `2`) share a common neighbour in $S$, so the edge-deletion step of Lemma 11 fails at $k = 3$ and requires $4 \le k$.
  - Column `0` has type `2` with type-`0` neighbours, yet $3 \not\equiv 0 \pmod{4}$, so both Lemma 13 and Lemma 15 also fail at $k = 3$ and require $4 \le k$.
  - Verified in [`P2CycleMobiusPre.lean`](Papers/arxiv_2103_01406/P2CycleMobiusPre.lean) as `secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three` (`secureDominationNumber (pathGraph 2 □ cycleGraph 3) = 2`).
- **Formalization**: Lemmas 11, 13, and 15 are formalized with the sharp guard $4 \le k$ (and Lemma 12 adds the implicit proper-block guard $1 \le l < k$ needed when deleting a block to obtain $P_2 \mathbin{\square} P_{k-l}$, while Lemma 14 carries the uniform Section 5 guard $4 \le k$) in [`P2CycleMobiusPre.lean`](Papers/arxiv_2103_01406/P2CycleMobiusPre.lean). Theorem 20 holds unconditionally for all $n \ge 4$ (`secureDominationNumber_pathGraph_two_boxProd_cycleGraph`), and for all $n \ge 3$ with the $n = 3$ value `2` (`secureDominationNumber_pathGraph_two_boxProd_cycleGraph_of_three_le`) in [`P2CycleMobius.lean`](Papers/arxiv_2103_01406/P2CycleMobius.lean).

### 2. Winter's Four-Term Formula Remark (Section 5, line 389)

- **Source statement**: The concluding remark of Section 5 writes Winter's conjectured formula for $\gamma_s(P_2 \mathbin{\square} C_n)$ with ceiling brackets:
  $\lceil \frac{n+7}{8} \rceil + \lceil \frac{n+4}{8} \rceil + \lceil \frac{n+2}{4} \rceil + \lceil \frac{n+1}{4} \rceil$, and also cites Theorem 32 instead of Theorem 20.
- **Counterexample**: With ceiling brackets, at $n = 4$ the expression equals $\lceil 11/8 \rceil + \lceil 8/8 \rceil + \lceil 6/4 \rceil + \lceil 5/4 \rceil = 2 + 1 + 2 + 2 = 7 \ne 4 = \gamma_s(P_2 \mathbin{\square} C_4)$, verified as `winter_ceil_formula_ne_at_four` in [`P2CycleMobius.lean`](Papers/arxiv_2103_01406/P2CycleMobius.lean).
- **Formalization**: With floor brackets, $(n + 7) / 8 + (n + 4) / 8 + (n + 2) / 4 + (n + 1) / 4$ agrees with $\gamma_s(P_2 \mathbin{\square} C_n)$ for all $n \ge 4$ (`winter_floor_formula_eq` in [`P2CycleMobius.lean`](Papers/arxiv_2103_01406/P2CycleMobius.lean)).

### 3. Threshold $k \ge 8$ in Empty-Column Lemma for $P_3 \mathbin{\square} P_k$ (Lemma 23, line 414)

- **Source statement**: Lemma 23 states without an explicit lower bound on $k$ that any secure dominating set $S$ of $P_3 \mathbin{\square} P_k$ with $|S| = k + 1$ has $m_0 > 0$. The proof considers the first four and last four copies of $P_3$ separately and concludes $m_2 > 2$ (actually $m_2 \ge 2$), which requires $k \ge 8$ so those two four-column windows are disjoint.
- **Counterexamples**: For $k = 2$ and $k = 7$, $P_3 \mathbin{\square} P_k$ admits secure dominating sets of cardinality $k + 1$ with zero empty columns (`m_0 = 0`), namely `finsetOfCols ![2, 5]` on $P_3 \mathbin{\square} P_2$ and `finsetOfCols ![2, 1, 4, 3, 4, 1, 2]` on $P_3 \mathbin{\square} P_7$ (`exists_card_eq_succ_typeCount_zero_eq_zero_fin2` and `exists_card_eq_succ_typeCount_zero_eq_zero_fin7` in [`P3Path.lean`](Papers/arxiv_2103_01406/P3Path.lean)).
- **Formalization**: `typeCount_zero_pos_of_card_eq_succ` in [`P3Path.lean`](Papers/arxiv_2103_01406/P3Path.lean) establishes $0 < m_0$ for all $k \ge 8$.

### 4. Index Shift at $n \in \{8, 9, 10\}$ for $P_3 \mathbin{\square} P_n$ (Theorem 24, lines 438–440)

- **Source statement**: Both the Section 6 overview (lines 407–408) and Theorem 24 state that $\gamma_s(P_3 \mathbin{\square} P_n) = n + 1$ for $n \le 8$ or $n = 10$, and $n + 2$ for $n = 9$ or $n \ge 11$.
- **Counterexamples**: Direct exact values show a one-step index shift at $n = 8, 9, 10$ (proved in [`P3PathExact.lean`](Papers/arxiv_2103_01406/P3PathExact.lean)):
  - $\gamma_s(P_3 \mathbin{\square} P_8) = 10 = 8 + 2$ (`secureDominationNumber_pathGraph_three_boxProd_pathGraph_eight`, exhaustive elimination of size-`9` configurations);
  - $\gamma_s(P_3 \mathbin{\square} P_9) = 10 = 9 + 1$ (`secureDominationNumber_pathGraph_three_boxProd_pathGraph_nine`, witnessed by `finsetOfCols ![2, 5, 0, 2, 5, 2, 0, 5, 2]`);
  - $\gamma_s(P_3 \mathbin{\square} P_{10}) = 12 = 10 + 2$ (`secureDominationNumber_pathGraph_three_boxProd_pathGraph_ten`, exhaustive elimination of size-`11` configurations).
- **Formalization**: For all $n \ge 2$, $\gamma_s(P_3 \mathbin{\square} P_n) = n + 1$ when $2 \le n \le 7$ or $n = 9$, and $n + 2$ when $n = 8$ or $n \ge 10$ (`secureDominationNumber_pathGraph_three_boxProd_pathGraph` in [`P3PathExact.lean`](Papers/arxiv_2103_01406/P3PathExact.lean)).

### 5. Missing Adjacent-Distinctness Hypothesis in Periodicity Theorem (Theorem 25, line 461)

- **Source statement**: Theorem 25 states that if $S$ is a secure dominating set for $P_3 \mathbin{\square} C_n$ containing the pattern `111111`, then the first and fourth copies in the pattern have the same vertex in $S$. Its proof (line 463) explicitly inspects only configurations in which *"no neighbouring copies share the same vertex in $S$"*, but omits that hypothesis from the theorem statement.
- **Counterexample**: On $P_3 \mathbin{\square} C_7$, `S = finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4]` (`|S| = 8`) is secure dominating and contains six consecutive type-`1` copies at columns `6, 0, 1, 2, 3, 4` (masks `[4, 1, 2, 2, 1, 4]`), yet its first copy (`colFinset S 6 = {2}`) differs from its fourth copy (`colFinset S 2 = {1}`), verified as `exists_pattern_111111_colFinset_ne_fin7` in [`P3CyclePatterns.lean`](Papers/arxiv_2103_01406/P3CyclePatterns.lean).
- **Formalization**: Assuming adjacent type-`1` copies in the window differ (`colFinset S (s + j) ≠ colFinset S (s + j + 1)` for `j < 5`), period `3` holds for all $n \ge 3$ (`colFinset_add_three_eq_of_six_type_one`); when $|S| = k + 1$ and $k = 8$ or $k \ge 10$, adjacent distinctness holds automatically (`colFinset_add_three_eq_of_six_type_one_card_eq_succ` in [`P3CyclePatterns.lean`](Papers/arxiv_2103_01406/P3CyclePatterns.lean)).

### 6. Exceptional Case $k = 7$ and Pattern Length in Corollary 26 (line 532)

- **Source statement**: Corollary 26 states that if $S$ is a secure dominating set for $P_3 \mathbin{\square} C_k$ with $k \equiv 1 \pmod{3}$ and $|S| = k + 1$ containing the pattern `1111`, then the first three copies in that pattern each contain a different vertex in $S$. Its proof applies Theorem 25 (which requires `111111`) and claims $|S| \ge \gamma_s(P_3 \mathbin{\square} P_k) \ge n + 1$ (meaning $k + 2$ for large $k$, whereas $\gamma_s(P_3 \mathbin{\square} P_7) = 8 = 7 + 1$).
- **Counterexample**: At $k = 7$ ($7 \equiv 1 \pmod{3}$), `finsetOfCycleCols ![1, 2, 2, 1, 4, 3, 4]` has $|S| = 8 = 7 + 1$ and pattern `1111` on columns `0, 1, 2, 3` (`[1, 2, 2, 1]`), with `colFinset S 1 = colFinset S 2 = {1}` (`exists_pattern_1111_colFinset_eq_fin7` in [`P3CyclePatterns.lean`](Papers/arxiv_2103_01406/P3CyclePatterns.lean)).
- **Adjusted formulations**:
  1. For six consecutive distinct type-`1` copies on any $P_3 \mathbin{\square} C_n$ (`n ≥ 3`), the first three copies are pairwise distinct (`pairwise_colFinset_ne_of_six_type_one`, and without distinctness hypothesis when `k = 8` or `10 ≤ k` and `|S| = k + 1`, `pairwise_colFinset_ne_of_six_type_one_card_eq_succ` in [`P3CyclePatterns.lean`](Papers/arxiv_2103_01406/P3CyclePatterns.lean)). This `111111` formulation is the genuinely non-vacuous structural lemma used upstream by Corollary 27 and Lemma 28.
  2. For four consecutive type-`1` copies (`1111`) under `|S| = k + 1` and $k \equiv 1 \pmod{3}$, the literal $k \ne 7$ statement holds (`pairwise_colFinset_ne_of_four_type_one_of_card_eq_succ` in [`P3Cycle.lean`](Papers/arxiv_2103_01406/P3Cycle.lean)); its $k \ge 10$ branch is discharged vacuously from Theorem 32 (since $\gamma_s(P_3 \mathbin{\square} C_k) = k + 2$ for $k \equiv 1 \pmod{3}$, $k \ge 10$).

### Proof-Argument and Threshold Notes (Section 7)

- **Lemma 29 (lines 580–584)**: The proof cites Lemma 4 (which outputs a cycle product $P_3 \mathbin{\square} C_{k-l}$) while writing $|S| \ge \gamma_s(P_3 \mathbin{\square} P_{k-l}) + l$, and concludes $k - l \in \{4, 7\}$. On the path product $P_3 \mathbin{\square} P_m$, $\gamma_s(P_3 \mathbin{\square} P_m) = m + 1$ also holds at $m \in \{5, 6, 9\}$ (for instance, $\gamma_s(P_3 \mathbin{\square} P_9) = 10$ in [`P3PathExact.lean`](Papers/arxiv_2103_01406/P3PathExact.lean) via `secureDominationNumber_pathGraph_three_boxProd_pathGraph_nine`, so $m = 9 \notin \{4, 7\}$ satisfies $(m + 1) + l = (m + l) + 1$ even when $m \ge 8$). Using `cycle_trim_to_path` and ruling out `m = 9` structurally, `typeCount_three_eq_zero_of_card_eq_succ` in [`P3CycleStructural.lean`](Papers/arxiv_2103_01406/P3CycleStructural.lean) proves $m_3 = 0$ for all $k \ge 3$ with $k \equiv 1 \pmod{3}$ and $\gamma_s(P_3 \mathbin{\square} C_{k-3}) = k - 1$.
- **Lemma 31 and Theorem 32 at $k = 28$ (lines 607–627)**: The proof of Lemma 31 cites Lemma 31 instead of Lemma 28, states $k \le 14$ (actually $k \le 13$), and states the lemma threshold as $k \ge 29$ even though Theorem 32 begins induction at $k \ge 27$ (leaving $k = 28 \equiv 1 \pmod{3}$ outside $k \ge 29$). Using `two_le_typeCount_zero_of_thirteen_le` (covering all $k \ge 13$ with $k \equiv 1 \pmod{3}$) in [`P3CycleMid.lean`](Papers/arxiv_2103_01406/P3CycleMid.lean), `secureDominationNumber_pathGraph_three_boxProd_cycleGraph` in [`P3Cycle.lean`](Papers/arxiv_2103_01406/P3Cycle.lean) closes the induction for all $k \ge 27$.

## Source & Attribution

- **Title**: *The Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles*
- **Author(s)**: Michael Haythorpe, Alex Newcombe
- **Copyright**: Copyright © 2021 Michael Haythorpe, Alex Newcombe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.01406v2 (`arXiv:2103.01406v2`, submitted `2021-03-01`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder formalizes `sdresultsels.tex` (`arXiv:2103.01406v2`, submitted `2021-03-01`) in Lean 4 strictly inside `namespace Papers.arxiv_2103_01406`.

- **Axioms and completeness**: Every theorem, structural lemma, upper-bound construction, finite case check, and counterexample is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Where the preprint delegates small parameter regimes to the exact binary-programming solver of Burdett and Haythorpe (2020) (`P_2 □ P_n` for `n ≤ 16`, `M_8`, `P_3 □ P_n` for `n ≤ 21`, and `P_3 □ C_n` for `n ≤ 26`), all small cases are verified directly inside Lean using certified structural reductions and kernel-decidable enumerations.
- **Statement discrepancies**: Verified mathematical discrepancies in `arXiv:2103.01406v2`—together with compiling counterexamples on canonical carriers and sharp amended theorems—are documented in `## Formalization Notes`.

## Canonical Carriers & Upstream Reuse

All constructions and main theorems are stated directly on canonical `SimpleGraph` carriers from upstream libraries:

- `SimpleGraph.IsDominatingSet`, `SimpleGraph.dominationNumber` (`PaperLib.Combinatorics.Domination.Basic`, re-exported by `PaperLib.Combinatorics.Domination.Product`)
- `SimpleGraph.pathGraph` (`Mathlib.Combinatorics.SimpleGraph.Hasse`)
- `SimpleGraph.cycleGraph` (`Mathlib.Combinatorics.SimpleGraph.CycleGraph`, with adjacency lemmas from `TauCeti.Combinatorics.SimpleGraph.CycleGraph`)
- `SimpleGraph.boxProd` (`□`, `Mathlib.Combinatorics.SimpleGraph.Prod`)
- `SimpleGraph.deleteEdges` (`Mathlib.Combinatorics.SimpleGraph.DeleteEdges`)
- `Nat.ceil` (`Mathlib.Data.Rat.Floor`)
- `Guards`, `IsSecureDominatingSet`, `secureDominationNumber` (`Structural.lean`, following Cockayne et al. 2005 single-guard secure domination $\gamma_s(G)$, which is distinct from Brigham–Dutton–Hedetniemi 2007 multi-attack security in `PaperLib.Combinatorics.SimpleGraph.SecureDomination`)

## Module Map

- [`../arxiv_2103_01406.lean`](Papers/arxiv_2103_01406/): Top-level module re-exporting all 15 leaves below.
- [`Structural.lean`](Papers/arxiv_2103_01406/Structural.lean): `Guards`, `IsSecureDominatingSet`, `secureDominationNumber`, `mobiusLadder`, `mobiusLadderCycle`, symmetries, modification/trimming/smoothing lemmas, and column balance identities.
- [`Defs.lean`](Papers/arxiv_2103_01406/Defs.lean): Möbius trimming, cycle/twist cut lemmas, `1010` exclusion, and all five Section 3 upper bounds.
- [`P2Path.lean`](Papers/arxiv_2103_01406/P2Path.lean): Section 4 lower-bound lemmas and exact formula for $\gamma_s(P_2 \mathbin{\square} P_n)$ (`2 ≤ n`).
- [`P2CycleMobiusPre.lean`](Papers/arxiv_2103_01406/P2CycleMobiusPre.lean): $n = 3$ prism and Möbius base cases plus Section 5 pre-parity lemmas (`k % 4 = 0`).
- [`P2CycleMobius.lean`](Papers/arxiv_2103_01406/P2CycleMobius.lean): Length-`5` block parity, exact formulas for $\gamma_s(P_2 \mathbin{\square} C_n)$ and $\gamma_s(M_{2n})$ (`3 ≤ n`), and Winter's floor formula.
- [`P3Path.lean`](Papers/arxiv_2103_01406/P3Path.lean): Grid mask checkers, end-pattern exclusions, `k ≥ 8` empty-column existence (Lemma 23) with `k = 2, 7` counterexamples, and slice machinery.
- [`P3PathExact.lean`](Papers/arxiv_2103_01406/P3PathExact.lean): Small-grid classification (`1 ≤ m ≤ 19`), `n = 8, 9, 10` exact values, and exact formula for $\gamma_s(P_3 \mathbin{\square} P_n)$ (`2 ≤ n`).
- [`P3CyclePatterns.lean`](Papers/arxiv_2103_01406/P3CyclePatterns.lean): Cylindrical grid checkers, `111111` period-`3` theorem (Theorem 25) with `P_3 □ C_7` counterexample, `1111` corollaries, `3 ∣ k` divisibility, and forbidden `111111111` pattern (Lemma 28).
- [`P3CycleLemmas.lean`](Papers/arxiv_2103_01406/P3CycleLemmas.lean): Padding, dihedral reversal-rotation, local forbidden windows (`011`, `01111`, `1012`), block trimming, and excess-`2` gap extraction.
- [`P3CycleStructural.lean`](Papers/arxiv_2103_01406/P3CycleStructural.lean): Absence of type-`3` copies (Lemma 29), forbidden `011` (Lemma 30), and `m_0 ≥ 2` for `k ≥ 14, 15, 29` (Lemma 31).
- [`P3CycleSmall.lean`](Papers/arxiv_2103_01406/P3CycleSmall.lean): Uniform congruence-class exact formulas (`n % 3 = 0`, `n % 3 = 2` for `n ≥ 11`), `n ∈ {4, 5, 7, 8}`, and allocation-free window checkers.
- [`P3CycleGap.lean`](Papers/arxiv_2103_01406/P3CycleGap.lean): Certified gap-pruning DFS (`checkGapDFS_spec`) for excess-`2` gaps.
- [`P3CycleTen.lean`](Papers/arxiv_2103_01406/P3CycleTen.lean): Direct proof of $\gamma_s(P_3 \mathbin{\square} C_{10}) = 12$.
- [`P3CycleMid.lean`](Papers/arxiv_2103_01406/P3CycleMid.lean): Sharp `k ≥ 13` empty-column bound, gap length bound `d ≤ 12`, exact values at `n ∈ {13, 16, 19, 22, 25}`, and unified `3 ≤ n ≤ 26` formula.
- [`P3Cycle.lean`](Papers/arxiv_2103_01406/P3Cycle.lean): Main theorem $\gamma_s(P_3 \mathbin{\square} C_n)$ for all `3 ≤ n` (Theorem 32) and repaired `k ≠ 7` `1111` corollary (Corollary 26).

## Theorem Correspondence

| Source item (`sdresultsels.tex`) | Lean declaration(s) |
|:--- |:--- |
| Sec 1: secure domination & Möbius ladder | `Guards`, `IsSecureDominatingSet`, `secureDominationNumber`, `mobiusLadder`, `mobiusLadderCycleIso` |
| Sec 2, Lemma 1 | `IsSecureDominatingSet.of_le`, `.deleteEdges_of_mem`, `.induce_compl_of_boundary_notMem` |
| Sec 2, Lemma 2 | `IsSecureDominatingSet.deleteEdges_singleton_of_notMem` |
| Sec 2, Corollary 3 | `secureDominationNumber_induce_compl_add_card_le`, `path_trim_block`, `cycle_trim_block`, `mobius_trim_block` |
| Sec 2, Equation (1) | `balance_fin2`, `balance_fin3` |
| Sec 2, Lemma 4 | `cycle_smooth_block`, `cycle_smooth_single` |
| Sec 2, Example (unnumbered) | `not_pattern_1010_pathGraph_two` |
| Sec 3, Theorem 5 (upper bounds) | `secureDominationNumber_pathGraph_two_boxProd_pathGraph_le`, `_pathGraph_two_boxProd_cycleGraph_le`, `_mobiusLadder_le`, `_pathGraph_three_boxProd_pathGraph_le`, `_pathGraph_three_boxProd_cycleGraph_le` |
| Sec 4, Equation (2) | `typeCount_zero_eq_ceil_div_four_add_typeCount_two` |
| Sec 4, Lemma 6 | `p2_path_second_end_colType_zero` |
| Sec 4, Lemma 7 | `not_pattern_101101_pathGraph_two`, `_cycleGraph_two`, `_mobiusLadder` |
| Sec 4, Lemma 8 | `mod_four_eq_zero_and_internal_colType_zero` |
| Sec 4, Lemma 9 | `typeCount_two_eq_zero_of_card_eq` |
| Sec 4, Theorem 10 | `secureDominationNumber_pathGraph_two_boxProd_pathGraph` |
| Sec 5, Lemma 11 (line 315, distinct neighbours) | `colFinset_ne_succ_of_card_eq`, `mobius_colFinset_ne_succ_of_card_eq` (`4 ≤ k`) |
| Sec 5, Lemma 12 | `block_sum_lt_and_mod_four_of_card_eq`, `mobius_block_sum_lt_and_mod_four_of_card_eq` |
| Sec 5, Lemma 13 | `colType_neighbours_eq_zero_and_mod_four_of_colType_two`, `mobius_colType_neighbours_eq_zero_and_mod_four_of_colType_two` |
| Sec 5, Lemma 14 | `not_pattern_202_and_010_of_card_eq`, `mobius_not_pattern_202_and_010_of_card_eq` |
| Sec 5, Lemma 15 | `mod_four_eq_zero_of_card_eq_cycleGraph`, `mod_four_eq_zero_of_card_eq_mobiusLadder` |
| Sec 5, Lemma 16 | `typeOneBlock_four_adjacent_typeTwo`, `mobius_typeOneBlock_four_adjacent_typeTwo` |
| Sec 5, Corollary 17 | `typeOneBlockCount_four_le_two_mul_typeCount_two`, `mobius_typeOneBlockCount_four_le_two_mul_typeCount_two` |
| Sec 5, Lemma 18 | `typeOneBlockCount_lengths_and_four_eq`, `mobius_typeOneBlockCount_lengths_and_four_eq` |
| Sec 5, Lemma 19 | `even_typeOneBlockCount_five` |
| Sec 5, Theorem 20 | `secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three`, `_pathGraph_two_boxProd_cycleGraph`, `_pathGraph_two_boxProd_cycleGraph_of_three_le` |
| Sec 5, line 389 (Winter's formula) | `winter_floor_formula_eq`, `winter_ceil_formula_ne_at_four` |
| Sec 5.1, Corollary 21 | `odd_typeOneBlockCount_five_mobiusLadder` |
| Sec 5.1, Theorem 22 | `secureDominationNumber_mobiusLadder`, `secureDominationNumber_mobiusLadderCycle` |
| Sec 6, Lemma 23 | `typeCount_zero_pos_of_card_eq_succ`, `exists_card_eq_succ_typeCount_zero_eq_zero_fin{2,7}` |
| Sec 6, Theorem 24 | `secureDominationNumber_pathGraph_three_boxProd_pathGraph`, `_eight`, `_nine`, `_ten` |
| Sec 7, Theorem 25 | `colFinset_add_three_eq_of_six_type_one`, `_card_eq_succ`, `exists_pattern_111111_colFinset_ne_fin7` |
| Sec 7, Corollary 26 | `pairwise_colFinset_ne_of_six_type_one`, `_of_four_type_one_of_card_eq_succ`, `exists_pattern_1111_colFinset_eq_fin7` |
| Sec 7, Corollary 27 | `mod_three_eq_zero_of_forall_colType_one` |
| Sec 7, Lemma 28 | `not_pattern_nine_type_one` |
| Sec 7, Lemma 29 | `typeCount_three_eq_zero_of_card_eq_succ` |
| Sec 7, Lemma 30 | `not_pattern_zero_one_one` |
| Sec 7, Lemma 31 | `two_le_typeCount_zero_of_thirteen_le`, `_fourteen_le`, `_fifteen_le`, `_twenty_nine_le` |
| Sec 7, Theorem 32 | `gamma_p3_cycle_le_twenty_six`, `secureDominationNumber_pathGraph_three_boxProd_cycleGraph` |
