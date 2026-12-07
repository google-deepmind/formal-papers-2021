# The Biker-Hiker Problem (`arXiv:2104.08905`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter M. Higgins, *"The Biker-hiker problem"*, `arXiv:2104.08905`
(`arXiv math.CO (2021)`), inside `namespace Papers.arxiv_2104_08905`.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and worked
examples of `main.tex` (Sections 1–6) are formalized and proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
megatheorems and zero open-conjecture hypotheses. Canonical upstream carriers reused include
`PEquiv` (`Mathlib.Basic.PEquiv`), `Matrix` (`Mathlib.LinearAlgebra.Matrix.Defs`),
`Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`), `DyckStep` / `DyckWord`
(`Mathlib.Combinatorics.Enumerative.DyckWord`), and `Matrix.circulant` / `Matrix.vandermonde`
(`Mathlib.LinearAlgebra.Matrix.Circulant`, `Mathlib.LinearAlgebra.Vandermonde`).

Six mathematical discrepancies in the compiled preprint (`arXiv:2104.08905`) — tie-breaking in
Definitions 3.3(iii)/3.4(i) vs. Theorem 3.7 Step 2, the continuity-fixing hypothesis in
Lemma 3.8(i)–(ii), stage vs. mount counting in the proof of Theorem 4.2, the coprimality
hypothesis $\gcd(n, k) = 1$ in Theorem 4.4, the dismount congruence $(i_m + 1)k \equiv c_m \pmod{n}$
in Proposition 6.1(ii), and the $2k \le n$ branch condition in Proposition 6.2(i) — are accompanied
by compiling counterexamples/witnesses and repaired theorems, documented in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2104_08905.lean`](Papers/arxiv_2104_08905/) — Umbrella module re-exporting all
  paper modules.
- [`Defs.lean`](Papers/arxiv_2104_08905/Defs.lean) — Sections 1–2: travel schemes `Scheme`, binary matrices
  `IsBinaryMatrix`, round-trip `schemeEquivBinaryMatrix`, `k`-uniformity (`IsRowKUniform`,
  `IsColKUniform`, `IsKUniform` — Definitions 2.1–2.2), partial row sums and ride counts, physical
  executions `SchemeExecution` with arrival/departure times and bicycle-transfer constraints,
  `optimalTime`, `makespan`, lower bound `optimalTime_le_makespan`, optimality predicates
  (`IsOptimalKScheme`, `IsOptimalKMatrix` — Definition 2.4), unstalled arrival times
  `unstalledArrival`, and continuous-time trajectories `travellerPos`.
- [`Optimality.lean`](Papers/arxiv_2104_08905/Optimality.lean) — Sections 2–3: cohort-availability characterization
  (`isOptimalKScheme_iff_kUniform_and_cohortAvailable` — Proposition 2.3), stage-transition
  partition sets `partSet11`/`partSet10`/`partSet01`/`partSet00`, partial-bijection assignment
  mappings (`IsAssignmentMapping`, `FixesContinuations`, `IsNonStallingAssignment`,
  `IsOptimalAssignment` — Definition 3.1), combinatorial characterization of optimal schemes and
  matrices (`isOptimalKMatrix_iff_exists_optimalAssignment` — Theorem 3.2), and matrix symmetries
  (`rowPermMatrix`, `rowRevMatrix`, `colRevMatrix`, `dualMatrix` — Definition 3.13).
- [`DyckAlgorithm.lean`](Papers/arxiv_2104_08905/DyckAlgorithm.lean) — Section 3: tagged handover sets and canonical
  descending order (`canonicalOrderLE`, `canonicalStepList`, `IsDyckList`, `canonicalDyckWord`,
  `dualReverseList` — Definitions 3.3–3.4, Remark 3.5, plus
  `def3_3_iii_literal_reverse_erratum_counterexample`), Dyck-word optimality equivalence and
  decision algorithm (`IsDyckList.dualReverseList`, `exists_optimalAssignment_iff_isDyckList`,
  `isOptimalKMatrix_iff_forall_isDyckList`, `decideOptimalKMatrix` — Proposition 3.6, Theorem 3.7),
  unsplit canonical words and automatic optimality at boundary columns/quotas and $n \le 5$
  (`forall_isOptimalAssignment_iff_canonicalList_unsplit`, `lemma3_8_erratum_counterexample`,
  `isKUniform_optimal_of_n_le_five`, `three_le_k_and_le_sub_three_of_not_optimal`,
  `isOptimalKMatrix_swapCols_zero_one`, `isOptimalKMatrix_swapCols_last_two` — Lemma 3.8,
  Corollary 3.9), unstalled ride completion propagation (`nonStalling_le_add_one_of_noStallBefore`,
  `nonStalling_le_one_of_isAssignmentMapping`, `isOptimalKMatrix_of_noStallBefore_sub_two` —
  Proposition 3.10), and $6 \times 6$ matrices `exampleM1` and `exampleM2` (Examples 3.11).
- [`AlgorithmComplexity.lean`](Papers/arxiv_2104_08905/AlgorithmComplexity.lean) — Section 3: incremental operation-counted
  decision algorithm `decideOptimalMatrixWithCost` / `decideOptimalMatrix` verifying
  `IsOptimalMatrix M` (`decideOptimalMatrixWithCost_eq_true_iff`) with uniform $O(n^2 \log n)$
  operation bound (`decideOptimalMatrixWithCost_cost_le`, `decideOptimalMatrixWithCost_isBigO`,
  `decideOptimalMatrixWithCost_uniform_isBigO` — Theorem 3.12).
- [`Symmetries.lean`](Papers/arxiv_2104_08905/Symmetries.lean) — Section 3: canonical-word transformations under row
  permutation, binary complementation + column reversal, and row reversal (Lemma 3.15),
  complementary assignment functions and direct assignment-level proofs (Definition 3.16,
  Remark 3.17), symmetry closure of optimal matrices (Theorem 3.14), non-closure under matrix
  transposition (`exists_isOptimalKMatrix_not_transpose`), and invariance of excess handovers
  `excessHandovers` and reducedness `IsReduced` (Proposition 3.20).
- [`SymmetriesHandovers.lean`](Papers/arxiv_2104_08905/SymmetriesHandovers.lean) — Section 3: single-step handover
  elimination `handoverSwap` preserving $k$-optimality while strictly decreasing `excessHandovers`
  and `totalRides` by $1$ and preserving continuous-time position multisets `allPositions`,
  `cyclingPositions`, and `walkingPositions`, plus iterated reduction to a reduced optimal matrix
  (`exists_reduced_of_isOptimalKMatrix` — Theorem 3.18) and strict handover inequalities
  (`isReduced_iff_forall_optimalAssignment_strict`, `unstalledArrival_lt_of_isReduced`,
  `exampleRemark3_19_exists_strict_optimalAssignment` — Remark 3.19).
- [`CyclicScheme.lean`](Papers/arxiv_2104_08905/CyclicScheme.lean) — Section 4: cyclic matrix `cyclicMatrix` and scheme
  `cyclicScheme` (Definition 4.1), $k$-uniformity and optimality (`isOptimalKMatrix_cyclicMatrix`,
  `isOptimalKScheme_cyclicScheme`, plus `cyclicMatrix_seven_four_witness` — Theorem 4.2), row/column
  reversal, dual identities, and symmetry preservation of `HasOneCycleRideOnCircuit`
  (Proposition 4.3, Remark 4.5), and coprime uniqueness up to row permutation among
  one-ride-per-circuit $k$-uniform matrices (`theorem4_4_counterexample_four_two`,
  `exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime` — Theorem 4.4).
- [`CyclicSpectral.lean`](Papers/arxiv_2104_08905/CyclicSpectral.lean) — Section 4: row and column equality modulo
  $n / \gcd(n, k)$ (Proposition 4.6), determinant formula $|\det M_{n,k}| = k$ when $\gcd(n, k) = 1$
  and $\det M_{n,k} = 0$ otherwise (`abs_det_cyclicMatrix_eq_of_coprime`,
  `det_cyclicMatrix_eq_zero_of_not_coprime` — Proposition 4.7), circulant transpose optimality in
  the coprime case (Remark 4.8), and cyclic equivalence of columns (Proposition 4.9).
- [`TransposeScheme.lean`](Papers/arxiv_2104_08905/TransposeScheme.lean) — Section 5: closed-form partial row sums and
  two-level step structure of $M_{n,k}^T$ (`partialRowSum_transpose_cyclicMatrix`,
  `partialRowSum_transpose_cyclicMatrix_two_levels` — Lemma 5.2), optimality of $M_{n,k}^T$ for all
  $k \le n$ (`isOptimalKMatrix_transpose_cyclicMatrix` — Theorem 5.1), continuous-time bound of at
  most $3$ traveller cohorts with $< 1$ adjacent and $< 2$ total separation when $2k \le n$
  (`transpose_cyclicMatrix_cohort_card_le_three`,
  `transpose_cyclicMatrix_adjacent_cohort_dist_lt_one`, `transpose_cyclicMatrix_spread_lt_two` —
  Proposition 5.3), and $n$-cohort trajectories with separation approaching $n - 1$ on
  $M_{n,n-1}^T$ (Example 5.4).
- [`CyclicFeatures.lean`](Papers/arxiv_2104_08905/CyclicFeatures.lean) — Section 6: per-traveller and total bicycle rides
  $n + k - \gcd(n, k)$ in $M_{n,k}$ (`totalRides_cyclicMatrix` — Proposition 6.1(i)), physical
  cyclic execution `cyclicExecution`, and bicycle mount count $\lceil n / k \rceil$ vs.
  $\lceil n / k \rceil + 1$ (`bikeMounts_cyclicExecution_iff_le`,
  `prop6_1_ii_erratum_counterexample` — Proposition 6.1(ii)).
- [`TransposeFeatures.lean`](Papers/arxiv_2104_08905/TransposeFeatures.lean) — Section 6: per-traveller and total ride
  counts in $M_{n,k}^T$, excess handovers $\min(k(k - 1), (n - k)(n - k - 1))$, post-reduction ride
  count $k(n - k + 1)$ (`excessHandovers_transpose_cyclicMatrix`,
  `totalRides_reduced_transpose_cyclicMatrix`, `prop6_2_i_erratum_counterexample` —
  Proposition 6.2(i)–(iv)), and reduced $11 \times 11$ matrix `example6_3_MPrime` with continuous-time
  position-multiset equivalence to $M_{11,7}^T$ (`example6_3_MPrime_positions_eq` — Example 6.3).
- [`RectangularSchemes.lean`](Papers/arxiv_2104_08905/RectangularSchemes.lean) — Section 6: rectangular $n \times m$
  equal-stage schemes `RectScheme`, `(l, k)`-uniformity `IsLKUniform`, block-tiling construction
  `tileRectMatrix`, and existence characterization $m = r (n / \gcd(n, k))$ with
  $l = r (k / \gcd(n, k))$ cycled stages per traveller (`isOptimalRectKScheme_stage_count`,
  `exists_optimalRectKScheme_iff`, `exists_optimalRectKMatrix_iff` — Theorem 6.4).

## Formalization Notes

### Source Discrepancies and Formal Repairs (`arXiv:2104.08905`)

This note records mathematical discrepancies encountered in the compiled LaTeX source of Peter M.
Higgins, *"The Biker-hiker problem"*, `arXiv:2104.08905` (`main.tex`),
together with the compiling Lean 4 counterexamples/witnesses and repaired statements proved in
`namespace Papers.arxiv_2104_08905`.

### 1. Tie-breaking between $X_{1,0}$ and $X_{0,1}$ in Definitions 3.3(iii) and 3.4(i)

- **Source location**: `main.tex`, Definition 3.3(iii) (lines
  364–366), Definition 3.4(i)–(ii) (lines 371–379), Proposition 3.6(ii) (lines 410–411), and
  Theorem 3.7 Step 2 (lines 450–452), `arXiv:2104.08905`.
- **Statement in source**: Definition 3.3(iii) defines the ascending linear order $(Y, \le)$ on
  $\overline{X}_{1,0} \cup \overline{X}_{0,1}$ by setting $(i, S_i) < (j, S_j)$ for
  $(i, S_i) \in \overline{X}_{1,0}$ and $(j, S_j) \in \overline{X}_{0,1}$ whenever
  $|S_i| \le |S_j|$. Definition 3.4(i) then defines the canonical order to be the reverse order
  $(Y, \ge)$. Under $(Y, \ge)$, equal partial sums $|S_i| = |S_j|$ place $(j, S_j) \in
  \overline{X}_{0,1}$ (letter $b$ / down-step `D`) *before* $(i, S_i) \in \overline{X}_{1,0}$
  (letter $a$ / up-step `U`). By contrast, Theorem 3.7 Step 2 states that partial sums are ranked
  in descending order *"with members of $X_{1,0}$ taking precedence over members of $X_{0,1}$ in
  the case of a tie"*.
- **Counterexample**: Under the literal reverse order $(Y, \ge)$ (`literalDef33OrderLE` /
  `literalDef33StepList`), Proposition 3.6(ii) fails on optimal matrices with simultaneous zero-wait
  handovers. Theorem `def3_3_iii_literal_reverse_erratum_counterexample` in
  `Papers/arxiv-2104.08905/DyckAlgorithm.lean` exhibits a $4 \times 4$ $2$-uniform optimal matrix
  $M$ at handover $j = 1$ having an optimal assignment mapping, where the literal $(Y, \ge)$ word
  is `[D, U]` (not a Dyck word), while the Theorem 3.7 Step 2 word is `[U, D]`.
- **Formalization**: `canonicalOrderLE` and `canonicalStepList` in
  `Papers/arxiv-2104.08905/DyckAlgorithm.lean` implement the descending order stated in Theorem 3.7
  Step 2 ($X_{1,0}$ precedes $X_{0,1}$ on ties), for which Proposition 3.6(ii)
  (`exists_optimalAssignment_iff_isDyckList`) and Theorem 3.7 (`isOptimalKMatrix_iff_forall_isDyckList`)
  hold unconditionally.

### 2. Continuity-fixing hypothesis in Lemma 3.8(i)–(ii)

- **Source location**: `main.tex`, Lemma 3.8(i)–(ii) (lines
  469–491), `arXiv:2104.08905`.
- **Statement in source**: Lemma 3.8(i) states that for a given $j$ ($1 \le j \le n - 1$), *"all
  assignment mappings $\phi_j$ are optimal if and only if the canonical word $w_j = a^p b^p$"*, and
  Lemma 3.8(ii) states that *"an assignment mapping $\phi_j$ is optimal if $j \in \{1, 2, n - 2,
  n - 1\}$ or if $k \in \{1, 2, n - 2, n - 1\}$"* (invoking part (i) in its proof).
- **Counterexample**: By Definition 3.1, an assignment mapping $\phi_j$ is only required to map
  $X_{1,1} \cup X_{1,0}$ bijectively onto $X_{1,1} \cup X_{0,1}$; it need not fix $X_{1,1}$
  pointwise (Condition (1) of Theorem 3.2, `FixesContinuations`). Whenever $|X_{1,1}| \ge 2$ (or
  $X_{1,1}$ and $X_{1,0}$ are both nonempty), an assignment mapping permuting elements of $X_{1,1}$
  violates Condition (1) and is therefore not optimal even when $w_j = a^p b^p$ and
  $j, k \in \{1, 2, n - 2, n - 1\}$. Theorem `lemma3_8_erratum_counterexample` in
  `Papers/arxiv-2104.08905/DyckAlgorithm.lean` verifies this on the $4 \times 4$ $2$-uniform
  optimal block-diagonal matrix $\mathrm{diag}(1_{2 \times 2}, 1_{2 \times 2})$ at $0$-indexed
  handover $j = 0$ ($k = 2$), where `canonicalStepList` is `[]` ($p = 0$) yet swapping rows
  $0 \leftrightarrow 1$ in $X_{1,1}$ gives an `IsAssignmentMapping` that is not optimal.
- **Formalization**: Theorems `forall_isOptimalAssignment_iff_canonicalList_unsplit`,
  `isOptimalAssignment_of_boundary_j`, and `isOptimalAssignment_of_boundary_k` in
  `Papers/arxiv-2104.08905/DyckAlgorithm.lean` include the intended `FixesContinuations M j hj φ`
  hypothesis (and cover $k \in \{0, n\}$ in addition to $\{1, 2, n - 2, n - 1\}$).

### 3. Cycled stages vs. bicycle mounts in the proof of Theorem 4.2

- **Source location**: `main.tex`, proof of Theorem 4.2 (lines
  865–869), `arXiv:2104.08905`.
- **Statement in source**: Theorem 4.2 (*"The $(n, k)$-cyclic scheme $S_{n,k}$ is optimal"*) holds
  for all $0 \le k \le n$. Its proof appeals to Proposition 3.10 ($c = 0$), which guarantees no
  stalling prior to any traveller being due to ride their *3rd cycled stage* ($S_{i', j} \le 1$),
  and concludes optimality from the observation that in $S_{n,k}$ no traveller *mounts a bicycle*
  on a third separate occasion (`rowRides ≤ 2`).
- **Witness**: A traveller with only two separate bicycle rides can begin their second ride after
  already completing two or more cycled stages during their first ride, placing them outside the
  $c = 0$ hypothesis $S_{i', j} \le 1$ of Proposition 3.10. Theorem `cyclicMatrix_seven_four_witness`
  in `Papers/arxiv-2104.08905/CyclicScheme.lean` verifies on $(n, k) = (7, 4)$ that traveller $3$
  mounts a bicycle only twice (`rowRides (cyclicMatrix 7 4) 3 = 2`), yet enters $X_{0,1}$ at post
  $j = 4$ with partial row sum `partialRowSum (cyclicMatrix 7 4) 3 4 = 2 > 1` (due to ride their
  4th cycled stage).
- **Formalization**: Theorem 4.2 (`isOptimalKMatrix_cyclicMatrix` and
  `isOptimalKScheme_cyclicScheme` in `Papers/arxiv-2104.08905/CyclicScheme.lean`) is proved directly
  for all $k \le n$ by bounding partial row sums on $X_{1,0}$ and $X_{0,1}$ across every handover.

### 4. Coprimality hypothesis in Theorem 4.4

- **Source location**: `main.tex`, Theorem 4.4 (lines 920–923),
  `arXiv:2104.08905`.
- **Statement in source**: For $1 \le k \le n - 1$ on an $n$-circuit, the cyclic scheme matrix
  $M_{n,k}$ is stated to be the unique $k$-uniform binary matrix (up to row permutation) in which
  every row forms a single cyclic interval of $k$ ones (`HasOneCycleRideOnCircuit`).
- **Counterexample**: The proof relies on $0, k, 2k, \dots, (n - 1)k \pmod{n}$ exhausting all $n$
  starting positions, which holds if and only if $\gcd(n, k) = 1$. When $d = \gcd(n, k) > 1$,
  choosing cyclic intervals from different residue classes modulo $d$ produces $k$-uniform
  one-ride-per-circuit matrices that are not row-permutation equivalent to $M_{n,k}$ (since row
  permutations preserve repeated-row multiplicities, which are all $d$ in $M_{n,k}$). Theorem
  `theorem4_4_counterexample_four_two` in `Papers/arxiv-2104.08905/CyclicScheme.lean` constructs a
  $4 \times 4$ $2$-uniform matrix with rows $(1,1,0,0), (0,1,1,0), (0,0,1,1), (1,0,0,1)$ (four
  distinct cyclic intervals of length $2$) and proves that no row permutation maps it to
  `cyclicMatrix 4 2`.
- **Formalization**: Theorem `exists_perm_rowPermMatrix_eq_cyclicMatrix_of_coprime` in
  `Papers/arxiv-2104.08905/CyclicScheme.lean` proves uniqueness up to row permutation under the
  sharp hypothesis `Nat.Coprime n k`.

### 5. Dismount-post congruence in Proposition 6.1(ii)

- **Source location**: `main.tex`, Proposition 6.1(ii) (lines
  1411–1414) and its proof (lines 1425–1427), `arXiv:2104.08905`.
- **Statement in source**: For $n = r + qk$ ($0 \le r \le k - 1$) and $b_m$ ridden in the first
  stage by traveller $t_{i_m}$, Proposition 6.1(ii) states that $b_m$ is mounted $\lceil n / k \rceil$
  or $\lceil n / k \rceil + 1$ times, with the first alternative holding iff $r \le c_m$, where
  $k i_m \equiv c_m \pmod{n}$ and $1 \le c_m \le k$.
- **Counterexample**: In $S_{n,k}$ ($0$-indexed rows $0 \le i < n$), row $i_m$ cycles stages
  $i_m k, i_m k + 1, \dots, (i_m + 1)k - 1 \pmod{n}$. When row $i_m$ rides stage $0$, that cyclic
  run wraps across $0$ (or starts at $0$ when $i_m = 0$) and terminates at post
  $c_m \in \{1, \dots, k\}$ satisfying $(i_m + 1)k \equiv c_m \pmod{n}$, not $k i_m \equiv c_m \pmod{n}$.
  Theorem `prop6_1_ii_erratum_counterexample` in `Papers/arxiv-2104.08905/CyclicFeatures.lean`
  verifies on $(n, k) = (5, 3)$ that traveller $i_m = 1$ rides stage $0$ with $3 \cdot 1 \equiv 3 \pmod{5}$
  and $r = 2 \le 3$, yet their bicycle is mounted $3 = \lceil 5 / 3 \rceil + 1 \ne \lceil 5 / 3 \rceil$
  times (and for $i_m = 0$, $3 \cdot 0 \equiv c \pmod{5}$ has no solution in $\{1, 2, 3\}$).
- **Formalization**: Theorems `bikeMounts_cyclicExecution`, `bikeMounts_cyclicExecution_ceil_real`,
  `bikeMounts_cyclicExecution_ceil_rat`, and `bikeMounts_cyclicExecution_iff_le` in
  `Papers/arxiv-2104.08905/CyclicFeatures.lean` prove Proposition 6.1(ii) with the dismount
  congruence `(i_m.val + 1) * k ≡ c_m [MOD n]`.

### 6. Inequality direction in Proposition 6.2(i)

- **Source location**: `main.tex`, Proposition 6.2(i) (lines
  1447–1449), `arXiv:2104.08905`.
- **Statement in source**: Proposition 6.2(i) prints *"If $n \le 2k$ then traveller $t_i$ has $k$
  cycle rides; if $2k \ge n$, then $t_i$ has $n - k + 1$ rides if $n - k \le i \le k - 1$, and
  $n - k$ rides otherwise"*. Both branches write $n \le 2k$; the first branch is a typographical
  reversal of $2k \le n$ (confirmed by the proof at line 1461, *"For the case where $2k \le n$"*,
  and by Proposition 6.2(ii) at line 1451).
- **Counterexample**: Theorem `prop6_2_i_erratum_counterexample` in
  `Papers/arxiv-2104.08905/TransposeFeatures.lean` checks $(n, k) = (3, 2)$, where $3 \le 2 \cdot 2$
  holds yet traveller $0$ in $(M_{3,2})^T$ has $1 = n - k \ne 2 = k$ cycle ride.
- **Formalization**: Theorems `rowRides_transpose_cyclicMatrix_of_two_mul_le` ($2k \le n$) and
  `rowRides_transpose_cyclicMatrix_of_le_two_mul` ($k \le n \le 2k$) in
  `Papers/arxiv-2104.08905/TransposeFeatures.lean` establish both regimes (which agree at $n = 2k$,
  where $n - k = k$ and $\{i \mid n - k \le i \le k - 1\}$ is empty).

## Source & Attribution

- **Title**: *The Biker-hiker problem*
- **Author(s)**: Peter M. Higgins
- **Copyright**: Copyright © 2021 Peter M. Higgins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08905 (`arXiv:2104.08905v6`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
