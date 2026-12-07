# Positional Marked Patterns in Permutations (`arXiv:2102.03867v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sittipong Thamrongpairoj and Jeffrey B. Remmel,
*Positional Marked Patterns in Permutations*, `arXiv:2102.03867v4`
(*Discrete Mathematics & Theoretical Computer Science*, vol. 24, no. 1, Combinatorics, August 8,
2022, `dmtcs:7171`).

## Formalization Notes

This section records minor boundary conditions and mathematical discrepancies identified in the
compiled source of Sittipong Thamrongpairoj and Jeffrey B. Remmel, *Positional Marked Patterns in
Permutations*, `arXiv:2102.03867v4` (`sample-dmtcs-episciences.tex`), together with compiling
counterexamples on `Equiv.Perm (Fin n)` and the corresponding statements formalized in Lean 4.

### 1. Section 3.3, Lemmas 20–21 (`2 ≤ n` Boundary Condition)

- **Source statement**: For `τ_1 = 1\underline{2}3` (Lemma 20) and `τ_2 = 13\underline{2}`
  (Lemma 21), with `P_{n, τ_i, k}(x) = \sum x^{pmp_{τ_i}(σ)}` summed over all `σ ∈ S_n` having `1`
  at position `k` (note the prose omits the `\sum` sign) and `P_{n, τ_i, N}(x) = 0` for `N > n`,
  the recurrences state
  $$P_{n, τ_i, k}(x) = \left( \sum_{\ell=1}^{k-1} P_{n-1, τ_i, \ell}(x) \right) + (x (n - k - 1) + 1) P_{n-1, τ_i, k}(x).$$
- **Discrepancy**: At `n = 1, k = 1`, the left-hand side is `P_{1, τ_i, 1}(x) = 1` (from the unique
  permutation `1 ∈ S_1`), whereas the right-hand side evaluates to `0` because the sum is empty and
  `P_{0, τ_i, 1}(x) = 0` by the `N > n` convention. Indeed, the proofs implicitly assume `n ≥ 2`
  when inspecting the position of `2` in `σ ∈ S_n`, and the base case `P_{1, τ_1, 1}(x) = 1 = P_{1, τ_2, 1}(x)`
  is checked separately right after Lemma 21.
- **Resolution**: Both `Papers.arxiv_2102_03867.MarkedPattern.genPoly123At2ByOnePos_rec` (Lemma 20)
  and `Papers.arxiv_2102_03867.MarkedPattern.genPoly132At3ByOnePos_rec` (Lemma 21) in
  `Papers/arxiv_2102_03867/LengthThreeMid.lean` include the explicit hypothesis `2 ≤ n` (together
  with `1 ≤ k ≤ n`), and Theorem 2 (`MarkedPattern.isPmpWilfEquivalent_pmp123At2_pmp132At2`) is
  unaffected.

### 2. Section 3.3, Worked Example for the Recursive Bijection `θ`

- **Source statement**: After recursively defining the bijection `θ : S_n → S_n` sending
  `pmp_{1\underline{2}3}` to `pmp_{13\underline{2}}` while preserving the position of `1`
  (Section 3.3, Figures 5–6) and computing `θ(132) = 123` and `θ(2143) = 2134`, the third step of
  the worked example places `2134` in the top preimage row and `2143` in the bottom image row and
  writes `θ(31245) = 31542`.
- **Discrepancy and counterexample**: Under the recursive definition of `θ`, inserting `2` at the
  last position of the preimage `2143` produces `31542` and maps to inserting `2` at position
  `k + 1 = 3` of the image `2134`, which produces `31245`; thus `θ(31542) = 31245`
  (`Papers.arxiv_2102_03867.thetaMidEquiv_fin5_31542`), whereas evaluating `θ` on `31245` gives
  `θ(31245) = 31524 ≠ 31542` (`Papers.arxiv_2102_03867.thetaMidEquiv_fin5_31245` in
  `Papers/arxiv_2102_03867/LengthThreeMid.lean`).
- **Resolution**: Both `thetaMidEquiv_fin5_31542` (`θ(31542) = 31245`) and
  `thetaMidEquiv_fin5_31245` (`θ(31245) = 31524 ≠ 31542`) are proved under standard Lean axioms in
  `Papers/arxiv_2102_03867/LengthThreeMid.lean`, and Theorem 2 is unaffected.

### 3. Section 4.2, Lemma 24 at `t = 1`

- **Source statement**: For `τ_2 = 1\underline{2}43` and `1 ≤ t < s ≤ n - 1`, Lemma 24 states
  $$P_{n, τ_2, s, t}(x) = \sum_{\ell=1}^{t-1} P_{n-1, τ_2, s-1, \ell}(x) + (s - 1 - t) x P_{n-1, τ_2, s-1, t}(x) + \sum_{j=t+1}^{s} P_{n-1, τ_2, j, t}(x) + P_{n-1, τ_2, t-1, t}(x)$$
  with the standing convention `P_{n, τ_2, s, t}(x) = 0` for infeasible `(s, t)`. Lemma 25 also
  writes `P_{n, τ_1, t, t}(x) = P_{n, τ_2, t-1, t}(x)` for `1 ≤ t < s`.
- **Discrepancy and counterexample**: When `t = 1`, `(t - 1, t) = (0, 1)` is infeasible (`s' ≥ 1`
  is required for a last-descent position), so `P_{n-1, τ_2, 0, 1}(x) = 0` under the standing
  convention. However, in Case 3 of the proof (where `2` sits at position `s + 1`; the source proof
  misprints `\ell = s` for `\ell = s + 1`), deleting `2` from position `s + 1` of a permutation
  `σ ∈ S_n` with `1` at position `t = 1` and last descent at `s` can leave the increasing
  permutation `1 2 \dots (n - 1)` (for instance `σ = 132 ∈ S_3` at `(n, s, t) = (3, 2, 1)` or
  `σ = 1324 ∈ S_4` at `(n, s, t) = (4, 2, 1)`, where `2` sits at position `s + 1 = 3`), which has
  no descents and contributes `1` rather than `0`. This provides a counterexample to the literal
  `t = 1` evaluation at `(n, s, t) = (3, 2, 1)` and `(4, 2, 1)`
  (`Papers.arxiv_2102_03867.MarkedPattern.genPoly1243At2ByDescentMin_literal_counterexample` in
  `Papers/arxiv_2102_03867/LengthFourDescent.lean`).
- **Resolution**: For `2 ≤ t < s ≤ n - 1`, the displayed recurrence of Lemma 24 holds verbatim
  (`Papers.arxiv_2102_03867.MarkedPattern.genPoly1243At2ByDescentMin_rec_lt_of_two_le`). For all
  `1 ≤ t < s ≤ n - 1`, replacing the final term by `1` when `t = 1` and `P_{n-1, τ_2, t-1, t}(x)`
  when `t ≥ 2` repairs Lemma 24
  (`Papers.arxiv_2102_03867.MarkedPattern.genPoly1243At2ByDescentMin_rec_lt`) and matches
  `P_{n-1, τ_1, 1, 1}(x) = 1` in Lemma 25, so Lemma 25
  (`MarkedPattern.genPoly1234At2ByAscent_eq_byDescent`) and Theorem 22
  (`MarkedPattern.isPmpWilfEquivalent_pmp1234At2_pmp1243At2`) hold without change.

### 4. Section 5, Closing Remark

- **Source statement**: Summarizing open `pmp`-Wilf equivalence questions in `S_4^*`, the closing
  remark of Section 5 writes (and depicts) that `134\underline{2}` and `\underline{2}413` are
  equivalent, whereas Section 4 (Figure 9) states the pair `13\underline{4}2` and
  `\underline{2}413`.
- **Discrepancy and counterexample**: At `n = 6`, `[x^2] P_{6, 134\underline{2}}(x) = 43` whereas
  `[x^2] P_{6, \underline{2}413}(x) = 44` (matching the paper's own polynomial tables in
  Section 4.1), so `134\underline{2}` and `\underline{2}413` are not `pmp`-Wilf equivalent
  (`Papers.arxiv_2102_03867.MarkedPattern.not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1` in
  `Papers/arxiv_2102_03867/LengthFourOrbits.lean`).
- **Resolution**: `MarkedPattern.not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1` is proved in
  `Papers/arxiv_2102_03867/LengthFourOrbits.lean`; no theorem in the paper depends on this remark.

## Source & Attribution

- **Title**: *Positional Marked Patterns in Permutations*
- **Author(s)**: Sittipong Thamrongpairoj and Jeffrey B. Remmel
- **Copyright**: Copyright © 2021 Sittipong Thamrongpairoj and Jeffrey B. Remmel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03867 (`arXiv:2102.03867v4`); DOI: https://doi.org/10.46298/dmtcs.7171; *Discrete Mathematics & Theoretical Computer Science*, vol. 24, no. 1, Combinatorics (August 8, 2022) `dmtcs:7171`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, intermediate claim and lemma, explicit bijection, and theorem in
Sections 1–6 of `arXiv:2102.03867v4` is formalized inside `namespace Papers.arxiv_2102_03867` and
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems and zero open-conjecture hypotheses.

- Permutations of length `n` are represented on the canonical carrier `Equiv.Perm (Fin n)` from
  `Mathlib`, classical patterns and pattern avoidance on `PatternPerm` and `Equiv.Perm.AvoidsPattern`
  from `PaperLib.Combinatorics.PermutationPattern`, Ferrers boards on `IsFerrersBoard` from
  `PaperLib.Combinatorics.PermutationPattern.FerrersWilf`, permutation standardization on
  `Equiv.Perm.standardize` from `PaperLib.Combinatorics.AlternatingPerm.Basic`, ascents and
  descents on `Equiv.Perm.ascentSet` from `PaperLib.Combinatorics.PermutationPattern.TopStatistics`
  and `Equiv.Perm.descentSet` from `PaperLib.Combinatorics.Derangements.Excedance`, inversions on
  `Finset.inversions` from `TauCeti.Data.Finset.Inversions`, square symmetries on `DihedralGroup 4`
  from `Mathlib`, and generating polynomials on `Polynomial ℕ` from `Mathlib`.
- The classical Simion–Schmidt / Knuth theorem that `|S_n(τ)| = C_n` for every pattern `τ` of
  length `3` (used for the constant term of `P_{n, τ}(x)` in Section 3.2) is proved from scratch in
  `Papers/arxiv_2102_03867/CatalanAvoidance.lean`
  (`card_avoidsPattern_eq_catalan_of_size_eq_three`) under standard Lean axioms.
- Closing numerical remarks on open length-4 `pmp`-Wilf equivalence questions at the ends of
  Sections 4 and 5 are not assumed by any theorem; see `## Formalization Notes` for four
  compiled-source notes (the `2 ≤ n` boundary condition in Lemmas 20–21, the swapped third step in
  the Section 3.3 worked example for `θ`, the `t = 1` boundary term in Lemma 24, and the
  `134\underline{2}` vs `\underline{2}413` typo in the Section 5 closing remark), each accompanied
  by a compiling counterexample or adjusted formulation.

## Module Map & Main Results

All paper declarations live in `namespace Papers.arxiv_2102_03867` and are re-exported by
`Papers/arxiv_2102_03867.lean`:

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2102_03867/Defs.lean` | Secs. 1, 2 (Defs. 4–6), 6 | `MatchesMMP`, `mmpCount`, `wordReduction`, `wordReductionOneIndexed`, `MarkedPattern`, `HasPmpMatch`, `pmpCount`, `MarkedPattern.pmpGenPoly`, `MarkedPattern.IsPmpWilfEquivalent`, `HasMultiPmpMatch`, `MarkedPattern.multiPmpGenPoly`, `MarkedPattern.IsMultiPmpWilfEquivalent` |
| `Papers/arxiv_2102_03867/Symmetries.lean` | Sec. 2 (Lemma 7, Fig. 3) | `permRotate90`, `MarkedPattern.isPmpWilfEquivalent_of_mem_orbit` (Lemma 7), `MarkedPattern.mem_orbit_len3_rep` (Fig. 3), `MarkedPattern.mem_orbit_pmp2134At1_pmp1243At3` |
| `Papers/arxiv_2102_03867/CatalanAvoidance.lean` | Sec. 3.2 (constant term) | `knuthAvoids132Equiv`, `card_avoidsPattern_perm132_eq_catalan`, `avoids132Equiv123`, `card_avoidsPattern_eq_catalan_of_size_eq_three` |
| `Papers/arxiv_2102_03867/LengthThreeFirst.lean` | Sec. 3.1 (Thm. 1, Lemmas 8–9, Fig. 4) | `MarkedPattern.genPoly123At1ByAscent_rec` (Lemma 8), `MarkedPattern.genPoly132At1ByDescent_rec` (Lemma 9), `MarkedPattern.isPmpWilfEquivalent_pmp123At1_pmp132At1` (Theorem 1), `thetaFirstEquiv` |
| `Papers/arxiv_2102_03867/MaximalMatches.lean` | Sec. 3.2 (Claim 12) | `pmpCount_le_sub_add_one`, `pmpCount_eq_sub_add_one_iff` (Claim 12) |
| `Papers/arxiv_2102_03867/LeadingCoefficient.lean` | Sec. 3.2 (Thms. 10–11) | `MarkedPattern.coeff_zero_pmpGenPoly_of_size_eq_three`, `MarkedPattern.natDegree_pmpGenPoly_pmp123At1`, `MarkedPattern.coeff_sub_two_pmpGenPoly_pmp123At1` (Theorem 10), `MarkedPattern.natDegree_pmpGenPoly`, `MarkedPattern.coeff_sub_add_one_pmpGenPoly` (Theorem 11), `pmpCount_pmp164352At4_eq_four_iff` |
| `Papers/arxiv_2102_03867/InversionSum.lean` | Sec. 3.2 (Thm. 13, Defs. 14–16, Lemmas 17–19) | `InversionMarked132` (Def. 14), `insertValAt` (Def. 15), `imsToPmpOne` (Def. 16), `pmpCount_pmp132At1_imsToPmpOneFun` (Lemma 17), `imsToPmpOne_injective`, `pmp132At1_unique_match_prop` (Lemma 18), `ims132EquivPmpOne` (Lemma 19), `MarkedPattern.coeff_one_pmpGenPoly_pmp132At1` (Theorem 13) |
| `Papers/arxiv_2102_03867/LengthThreeMid.lean` | Sec. 3.3 (Thm. 2, Lemmas 20–21, Figs. 5–6) | `MarkedPattern.genPoly123At2ByOnePos_rec` (Lemma 20), `MarkedPattern.genPoly132At3ByOnePos_rec` (Lemma 21), `MarkedPattern.isPmpWilfEquivalent_pmp123At2_pmp132At2` (Theorem 2), `thetaMidEquiv`, `MarkedPattern.exists_isPmpWilfEquivalent_len3`, `MarkedPattern.not_isPmpWilfEquivalent_pmp123At1_pmp123At2` |
| `Papers/arxiv_2102_03867/LengthFourOrbits.lean` | Secs. 4 & 5 (Fig. 7) | `MarkedPattern.len4OrbitReps`, `MarkedPattern.card_len4OrbitReps`, `MarkedPattern.existsUnique_len4OrbitReps_mem_orbit`, `MarkedPattern.not_isPmpWilfEquivalent_pmp1342At4_pmp2413At1` |
| `Papers/arxiv_2102_03867/LengthFourBase.lean` | Sec. 4.2 (initial decompositions) | `lastAscentPos`, `lastDescentPos`, `insertZero`, `deleteZero`, `MarkedPattern.pmpGenPoly_pmp1234At2`, `MarkedPattern.pmpGenPoly_pmp1243At2`, `MarkedPattern.genPoly1234At2ByAscent_eq_sum`, `MarkedPattern.genPoly1243At2ByDescent_eq_sum` |
| `Papers/arxiv_2102_03867/LengthFourEquiv.lean` | Sec. 4.2 (Lemma 23) | `MarkedPattern.genPoly1234At2ByAscentMin_rec_lt`, `MarkedPattern.genPoly1234At2ByAscentMin_rec_lt_literal`, `MarkedPattern.genPoly1234At2ByAscentMin_rec_diag`, `MarkedPattern.genPoly1234At2ByAscentMin_rec_last` |
| `Papers/arxiv_2102_03867/LengthFourDescent.lean` | Sec. 4.2 (Lemmas 24–25, Thm. 22) | `MarkedPattern.genPoly1243At2ByDescentMin_rec_lt`, `MarkedPattern.genPoly1243At2ByDescentMin_rec_lt_of_two_le`, `MarkedPattern.genPoly1243At2ByDescentMin_rec_succ`, `MarkedPattern.genPoly1234At2ByAscent_eq_byDescent` (Lemma 25), `MarkedPattern.isPmpWilfEquivalent_pmp1234At2_pmp1243At2` (Theorem 22) |
| `Papers/arxiv_2102_03867/FerrersBoard.lean` | Sec. 5 (Defs. 26–27, Lemma 28 bijection, Lemma 29) | `FerrersShape`, `FerrersFilling`, `fiberEquivFerrersFilling`, `FerrersFilling.peelTopEquiv`, `FerrersFilling.sum_boardPmpCount12At2_eq_prod`, `FerrersFilling.sum_boardPmpCount21At1_eq_prod`, `FerrersFilling.sum_boardPmpCount12At2_eq_sum_boardPmpCount21At1` |
| `Papers/arxiv_2102_03867/ArbitraryLength.lean` | Secs. 5 & 6 (Lemma 28, Thms. 3 & 30) | `sum_fiber_pmpCount_prepend12At2`, `sum_fiber_pmpCount_prepend21At1` (Lemma 28), `MarkedPattern.isPmpWilfEquivalent_prepend12At2_prepend21At1`, `MarkedPattern.isPmpWilfEquivalent_rearrangement` (Theorem 3), `MarkedPattern.isMultiPmpWilfEquivalent_image_prepend12At2_prepend21At1`, `MarkedPattern.isMultiPmpWilfEquivalent_rearrangement_family` (Theorem 30), `MarkedPattern.mmpPatternSet`, `matchesMMP_iff_hasMultiPmpMatch`, `mmpCount_eq_multiPmpCount` |
