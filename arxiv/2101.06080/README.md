# Ergodicity and Totality of Partitions Associated with the RSK Correspondence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. M. Vershik and N. V. Tsilevich,
*Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080v1`, 2021).

## Source & Attribution

- **Title**: *Ergodicity and totality of partitions associated with the RSK correspondence*
- **Author(s)**: A. M. Vershik, N. V. Tsilevich
- **Copyright**: Copyright © 2021 A. M. Vershik, N. V. Tsilevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06080 (`arXiv:2101.06080v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2101.06080v1` are
formalized completely and proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with no external axioms or unproven hypotheses. In addition, the Vershik–Kerov
characterization of the pushforward of Bernoulli measure under youngization as the unique Thoma
`(p, 0, 0)` central measure (cited in Section 2) is proved directly.

Two minor discrepancies in the preprint (a slip between "free `1`'s" and "paired `1`'s" in
Section 4.1, Lemma 1, and a missing same-length swap case in an intermediate step of the proof of
Lemma 4 in Section 4.2) are recorded with compiling counterexamples and sharp repairs in
`README.md#formalization-notes` and `Papers/arxiv-2101.06080/Errata.lean`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2101.06080/Defs.lean` | Finite-alphabet Bernoulli vectors (`IsMonotoneProbVec`), initial segments/tails, RSK tableaux and shapes on `TauCeti.robinsonSchensted`, plactic/coplactic classes, `youngization`, Bernoulli product and Thoma `(p, 0, 0)` central measures, partitions `σ_n, τ_n, ζ_n, ξ_n, η_n, \bar{ξ}_n, \bar{η}_n`, refinement order, totality, ergodicity, and row counts. |
| `Papers/arxiv-2101.06080/Youngization.lean` | Measurability and `StandardBorelSpace` on `YoungDiagram.InfiniteYoungTableau`, Bernoulli cylinder formula, Vershik–Kerov central-measure theorem and uniqueness (`isThomaCentralMeasure_thomaCentralMeasure`, `eq_thomaCentralMeasure_of_isThomaCentralMeasure`, `measurePreserving_youngization`), support on `≤ k` rows, independence of `σ_n` and `τ_n`, and Theorem 1 (Part 1, `youngCylRel_class_eq_coplacticClass`). |
| `Papers/arxiv-2101.06080/TwoLetter.lean` | Section 4.1 (`k = 2`): iterative `21`-bracketing (`wordBracketPairs`, `iterBracket`, `wordRank`), repaired Lemma 1 (`twoLetter_rsk_rank_and_Q`), Proposition 1 (`twoLetter_youngCylRel_iff`, `twoLetter_youngTailRel_iff_on_goodSet`), Corollary 2 (`twoLetter_tail_refinements`), and Proposition 2 (`prop_k2`). |
| `Papers/arxiv-2101.06080/Disappearance.lean` | Exact first-row RSK bumping recurrences, Lemma 2 (`ae_exists_firstRowCount_eq_zero`), iterated row-bumping sequences (`bumpOnce`, `bumpedWords`), and top-letter filtering commutation (`rskP_filterLe`). |
| `Papers/arxiv-2101.06080/HigherRowFlush.lean` | Higher-row disappearance (`ae_exists_rowCount_eq_zero`) via deterministic row bounds, finite-product Kolmogorov maximal inequality, Berry–Esseen, and Hewitt–Savage triviality; canonical conull flushing set `flushingSet`. |
| `Papers/arxiv-2101.06080/TailPartitions.lean` | Lemma 3 (`lemma_tails_on_flushingSet`), Theorem 1 (`theorem_part`), and the general partition refinement corollary (`general_partition_refinements`). |
| `Papers/arxiv-2101.06080/DeFinetti.lean` | Three-state first-row coupling, row induction, `permClosedFlushingSet`, and Lemma 4 (`lemma_definetti_on_flushingSet`, `ae_lemma_definetti`). |
| `Papers/arxiv-2101.06080/Main.lean` | Theorem 2 (`youngCyl_isTotal`, `ae_prod_youngCyl_separates`, `youngTail_isErgodic`, `youngTail_invariant_measurable_ae_const`, `theorem_main`), Corollary 1 (`cor_iso`, `cor_iso_ae_inverse`), and concrete `k = 3` joint non-vacuity (`joint_nonvacuity_three_letter`). |
| `Papers/arxiv-2101.06080/Errata.lean` | Compiling counterexamples for the two discrepancies documented in `README.md#formalization-notes`. |
| `Papers/arxiv-2101.06080.lean` | Root umbrella importing all modules above. |

## Formalization Notes

### Statement and Proof Notes for `arXiv:2101.06080v1`

This note records two minor discrepancies encountered when formalizing A. M. Vershik and
N. V. Tsilevich, *Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080v1`), together with compiling counterexamples in
`Papers/arxiv-2101.06080/Errata.lean` and the sharp repaired statements proved in the
formalization.

### 1. Section 4.1, Lemma 1 (`main.tex`, lines 176–178)

- **Source statement**: For a word `[x]_n` over the two-letter alphabet `{1, 2}` with
  `sh([x]_n) = (λ_1, λ_2)` and bracketing rank `r([x]_n)`, Lemma 1 states: *"Then
  `λ_2 = r([x]_n)`. Namely, the second row of `Q([x]_n)` contains the indices of the free `1`'s,
  while its first row contains the indices of all the other elements."*
- **Discrepancy**: The equality `λ_2 = r([x]_n)` holds, but the description of the second row of
  `Q([x]_n)` swaps *paired* `1`'s and *free* `1`'s. During Schensted row insertion of a `1`, a box
  is added to the second row precisely when the inserted `1` bumps a `2` from the first row—that
  is, when the `1` is *paired* with a preceding `2`. When no `2` is present in the first row, the
  inserted `1` is *free* and appends to the first row.
- **Counterexamples** (`Papers/arxiv-2101.06080/Errata.lean`, encoding `{1, 2}` as `Fin 2` via
  `0 ↦ 1`, `1 ↦ 2`):
  - `errata_lemma1_word21`: For `w = 21` (`[1, 0] : List (Fin 2)`), `r(w) = λ_2 = 1` and the
    second row of `Q(w)` contains the index of the second letter (`w[1] = 0`), which is paired;
    `w` has no free letters at all.
  - `errata_lemma1_word12`: For `w = 12` (`[0, 1] : List (Fin 2)`), the first letter (`w[0] = 0`)
    is a free `1`, yet its index lies in the first row of `Q(w)`, whose second row is empty.
  - `not_lemma1_free_ones_in_second_row`: Direct negation of the stated equivalence.
- **Repair**: The second row of `Q([x]_n)` consists of the indices of the **paired `1`'s**, while
  the first row contains the indices of all remaining elements (free `1`'s, paired `2`'s, and
  free `2`'s). This repaired statement is proved as `twoLetter_rsk_rank_and_Q` in
  `Papers/arxiv-2101.06080/TwoLetter.lean`.

### 2. Section 4.2, Proof of Lemma 4 (`main.tex`, lines 291–293)

- **Source step**: For two words `x, y` differing by an adjacent transposition `(i, i + 1)` with
  `x_i = u < v = x_{i+1}`, letting `R^{(j)}(x)` and `R^{(j)}(y)` denote the first rows of
  `P_j(x)` and `P_j(y)` as multisets, the proof asserts: *"If `R^{(i+1)}(x) = R^{(i+1)}(y)`, there
  is nothing to prove. Otherwise, `max R^{(i)}(x) = u`. Set `v_{i+1} := v`. Then
  `R^{(i+1)}(x) = R^{(i+1)}(y) ∪ {v_{i+1}}`."*
- **Discrepancy**: When the common first row `R^{(i-1)}` prior to position `i` contains at least
  two elements strictly greater than `v`, say `b_1 ≤ b_2` with `u < v < b_1 ≤ b_2`, inserting
  `u` then `v` bumps `b_1` and `b_2`, whereas inserting `v` then `u` bumps `b_1` and `v`. In this
  case `R^{(i+1)}(x) ≠ R^{(i+1)}(y)`, yet `max R^{(i)}(x) ≥ b_2 > u`, and `R^{(i+1)}(x)` and
  `R^{(i+1)}(y)` have the **same** cardinality (differing by replacing `v` with `b_2`), so
  `R^{(i+1)}(x)` cannot equal `R^{(i+1)}(y) ∪ {v}`.
- **Counterexample** (`Papers/arxiv-2101.06080/Errata.lean`):
  - `errata_definetti_step_counterexample` and `errata_definetti_not_multiset_insert`: On the
    four-letter alphabet `{1, 2, 3, 4}` (`Fin 4`), take `x = (3, 4, 1, 2, 1, ...)` and
    `y = (3, 4, 2, 1, 1, ...)` (transposing positions `3` and `4` in 1-indexed notation, with
    `u = 1 < 2 = v`). Then `R^{(3)}(x) = [1, 4]` has maximum `4 ≠ 1`, while
    `R^{(4)}(x) = [1, 2] ≠ [1, 4] = R^{(4)}(y)` both have length `2`, so no element `w` satisfies
    `R^{(4)}(x) = R^{(4)}(y) ∪ {w}`.
- **Repair**: Lemma 4 itself holds without modification. Its proof is completed in
  `Papers/arxiv-2101.06080/DeFinetti.lean` (`lemma_definetti_on_flushingSet`,
  `ae_lemma_definetti`) by extending the first-row coupling invariant from two states (`Equal`,
  `PlusOne`) to three states (`Equal`, `PlusOne(v)`, and `SwapOne(v, w)` with `v < w`), all
  of which preserve monotonicity of `(v, w)` under subsequent common insertions and are forced to
  merge to `Equal` by first-row disappearance (Lemma 2).
