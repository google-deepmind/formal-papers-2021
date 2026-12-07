# Formalization of *Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancies and Sharp Repairs (`arXiv:2101.12061v1`)

This section records statement discrepancies found during the formalization of Kai Ting Keshia
Yap, David Wehlau, and Imed Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns*
(`arXiv:2101.12061v1`, `avoid-pop-1January2021.tex`). Each item
below is substantiated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) by a
formal counterexample theorem and accompanied by its sharp repair inside
`namespace Papers.arxiv_2101_12061`.

### Section 1: Preliminaries and Lattice Matrices

1. **Proposition 1.1 (`avoid-pop-1January2021.tex:390-395`) — non-uniqueness of simple quotients
   when `1` is allowed as a quotient**:
   - *Discrepancy*: Under Definitions 1.1–1.2 (`avoid-pop-1January2021.tex:349-377`), `1` is simple
     and `1[π] = π`, so every permutation `π` of length at least `2` admits both `1` and a simple
     quotient of length at least `2` (witnessed by `12 = 1[12] = 12[1, 1]`).
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_prop1_1_perm1_nonunique`.
   - *Sharp repair*: Restricting the simple quotient to size `≥ 2` restores uniqueness for `|π| ≥ 2`
     (`Papers.arxiv_2101_12061.prop1_1_unique_simple_quotient`), while `1` is the unique simple
     quotient of `1` (`Papers.arxiv_2101_12061.prop1_1_unique_simple_quotient_perm1`).

2. **Theorem 1.1 (`avoid-pop-1January2021.tex:452-454`; proof of Corollary 1.1.1 at line `469`) —
   `3412` vs `3142`**:
   - *Discrepancy*: States that a permutation is separable if and only if it avoids `2413` and
     `3412`. However, `3412 = 12 ⊖ 12` is separable yet contains `3412`, whereas `3142` avoids
     `2413` and `3412` yet is simple of size `4` and not separable.
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_thm_separable_3412`.
   - *Sharp repair*: Separable permutations are characterized by avoiding `{2413, 3142}`
     (`Papers.arxiv_2101_12061.thm_separable`), which yields Corollary 1.1.1
     (`Papers.arxiv_2101_12061.cor_separable`).

3. **Proposition 1.3, Part 1 (`avoid-pop-1January2021.tex:860-861`) — top-to-bottom row indexing in
   lattice blocks**:
   - *Discrepancy*: The index formula `(α_{s,t})_{a,b} = M_{j_{s-1}+a, i_{t-1}+b}` uses ascending
     value intervals `[j_{s-1}+1, j_s - 1]` instead of the top-to-bottom row convention
     `M(π)_{n-i+1, j} = 1 ↔ π_j = i` defined at line `719`. For `π = 3124` and `p = 312`,
     `j_1 - j_0 - 1 = 0` rows, whereas the top-to-bottom block `α_{1,4}` has height `1`, entry `1`,
     and weight `1`.
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_prop1_2_part1`.
   - *Sharp repair*: Reversing the value-interval index from top to bottom matches the matrix entry
     formula (`Papers.arxiv_2101_12061.prop1_2_part1_repaired`).

4. **Proposition 1.3, Part 4 (`avoid-pop-1January2021.tex:864`) — square block submatrices**:
   - *Discrepancy*: Claims every square block submatrix of `L_p(π)` has equal total row and column
     counts. For `π = 3124` and `p = 312`, the `1 × 1` block `α_{1,1}` has `1` row and `0` columns.
     (This unused property fails on proper square block submatrices in general.)
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_prop1_2_part4`.
   - *Sharp repair*: Across the full `(m + 1) × (m + 1)` lattice block matrix, total row height and
     total column width both equal `|π| - |p|` (`Papers.arxiv_2101_12061.prop1_2_part4_repaired`).

### Section 2: Permutations Avoiding $\lambda$ and $\mathcal{P}$

5. **Lemma 2.1 (`avoid-pop-1January2021.tex:931-933`) — omission of length-`1` simple
   permutation**:
   - *Discrepancy*: Lists only `{12, 21, 2413}` as the simple permutations avoiding `λ`, omitting
     `1` (`perm1`), which is simple under Definition 1.1 and avoids `λ`.
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_lem2_1_perm1`.
   - *Sharp repair*: Simple `λ`-avoiders are `{1, 12, 21, 2413}`
     (`Papers.arxiv_2101_12061.isSimplePerm_avoids_popLambda_iff`).

6. **Lemma 2.2 (`avoid-pop-1January2021.tex:1008-1012`) — family indices and omitted
   `21[I_{n-1}, 1]`**:
   - *Discrepancy*: Lists `21[I_{n-1}, 12]`, `21[I_{n-2}, 21]`, and `2431[I_ℓ, I_{n-ℓ-2}, 1, 1]`
     for `ℓ ∈ [2, n - 1]`: `21[I_{n-1}, 12]` has length `n + 1` (`|21[I_3, 12]| = 5`),
     `21[I_{n-1}, 1]` is omitted (witnessed at `n = 4` by `2341`), `ℓ = 1` is omitted (witnessed at
     `n = 4` by `2431`), and `ℓ = n - 1` makes `n - ℓ - 2` non-positive.
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_lem2_2_skew`.
   - *Sharp repair*: For `n ≥ 4`, the `n` skew-sum decomposable `λ`-avoiders are `21[I_{n-2}, 12]`,
     `21[I_{n-2}, 21]`, `21[I_{n-1}, 1]`, and `2431[I_ℓ, I_{n-ℓ-2}, 1, 1]` for `1 ≤ ℓ ≤ n - 3`
     (`Papers.arxiv_2101_12061.skewDecomposable_avoids_popLambda_iff`,
     `Papers.arxiv_2101_12061.card_skewDecompLambdaFinset`).

7. **Theorem 2.4 (`avoid-pop-1January2021.tex:1073-1076`) — `i = 1` summation index**:
   - *Discrepancy*: Writing `2n - 3 + ∑_{i=1}^{n-1} (2i - 3) |Av_{n-i}(λ)|` evaluates the `i = 1`
     coefficient `(2i - 3)` as `-1` rather than `+1` (since there is `1` sum-indecomposable
     `1`-permutation avoiding `λ`), giving `4` instead of `16 = |Av_4(λ)|` at `n = 4`.
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_thm2_4_i1`.
   - *Sharp repair*: `2n - 3 + |Av_{n-1}(λ)| + ∑_{i=2}^{n-1} (2i - 3) |Av_{n-i}(λ)|`
     (`Papers.arxiv_2101_12061.card_avoidsPOPOfSize_popLambda_rec`).

8. **Lemma 2.5 (`avoid-pop-1January2021.tex:1095-1097`) — omission of length-`1` simple
   permutation**:
   - *Discrepancy*: Lists only `{12, 21, 3142, 41352}` as simple permutations avoiding `𝒫`, omitting
     `1` (`perm1`).
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_lem2_5_perm1`.
   - *Sharp repair*: Simple `𝒫`-avoiders are `{1, 12, 21, 3142, 41352}`
     (`Papers.arxiv_2101_12061.isSimplePerm_avoids_basisP_iff`).

9. **Lemma 2.6 (`avoid-pop-1January2021.tex:1168-1171`) — missing `n ≥ 4` hypothesis**:
   - *Discrepancy*: Claims there are `4` skew-sum decomposable `n`-permutations in `Av(𝒫)` without
     requiring `n ≥ 4`. At `n = 3`, there are only `3` (`{231, 312, 321}`), and `312[1, I_{n-3}, 21]`
     and `231[21, I_{n-3}, 1]` require `n ≥ 4`.
   - *Disproof*: `Papers.arxiv_2101_12061.erratum_lem2_6_size_three`.
   - *Sharp repair*: For `n ≥ 4`, there are `4` skew-sum decomposable `𝒫`-avoiders
     (`Papers.arxiv_2101_12061.skewDecomposable_avoids_basisP_iff`,
     `Papers.arxiv_2101_12061.card_skewDecompBasisPFinset`).

10. **Theorem 2.9 (`avoid-pop-1January2021.tex:1270-1272`) — `i = 1` summation index**:
    - *Discrepancy*: Same `i = 1` summation index gives `-|Av_{n-1}(𝒫)|` instead of `+|Av_{n-1}(𝒫)|`,
      yielding `4` instead of `16 = |Av_4(𝒫)|` at `n = 4`.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_thm2_9_i1`.
    - *Sharp repair*: `2n - 3 + |Av_{n-1}(𝒫)| + ∑_{i=2}^{n-1} (2i - 3) |Av_{n-i}(𝒫)|`
      (`Papers.arxiv_2101_12061.card_avoidsFinsetOfSize_basisP_rec`).

11. **Theorem 2.10 (`avoid-pop-1January2021.tex:1289-1315`) — base bijection on `21[I_k, 12]`**:
    - *Discrepancy*: The piecewise base map `g` specifies only `312 ↦ 231` rather than the family
      `21[I_k, 12] ↦ 21[I_{k+1}, 1]` (`k ≥ 1`). Consequently `21[I_k, 12]` (`k ≥ 2`, witnessed at
      `n = 4` by `3412 = 21[I_2, 12]`) is omitted from the domain in `Av(λ)`, and `21[I_{k+1}, 1]`
      (`k ≥ 2`, witnessed at `n = 4` by `2341 = 21[I_3, 1]`) is omitted from the image in `Av(𝒫)`.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_thm2_10_literal`.
    - *Sharp repair*: Replacing `312 ↦ 231` by `21[I_k, 12] ↦ 21[I_{k+1}, 1]` for all `k ≥ 1` gives
      the bijections `Papers.arxiv_2101_12061.lambdaToPEquiv` and
      `Papers.arxiv_2101_12061.lambdaToPEquivAll`.

### Section 3: Star Patterns $Q_k$, Juggling Sequences, and Shrub Forests

12. **Subsection 3.2, Juggling sequence prose conditions (`avoid-pop-1January2021.tex:1485-1503`)**:
    - *Discrepancy*: Combining (i) `σ_i = 1 ↔ t_i > 0`, (ii) `i ↦ i + t_i (mod n)` injective on `[n]`,
      and (iii) `σ_i = 1 ↔ ∃ j, i ≡ j + t_j (mod n)` leaves no valid throw sequences whenever
      `1 ≤ b < n` (witnessed at `n = 2, b = 1, σ = (1, 0)`), because surjectivity of `j ↦ j + t_j
      (mod n)` forces `σ_i = 1` for every `i`.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_juggling_literal_prose_empty`.
    - *Sharp repair*: Formalize the state-transition juggling model matching Chung–Graham (2008),
      Table 2, and Theorems 3.4–3.5 (`Papers.arxiv_2101_12061.IsGroundStateJugglingSeq`,
      `Papers.arxiv_2101_12061.isGroundStateJugglingSeq_iff`,
      `Papers.arxiv_2101_12061.jugglingEquivAvoidsPopQ`).

13. **Subsection 3.3, Shrub forest definition (`avoid-pop-1January2021.tex:1603-1607`) — omitted heap
    `i = 0`**:
    - *Discrepancy*: Requires `π_{3i+1} < π_{3i+2}` and `π_{3i+1} < π_{3i+3}` for `i ∈ [n - 1]`
      rather than `0 ≤ i < n`. At `n = 1`, `[0] = ∅` imposes no condition on the first triple and
      produces `{123, 132, 213}` (size `3 ≠ 2 = |P_3|`), contradicting Theorem 3.6.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_shrubForests_omit_zero`.
    - *Sharp repair*: Index over `0 ≤ i < n` (`Papers.arxiv_2101_12061.shrubForests`,
      `Papers.arxiv_2101_12061.shrubRecursive_eq_shrubForests`,
      `Papers.arxiv_2101_12061.avoidsPopQ4EquivShrub`).

14. **Subsection 3.3, Proof of Theorem 3.8 (`avoid-pop-1January2021.tex:1746-1759`) — position-swap
    map in proof**:
    - *Discrepancy*: The proof asserts `π ∈ Av_n(Q_k) ↔ π_j π_{[2,j-1]} π_1 π_{[j+1,n]} ∈ Av_n(Q_{k,j})`,
      which does not preserve avoidance. Counterexamples at `n = 5, k = 4`:
      `24513 ∈ Av_5(Q_4)` maps to `42513 ∉ Av_5(Q_{4,2})`, `23451 ∈ Av_5(Q_4)` maps to
      `43251 ∉ Av_5(Q_{4,3})`, and `31245 ∈ Av_5(Q_4)` maps to `41235 ∉ Av_5(Q_{4,4})`
      (and value-swapping via `π⁻¹` or conjugating by `(0, j)` likewise fails on
      `14523 ∈ Av_5(Q_4)`).
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_popQkj_swap_not_preserving`.
    - *Sharp repair*: Recursively deleting the maximum element and shifting its allowable position
      window (`Papers.arxiv_2101_12061.maxPosAvoidsPopQkjEquiv` together with
      `Papers.arxiv_2101_12061.shiftMaxPosEquiv` in `StarPatterns.lean`) constructs the genuine
      bijections `Papers.arxiv_2101_12061.avoidsPopQkjEquivAvoidsPopQ` and
      `Papers.arxiv_2101_12061.avoidsPopQ4jEquivShrub`.

### Section 4: Levels in Compositions of Ones and Twos

15. **Lemma 4.1 (`avoid-pop-1January2021.tex:1821-1824`) — shifted Fibonacci index**:
    - *Discrepancy*: Fixes `F(0) = 0, F(1) = 1` and states `|𝒞_n| = F(n)` for `n ≥ 1`, whereas
      `|𝒞_2| = |{1 + 1, 2}| = 2 ≠ 1 = F(2)`.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_lemma_4_1`.
    - *Sharp repair*: `|𝒞_n| = F(n + 1)` for all `n ≥ 1` (`Papers.arxiv_2101_12061.card_compSetC`).

16. **Lemma 4.2 (`avoid-pop-1January2021.tex:1832-1835`) — shifted Fibonacci index and
    sum-decomposability bound**:
    - *Discrepancy*: States `|Av_n(P_3)| = F(n)` (the proof at line `1846` evaluates to `F(n + 1)`)
      and claims all `n`-permutations avoiding `P_3` are sum-decomposable for `n ≥ 2`. At `n = 2`,
      `|Av_2(P_3)| = 2 ≠ 1 = F(2)` and `21 ∈ Av_2(P_3)` is sum-indecomposable.
    - *Disproofs*: `Papers.arxiv_2101_12061.erratum_lemma_4_2_card`,
      `Papers.arxiv_2101_12061.erratum_lemma_4_2_sum`.
    - *Sharp repairs*: `|Av_n(P_3)| = F(n + 1)` for `n ≥ 1`
      (`Papers.arxiv_2101_12061.card_avoids_popP3`) and sum-decomposability holds for `n ≥ 3`
      (`Papers.arxiv_2101_12061.isSumDecomposable_of_avoids_popP3`).

17. **Lemma 4.5, Proof Claims 1, 2, 4 (`avoid-pop-1January2021.tex:2032-2035`) — `P_3` vs `P_4`**:
    - *Discrepancy*: Proof items 1, 2, and 4 interchange `P_3` and `P_4`, stating
      `12[1, σ] ∈ Av_n(P_4) ↔ σ ∈ Av_{n-1}(P_3)`, `12[21, σ] ∈ Av_n(P_4) ↔ σ ∈ Av_{n-2}(P_3)`,
      and `3142[1, 1, σ, 1] ∈ Av_n(P_4) ↔ σ ∈ Av_{n-3}(P_4)` (whereas Lemma 4.5's statement at
      lines `2018-2021` is correct). Witnessed by `σ = 312 ∈ Av_3(P_4) \ Av_3(P_3)`.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_lemma_4_5_proof_claims`.
    - *Sharp repair*: Corrected equivalences and 4-way partition in
      `Papers.arxiv_2101_12061.avoidsPOP_popP4_partition`.

18. **Theorem 4.6 (`avoid-pop-1January2021.tex:2118-2131`) — domain `n ≥ 1` and base cases**:
    - *Discrepancy*: (i) Includes `n = 0` (`ℒ_1 = Av_0(P_4) = ∅`) with clause `k = 1 = r_1 ↦ 1`
      (size `1 ≠ 0`); (ii) sends $\overline{1+1} \in \mathcal{L}_2$ to `21 ∉ Av_1(P_4)` instead of `1`; (iii)
      omits $\overline{2+2} \in \mathcal{L}_4$ (`n = 3`), whose prefix is empty and whose image under
      `3142[1, 1, σ, 1]` would have size `≥ 4 ≠ 3`.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_thm_4_6_base_cases`.
    - *Sharp repair*: Restricting to `n ≥ 1` and setting $g(\overline{1+1}) = 1$ and
      $g(\overline{2+2}) = 312$ (matching Table 6) yields `Papers.arxiv_2101_12061.levelP4Equiv`.

19. **Table 6 (`avoid-pop-1January2021.tex:2146, 2149-2151`) — row swaps at `n = 4` and
    $2+\overline{1+1}$ inflation**:
    - *Discrepancy*: At `n = 4`, Table 6 swaps the images of $1+1+\overline{1+1}+1$ vs
      $\overline{1+1}+2+1$ (`1342` vs `1324`) and $2+1+\overline{1+1}$ vs $1+2+\overline{1+1}$
      (`3241` vs `2431`), and at `n = 3` writes `21[1, 21]` instead of `21[21, 1]` for
      $2+\overline{1+1}$.
    - *Disproof*: `Papers.arxiv_2101_12061.erratum_table_7_swap`.
    - *Sharp repair*: Verified entry table `Papers.arxiv_2101_12061.table_g_correspondence_checks`.

### Section 5: Partial Sums of Signed Displacements

20. **Theorem 5.4 (`avoid-pop-1January2021.tex:2523-2533`, Subsection 5.3) — base case `2413`,
    recursion on `β`, and sum-indecomposability of `α`**:
    - *Discrepancy*: The literal piecewise formula `θ(π) = π` (`|π| ≤ 4`), `θ(2413 ⊕ β) = β ⊕ 3142`,
      and `θ(α ⊕ β) = β ⊕ α` (`α ≠ 2413`) fails on three counts: (i) `2413 ∈ Av_4(R_4)` has second
      partial sum `3 > 2`, so `2413 ∉ 𝔖_4`; (ii) `1 ⊕ 2413 ∈ Av_5(R_4)`, whereas `2413 ⊕ 1 ∉ 𝔖_5`
      because `θ` does not recurse on `β`; (iii) `21345 = 21 ⊕ 123 = 2134 ⊕ 1` with
      `123 ⊕ 21 ≠ 1 ⊕ 2134` shows the third clause is not well-defined unless `α` is required to be
      sum-indecomposable.
    - *Disproofs*: `Papers.arxiv_2101_12061.erratum_thm5_6_literal`,
      `Papers.arxiv_2101_12061.not_literal_thm5_6`,
      `Papers.arxiv_2101_12061.not_wellDefined_literal_thm5_6_clause`.
    - *Sharp repair*: Mapping `2413 ↦ 3142` and recursing along the unique left sum-indecomposable
      decomposition (`θ(α ⊕ β) = θ(β) ⊕ θ_base(α)`) gives the explicit bijections
      `Papers.arxiv_2101_12061.r4ToConformingEquiv` and
      `Papers.arxiv_2101_12061.r4ToConformingEquivAll`.

## Source & Attribution

- **Title**: *Permutations Avoiding Certain Partially-ordered Patterns*
- **Author(s)**: Kai Ting Keshia Yap, David Wehlau, Imed Zaguia
- **Copyright**: Copyright © 2021 Kai Ting Keshia Yap, David Wehlau, Imed Zaguia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.12061 (`arXiv:2101.12061v1`); DOI: https://doi.org/10.37236/10206; *The Electronic Journal of Combinatorics* (2021-07-16)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes all six sections of Yap, Wehlau, and Zaguia (`arXiv:2101.12061v1`,
compiled from `avoid-pop-1January2021.tex` and accompanying `.tikz` diagrams) strictly inside
`namespace Papers.arxiv_2101_12061` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

All definitions, lemmas, propositions, theorems, corollaries, examples, and small-size tables are
proved on canonical shared carriers from `Mathlib` (`Matrix`, `Matrix.permanent`, `Composition`,
`Nat.fib`) and `PaperLib.Combinatorics.PermutationPattern` (`PatternPerm`, `CycleAvoidance`,
`SchroderOrbit`, `SkewSum`, `PartiallyOrderedPattern`, `Simple`, `Inflation`). Where minor index,
boundary, base-case, or recursive-clause discrepancies appear in the source manuscript, the literal
claims are disproved via counterexample theorems and paired with sharp repaired statements in
[Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2101_12061.lean](Papers/arxiv_2101_12061/) — root export importing all 17 paper
  modules.

### Section 1: Preliminaries, Separable Permutations, and Lattice Matrices
- [Papers/arxiv_2101_12061/LatticeMatrix.lean](Papers/arxiv_2101_12061/LatticeMatrix.lean) — intervals, factors, simple quotient and block
  uniqueness (Proposition 1.1), separable avoidance characterization `{2413, 3142}` (Theorem 1.1,
  Corollary 1.1.1), Hasse diagrams, POPs, permutation/pattern matrices, lattice blocks `L_p(π)`,
  top-to-bottom block indexing and bar/weight properties (Proposition 1.3), and adjacency/cardinal
  direction predicates (Definition 1.15).

### Section 2: Permutations Avoiding $\lambda$ and $\mathcal{P}$
- [Papers/arxiv_2101_12061/AvoidLambdaDefs.lean](Papers/arxiv_2101_12061/AvoidLambdaDefs.lean) — definitions of `popLambda` (`1 > 2, 1 > 4`) and
  `basisP`, index characterizations, and classification of simple `λ`-avoiders (`Lemma 2.1`) via
  `L_{312}(π)`.
- [Papers/arxiv_2101_12061/AvoidLambdaEnum.lean](Papers/arxiv_2101_12061/AvoidLambdaEnum.lean) — skew-sum decomposable `λ`-avoiders (`Lemma 2.2`),
  `2413` inflations (`Lemma 2.3`), and enumeration recurrence `card_avoidsPOPOfSize_popLambda_rec`
  (`Theorem 2.4`).
- [Papers/arxiv_2101_12061/AvoidPSetSimple.lean](Papers/arxiv_2101_12061/AvoidPSetSimple.lean) — classification of simple `𝒫`-avoiders (`Lemma 2.5`)
  via `L_{3142}(π)`.
- [Papers/arxiv_2101_12061/AvoidPSetSkew.lean](Papers/arxiv_2101_12061/AvoidPSetSkew.lean) — skew-sum decomposable `𝒫`-avoiders (`Lemma 2.6`).
- [Papers/arxiv_2101_12061/AvoidPSet.lean](Papers/arxiv_2101_12061/AvoidPSet.lean) — `3142` and `41352` inflations (`Lemmas 2.7–2.8`), enumeration
  recurrence `card_avoidsFinsetOfSize_basisP_rec` (`Theorem 2.9`), and Wilf equivalence
  `wilfEquiv_popLambda_basisP`.
- [Papers/arxiv_2101_12061/AvoidLambdaBij.lean](Papers/arxiv_2101_12061/AvoidLambdaBij.lean) — explicit recursive bijection `lambdaToPEquiv` /
  `lambdaToPEquivAll` between `Av(λ)` and `Av(𝒫)` (`Theorem 2.10`).

### Section 3: Star Patterns $Q_k$, Juggling Sequences, and Shrub Forests
- [Papers/arxiv_2101_12061/StarPatterns.lean](Papers/arxiv_2101_12061/StarPatterns.lean) — star POPs $Q_k$ and $Q_{k,j}$, inductive and
  permanent-based enumeration (`Theorems 3.1, 3.3`, Percus's restriction lemma `Lemma 3.2`),
  ground-state juggling sequence model and bijection `jugglingEquivAvoidsPopQ` (`Theorems 3.4–3.5`),
  2-ary shrub forests and bijections `avoidsPopQ4EquivShrub` / `avoidsPopQ4jEquivShrub`
  (`Theorems 3.6–3.8`).

### Section 4: Levels in Compositions of Ones and Twos
- [Papers/arxiv_2101_12061/CompositionLevelsDefs.lean](Papers/arxiv_2101_12061/CompositionLevelsDefs.lean) — POPs $P_k$, `{1, 2}`-compositions `𝒞_n`
  (`Lemma 4.1`), marked compositions `ℒ_n`, and `Table 4` checks.
- [Papers/arxiv_2101_12061/CompositionLevelsP3.lean](Papers/arxiv_2101_12061/CompositionLevelsP3.lean) — `Av_n(P_3)` enumeration (`Lemma 4.2`),
  explicit bijection `compP3Equiv : 𝒞_n ≃ Av_n(P_3)` (`Theorem 4.3`), and `Table 5` (`f`) / `Table 6`
  checks.
- [Papers/arxiv_2101_12061/CompositionLevelsP4.lean](Papers/arxiv_2101_12061/CompositionLevelsP4.lean) — four-way decomposition of `ℒ_n`
  (`Lemma 4.4`) and `Av_n(P_4)` (`Lemma 4.5`) with simple classification and enumeration `n F(n)`.
- [Papers/arxiv_2101_12061/CompositionLevelsBij.lean](Papers/arxiv_2101_12061/CompositionLevelsBij.lean) — explicit bijection
  `levelP4Equiv : ℒ_{n+1} ≃ Av_n(P_4)` (`Theorem 4.6`) and `Table 6` (`g`) verification.

### Section 5: Partial Sums of Signed Displacements
- [Papers/arxiv_2101_12061/SignedDisplacementsDefs.lean](Papers/arxiv_2101_12061/SignedDisplacementsDefs.lean) — POPs $R_k$, `Av_n(R_4)` structure
  and recurrence (`Theorem 5.1`, `Corollary 5.1.1`), signed displacements, partial sums, conforming
  set `𝔖_n`, and zero-partial-sum characterization (`Lemma 5.2`).
- [Papers/arxiv_2101_12061/SignedDisplacementsBij.lean](Papers/arxiv_2101_12061/SignedDisplacementsBij.lean) — computable sum-cut decomposition,
  `𝔖_n` structure and recurrence (`Theorem 5.3`, `Corollary 5.3.1`), and repaired recursive
  bijection `r4ToConformingEquiv` / `r4ToConformingEquivAll` (`Theorem 5.4`).

### Section 6: Simple Permutations Avoiding `{2413, 3412, 3421}`
- [Papers/arxiv_2101_12061/FibonacciSimplesDefs.lean](Papers/arxiv_2101_12061/FibonacciSimplesDefs.lean) — prefix structural lemmas
  (`Lemmas 6.2–6.3`), partition `A_n, B_n, C_n`, and small-size verification.
- [Papers/arxiv_2101_12061/FibonacciSimplesMaps.lean](Papers/arxiv_2101_12061/FibonacciSimplesMaps.lean) — insertion/deletion maps `f_A, f_B, f_C`
  and `g_A, g_B, g_C` preserving simplicity and pattern avoidance (`Lemmas 6.4–6.9`).
- [Papers/arxiv_2101_12061/FibonacciSimplesEnum.lean](Papers/arxiv_2101_12061/FibonacciSimplesEnum.lean) — inverse bijections on `A_n, B_n, C_n`,
  shifted Fibonacci enumeration `card_fibSimples` (`Theorem 6.1`), and `2431`-avoidance invariance
  of `fibSimples` (`Section 8`).
