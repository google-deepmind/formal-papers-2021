# Formalization of *On the Number of Maximum Inner Distance Latin Squares* (`arXiv:2112.13912v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified between `main.tex` (`arXiv:2112.13912v1`) and the Lean 4 formalization in `Papers/arxiv_2112_13912/`. Each item includes a compiling Lean counterexample satisfying the paper's standing assumptions alongside the sharpened statement proved in Lean.

1. **Lemma 2.7, Item 0 (`main.tex:363`, `arXiv:2112.13912v1`)**
   - **Source statement**: Requires partial sums of a difference row `d` to be non-zero modulo `n` only for strict intervals `1 ≤ j₁ < j₂ ≤ n - 1`.
   - **Note**: Omitting `j₁ = j₂` allows single entries `h_j ≡ 0 (mod n)`, which repeat adjacent symbols in the reconstructed row.
   - **Counterexample and formalization**: `lemma_diffRow_strict_lt_counterexample` (`BasicTools.lean`) exhibits `d = ![0, 1, 1, 1]` at order `n = 5` satisfying every `j₁ < j₂` partial-sum check yet failing `IsLatinRow`; the repaired equivalence `isLatinRow_iff_isValidDiffRow` quantifies over `j₁ ≤ j₂`.

2. **Lemma 2.11, Sentence 2 (`main.tex:477`, `arXiv:2112.13912v1`)**
   - **Source statement**: States that a Latin square `L = ℓ(1, H, V)` is both a circulant (or back-circulant) and a row product if and only if `H` and `V` are constant matrices.
   - **Note**: The backward direction fails when the constant horizontal difference `c_h` and vertical difference `c_v` do not satisfy `c_v = -c_h` (circulant) or `c_v = c_h` (back-circulant) modulo `n`.
   - **Counterexample and formalization**: `lemma_circulant_rowProduct_counterexample` (`GraphAndMatrices.lean`) verifies that `L(i, j) = (i + 2j) mod 5` at `n = 5` has constant `H = 2` and `V = 1` (and is a row product) yet is neither circulant nor back-circulant; the sharp equivalences `isCirculant_isRowProduct_iff` and `isBackCirculant_isRowProduct_iff` include the constant-ratio condition.

3. **Lemma 3.1, Item 1 (`main.tex:542`, `arXiv:2112.13912v1`)**
   - **Source statement**: Writes `h + ∑_{j=1}^n ε_j ≡ 0 (mod n)` for an extended difference row `d_* = (ε_1, …, ε_{n-1}, h)`.
   - **Note**: Because `ε_n = h` by notation, summing up to `n` instead of `n - 1` double-counts the final entry `h`.
   - **Counterexample and formalization**: `lemma_extDiffRow_sum_counterexample` (`ExtDiffRows.lean`) proves at `n = 6` that `r = ![0, 2, 4, 1, 3, 5]` satisfies `(h + ∑_{j=0}^5 d_* j) % 6 ≠ 0`, while the correct identity `∑_{j=0}^{n-1} d_* j ≡ 0 (mod n)` holds in `sum_extDiffRow_modEq_zero`.

4. **Lemma 3.1, Item 3 (`main.tex:544`, `arXiv:2112.13912v1`)**
   - **Source statement**: States that a normal row `r` of inner distance `k` is a Hamiltonian cycle if and only if `|h| ≤ k`.
   - **Note**: Wrap-around distance between `r_{n-1}` and `r_0` is `dist(h_n, 0) = n / 2 - |h|`, so the condition `dist(r_{n-1}, r_0) ≥ k` is equivalent to `|h| ≤ n / 2 - k` rather than `|h| ≤ k`.
   - **Counterexample and formalization**: `lemma_extDiffTail_cyclic_counterexample` (`ExtDiffRows.lean`) shows at `n = 6` that both directions of `|h| ≤ k` fail (`k = 2` with `|h| = 2 ≤ 2` is non-cyclic, while `k = 1` with `|h| = 2 > 1` is cyclic); the repaired equivalence is `isCyclicRow_iff_extDiffTail_le`.

5. **Corollary 3.4 (`main.tex:687–689`, `arXiv:2112.13912v1`)**
   - **Source statement**: States that for even `n ≥ 6` there are `n + 2` (if `n = 4k`) or `n` (if `n = 4k + 2`) circulant maximum-inner-distance Latin squares (and likewise back-circulants).
   - **Note**: The counts `n + 2` and `n` apply to *normal* (`m_{1,1} = 1`) squares; without fixing the top-left symbol, symbol additions multiply each count by `n`, giving `n(n + 2)` and `n^2` (as used later in Theorem 3.17).
   - **Counterexample and formalization**: `corol_circulant_count_counterexample` (`CycleCounts.lean`) proves at `n = 6` that there are `36` total circulant squares in `MiD 6` (`36 ≠ 6`); `natCard_normal_circulant_MiD` and `natCard_circulant_MiD` (and their back-circulant counterparts) formalize both the normal and total counts.

6. **Theorem 3.7 (`main.tex:780–782`, `arXiv:2112.13912v1`)**
   - **Source statement**: Defines `P(n)` as "the number of Hamiltonian paths in the maximum distance graph" and evaluates it as `n^2 / 4 + 2` (`4 ∣ n`) or `n^2 / 4 + 1` (`n ≡ 2 mod 4`).
   - **Note**: Throughout Sections 3.1 and 3.4 (`main.tex:548, 1124`), `P(n)` specifically counts *normal* maximum-inner-distance rows (equivalently, directed Hamiltonian paths starting at vertex `1`, or `0` in `Fin n`); without fixing the starting vertex there are `n * P(n)` directed Hamiltonian walks and `n * P(n) / 2` undirected Hamiltonian paths.
   - **Counterexample and formalization**: `thm_number_of_paths_unrooted_counterexample` (`PathCounts.lean`) proves at `n = 6` that `P(6) = 10` rooted paths, whereas there are `60` directed Hamiltonian walks and `30` undirected Hamiltonian paths; `evenMiDPathCount_of_even`, `natCard_hamiltonianWalk_maxDistGraph`, and `natCard_undirectedHamiltonianPath_maxDistGraph` formalize all three counts.

7. **Lemma 3.13, Item 1 (`main.tex:955`, `main.tex:922`, `arXiv:2112.13912v1`)**
   - **Source statement**: States that for even `n ≥ 6`, Row A has five neighbors: itself, the Type 1 row with `h = n / 2 - 1`, two Type 2 rows with `h = 2 - n / 2`, and one Type 2 row with `m = 1` and `h = 3 - n / 2`.
   - **Note**: At `n = 6` (`m = 3`), `3 - n / 2 = 0`, which cannot be the tail of a Type 2 extended difference row (Type 2 rows satisfy `1 ≤ |h| ≤ n / 2 - 2`), so the fifth neighbor exists only for `n ≥ 8` (`m ≥ 4`); at `n = 6`, Row A has `4` neighbors.
   - **Counterexample and formalization**: `lemma_rowA_neighbors_n6_counterexample` (`NeighborClassification.lean`) proves that no Type 2 row of order `6` has tail `0` and `rowA 6` has exactly `4` neighbors; `areNeighbors_rowA_iff` explicitly guards the fifth branch with `4 ≤ m`.

8. **Lemma 2.11, Sentence 1 (`main.tex:477,480`, `arXiv:2112.13912v1`)**
   - **Source statement**: States that if `L = ℓ(1, H, V)` is circulant (or back-circulant), then `H` and `V` are both circulant (or back-circulant), and its proof (`main.tex:480`) asserts `"so that L is circulant if and only if both H and V are"`.
   - **Note**: While the `(n - 1) × n` vertical difference matrix `V` is cyclically shifted across all `n` columns (`vertDiff_circulant`, `vertDiff_backCirculant`), the `n × (n - 1)` horizontal difference matrix `H` omits the wrap-around column difference and satisfies only the non-wrapping diagonal shift (`horizDiff_circulant`, `horizDiff_backCirculant`), failing cyclic row-shift across the column wrap `n - 2 → 0`. Furthermore, as shown in item 2, the converse claim in `main.tex:480` omits the compatibility offset `h_{0,0} + v_{0,1} ≡ 0` (circulant) or `v_{0,0} = h_{0,0}` (back-circulant) modulo `n`.
   - **Counterexample and formalization**: `lemma_circulant_horizDiff_wrap_counterexample` (`GraphAndMatrices.lean`) verifies at order `n = 6` (`MiD 6`) that `circulantOfRow ![0, 2, 4, 1, 5, 3]` fails cyclic row-shift across the column wrap (`horizDiff L 1 0 ≠ horizDiff L 0 4`, and analogously for `backCirculantOfRow`), while `isCirculant_iff_horizDiff_vertDiff` and `isBackCirculant_iff_horizDiff_vertDiff` prove the sharp characterizations.

9. **Theorems 2.5 and 2.6 (`arXiv:2112.13912v1`)**
   - **Source statement**: State that a Latin row (resp. circulant or back-circulant Latin square) of inner distance `k` is equivalent to a Hamiltonian path (resp. cycle) on the distance-`k` graph `distGraph n k`.
   - **Note**: Because `distGraph n k` has edges for `dist(x, y) ≥ k`, its Hamiltonian paths and cycles correspond to rows and circulants/back-circulants with inner distance at least `k` (`k ≤ rowInnerDist r` and `k ≤ innerDist L`) rather than literally `= k`.
   - **Formalization**: `rowToWalkEquiv`, `normalRowToWalkEquiv`, `cyclicRowToCycleEquiv`, `circulant_innerDist_ge_iff`, and `backCirculant_innerDist_ge_iff` (`HamiltonianWalks.lean`) formalize the sharp `k ≤ rowInnerDist r` and `k ≤ innerDist L` equivalences.

10. **Lemma 2.10 (`main.tex:464,468`, `arXiv:2112.13912v1`)**
    - **Source statement**: States that if columns `j` and `j + 1` of `V` are equal, then "row `j` of `H` is constant", whereas the proof (`main.tex:468`) concludes that column `j` of `H` has constant entry `h_{1, j}`.
    - **Note**: The statement contains a minor typographical slip ("row `j`" instead of "column `j`").
    - **Formalization**: `horizDiff_col_const_of_vertDiff_eq` (`GraphAndMatrices.lean`) formalizes the intended statement that column `j` of `H` is constant.

## Source & Attribution

- **Title**: *On the Number of Maximum Inner Distance Latin Squares*
- **Author(s)**: Omar Aceval Garcia
- **Copyright**: Copyright © 2021 Omar Aceval Garcia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13912 (`arXiv:2112.13912v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Omar Aceval Garcia's `arXiv:2112.13912v1` (Abstract through Section 3.4) inside `namespace Papers.arxiv_2112_13912`, built on canonical `LatinSquare` (`PaperLib.Combinatorics.LatinSquare.Basic`), `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Hamiltonian`), and `ZMod` (`Mathlib.Data.ZMod.Basic`) carriers.

- **Standing scope**: Enumeration results cover all `n ≥ 5` (`n` odd via `natCard_MiD_of_odd`, which also holds at `n = 3`; `n ≥ 6` even via `natCard_MiD_of_even`), matching Section 1's exclusion of `n ≤ 4` (with `natCard_MiD_four_ne` and `exists_mem_MiD_four_not_classified` verifying why the `n = 4` Klein-four XOR square lies outside the even-order formula).
- **Open conjecture**: The Section 2.1 monotonicity conjecture is defined as the predicate `InnerDistMonotone` alongside `innerDistMonotone_step_iff` and proved unconditionally for `n ≤ 4` (`innerDistMonotone_of_le_four`).
- **Statement clarifications and formalization notes**: Ten minor index, qualifier, or boundary discrepancies in `arXiv:2112.13912v1` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Cyclic distance, `innerDist`, `LS`, `MiD`, symbol additions, `distConjugate`, `distGraph`, `IsCirculant`, `IsBackCirculant`, `diffRow`, `horizDiff`, `vertDiff`, `IsRowProduct`, `extDiffRow`, `rowA`, `rowC`, `AreNeighbors`, `IsDetermined` |
| `BasicTools.lean` | Maximum inner distance bound (`innerDist_le_max`), achievability (`exists_mem_MiD_of_three_le`), odd-order `4n` classification (`natCard_MiD_of_odd`), addition equivalence, downward distance interpolation (`exists_LS_of_le_max`), `IsValidDiffRow` criterion |
| `HamiltonianWalks.lean` | Bijections between distance-`k` Latin rows / circulants and Hamiltonian walks / cycles on `distGraph` (`rowToWalkEquiv`, `normalRowToWalkEquiv`, `cyclicRowToCycleEquiv`, `circulant_innerDist_ge_iff`, `backCirculant_innerDist_ge_iff`) |
| `GraphAndMatrices.lean` | `H`/`V` compatibility reconstruction, `even_mul_dvd_natCard_LS`, circulant difference-matrix shift laws (`horizDiff_circulant`, `vertDiff_circulant`, `isCirculant_iff_horizDiff_vertDiff`), and row-product criteria (`isRowProduct_iff_vertDiff_col_eq`, `isCirculant_isRowProduct_iff`, `isBackCirculant_isRowProduct_iff`) |
| `ExtDiffRows.lean` | `fromExtDiffRow`, zero modular sum (`sum_extDiffRow_modEq_zero`), `rowInnerDist_eq_half_sub_max`, repaired cyclicity criterion (`isCyclicRow_iff_extDiffTail_le`), negation/reversal/rotation symmetries |
| `Patterns.lean` | Interval-sum validity criterion and disallowed contiguous patterns (`Lemma 3.2`, `extDiff_no_mixed_zero_block`) |
| `Cycles.lean` | `Row C`, constant `±1` rows for `4 ∣ n`, and classification of cyclic maximum-inner-distance rows (`isCyclic_extDiff_iff`, `natCard_normalCyclicMiDRow`) |
| `CycleCounts.lean` | Normal and total circulant/back-circulant counts (`Corollary 3.4`) and row-product intersections (`Corollary 3.5`) |
| `PathDefs.lean` | Canonical `type1Pos`, `IsType1ExtDiff`, `type2Pos`, `IsType2ExtDiff`, and `evenMiDPathCount` definitions |
| `Paths.lean` | Forward validity of `rowA`, Type 1, and Type 2 extended difference rows and cyclic boundary identifications |
| `PathHelpers.lean` | Tail-partition and zero-gap helpers for the path classification converse |
| `PathType1.lean` | Converse classification for Type 1 rows (`0` and `±1` without mixed interior signs) |
| `PathType2Bounds.lean` | Converse classification for Type 2 rows (interior `-1` and `1` bounds) |
| `PathClassification.lean` | Complete classification of even-order `MiD` extended difference rows (`isExtDiffRowMiD_classification`) |
| `PathCounts.lean` | Enumeration `evenMiDPathCount_of_even` (`P(n)` = `n^2/4 + 2` or `n^2/4 + 1`) and Hamiltonian walk bijections |
| `NeighborBasic.lean` | Algebraic `AreNeighbors` criterion, adjacent partial-sum bounds (`adj_sum_abs_le_two`), and `flipRows`/`flipCols`/`distConjugate` symmetries |
| `Neighbors.lean` | Neighbor exclusion (`Lemma 3.9`, `neighbors_abs_sub_le_one`) and determined vertical profiles / distinctness (`Lemma 3.10`, `unequal_neighbors_vertExt`, `unequal_neighbors_ne_prev_next`) |
| `NeighborClassification.lean` | Type 1/Row A/Row C/Type 2 neighbor classifications (`Lemmas 3.11, 3.13`) and determination (`Theorem 3.14`) |
| `RowProductCounts.lean` | Disjointness of circulants and back-circulants (`n ≥ 3`), row-product count `n * P(n)^2`, `n = 4` boundary check, and `InnerDistMonotone` |
| `Type1Squares.lean` | Row-product rigidity for Row A (`Lemma 3.15`) and all Type 1 extended difference rows (`Theorem 3.12`) |
| `Type2Squares.lean` | Row C propagation, non-cyclic Type 2 rigidity (`Theorem 3.16`), and even-order square classification (`mem_MiD_even_classification`) |
| `MainResult.lean` | Main enumeration theorem for even orders `n ≥ 6` (`natCard_MiD_of_even`), combined formula for `n ≥ 5` (`natCard_MiD`), and concrete checks (`n = 5, 6, 8`) |

## Main Results

- **Maximum Inner Distance (`BasicTools.lean`)**: `innerDist_le_max`, `exists_mem_MiD_of_three_le`
- **Odd-Order Enumeration (`BasicTools.lean`)**: `mem_MiD_odd_iff`, `natCard_MiD_of_odd` (`4n` for odd `n ≥ 3`)
- **Interpolation & Symmetries (`BasicTools.lean`, `GraphAndMatrices.lean`)**: `exists_LS_of_le_max`, `exists_isotopic_LS_of_le`, `even_mul_dvd_natCard_LS`
- **Path Classification & Count (`PathClassification.lean`, `PathCounts.lean`)**: `isExtDiffRowMiD_classification`, `evenMiDPathCount_of_even`
- **Even-Order Classification (`Type2Squares.lean`)**: `mem_MiD_even_classification` (for even `n ≥ 6`, every `L ∈ MiD(n)` is circulant, back-circulant, or a row product)
- **Main Enumeration (`MainResult.lean`)**: `natCard_MiD_of_even` and `natCard_MiD` (`|MiD(n)| = 4n` for odd `n ≥ 5`; `n(P(n)^2 + 2n)` for even `n ≥ 6`, verified at `n = 5, 6, 8` giving `20`, `672`, and `2720`)
