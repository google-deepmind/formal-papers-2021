# Classification of OBDD Size for Monotone 2-CNFs

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.IPEC.2021.25`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Igor Razgon, *Classification of OBDD Size for Monotone 2-CNFs*
(LIPIcs IPEC 2021, DOI `10.4230/LIPIcs.IPEC.2021.25`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Classification of OBDD Size for Monotone 2-CNFs*
- **Author(s)**: Igor Razgon
- **Copyright**: Copyright © Igor Razgon (retained under CC BY 4.0).
- **Source**: `lipics-ipec-2021-25`; DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25; LIPIcs IPEC 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

All declarations live in `namespace Papers.lipics_ipec_2021_25` and are re-exported by
`Papers/lipics-ipec-2021-25.lean`.

### Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/lipics-ipec-2021-25/OBDD.lean` | Ordered Binary Decision Diagrams (`OBDD`) built over `Cslib.BranchingPrograms.BranchingProgram`, Wegener's residual-subfunction size characterization (Definition 2 and Proposition 3), and the essential-variable lower bound. |
| `Papers/lipics-ipec-2021-25/Width.lean` | Monotone 2-CNFs `φ(G)` (linked to `Cslib.Logic.PL.CNF`), independent-set traces `TRACES_G(U)` (Definition 4), the bijection `|BF_φ(U)| = |TRACES_G(U)|` (Lemma 6), induced `(U, V \ U)`-matchings (Definition 7), upper and cut subgraphs (Definitions 8 and 23), and the width parameters `lsimw(G) ≤ lu(G) ≤ lmimw(G)` (Definitions 9 and 23). |
| `Papers/lipics-ipec-2021-25/Bounds.lean` | Individual-trace reduction (Claims 12–13), the trace upper bound `|TRACES_G(U)| ≤ |V|^(r + 1)` (Theorem 11), and the quasipolynomial OBDD bounds `2^lu(G) ≤ obddSize (φ(G)) ≤ |V|^(4 * lu(G))` (Theorem 14). |
| `Papers/lipics-ipec-2021-25/RectGrid.lean` | Rectangular grids `G_{p, q}`, `lu`-width bounds `r ≤ lu(G_{p, 2r}) ≤ 2r + 1`, OBDD upper bounds `O(n · 2^{O(r)})` and `2^{6 · lu(G_{2r, 2r})}` on square grids, and the fixed-`r` lower-bound obstruction `not_exists_const_obddSize_bound_rectGridGraph`. |
| `Papers/lipics-ipec-2021-25/Tightness.lean` | `p, q, r`-grids of skewed graphs (Definitions 15–18), horizontal-subgraph trace lower bounds (Lemma 19), the `n^(r/2)` OBDD lower bound (Lemma 20), `r ≤ lu(G) ≤ r + 2` (Lemma 21), and tightness of both bounds (Theorem 22). |
| `Papers/lipics-ipec-2021-25/Separations.lean` | Separation of `lu(G)` from `lmimw(G)` via `H_r` (Theorem 24) and from `lsimw(G)` via `X_r` (Definition 25, Lemmas 26–27, Claims 28–29, Theorem 30). |
| `Papers/lipics-ipec-2021-25.lean` | Umbrella export and concrete non-vacuity witness on `C_4` (Examples 1 & 5). |

### Main Source-to-Lean Correspondence

| Paper item | Lean declaration(s) |
| :--- | :--- |
| Definition 2 (OBDD) | `OBDD`, `obddSize` |
| Proposition 3 (Wegener Theorem 3.1.4) | `obddSize_ge_of_forall_perm`, `obddSize_le_of_exists_perm` |
| Definition 4 (`ISET`, `TRACES`) | `isets`, `trace`, `traces` |
| Lemma 6 (`|BF(U)| = |TRACES(U)|`) | `card_satResiduals_eq_card_traces` |
| Definition 7 (induced `(U, V)`-matching, enabling) | `IsCutInducedMatching`, `matchingLeftEnds`, `EnablesInducedMatching` |
| Definition 8 (upper subgraph `G^U`) | `upperSubgraph` |
| Definition 9 (`lu(G)`) | `luMimWidth` |
| Section 3 parameter ordering (`lsimw ≤ lu ≤ lmimw`) | `lsimWidth_le_luMimWidth`, `luMimWidth_le_lmimWidth` |
| Claim 12 & Claim 13 | `exists_ssubset_enables_of_not_enables`, `exists_subset_enables_eq_trace` |
| Theorem 11 (`|TRACES(U)| ≤ n^(r + 1)`) | `card_traces_le_pow` |
| Theorem 14 (`2^lu(G) ≤ obdd(φ) ≤ n^O(lu(G))`) | `two_pow_luMimWidth_le_obddSize`, `obddSize_le_card_pow_four_mul_luMimWidth`, `obddSize_bounds_of_luMimWidth` |
| Definitions 15–18 (`SKEW`, `p, q, r`-grid, horizontal subgraph) | `SkewedGridV`, `skewedGridGraph`, `horizTopSet`, `horizBotSet`, `horizSubgraph` |
| Lemma 19 (`|TRACES_H(U)|, |TRACES_H(V)| ≥ (q + 1)^r`) | `card_traces_horiz_top`, `card_traces_horiz_bot` |
| Lemma 20 (`obdd(φ(G)) ≥ q^r ≥ n^(r / 2)`) | `skewedGrid_obddSize_ge_pow`, `skewedGrid_obddSize_sq_ge_card_pow` |
| Lemma 21 (`r ≤ lu(G) ≤ r + 2`) | `skewedGrid_luMimWidth_bounds` |
| Theorem 22 (tightness of upper and lower bounds) | `theorem22_best_possible_fixed_r`, `theorem22_best_possible_classes` |
| Definition 23 (`lmimw`, `lsimw`) | `cutSubgraph`, `lmimWidth`, `lsimWidth` |
| Theorem 24 (`H_r` separating `lu` from `lmimw`) | `cliquePathGrid`, `luMimWidth_cliquePathGrid_eq_one`, `obddSize_cliquePathGrid_le`, `lmimWidth_cliquePathGrid_ge` |
| Definition 25 (`X_r`) | `LayeredV`, `layeredGraph` |
| Lemma 26 (`lsimw(X_r) ≤ 3`) | `lsimWidth_layeredGraph_le_three` |
| Claims 28–29 & Lemma 27 (`lu(X_r) ≥ r`) | `claim28_odd_layers_cut`, `claim29_even_to_odd_interlayer`, `luMimWidth_layeredGraph_ge` |
| Theorem 30 (no `n^f(lsimw(G))` OBDD upper bound) | `no_poly_obdd_bound_in_lsimWidth` |

## Formalization Notes

1. **Exact `lu`-width of `H_r` in Theorem 24**: The statement of Theorem 24 in
   `paper.md` writes `lu(H_r) = 2`, while its proof shows that
   no three crossing edges in the row-by-row prefix upper subgraph `H_r^{V'}` can form an
   induced matching (yielding `lu(H_r) ≤ 2`). In fact, for every `r ≥ 2`, two crossing edges
   with inner endpoints in rows `q - 1` and `q` also create a cross-edge inside the clique `V_q`
   (whose inner endpoint lies in `V'`), so the exact value is `lu(H_r) = 1`. We formalize this
   exact equality (`Papers.lipics_ipec_2021_25.luMimWidth_cliquePathGrid_eq_one`), record the
   witness `lu(H_r) ≠ 2` (`Papers.lipics_ipec_2021_25.luMimWidth_cliquePathGrid_ne_two`), and
   derive the stated polynomial OBDD bound `obddSize (φ(H_r)) ≤ (r^2)^4`
   (`Papers.lipics_ipec_2021_25.obddSize_cliquePathGrid_le`) and lower bound
   `lmimw(H_r) ≥ (r - 1) / 2` (`Papers.lipics_ipec_2021_25.lmimWidth_cliquePathGrid_ge`).
2. **Factor of `n` in the fixed-`r` statement of Theorem 22**: The statement of Theorem 22
   reads that for every fixed `r ≥ 1` there is an infinite class `G_1` of graphs (taken in the
   proof to be `p × r` grids for sufficiently large `p`) of `lu`-width `Θ(r)` with
   `obdd(φ(G_1)) ≤ 2^(O(r))`. For a fixed `r` and unbounded `p`, every vertex of the `p × (2r)`
   grid is non-isolated and therefore an essential variable of `φ(G_{p, 2r})`, so
   `obddSize (φ(G_{p, 2r})) ≥ 2 * p * r` grows linearly with `n = |V(G)|` and cannot be bounded
   by a constant depending only on `r` (`Papers.lipics_ipec_2021_25.card_le_obddSize_of_no_isolated`
   and `Papers.lipics_ipec_2021_25.not_exists_const_obddSize_bound_rectGridGraph`). We
   formalize both sharp forms:
   - For every fixed `r ≥ 1`, the infinite family of `p × (2r)` grids has `lu`-width in
     `[r, 2r + 1]` and OBDD size at most `n * 2^(2r + 1) + 2` (`O(n * 2^(O(r)))`, matching
     Proposition 3, part 2) (`Papers.lipics_ipec_2021_25.theorem22_best_possible_fixed_r`).
   - Across growing `r ≥ 1` (the Introduction statement), the infinite family of square grids
     `G_{2r, 2r}` has `lu`-width in `[r, 2r + 1]` and satisfies the literal bound
     `obddSize (φ(G_{2r, 2r})) ≤ 2^(6 * lu(G_{2r, 2r}))`
     (`Papers.lipics_ipec_2021_25.squareGrid_luMimWidth_and_obddSize`,
     `Papers.lipics_ipec_2021_25.theorem22_best_possible_classes`).
