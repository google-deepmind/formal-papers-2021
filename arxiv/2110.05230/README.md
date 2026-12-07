# Packing List-Colourings (`arXiv:2110.05230v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie, Wouter Cames van Batenburg, Ewan Davies, and Ross J. Kang,
*Packing list-colourings* (`arXiv:2110.05230v2`, Random Structures & Algorithms, 2023,
DOI: https://doi.org/10.1002/rsa.21181).

All compiled definitions, lemmas, propositions, claims, theorems, and corollaries of the paper are
formalized inside `namespace Papers.arxiv_2110_05230` on canonical `SimpleGraph`, `DPCover`,
`Matrix.permanent`, and measure-theoretic probability carriers, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Three local boundary hypotheses omitted in the
literal source statements (non-edgeless graphs `1 ≤ δ⋆(G)` in Theorems 3 and 9, `2 ≤ b` in
Corollary 34, and the upper bound `ε < 1` in Theorem 35 and Lemma 36) are handled in their sharp
repaired forms (with formal counterexample theorems for the unguarded statements of Theorems 3 and
9, Theorem 35, and Lemma 36), with all downstream theorems holding without modification; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Packing list‐colorings*
- **Author(s)**: Stijn Cambie, Wouter Cames van Batenburg, Ewan Davies, Ross J. Kang
- **Copyright**: Copyright © 2023 Stijn Cambie, Wouter Cames van Batenburg, Ewan Davies, Ross J. Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05230 (`arXiv:2110.05230v2`); DOI: https://doi.org/10.1002/rsa.21181; Random Structures & Algorithms
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2110_05230.lean` — Top-level export module (`Papers.arxiv_2110_05230`).
- `Papers/arxiv_2110_05230/Defs.lean` — Core definitions (`IsProperListPacking`,
  `HasProperListPacking`, `IsListPackable`, `listPackingNumber`, `IsProperDPPacking`,
  `HasProperDPPacking`, `IsDPPackable`, `dpPackingNumber`), basic comparisons and isomorphism
  invariance, Frobenius–König criterion (Lemma 17), and negative correlation for mutually
  exclusive `{0,1}`-valued random variables (Lemma 19).
- `Papers/arxiv_2110_05230/Order.lean` — Section 2: `lem_Kn` (Lemma 21), `clm_KnMinus_part1`
  (Claim 22), `clm_KnMinus_part3` (Claim 23), `thm_n_le` and `thm_n_eq_iff` (Theorem 2), and
  the `C_4` separation (`listPackingNumber_cycleGraph_four`,
  `listChromaticNumber_lt_listPackingNumber_cycleGraph_four`,
  `ratio_lower_bound_of_cycleGraph_four`).
- `Papers/arxiv_2110_05230/Degeneracy.lean` — Section 3: `isDPPackable_two_mul_of_isDegenerate`,
  repaired `thm_degeneracycorr` (Theorem 9) and `thm_degeneracy` (Theorem 3),
  `counterexample_degeneracy_edgeless`, `prop_degeneracyDP` (Proposition 24), and
  `thm_degeneracyexample` (Theorem 25).
- `Papers/arxiv_2110_05230/MaxDegree.lean` — Section 4:
  `isDPPackable_one_add_maxDegree_add_dpChromaticNumber`, `thm_maxdegreecorr` (Theorem 10),
  `isListPackable_one_add_maxDegree_add_listChromaticNumber`, and `thm_maxdegree` (Theorem 4).
- `Papers/arxiv_2110_05230/RandomMatrix.lean` — Section 5: `lem_comp_estimate_quantitative`,
  `lem_comp_estimate` (Lemma 28), `thr_Permenant_BernoulliDistributedMatrix` and
  `thr_Permenant_BernoulliDistributedMatrix_const` (Theorem 27), and
  `thm_EverettSteijn` / `thm_EverettSteijn_upper` (Theorem 26).
- `Papers/arxiv_2110_05230/FractionalAndHall.lean` — Section 6: `th_bipartiteLogN`
  (Theorem 29), `thm_fractional`, `thm_fractional_linear`, `thm_fractional_bounded`,
  `thm_fractional_bounded_linear`, `thm_fractional_fixed_rat`, `thm_fractional_fixed_rat_linear`
  (Theorem 5, Theorem 30), and `thm_hallratio` (Theorem 6, Corollary 31).
- `Papers/arxiv_2110_05230/PermSumFibers.lean` — Section 7 permutation-sum probability model:
  `permMatrix`, `sumPermMatrix`, `uniformPermTupleMeasure`, `clm_relationProbabilities` /
  `clm_relationProbabilities_sharp` (Claim 40), `clm_probQiconditionally` (Claim 38), and
  `clm_probTiconditionally` (Claim 39).
- `Papers/arxiv_2110_05230/PermSumSubmatrix.lean` — Section 7 submatrix and zero-transversal
  bounds: `lem_low_probability_nonzero_submatrix` (Lemma 37), repaired
  `cor_low_probability_zerotransversal` and `cor_low_probability_zerotransversal_sharp`
  (Lemma 36), and `counterexample_cor_low_probability_zerotransversal`.
- `Papers/arxiv_2110_05230/BipartiteGreedy.lean` — Section 7 greedy bipartite packing bound
  `lem_bipgreedylist` (Lemma 33) and complete bipartite separation `cor_bipartite`
  (Corollary 34).
- `Papers/arxiv_2110_05230/Bipartite.lean` — Section 7 Lovász Local Lemma bipartite packing:
  repaired `isDPPackable_bipartite_of_lll`, `lem_bipartite`, and `lem_bipartite_list`
  (Theorem 35), `counterexample_lem_bipartite`, `thm_bipartitecorr` (Theorem 11), and
  `thm_bipartite` (Theorem 7).
- `Papers/arxiv_2110_05230/MainResults.lean` — Triangle-free Ramsey-type list-packing corollary
  `cor_triangleFree_ramsey` (Corollary 32, built on the reusable triangle-free fractional
  chromatic bound in `PaperLib.Combinatorics.FractionalColoring.TriangleFree`), planar
  packing bound `planar_packing_le_ten` (`IsTopologicallyPlanar` via Euler's formula) and
  `planar_fiveDegenerate_packing_le_ten`, and non-vacuity witnesses
  `cycleGraph_five_satisfies_cor_triangleFree_ramsey` and
  `completeGraph_fin4_satisfies_planar_packing_le_ten`.

### Reusable `PaperLib` Module Added

- `PaperLib/Combinatorics/FractionalColoring/TriangleFree.lean` — Elementary Shearer-type
  independence bound (`α(G) ≥ (n / 5) log(d + 10) / (d + 10)`), Ajtai–Komlós–Szemerédi-type
  asymptotic independence and greedy chromatic bounds (`χ_f(G) ≤ χ(G) ≤ 200 √(n / log n)`),
  neighborhood fractional coloring bound (`χ_f(G) ≤ n / δ(G)`), combined triangle-free bound
  `SimpleGraph.CliqueFree.fractionalChromaticNumber_le_min_sqrt_div_log_div_minDegree`, and
  witnesses on `C_4` and `C_5`.

## Result Coverage

| Paper item (`listpack.tex`, `arXiv:2110.05230v2`) | Lean declaration (`Papers.arxiv_2110_05230.*`) |
| --- | --- |
| §1 `C_4` separation (`listpack.tex:154-155`) | `listPackingNumber_cycleGraph_four`, `listChromaticNumber_lt_listPackingNumber_cycleGraph_four`, `ratio_lower_bound_of_cycleGraph_four` |
| Theorem 2 (`listpack.tex:164-166`) | `thm_n_le`, `thm_n_eq_iff` |
| Theorem 3 (`listpack.tex:175-177`) | `thm_degeneracy` (repaired `1 ≤ δ⋆(G)`), `counterexample_degeneracy_edgeless` |
| Theorem 4 (`listpack.tex:179-181`) | `thm_maxdegree`, `isListPackable_one_add_maxDegree_add_listChromaticNumber` |
| Planar / `5`-degenerate remark (`listpack.tex:184, 322`) | `planar_packing_le_ten`, `planar_fiveDegenerate_packing_le_ten`, `completeGraph_fin4_satisfies_planar_packing_le_ten` |
| Theorem 5 (`listpack.tex:188-191`) | `thm_fractional`, `thm_fractional_linear`, `thm_fractional_bounded`, `thm_fractional_bounded_linear` |
| Theorem 6 (`listpack.tex:193-195`) | `thm_hallratio` |
| Theorem 7 (`listpack.tex:206-208`) | `thm_bipartite` |
| Theorem 9 (`listpack.tex:313-315`) | `thm_degeneracycorr` (repaired `1 ≤ δ⋆(G)`), `counterexample_degeneracy_edgeless` |
| Theorem 10 (`listpack.tex:317-319`) | `thm_maxdegreecorr`, `isDPPackable_one_add_maxDegree_add_dpChromaticNumber` |
| Theorem 11 (`listpack.tex:328-330`) | `thm_bipartitecorr` |
| Lemma 17 (`listpack.tex:474-476`) | `not_hasOneTransversal_iff_exists_zero_submatrix` |
| Lemma 19 (`listpack.tex:507-509`) | `isNegativelyCorrelatedBool_of_pairwise_disjoint` |
| Lemma 21 (`listpack.tex:553-555`) | `lem_Kn` |
| Claim 22 (`listpack.tex:612-614`) | `clm_KnMinus_part1` |
| Claim 23 (`listpack.tex:630-632`) | `clm_KnMinus_part3` |
| Proposition 24 (`listpack.tex:704-706`) | `prop_degeneracyDP` |
| Theorem 25 (`listpack.tex:716-718`) | `thm_degeneracyexample` |
| Theorem 26 (Section 5) | `thm_EverettSteijn`, `thm_EverettSteijn_upper` |
| Theorem 27 (Section 5) | `thr_Permenant_BernoulliDistributedMatrix`, `thr_Permenant_BernoulliDistributedMatrix_const` |
| Lemma 28 (Section 5) | `lem_comp_estimate`, `lem_comp_estimate_quantitative` |
| Theorem 29 (Section 6) | `th_bipartiteLogN` |
| Theorem 30 (Section 6) | `thm_fractional_fixed_rat`, `thm_fractional_fixed_rat_linear`, `thm_fractional`, `thm_fractional_bounded` |
| Corollary 31 (Section 6) | `thm_hallratio` |
| Corollary 32 (Section 6) | `cor_triangleFree_ramsey` |
| Lemma 33 (Section 7) | `lem_bipgreedylist` |
| Corollary 34 (Section 7) | `cor_bipartite` (with guard `2 ≤ b`) |
| Theorem 35 (`listpack.tex:1060-1067`) | `lem_bipartite`, `lem_bipartite_list`, `isDPPackable_bipartite_of_lll` (repaired `0 < ε < 1`), `counterexample_lem_bipartite` |
| Lemma 36 (`listpack.tex:1075-1078`) | `cor_low_probability_zerotransversal`, `cor_low_probability_zerotransversal_sharp` (repaired `0 < ε < 1`), `counterexample_cor_low_probability_zerotransversal` |
| Lemma 37 (Section 7) | `lem_low_probability_nonzero_submatrix` |
| Claim 38 (Section 7) | `clm_probQiconditionally` |
| Claim 39 (Section 7) | `clm_probTiconditionally` |
| Claim 40 (Section 7) | `clm_relationProbabilities`, `clm_relationProbabilities_sharp` |

## Formalization Notes

During formalization of `arXiv:2110.05230v2`, three minor boundary-condition discrepancies were
identified in the literal compiled statements, each resolved cleanly in its sharp repaired form
with all downstream results unaffected:

1. **Edgeless graphs in Theorem 3 (`listpack.tex:175-177`) and Theorem 9
   (`listpack.tex:313-315`, `arXiv:2110.05230v2`)**:
   A nonempty edgeless graph (for example `⊥ : SimpleGraph (Fin 1)`) has degeneracy
   `δ⋆(G) = 0`, whereas `k`-list-assignments and `k`-fold correspondence-covers are defined for
   positive integers `k ≥ 1`, giving `χ_ℓ⋆(G) = χ_c⋆(G) = 1 > 0 = 2 δ⋆(G)`.
   - Counterexample: `Papers.arxiv_2110_05230.counterexample_degeneracy_edgeless`
     (`Papers/arxiv_2110_05230/Degeneracy.lean`).
   - Sharp repair: require `1 ≤ G.degeneracy` (equivalently, `G` has at least one edge), proved in
     `Papers.arxiv_2110_05230.thm_degeneracycorr` and
     `Papers.arxiv_2110_05230.thm_degeneracy` (with `isDPPackable_two_mul_of_isDegenerate`
     holding for all `d`-degenerate graphs, including `d = 0` at `k = 0`). All downstream
     consequences (including `planar_fiveDegenerate_packing_le_ten`) hold unchanged.

2. **Boundary guard `2 ≤ b` in Corollary 34 (Section 7, `arXiv:2110.05230v2`)**:
   At `b = 0`, the complete bipartite graph `K_{a,0}` is edgeless, so `χ_c⋆(K_{a,0}) = 1 ≠ 0 = 2b`
   (as in Theorems 3 and 9 above). Furthermore, the proof of Corollary 34 applies Proposition 24
   (`Papers.arxiv_2110_05230.prop_degeneracyDP`), which requires `2 ≤ b` (while the `b = 1` case
   holds separately).
   - Formalized statement: `Papers.arxiv_2110_05230.cor_bipartite`
     (`Papers/arxiv_2110_05230/BipartiteGreedy.lean`) includes the explicit hypothesis `2 ≤ b`.

3. **Upper bound `ε < 1` in Theorem 35 (`listpack.tex:1060-1067`) and Lemma 36
   (`listpack.tex:1075-1078`, `arXiv:2110.05230v2`)**:
   The proof of Lemma 36 uses the exponent comparison `(ε / 2) / (1 + ε / 2) > ε / 3`, which holds
   precisely for `0 < ε < 1`. Without an upper bound on `ε`, the literal statements fail for large
   `ε`:
   - For Lemma 36 at `ε = 4`, the event that the first `k` random permutations cover all `k`
     columns of row `0` has probability `k^(-k)` and precludes any `0`-transversal, while
     `k^(-k) ≥ 3 k^2 exp(-n^(4/3))` for all sufficiently large `n`. Formalized in
     `Papers.arxiv_2110_05230.counterexample_cor_low_probability_zerotransversal`
     (`Papers/arxiv_2110_05230/PermSumSubmatrix.lean`).
   - For Theorem 35 at `ε = 10`, choosing `ΔB = max (ΔA^ΔA) ((2 ΔA - 1)!^(ΔA - 1))` makes
     `K_{ΔB, ΔA}` satisfy the Local Lemma inequality
     `3 e ΔA (ΔB - 1) k^2 exp(-ΔA^(10/3)) < 1` for arbitrarily large `ΔA`, while
     `χ_c⋆(K_{ΔB, ΔA}) = 2 ΔA > ⌈11 ΔA / log ΔA⌉`. Formalized in
     `Papers.arxiv_2110_05230.counterexample_lem_bipartite`
     (`Papers/arxiv_2110_05230/Bipartite.lean`).
   - Sharp repair: add `ε < 1`, proved in
     `Papers.arxiv_2110_05230.cor_low_probability_zerotransversal`,
     `Papers.arxiv_2110_05230.cor_low_probability_zerotransversal_sharp`,
     `Papers.arxiv_2110_05230.isDPPackable_bipartite_of_lll`,
     `Papers.arxiv_2110_05230.lem_bipartite`, and
     `Papers.arxiv_2110_05230.lem_bipartite_list`. The downstream asymptotic Theorems 11
     (`Papers.arxiv_2110_05230.thm_bipartitecorr`) and 7
     (`Papers.arxiv_2110_05230.thm_bipartite`) hold unchanged for every `ε > 0` by passing
     `ε' = min (ε / 2) (1 / 2) ∈ (0, 1)`.
