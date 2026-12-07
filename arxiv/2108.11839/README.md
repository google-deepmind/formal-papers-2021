# Formalization of *On dispersability of some products of cycles* (`arXiv:2108.11839v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel S. Joslin, Paul C. Kainen, and Shannon Overbay, *On dispersability of some products of cycles*, [`arXiv:2108.11839v1`](https://arxiv.org/abs/2108.11839) (*Missouri J. of Math. Sci.* **33**(1), 2021, 1–8), compiled from `MJMS-mbt-prod-odd-cycles_final.tex`.

## Source & Attribution

- **Title**: *On dispersability of some products of cycles*
- **Author(s)**: Samuel S. Joslin, Paul C. Kainen, Shannon Overbay
- **Copyright**: Copyright © 2021 Samuel S. Joslin, Paul C. Kainen, Shannon Overbay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11839 (`arXiv:2108.11839v1`); *Missouri J. of Math. Sci.* **33**(1), 2021, 1–8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations across `Papers.arxiv_2108_11839` and its supporting `PaperLib` modules are proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero megatheorems.

- **Statement discrepancies & repairs**: Both the prose Cartesian-product remark (`MJMS-mbt-prod-odd-cycles_final.tex:234–235`) and **Corollary 3.4** (`MJMS-mbt-prod-odd-cycles_final.tex:230–232`) omit regularity (and nonemptiness) of the bipartite dispersable factor `H` (and the triple product omits explicit parenthesization). The unregularized literal statements are formally refuted in [`Counterexamples.lean`](Papers/arxiv_2108_11839/Counterexamples.lean) (`not_prose_nearly_dispersable_boxProd` via $C_3 \square P_3$ and `not_corollary_3_4` / `not_corollary_3_4_right` via $(C_3 \square C_3) \square K_{1,4}$), while [`Corollaries.lean`](Papers/arxiv_2108_11839/Corollaries.lean) proves both the unconditional upper bound `mbt ≤ Δ + 1` (`corollary_3_4_upper_bound`, `corollary_3_4_upper_bound_right`) and the sharp repaired **Corollary 3.4** assuming `[Nonempty W]` and `H.IsRegularOfDegree d` (`corollary_3_4`, `corollary_3_4_right`, plus non-vacuity witness `corollary_3_4_witness`). See [Formalization Notes](#formalization-notes).
- **Open conjecture & conditional remark**: The Introduction's conjecture (`MJMS-mbt-prod-odd-cycles_final.tex:104`) that $C_m \square C_n$ is nearly dispersable for *all* odd $m, n \ge 3$ remains open and is not asserted; Section 4's remark on $C_7 \square C_n$ (`MJMS-mbt-prod-odd-cycles_final.tex:240–241`) is formalized faithfully as the conditional theorem `remark_cycleGraph_seven_of_isExtensibleMBE` assuming an extensible 5-page embedding of $C_7 \square C_7$.

## Architecture & Module Map

### General Combinatorics Foundations (`PaperLib/`)

- [`PaperLib.Combinatorics.SimpleGraph.MatchingBookEmbedding`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MatchingBookEmbedding.lean): chord crossing (`IsChordCrossing`), noncrossing edge colorings (`IsNoncrossingEdgeColoring`), matching book embeddings (`IsMatchingBookEmbedding`), matching book thickness (`matchingBookThickness`), `IsDispersable`, `IsNearlyDispersable`, Overbay's bipartiteness lemma (`IsRegularOfDegree.isBipartite_of_isDispersable`, `IsRegularOfDegree.maxDegree_add_one_le_matchingBookThickness`), and cycle-graph evaluations (`isDispersable_cycleGraph_of_even`, `isNearlyDispersable_cycleGraph_of_odd`).
- [`PaperLib.Combinatorics.SimpleGraph.MatchingBookProduct`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MatchingBookProduct.lean): Cartesian box-product degree, regularity, bipartiteness inheritance, the Bernhart–Kainen–Overbay bipartite product bound (`matchingBookThickness_boxProd_le_of_isBipartite`), product dispersability (`IsDispersable.isDispersable_boxProd`), regularized near-dispersability product (`IsRegularOfDegree.isNearlyDispersable_boxProd_of_isBipartite`), and Kainen's even–odd cycle product theorems (`isDispersable_cycleGraph_boxProd_of_even`, `isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even`).

### Paper Modules (`Papers.arxiv_2108_11839`)

- [`Papers/arxiv_2108_11839.lean`](Papers/arxiv_2108_11839/): root import module exporting all paper declarations.
- [`BaseEmbeddings.lean`](Papers/arxiv_2108_11839/BaseEmbeddings.lean): coordinate bijections, $4$-regularity and non-bipartiteness of odd-cycle box products, Overbay's lower bound `five_le_matchingBookThickness_cycleGraph_boxProd`, explicit `5`-page embeddings for $C_3 \square C_3$ (`lemma_1`, Figure 1) and $C_5 \square C_5$ (`lemma_2`, Figure 2), and the Figure 3 non-seed witness (`fig3Order`, `fig3Coloring` on $C_5 \square P_3$).
- [`ExtensibleLayout.lean`](Papers/arxiv_2108_11839/ExtensibleLayout.lean): `IsEnBlocLayout`, `IsExtensibleSeed`, `IsExtensibleMBE`, block-interval locality lemmas, and the hidden parity separation theorem (`hidden_parity_separation`, `IsExtensibleSeed.exists_separated_colors`).
- [`ReplicationConstruction.lean`](Papers/arxiv_2108_11839/ReplicationConstruction.lean): seed-replication block maps (`extendBeforeIdx`, `extendAfterIdx`, `extendCopyIdx`, `extendProjBlock`, `extendIsReversed`), spine ordering `extendedOrder`, and edge coloring `extendedColoring` with its properness proof (`isProperEdgeColoring_extendedColoring`).
- [`ReplicationNoncrossing.lean`](Papers/arxiv_2108_11839/ReplicationNoncrossing.lean): proof that `extendedColoring` is noncrossing along `extendedOrder` (`isNoncrossing_extendedColoring`) and surjective (`extended_surjective`).
- [`ExtensibleTheorem.lean`](Papers/arxiv_2108_11839/ExtensibleTheorem.lean): **Theorem 1** (`theorem_1`, `ExtendsEmbedding`, `extends_isExtensibleMBE_iter`), `isNearlyDispersable_of_isExtensibleMBE`, extensibility of Lemmas 1–2 (`lemma1_isExtensibleMBE`, `lemma2_isExtensibleMBE`), and explicit Figure 4 verification (`figure4_C3_boxProd_C5`).
- [`Corollaries.lean`](Papers/arxiv_2108_11839/Corollaries.lean): seed classifications (`lemma1_all_blocks_isExtensibleSeed`, `lemma2_other_blocks_isExtensibleSeed`, `lemma2_block2_not_isExtensibleSeed`), **Corollary 3.2** (`corollary_3_2`), **Corollary 3.3** (`corollary_3_3`), main Abstract/Introduction theorems (`isNearlyDispersable_cycleGraph_boxProd_of_min_le_five`, `matchingBookThickness_cycleGraph_boxProd_eq_five`, `matchingBookThickness_cycleGraph_three_or_five_boxProd`), unconditional and sharp regular **Corollary 3.4** (`corollary_3_4_upper_bound`, `corollary_3_4_upper_bound_right`, `corollary_3_4`, `corollary_3_4_right`, `corollary_3_4_matchingBookThickness`, `corollary_3_4_matchingBookThickness_right`, `corollary_3_4_witness`), verified bipartite finite-product claims (`prose_bipartite_boxProd_bound`, `prose_bipartite_dispersable_boxProd`), and the Section 4 `C_7 □ C_7` remark (`remark_cycleGraph_seven_of_isExtensibleMBE`, `remark_cycleGraph_seven_matchingBookThickness`).
- [`Counterexamples.lean`](Papers/arxiv_2108_11839/Counterexamples.lean): explicit `4`-page MBE of $C_3 \square P_3$ and `8`-page MBE of $(C_3 \square C_3) \square K_{1,4}$ yielding formal refutations `not_prose_nearly_dispersable_boxProd`, `not_corollary_3_4`, and `not_corollary_3_4_right`.

## Source Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Abstract & Intro Main Theorem | `MJMS-mbt-prod-odd-cycles_final.tex:62, 104` | `matchingBookThickness_cycleGraph_boxProd_eq_five`, `matchingBookThickness_cycleGraph_three_or_five_boxProd`, `isNearlyDispersable_cycleGraph_boxProd_of_min_le_five` |
| Overbay's Regular Dispersable Lemma | `MJMS-mbt-prod-odd-cycles_final.tex:97` | `SimpleGraph.IsRegularOfDegree.isBipartite_of_isDispersable` |
| Cycle & Even/Odd Product Background | `MJMS-mbt-prod-odd-cycles_final.tex:72, 104` | `isDispersable_cycleGraph_of_even`, `isNearlyDispersable_cycleGraph_of_odd`, `isDispersable_cycleGraph_boxProd_of_even`, `isNearlyDispersable_cycleGraph_boxProd_of_odd_of_even` |
| Layout, Conflicting, MBE, `mbt` | `MJMS-mbt-prod-odd-cycles_final.tex:117–118` | `SimpleGraph.IsChordCrossing`, `IsNoncrossingEdgeColoring`, `IsMatchingBookEmbedding`, `matchingBookThickness` |
| Lemma 1 (`lm:C3`) & Figure 1 | `MJMS-mbt-prod-odd-cycles_final.tex:123–148` | `lemma1Order`, `lemma1Coloring`, `lemma1_isMatchingBookEmbedding`, `lemma_1`, `matchingBookThickness_cycleGraph_three_boxProd_three` |
| Lemma 2 (`lm:C5`) & Figure 2 | `MJMS-mbt-prod-odd-cycles_final.tex:151–175` | `lemma2Order`, `lemma2Coloring`, `lemma2_isMatchingBookEmbedding`, `lemma_2`, `matchingBookThickness_cycleGraph_five_boxProd_five` |
| En-Bloc Layout, Seed, Extensible MBE | `MJMS-mbt-prod-odd-cycles_final.tex:184–192` | `IsEnBlocLayout`, `IsExtensibleSeed`, `IsExtensibleMBE`, `hidden_parity_separation` |
| Seed Remarks on Figures 1 & 2 | `MJMS-mbt-prod-odd-cycles_final.tex:194–196` | `lemma1_all_blocks_isExtensibleSeed`, `lemma2_other_blocks_isExtensibleSeed`, `lemma2_block2_not_isExtensibleSeed` |
| Figure 3 (`3colored_not_seed`) | `MJMS-mbt-prod-odd-cycles_final.tex:197–203` | `fig3Order`, `fig3Coloring`, `fig3_isMatchingBookEmbedding`, `fig3_block1_satisfies_cond_a`, `fig3_block1_fails_cond_b` |
| Theorem 1 & Figure 4 (`C3C5`) | `MJMS-mbt-prod-odd-cycles_final.tex:205–217` | `theorem_1`, `ExtendsEmbedding`, `extends_isExtensibleMBE_iter`, `figure4_C3_boxProd_C5` |
| Corollary 3.2 (`co:C3`) | `MJMS-mbt-prod-odd-cycles_final.tex:221–224` | `corollary_3_2` |
| Corollary 3.3 | `MJMS-mbt-prod-odd-cycles_final.tex:226–228` | `corollary_3_3` |
| Corollary 3.4 & Product Remark | `MJMS-mbt-prod-odd-cycles_final.tex:230–235` | `not_prose_nearly_dispersable_boxProd`, `not_corollary_3_4`, `not_corollary_3_4_right`, `prose_bipartite_boxProd_bound`, `prose_bipartite_dispersable_boxProd`, `corollary_3_4_upper_bound`, `corollary_3_4_upper_bound_right`, `corollary_3_4`, `corollary_3_4_right`, `corollary_3_4_matchingBookThickness`, `corollary_3_4_matchingBookThickness_right`, `corollary_3_4_witness` |
| Section 4 `C_7 □ C_7` Remark | `MJMS-mbt-prod-odd-cycles_final.tex:240–241` | `remark_cycleGraph_seven_of_isExtensibleMBE`, `remark_cycleGraph_seven_matchingBookThickness` |

## Formalization Notes

This document records verified statement discrepancies identified during formalization of Samuel S. Joslin, Paul C. Kainen, and Shannon Overbay, *On dispersability of some products of cycles*, [`arXiv:2108.11839v1`](https://arxiv.org/abs/2108.11839) (*Missouri J. of Math. Sci.* **33**(1), 2021, 1–8), compiled from `MJMS-mbt-prod-odd-cycles_final.tex`.

### 1. Missing Regularity (and Nonemptiness) Hypotheses in the Finite-Product Remark and Corollary 3.4

### Compiled source statements

- **Prose product remark** (`MJMS-mbt-prod-odd-cycles_final.tex:234–235`): states *"if $H$ is bipartite, then $mbt(G \cp H) \leq mbt(G) + mbt(H)$ for all graphs $G$ ... so the product of bipartite dispersable graphs is dispersable and the product of a bipartite dispersable graph and a nearly dispersable graph is nearly dispersable."*
- **Corollary 3.4** (`MJMS-mbt-prod-odd-cycles_final.tex:230–232`): states *"If $m=3$ or $5$, $n\geq 3$ odd, and $H$ is bipartite and dispersable, then $C_m \cp C_n \cp H$ is nearly dispersable."*

### Statement discrepancy

1. **Non-regular bipartite dispersable factor `H`**: The product upper bound `mbt(G □ H) ≤ mbt(G) + mbt(H)` (and hence `mbt(G □ H) ≤ Δ(G □ H) + 1` whenever `G` is nearly dispersable, `H` is bipartite and dispersable, and both graphs are nonempty) holds without regularity (`SimpleGraph.IsNearlyDispersable.matchingBookThickness_boxProd_le_of_isBipartite`, `corollary_3_4_upper_bound`, `corollary_3_4_upper_bound_right`). However, equality `mbt(G □ H) = Δ(G □ H) + 1` requires `G □ H` not to admit a `Δ(G □ H)`-page embedding. Overbay's bipartiteness obstruction forces `mbt(G □ H) ≥ Δ(G □ H) + 1` when `G □ H` is regular and non-bipartite, which holds when both `G` and `H` are regular (`H.IsRegularOfDegree d`). When `H` is irregular, `G □ H` is irregular and may drop to `mbt(G □ H) = Δ(G □ H)` (dispersable), even though `G` is regular, non-bipartite, and nearly dispersable:
   - **Prose remark counterexample** (`Papers/arxiv_2108_11839/Counterexamples.lean`, `not_prose_nearly_dispersable_boxProd`): Take `G = cycleGraph 3` (nearly dispersable) and `H = pathGraph 3` (`P_3`, bipartite and dispersable with `mbt(P_3) = Δ(P_3) = 2`). An explicit `4`-page matching book embedding (`c3p3Order`, `c3p3Coloring`) certifies `mbt(C_3 □ P_3) = 4 = Δ(C_3 □ P_3)`, so `C_3 □ P_3` is dispersable (`c3_boxProd_p3_isDispersable`), not nearly dispersable (`c3_boxProd_p3_not_isNearlyDispersable`).
   - **Corollary 3.4 counterexample** (`Papers/arxiv_2108_11839/Counterexamples.lean`, `not_corollary_3_4` and `not_corollary_3_4_right`): Take `m = 3`, `n = 3`, and `H = K_{1,4} = starGraph (0 : Fin 5)` (bipartite and dispersable with `mbt(K_{1,4}) = 4 = Δ(K_{1,4})`). An explicit `8`-page matching book embedding (`c3c3Star4Order`, `c3c3Star4Coloring`) certifies `mbt((C_3 □ C_3) □ K_{1,4}) = 8 = Δ((C_3 □ C_3) □ K_{1,4})`, so `(C_3 □ C_3) □ K_{1,4}` is dispersable (`c3_c3_star4_isDispersable`), refuting literal Corollary 3.4 under both left and right Cartesian product associations.
2. **Tacit nonemptiness and parenthesization**: In addition to regularity of `H`, near dispersability of `G □ H` requires `H` to be nonempty (if `V_H = ∅`, then `G □ H` has empty vertex set and `mbt = 0 = Δ`), and the triple product `C_m □ C_n □ H` requires specifying either `(C_m □ C_n) □ H` or `C_m □ (C_n □ H)` (isomorphic via `SimpleGraph.boxProdAssoc`).

### Resolution and verified repair

Both unregularized claims are formally refuted under standard Lean axioms in `Papers/arxiv_2108_11839/Counterexamples.lean` (`not_prose_nearly_dispersable_boxProd`, `not_corollary_3_4`, `not_corollary_3_4_right`), while `Papers/arxiv_2108_11839/Corollaries.lean` proves:

- The unconditional sharp upper bound `mbt ≤ Δ + 1` assuming only `[Nonempty W]`, `H.IsBipartite`, and `H.IsDispersable` (`corollary_3_4_upper_bound`, `corollary_3_4_upper_bound_right`).
- The sharp repaired **Corollary 3.4** assuming `[Nonempty W]`, `H.IsRegularOfDegree d`, `H.IsBipartite`, and `H.IsDispersable` for both `(C_m □ C_n) □ H` (`corollary_3_4`) and `C_m □ (C_n □ H)` (`corollary_3_4_right`), together with the non-vacuity witness `H = cycleGraph 4` (`corollary_3_4_witness`).
