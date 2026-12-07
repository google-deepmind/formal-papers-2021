# A Ramsey Theorem for Finite Monoids (`arXiv:2101.05895`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ismaël Jecker's *A Ramsey Theorem for Finite Monoids* (`arXiv:2101.05895`). All compiled theorems, propositions, lemmas, examples, table entries, and appendix results are proved unconditionally with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Ramsey Theorem for Finite Monoids*
- **Author(s)**: Ismaël Jecker
- **Copyright**: Copyright © 2021 Ismaël Jecker
- **Source**: https://arxiv.org/abs/2101.05895 (`arXiv:2101.05895v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2101_05895` and are re-exported by `Papers/arxiv_2101_05895.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2101_05895.Defs` | Idempotent powers `s^#`, word slices, Ramsey `k`-decompositions, Ramsey function `R_M(k)`, max monoids `H_n`, and regular `𝒟`-length `L(M)`. |
| `Papers.arxiv_2101_05895.GroupAndMax` | Section 3.1 (Proposition 1: `R_G(k) = k |G|`), Section 3.2 (Proposition 2: `R_{H_n}(k) = k ^ n`), and witness-word examples (`k = 2, 3`). |
| `Papers.arxiv_2101_05895.GeneralBound` | Section 3.3 (Algorithms 3 and 4) and Theorem 1: `k ^ L(M) ≤ R_M(k) ≤ (k |M| ^ 4) ^ L(M)`. |
| `Papers.arxiv_2101_05895.GreenRelations` | Appendix B (Green's preorders/equivalences `ℒ`, `ℛ`, `ℋ`, `𝒟` and equivalence of the two definitions of `L(M)`) plus Section 1.3 table values for groups, `H_n`, and partial transformations `T_n`. |
| `Papers.arxiv_2101_05895.BoolMatrix` | Section 4 and Appendix C (Boolean matrices `B_n`, stability, positive sets, reference relation `→_A`, free pairs, Theorem 2: `L(B_n) = (n^2 + n + 2) / 2`, and counterexamples/repairs for `main.tex:2080–2090`). |
| `Papers.arxiv_2101_05895.AppendixComparison` | Appendix A: multicolor Ramsey bound `R_M(k) ≤ N_{|M|}(k + 1) - 1`, unconditional proof of Simon's Factorisation Forest Theorem, and `R_M(k) ≤ (k + 1) ^ F(M) + 1`. |
| `Papers.arxiv_2101_05895` | Umbrella re-export module with concrete non-degenerate intended-domain instantiations on `Equiv.Perm (Fin 3)`, `MaxMonoid 3`, `PartialTrans 2`, `BoolMatrix 2`, and `BoolMatrix 4`. |

### Upstream Library Reuse

- `Mathlib.Algebra.Group.Idempotent` (`IsIdempotentElem`)
- `Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling` (`SimpleGraph.TopEdgeLabeling`, `SimpleGraph.EdgeLabeling`)
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic` (`SimpleGraph.ramseyNumber`, `SimpleGraph.exists_isNClique_or_isNIndepSet`)

## Correspondence to Source Paper

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2101_05895.*`) |
| :--- | :--- |
| Theorem 1 (`theorem:general_valram`, L488–498) | `ramseyFun_bounds` |
| Section 1.3 Table — groups `G` (L581–598) | `regularDLength_group` |
| Section 1.3 Table — max monoids `H_n` (L581–598) | `card_maxMonoid`, `regularDLength_maxMonoid` |
| Section 1.3 Table — partial transformations `T_n` (L581–598) | `card_partialTrans`, `regularDLength_partialTrans` |
| Section 1.3 Table — Boolean matrices `B_n` (L581–598) | `card_boolMatrix`, `regularDLength_boolMatrix` |
| Theorem 2 (`thm:JLength`, L625–630) | `regularDLength_boolMatrix` |
| Proposition 1 (`proposition:group_valram`, L873–880) | `ramseyFun_group` |
| Lemma (`lemma::pref`, L901–907) | `group_prefix_prod_eq_iff` |
| Proposition 2 (`proposition:maxsemigroup_valram`, L1026–1033) | `ramseyFun_maxMonoid` |
| Example (`k = 2, 3` witness words, L1161–1170) | `maxWitnessWord_examples` |
| Section 3.3 Algorithms 3 & 4 (L1173–1930) | `absorbing_decomp`, `ramseyDecomp_or_maxMonoidEmbedding`, `hasRamseyDecomp_of_length_bound` |
| Lemma (`lemma:clique_containment`, L2315–2321) | `positiveSet_contains_of_absorb` |
| Lemma (`lemma:incomparable_containment`, L2374–2380) | `refRel_mono_of_absorb`, `freePair_of_absorb` |
| Lemma (`prop::upper_bound`, L2480–2487) | `eq_of_absorb_of_counts_eq` |
| Section 4.1 Upper bound (L2253–2614) | `regularDLength_boolMatrix_le` |
| Section 4.2 Lower bound (L2615–2919) | `regularDLength_boolMatrix_ge` |
| Appendix A Equation (`eq:RamNum`, L2941–2961) | `ramseyFun_le_multicolorRamseyNumber` |
| Appendix A Simon's Factorisation Forest Theorem (L3005–3012) | `exists_factorizationForest_bound`, `isLeast_factorizationForestHeight` |
| Appendix A Equation (`eq:FacFor`, L3019–3034) | `ramseyFun_le_factorizationForestHeight` |
| Appendix B Lemma (`lemma_Rclass`, L3118–3124) | `greenHEquiv_of_greenDEquiv_of_greenHLE`, `greenLEquiv_of_greenDEquiv_of_greenLLE`, `greenREquiv_of_greenDEquiv_of_greenRLE` |
| Appendix B Lemma (`lemma_Hclass_idem`, L3126–3129) | `eq_of_isIdempotentElem_of_greenHEquiv` |
| Appendix B Proposition (L3135–3148) | `regularDLength_eq_maxRegularDChainLength` |
| Appendix C Lemma (`lemma:characterisation_idempotent`, L3359–3361) | `isStable_of_isIdempotentElem` |
| Appendix C Lemma (disjoint positive sets, L3408–3411) | `positiveSet_disjoint` |
| Appendix C Lemma (reflexivity of `→_A`, L3435–3439) | `refRel_refl` |
| Appendix C Lemma (`A_{ij} = 1 ⇒ i →_A j`, L3455–3459) | `refRel_of_entry_eq_true` |

## Formalization Notes

### Swapped row and column conditions in the observation on `→_A` (`main.tex:2080–2090`, `arXiv:2101.05895`)

Immediately following the definition of the reference relation `i →_A j` (`∀ i₂ j₂, A_{i₂,i} = 1 ∧ A_{j,j₂} = 1 → A_{i₂,j₂} = 1`, `main.tex:2046–2056`), the informal remark at `main.tex:2080–2090` states:

- if the `i`-th *row* of `A` contains no `1` (`A_{ik} = 0` for all `k`), then `i →_A j` for every `j`;
- conversely, if the `i`-th *column* of `A` contains no `1`, then `j →_A i` for every `j`.

Because the hypothesis of `i →_A j` inspects the `i`-th *column* (`A_{i₂,i} = 1`) and the `j`-th *row* (`A_{j,j₂} = 1`), the row and column conditions in this observation are transposed. Both literal halves admit `3 × 3` idempotent counterexamples (proved unconditionally under standard Lean axioms in `Papers.arxiv_2101_05895.BoolMatrix`):

- `Papers.arxiv_2101_05895.refRel_row_zero_counterexample`: exhibits an idempotent matrix `A ∈ B_3` whose `0`-th row is all zeros yet `¬ refRel A 0 2`.
- `Papers.arxiv_2101_05895.refRel_col_zero_counterexample`: exhibits an idempotent matrix `A ∈ B_3` whose `0`-th column is all zeros yet `¬ refRel A 2 0`.

The sharp corrected implications are proved as:

- `Papers.arxiv_2101_05895.refRel_of_col_zero`: if column `i` of `A` is all zeros, then `refRel A i j` for every `j`.
- `Papers.arxiv_2101_05895.refRel_of_row_zero`: if row `j` of `A` is all zeros, then `refRel A i j` for every `i`.

No subsequent lemma, proposition, or theorem in `arXiv:2101.05895` depends on this observation, so Theorem 2 (`regularDLength_boolMatrix`) and all Section 4 / Appendix C lemmas hold unchanged.
