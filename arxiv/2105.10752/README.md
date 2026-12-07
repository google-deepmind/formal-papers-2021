# On Symmetric Invertible Binary Pairing Functions (`arXiv:2105.10752v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianrui Xie, *On Symmetric Invertible Binary Pairing Functions* (`arXiv:2105.10752v1`, 2021-05-22), `20210522.tex`.

## Formalization Notes

The notes below record minor typographical discrepancies in the compiled LaTeX source of Jianrui Xie, *On Symmetric Invertible Binary Pairing Functions* (`arXiv:2105.10752v1`, 2021-05-22), `20210522.tex`, together with compiling counterexamples and verified repairs in `Papers/arxiv_2105_10752/InversionFormulas.lean` (under `namespace Papers.arxiv_2105_10752`).

### Statement and Proof Discrepancies in `20210522.tex`

1. **Section 1, Figure 1 (`20210522.tex:89`, `arXiv:2105.10752v1`) — Printed entry `104` at `(5, 9)`**
   - **Printed text**: Row $m = 5$, column $n = 9$ in Figure 1 prints `104`.
   - **Note**: Evaluating Eq. (1), $C(5, 9) = \frac{1}{2}(5 + 9)(5 + 9 + 1) + 9 = 105 + 9 = 114$.
   - **Formalization & counterexample**: `cantorPair_fig1_rows` (`Defs.lean`) verifies the full $10 \times 10$ matrix with `114` at `(5, 9)`, and `erratum_fig1_counterexample` (`InversionFormulas.lean`) proves `Nat.cantorPair 5 9 = 114 ∧ Nat.cantorPair 5 9 ≠ 104`.

2. **Section 3, proof of Theorem 4 (``, `20210522.tex:382`, `arXiv:2105.10752v1`) — Subscript `F(x_2, y_1)`**
   - **Printed text**: Line 382 writes $F(x_2, y_1) = F(\max(x_2, y_2), \min(x_2, y_2))$ under the Theorem 4(2) hypotheses $(x_1, y_1) \ne (x_2, y_2)$ and $(x_1, y_1) \ne (y_2, x_2)$ in $S_U$.
   - **Note**: For distinct $y_1 \ne y_2$, $F(x_2, y_1)$ generally differs from $F(x_2, y_2) = F(\max(x_2, y_2), \min(x_2, y_2))$; the intended left-hand side is $F(x_2, y_2)$.
   - **Formalization & counterexample**: `erratum_thm4_proof_typo_counterexample` (`InversionFormulas.lean`) witnesses the literal printed equality failing at $(x_1, y_1) = (2, 1)$ and $(x_2, y_2) = (3, 2)$ satisfying $(x_1, y_1) \ne (x_2, y_2)$ and $(x_1, y_1) \ne (y_2, x_2)$ (`PNat.symmPair 3 1 ≠ PNat.symmPair (max 3 2) (min 3 2)`). In `theorem4_pair_properties` (`SymmetricBijection.lean`), the intended reduction `PNat.symmPair x₂ y₂ = PNat.symmPair (max x₂ y₂) (min x₂ y₂)` (`theorem4_symmPairPos_max_min`) is proved and applied.

3. **Section 3, proof of Theorem 5, Case (2) (``, `20210522.tex:437`, `arXiv:2105.10752v1`) — Printed inequality `t^2 \le C \ge t^2 + t`**
   - **Printed text**: Case (2) of the proof writes `(2) a = 1, b = 0, if t^2 ≤ C ≥ t^2 + t`.
   - **Note**: Since $a = \mathrm{sgn}(C - t^2)$ and $b = \mathrm{sgn}'(C - t^2 - t)$ with $t = \lfloor \sqrt{C} \rfloor$, the pair $(a, b) = (1, 0)$ holds precisely on the half-open interval $t^2 < C \le t^2 + t$ (whereas $C = t^2$ is Case (1) and $C > t^2 + t$ is Case (3)).
   - **Formalization & counterexamples**:
     - `erratum_thm5_proof_case2_counterexample` (`C = 5`, `t = 2`) proves that $(a, b) = (1, 0)$ holds while $t^2 \le C \land C \ge t^2 + t$ fails.
     - `erratum_thm5_proof_case2_counterexample_upper` (`C = 7`, `t = 2`) proves that $t^2 \le C \land C \ge t^2 + t$ holds while $b = \mathrm{sgn}'(7 - 4 - 2) = 1 \ne 0$.
     - `erratum_thm5_proof_case2_repaired` proves the exact equivalence $t^2 < C \le t^2 + t \iff \mathrm{sgn}(C - t^2) = 1 \land \mathrm{sgn}'(C - t^2 - t) = 0$.

## Source & Attribution

- **Title**: *On Symmetric Invertible Binary Pairing Functions*
- **Author(s)**: Jianrui Xie
- **Copyright**: Copyright © 2021 Jianrui Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10752 (`arXiv:2105.10752v1`, 2021-05-22); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, finite enumeration tables (Figures 1–3), and the countable integer-set transfer from Sections 1–4 of `arXiv:2105.10752v1`.

The shared symmetric pairing carriers, `Sym2` equivalences, and quarter-square arithmetic are placed in `PaperLib.Data.Nat.SymmetricPairing` (`PNat.symmPair`, `Nat.symmPair`, `Nat.quarterSq`, `Nat.symmUnpair`, `PNat.symmUnpair`, `Nat.symmPairEquiv`, `PNat.symmPairEquiv`, `Equiv.symmEquivOfEquiv`) alongside `PaperLib.Data.Nat.CantorPairing`. All paper-specific constructions, orderings, intermediate lemmas, proofs, closed-form inversion formulas, and formalization notes counterexamples live inside `namespace Papers.arxiv_2105_10752` (with positive modulus `0 < m` made explicit for the Section 2 residue notation and an explicit enumeration `e : D ≃ ℕ` supplied for the Section 4 countable integer-set construction).

## Module Structure

- [`Papers/arxiv_2105_10752.lean`](Papers/arxiv_2105_10752/): root module importing all four sub-modules.
- [`Defs.lean`](Papers/arxiv_2105_10752/Defs.lean): Section 1 Cantor pairing rational formula and Figure 1 table (`cantorPair_eq_half_rat`, `bijective_cantorPair`, `cantorPair_fig1_rows`); Section 2 extremum identities (`two_mul_max_eq_add_add_abs_sub`, `two_mul_min_eq_add_sub_abs_sub`, `max_eq_half_add_add_abs_sub`, `min_eq_half_add_sub_abs_sub`), one-sided signum (`sgnPrime`, `sgnPrime_eq_sign_sq_add_sign_div_two`, `cast_sgnPrime_rat`), least non-negative residue uniqueness (`leastNonnegResidue_spec`, `leastNonnegResidue_unique`), and Definitions 1–3, 5–6 (`OrderedSubset`, `pairUniv`, `diagSlice`, `diagSliceSubset`, `diagSliceOrderIso`, `card_diagSlice`, `diagSliceNth`, `diagSliceFirst`, `diagSliceLast`, `orderedPairSet`, `orderedPairKey`, `orderedPairSubset`, `IsBinaryStrictlyMonotone`, `symmetricSet`, `IsSymmetricSetOf`).
- [`OrderedSector.lean`](Papers/arxiv_2105_10752/OrderedSector.lean): Definition 4 slice embeddings (`diagSlice_subset_orderedPairSet`, `diagSliceOrderedSubset`, `diagSliceOrderEmbedding`, `mem_orderedPairSet_iff_mem_diagSlice`), canonical enumeration and order-theoretic uniqueness (`orderedPairNext`, `orderedPairEnum`, `orderedPairOrderIso`, `orderedPairOrderIso_cond3`, `orderedPairOrderIso_cond4`, `orderedPairOrderIso_unique`, `orderedPairSet_infinite`), Definition 5 order-iso equivalence (`isBinaryStrictlyMonotone_iff_orderIso`), and Definition 6 decomposition `S_U = S_O ∪ S-S_O` (`orderedPairSet_union_symmetricSet`, `orderedPairSwapEquiv`).
- [`SymmetricBijection.lean`](Papers/arxiv_2105_10752/SymmetricBijection.lean): Section 3 positive pairing formula Eq. (6) and symmetry (`symmPairPos_eq_sub_mod`, `symmPairPos_eq_rat`, `symmPairPos_comm`), Lemma 1 (`lemma1_pred_add`, `lemma1_half_mul`, `lemma1_pred_add_rat`, `lemma1_half_mul_rat`), Lemma 2 (`lemma2_diff`, `lemma2_diagSlice`, `lemma2_diagSliceNth`), Lemma 3 & Eq. (9) (`lemma3_boundary_diff`, `lemma3_diagSlice_succ`), Lemma 4 (`lemma4_diagSlice_lt`), Lemma 5 (`lemma5_orderedPairSet`, `lemma5_orderedPairOrderIso`, `isBinaryStrictlyMonotone_symmPairPos`), Theorems 1–3 (`theorem1_injective_on_orderedPairSet`, `theorem2_next_step`, `theorem2_orderedPairEnum_eq`, `theorem2_orderedPairEnum_diff`, `theorem2_surjective_on_orderedPairSet`, `theorem3_bijective_on_orderedPairSet`, `theorem3_eq_symmOrderedEquiv`), Theorem 4 (`theorem4_symmetric_set_bijective`, `theorem4_surjective_on_pairUniv`, `theorem4_symmPairPos_max_min`, `theorem4_pair_properties`), and Figure 2 table (`symmPairPos_fig2_rows`).
- [`InversionFormulas.lean`](Papers/arxiv_2105_10752/InversionFormulas.lean): Theorem 5 closed-form inversion (`invFormulaPosInt`, `theorem5_diff_formula`, `invFormulaPos`, `theorem5_pos_apply`, `theorem5_pos_unique`, `theorem5_pos_unique_formula`, `theorem5_eq_symmUnpair`), Corollary 1 & Figure 3 (`corollary1_symmPairNat_rat`, `corollary1_symmPairNat_comm`, `corollary1_symmPairNat_surjective`, `corollary1_symmPairNat_ordered_bijective`, `corollary1_symmPairNat_sym2_equiv`, `corollary1_symmPairNat_pair_properties`, `symmPairNat_fig3_rows`), Corollary 2 (`invFormulaNatInt`, `invFormulaNat`, `corollary2_nat_apply`, `corollary2_nat_unique`, `corollary2_nat_unique_formula`, `corollary2_eq_symmUnpair`), Section 4 countable integer-set pairing (`customIntSetSymmPair`, `customIntSetSymmPair_comm`, `customIntSetSymmPair_surjective`, `customIntSetSymmPair_eq_iff`, `customIntSetSymmEquiv`), and formal formalization notes witnesses.
