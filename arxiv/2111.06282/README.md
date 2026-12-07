# Compositions and Decompositions of Binary Relations (`arXiv:2111.06282v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Chajda and Helmut Länger, *Compositions and decompositions of binary
relations* (`arXiv:2111.06282v1`).

## Source & Attribution

- **Title**: *Compositions and decompositions of binary relations*
- **Authors**: Ivan Chajda and Helmut Länger
- **Copyright**: Copyright © 2021 Ivan Chajda and Helmut Länger (retained under the license below)
- **Source**: https://arxiv.org/abs/2111.06282 (`arXiv:2111.06282v1`, dated 2021-11-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties or conditions of
  any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2111_06282/*.lean`) and
  companion documentation (`README.md`) are an AI-generated formalization adapted from the source
  preprint, translating its mathematical definitions, theorems, proofs, algorithm, and worked
  examples into Lean 4. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Mathematical Overview

All definitions, propositions, theorems, lemmas, remarks, the three-step solution algorithm, and
worked finite examples from `arXiv:2111.06282v1` are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and
zero conditional or open-conjecture hypotheses:

- **Arbitrary index sets**: Binary relations on any index type `I` (finite or infinite, without
  finiteness or decidable-equality assumptions) are represented as `SetRel I I`, and $\{0, 1\}$-valued
  incidence matrices are represented as `Matrix I I (Fin 2)`. Boolean matrix multiplication
  $A \odot B$, subset column suprema $\max_{k \in J} \vec{a}_k$, and product-relation incidence
  entries $\min_{k \in K} a_{i_k j_k}$ are defined via the complete linear order on `Fin 2`.
- **Finite examples**: Worked examples over $\{1, \dots, n\}$ are indexed on `Fin n` (`0`-indexed).
- **Generalizations**: Boolean-invertible $\{0, 1\}$-matrices $A \odot B = B \odot A = E$ are
  characterized via bijective Kronecker-delta matrices both over arbitrary index types `I`
  (`Matrix.exists_boolMul_inv_iff_bijective`) and specialized to `Fin n`
  (`Matrix.exists_boolMul_inv_fin_iff_bijective`), and an infinite-index family on $\mathbb{N}$
  with infinitely many solutions is proved in `Decomposition.lean`.

## Module Mapping

All declarations below reside in `namespace Papers.arxiv_2111_06282`.

| Source material (`main.tex`, `arXiv:2111.06282v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Kronecker delta, incidence matrix $M_R$, operations $\oplus$ and $\odot$, Proposition 1, Theorem 2, Remark 3 (lines 68–156) | `Papers/arxiv_2111_06282/IncidenceSemiring.lean` | `Matrix.kroneckerDelta`, `Matrix.boolAdd`, `Matrix.boolMul`, `Matrix.boolSemiring`, `SetRel.incidenceMatrix`, `SetRel.incidenceMatrix_comp`, `SetRel.relSemiring`, `SetRel.incidenceMatrixRingEquiv` |
| Arbitrary product $\prod_{k \in K} R_k$, Theorem 5, Example 6 on $\{1, 2\} \times \{1, 2, 3\}$ (lines 220–284) | `Papers/arxiv_2111_06282/ProductRelation.lean` | `SetRel.piRel`, `SetRel.incidenceMatrix_piRel`, `SetRel.prodRel`, `SetRel.incidenceMatrix_prodRel`, `SetRel.prodExampleT_eq`, `SetRel.incidenceMatrix_prodExampleT_submatrix` |
| Functional left factors Theorem 7, Example 8 ($3$-cycle), obstructions Lemma 9, reflexive-transitive decomposition Proposition 10, invertible matrices Proposition 12, Remark 13 (lines 288–389, 446–479) | `Papers/arxiv_2111_06282/FunctionalFactor.lean` | `SetRel.exists_comp_eq_iff_of_incidenceMatrix_eq_kroneckerDelta`, `SetRel.existsUnique_comp_eq_of_bijective`, `SetRel.cycleExampleR_comp_eq_iff`, `SetRel.not_exists_comp_eq_of_obstruction`, `SetRel.comp_id_union_sdiff_eq`, `Matrix.exists_boolMul_inv_iff_bijective`, `Matrix.exists_boolMul_inv_fin_iff_bijective` |
| Column-subset characterization Theorem 11, general criterion Theorem 14, three-step solution algorithm, Examples 4 & 15, converse duality Remark 16 (lines 164–216, 286, 391–444, 483–572) | `Papers/arxiv_2111_06282/Decomposition.lean` | `SetRel.exists_comp_eq_iff_forall_exists_colSup`, `SetRel.exists_comp_eq_iff_inter_eq_empty`, `SetRel.exists_comp_eq_iff_sdiff_nonempty`, `SetRel.comp_eq_iff_forbidden_and_witness`, `SetRel.algorithmSolution`, `SetRel.comp_algorithmSolution_eq`, `SetRel.exists_algorithmSolution_eq_of_comp_eq`, `SetRel.decompExample_sol_set_eq`, `SetRel.decompExample_sol_ncard`, `SetRel.exists_comp_right_eq_iff_inv` |
