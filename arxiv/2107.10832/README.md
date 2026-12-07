# A Logic of Expertise (`arXiv:2107.10832`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Joseph Singleton, *"A Logic of Expertise"* (`arXiv:2107.10832`). Every definition, example, proposition, lemma, and theorem in the paper is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all definitions and theorems generalized universe-polymorphically to an arbitrary type of propositional variables `Atom : Type u`.

## Source & Attribution

- **Title**: *A Logic of Expertise*
- **Author(s)**: Joseph Singleton
- **Copyright**: Copyright © 2021 Joseph Singleton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10832 (`arXiv:2107.10832v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2107_10832` and are exported via `Papers/arxiv_2107_10832.lean`:

- **`Papers/arxiv_2107_10832/Semantics.lean`** (Section 2): Syntax of `ℒ` (`Formula`), expertise sets and frames (`ExpertiseSet`, `ExpertiseFrame`), expertise models (`ExpertiseModel`), satisfaction and validity (`Satisfies`, `truthSet`, `Valid`, `SemEquiv`), Example 2 (`economistModel`), and all seven parts of Proposition 1 (`prop_basic_1_neg` through `prop_basic_7`, including the 3-state countermodel `distribCounterModel` from Footnote 2).
- **`Papers/arxiv_2107_10832/S5Connection.lean`** (Section 3): Syntax and relational semantics of `ℒ_{KA}` (`FormulaKA`, `RelationalModel`, `RelationalModel.IsS5`), the bijection between expertise sets and equivalence relations (`expertiseSetEquivSetoid`, `expertiseSetEquivEquivalenceRel`, `lemma_expertise_set_equiv_reln`), Equation (1) (`ExpertiseSet.mem_iff_iUnion_classes`, `ExpertiseSet.mem_iff_sUnion_classes`), the translation `translateKA`, Theorem 1 (`thm_s5_link`) and its converse (`s5_link_converse`), and the definability of `E` and `¬E` via `A` and `S`.
- **`Papers/arxiv_2107_10832/Axiomatisation.lean`** (Section 4, Part 1): The `E`-free fragment `ℒ_{SA}` (`FormulaSA`), the Hilbert proof systems `L` (`ProvableL`, Table 1) and `L_{SA}` (`ProvableLSA`), Kalmár propositional completeness (`provableL_of_isPropTaut`, `provableLSA_of_isPropTaut`), Lemma 2 (`lemma_valid_KS`, `lemma_valid_5S`), soundness (`soundness_L`, `soundness_LSA`), derived KT5 axioms and necessitation for `Ŝ` (`provableLSA_K_dualSound`, `provableLSA_T_dualSound`, `provableLSA_5_dualSound`, `provableLSA_nec_dualSound`), and the elimination embedding `embedSA` with `semEquiv_embedSA` and `provableL_iff_embedSA`.
- **`Papers/arxiv_2107_10832/Completeness.lean`** (Section 4, Part 2): Augmented expertise frames and models (`AugmentedFrame`, `AugmentedModel`, `AugmentedModel.Satisfies`, `ValidAug`), `L_{SA}`-consistency, maximally consistent sets (`MCS`), Lindenbaum's Lemma (`exists_mcs_superset`, via Mathlib's `zorn_subset_nonempty`), canonical augmented model (`canonicalAugmentedModel`) and Truth Lemma (`canonical_truth_lemma`), Lemma 3 (`lemma_completeness_augmented`), generated submodels (`generatedSubmodel_satisfies_iff`) and Lemma 4 (`lemma_completeness_lsa`), and Theorem 2 (`completeness_L`, `thm_axiomatisation`).

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2107_10832.*`) |
| :--- | :--- |
| Section 2.1, Syntax of `ℒ` (L164–187) | `Formula`, `Formula.or`, `Formula.imp`, `Formula.iff`, `Formula.bot`, `Formula.top`, `Formula.dualExpert`, `Formula.dualSound`, `Formula.dualUniv` |
| Definition 1, Expertise frame & model (L193–208) | `ExpertiseSet`, `ExpertiseFrame`, `ExpertiseModel` |
| Definition 2, Truth conditions (`def:truth_conditions`, L233–254) | `ExpertiseModel.Satisfies`, `ExpertiseModel.truthSet`, `ExpertiseModel.Valid`, `ExpertiseFrame.Valid`, `Valid`, `SemEquiv` |
| Example 2, Economist model (`ex:economist_formalised`, L268–284) | `EconomistState`, `economistExpertiseSet`, `economistModel`, `economistModel_states`, `economistModel_valid_expert_r`, `economistModel_valid_not_expert_p`, `economistModel_satisfies_sound` |
| Proposition 1(1)–(4), (6)–(7) (`prop:basic_validities`, L316–339) | `prop_basic_1_neg`, `prop_basic_1_univ`, `prop_basic_2`, `prop_basic_3`, `prop_basic_4`, `prop_basic_6`, `prop_basic_7` |
| Proposition 1(5) & Footnote 2 countermodel (L324–337) | `DistribCounterState`, `distribCounterExpertiseSet`, `distribCounterModel`, `distribCounterModel_refutes`, `prop_basic_5` |
| Definition 3, Relational & S5 semantics (`def:relational_semantics`, L359–382) | `FormulaKA`, `RelationalModel`, `RelationalModel.IsS5`, `RelationalModel.Satisfies` |
| Lemma 1 & Equation (1) (`lemma:expertise_set_equiv_reln`, `eqn:p_unions_of_equiv_classes`, L386–451) | `ExpertiseSet.minCell`, `ExpertiseSet.toSetoid`, `expertiseSetOfSetoid`, `expertiseSetEquivSetoid`, `expertiseSetEquivEquivalenceRel`, `ExpertiseSet.mem_iff_iUnion_classes`, `ExpertiseSet.mem_iff_sUnion_classes`, `lemma_expertise_set_equiv_reln` |
| Theorem 1 & converse (`thm:s5_link`, L453–532) | `translateKA`, `ExpertiseModel.toS5Model`, `ExpertiseModel.toS5Model_isS5`, `thm_s5_link`, `s5_link_converse` |
| Section 3, Expressibility of `E` and `¬E` (L546–562) | `semEquiv_expert_univ_sound_imp`, `semEquiv_neg_expert_dualUniv_sound_and_neg`, `semEquiv_neg_expert_dualUniv_and_sound_neg` |
| Table 1, Proof systems `L` and `L_{SA}` (L574–603, L644–646) | `ProvableL`, `FormulaSA`, `ProvableLSA`, `provableL_of_provableLSA` |
| Lemma 2, Validity of `(K_S)` and `(5_S)` (L617–641) | `model_valid_KS`, `lemma_valid_KS`, `model_valid_5S`, `lemma_valid_5S` |
| Section 4, Augmented frames & models (L648–657) | `AugmentedFrame`, `AugmentedModel`, `AugmentedModel.Satisfies`, `ValidAug` |
| Lemma 3, Completeness of `L_{SA}` for augmented frames (`lemma:completeness_augmented`, L659–701) | `provableLSA_K_dualSound`, `provableLSA_T_dualSound`, `provableLSA_5_dualSound`, `provableLSA_nec_dualSound`, `exists_mcs_superset`, `canonicalAugmentedModel`, `canonical_truth_lemma`, `lemma_completeness_augmented` |
| Lemma 4 & Footnote 6, Completeness of `L_{SA}` for expertise frames (`lemma:completeness_lsa`, L706–743) | `relA_class_mem_expertise`, `AugmentedFrame.generatedSubframe`, `AugmentedModel.generatedSubmodel`, `generatedSubmodel_satisfies_iff`, `generatedExpertiseModel_satisfiesSA_iff`, `lemma_completeness_lsa` |
| Theorem 2, Soundness and completeness of `L` (`thm:axiomatisation`, L605–612, L745–757) | `soundness_L`, `embedSA`, `semEquiv_embedSA`, `provableL_iff_embedSA`, `completeness_L`, `thm_axiomatisation` |
