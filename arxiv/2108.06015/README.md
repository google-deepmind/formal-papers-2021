# Natural Deduction Calculus for First-Order Logic (`arXiv:2108.06015v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yazeed Alrubyli, *Natural Deduction Calculus for First-Order Logic*
(`arXiv:2108.06015v1`).

## Source & Attribution

- **Title**: *Natural Deduction Calculus for First-Order Logic*
- **Author(s)**: Alrubyli, Yazeed
- **Copyright**: Copyright © 2021 Alrubyli, Yazeed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06015 (`arXiv:2108.06015v1`); arXiv cs.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every definition, lemma, theorem, and worked Fitch-style natural deduction example in
`arXiv:2108.06015v1` (Sections 1–4) is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems, and zero
open-conjecture assumptions.

All first-order formulas, sentences, terms, structures, and theories are represented directly on
Mathlib's canonical model-theoretic carriers (`FirstOrder.Language`, `FirstOrder.Language.Term`,
`FirstOrder.Language.BoundedFormula Empty n`, `FirstOrder.Language.Sentence`,
`FirstOrder.Language.Theory`, and `FirstOrder.Language.Structure`), using de Bruijn variable
substitution `FirstOrder.Language.BoundedFormula.substIdxLast` from
`PaperLib.ModelTheory.Decidability.ProofSystem`. Soundness, Henkin conservativity (Lemma 3.3),
the iterated Henkin tower $T_0, T_n, T_\omega$ (Lemma 3.4), Lindenbaum's Lemma (Lemma 3.5),
canonical closed-term model existence and cardinality bound (Lemmas 3.7 and 3.2), and Gödel's
Completeness Theorem (Theorem 3.8) are all proved directly for the natural deduction calculus
without relying on external Hilbert-style completeness or Mathlib's compactness theorem.

## Section-to-Module Mapping

| Paper section | Topic | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Introduction: propositional contrast and Lions / Milk / Cat argument | `Papers/arxiv_2108_06015/Examples.lean` | `propositional_not_ndProvable_third_atom`, `lions_drink_milk_step3`, `lions_drink_milk_fitch`, `lions_drink_milk_rel` |
| Section 2.1–2.3 | Logical connectives (Table 1), quantifiers (Table 2), and basic / $m$-ary natural deduction inference rules ($\lnot\mathrm{I}$, $\lnot\mathrm{E}$, $\land\mathrm{I}$, $\land\mathrm{E}$, $\lor\mathrm{I}$, $\lor\mathrm{E}$, $\to\mathrm{I}$, $\to\mathrm{E}$, $\leftrightarrow\mathrm{I}$, $\leftrightarrow\mathrm{E}$, $\forall\mathrm{I}$, $\forall\mathrm{E}$, $\exists\mathrm{I}$, $\exists\mathrm{E}$, Reiteration) | `Papers/arxiv_2108_06015/NaturalDeduction.lean` | `conjList`, `disjList`, `realize_conjList_iff`, `realize_disjList_iff`, `NDProvable`, `NDSentenceProvable`, `NDProvable.conjListIntro`, `NDProvable.conjListElim`, `NDProvable.disjListIntro`, `NDProvable.disjListElim`, `NDProvable.reiterateSubproof`, `NDProvable.byContra`, `NDProvable.imp_iff_insert`, `NDProvable.exists_finset`, `ConstToVarMap`, `NDProvable.mapConstToVar`, `NDProvable.mapLHom` |
| Section 3.1 | Theorem 3.1 (Soundness of first-order natural deduction), semantic connective/quantifier laws, and all 15 inductive cases | `Papers/arxiv_2108_06015/Soundness.lean` | `SemanticallyEntails`, `semanticallyEntails_top`, `semanticallyEntails_bot_iff`, `semanticallyEntails_not_iff`, `semanticallyEntails_and_iff`, `semanticallyEntails_imp_iff`, `semanticallyEntails_iff_iff`, `semanticallyEntails_all_iff`, `soundness_base`, `soundness_case1_notIntro` .. `soundness_case15_reiterate`, `NDProvable.realize_of_all`, `NDProvable.soundness`, `NDSentenceProvable.soundness` |
| Section 3.2 (Defs 3.1–3.3, Lemma 3.3) | Deductively closed theories, axiom sets, Henkin theories, conservative extensions, $L^*$ and $T^*$, and purely syntactic conservativity of $T^*$ | `Papers/arxiv_2108_06015/HenkinExtension.lean` | `IsConsistent`, `IsDeductivelyClosedTheory`, `deductiveClosure`, `IsAxiomSet`, `IsHenkinWitness`, `IsHenkinTheory`, `IsTheoryExtension`, `IsLanguageExtension`, `IsConservativeExtension`, `isConservativeExtension_iff_preimage_eq`, `StarLanguage`, `starAxiomSet`, `starTheory`, `lemma3_3a_step1` .. `lemma3_3a_step7`, `ndProvable_of_insert_fresh_witnessAxiom`, `ndProvable_union_finset_witnessAxiom_iff`, `isConservativeExtension_starTheory` |
| Section 3.2 (Lemma 3.4) | Iterated Henkin tower $T_0 := \mathrm{Th}(T)$, $T_{n+1} := (T_n)^*$, and limit union $T_\omega := \bigcup_{n \ge 0} T_n$ | `Papers/arxiv_2108_06015/HenkinTower.lean` | `StageConst`, `StageLanguage`, `stageTheory`, `OmegaConst`, `OmegaLanguage`, `omegaTheory`, `isConservativeExtension_stageTheory`, `isDeductivelyClosedTheory_omegaTheory`, `isHenkinTheory_omegaTheory`, `isConservativeExtension_omegaTheory`, `preimage_omegaTheory_eq` |
| Section 3.2 (Lemmas 3.2, 3.5–3.7, Theorem 3.8) | Lindenbaum's Lemma, extensions of Henkin theories, canonical closed-term quotient model $\mathfrak{A} = A / {\sim}$, Model Existence Lemma, cardinality bound $\le \kappa = \max(\aleph_0, |L|)$, and Gödel's Completeness Theorem | `Papers/arxiv_2108_06015/Completeness.lean` | `IsMaximallyConsistentTheory`, `lindenbaum_lemma`, `IsHenkinTheory.of_extension`, `ClosedTerm`, `closedTermEquiv`, `closedTermSetoid`, `closedTermEquiv_rel_congr`, `closedTermEquiv_func_congr`, `CanonicalTermModel`, `canonicalTermModelStructure`, `canonicalTermModel_realize_formula_iff`, `canonicalTermModel_models_iff`, `model_existence_lemma`, `isConsistent_iff_isSatisfiable`, `languageCard`, `card_canonicalTermModel_omega_le`, `exists_model_card_le`, `exists_model_card_le_of_le`, `exists_model_card_le_card`, `NDSentenceProvable.completeness`, `ndSentenceProvable_iff_models`, `NDProvable.completeness`, `ndProvable_iff_semanticallyEntails` |
| Section 4.1–4.3 | Worked Fitch-style direct and indirect derivations (Mortality and Socrates, Living Trees, Cats and Rabbits) and non-vacuity benchmarks | `Papers/arxiv_2108_06015/Examples.lean` | `mortality_socrates_indirect`, `mortality_socrates_direct`, `mortality_socrates_rel`, `living_trees_indirect`, `living_trees_direct`, `living_trees_rel`, `cats_and_rabbits_indirect`, `cats_and_rabbits_direct`, `cats_and_rabbits_comm`, `cats_and_rabbits_rel`, `exists_maximallyConsistent_henkin_canonicalModel_empty` |

## Formalization Notes

- **Cardinality bound for finite languages (Lemma 3.2)**: In Section 3.2, Lemma 3.2 states that if
  a language $L$ has cardinality $\kappa$ and $\Gamma$ is a consistent set of sentences, then
  $\Gamma$ has a model of cardinality $\le \kappa$. In standard first-order model theory
  (including Dirk van Dalen's *Logic and Structure*, which the paper follows), the cardinality of
  a language counts its countably infinite supply of logical symbols and variables together with
  its non-logical signature, so $\kappa = \max(\aleph_0, |L.\mathrm{Symbols}|)$. Without this
  countable floor, the bound $\le |L.\mathrm{Symbols}|$ fails for finite signatures (for instance,
  in `FirstOrder.Language.empty` where `L.card = 0`, the consistent sentence
  $\exists x\,\exists y\,(x \ne y)$ requires models of cardinality at least $2$). The formalization
  makes this convention explicit by defining `languageCard L := max ℵ₀ L.card`, proving
  `#M ≤ languageCard L` for all languages (`exists_model_card_le`) and `#M ≤ κ` whenever
  `languageCard L ≤ κ` (`exists_model_card_le_of_le`), and providing the direct infinite-language
  specialization `#M ≤ L.card` under `ℵ₀ ≤ L.card` (`exists_model_card_le_card`).
- **Explicit equality rules in `NDProvable`**: Because Mathlib's `FirstOrder.Language.BoundedFormula`
  includes primitive equality and Lemma 3.7 builds the canonical closed-term quotient model
  $\mathfrak{A} = A / {\sim}$ via $t \sim s \iff T_m \vdash t = s$ using reflexivity, symmetry,
  transitivity, and function/relation congruence (Assertions (a)–(b) of Lemma 3.7), the inductive
  calculus `NDProvable` explicitly includes the standard first-order equality rules (`eqRefl`,
  `eqSymm`, `eqTrans`, `funcCong`, `relCong`).
- **Nonempty domains (`[Nonempty M]` and `allNonempty`)**: Following standard first-order semantics
  and Mathlib's `FirstOrder.Language.Theory.Model` (`⊨ᵇ`) conventions, semantic entailment
  (`SemanticallyEntails`) quantifies over nonempty `L.Structure M` carriers (`[Nonempty M]`),
  matching the `allNonempty` convention in `NDProvable`. For sentences ($n = 0$),
  `semanticallyEntails_zero_iff` equates `SemanticallyEntails` with Mathlib's `⊨ᵇ`.
