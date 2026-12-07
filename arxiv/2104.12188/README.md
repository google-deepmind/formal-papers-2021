# Characterization of Coextensive Varieties of Universal Algebras II (`arXiv:2104.12188`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Neal Broodryk, *Characterization of coextensive varieties of universal algebras II* (`arXiv:2104.12188v1`), proved under standard Lean axioms in `namespace Papers.arxiv_2104_12188` and exported through `Papers/arxiv_2104_12188.lean`.

## Formalization Notes

This document records two minor typographical statement discrepancies in Section 3 of David Neal Broodryk, *Characterization of coextensive varieties of universal algebras II* (`arXiv:2104.12188v1`, `coextensive.tex`), together with their compiling Lean 4 counterexample theorems and amended formulations under standard Lean axioms.

---

### 1. Constant Tuple in Proposition 3.2 (``, `coextensive.tex:613`)

- **Source location**: `coextensive.tex`, line 613 (``), `arXiv:2104.12188v1`.
- **Note**: Proposition 3.2 states that the variety **Lat** of bounded lattices has diagonalising term $t(a, b, c, d) = (a \wedge c) \vee (b \wedge d)$ with constants $e_1 = 1, e_2 = 0, e_1' = 1, e_2' = 0$. Under the unswapped second pair $(e_1', e_2') = (1, 0)$, evaluating $t(x, y, e_1', e_2')$ yields $(x \wedge 1) \vee (y \wedge 0) = x$ rather than $y$; in particular, on the two-element bounded lattice `Bool` at $(x, y) = (\mathrm{true}, \mathrm{false})$, $t(\mathrm{true}, \mathrm{false}, 1, 0) = \mathrm{true} \ne \mathrm{false}$. The proof immediately below (`coextensive.tex:618`) evaluates $t(x, y, e_1', e_2') = (x \wedge 0) \vee (y \wedge 1) = 0 \vee y = y$, confirming that $(e_1', e_2') = (0, 1)$ was intended.
- **Lean 4 counterexample theorem**: `Papers.arxiv_2104_12188.latticeDiagonalisingTerm_literal_erratum_counterexample` (and `Papers.arxiv_2104_12188.not_holdsIn_bool_latticeLiteralSwappedTerm`) in `Papers/arxiv_2104_12188/BoundedLattices.lean`, proved under standard Lean axioms on the genuine bounded lattice `ofBoundedLattice Bool`.
- **Formalized statement**: `Papers.arxiv_2104_12188.latticeDiagonalisingTerm`, `Papers.arxiv_2104_12188.satisfiesDiagonalisingTerm_latticeVariety`, and `Papers.arxiv_2104_12188.hasDiagonalisingTerm_latticeVariety` in `Papers/arxiv_2104_12188/BoundedLattices.lean`, setting `(e₁, e₂) = (1, 0)` and `(e₁', e₂') = (0, 1)`.

---

### 2. Joint Monicity Gloss in Definition 3.4 (``, `coextensive.tex:644`)

- **Source location**: `coextensive.tex`, line 644 (``), `arXiv:2104.12188v1`.
- **Note**: Definition 3.4 defines an internal relation from $A$ to $B$ as an object $R$ equipped with jointly monic morphisms $d_0 : R \to A$ and $d_1 : R \to B$, and then glosses joint monicity in its second sentence as: *"given any object $C$ and morphisms $e_0 : A \to C$ and $e_1 : B \to C$, if $e_0 d_0 = e_1 d_1$ then $e_0 = e_1$."* For distinct objects $A$ and $B$, the equality $e_0 = e_1$ compares morphisms with distinct domains; even when $A = B$, this co-span cancellation property is inequivalent in both directions to joint monicity of $(d_0, d_1)$ in `TypeCat` (`Set`):
  - Taking $R = 1$, $A = B = \mathrm{Bool}$, and $d_0 = d_1 = \mathrm{const}_{\mathrm{true}}$ gives a jointly monic pair for which $e_0 = \mathrm{id}_{\mathrm{Bool}}$ and $e_1 = \mathrm{const}_{\mathrm{true}}$ satisfy $e_0 \circ d_0 = e_1 \circ d_1$ while $e_0 \ne e_1$.
  - Conversely, taking $R = \mathrm{Bool}$, $A = B = 1$, and $d_0' = d_1' = \mathrm{const}_{()}$ satisfies $\forall C\, (e_0, e_1 : 1 \to C),\, e_0 \circ d_0' = e_1 \circ d_1' \Rightarrow e_0 = e_1$, yet $(d_0', d_1')$ is not jointly monic.
  The subsequent paragraph (`coextensive.tex:647`) characterizes internal relations in categories with binary products as monomorphisms $d : R \to A \times B$ via $d_0 = \pi_A \circ d$ and $d_1 = \pi_B \circ d$, confirming standard joint monicity ($\forall W\, (e_0, e_1 : W \to R),\, d_0 \circ e_0 = d_0 \circ e_1 \wedge d_1 \circ e_0 = d_1 \circ e_1 \Rightarrow e_0 = e_1$).
- **Lean 4 counterexample theorem**: `Papers.arxiv_2104_12188.defRelation_literal_erratum_counterexample` in `Papers/arxiv_2104_12188/InternalRelations.lean`, proved under standard Lean axioms in `TypeCat`.
- **Formalized statement**: `CategoryTheory.JointlyMono₂` paired with `Papers.arxiv_2104_12188.jointlyMono₂_iff_mono_lift` and `Papers.arxiv_2104_12188.mono_iff_jointlyMono₂_fst_snd` in `Papers/arxiv_2104_12188/InternalRelations.lean`.

## Source & Attribution

- **Title**: *Characterization of coextensive varieties of universal algebras II*
- **Author(s)**: David Neal Broodryk
- **Copyright**: Copyright © 2020 David Neal Broodryk (`\copyrightyear{2020}`, distributed on arXiv 2021)
- **Source**: https://arxiv.org/abs/2104.12188 (`arXiv:2104.12188v1`); arXiv math.CT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, diagrams, propositions, theorems, corollaries, and concrete examples in Sections 1–3 of `coextensive.tex` (`arXiv:2104.12188v1`) are formalized under standard Lean axioms over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`CategoryTheory.Under`, `CategoryTheory.IsPushout`, `CategoryTheory.FinitaryExtensive`, `CategoryTheory.Limits.BinaryCoproductsDisjoint`, `FirstOrder.Language.Variety`, `FirstOrder.Language.Variety.ModelCat`, `FirstOrder.Language.Congruence`, and `CategoryTheory.JointlyMono₂`).

Two minor typographical discrepancies in Section 3 statements (`coextensive.tex:613` and `coextensive.tex:644`) are documented in `## Formalization Notes` with compiling counterexample theorems on `Bool` and `TypeCat` alongside the amended theorems and all downstream results.

## Module Structure & Source Correspondence

| Module | Source Reference (`coextensive.tex`, `arXiv:2104.12188v1`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_12188/Defs.lean` | §1 (`lines 63–236`), §2 (`lines 283–326`) | `underProdFunctor`, `IsCoextensive`, `CoextensivityForHom`, `CoextensivityAt`, `IsLeftCoextensive`, `IsRightCoextensive`, `HasCoUniversalProducts`, `HasCoDisjointProducts`, `DiagonalisingTerm`, `SatisfiesDiagonalisingTerm`, `HasDiagonalisingTerm`, `etaHom`, `deltaMap` |
| `Papers/arxiv_2104_12188/CoextensiveCategory.lean` | §1 (`lines 63–236`), Proposition 1.1 (``, `lines 167–204`), Proposition 3.5 (``, `lines 653–685`) | `underPushoutFunctor`, `underPushoutProdAdj`, `underProdFunctor_isEquivalence_iff_isIso_unit_counit`, `isLeftCoextensive_iff_counit_isIso`, `isRightCoextensive_iff_unit_isIso`, `isCoextensive_iff_left_and_right`, `isCoextensive_iff_forall_coextensivityAt`, `isCoextensive_iff_finitaryExtensive_op`, `isCoextensive_iff_coextensivityAt_of_isInitial`, `isCoextensive_iff_coDisjoint_and_coUniversal`, `mono_prod_map_iff` |
| `Papers/arxiv_2104_12188/DiagonalisingTerms.lean` | §2 motivating `CSemiRing` decomposition (`lines 239–275`), Proposition 2.1 (``, `lines 277–281`) | `commSemiringVariety`, `models_commSemiringVariety_iff`, `CosetSemiring`, `cosetProdEquiv`, `isPushout_commSemiring_coset_left`, `isPushout_commSemiring_coset_right`, `isRightCoextensive_commSemiringVariety`, `hasCoDisjointProducts_iff_nonempty_closedTerm` |
| `Papers/arxiv_2104_12188/ProductCongruences.lean` | §2 (`line 275`), Diagram 6 (`lines 285–310`), Proposition 2.2 (``, `lines 312–326`), Proposition 2.3 (``, `lines 328–382`), Proposition 3.3 (``, `lines 624–640`) | `isCoextensive_commSemiringVariety`, `isPushout_diagramSix_left`, `isPushout_diagramSix_right`, `hasDiagonalisingTerm_of_isCoextensive`, `isIso_etaHom_iff_bijective_deltaMap`, `isLeftCoextensive_of_hasDiagonalisingTerm`, `exists_reflexiveHomRel_prod_decomp`, `exists_congruence_prod_decomp`, `coextensivityForHom_of_surjective`, `diagonalisingTerm_properties` |
| `Papers/arxiv_2104_12188/FreeAlgebraQuotient.lean` | Proposition 2.4 (``, `lines 384–434`), Proposition 2.5 (``, `lines 438–463`), Proposition 2.6 (``, `lines 467–484`) | `isCoextensive_iff_forall_isIso_etaHom`, `isCoextensive_iff_deltaMap_hom_and_diag`, `propSixRel`, `propSixCongruence`, `propSixQuotient`, `diagramSixIsoPropSix` |
| `Papers/arxiv_2104_12188/SyntacticCharacterization.lean` | Theorem 2.7 (``, `lines 489–525`) & `CSemiRing` witness | `VarietySatisfiesEq`, `diagStepTerm`, `TermChainRel`, `propSixCongruence_iff_termChainRel`, `isCoextensive_iff_syntactic_characterization`, `isCoextensive_iff_syntactic_characterization_terms`, `syntacticCharacterization_commSemiringVariety` |
| `Papers/arxiv_2104_12188/RightCoextensiveVariety.lean` | Proposition 2.8 (``, `lines 561–586`) | `isRightCoextensive_and_not_isCoextensive_iff`, `isRightCoextensive_and_not_isCoextensive_iff_subsingleton_models`, `subsingletonEmptyVariety`, `isRightCoextensive_and_not_isCoextensive_subsingletonEmptyVariety` |
| `Papers/arxiv_2104_12188/BoundedLattices.lean` | Definition 3.1 (``, `lines 597–610`), Proposition 3.2 (``, `lines 613–620`), §3 `Lat` & `DLat` (`line 622`) | `latticeVariety`, `models_latticeVariety_iff`, `latticeDiagonalisingTerm`, `satisfiesDiagonalisingTerm_latticeVariety`, `hasDiagonalisingTerm_latticeVariety`, `latticeDiagonalisingTerm_literal_erratum_counterexample`, `not_isCoextensive_latticeVariety`, `distribLatticeVariety`, `distribLatticeToCommSemiringFunctor`, `isCoextensive_distribLatticeVariety` |
| `Papers/arxiv_2104_12188/InternalRelations.lean` | Definition 3.4 (``, `lines 644–652`), Proposition 3.6 (``, `lines 689–692`), Corollary 3.7 (``, `lines 696–697`), Corollary 3.8 (``, `lines 702–703`) | `jointlyMono₂_iff_mono_lift`, `mono_iff_jointlyMono₂_fst_snd`, `defRelation_literal_erratum_counterexample`, `RRel`, `RRelObj`, `RelObj`, `SPRRelObj`, `rrelProdRestrictFunctor_isEquivalence_of_isCoextensive`, `rrelObjProdRestrictFunctor_isEquivalence_of_isCoextensive`, `sprRelRestrictFunctor_isEquivalence_of_isCoextensive` |
| `Papers/arxiv_2104_12188/CategoricalDiagonalising.lean` | Proposition 3.9 (``, `lines 707–755`) | `hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor`, `hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctorInitial`, `sprRelRestrictFunctor_isEquivalence_commSemiringVariety`, `not_forall_isEquivalence_sprRelRestrictFunctor_subsingletonEmptyVariety` |
