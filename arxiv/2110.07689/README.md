# First-Order Modal $\xi$-Calculus: On the Aspects of Application and Bisimulation

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Xinyu Wang, *First-Order Modal $\xi$-Calculus: On the Aspects of Application and Bisimulation* (`arXiv:2110.07689v4`, updated 2023-01-16), in Lean 4 inside `namespace Papers.arxiv_2110_07689`.

## Formalization Notes

**Paper**: Xinyu Wang, *First-Order Modal $\xi$-Calculus: On the Aspects of Application and Bisimulation*, `arXiv:2110.07689v4` (https://arxiv.org/abs/2110.07689, updated 2023-01-16).

None.

## Source & Attribution

- **Title**: *First-Order Modal $\xi$-Calculus: On the Aspects of Application and Bisimulation*
- **Author(s)**: Xinyu Wang
- **Copyright**: Copyright © 2021 Xinyu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.07689 (`arXiv:2110.07689v4`, submitted 2021-10-14, updated 2023-01-16); arXiv cs.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, example, lemma, and theorem of `arXiv:2110.07689v4` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no unproved conjecture or preprint hypotheses.

### Mathematical Representation Notes

- **Signature generality**: While Definition 1 assumes countable sets of propositional letters $\mathbf{P}$ and constant symbols $\mathbf{C}$, all syntax, semantics, bisimulation, and Hennessy–Milner theorems are formalized universe-polymorphically over arbitrary types `(P : Type u)` and `(C : Type v)`, with `ℕ`-indexed model and formula variables.
- **Genealogical Kripke models**: Definition 6 defines a genealogical Kripke model recursively under standard Lean axioms so that each model $\mathcal{M}$ carries a set $N_{\mathcal{M}}$ of child models, ruling out infinite downward chains by Foundation. In Lean's type theory, `GenealogicalKripkeModel P C World` is an inductive family where children are indexed by a type `Child : Type w` with world carriers `childWorld : Child → Type w` and child structures `child : ∀ i : Child, GenealogicalKripkeModel P C (childWorld i)`, bundled with its world carrier as `KripkeModel P C`. This directly mirrors Aczel-style inductive set trees in dependent type theory, accommodates distinct child process instances sharing isomorphic state spaces (as in Section 3's concurrent process diagrams), and guarantees well-foundedness of `ChildRel` (`wellFounded_childRel`, `no_infinite_descending_chain`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2110_07689/Syntax.lean` | Section 2 BNF syntax (`Formula`), derived connectives, free/bound model and formula variables (`freeModelVars`, `boundModelVars`, `freeFormulaVars`, `boundFormulaVars`), Example 3 binding checks, subformula relation (`IsSubformula`), sentence conditions and decidable checker (`IsSentence`, `checkSentence`), and expanded-language syntax (`IsExpandedSentence`, `eraseExpandedConsts`). |
| `Papers/arxiv_2110_07689/Semantics.lean` | Section 2 genealogical Kripke models (`GenealogicalKripkeModel`, `KripkeModel`), Theorem 7 well-foundedness and absence of infinite downward chains (`wellFounded_childRel`, `no_infinite_descending_chain`), variable environments (`ModelEnv`, `FormulaEnv`), Definition 10 recursive semantics (`eval`, `Models`), Theorem 12 well-definedness and uniqueness (`EvalOK`, `IsSemanticValuation`, `semantics_wellDefined`), and Section 4 image-finiteness (`IsImageFinite`). |
| `Papers/arxiv_2110_07689/Examples.lean` | Section 3 concurrent process diagrams (`deDictoDeReModel`, `deadlockModel`, `hierarchyModel` with reflexive-transitive horizontal accessibility) and general validity/characterization theorems for the three advanced $\xi$-sentences (`models_wellFoundedXi`, `models_spreadFormula_iff`, `models_zombieCleanupFormula_iff`). |
| `Papers/arxiv_2110_07689/Bisimulation.lean` | Section 4 pointed genealogical Kripke models (`PointedKripkeModel`), Definition 19 bisimilarity and bundled bisimulations (`Bisimilar`, `Bisimulation`), reflexivity and symmetry, and Theorem 21 bisimulation invariance (`bisimulation_invariance`, `PointedKripkeModel.bisimulation_invariance`). |
| `Papers/arxiv_2110_07689/HennessyMilner.lean` | Section 4 modal equivalence (`ModalEquiv`, `ExpandedModalEquiv`), diagram-style constant expansion (`expandLeft`, `expandRight`), Lemma 23 expansion lemma (`hennessyMilner_expansion`), Theorem 24 Hennessy–Milner completeness (`hennessyMilner`, `bisimilar_iff_modalEquiv_of_isImageFinite`), and sharpness counterexample without image-finiteness (`exists_modalEquiv_not_bisimilar` via `PaperLib.Logic.Modal.Saturation`). |

## Main Formalized Results

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Definition 1 | `Formula`, `Formula.bot`, `Formula.or`, `Formula.imp`, `Formula.dia`, `Formula.ex` |
| Definition 2 & Example 3 | `Formula.freeModelVars`, `Formula.boundModelVars`, `Formula.freeFormulaVars`, `Formula.boundFormulaVars`, `Formula.example_bound_*` |
| Definition 4 | `Formula.IsSubformula`, `Formula.IsEvaluable`, `Formula.IsSentence`, `Formula.checkSentence_eq_true_iff` |
| Definition 6 | `GenealogicalKripkeModel`, `KripkeModel` |
| Theorem 7 | `ChildRel`, `wellFounded_childRel`, `no_self_child`, `no_infinite_descending_chain` |
| Definition 9 & Definition 10 | `ModelEnv`, `FormulaEnv`, `eval`, `Models`, `eval_neg_queryConst_neg` |
| Theorem 12 | `EvalOK`, `Formula.IsSentence.evalOK`, `IsSemanticValuation`, `isSemanticValuation_eval`, `isSemanticValuation_unique`, `semantics_wellDefined` |
| Section 3 Examples (Examples 13, 14, 16, 17) | `models_deDictoDeRe`, `models_deadlock`, `models_hierarchy`, `models_wellFoundedXi`, `models_spreadFormula_iff`, `models_zombieCleanupFormula_iff` |
| Definition 18 & Definition 19 | `PointedKripkeModel`, `Bisimilar`, `Bisimulation`, `bisimilar_iff` |
| Theorem 21 | `eval_iff_of_bisimulation`, `bisimulation_invariance`, `PointedKripkeModel.bisimulation_invariance` |
| Definition 22 (Image-Finite Model) | `IsImageFinite`, `IsImageFinite.relIter_finite` |
| Lemma 23 | `expandLeft`, `expandRight`, `hennessyMilner_expansion` |
| Theorem 24 (Hennessy–Milner) | `hennessyMilner`, `bisimilar_iff_modalEquiv_of_isImageFinite`, `PointedKripkeModel.bisimilar_iff_modalEquiv_of_isImageFinite` |
