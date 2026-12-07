# Constructing Initial Algebras Using Inflationary Iteration (`arXiv:2105.03252`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Andrew M. Pitts and S. C. Steenkamp, *"Constructing Initial Algebras Using Inflationary Iteration"* (`arXiv:2105.03252`, EPTCS 372, 2022, pp. 88–102).

None.

## Source & Attribution

- **Title**: *Constructing Initial Algebras Using Inflationary Iteration*
- **Author(s)**: Andrew M. Pitts, S. C. Steenkamp
- **Copyright**: Copyright © 2021 Andrew M. Pitts, S. C. Steenkamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03252 (`arXiv:2105.03252v3`); DOI: https://doi.org/10.4204/EPTCS.372.7; EPTCS 372, 2022, pp. 88-102
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, and examples from the compiled LaTeX source of `arXiv:2105.03252` (published in
EPTCS 372, 2022, pp. 88–102), proved in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

Where the paper works in constructive logic extended by the Weakly Initial Set of Covers axiom
(WISC), results that rely on WISC (`isSigmaSized_family_of_wisc`, `isSized_colimit`,
`exists_uniform_isWiscFor`, `isSized_prodFunctor`, `isSized_piObj`, `isSized_limit`,
`isSized_symContainerFunctor`, `hasInitial_symContainerAlgebra`) take `Set.WiscAxiom.{u, u + 1}`
as an explicit hypothesis and carry out the paper's WISC-based proofs faithfully; classically,
`Set.wiscAxiom_of_classical` derives `Set.WiscAxiom` under standard Lean axioms. For Corollary 4.11
(parameterized initial algebras $\mu Y. F(X, Y)$), the uniform-signature proof via
`isSigmaSized_colimit` does not require WISC or cocompleteness of the parameter category, so
`isSigmaSized_paramMuFunctor` and `exists_paramMuFunctor_of_isSized` strictly generalize the
stated hypotheses.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2105_03252`, re-exported by
[`Papers/arxiv_2105_03252.lean`](Papers/arxiv_2105_03252/):

- [`Size.lean`](Papers/arxiv_2105_03252/Size.lean) — Section 3 (``, ``,
  ``, ``, ``, ``): small thin
  semi-categories (`SizeCat`, `SemiDiagram`), constructive sizes (`Size`), natural-number and
  limit-ordinal sizes (`natSize`, `ordinalSize`, `isSize_Iio_ordinal_iff`), unique well-founded
  recursion (`Size.wfRec`), initial-segment subsizes (`Subsize`), and connecting colimit maps
  (`subcolimMap`).
- [`OrdinalIteration.lean`](Papers/arxiv_2105_03252/OrdinalIteration.lean) — Section 1 (``,
  ``, Theorem 1.1): Adámek's classical transfinite ordinal iteration
  (`ordinalIter`, `ordinalLink`) and initial-algebra theorems (`adamek_initialAlgebra_of_isIso`,
  `isIso_ordinalLink_of_preservesColimit`, `adamek_initialAlgebra_of_preservesColimit`).
- [`InflationaryIteration.lean`](Papers/arxiv_2105_03252/InflationaryIteration.lean) — Section 3 (``,
  ``, ``, ``,
  ``) and Section 5: existence and uniqueness of inflationary iterations
  (`IsInflationaryIteration`, `inflIter`), initial algebras via inflationary iteration
  (`inflIterAlgebra`, `isInitial_inflIterAlgebra`), free `F`-algebras left adjoint to the
  forgetful functor (`freeAlgebraFunctor`, `freeAlgebraAdjunction`), and dual terminal coalgebras
  via deflationary iteration in `Cᵒᵖ` (`deflIterCoalgebra`, `isTerminal_deflIterCoalgebra`).
- [`SizedFunctors.lean`](Papers/arxiv_2105_03252/SizedFunctors.lean) — Section 4 (``,
  ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``): signatures and `S`-filtered sizes, Taylor–Shulman plump sizes (`plumpSize`),
  sized functors and closure properties, and WISC-based uniform bounding, colimit closure, and
  uniform WISC families.
- [`SizedInitialAlgebras.lean`](Papers/arxiv_2105_03252/SizedInitialAlgebras.lean) — Section 4 (``,
  ``): initial algebras for sized endofunctors (`sizedInitialAlgebra`,
  `isInitial_sizedInitialAlgebra`, `hasInitial_algebra_of_isSized`), parameterized fixpoint
  functors `μ Y. F(X, Y)` (`paramMuFunctor`, `isInitial_paramMuAlgebra`,
  `isSigmaSized_paramMuFunctor`, `exists_paramMuFunctor_of_isSized`), and concrete list-functor
  instantiations on `Type u`.
- [`ProductsAndContainers.lean`](Papers/arxiv_2105_03252/ProductsAndContainers.lean) — Section 4 (equalizers,
  ``, ``): equalizers, small products via the double-cover
  WISC construction, and arbitrary small limits of `Type u`-valued sized functors
  (`isSized_equalizer`, `isSized_prodFunctor`, `isSized_piObj`, `isSized_limit`), plus Gylterud's
  symmetric containers (`symContainerFunctor`, `isSized_symContainerFunctor`,
  `hasInitial_symContainerAlgebra`) and an explicit unordered-pair container witness.

### Shared Library Modules

- `PaperLib.Data.W.PlumpOrder` (`PaperLib/Data/W/PlumpOrder.lean`): mutually inductive
  plump orderings `WType.PlumpLt` and `WType.PlumpLe`, preorder laws, and constructive
  well-foundedness `WType.wellFounded_plumpLt` on Martin-Löf well-founded trees `WType`.
- `PaperLib.SetTheory.Cardinal.Wisc` (`PaperLib/SetTheory/Cardinal/Wisc.lean`): two-universe
  Weakly Initial Set of Covers predicate `Set.IsWiscFor`, the axiom `Set.WiscAxiom`, structural
  closure lemmas, constructive finite witnesses, classical derivation `Set.wiscAxiom_of_classical`,
  and sharpness obstructions.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build PaperLib.Data.W.PlumpOrder PaperLib.SetTheory.Cardinal.Wisc
lake exe runLinter --no-build PaperLib.Data.W.PlumpOrder PaperLib.SetTheory.Cardinal.Wisc
lake exe module-system 'Papers.arxiv_2105_03252' PaperLib.Data.W.PlumpOrder PaperLib.SetTheory.Cardinal.Wisc
lake exe axioms --module 'Papers.arxiv_2105_03252'
```
