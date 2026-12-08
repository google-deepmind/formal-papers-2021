# The Relative Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF (`arXiv:2104.12674v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Lawrence C. Paulson's paper mechanizing Gödel's proof of the relative consistency of `ZFC` from `ZF` via the constructible universe `L`. All declarations reside inside `namespace Papers.arxiv_2104_12674` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Relative Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF*
- **Author(s)**: Lawrence C. Paulson
- **Copyright**: Copyright © 2021 Lawrence C. Paulson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12674 (`arXiv:2104.12674v1`); DOI: https://doi.org/10.1112/S1461157000000449; LMS Journal of Computation and Mathematics, Volume 6, 2003, pp. 198-248
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

The formalization faithfully reproduces all four parts of Paulson's development on the canonical `ZFSet` and `ZFClass` carriers from `PaperLib.SetTheory.*`:

1. **Relativization, Class Models, and Well-Founded Recursion (§3–§4)**:
   - Relational relativization primitives (`isEmpty` through `isFiniteOrdinal`, `isOrdIsoMap`, `isRtranClosureMem`) and relativized ZF axioms (`ExtensionalityAx`, `SeparationAx`, `UpairAx`, `UnionAx`, `PowerAx`, `FoundationAx`, `ReplacementAx`, `StrongReplacementAx`).
   - Abstract model contexts `IsMTrivial` and `IsMBasic` (instantiated by `Set.univ`), elementary absoluteness (`*_abs`) and closure (`*_mem`), higher-order syntax (`isLambda`, `Relation1`, `relation1`, `Relation2`), and well-founded recursion / order-type absoluteness (`zfWellOrd`, `zfOrdertype`, `ordertype_abs`, `isWfrec`, `wfrec_abs`, `rtranclAlt`, `wfrec_nontrans_abs`).
2. **Internalized Syntax, Definable Powerset, and `L` (§5)**:
   - `ZFFormula` / `zfFormula`, `zfList`, Tarski satisfaction `zfSatisfies` / `zfSats`, `zfArity`, variable shifting `incrVar` / `incrBv` / `incrBv1`, and definable powersets `dPow` and `dPow'` (`dPow_eq_dPow'`, `dPow_eq_definablePowerset`).
   - Transfinite recursion `zfTransrec`, constructible levels `lSet`, class `lClass`, Kunen's transitivity theorem (`isTransitive_lSet`), ordinal rank `lrank`, bridges to upstream carriers (`lSet_toZFSet_eq_constructible`, `lClass_eq_constructibleClass`), and `instIsMTrivialLClass`.
3. **Reflection Theorem and Separation Instances in `L` (§6)**:
   - Club predicate `ClosedUnboundedOrd` (`IsClub`), reflection relation `Reflects` (`reflects_id`, Boolean/quantifier combinators), and Kunen's separation theorem `separation_of_reflects_sats`.
   - `@[irreducible]` internalized formulas (`emptyFm` through `ordIsoMapFm`, `lambdaFm`), verification of all 13 `IsMBasic` separation axioms in `lClass`, and `instIsMBasicLClass`.
4. **Recursive Datatypes, Satisfaction, `DPow'`, and `(V = L)^L` (§7–§8)**:
   - Domain-theoretic least fixed points (`zfLfp`, `zfBndMono`, `zfContin`), function iteration (`zfIterates`, `isIterates`), datatype contexts `IsMDatatypes` and `IsMEclose` (both instantiated on `Set.univ` and `lClass`), `isTransrec`, formula depth `zfDepth`, and `zfFormulaRec` (`formulaRec_abs`).
   - Functional/relational satisfaction `zfSatisfies`, `isSatisfies`, `IsMSatisfies`, `instIsMSatisfiesLClass`, `satisfies_abs_lClass`, `satisfiesFm`, comprehension `isCollect`, `isDPowSats`, `isDPow'`, `IsMConstructible`, `instIsMConstructibleLClass`, `lSet_abs_lClass`, and Paulson's main theorem **`constructible_lClass`** (`(V = L)^L`).
   - Direct bridges `isInnerModel_lClass` connecting `lClass` to `ZFClass.IsInnerModel`.
5. **The Axiom of Choice under `V = L` (§9)**:
   - Well-ordering of finite lists (`rlist`, `zfWellOrd_rlist`), Gödel numbering of formulas (`zfEnum`, `IsNatTimesNat`, `cantorPairZF`), induced well-ordering `dPowR` of `dPow A`, limit-stage ordering `rlimit`, and transfinite well-ordering `lR fn i` (`zfWellOrd_lR`, `exists_wellOrd_lSet`).
   - `VEqualsL` (`∀ x, x ∈ lClass`), **`vEqualsL_implies_wellOrd`** (`∃ r, zfWellOrd x r`), **`vEqualsL_implies_satisfiesChoice`** (`ZFClass.SatisfiesChoice Set.univ`), and the equivalence `vEqualsL_iff_constructibleClass_eq_univ`.

**Axiom & Scope Note**: Every result is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized megatheorems and zero `sorry`s. In keeping with Paulson §6 and §10, first-order separation inside `IsMBasic`–`IsMConstructible` is stated schematically over the concrete separation and strong-replacement instances needed for absoluteness, while `isInnerModel_lClass` also establishes full inner-model satisfaction (`ZFClass.IsZFModel` and `ZFClass.IsInnerModel`) via `ZFSet.isInnerModel_constructibleClass`. As noted in Paulson §2.4 and §10, the metatheoretic step concluding `Con(ZF) → Con(ZFL)` / `Con(ZFC)` from the object-theory proofs lies outside `ZF` itself (and is replaced by explicit model/theorem statements in Lean).

## Module Map

- [`Papers/arxiv_2104_12674/Relativization.lean`](Papers/arxiv_2104_12674/Relativization.lean) (§3.1–§3.4): Relational primitives, ZF axiom predicates, `IsMTrivial`, `IsMBasic`, and `RelativeHierarchy` bridges.
- [`Papers/arxiv_2104_12674/AbsolutenessBasics.lean`](Papers/arxiv_2104_12674/AbsolutenessBasics.lean) (§3.5–§3.7, §6.3): `IsMTrivial`/`IsMBasic` absoluteness and closure, `instIsMBasicUniv`, `isLambda`, `Relation1`, `relation1`, `Relation2`.
- [`Papers/arxiv_2104_12674/WellFoundedRec.lean`](Papers/arxiv_2104_12674/WellFoundedRec.lean) (§4.1–§4.3): Well-orderings, order types, `isRecfun`, `isWfrec`, `wfrec_abs`, `rtranclAlt`, and `wfrec_nontrans_abs`.
- [`Papers/arxiv_2104_12674/FormulaSyntax.lean`](Papers/arxiv_2104_12674/FormulaSyntax.lean) (§5.1–§5.4, §7.6): `ZFFormula`, `zfList`, `zfFormula`, `zfDepth`, `zfSatisfies`, `zfSats`, `zfArity`, `incrBv`, `incrBv1`.
- [`Papers/arxiv_2104_12674/ConstructibleUniverse.lean`](Papers/arxiv_2104_12674/ConstructibleUniverse.lean) (§5.5–§5.9): `dPow`, `ordinalFm`, `zfTransrec`, `lSet`, `lClass`, `dPow'`, `lrank`, `instIsMTrivialLClass`, and bridges to `ZFSet.constructible` / `ZFSet.constructibleClass`.
- [`Papers/arxiv_2104_12674/ReflectionAndComprehension.lean`](Papers/arxiv_2104_12674/ReflectionAndComprehension.lean) (§6): `ClosedUnboundedOrd`, `Reflects`, reflection combinators, internalized formulas, and `instIsMBasicLClass`.
- [`Papers/arxiv_2104_12674/DatatypeAbsoluteness.lean`](Papers/arxiv_2104_12674/DatatypeAbsoluteness.lean) (§7): Domain theory, `isIterates`, `IsMDatatypes`, `IsMEclose`, `isTransrec`, `isDepth`, `zfFormulaRec`, and `formulaRec_abs`.
- [`Papers/arxiv_2104_12674/RecursionFormulasInL.lean`](Papers/arxiv_2104_12674/RecursionFormulasInL.lean) (§7): `Tracks1/2/3`, internalized basic/datatype/iteration/wfrec formulas, and generic `strongReplacement_of_reflects_sats` / `wfrecReplacement_lClass` / `iteratesReplacement_lClass`.
- [`Papers/arxiv_2104_12674/DatatypeModelsInL.lean`](Papers/arxiv_2104_12674/DatatypeModelsInL.lean) (§7.3–§7.5): `instIsMDatatypesLClass`, `instIsMEcloseLClass`, `nthFm`, `memEcloseFm`, `ecloseFm`, `isTransrecFm`, and `transrecReplacement_lClass`.
- [`Papers/arxiv_2104_12674/SatisfiesAbsoluteness.lean`](Papers/arxiv_2104_12674/SatisfiesAbsoluteness.lean) (§8.1–§8.3): `isBoolOfO`, `isCons`, `formulaCaseFm`, `isFormulaRecFm`, `isSatisfies`, `IsMSatisfies`, `instIsMSatisfiesLClass`, `satisfies_abs_lClass`, and `satisfiesFm`.
- [`Papers/arxiv_2104_12674/DPowAbsoluteness.lean`](Papers/arxiv_2104_12674/DPowAbsoluteness.lean) (§8.3): `isCollect`, `isDPowSats`, `dPowSats_abs`, `dPowSatsSep_lClass`, `isDPow'Elem`, `isDPow'`, `dPow'Rep_lClass`, and `dPow'Fm`.
- [`Papers/arxiv_2104_12674/AbsolutenessOfL.lean`](Papers/arxiv_2104_12674/AbsolutenessOfL.lean) (§8.4): `isLsetBody`, `isLset`, `IsMConstructible`, `lSet_mem`, `lSet_abs`, `instIsMConstructibleLClass`, `constructible`, `constructible_lClass`, `vEqualsL_rel_lClass`, and `isInnerModel_lClass`.
- [`Papers/arxiv_2104_12674/AxiomOfChoiceInL.lean`](Papers/arxiv_2104_12674/AxiomOfChoiceInL.lean) (§9): `rlist`, `zfEnum`, `cantorPairZF`, `dPowR`, `rlimit`, `lR`, `VEqualsL`, `vEqualsL_implies_wellOrd`, `vEqualsL_implies_satisfiesChoice`, and `satisfiesChoice_of_constructibleClass_eq_univ`.
- [`Papers/arxiv_2104_12674.lean`](Papers/arxiv_2104_12674/): Umbrella export module.
- [Formalization Notes](#formalization-notes): Errata report (`None.`).

## Formalization Notes

**Paper**: Lawrence C. Paulson, *"The Relative Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF"*, LMS Journal of Computation and Mathematics, Volume 6, 2003, pp. 198–248 (`arXiv:2104.12674`, version `arXiv:2104.12674v1`, DOI: https://doi.org/10.1112/S1461157000000449).

## Related formalizations

- **Original Isabelle/AFP formalization (Lawrence C. Paulson)** — Original Isabelle/AFP formalization described in arXiv:2104.12674; this Lean 4 package is an independent AI-generated formalization from the paper.
