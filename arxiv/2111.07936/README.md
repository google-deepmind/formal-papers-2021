# Birkhoff's Completeness Theorem for Multi-Sorted Algebras (`arXiv:2111.07936`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Andreas Abel, *"Birkhoff's Completeness Theorem for Multi-Sorted Algebras Formalized in Agda"* (`arXiv:2111.07936`, 2021), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Birkhoff's Completeness Theorem for Multi-Sorted Algebras Formalized in Agda*
- **Author(s)**: Andreas Abel
- **Copyright**: Copyright © 2021 Andreas Abel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07936 (`arXiv:2111.07936v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the full universe-polymorphic, infinitary-arity development of multi-sorted universal algebra via indexed containers from `arXiv:2111.07936`:

1. **Indexed containers, models, terms, and derivations** (`Papers/arxiv_2111_07936/Defs.lean`): Heterogeneous indexed containers (`IndexedContainer`), their extensions on families of types (`IndexedContainer.Ext`) and families of setoids (`IndexedContainer.extSetoid`), indexed W-types (`IndexedW`), multi-sorted signatures (`Signature`), set models (`SetModel`), setoid models (`SetoidModel`), free-monad variable extensions (`IndexedContainer.addVars`), intrinsically typed open terms (`Tm`), parallel substitutions (`Sub`, `Tm.subst`), equations (`Equation`), and the inductive equational derivation calculus (`Derives`).
2. **Term semantics and soundness** (`Papers/arxiv_2111_07936/Semantics.lean`): Environment setoids (`SetoidModel.envSetoid`), term interpretation as congruence-preserving `RelHom` morphisms (`SetoidModel.eval`), semantic equality (`SetoidModel.Equal`) and its equivalence relation (`SetoidModel.equal_equivalence`), substitution evaluation (`SetoidModel.evalSub`), the substitution lemma (`SetoidModel.eval_subst`), satisfaction (`SetoidModel.Satisfies`), semantic entailment (`Entails`), and soundness (`sound`, `derives_implies_entails`).
3. **Universal term model and Birkhoff's completeness theorem** (`Papers/arxiv_2111_07936/Completeness.lean`): The term setoid (`tmSetoid`), term-model operator interpretation (`tmInterp`), universal term model (`termModel`), identity substitution (`idSub`), identity and evaluation lemmas (`subst_idSub`, `eval_termModel`), validity of the axioms in the term model (`termModel_satisfies`), Birkhoff's completeness theorem (`completeness`), universe-lifted completeness (`completeness_ulift`), and full soundness-and-completeness equivalence (`entails_iff_derives_tm`, `entails_iff_derives`).
4. **Set-model quotient completeness and concrete witnesses** (`Papers/arxiv_2111_07936/SetModels.lean`): Bridge between `SetModel` and `SetoidModel` via discrete setoids (`SetModel.toSetoidModel`) and arbitrary-arity quotients (`SetoidModel.toQuotientSetModel`), yielding soundness and Birkhoff's completeness for ordinary multi-sorted set algebras (`SetModel.sound`, `SetModel.completeness`, `SetModel.entails_iff_derives`), together with non-degenerate concrete multi-sorted (`monoidAction_witness`) and infinitary-arity (`infinitary_completeness_witness`) witnesses.

## Source-to-Lean Correspondence

| Paper section | Source concept / result | Lean 4 declaration (`namespace Papers.arxiv_2111_07936`) |
| :--- | :--- | :--- |
| Section 2 | Indexed container `Op ◁ Ar / sort`, extension `⟦ C ⟧`, setoid extension `⟦ C ⟧s` | `IndexedContainer`, `IndexedContainer.Ext`, `IndexedContainer.ExtRel`, `IndexedContainer.extRel_equivalence`, `IndexedContainer.extSetoid` |
| Sections 2–3 | Indexed W-type `W`, `Signature`, `Op`, `Arity`, `sort` | `IndexedW`, `Signature`, `Signature.Op`, `Signature.Arity`, `Signature.argSort` |
| Section 3.1 | `SetModel`, `SetoidModel` | `SetModel`, `SetoidModel` |
| Section 4 | `Cxt`, `Ops+ = Ops ⋆C Var`, `Tm`, `var'`, `var`, `_•_` | `Cxt`, `IndexedContainer.addVars`, `Signature.opsWithVars`, `Tm`, `Tm.var'`, `Tm.var`, `Tm.app` |
| Section 4.1 | `Sub`, substitution `_[_]` | `Sub`, `Tm.subst` |
| Section 5 | `Env`, `⟦_⟧`, `Equal`, `isEquiv` | `SetoidModel.Env`, `SetoidModel.envSetoid`, `SetoidModel.eval`, `SetoidModel.Equal`, `SetoidModel.equal_equivalence` |
| Section 5.1 | `⟦_⟧s`, Substitution lemma `⟦ t [ σ ] ⟧ ρ ≈ ⟦ t ⟧ (⟦ σ ⟧s ρ)` | `SetoidModel.evalSub`, `SetoidModel.eval_subst` |
| Section 6 | `Eq`, `_⊨_`, semantic entailment `_⊃_` | `Equation`, `SetoidModel.Satisfies`, `Entails` |
| Section 6.1 | Derivations `E ⊢ Γ ▷ t ≡ t'` (`hyp`, `base`, `app`, `sub`, `refl`, `sym`, `trans`) | `Derives` |
| Section 6.2 | Soundness `sound` | `sound`, `derives_implies_entails` |
| Section 7.1 | `TmSetoid`, `tmInterp`, `M`, `σ₀`, `identity`, `evaluation`, `valid` | `tmSetoid`, `tmInterp`, `termModel`, `idSub`, `subst_idSub`, `eval_termModel`, `termModel_satisfies` |
| Section 7.2 | Birkhoff's completeness theorem `completeness` | `completeness`, `completeness_ulift`, `entails_iff_derives_tm`, `entails_iff_derives` |
| Section 3.1 / Section 8 extension | Quotient bridge and Birkhoff completeness for `SetModel` | `SetModel.toSetoidModel`, `SetoidModel.toQuotientSetModel`, `SetModel.entails_iff_setoid_entails`, `SetModel.completeness`, `SetModel.entails_iff_derives` |

## Formalization Notes

- **Lean 4 `Setoid` and `RelHom`**: Agda's `Setoid ℓm ℓe` carries a type-valued equivalence relation in `Set ℓe`, and `Func` bundles a map with a congruence proof. In Lean 4, we use the standard `Prop`-valued `Setoid` and Mathlib's `RelHom` (`Mathlib.Order.RelIso.Basic`), preserving full universe polymorphism across sorts (`uS`), operators (`uO`), arities (`uA`), variable contexts (`uV`), equation index sets (`uI`), and model carriers (`uM`).
- **Independent variable-context universe**: Whereas the Agda standard library's `FreeMonad` restricted variable contexts and operators to share a single universe level (Section 4), `IndexedContainer.addVars` keeps the variable universe `uV` independent of the operator universe `uO`.
- **Constructive core and classical quotient extension**: The `SetoidModel` development (`Defs.lean`, `Semantics.lean`, `Completeness.lean`) closely follows Abel's constructive argument (including the raw variable constructor `Tm.var'` and the `Derives.base` rule). In addition, `SetModels.lean` uses Lean's `Quotient` and `Quotient.out` to establish Birkhoff's soundness and completeness for ordinary multi-sorted `SetModel` algebras with propositional equality `=` and arbitrary (possibly infinitary) arities.
- No mathematical discrepancies were encountered in `arXiv:2111.07936`.

## Related formalizations

- **Original Agda formalization (Andreas Abel)** — Original Agda formalization described in arXiv:2111.07936; this Lean 4 package is an independent AI-generated formalization from the paper.
