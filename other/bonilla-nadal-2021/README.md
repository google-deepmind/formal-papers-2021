# Dependent Typing through Closed Cartesian Categories (Chapter 5)

This package formalizes **Chapter 5** of Pedro Bonilla Nadal, *"Dependent Typing through Closed Cartesian Categories"* in Lean 4. It builds directly on Mathlib's canonical `CategoryTheory` library and `PaperLib` (`CategoryWithFamilies`, `LocallyCartesianClosed`, and `BeckChevalley`) with zero custom category structures and zero `sorry` under standard Lean axioms.

## Source & Attribution

- **Title:** *Dependent Typing through Closed Cartesian Categories* (Chapter 5, Sections 5.1–5.4)
- **Author:** Pedro Bonilla Nadal (author participated in this formalization)
- **Venue:** Master's Thesis, Universidad Autónoma de Madrid, September 2021
- **Source repository:** <https://github.com/pedrobn23/Master-thesis> (branch `main`, publicly accessible)
- **Source license:** `Apache-2.0` (<https://www.apache.org/licenses/LICENSE-2.0>)
- **Formalization license:** `Apache-2.0` (see [`LICENSE`](LICENSE))
- **Attribution notice:** Copyright (c) 2026 Pedro Bonilla Nadal. Derived from Chapter 5 of the thesis above under the Apache License, Version 2.0.

### Classical References

- R. A. G. Seely, *Locally cartesian closed categories and type theory*, Math. Proc. Cambridge Philos. Soc. **95** (1984), 33–48, <https://doi.org/10.1017/S0305004100061284>.
- M. Hofmann, *On the interpretation of type theory in locally cartesian closed categories*, in *Computer Science Logic (CSL '94)*, Lecture Notes in Computer Science **933**, Springer, Berlin, 1995, pp. 427–441, <https://doi.org/10.1007/BFb0022273>.
- P. Dybjer, *Internal type theory*, in *Types for Proofs and Programs*, Lecture Notes in Computer Science **1158**, Springer, Berlin, 1996, pp. 120–134, <https://doi.org/10.1007/3-540-61780-9_66>.
- P. Clairambault and P. Dybjer, *The biequivalence of locally cartesian closed categories and Martin-Löf type theories*, Math. Structures Comput. Sci. **24** (2014), no. 6, e240606, <https://doi.org/10.1017/S0960129513000881>.

## Main Results

All declarations live in `namespace Papers.bonilla_nadal_2021` (7 modules, 7,749 lines total).

| Source Result | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| §5.1 Defs. 5.1.1–5.1.4 (Extensional MLTT, `J`, enlargement) | `DemExtCwF`, `DemExtCwF.J`, `DemExtCwF.J_refl`, `DemExtCwF.enlargeTy`, `DemExtCwF.CtxTel.enlargeIso` | `MLTT.lean` |
| §5.2 Defs. 5.2.1–5.2.5 (LCCC, indexed cat., hyperdoctrine) | `LCCC`, `LCCFun`, `LCCEquiv`, `IndexedCategory`, `selfIndexed`, `CatHyperdoctrine`, `frobeniusIffExpComparison` | `LCCC.lean` |
| §5.2 Prop. 5.2.1 (Reflective limits and colimits) | `prop521CreatesLimits`, `prop521_hasLimits`, `prop521_hasColimits` | `Sec2Hyperdoctrine.lean` |
| §5.2 Thm. 5.2.2 (Freyd's / Day's reflection theorem) | `thm522_preservesBinaryProducts_iff_exponentialIdeal`, `thm522CartesianClosedOfReflective` | `Sec2Hyperdoctrine.lean` |
| §5.2 Cor. 5.2.2.1 (`Over.forget` limits, colimits, monos) | `cor5221CreatesColimits`, `cor5221CreatesConnectedLimits`, `cor5221CreatesPullbacks`, `cor5221CreatesEqualizers`, `cor5221_mono_iff` | `Sec2Hyperdoctrine.lean` |
| §5.2 Props. 5.2.2–5.2.3 (Slice adjoint triples `σ_b ⊣ ×_b ⊣ Π_b`) | `prop522ForgetAdjStar`, `prop522ForgetAdjToOver`, `prop522IteratedSliceEquiv`, `prop523ToOverSectionsAdj`, `prop523_monoidalClosed_iff_forall_isLeftAdjoint_toOver` | `Sec2Hyperdoctrine.lean` |
| §5.2 Thm. 5.2.1 & Def. 5.2.6 (`LCCC ↔ Hyperdoctrine`) | `selfHyperdoctrine`, `catHyperdoctrineOfIndexedEquiv`, `thm521_lcc_iff_hyperdoctrine`, `thm521_forall_monoidalClosed_over_iff_hyperdoctrine` | `Sec2Hyperdoctrine.lean` |
| §5.3 Defs. 5.3.1–5.3.2 & Props. 5.3.1–5.3.4 (`C(M)`, `P(M)`) | `FiberCat`, `ClosedObj`, `PMObj`, `closedEquivBase`, `prop531CartesianMonoidal`, `instHasFiniteLimitsClosedObj`, `prop533MonoidalClosed`, `pmIndexed`, `prop534MonoidalClosed` | `MLTT.lean`, `SyntacticLCC.lean` |
| §5.3 Prop. 5.3.5 (`C(M)/a ≌ P(M)(a)`) | `seelyPhi`, `seelyPsi`, `prop535Equiv`, `seelyPsiPullbackIso` | `SyntacticLCC.lean` |
| §5.3 Thm. 5.3.3 (`C(M)` is locally Cartesian closed) | `overMonoidalClosedClosedObj`, `expMorphClosedObj`, `isLocallyCartesianClosed_closedObj`, `cmLCCC` | `SyntacticLCC.lean` |
| §5.4 Prop. 5.4.4 (Internal language `M(C)` via Hofmann splitting) | `SplitTy`, `SplitTm`, `internalLang`, `splitFiberEquivOver`, `internalLangClosedEquiv` | `InternalLanguage.lean` |
| §5.4 Defs. 5.4.1–5.4.5 & Prop. 5.4.1 (Interpretations & soundness) | `Interp`, `InterpCat`, `MLHom`, `canonicalInterp`, `Interp.sound_congr`, `Interp.unit_eta_sound`, `Interp.reflection_sound`, `Interp.pi_lam_sound`, `synPi_isDepProd` | `Interpretation.lean` |
| §5.4 Props. 5.4.2–5.4.3 (`Int(M, C) ≌ LCCFun(C(M), C)`) | `prop542`, `prop543Equiv`, `prop543EquivNatural`, `prop543ML` | `Interpretation.lean` |
| §5.4 Thm. 5.4.1 (`C(M(C)) ≌ C`) | `thm541`, `thm541FunEquiv`, `thm541FunEquivNatural`, `thm541InterpEquiv`, `thm541InterpEquivNatural` | `SeelyEquivalence.lean` |
| §5.4 Thm. 5.4.2 (`M ≃ M(C(M))` & interpretation equivalence) | `DemExtCwFEquiv`, `thm542CwFEquiv`, `thm542IntEquiv`, `thm542IntEquivNatural`, `thm542LCCEquiv` | `SeelyEquivalence.lean` |
| Concrete models & non-well-pointedness witness | `typeLCCC`, `boolLCCC`, `setOverBoolLCCC`, `internalLang_setOverBool_not_wellPointed`, `internalLang_setOverBool_arr_not_equiv_fun`, `seely_nonvacuity_models` | `SeelyEquivalence.lean` |

## Structure

All modules live under `Papers/bonilla_nadal_2021/` in `namespace Papers.bonilla_nadal_2021`, opt into the Lean 4 `module` system, and reuse Mathlib `CategoryTheory` (`Category`, `Functor`, `NatIso`, `Equivalence`, `Adjunction`, `Over`, `Reflective`, `Limits.HasFiniteLimits`, `Limits.HasPullbacks`, `CartesianMonoidalCategory`, `MonoidalClosed`, `ChosenPullbacks`, `ExponentiableMorphism`) together with `PaperLib`:

- `LCCC.lean`: Bundled Mathlib locally Cartesian closed categories (`LCCC`, `IsDepProd`, `LCCFun`, `LCCFunCat`, `LCCEquiv`), pseudo indexed categories (`IndexedCategory`, `selfIndexed`), CCC-fibered hyperdoctrines (`CatHyperdoctrine`), and Frobenius reciprocity helpers (`frobeniusIffExpComparison`, `isIso_frobeniusMorphism_pullback`) wrapping `Mathlib.CategoryTheory.Monoidal.Closed.Functor` and `PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over`.
- `MLTT.lean`: Democratic extensional Martin-Löf type theories (`DemExtCwF`) over an arbitrary Mathlib `Category` via `PaperLib.CategoryTheory.CategoryWithFamilies`, with strict `1`, `Σ`, `Π`, extensional `I` (`J`, `J_refl`, enlargement `enlargeTy` / `CtxTel.enlargeIso`), Cartesian closed fiber categories (`FiberCat`), `ClosedObj`, `PMObj`, and `closedEquivBase`.
- `Sec2Hyperdoctrine.lean`: Section 5.2 results on Mathlib categories (`prop521_*`, `thm522_*`, `cor5221_*`, `prop522*`, `prop523*`, `catHyperdoctrineOfIndexedEquiv`, `thm521_lcc_iff_hyperdoctrine`).
- `SyntacticLCC.lean`: Section 5.3 syntactic LCCC `C(M)` (`prop531CartesianMonoidal`, `instChosenPullbacksClosedObj`, `instHasFiniteLimitsClosedObj`, `prop533MonoidalClosed`, `pmIndexed`, `prop534MonoidalClosed`, `prop535Equiv`, `isLocallyCartesianClosed_closedObj`, `cmLCCC`).
- `InternalLanguage.lean`: Section 5.4 internal language of an arbitrary Mathlib `LCCC` via Hofmann's right-adjoint splitting (`SplitTy`, `SplitTm`, `internalLang`, `splitFiberEquivOver`, `internalLangClosedEquiv`) built through `CategoryWithFamilies.ofDybjer`.
- `Interpretation.lean`: Interpretations of extensional MLTT in arbitrary Mathlib LCCCs (`Interp`, `InterpCat`, `MLHom`, `canonicalInterp`), soundness theorems, `synPi_isDepProd`, and universal property (`prop542`, `prop543Equiv`, `prop543ML`).
- `SeelyEquivalence.lean`: Seely / Clairambault–Dybjer equivalence (`thm541`, `DemExtCwFEquiv`, `thm542CwFEquiv`, `thm542IntEquiv`, `thm542LCCEquiv`) and non-vacuity / non-well-pointedness witnesses (`typeLCCC`, `boolLCCC`, `setOverBoolLCCC`, `internalLang_setOverBool_not_wellPointed`, `internalLang_setOverBool_arr_not_equiv_fun`, `seely_nonvacuity_models`).

## Formalization Notes

- **Algebraic presentation (`DemExtCwF`) vs. raw inductive syntax:** The thesis introduces extensional Martin-Löf type theory via syntactic judgment and equality rules. This formalization models theories algebraically as democratic extensional categories with families (`DemExtCwF`, following Dybjer 1996 and Clairambault–Dybjer 2014) over an arbitrary Mathlib `Category`, rather than defining raw inductive pre-syntax quotiented by conversion. Because the base category is arbitrary, morphisms and arrow terms `Tm Γ (arr A B)` are genuine open terms `Tm (Γ.A) (B[p])` and categorical morphisms, never forced into meta-level functions `Tm 1 A → Tm 1 B`. `SeelyEquivalence.lean` witnesses this directly on the presheaf LCCC `setOverBoolLCCC` (`Discrete Bool ⥤ Type u`, via `PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Presheaf`): `internalLang_setOverBool_not_wellPointed` constructs closed types `A, B` with `IsEmpty (Tm 1 A)` and two distinct terms of `Tm 1 (arr A B)`, and `internalLang_setOverBool_arr_not_equiv_fun` proves `IsEmpty (Tm 1 (arr A B) ≃ (Tm 1 A → Tm 1 B))`.
- **Clairambault–Dybjer coherence and Hofmann splitting (Theorems 5.4.1–5.4.2):** As Curien (1993), Hofmann (1995), and Clairambault–Dybjer (2014) showed, Seely's (1984) substitution equations hold only up to canonical isomorphism in a general LCCC, so the internal language requires strictification. `InternalLanguage.lean` applies Hofmann's right-adjoint splitting to any Mathlib `LCCC` to obtain strictly functorial type and term substitution. `thm541` proves `LCCEquiv (cmLCCC (internalLang C)) C`, `thm542CwFEquiv` constructs a fibered equivalence `DemExtCwFEquiv M (internalLang (cmLCCC M))` (base equivalence, fiberwise equivalence, and reindexing compatibility), and `thm542IntEquiv` gives the natural equivalence `InterpCat M D ≌ InterpCat (internalLang (cmLCCC M)) D`.
- **Theorem 5.2.2 (Freyd's theorem):** The thesis quantifies the exponent `a` over the reflective subcategory only, which fails for directed graphs with constant presheaves (reflector `π₀`). The formalization states Freyd's Proposition 1.31 / Day's theorem with arbitrary `a` in the ambient category, reusing Mathlib's `ExponentialIdeal`.
- **Corollary 5.2.2.1:** Unconditional colimit preservation of `Over.forget b : Over b ⥤ C` fails on a discrete two-object category `{b, b'}`. The formalization uses Mathlib's exact hypotheses (`Over.createsColimitsOfSize` and `Over.createsLimitsOfShapeForgetOfIsConnected`).
- **Theorem 5.2.1 (self-indexing and hyperdoctrines):** Self-indexing by chosen pullbacks is functorial up to coherent natural isomorphism, so `IndexedCategory` is pseudo-functorial. In addition, `CatHyperdoctrine` uses Cartesian closed category fibers (matching Seely 1984 and Definition 5.2.5), distinct from `PaperLib.CategoryTheory.Logic.Hyperdoctrine`, whose fibers are Heyting algebras.
- **Proposition 5.3.3:** Corrects a minor typo in the thesis formula for `ϕ⁻¹`.

## Build & Verify

```bash
lake exe cache get
lake build --no-ansi -q
lake build --no-ansi -q PaperLib.Meta.Linters
lake exe runLinter --no-build Papers.bonilla_nadal_2021
lake exe module-system Papers.bonilla_nadal_2021
lake exe axioms --root Papers
```
