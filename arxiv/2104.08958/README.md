# Formalization of "Dependent Type Theory as Related to the Bourbaki Notions of Structure and Isomorphism"

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and Isomorphism* (`arXiv:2104.08958`).

All compiled definitions, lemmas, semantic typing and non-typing sequents, soundness theorems, and model constructions in `main.tex` are formalized and proved in `namespace Papers.arxiv_2104_08958` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Dependent Type Theory as Related to the Bourbaki Notions of Structure and Isomorphism*
- **Author(s)**: David McAllester
- **Copyright**: Copyright © 2021 David McAllester (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08958 (`arXiv:2104.08958v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `ZFSet` (`Mathlib.SetTheory.ZFC.Basic`) for the tagged ZFC semantic universe of Bourbaki Type Theory (BTT), `Equiv` for bijections and Bourbaki transport, and standard order/set-theory APIs.
- **`Cslib`**: `Cslib.Foundations.Relation.Termination` (`Relation.SN`, `Relation.Normal`) for strong normalization and normal forms of Section 3.3 higher-order macros (`HigherOrderMacros.lean`).

## Formalization Architecture

The umbrella module `Papers/arxiv_2104_08958.lean` publicly exports 32 submodules under `Papers/arxiv_2104_08958/`, all in `namespace Papers.arxiv_2104_08958`:

- **Section 2 — Simple-Type Bourbaki Structures**: `BourbakiSimple.lean`.
- **Section 3.1–3.2 — BTT Universe, Syntax, and Least-Fixed-Point Semantics**: `TaggedUniverse.lean`, `Syntax.lean`, `Semantics.lean`, `WellFormed.lean`, `TupleSubst.lean`, `Substitution.lean`.
- **Semantic Parametricity and Structural Theorems**: `SASemantics.lean`, `ParametricityBase.lean`, `GoodSet.lean`, `ParametricityLift.lean`, `CtxParamClass.lean`, `SACorrespondence.lean`, `TypeIsoBase.lean`, `FixedTailSubst.lean`, `TypeIsoCoherence.lean`, `ParametricityStage.lean`, `Parametricity.lean`, `WeakeningSubst.lean`, `ParametricityTheorems.lean`, `MultiSubst.lean`.
- **Section 3.4 — Lemma 1 (Signature-Axiom Cryptomorphism)**: `SATransformSem.lean`, `SignatureAxiomSigma.lean`, `SignatureAxiom.lean`.
- **Section 3.3 — Higher-Order Macros**: `HigherOrderMacros.lean`.
- **Section 4.0–4.2 — Syntactic `Subst`, `Trans`, `Id`, and Soundness of Substitution**: `BijectionExpr.lean`, `TransportExpr.lean`, `Isomorphism.lean`.
- **Section 3.7 — Points, Representations, and Cayley's Theorem**: `Cayley.lean`.
- **Section 4.3 — BTT as a Model of MLTT (`J'`, `J`, and Reverse Expressibility)**: `MLTTModelBase.lean`, `MLTTModelJ.lean`, `MLTTModel.lean`.

## Paper-to-Lean Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2104_08958`.

| Paper section / item (`main.tex`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| §2 Bourbaki simple types, transport & isomorphism (`main.tex:319-357`) | `BourbakiSimple.lean` | `SimpleType`, `interp`, `transport`, `transport_refl`, `transport_trans`, `transport_symm`, `digraphSig`, `groupSig`, `topSpaceSig`, `SimpleStructure`, `Iso`, `IsIso`, `isIso_equivalence`, `witness_digraph_iso`, `witness_digraph_not_iso` |
| §3.1–3.2 Tagged universe, BTT constructs & minimum well-formedness (`main.tex:359-531`) | `TaggedUniverse.lean`, `Syntax.lean`, `Semantics.lean`, `WellFormed.lean` | `SemVal`, `valBool`, `valPair`, `valFun`, `valSet`, `semSett`, `semSigma`, `semPiSet`, `semSub`, `semBijSet`, `Expr`, `Ctx`, `eval`, `Wf`, `WfCtx`, `WfExpr`, `HasType`, `IsClass`, `IsType`, `Valid` |
| §3.1 Typing & non-typing sequents for `=`, `=_σ`, `Group` (`main.tex:449-521`) | `ParametricityTheorems.lean` | `magmaClass`, `groupAxioms`, `groupClass`, `isClass_magma`, `isClass_group`, `z2GroupVal_mem_groupClass`, `sequent_eq_same_sort`, `not_sequent_eq_diff_sorts`, `sequent_eq_endo`, `sequent_eq_fun`, `not_sequent_eq_class`, `not_sequent_eq_sets`, `not_sequent_eq_groups`, `sequent_isoEq_sets`, `sequent_isoEq_groups` |
| §3.3 Cryptomorphism (`main.tex:536-543`) | `MultiSubst.lean` | `Cryptomorphic`, `Cryptomorphic.refl`, `Cryptomorphic.symm`, `Cryptomorphic.trans`, `cryptomorphic_prod_swap` |
| §3.3 Higher-order macros, subject reduction, strong normalization & iso invariance (`main.tex:545-581`) | `HigherOrderMacros.lean` | `MacroShape`, `MacroExpr`, `MacroBetaStep`, `HasMacroType`, `macro_subject_reduction`, `macro_strong_normalization`, `macro_strong_normalization_dep`, `macro_normalizable`, `macro_normalizes_to_base`, `macro_pred_respects_iso`, `macro_higher_order_witness` |
| §3.4 **Lemma 1** — Every class expression is cryptomorphic to a signature-axiom class (`main.tex:602-686`) | `SATransformSem.lean`, `SignatureAxiomSigma.lean`, `SignatureAxiom.lean` | `saTransformWF`, `saTransformWF_wf`, `lemma1_cryptomorphic_sa`, `not_wfExpr_naive_saClass_sub` |
| §3.5 Signature simplification (`main.tex:688-696`) | `SASemantics.lean`, `MultiSubst.lean` | `semSigmaSet_sep_sep`, `semPiSet_sep`, `eval_sig_simplify_sigma`, `eval_sig_simplify_pi`, `eval_sig_simplify_pi_of_wf`, `hasType_sig_simplify_pi` |
| §3.6 Signature ambiguity & free sort variables (`main.tex:706-730`) | `ParametricityTheorems.lean` | `sequent_pair_sigma`, `sequent_pair_prod`, `sequent_snd_prod_eq`, `not_sequent_snd_sigma_eq`, `sequent_bag_app_eq` |
| §3.7 Points & abstraction barrier (`main.tex:740-752`) | `ParametricityTheorems.lean` | `IsPoint`, `isPoint_sort_var`, `isPoint_group_elem`, `isPoint_weaken_append` |
| §3.7 Cayley's theorem in BTT (`main.tex:753-770`) | `Cayley.lean` | `predSet`, `ccfPredClass`, `cayleyMagmaExpr`, `groupCCFPredClass`, `hasType_predSet`, `isClass_ccfPred`, `hasType_cayley_magma`, `hasType_cayley_group`, `not_wfExpr_cayley_isoEq_group_unguarded`, `cayley_theorem_magma`, `cayley_theorem_group`, `cayley_z2_witness` |
| §4.1 **Lemma 2** (Set Case Analysis) & generalized `U_i` case analysis (`main.tex:833-877, 1018-1022`) | `Parametricity.lean`, `ParametricityTheorems.lean` | `parametricity_bool`, `parametricity_typeIso`, `lemma2_set_case_analysis`, `type_case_analysis` |
| §4.1 Syntactic `Subst` and `Trans`, Equation `eq:transport` (`main.tex:885-934`) | `BijectionExpr.lean`, `TransportExpr.lean` | `bijExpr`, `idSetPowExpr`, `reflSetPowExpr`, `transExpr`, `substExpr`, `hasType_substExpr_and_eval`, `hasType_transExpr_and_eval` |
| §4.0 & §4.2 `Id(σ, N, N')`, `= _σ` equivalence, and **Soundness of Substitution** (`main.tex:786-827, 936-971`) | `Isomorphism.lean` | `idSAExpr`, `idExpr`, `reflIsoExpr`, `valid_isoEq_iff_exists_idExpr`, `isoEq_refl`, `isoEq_symm`, `isoEq_trans`, `substExpr_comp_eq_transExpr`, `hasType_substIsoWitness`, `soundness_of_substitution`, `soundness_of_substitution_bool`, `soundness_of_substitution_set`, `soundness_of_substitution_group_witness` |
| §4.3 BTT as a model of MLTT: `J'`, `J`, β-rules & reverse expressibility (`main.tex:973-1035`) | `MLTTModelBase.lean`, `MLTTModelJ.lean`, `MLTTModel.lean` | `jCtx`, `jEtaExpr`, `jGammaExpr`, `jPrimeExpr`, `jOpExpr`, `soundness_jPrime_set`, `soundness_jOp_set`, `jOpExpr_refl_eq`, `jPrimeSem`, `jOpSem`, `soundness_jPrime_type`, `soundness_jOp_type`, `jPrimeSem_eq_jPrimeExpr`, `jOpSem_refl_eq`, `jPrime_from_j`, `trans_from_jPrime`, `mltt_j_group_witness` |

## Formalization Notes

During formalization of `arXiv:2104.08958`, two subtle well-formedness points in `main.tex` required explicit guarding to satisfy BTT's strict least-fixed-point semantics; both are documented below with verified Lean counterexamples and sharp repairs.

1. **Lemma 1 subclass and dependent-pair SA formulas (`main.tex:647`, `main.tex:655`, `main.tex:673-674`)**:
   Under BTT's non-short-circuiting Boolean conjunction rule (`main.tex:440-443`), both conjuncts of `Ψ[α, x] ∧ Φ[SA_τ⁻¹[pair(α, x)]]` (`main.tex:647`) must be well-formed in the ambient context `α : Set^n; x : s[α]`, without assuming `Ψ[α, x]`. When `Φ` contains a definite description `The` whose uniqueness holds only under `Ψ` (for instance `τ = S_{α:Set} (∃! y : α, true)` and `φ = (The_{y:α} true = The_{y:α} true)`), the literal formula at `main.tex:647` is not well-formed; this is proved in `Papers.arxiv_2104_08958.not_wfExpr_naive_saClass_sub` (`SignatureAxiom.lean`). Similarly, in the dependent-pair cases (`main.tex:655, 673-674`), evaluating `γ[SA_τ⁻¹[pair(α, x)]]` or `s₂[SA_τ⁻¹[pair(α, w)], β]` requires `x` (or `w`) to satisfy the axiom predicate `Φ[α, x]` of `τ`. In `saTransformWF` (`SATransformSem.lean`), the subclass case guards the signature directly with the inner axiom (`S_{x : s[α]} Ψ[α, x]`, with `Φ[SA_τ⁻¹[pair(α, x)]]` as the new axiom), and the dependent-pair cases likewise restrict the inner domain to `S_{x : s[α]} Φ[α, x]`. This preserves exact denotational equality with the unguarded transformation (`saTransformWF_sem_equiv`, `eval_saTransformWF_saClass_eq`) while making `lemma1_cryptomorphic_sa` (`SignatureAxiom.lean`) hold unconditionally for every well-formed class expression `σ`.
   *(A parallel consideration applies to the syntactic well-formedness of the RHS of the `Σ`-simplification identity at `main.tex:693` when `Ψ` uses `The` depending on `Φ[x]`; `eval_sig_simplify_sigma` in `SASemantics.lean` proves exact denotational equality unconditionally for all `s, u, φ, ψ`, and `eval_sig_simplify_pi_of_wf` / `hasType_sig_simplify_pi` in `MultiSubst.lean` prove both well-formedness and denotational equality for the `Π`-simplification identity at `main.tex:695`.)*

2. **Section 3.7 Cayley's theorem over abbreviated `CCFPred` (`main.tex:754`, `main.tex:766`)**:
   In `main.tex:754`, `CCFPred` is introduced (explicitly noting "Abbreviating technical details") as `Σ_{α:Set} S_{P:(α→α)→Bool} CompClosed(P)`, which yields a magma `⟨PredSet(π₂(P)), Comp(π₂(P))⟩ : Magma` (`main.tex:757`, formalized in `hasType_cayley_magma`). Because an arbitrary composition-closed predicate on `α → α` need not satisfy the group axioms (for example, the constantly false predicate on `Bool` yields an empty carrier lacking an identity element), the isomorphism formula `G =_Group ⟨PredSet(π₂(P)), Comp(π₂(P))⟩` (`main.tex:766`) is not well-formed over unguarded `P : CCFPred`; this is proved in `Papers.arxiv_2104_08958.not_wfExpr_cayley_isoEq_group_unguarded` (`Cayley.lean`). We formalize both sharp versions:
   - `Papers.arxiv_2104_08958.cayley_theorem_magma`: `⊨ ∀ G : Group, ∃ P : CCFPred, G =_Magma ⟨PredSet(π₂(P)), Comp(π₂(P))⟩` over the literal `CCFPred` class (where `=_Magma` and `=_Group` share the same signature-level isomorphism relation).
   - `Papers.arxiv_2104_08958.cayley_theorem_group`: `⊨ ∀ G : Group, ∃ P : GroupCCFPred, G =_Group ⟨PredSet(π₂(P)), Comp(π₂(P))⟩` over the full subclass `groupCCFPredClass := S_{P:CCFPred} GroupAxioms(⟨PredSet(π₂(P)), Comp(π₂(P))⟩)`, together with the concrete `ℤ/2ℤ` witness `cayley_z2_witness`.

3. **Minor typographical slips in `main.tex` resolved directly**:
   - `main.tex:420`: `Π_{x:s} e[x]` for `Π_{x:s} τ[x]`.
   - `main.tex:657, 665`: lowercase `s` for `S` inside `SA_σ⁻¹[S]`.
   - `main.tex:674, 677, 680`: `SA_{τ[x]}⁻¹` for `SA_τ⁻¹`, duplicate `W₂` for `W₁`, and `π(π₂(S))` for `π₁(π₂(S))`.
   - `main.tex:859`: "first clause" for "second clause" in the proof of Lemma 2.
   - `main.tex:909, 914`: `Σ_{x:s[α]} v[α,x]` for `Σ_{x:u[α]} v[α,x]` in the `Σ`/`Π` clauses of `Trans`.
   - `main.tex:969`: `u` for `η` and `α : Set` for `α : Set^n` in the `Subst`/`Trans` commutation equation (`substExpr_comp_eq_transExpr`).
   - `main.tex:985`: `τ[N, N, Refl(σ, N)]` for `τ[n, n, Refl(σ, n)]` in the third premise of rule `J`.
   - `main.tex:1025`: `J'(...)(⟨A, X⟩)` applies to an element of `τ[⟨A, X⟩, ⟨A, X⟩, Refl(σ, N)]` rather than `⟨A, X⟩`.
