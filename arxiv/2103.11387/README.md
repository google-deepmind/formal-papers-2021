# Topological Representation of Double Boolean Algebras (`arXiv:2103.11387`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled text of `main.tex`
(`arXiv:2103.11387v3`, dated `2021-11-28`).

### 1. Singleton case in `Note 1` (Section 3, `main.tex:932–935`)

- **Compiled statement**: `Note 1` asserts that for every nonempty finite subset
  $B$ of a double Boolean algebra $\mathbf{D}$, $\bigvee B \in D_\sqcap$ and
  $\bigwedge B \in D_\sqcup$.
- **Note**: For a singleton $B = \{p\}$, the iterated binary join/meet $\bigvee \{p\} = p$
  and $\bigwedge \{p\} = p$ need not lie in $D_\sqcap$ or $D_\sqcup$ when $p$ is not idempotent
  under $\sqcap$ or $\sqcup$ (i.e., when $\mathbf{D}$ is not pure).
- **Lean counterexample**: `Papers.arxiv_2103_11387.finiteBMeet_singleton_counterexample` in
  `Papers/arxiv_2103_11387/FiniteOpsAndIdeals.lean` constructs an explicit protoconcept $p$ in the
  double Boolean algebra of object-oriented protoconcepts over the context
  $(\mathrm{Fin}\,2, \mathrm{Fin}\,2, \{(0, 0)\})$ satisfying
  $\bigvee \{p\} \notin D_\sqcap$ and $\bigwedge \{p\} \notin D_\sqcup$.
- **Formalized statement**: `finBSup_infPart` and `finBInf_supPart` in
  `Papers/arxiv_2103_11387/FiniteOpsAndIdeals.lean` prove $\bigvee B \in D_\sqcap$ whenever
  $|B| \ge 2$ or every element of $B$ lies in $D_\sqcap$, and dually $\bigwedge B \in D_\sqcup$
  whenever $|B| \ge 2$ or every element of $B$ lies in $D_\sqcup$. All downstream uses in
  Sections 3 and 5 either apply $\neg(\bigvee B)$ / $\lrcorner(\bigwedge B)$ or take elements in
  $D_\sqcap$ / $D_\sqcup$, so every subsequent theorem holds unchanged.

## Source & Attribution

- **Title**: *Topological Representation of Double Boolean Algebras*
- **Author(s)**: Prosenjit Howlader, Mohua Banerjee
- **Copyright**: Copyright © 2021 Prosenjit Howlader, Mohua Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.11387 (`arXiv:2103.11387`); arXiv math.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries,
examples, and categorical relations (Sections 2–6 and Figure 1) of the staged source
`arXiv:2103.11387v3` (`2021-11-28`). Every theorem is proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms.

One minor edge case in an intermediate statement of the staged `2021-11-28` (`v3`) source (`Note 1`)
is documented with a compiling Lean counterexample and amended statements in
`## Formalization Notes`; all main representation and categorical duality theorems hold verbatim as
stated in the paper.

## Shared Library Foundations

General double Boolean algebra, primary filter/ideal, and formal concept theory are built as
reusable, universe-polymorphic modules in `PaperLib`:

- `PaperLib.Order.DoubleBooleanAlgebra.Basic`: `Order.DoubleBooleanAlgebra`,
  `Order.DoubleBooleanHom`, `Order.DoubleBooleanIso`, `InfSubalgebra`, `SupSubalgebra`,
  `PureSubalgebra`, `IsPure`, `IsContextual`, `IsFullyContextual`, and the canonical embedding
  `BooleanAlgebra.toDoubleBooleanAlgebra`.
- `PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal`: filters, ideals, primary filters, primary
  ideals, basic sets $F_x, I_x$, Wille's standard context $\mathbb{K}(\mathbf{D})$ and
  complementary standard context $\mathbb{K}_{\mathrm{pr}}(\mathbf{D})$, and Kwuida's Prime Ideal
  Theorem.
- `PaperLib.Order.CompleteLattice.ObjectOrientedConcept`: modal operators
  $(\cdot)^\blacksquare, (\cdot)^\blacklozenge, (\cdot)^\square, (\cdot)^\lozenge$, classical
  protoconcepts and semiconcepts, object-oriented concepts, semiconcepts, and protoconcepts, their
  double Boolean algebra structures, and their canonical isomorphisms.

## Section-to-Module Mapping

All paper-specific declarations live in `namespace Papers.arxiv_2103_11387`, exported through
`Papers/arxiv_2103_11387.lean`:

| Paper Section | Module | Key Declarations |
| --- | --- | --- |
| §2.1, §4, §6.1 (core definitions) | `Papers/arxiv_2103_11387/Defs.lean` | `Context`, `ContextHom`, `TopContext`, `ClopenOOProtoconcept`, `ClopenOOSemiconcept`, `TopContextHom`, `TopContextHomeo`, `IsRelLowerSemiContinuous`, `IsRelUpperSemiContinuous`, `TopContext.IsCTSCR`, `CTSCR`, `IsStoneSpace`, `TopContext.IsStoneContext`, `StoneContext` |
| §2.4, §3 (algebraic properties) | `Papers/arxiv_2103_11387/AlgebraicProperties.lean` | `ooMotivationRel`, `fullyContextual_not_closed_under_subalgebra`, `booleanAlgebra_toDoubleBooleanAlgebra_spec`, `toBooleanAlgebraOfNegEqOpp`, `pureSubalgebraMap`, `extendOfIsPure`, `extendOfIsPure_unique` |
| §3 (finite operations & primary ideals) | `Papers/arxiv_2103_11387/FiniteOpsAndIdeals.lean` | `finInf`, `finSup`, `finBSup`, `finBInf`, `finiteBMeet_singleton_counterexample`, `exists_le_primaryIdeal`, `exists_le_primaryFilter`, `comapPrimaryFilter`, `comapPrimaryIdeal`, `mapPrimaryFilter`, `mapPrimaryIdeal` |
| §2.5 (classical representations) | `Papers/arxiv_2103_11387/ClassicalRepresentation.lean` | `standardOOProtoconceptHom`, `primaryFilterEquivAtom`, `primaryIdealEquivCoatom`, `finitePureIsoOOSemiconcept`, `finiteFullyContextualIsoOOProtoconcept`, `pureOOSemiconceptHom_injective` |
| §4 (topological contexts & CTSCRs) | `Papers/arxiv_2103_11387/TopologicalContexts.lean` | `isRelLowerSemiContinuous_iff_isOpen_propPos`, `isRelUpperSemiContinuous_iff_isOpen_propNec`, `conv_lsc_closed_objPos_counterexample`, `conv_usc_closed_objNec_counterexample`, `ClopenOOProtoconcept.instIsFullyContextual`, `ClopenOOSemiconcept.instIsPure`, `pullbackProtoIso`, `pullbackSemiIso` |
| §5 (primary spaces & Stone properties) | `Papers/arxiv_2103_11387/PrimarySpace.lean` | `primaryFilter_objNec_basicSet`, `primaryIdeal_propPos_basicSet`, `primaryFilterTop`, `primaryIdealTop`, `alexander_subbase_compactSpace`, `primaryFilter_isStoneSpace`, `primaryIdeal_isStoneSpace` |
| §5 ($\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D})$ & functoriality) | `Papers/arxiv_2103_11387/PrimaryContext.lean` | `rado_selection_principle`, `primaryTopContext`, `primaryTopContext_isCTSCR`, `primaryCTSCR`, `boolean_complStandardRel_homeo`, `primaryTopContextHomeoOfQuasiIso`, `primaryTopContextHomeoOfIso` |
| §5 (topological representations) | `Papers/arxiv_2103_11387/Representation.lean` | `clopenOOProtoconcept_pure_iff`, `complStandardRel_iff_forall_clopenSemi`, `reprClopenProtoHom_isQuasiInjective`, `pureSubalgebraIsoClopenSemi`, `primaryFilter_discreteTopology`, `primaryIdeal_discreteTopology`, `fullyContextualIsoClopenProto`, `pureIsoClopenSemi`, `booleanAlgebraIsoClopenSemi`, `booleanAlgebraIsoClopenProto` |
| §6.1, §6.2 (Stone contexts & categories) | `Papers/arxiv_2103_11387/StoneContexts.lean` | `finiteDiscreteStoneContext`, `constClopenStoneContext`, `cantorStoneContext`, `ScxtCat`, `FCDBACat`, `PDBACat`, `pureFunctor`, `evalPrimaryFilter`, `evalPrimaryIdeal`, `pullbackSemiIso_injective` |
| §6.1, §6.2, Fig. 1 (dualities) | `Papers/arxiv_2103_11387/Duality.lean` | `primaryTopContext_isStoneContext`, `primaryStoneContext`, `fcdbaEquivPdba`, `evalTopContextHomeo`, `pureIsoClopenSemi_naturality`, `stoneContextFunctor`, `pdbaEquivScxtOp`, `fcdbaStoneContextFunctor`, `fcdbaEquivScxtOp` |

## Main Results

- **Characterization Theorem (`Theorem 26`)**:
  `clopenOOProtoconcept_pure_iff` characterizes pure elements of
  $\underline{\mathfrak{R}}^T(\mathbb{K}^T_{\mathrm{pr}}(\mathbf{D}))$ as precisely the pairs
  $(F_{\neg x}, I_x)$ for $x \in D_p$.
- **Topological Representation Theorems (`Theorems 27, 28, 29`, `Corollary 12`)**:
  `reprClopenProtoHom_isQuasiInjective` and `reprClopenProtoHom_injective` establish the
  quasi-embedding (and embedding for contextual dBas) into clopen object-oriented protoconcepts;
  `fullyContextualIsoClopenProto` and `pureIsoClopenSemi` establish the representation isomorphisms
  for fully contextual and pure double Boolean algebras; `booleanAlgebraIsoClopenSemi` and
  `booleanAlgebraIsoClopenProto` recover the Boolean algebra case.
- **Categorical Equivalences and Dualities (`Theorems 31, 32, 33, 34`, Figure 1)**:
  `fcdbaEquivPdba : FCDBACat ≌ PDBACat`, `pdbaEquivScxtOp : PDBACat ≌ ScxtCatᵒᵖ`, and
  `fcdbaEquivScxtOp : FCDBACat ≌ ScxtCatᵒᵖ` formalize the equivalence $G$ and dual equivalences
  $F$ and $F \circ G$.
