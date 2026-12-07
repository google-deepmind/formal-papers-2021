# A Simplicial Model for $\mathbf{KB4_n}$: Epistemic Logic with Agents that May Die

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **A Simplicial Model for $\mathbf{KB4_n}$: Epistemic Logic with Agents that May Die** (`arXiv:2108.10293v3`, revised 2022-11-09) by Éric Goubault, Jérémy Ledent, and Sergio Rajsbaum. Every compiled definition, construction, lemma, proposition, theorem, conjecture, worked example, and appendix derivation in the `v3` source is formalized and proved.

All declarations live in `namespace Papers.arxiv_2108_10293` and are verified with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized theorems.

## Source & Attribution

- **Title**: *A Simplicial Model for $KB4_n$: Epistemic Logic with Agents that May Die*
- **Author(s)**: Éric Goubault, Jérémy Ledent, Sergio Rajsbaum
- **Copyright**: Copyright © 2021 Éric Goubault, Jérémy Ledent and Sergio Rajsbaum
- **Source**: https://arxiv.org/abs/2108.10293 (`arXiv:2108.10293v3`); arXiv cs.LO (2021, v3 revised 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Summary

Every compiled definition, construction, lemma, proposition, theorem, conjecture (Conjecture 36), worked example, and appendix derivation in `stacs22-arxiv.tex` (`arXiv:2108.10293v3`) is formalized in [`Papers/arxiv_2108_10293/`](.). Section 5 (`Conclusion`) contains informal discussion and open research directions with no formal claims.

In `arXiv:2108.10293v3`, the authors strengthened the single-agent axiom $\mathbf{SA}_a$ in Section 4.5 from $\big(\mathsf{alive}(a) \land \bigwedge_{b \neq a} \mathsf{dead}(b)\big) \to K_a \bigwedge_{b \neq a} \mathsf{dead}(b)$ to the schema $\big(\mathsf{alive}(a) \land \bigwedge_{b \neq a} \mathsf{dead}(b)\big) \to (\varphi \to K_a \varphi)$, under which Conjecture 36 holds as stated and is proved in full (`mem_logicKB4NESA_iff_validOnProperPEFrames`, `mem_logicKB4NESA_iff_validOnSimplicialModels`).

One mathematical discrepancy in Section 4.1 (Definition 27, Theorem 29) remains in `arXiv:2108.10293v3` and is proved with explicit standard-Lean-axiom counterexamples and sharply repaired in Lean (detailed in [`## Formalization Notes`](#formalization-notes)):

- **Composition of model morphisms (Definition 27, Theorem 29)**: Without alive-agent locality (`IsLocal`), the model morphisms of Section 4.1 are not closed under composition (`exists_properPEModelHom_comp_not_hom`, `exists_simplicialModelHom_comp_not_hom`). Requiring `IsLocal` on the model categories restores compositionality and proves the equivalences `simplicialModelEquivProperPEModel` and `pointedSimplicialModelEquivPointedProperPEModel` (matching the synchronous broadcast protocol model `broadcastModel_isLocal`), while individual morphisms (`Hom`, `PointedHom`), truth preservation (Proposition 32), and Knowledge Gain (Theorem 37) hold unconditionally without locality.

## Module Map

| Module | Contents | Primary Source Labels (`stacs22-arxiv.tex`) |
| :--- | :--- | :--- |
| [`Papers/arxiv_2108_10293.lean`](Papers/arxiv_2108_10293/) | Root export umbrella re-exporting all paper modules | `arXiv:2108.10293v3` |
| [`Simplicial.lean`](Papers/arxiv_2108_10293/Simplicial.lean) | `ChromaticSimplicialComplex`, `Facet`, `ChromaticSimplicialMap`, `IsPureChromatic`, `PureSimCpx` | `def:simplicial-complex`, `def:puresimp`, `def:puresimpmor` |
| [`PartialEpistemic.lean`](Papers/arxiv_2108_10293/PartialEpistemic.lean) | `IsPER`, `KripkeFrame`, `ProperEFrame`, `PartialEpistemicFrame`, `ProperPEFrame`, `sat`, `Hom`, `properEFrameToProperPEFrame`, `deadFormula`, `aliveFormula` | `def:kripkeframe`, `def:kripkeframemor`, `sec:KPER`, `def:KPERmor`, `prop:singleton`, `sec:aliveanddead` |
| [`FrameEquivalence.lean`](Papers/arxiv_2108_10293/FrameEquivalence.lean) | `kappaObj`, `kappaFunctor`, `sigmaObj`, `worldFacetEquiv`, `sigmaFunctor`, `simCpxEquivProperPEFrame`, `pureSimCpxEquivProperEFrame` | `thm:gandalf`, `sec:equiv`, `def:adjF`, `lemma:proper`, `prop:mor`, `prop:kappafunctorial`, `def:adjG`, `lemma:facets`, `def:Gmor`, `prop:sigmafunctorial`, `thm:equiv` |
| [`Models.lean`](Papers/arxiv_2108_10293/Models.lean) | `atAgent`, `PartialEpistemicModel`, `SimplicialModel`, `IsLocal`, `ProperPEModel`, `SimplicialModelCat` (and pointed variants), composition counterexamples, `Satisfies`, `IsGuardedPosFormula`, `knowledge_gain`, `isEmpty_simplicialModelHom_of_logical_obstruction` | `def:partial-models`, `thm:equiv2`, `sec:aliveanddead`, `sec:knowledge-gain`, `thm:lose-knowledge-3` |
| [`KB4Logic.lean`](Papers/arxiv_2108_10293/KB4Logic.lean) | `logicKB4 = logicKB45`, liveness derivations, `mem_logicKB4_iff_validOnPartialEpistemicFrames`, `axiomNE`, `axiomSA`, `logicKB4NESA`, independence from `KB4_n`, `unravelPEFrame`, `mem_logicKB4NESA_iff_validOnProperPEFrames` | `sec:axiomsystem`, `thm:completenessKB4`, `sec:completeness`, `cor:35`, `conj:completeness`, `app:appA` |
| [`ModelEquivalence.lean`](Papers/arxiv_2108_10293/ModelEquivalence.lean) | `simplicialModelEquivProperPEModel`, pointed equivalence, `satisfies_kappaModel_iff`, `satisfies_sigmaModel_iff`, `mem_logicKB4_iff_validOnPartialEpistemicModels`, `soundness_logicKB4NESA_simplicialModel`, `simplicialModel_satisfies_axiomNE`, `simplicialModel_satisfies_axiomSA`, `mem_logicKB4NESA_iff_validOnSimplicialModels` | `thm:equiv2`, `prop:truth`, `thm:completenessKB4`, `cor:35`, `conj:completeness` |
| [`Examples.lean`](Papers/arxiv_2108_10293/Examples.lean) | `basicDualityIso`, `properLeftFrame`, `improperRightFrame`, `kappaMap_morphMapG_apply`, `broadcastComplex`, `broadcastFrame`, `broadcastFrameIsoKappa`, `broadcastModel`, `broadcastModel_ex_semantics`, `broadcastKripkeModel_ex_alive`, joint non-vacuity witnesses | `ex:basicDuality`, `ex:simpmodel0`, `fig:broadcast`, `ex:proper`, `ex:frame`, `fig:frame`, `ex:morphisms`, `ex:simpmodel`, `ex:semantics`, `ex:alive` |

## Shared Carriers Reused

- `Mathlib.AlgebraicTopology.SimplicialComplex.Basic`: `AbstractSimplicialComplex`
- `TauCeti.AlgebraicTopology.SimplicialComplex.{Maps,Pure}`: `PreAbstractSimplicialComplex.SimplicialMap`, `PreAbstractSimplicialComplex.IsPure`
- `Mathlib.Basic.Rel`: `SetRel`, `SetRel.IsSymm`, `SetRel.IsTrans`
- `Mathlib.CategoryTheory`: `Category`, `Functor`, `Equivalence`, `NatIso`, `ObjectProperty.FullSubcategory`, `ObjectProperty.Equivalence`
- `PaperLib.Logic.NeighborhoodModal.{Syntax,Semantics,CanonicalModel}`: `MultiModal.Formula`, `MultiModal.IsNormalLogic`, `MultiModal.normalLogicClosure`, `MultiModal.KripkeFrame`, `MultiModal.MaxConsistent`, `MultiModal.canonical_completeness`, `MultiModal.IsKripkeBoundedMorphism`

## Formalization Notes

Source: Éric Goubault, Jérémy Ledent, and Sergio Rajsbaum, *A Simplicial Model for $\mathbf{KB4_n}$: Epistemic Logic with Agents that May Die*, `arXiv:2108.10293v3` (`stacs22-arxiv.tex`).

All counterexamples, non-vacuity witnesses, and sharp repairs below are proved in Lean 4 with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Model Morphism Composition and Alive-Agent Locality (Definition 27, Theorem 29)

- **Source location**: Section 4.1, Definition 27 (`stacs22-arxiv.tex:900-908`), the unlabelled Definition 28 of morphisms of simplicial models (`stacs22-arxiv.tex:928-940`), and Theorem 29 (`stacs22-arxiv.tex:960-964`, `arXiv:2108.10293v3`).
- **Discrepancy**: In Definitions 27 and 28, a morphism $f : M \to M'$ of partial epistemic models (resp. $f : \mathcal{C} \to \mathcal{D}$ of simplicial models) requires atomic label agreement only on $\mathsf{At}_{\overline{w}}$ (resp. $\mathsf{At}_{\chi(X)}$) for the agents alive in the domain world/facet, without assuming alive-agent locality (`IsLocal`: $u \sim_a v \implies L(u) \cap \mathsf{At}_a = L(v) \cap \mathsf{At}_a$, or for simplicial models, sharing an $a$-coloured vertex implies label agreement on $\mathsf{At}_a$). Because frame/simplicial morphisms allow an agent $a$ alive in $u$ to map to worlds in an intermediate model where another agent $b$ is alive and later saturates across distinct $b$-equivalent facets in the codomain that disagree on $\mathsf{At}_a$, the underlying frame or simplicial composite of two valid model morphisms need not preserve labels on $\mathsf{At}_{\overline{u}}$.
- **Counterexamples**:
  - `Papers.arxiv_2108_10293.exists_properPEModelHom_comp_not_hom` (in [`Models.lean`](Papers/arxiv_2108_10293/Models.lean)): exhibits three proper partial epistemic models $M_1, M_2, M_3$ over `A = Fin 2` and `P = Fin 2` (`agentOf = id`) and morphisms $f : M_1 \to M_2$, $g : M_2 \to M_3$ such that $g \circ f$ violates label agreement on $\mathsf{At}_{\overline{x}}$ and cannot underlie any model morphism $M_1 \to M_3$.
  - `Papers.arxiv_2108_10293.exists_simplicialModelHom_comp_not_hom` (in [`Models.lean`](Papers/arxiv_2108_10293/Models.lean)): exhibits the dual three-model simplicial counterexample $C_1 \xrightarrow{f} C_2 \xrightarrow{g} C_3$ over `A = Fin 2` and `P = Fin 2` (`agentOf = id`).
- **Sharp repair**:
  - Adding alive-agent locality (`PartialEpistemicModel.IsLocal` and `SimplicialModel.IsLocal`) on objects of the model categories yields closed composition (`Hom.comp_of_isLocal`, `PointedHom.comp_of_isLocal`) and proves the full categorical equivalences `Papers.arxiv_2108_10293.simplicialModelEquivProperPEModel` and `Papers.arxiv_2108_10293.pointedSimplicialModelEquivPointedProperPEModel` (in [`ModelEquivalence.lean`](Papers/arxiv_2108_10293/ModelEquivalence.lean)).
  - Locality holds on the paper's synchronous broadcast model (`broadcastModel_isLocal`, `broadcastKripkeModel_isLocal` in [`Examples.lean`](Papers/arxiv_2108_10293/Examples.lean)).
  - Results that do not require morphism composition—single morphisms (`Hom`, `PointedHom`), raw $\kappa$/$\sigma$ maps (`kappaModelHom`, `sigmaModelHom`), truth preservation (Proposition 32: `SimplicialModel.satisfies_kappaModel_iff`, `PartialEpistemicModel.satisfies_sigmaModel_iff`), and Knowledge Gain (Theorem 37: `knowledge_gain`, `isEmpty_simplicialModelHom_of_logical_obstruction`)—are proved unconditionally without `IsLocal`.

### 2. Minor Prose and Notation Clarifications

- **World index typo in Example 33 (`stacs22-arxiv.tex:1103`)**: The parenthetical prose explaining $M, w_4 \models K_b\,\mathsf{dead}(c) \land K_a\,\mathsf{dead}(c)$ writes "indistinguishable from $w_3$" twice where $w_4$ is intended (both $w_3$ and $w_5$ are accessible from $w_4$ along $b$ and $a$ respectively, matching `figures/synchronous-broadcast-kripke.tikz`). The stated modal evaluation at $w_4$ is true as written (`broadcastKripkeModel_ex_alive` in [`Examples.lean`](Papers/arxiv_2108_10293/Examples.lean)).
- **Dimension of pure complexes (`stacs22-arxiv.tex:236, 282-285, 840-848`)**: Section 2 introduces "pure" generally as all facets having the same dimension, while the remark following Theorem 25 (`stacs22-arxiv.tex:840-848`) clarifies that the category $\mathsf{SimCpx}^{\mathrm{pure}}_A$ in Theorem 4 consists of pure chromatic complexes of full dimension $|A| - 1$ (so every agent in $A$ is alive in every world). `IsPureChromatic` captures this exact full-dimensional pureness condition via `PreAbstractSimplicialComplex.IsPure (Fintype.card A - 1)`.
