# Graph Based Answer Set Programming Solver Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fang Li, *Graph Based Answer Set Programming Solver Systems* (`arXiv:2109.08681v1`).

## Formalization Notes

The notes below record four statement discrepancies observed while formalizing the compiled LaTeX source of Fang Li, *Graph Based Answer Set Programming Solver Systems* (`arXiv:2109.08681v1`, `example.tex`), together with concrete Lean 4 counterexamples on propositional ASP programs and sharp repaired characterizations.

### 1. CNR-to-Dependency-Graph Transformation on Programs with Positive Cycles

- **Source location**: `arXiv:2109.08681v1`, Section 2 (*Converting CNR Graph to Dependency Graph*, ``, `example.tex` lines 125–130).
- **Source statement**: Negating all incoming and outgoing edges of each conjunction node rewrites a normal rule `p :- q, not r.` (via `p :- C.` and `C :- q, not r.`) into `p :- not C.`, `C :- not q.`, and `C :- r.`, described as producing an equivalent conventional dependency-graph program after projecting out conjunction nodes.
- **Note**: Under Gelfond–Lifschitz stable-model semantics, routing a positive body literal `q` through `q ->- C ->- p` introduces double default negation (`not not q`). Consequently, projected answer sets of `cnrTransformedProgram rules` coincide unconditionally with the *supported models* (fixpoints of the immediate consequence operator $T_P$) of the original program rather than its *answer sets*; when the original program has a positive cycle, `cnrTransformedProgram` admits additional self-supporting answer sets.
- **Lean counterexamples**:
  - `Papers.arxiv_2109_08681.cnr_positive_cycle_multi_counterexample` (`ProgramDependencyGraph.lean`): on the 3-rule multi-literal program `{ r., p :- q, r., q :- p, r. }` (`posCycleMultiIndexed`), `{.r}` is the unique answer set, whereas `cnrTransformedProgram posCycleMultiIndexed` admits an answer set whose literal projection is `{.r, .p, .q}`.
  - `Papers.arxiv_2109_08681.cnr_positive_cycle_two_counterexample` (`ProgramDependencyGraph.lean`): on `{ p :- q., q :- p. }` (`posCycleTwoIndexed`), `∅` is the unique answer set, whereas `cnrTransformedProgram posCycleTwoIndexed` admits an answer set projecting to `{.p, .q}`.
- **Amended characterizations**:
  - `Papers.arxiv_2109_08681.cnrTransformedProgram_supportedModel_iff` and `Papers.arxiv_2109_08681.cnrTransformedProgram_existsUnique_of_isAnswerSet`: unconditionally, literal projections of answer sets of `cnrTransformedProgram rules` equal the supported models of `Set.range rules`, and every answer set of `Set.range rules` lifts uniquely.
  - `Papers.arxiv_2109_08681.cnrTransformedProgram_answerSet_iff_of_isTight`: when `Set.range rules` is tight (`IsTight`, i.e. positive dependencies are well-founded), projected answer sets of `cnrTransformedProgram rules` coincide with the answer sets of `Set.range rules`.

### 2. Non-Overlapping Odd and Even Cycles Inside a Single Virtual Node (SCC)

- **Source location**: `arXiv:2109.08681v1`, Section 3.2 (*Cycle Breaking*, ``, `example.tex` lines 222–224).
- **Source statement**: Inside a virtual node (defined as a strongly connected component in Section 3.2, lines 206–207), the text states that the only way for an odd cycle to contain a `True` node is by overlapping with an even cycle, concluding that when there is an odd cycle that does not overlap with any even cycle, no satisfying assignment is possible.
- **Note**: Within a single loopless strongly connected component of a fact-free unary program, a simple odd-negative cycle and a vertex-disjoint simple even-negative cycle can be mutually reachable via connecting arcs without sharing any vertex, so that every simple cycle crossing between the two subgraphs also has an odd number of negative arcs. A `True` assignment from the even cycle can then propagate along a directed arc into the odd cycle and satisfy the virtual node even though the odd cycle shares no vertex with any even simple cycle.
- **Lean counterexample**:
  - `Papers.arxiv_2109_08681.nonOverlappingOddEvenSCC_counterexample` (`CycleBreaking.lean`): the 5-atom fact-free unary program `nonOverlappingOddEvenSCCProgram` (`b :- not a.`, `a :- not b.`, `d :- not c.`, `e :- not d.`, `c :- not e.`, `c :- a.`, `a :- not c.`) has a loopless, strongly connected dependency graph (a single root virtual node), contains the simple odd 3-cycle `oddCycleHybrid` on `{.c, .d, .e}`, and has every simple cycle `w` with `Even w.negCount` (covering both `IsEvenNegCycle` and `IsPositiveCycle`) confined to `{.a, .b}` (disjoint from `{.c, .d, .e}`), yet admits the unique answer set `{.a, .c, .e}`.
- **Amended characterizations**:
  - `Papers.arxiv_2109_08681.exists_external_effective_edge_of_induced_unsatisfiable` and `Papers.arxiv_2109_08681.exists_external_effective_edge_of_iso_isolatedOddCycle` (`CycleBreaking.lean`): whenever a vertex subset `S` induces a fact-free unary subprogram with no supported model (in particular any chordless odd signed cycle), any supported model or answer set `M` of `G.toUnaryProgram facts` must either contain a fact in `S` or admit an external incoming effective edge from `u ∉ S` to `x ∈ S`.

### 3. Pairwise Merge Replacement in Disjunctive Partial-Model Merging

- **Source location**: `arXiv:2109.08681v1`, Section 4.1 (*Model Merging*, ``, `example.tex` lines 320–321).
- **Source statement**: In disjunctive model merging for a `True`-presumed node `n` with candidate sub-models `{p1, p2}` and `{q1}`, since `p1` (`{a/True, d/True, b/False}`) and `q1` (`{a/True, c/True, b/False}`) are compatible, the procedure replaces both `p1` and `q1` by their merged union `{a/True, c/True, d/True, b/False}` while keeping the conflicting sub-model `p2` (`{a/False, b/True}`).
- **Note**: For compatible partial models `μ₁` and `μ₂`, the total interpretations extending `μ₁.merge μ₂` form the *intersection* `{ M | μ₁.Extends M } ∩ { M | μ₂.Extends M }` (`setOf_extends_merge_eq_inter`), which equals the disjunctive union `{ M | μ₁.Extends M } ∪ { M | μ₂.Extends M }` if and only if `μ₁ = μ₂` (`extends_merge_eq_union_iff_eq`). Replacing `p1` and `q1` by `p1.merge q1` imposes `c/True` and `d/True` simultaneously and discards total answer sets that satisfy `p` via `p1` with `c/False`.
- **Lean counterexample**:
  - `Papers.arxiv_2109_08681.disjMerge_paper_counterexample` (`TopDownIgASP.lean`): on the tight acyclic program `disjMergeProgram` (`a. d. p :- a, d, not b. q :- a, c, not b. n :- p. n :- q. :- not n.`), `{.a, .d, .p, .n}` is the unique answer set; its projection `{.a, .d}` onto `{a, b, c, d}` extends `p1Partial`, whereas `{.a, .d}` extends neither `p1Partial.merge q1Partial` (which requires `c/True`) nor `p2Partial` (which requires `a/False`).
- **Amended characterizations**:
  - `Papers.arxiv_2109_08681.exists_extends_disjMerge_iff`, `Papers.arxiv_2109_08681.setOf_extends_subset_of_subsumes`, and `Papers.arxiv_2109_08681.exists_extends_insert_of_subsumes` (`TopDownIgASP.lean`): retaining candidate branches via set union `disjMerge` preserves exact disjunctive extension coverage, and a branch `μ₂` may be pruned without loss when subsumed by a less specific candidate `μ₁.Subsumes μ₂`.

### 4. Well-Foundedness Requirement in Causal Justification

- **Source location**: `arXiv:2109.08681v1`, Section 5 (*Causal Justification*, ``, `example.tex` lines 344–345).
- **Source statement**: The justification procedure selects the effective outgoing edges under an interpretation and states that if all ending nodes of those effective outgoing edges are `True`, the answer set is justified.
- **Note**: Having every effective outgoing edge end at a `True` node (`∀ u v, (effectiveSubgraph G M).Adj u v → v ∈ M`) is necessary for every answer set (`effectiveSubgraph_target_mem_of_isAnswerSet`), and together with `facts ⊆ M` characterizes *classical models* (`isClassicalModel_toUnaryProgram_iff_effectiveEdge`). Even when combined with incoming effective-edge support for every atom in `M`, it holds on non-well-founded models of positive cycles that are not answer sets.
- **Lean counterexample**:
  - `Papers.arxiv_2109_08681.effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet` (`CausalJustification.lean`): on the positive two-cycle `{ p :- q., q :- p. }` (`(depGraph (Set.range posCycleTwoIndexed)).toUnaryProgram ∅`) with `M = Set.univ`, every effective outgoing edge ends in `M` and every atom in `M` has an incoming effective edge, yet `Set.univ` is not an answer set.
- **Amended characterizations**:
  - `Papers.arxiv_2109_08681.isAnswerSet_iff_wellFoundedJustification` and `Papers.arxiv_2109_08681.isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded` (`CausalJustification.lean`): `M` is an answer set if and only if `M` is a classical model (every effective outgoing edge ends in `M` and `facts ⊆ M`) and admits a well-founded causal justification (equivalently, on `G.toUnaryProgram facts`, a well-founded spanning justification subdigraph `D ≤ effectiveSubgraph G M` supplying an incoming edge to every derived atom `v ∈ M \ facts`).

## Source & Attribution

- **Title**: *Graph Based Answer Set Programming Solver Systems*
- **Author(s)**: Fang Li
- **Copyright**: Copyright © 2021 Fang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.08681 (`arXiv:2109.08681v1`); DOI: https://doi.org/10.4204/EPTCS.345.44; EPTCS 345, 2021, pp. 276–285
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Deductive coverage**: Every mathematical definition, graph representation and transformation, example program, cycle-parity classification, splitting and edge-pruning simplification result, top-down partial-model merging operation, query and unconstrained-program reduction, and causal-justification theorem across Sections 2–5 of `arXiv:2109.08681v1` is formalized and proved without `sorry`.
- **Empirical benchmarks**: The Python/NetworkX versus Clingo execution-time comparisons in Tables 1 and 2 (Section 3.2) are empirical runtime measurements rather than formal mathematical claims and lie outside the deductive scope.
- **Statement discrepancies**: Four subtle mathematical discrepancies in the informal statements of `arXiv:2109.08681v1` (the CNR-to-DG transformation on positive cycles, non-overlapping odd and even cycles inside a single strongly connected virtual node, pairwise merge replacement in disjunctive model merging, and well-foundedness in causal justification) are documented in `## Formalization Notes` with concrete counterexamples and exact repaired characterizations.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2109_08681` and are exported via the umbrella module `Papers/arxiv_2109_08681.lean`:

1. **`Papers/arxiv_2109_08681/ProgramDependencyGraph.lean`** (*Section 2: Dependency Graph*):
   - Propositional normal ASP rules, headless constraints, Gelfond–Lifschitz reduct semantics (`NormalRule`, `ConstraintRule`, `ASPProgram`, `IsClassicalModel`, `IsSupportedModel`, `IsAnswerSet`, `ASPProgram.IsAnswerSet`), and Approximation Fixpoint Theory bridge (`aftApproximator`, `isSupportedModel_iff_aft`, `isAnswerSet_iff_aft`).
   - Signed literal dependency graphs (`SignedDigraph`, `depGraph`, `SignedDigraph.toUnaryProgram`), non-uniqueness of conventional dependency graphs on Programs 1 and 2 (`depGraph_program1_eq_program2`, `exists_programs_same_depGraph_ne_answerSets`), and injectivity of the Conjunction Node Representation (`cnrGraph`, `cnrGraph_injective`, `not_nonempty_iso_cnrGraph_prog1_prog2`).
   - De Morgan CNR-to-dependency-graph transformation (`SignedDigraph.negateConjunctionNodes`, `cnrTransformedProgram`, `depGraph_cnrTransformedProgram`), unconditional supported-model equivalence (`cnrTransformedProgram_supportedModel_iff`), Fages' theorem and answer-set equivalence on tight programs (`IsTight`, `isAnswerSet_iff_isSupportedModel_of_isTight`, `cnrTransformedProgram_answerSet_iff_of_isTight`), and positive-cycle counterexamples (`cnr_positive_cycle_multi_counterexample`, `cnr_positive_cycle_two_counterexample`).
   - Headed versus headless constraint representations (`encodeHeadlessConstraints`, `isAnswerSet_encodeHeadlessConstraints_iff`, `program3`, `program4`, `isAnswerSet_insert_fact_program3_iff`, `not_isAnswerSet_program4_with_fact`).
2. **`Papers/arxiv_2109_08681/BottomUpGrASP.lean`** (*Sections 3.1–3.2: Cycles, Condensation, and Splitting*):
   - Signed directed walks (`EdgeSign`, `SignedWalk`), exclusive cycle trichotomy (`SignedWalk.cycle_trichotomy`), and complete answer-set semantics of isolated signed `n`-cycles (`isolatedSignedCycleProgram`, `not_isAnswerSet_isolatedSignedCycle_of_odd`, `answerSets_isolatedSignedCycle_of_even_pos`, `isAnswerSet_isolatedSignedCycle_of_zero_iff`, `evenTwoCycleProgram`, `oddThreeCycleProgram`).
   - Root nodes (`IsRootNode`, `mem_iff_fact_mem_of_isRootNode`), virtual-node condensation via strongly connected components (`exists_root_virtualNode`), the Lifschitz–Turner Splitting Theorem (`IsSplittingSet`, `isSplittingSet_of_isSource_condensation`, `bottomProgram`, `partialEvalTop`, `splitting_theorem`), and independent virtual-node world multiplication (`disjoint_programs_answerSets_equiv`, `four_worlds_regular_and_two_even_cycles`).
3. **`Papers/arxiv_2109_08681/CycleBreaking.lean`** (*Section 3.2: Propagation Rules, Corollary 1, and Cycle Breaking*):
   - Signed outgoing-edge propagation and failure-to-prove characterization (`propagate_pos_of_isClassicalModel`, `propagate_neg_of_isClassicalModel`, `not_mem_iff_forall_not_satisfiesBody_of_isSupportedModel`).
   - Corollary 1 edge-removal simplifications for `False` and `True` nodes (`SignedDigraph.removePosOutEdges`, `isAnswerSet_removePosOutEdges_iff`, `not_isAnswerSet_of_false_and_incoming_satisfied`, `removeIncomingEdges_falseNode_spurious_witness`, `SignedDigraph.removeNegOutEdges`, `isAnswerSet_removeNegOutEdges_iff`, `SignedDigraph.pruneTrueNode`, `isAnswerSet_pruneTrueNode_iff_of_mem_facts`, `isAnswerSet_and_mem_iff_pruneTrueNode_insert`, `isAnswerSet_and_mem_iff_pruneTrueNode_of_neg_adj`).
   - Virtual-node cycle breaking: positive-only root virtual nodes (`no_neg_internal_edge_of_no_neg_cycle_in_scc`, `disjoint_carrier_of_no_neg_cycles_in_root_virtualNode`), odd-cycle truth necessity (`exists_mem_vertices_of_isOddNegCycle`), unique world selection on overlapping odd and even cycles (`overlappingOddEvenProgram`, `isAnswerSet_overlappingOddEvenProgram_iff`), the 5-atom non-overlapping hybrid SCC counterexample (`nonOverlappingOddEvenSCC_counterexample`), and the induced-subdigraph external effective-edge criterion (`exists_external_effective_edge_of_induced_unsatisfiable`, `exists_external_effective_edge_of_iso_isolatedOddCycle`).
4. **`Papers/arxiv_2109_08681/TopDownIgASP.lean`** (*Section 4.1: Top-Down Reasoning, Cycle Detection, and Model Merging*):
   - Effective edges (`IsEffectiveEdge`, `effectiveSubgraph`), conjunctive and disjunctive support conditions (`isSupportedModel_toUnaryProgram_iff_conj_disj`), and the Program 5 proof-tree benchmark (`program5`, `program5_open_satisfies_iff`, `isAnswerSet_program5_iff`).
   - Backward-chaining presumed-value traces (`PresumedTrace`) and closed-cycle sign-parity / intermediate `False`-node classification (`PresumedTrace.end_bool_eq`, `PresumedTrace.exists_presumedAt_false_iff_negStepCount_pos`, `PresumedTrace.cycle_parity_classification`, `cycle_trace_benchmarks`).
   - Three-valued partial models (`PartialModel`), exact conjunctive merging (`conjMerge`, `exists_extends_conjMerge_iff`, `conjMerge_paper_example`), disjunctive merge-replacement degeneracy and acyclic counterexample (`setOf_extends_merge_eq_inter`, `extends_merge_eq_union_iff_eq`, `disjMerge_paper_counterexample`), exact set-union disjunctive merging and subsumption pruning (`disjMerge`, `exists_extends_disjMerge_iff`, `setOf_extends_subset_of_subsumes`), and forward propagation (`forwardPropagateStep`, `extends_iterate_forwardPropagateStep`, `forwardPropagateStep_paper_example`).
5. **`Papers/arxiv_2109_08681/CausalJustification.lean`** (*Section 4.1 & Section 5: Queries, Unconstrained Conversions, and Causal Justification*):
   - Query-to-constraint reductions (`ASPProgram.addPositiveQuery`, `ASPProgram.addNegativeQuery`, `braveEntails_iff_addPositiveQuery`, `queryExampleProgram`) and unconstrained-program conversions via fact-negation constraints and per-WCC excluded-middle CNR gadgets with maximum-in-degree representative selection (`ASPProgram.addFactConstraints`, `ASPProgram.addExcludedMiddleConstraints`, `wccExcludedMiddleCNRProgram`, `isAnswerSet_wccExcludedMiddleCNRProgram_proj_iff`, `exists_max_inDegree_in_wcc`, `maxInDegreeWCCRep`, `isAnswerSet_wccExcludedMiddleCNRProgram_maxInDegree_iff`).
   - Effective outgoing-edge soundness (`effectiveSubgraph_target_mem_of_isAnswerSet`), insufficiency of target checking alone on positive cycles (`effectiveSubgraph_target_mem_not_sufficient_for_isAnswerSet`), and exact answer-set characterizations via well-founded causal justifications and spanning justification subdigraphs (`IsWellFoundedJustification`, `isAnswerSet_iff_wellFoundedJustification`, `isAnswerSet_toUnaryProgram_iff_effectiveSubgraph_wellFounded`).
