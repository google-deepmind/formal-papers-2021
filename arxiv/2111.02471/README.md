# Generalized Integer Splines on Arbitrary Graphs (`arXiv:2111.02471`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs* (`arXiv:2111.02471`; published in *Discrete Mathematics*, 2023, DOI `10.1016/j.disc.2022.113139`).

## Formalization Notes

Target source: Lauren L. Rose and Jeff Suzuki, *Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471` (`journal.tex`, compiled text strictly prior to `\end{document}`; published in *Discrete Mathematics*, 2023, DOI `10.1016/j.disc.2022.113139`).

### 1. Note

#### 1.1. `K_4` Worked Basis Element `M_3` (Section 4, Example 4.4, line 599)

- **Compiled statement**: In the worked basis construction for $K_4$ with edge weights $\{1,2\} \mapsto 6$, $\{1,3\} \mapsto 6$, $\{1,4\} \mapsto 12$, $\{2,3\} \mapsto 20$, $\{2,4\} \mapsto 15$, and $\{3,4\} \mapsto 8$ (Figure 6a), after setting $g_1 = g_2 = 0$ and obtaining the minimal leading value $g_3 = [12, 20] = 60$, line 599 states: *"We can let $g_4 = 0$, which gives us a basis element $M_3 = (0, 0, 60, 0)$."*
- **Note**: In $G_3$ (after collapsing $v_4$), $g_4$ does not appear, so any preimage $M_3 = (0, 0, 60, g_4) \in S_{K_4}$ must still satisfy all edge congruences of $K_4$ incident to $v_4$, namely $g_4 \equiv 0 \pmod{12}$, $g_4 \equiv 0 \pmod{15}$, and $g_4 \equiv 60 \pmod{8}$. Setting $g_4 = 0$ violates the edge $\{v_3, v_4\}$ of weight $8$ because $60 \not\equiv 0 \pmod{8}$.
- **Counterexample in Lean**: [`Papers.arxiv_2111_02471.k4_erratum_0_0_60_0_not_mem`](Papers/arxiv_2111_02471/ExampleK4.lean) proves on the genuine `K_4` graph [`k4Graph`](Papers/arxiv_2111_02471/ExampleK4.lean) and edge weight function [`k4Weight`](Papers/arxiv_2111_02471/ExampleK4.lean) (which satisfy [`k4Graph_simple`](Papers/arxiv_2111_02471/ExampleK4.lean), [`k4Graph_connected`](Papers/arxiv_2111_02471/ExampleK4.lean), and [`k4Weight_pos`](Papers/arxiv_2111_02471/ExampleK4.lean)) that `![0, 0, 60, 0]` is not an element of `splineSubmodule k4Graph k4Weight`.
- **Formalized statement**: Taking $g_4 = 60$ satisfies $60 \equiv 0 \pmod{12}$, $60 \equiv 0 \pmod{15}$, and $60 \equiv 60 \pmod{8}$, giving the minimal flow-up basis element $M_3 = (0, 0, 60, 60)$ verified in [`k4_flowUpBasis_example`](Papers/arxiv_2111_02471/ExampleK4.lean).

#### 1.2. Stage-Graph Path-Uniqueness Proof Step (Section 5, Proof of Theorem 5.4, line 724)

- **Compiled statement**: In the proof of Theorem 5.4, after introducing the stage graph $G_i$ on vertices $\{v_1, \dots, v_i\}$ and edge labels $c_j$ on edges $e_j$ incident to $v_i$, line 724 states: *"For each $j$, the edge $e_j$ with label $c_j$ is the only path from $v_i$ to $v_j$ in $G_i$. By Lemma 1.3, this means that $c_j = [\mathcal{P}_{ij}]$."*
- **Note**: The stage graph $G_i$ is obtained by collapsing $v_{i+1}, \dots, v_n$ and need not be a star at $v_i$; edges between $v_j$ and other vertices in $\{v_1, \dots, v_{i-1}\}$ can create additional simple paths from $v_i$ to $v_j$ in $G_i$, and their edge-weight GCDs need not divide $c_j$. Consequently, both the claim that $e_j$ is the unique path in $G_i$ and the equality $c_j = [\mathcal{P}_{ij}]$ fail in general.
- **Counterexample in Lean**: [`Papers.arxiv_2111_02471.k3_erratum_lcmGcdPaths_ne_weight`](Papers/arxiv_2111_02471/LeadingTermExamples.lean) exhibits $K_3$ ([`cycleThree`](Papers/arxiv_2111_02471/SplineModule.lean)) with positive edge weights `(3, 3, 2)` ([`cycleThreeWeight`](Papers/arxiv_2111_02471/SplineModule.lean)), satisfying [`cycleThree_simple`](Papers/arxiv_2111_02471/SplineModule.lean), [`cycleThree_connected`](Papers/arxiv_2111_02471/SplineModule.lean), and `IsPosWeight`, at stage $i = 3$ ($G_3 = K_3$): between vertices $v_3$ (`2`) and $v_1$ (`0`) there exist two distinct simple paths (direct edge weight `2` and two-edge path weights `3, 3`), yielding `lcmGcdPaths cycleThree A 2 0 = 6 ≠ 2 = A 2`.
- **Amended proof**: Although the intermediate equality $c_j = [\mathcal{P}_{ij}]$ fails individually, the theorem's conclusion $L(M_i) = [[\mathcal{P}_{i1}], \dots, [\mathcal{P}_{i, i-1}]]$ remains valid in full generality. [`collapseStageGraph_stLcm_eq_lcm_lcmGcdPaths`](Papers/arxiv_2111_02471/LeadingTerms.lean) proves it directly without invoking unique paths: every simple path $p$ from $v_i$ to $v_j$ ($j < i$) in $G_i$ begins with some edge $e$ incident to $v_i$ in $G_i$, so its path-GCD divides $A_i(e)$ and hence divides the stage star-LCM, while every incident edge $e$ at $v_i$ in $G_i$ provides a one-edge simple path to its other endpoint $v_j$ ($j < i$).

### 2. Routine Formalization Conventions

Several minor typographical slips and standard tacit hypotheses in `journal.tex` are handled directly in the formalization without affecting mathematical validity:

- Edge weights are explicitly guarded by `IsPosWeight G A` (`∀ e ∈ E(G), 0 < A e`) where strict positivity is required (Section 1, line 150), and graph finiteness (`Finite V(G)`, `Finite E(G)`) and connectedness (`G.Connected`) are stated explicitly on finite/connected graph theorems. In Lemma 2.8 (Section 2, line 327), `starClique_preconnected` captures vacuous reachability when removing the sole vertex of a `1`-vertex graph leaves an empty vertex set, while `starClique_connected` adds the standard nonemptiness hypothesis `(V(G) \ {v}).Nonempty` required for `Graph.Connected`.
- Minor index, label, and figure-macro slips in the text — such as `\mathcal{F}_k` for `\mathcal{F}_i` in Definition 3.3, `\phi(\mathcal{F})` for `\phi(\mathcal{F}_i)` in Theorem 4.1, `where i < j` for `j < i` in Theorem 5.4, the `\kfour` TikZ macro at line 57 printing `6` on edge `g_1 g_4` whereas Figure 6 (`k4collapse1.png`), Figure 8 (`spline_nocollapse1.png`–`3.png`), and Examples 4.4 and 5.5 use weight `12`, and `g_3 g_4 g_1` for `g_2 g_3 g_4 g_1` with edge weights `20, 8, 12` in Example 5.5 — are aligned with their mathematical intent in the formal statements.

## Source & Attribution

- **Title**: *Generalized integer splines on arbitrary graphs*
- **Author(s)**: Lauren L. Rose, Jeff Suzuki
- **Copyright**: Copyright © 2023 Lauren L. Rose, Jeff Suzuki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02471 (`arXiv:2111.02471v1`); DOI: https://doi.org/10.1016/j.disc.2022.113139; *Discrete Mathematics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text**: Formalizes all compiled definitions, lemmas, theorems, corollaries, and worked examples in `journal.tex` (Sections 1–5 strictly prior to `\end{document}`, matching the *Discrete Mathematics* 2023 published version). Un-`\input`ed draft files (`extras.tex`) and post-`\end{document}` draft notes in `journal.tex` are excluded.
- **Discrepancies**: Two compiled-source discrepancies (the $K_4$ basis vector $M_3 = (0, 0, 60, 0)$ in Example 4.4 and the unique-path step in the proof of Theorem 5.4) are documented with compiling Lean counterexamples and repairs in `## Formalization Notes`.

## Module Overview

The umbrella module [Papers/arxiv_2111_02471.lean](Papers/arxiv_2111_02471/) re-exports fourteen focused submodules built inside `namespace Papers.arxiv_2111_02471` on `Mathlib`'s multigraph type `Graph α β` and `TauCeti`'s multigraph and integer Chinese Remainder APIs:

| Module | Main Contents | Source Correspondence (`journal.tex`) |
|:--- |:--- |:--- |
| [ChineseRemainder.lean](Papers/arxiv_2111_02471/ChineseRemainder.lean) | GCD–LCM distributivity (`nat_lcm_gcd_right`, `finset_gcd_lcm_right`), simultaneous congruence equivalence, and the non-coprime Chinese Remainder Theorem (`exists_forall_modEq_fin_iff`, `modEq_lcm_of_forall_modEq_fin`). | Section 1: Lemma 1.3, Theorem 1.4 |
| [SplineModule.lean](Papers/arxiv_2111_02471/SplineModule.lean) | Spline `ℤ`-submodule `splineSubmodule`, positivity predicate `IsPosWeight`, `3`-cycle `cycleThree`, flow-up classes `flowUpClass`, leading term `leadingTerm`, minimality `IsMinimalFlowUp`, and basis theorem `flowUpBasisOfMinimal` with converse `isMinimalFlowUp_of_flowUpBasis`. | Section 1: Definition 1.1, Example 1.2 (Figure 1); Section 3: Definitions 3.1–3.3, Theorem 3.4 |
| [GraphCollapse.lean](Papers/arxiv_2111_02471/GraphCollapse.lean) | Star subgraphs `starSubgraph`, clique predicates `IsCliqueOn`/`IsDClique`, star-clique operation `starClique`, edge collapse `edgeCollapseAt`/`collapseMultiEdges`, and edge-weight positivity preservation. | Section 2: Definitions 2.1–2.2, 2.6 |
| [CollapseReduction.lean](Papers/arxiv_2111_02471/CollapseReduction.lean) | Combined vertex collapse `collapseVertex`, iterated collapse `collapseVertexList`, connectivity preservation (`starClique_connected`, `collapseVertexList_connected`), and reduction to `K_2` or a single vertex (`exists_collapseVertexList_to_k2`, `exists_collapseVertexList_to_singleton`). | Section 2: Lemmas 2.8, 2.9 |
| [CollapseExamples.lean](Papers/arxiv_2111_02471/CollapseExamples.lean) | Leaf deletion (`leafDeletion_example`), path contraction (`pathContraction_example`), `Y`-`Δ` transform (`yDelta_example`), and parallel-edge collapse (`bananaCollapse_example`). | Section 2: Examples 2.3–2.5, 2.7 (Figures 2–5) |
| [ReductionHom.lean](Papers/arxiv_2111_02471/ReductionHom.lean) | Coordinate restriction `splineRestrict`, star-clique homomorphism `starCliqueRestrict`, surjectivity via CRT (`starCliqueRestrict_surjective`), kernel flow-up union `ker_starCliqueRestrict_eq_flowUp`, and edge-collapse invariance (`edgeCollapseAt_splineSubmodule_eq`, `collapseMultiEdgesEquiv`). | Section 3: Theorems 3.6, 3.7 |
| [IteratedReduction.lean](Papers/arxiv_2111_02471/IteratedReduction.lean) | Iterated collapse homomorphism `collapseVertexListRestrict`, surjectivity (`collapseVertexListRestrict_surjective`), kernel flow-up union `ker_collapseVertexListRestrict_eq_flowUp`, reduction onto `S_{K_2}` (`restrictToK2_surjective`), and `Y`-`Δ` kernel span (`yGraph_reduction_example`). | Section 3: Example 3.5, Theorem 3.8, Corollary 3.9 |
| [BasisSplitting.lean](Papers/arxiv_2111_02471/BasisSplitting.lean) | Reverse-tail lists `reverseTailVertexList`, prefix ordering `prefixOrdering`, flow-up preservation (`image_flowUpClass_collapseVertexListRestrict`, `isMinimalFlowUp_collapseVertexListRestrict_iff`), glued bases `flowUpBasis_of_split`, and direct-product splitting `splineSubmodule_equiv_prod_ker`. | Section 4: Theorem 4.1 (parts 1–5) |
| [StageCollapse.lean](Papers/arxiv_2111_02471/StageCollapse.lean) | Star-LCM weight `stLcm`, complete collapse stage graphs `collapseStageGraph` and weights `collapseStageWeight`, stage kernels `collapseStageKer`, and canonical star-LCM generators `collapseStageGen`. | Section 4: Definition 4.2, Theorem 4.3 (setup and part 3) |
| [BasisConstruction.lean](Papers/arxiv_2111_02471/BasisConstruction.lean) | Stage kernel rank-`1` freeness (`collapseStageKer_free_and_finrank`, `collapseStageKerBasis`), preimage minimal flow-up bases (`exists_completeCollapse_preimages`, `completeCollapse_preimage_flowUpBasis`), direct-sum decomposition `completeCollapse_directSum_equiv`, and `leadingTerm_eq_stLcm_of_isMinimalFlowUp`. | Section 4: Theorem 4.3 (parts 1–4) |
| [ExampleK4.lean](Papers/arxiv_2111_02471/ExampleK4.lean) | Complete graph `k4Graph` and weights `k4Weight`, worked flow-up basis `k4_flowUpBasis_example`, stage star-LCM check `k4_collapseStage_stLcm`, and formalization note counterexample `k4_erratum_0_0_60_0_not_mem`. | Section 4: Example 4.4 (Figure 6) |
| [PathInvariance.lean](Papers/arxiv_2111_02471/PathInvariance.lean) | Walk weight GCD `walkWeightGcd`, simple-path finiteness `finite_isPath`, path-GCD LCM invariant `lcmGcdPaths`, and invariance under star-clique (`lcmGcdPaths_starClique`), edge collapse (`lcmGcdPaths_edgeCollapseAt`, `lcmGcdPaths_collapseMultiEdges`), and iterated collapse (`lcmGcdPaths_collapseVertexList`). | Section 5: Lemmas 5.1, 5.2, Corollary 5.3 |
| [LeadingTerms.lean](Papers/arxiv_2111_02471/LeadingTerms.lean) | `Module.Basis`-level splitting `flowUpBasis_of_split_bases`, path leading-term formulas `leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis` and `abs_leadingTerm_eq_lcm_lcmGcdPaths_of_flowUpBasis`, and first-zero path equivalence `lcmGcdFirstZeroPaths_eq_lcm_lcmGcdPaths`. | Section 4 (Theorem 4.1, part 4); Section 5: Theorem 5.4, first-zero paths |
| [LeadingTermExamples.lean](Papers/arxiv_2111_02471/LeadingTermExamples.lean) | Path-based `K_4` worked leading-term calculation `k4_leadingTerms_by_paths_example` and `K_3` counterexample `k3_erratum_lcmGcdPaths_ne_weight`. | Section 5: proof of Theorem 5.4, Example 5.5 (Figure 8) |
