# Bass-Serre Theory for Groupoids (`arxiv-2107.09576`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Bass-Serre theory for groupoids*
- **Author(s)**: Giulia dal Verme, Thomas Weigel
- **Copyright**: Copyright © 2021 Giulia dal Verme, Thomas Weigel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09576 (`arXiv:2107.09576v2`); DOI: https://doi.org/10.1016/j.jpaa.2025.108074; Journal of Pure and Applied Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, constructions, lemmas, propositions, theorems, corollaries, and worked examples of Giulia dal Verme and Thomas Weigel, *Bass-Serre theory for groupoids* (`arXiv:2107.09576v2`), inside `namespace Papers.arxiv_2107_09576`.

- **Canonical carriers**: Graphs use `TauCeti.SerreGraph` (`SerreGraph.Hom`, `SerreGraph.IsTree`, `SerreGraph.SpanningTree`, `SerreGraph.IsOrientation`, `SerreGraph.dist`, `SerreGraph.GeomEdge`); groupoids use `CategoryTheory.Groupoid`, `CategoryTheory.Subgroupoid`, `Quiver.Total`, `TauCeti.IsTopologicalGroupoid`, and `PaperLib.CategoryTheory.Groupoid.NormalSubgroupoid`.
- **Generality and Source Repairs**: Source discrepancies and specification clarifications in `arXiv:2107.09576v2` are documented below under `## Formalization Notes` with concrete counterexamples proved in `Papers/arxiv_2107_09576/Examples.lean`. In particular, Sections 6–7 are formalized for arbitrary **rooted graphs of groupoids** (`GraphOfGroupoids.IsRootedAt`), which simultaneously generalizes wide graphs of groupoids (`GraphOfGroupoids.IsWide.isRootedAt`) and realizes desingularizations of disconnected groupoids (`theorem_A`), while also providing the wide specialization when the groupoid is connected (`exists_wide_desingularization`, `theorem_A_wide`).

## Module Map

| Module | Source Sections | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2107_09576/Preliminaries.lean` | Sec. 2.1–2.3, Sec. 3, Sec. 5.2 | `star`, `valence`, `IsForest`, `GraphIso`, `IsStrong`, `IsStrong.totalMap_injective_iff_ker_eq_discrete` (`prop:homoinjker`), `GroupoidIso`, `GroupoidAction`, `Coset`, `Conjugation`, `conjFunctor_totalMap_injective` (`lem:injconj`) |
| `Papers/arxiv_2107_09576/GraphAction.lean` | Sec. 3.1–3.2, Sec. 5.1–5.2 | `GroupoidGraphAction`, `fiberGraph`, `HasNoInversions`, `quotientGraph`, `IsGForest`, `cayleyGraph`, `isGeneratingSystem_iff_forall_cayleyFiber_connected` (`prop:cayley`), `PartialSection`, `sectionStabilizer`, `exists_parented_partialSections_partition` (`cl:parsec`) |
| `Papers/arxiv_2107_09576/PartialIsos.lean` | Sec. 4 | `PartialIso`, `GraphOfPartialIsos`, `ForestOfPartialIsos`, `TreeOfRepresentatives` |
| `Papers/arxiv_2107_09576/GraphOfGroupoids.lean` | Sec. 4 | `GraphOfGroupoids`, `IsWide`, `IsRootedAt`, `rootObj`, `restrictSpanningTree` |
| `Papers/arxiv_2107_09576/TreeOfRepresentatives.lean` | Sec. 5.2 | `edgeSectionStabilizer`, `ConcreteTreeOfReps`, `exists_treeOfRepresentatives` (`prop:arboretumrep`), `exists_fundamentalDomain_subforest` |
| `Papers/arxiv_2107_09576/DesingularizationCoherent.lean` | Sec. 5.2 | `Desingularization` (`def:desing`), `vtxToG`, `edgeToG`, `isRootedAt`, component-coherent section and edge-partition API |
| `Papers/arxiv_2107_09576/Desingularization.lean` | Sec. 5.2 | `exists_desingularization` (`thm:desingular`), `exists_wide_desingularization` |
| `Papers/arxiv_2107_09576/FreeGroupoid.lean` | Sec. 6.1 | `FreeObj`, `FreeExpr`, `FreeHom`, `freeVtx`, `freeEdge`, `Free.lift` |
| `Papers/arxiv_2107_09576/FreeGroupoidWords.lean` | Sec. 6.1 | `GogWord`, `IsReduced`, `IsSerreReduced`, `CosetRed`, `LenRed`, `unique_reduced_word` (`thm:uniqreducedword`), `britton_lemma` (`lem:brit`) |
| `Papers/arxiv_2107_09576/FundamentalGroupoid.lean` | Sec. 6.1 | `Pi1Obj`, `Pi1.lift`, `Pi1.lift_unique`, `Pi1.hom_ind`, `pi1IsoFreeRoot`, `pi1Vtx_totalMap_injective`, `pi1_britton_lemma` |
| `Papers/arxiv_2107_09576/EdgeSubgroupoids.lean` | Sec. 6.2 | `absEdge`, `epsNat`, `pi1VtxSubgroupoid`, `pi1EdgeSubgroupoid`, `pi1AbsEdgeSubgroupoid`, `mem_pi1EdgeSubgroupoid_arrows_iff` / `mem_pi1AbsEdgeSubgroupoid_arrows_iff_rev` / `mem_pi1AbsEdgeSubgroupoid_arrows_iff_inter` (`rem:welldef`) |
| `Papers/arxiv_2107_09576/BassSerreForest.lean` | Sec. 6.2 | `bassSerreForest` (`def:BSforest`), `bsAction`, `bsAction_hasNoInversions`, `bsAction_vertex_stab_iff`, `bsAction_edge_stab_iff`, `bsStarEquiv` |
| `Papers/arxiv_2107_09576/BassSerreTree.lean` | Sec. 6.2 | `bsFiber_disjoint_no_edge` (`rem:bsforest`), `bsFiber_isConnected`, `bassSerreForest_isAcyclic`, `bsFiber_isTree` (`prop:tree`), `bsAction_isGForest` |
| `Papers/arxiv_2107_09576/StructureTheorem.lean` | Sec. 7, Intro | `graphHom_injective_of_local_star_injective` (`lem:injhomo`), `desingPsi`, `desingPsi_isStrong`, `desingGraphHom`, `desingularization_vertex_fundamental_domain` / `desingularization_edge_fundamental_domain` (`rem:fundom`), `desingGraphHom_bijOn_star`, `desingPsiIso`, `desingGraphIso`, `structure_theorem` (`thm:structure`), `theorem_A`, `theorem_A_wide` (`th:A`) |
| `Papers/arxiv_2107_09576/Examples.lean` | Sec. 7 Example & Notes | Worked example (`sec8GraphOfGroupoids`, `sec8Pi1IsoIntPairGpd`, `sec8BSForest_isRegular_two`, `sec8ConcreteTree`) and concrete counterexamples for the formalization notes below |
| `Papers/arxiv_2107_09576.lean` | Root export | Re-exports all 15 modules above |

## Formalization Notes

All discrepancies listed below concern compiled statements or proofs in `bsgroupoids.tex` (`arXiv:2107.09576v2`, Giulia dal Verme and Thomas Weigel, *Bass-Serre theory for groupoids*). Each discrepancy is repairable: concrete counterexamples on canonical carriers are proved in `Papers/arxiv_2107_09576/Examples.lean`, and the sharp repaired theorems together with all downstream results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Standing assumption of wideness vs. disconnected groupoids (`bsgroupoids.tex:1055–1059`, `hy:standingass`, `prop:arboretumrep`, `thm:desingular`, `th:A`)

- **Source claim**: Section 4 (`bsgroupoids.tex:1055–1059`, Hypothesis 1 `\label{hy:standingass}`) imposes the standing assumption that every graph of groupoids $\mathcal{G}(\Gamma)$ has bijective object maps on all edge embeddings $\alpha_e^{(0)} : \mathcal{G}_e^{(0)} \xrightarrow{\sim} \mathcal{G}_{t(e)}^{(0)}$ (a *wide* graph of groupoids, `GraphOfGroupoids.IsWide`), while Proposition `prop:arboretumrep`, Theorem `thm:desingular`, and Theorem A (`th:A`) are stated for arbitrary groupoids $\mathcal{G}$ acting on forests without inversion.
- **Obstruction**: If $\mathcal{G}(\Gamma)$ is wide and $\Gamma$ is connected, every vertex groupoid has the same object space as $\mathcal{G}_r$, so every partial section $\sigma_v$ has full domain $\mathcal{G}^{(0)}$; in particular, in a wide `TreeOfRepresentatives` for a discrete groupoid $\mathcal{G}$, all fiber trees must have the same vertex cardinality (`erratum_wide_discrete_same_fiber_card`). For the two-object discrete groupoid `DiscreteBool` acting on the forest `err1Forest` whose two fiber trees have 1 vertex and 2 vertices respectively, no wide graph of groupoids admits a tree of representatives (`Papers.arxiv_2107_09576.erratum_wide_disconnected_obstruction` in `Examples.lean`).
- **Sharp repair**: Replace wideness in the general theory by the **rooted** condition `GraphOfGroupoids.IsRootedAt T r` (every vertex object transports along the spanning tree $T$ into the root unit space $\mathcal{G}_r^{(0)}$). Every wide graph of groupoids is rooted (`GraphOfGroupoids.IsWide.isRootedAt`). All of Sections 5–7 (`exists_treeOfRepresentatives`, `exists_desingularization`, `bsFiber_isTree`, `structure_theorem`, `theorem_A`) are proved for arbitrary rooted graphs of groupoids, and when $\mathcal{G}$ is connected we additionally prove the wide versions (`exists_wide_desingularization`, `theorem_A_wide`).

### 2. Free groupoid unit space without relation `(R1)` (`bsgroupoids.tex:1964–1968`, `thm:uniqreducedword`)

- **Source claim**: Section 6.1 (`bsgroupoids.tex:1964–1968`) defines the free groupoid $\mathcal{F}(\mathcal{G}(\Gamma))$ on the single collapsed unit space $X = \mathcal{G}_r^{(0)}$ without imposing the spanning-tree relation `(R1)` ($e_x = \mathrm{id}$ for $e \in T^1$), and Theorem `thm:uniqreducedword` asserts uniqueness of reduced words in $\mathcal{F}(\mathcal{G}(\Gamma))$.
- **Obstruction**: In a collapsed unit-space presentation without `(R1)`, distinct vertex groupoids share the same units while spanning-tree edge generators $e_z$ remain non-identity arrows between the same unit and itself (`erratum_free_groupoid_without_r1_not_unique` in `Examples.lean`), so reduced words with alternating vertex morphisms and spanning-tree edge generators fail uniqueness unless vertex unit spaces are kept disjoint until `(R1)` is imposed.
- **Sharp repair**: Construct $\mathcal{F}(\mathcal{G}(\Gamma))$ on the disjoint-union object space `FreeObj 𝒢 = Σ v : Γ.V, 𝒢.vertexGroupoid v` (as in Higgins's fundamental groupoid of a graph of groupoids). On `FreeObj 𝒢`, normal words satisfy exact uniqueness (`unique_reduced_word`, `thm:uniqreducedword`) and Britton's lemma (`britton_lemma`, `lem:brit`), and the fundamental groupoid $\pi_1(\mathcal{G}(\Gamma), T, r)$ is strictly isomorphic to the full subgroupoid of $\mathcal{F}(\mathcal{G}(\Gamma))$ on the root objects (`pi1IsoFreeRoot`).

### 3. Isotropy-group orbit step in the connectedness proof of `prop:tree` (`bsgroupoids.tex:2330`)

- **Source claim**: In the proof of Proposition `prop:tree` (`bsgroupoids.tex:2330`), connectedness of the fiber $x X_{\mathcal{G}(\Gamma)}$ is deduced by claiming $x X_{\mathcal{G}(\Gamma)} = (x \pi_1(\mathcal{G}(\Gamma)) x) \cdot \Xi$, where $\Xi$ is a single copy of the spanning tree $T$ over the unit $x$ and $x \pi_1(\mathcal{G}(\Gamma)) x$ is the isotropy group at $x$.
- **Obstruction**: Even for a wide graph of groupoids over a single edge (`err2GraphOfGroupoids`, with $\mathcal{G}_v = \mathrm{PairBool}$ and $\mathcal{G}_w = \mathcal{G}_e = \mathrm{DiscreteBool}$), the isotropy group $x \pi_1 x$ is trivial (`err2_hom_subsingleton`), whereas the fiber $x X_{\mathcal{G}(\Gamma)}$ contains two distinct vertices over $w$, so $(x \pi_1 x) \cdot \Xi$ is a strict subset of $x X_{\mathcal{G}(\Gamma)}$ (`Papers.arxiv_2107_09576.erratum_isotropy_orbit_fails_in_bsFiber` in `Examples.lean`).
- **Sharp repair**: Proposition `prop:tree` itself holds in full generality (`bsFiber_isTree` in `BassSerreTree.lean`): connectedness `bsFiber_isConnected` is proved directly by induction on expressions in `Pi1Hom` (`Pi1.hom_ind`) combined with spanning-tree paths to the root (`𝒢.exists_treePath_to_rootObj`) and `GroupoidGraphAction.smulPath`.

### 4. Unsplit parent attachment and unoriented edge partition in Section 5.2 (`bsgroupoids.tex:1585–1673`, `1793–1825`)

- **Source claim**:
  1. In the inductive proof of Proposition `prop:arboretumrep` (`bsgroupoids.tex:1585–1673`), each new partial section $\sigma_n$ at distance $k+1$ from the root is attached without partitioning its domain by the parent section at distance $k$.
  2. In the proof of Theorem `thm:desingular` (`bsgroupoids.tex:1793–1825`), edge partial sections for non-tree edges are chosen by partitioning the sets $C_{v,w}$ without first fixing a $\mathcal{G}$-invariant orientation on the non-tree edges of $F$.
- **Obstruction**:
  1. Without splitting along parent sections, a single partial section $\sigma$ can attach to two distinct parent vertices over different units, creating a cycle in the resulting quotient graph (`Papers.arxiv_2107_09576.erratum_unsplit_parent_step_cycle` in `Examples.lean`).
  2. Without fixing a $\mathcal{G}$-invariant orientation first, two distinct darts $e_1, e_2$ originating at the same base vertex can lie in distinct $\mathcal{G}$-orbits while $e_2$ lies in the $\mathcal{G}$-orbit of $\bar{e}_1$, causing the $\mathcal{G}$-saturation of $\bar{e}_1$ to overlap that of $e_2$ and violating pairwise disjointness of edge saturations (`Papers.arxiv_2107_09576.erratum_unoriented_edge_saturation_overlap` in `Examples.lean`).
- **Sharp repair**: In `TreeOfRepresentatives.lean` and `DesingularizationCoherent.lean`, the inductive step splits child sections by parent index (`exists_compCoherent_parented_partition`) and chooses a $\mathcal{G}$-invariant orientation (`exists_invariant_orientation`) before partitioning non-tree darts (`exists_compCoherent_edge_partition`), yielding complete proofs of `exists_treeOfRepresentatives` (`prop:arboretumrep`) and `exists_desingularization` (`thm:desingular`).

### 5. Object-injectivity (`IsStrong`) in Proposition 2.4 (`bsgroupoids.tex:483`, `prop:homoinjker`)

- Source Proposition 2.4 asserts that a groupoid homomorphism $\phi : \mathcal{G} \to \mathcal{H}$ is injective iff $\ker \phi = \mathcal{G}^{(0)}$, which fails for functors that are faithful and kernel-trivial but not injective on objects. The formalization adds `IsStrong F` (equivalent to `Function.Injective F.obj`, `isStrong_iff_obj_injective`) in `IsStrong.totalMap_injective_iff_ker_eq_discrete` (`Preliminaries.lean`).

### 6. Inversion-equivariance (`rev_smulE`) in Definition 3.12 and Proposition 3.15 (`bsgroupoids.tex:743`, `881`)

- Source Definition 3.12 defines a groupoid action on a graph without explicitly requiring equivariance of edge reversal, without which the quotient reversal map $\overline{\mathcal{G} * e} = \mathcal{G} * \bar{e}$ in Proposition 3.15 is ill-defined on graphs with parallel edges or loops. `GroupoidGraphAction` (`GraphAction.lean`) adds `rev_smulE`, making `quotientSrc`, `quotientTgt`, and `quotientRev` well-defined.

### 7. Wide subgroupoid generation in Proposition 3.22 (`bsgroupoids.tex:1004`, `prop:cayley`)

- An admissible system $S \subseteq \mathcal{G}$ contains no units, so an isolated object with no incident non-unit arrows has a connected (single-vertex) Cayley fiber even though it is not reached by the raw subgroupoid generated by $S$. `IsGeneratingSystem` (`GraphAction.lean`) is defined via `generatedWideSubgroupoid S = ⊤` (joining `Subgroupoid.discrete`), giving the exact equivalence `isGeneratingSystem_iff_forall_cayleyFiber_connected` (and `generatedWideSubgroupoid_eq_generatedSubgroupoid_of_forall_exists` when every object has an incident arrow).

### 8. Explicit countable-fiber hypothesis from Section 5.1 (`cl:parsec`, `prop:arboretumrep`, `thm:desingular`, `th:A`)

- Section 5.1 defines fiber spaces to have countable fibers $\pi^{-1}(x)$, and this standing convention is not repeated in the statements of Theorem 5.4 (`cl:parsec`), Proposition 5.7 (`prop:arboretumrep`), Theorem 5.10 (`thm:desingular`), and Theorem A (`th:A`). The formalization states `[∀ x, Countable {v // M.vertexAction.momentum v = x}]` explicitly (generalizing Remark 5.1 by not requiring $\mathcal{G}$ itself to be countable).

### 9. Orientation convention between Definition 5.9 (`def:desing`) and Proposition 7.2

- Definition 5.9 (`def:desing`) specifies $o(\sigma_e(x)) = \sigma_{o(e)}(x)$ and $g_e \cdot t(\sigma_e(x)) = \sigma_{t(e)}(y)$ for $e \in \Gamma_+^1$, whereas Section 7 (`bassSerreForest` and Proposition 7.2) places the edge generator $e_z$ on the origin side (`srcToAbsEdge`). The formalization reconciles the two conventions via the orientation complement `isOrientation_compl D.hO` (`EdgeSubgroupoids.lean`) in `desingGraphHom` (`StructureTheorem.lean`).

## Verification

Build and verify the package with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2107_09576
```
