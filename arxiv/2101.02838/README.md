# Completeness-Resolvable Graphs (`arXiv:2101.02838`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Completeness-resolvable graphs*
- **Author(s)**: Min Feng, Xuanlong Ma, Huiling Xu
- **Copyright**: Copyright © 2022 Min Feng, Xuanlong Ma, Huiling Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.02838 (`arXiv:2101.02838v1`, 2021); DOI: https://doi.org/10.1007/s00373-021-02447-x (*Graphs and Combinatorics*, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the inline [Formalization Notes](#formalization-notes) section below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, remarks, and examples in `main.tex` (`arXiv:2101.02838`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
and zero external axiomatized theorems (including direct proofs of the cited
Chartrand–Eroh–Johnson–Oellermann metric-dimension theorems). All declarations live strictly inside
`namespace Papers.arxiv_2101_02838` and follow the paper's standing graph assumption of finite
simple graphs with at least two vertices (`[Fintype V] [Nontrivial V]`).

### Source Discrepancies Repaired

Two statements in `main.tex` admit counterexamples as originally
stated and are formalized with compiling counterexamples alongside sharp repaired characterizations
(see [Formalization Notes](#formalization-notes) for full details):

1. **Lower-bound attainment for $H_1$-minimal graphs** (Section 4.1, Corollary 4.7(i)):
   Having $L_i(H_2) = E(H_2)$ at a minimum-degree vertex $i$ of $H_1$ is necessary for
   $|E(H_2)| = 2^{k - \delta(H_1) - 1}$, but not sufficient unless $L_i(H_2)$ is also a minimal
   covering (`exists_isBMinimalFor_edgeSubsetL_eq_edgeSet_card_ne`, sharp repair
   `isBMinimalFor_card_edgeFinset_eq_lower_iff` in [PosetB.lean](Papers/arxiv_2101_02838/PosetB.lean)).
2. **Perfectness-resolvable graphs with a universal vertex** (Section 5, Observation 5.2(ii)):
   Every nontrivial finite complete graph is perfectness-resolvable (`isPerfectnessResolvable_top`),
   but the converse fails in $\mathcal{K}$ because `pathGraph 3` and
   `circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))` admit universal
   vertices and perfect metric bases of smaller radius
   (`exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph`,
   `exists_isUniversal_isPerfectnessResolvable_ne_top_familyB`). Sharp characterizations are
   `isPerfectnessResolvable_and_has_universal_iff` (full classification in $\mathcal{K}$) and
   `exists_isMetricBasis_and_isKM_one_right_iff_eq_top` ($(k, 1)$-perfect metric basis) in
   [Perfectness.lean](Papers/arxiv_2101_02838/Perfectness.lean).

## Module Structure

- **[`Papers/arxiv_2101_02838.lean`](Papers/arxiv_2101_02838/)**: Root umbrella exporting all
  eight submodules.
- **[`Resolving.lean`](Papers/arxiv_2101_02838/Resolving.lean)** (Sections 1, 3, and 5): `distRadius`, `distVector`,
  `distCodeVec`, `IsCompletenessResolvingSet`, `IsKMCompletenessResolvingSet`,
  `IsCompletenessResolvable`, `IsKMCompletenessResolvable`, `IsMetricBasis`,
  `IsPerfectMetricBasis`, `IsPerfectnessResolvable`, isomorphism transport lemmas, direct proofs
  of the Chartrand–Eroh–Johnson–Oellermann metric-dimension theorems (`card_le_metricDim_add_diam_pow`,
  `metricDim_pathGraph`, `metricDim_eq_one_iff_iso_pathGraph`,
  `metricDim_eq_card_sub_one_iff_eq_top`), and separation witnesses.
- **[`Constructions.lean`](Papers/arxiv_2101_02838/Constructions.lean)** (Section 2): `IsEdgeCovering`, `edgeCoverings`,
  coordinate slices (`coordSlice`, `coordSliceSingleVal`, `topTwoThreeSlice`), `circGraph` and its
  edge-count identity `card_edgeFinset_circGraph`, bipartite graphs `bipartiteB`, `bipartiteC`,
  `bipartiteD`, restricted edge sets (`edgeSubsetL`, `edgeSubsetM`, `edgeSubsetN`), and the
  families `familyB` ($\mathcal{B}_k$) and `familyC` ($\mathcal{C}_k$).
- **[`MainTheorem.lean`](Papers/arxiv_2101_02838/MainTheorem.lean)** (Sections 1 and 3): characterizations of
  $(k, 2)$-CRGs (`isKMCompletenessResolvable_two_iff_mem_familyB`), $(k, 3)$-CRGs
  (`isKMCompletenessResolvable_three_iff_mem_familyC`), $(1, m)$-CRGs
  (`isKMCompletenessResolvable_one_left_iff`), $(k, 1)$-CRGs
  (`isKMCompletenessResolvable_one_right_iff`), exclusion of $m \ge 4$ when $k \ge 2$
  (`eq_two_or_three_of_isKMCompletenessResolvable`), the complete classification theorem
  `isCompletenessResolvable_iff`, and concrete non-vacuity witnesses.
- **[`PosetB.lean`](Papers/arxiv_2101_02838/PosetB.lean)** (Subsection 4.1, general theory): join-semilattice poset
  instances on `familyB k` (`instSemilatticeSupFamilyB`, `instOrderTopFamilyB`),
  `IsBMinimalFor` and covering characterizations, edge-count bounds
  `card_edgeFinset_bounds_of_isBMinimalFor` and `card_edgeFinset_circGraph_bounds_of_minimal_familyB`,
  lower-bound counterexample and sharp repair, and upper-bound attainment
  `isBMinimalFor_card_edgeFinset_eq_upper_iff`.
- **[`PosetBExamples.lean`](Papers/arxiv_2101_02838/PosetBExamples.lean)** (Subsection 4.1, applications):
  $K_{[k]}$-minimal graphs `graphU` and `graphV`, $\overline{K}_{[k]}$-minimal graphs `graphR` and
  `boxPower k (pathGraph 2)`, non-minimality of `circGraph H₁ (graphR k)` when `⊥ < H₁`, and
  both extremal attainment corollaries.
- **[`PosetC.lean`](Papers/arxiv_2101_02838/PosetC.lean)** (Subsection 4.2, poset and lower bound): maximum graph
  `graphGamma` with edge count `(7 ^ k - 3 ^ k) / 2`, join-semilattice instances on `familyC k`,
  $k$-minimality (`IsCMinimal`), slice partitions (`sliceX`, `sliceY`, `sliceZ`), edge-count
  bounds `card_edgeFinset_bounds_of_isCMinimal` and
  `card_edgeFinset_circGraph_bounds_of_minimal_familyC`, and the lower-bound extremal graph `graphT`
  (`isCMinimal_card_edgeFinset_eq_lower_iff`).
- **[`PosetCExtremal.lean`](Papers/arxiv_2101_02838/PosetCExtremal.lean)** (Subsection 4.2, upper bound): edge choice
  sets `edgeChoiceSet` and pairwise disjointness (`disjoint_edgeChoiceSet`), extremal family
  `familyQ`, deleted grid graph `graphQ`, and the upper-bound attainment characterization
  `isCMinimal_card_edgeFinset_eq_upper_iff`.
- **[`Perfectness.lean`](Papers/arxiv_2101_02838/Perfectness.lean)** (Section 5): diameter bounds `diam_mem_familyB` and
  `diam_mem_familyC`, exact extremal diameters (`diam_circGraph_top_top`,
  `diam_circGraph_top_graphU_two`, `diam_circGraph_bot_graphGamma`, `diam_circGraph_bot_graphQ_two`,
  `diam_circGraph_bot_graphT_two`), path perfectness-resolvability, universal-vertex counterexamples
  and sharp repairs, and the diameter criteria `isPerfectnessResolvable_of_mem_familyB_of_diam_eq_two`
  and `isPerfectnessResolvable_of_mem_familyC_of_diam_eq_three`.

## Upstream Carriers Reused

- `Mathlib.Combinatorics.SimpleGraph.{Basic,Finite,Diam,DegreeSum,DeleteEdges,Hasse,Star}`
  (`SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.dist`, `SimpleGraph.diam`,
  `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`, `SimpleGraph.IsUniversal`,
  `SimpleGraph.degree`, `SimpleGraph.minDegree`).
- `PaperLib.Combinatorics.SimpleGraph.MetricDimension` (`SimpleGraph.IsMetricGenerator`,
  `SimpleGraph.metricDim`).
- `PaperLib.Combinatorics.SimpleGraph.GraphBurning` (`SimpleGraph.Walk.exists_adj_adj_not_adj_ne`).
- `PaperLib.Combinatorics.SpectralGraph.BoxProduct` (`boxPower`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2101_02838
lake exe axioms --module Papers.arxiv_2101_02838
```

## Formalization Notes

This section records statement discrepancies observed while formalizing
`main.tex` (`arXiv:2101.02838`, Min Feng, Xuanlong Ma, and
Huiling Xu, *Completeness-resolvable graphs*, *Graphs and Combinatorics*, 2022, DOI
`10.1007/s00373-021-02447-x`), together with compiling counterexamples and repaired statements in
Lean 4.

### 1. Lower-Bound Attainment for $H_1$-Minimal Graphs

- **Source location**: `main.tex` (`arXiv:2101.02838`),
  Subsection 4.1, Corollary 4.7(i) (lines 545–552).
- **Source statement**: For an $H_1$-minimal graph $H_2$,
  $|E(H_2)| = 2^{k - \min\{d_i \mid i \in [k]\} - 1}$ if and only if there exists a vertex $i$ of
  minimum degree in $H_1$ such that $L_i(H_2) = E(H_2)$.
- **Discrepancy**: The "only if" implication holds, whereas the "if" implication fails as stated.
  $H_1$-minimality ensures that removing any edge $e \in E(H_2)$ destroys the covering property for
  *some* vertex $j \in [k]$, which does not rule out $L_i(H_2)$ properly containing a smaller
  $[2]^k_{H_1(i)}(2)$-covering at the minimum-degree vertex $i$.
- **Counterexample (`PosetB.lean`: `exists_isBMinimalFor_edgeSubsetL_eq_edgeSet_card_ne`)**:
  Take $k = 3$, $H_1 = K_3$ (`⊤ : SimpleGraph (Fin 3)`, so every vertex has minimum degree $2$ and
  $2^{k - \min d_i - 1} = 1$), and define $H_2$ on $[2]^3$ with two edges
  $e_1 = \{(1,1,1), (0,0,1)\}$ and $e_2 = \{(1,1,1), (0,1,0)\}$. Then:
  - $H_2$ is $K_3$-minimal (`IsBMinimalFor H₁ H₂`), because $[2]^3_{H_1(i)}(2) = \{(1,1,1)\}$ for
    every $i \in \{0, 1, 2\}$, $e_1$ is the unique edge of $L_1(H_2)$ covering $(1,1,1)$, and
    $e_2$ is the unique edge of $L_2(H_2)$ covering $(1,1,1)$.
  - At minimum-degree vertex $i = 0$, both $e_1$ and $e_2$ flip coordinate $0$, so
    $L_0(H_2) = E(H_2)$.
  - Yet $|E(H_2)| = 2 \neq 1 = 2^{3 - 2 - 1}$.
- **Repaired statement (`PosetB.lean`: `isBMinimalFor_card_edgeFinset_eq_lower_iff`)**:
  For `1 ≤ k` and `IsBMinimalFor H₁ H₂`, `#H₂.edgeFinset = 2 ^ (k - H₁.minDegree - 1)` holds if
  and only if there exists a minimum-degree vertex `i : Fin k` such that
  `edgeSubsetL H₂ i = H₂.edgeSet` **and** `edgeSubsetL H₂ i` is a minimal edge covering of
  `coordSlice (closedNbr H₁ i) {1}` (i.e., `∀ e ∈ H₂.edgeSet, ¬ IsEdgeCovering (bipartiteB k i)
  (coordSlice (closedNbr H₁ i) {1}) (edgeSubsetL H₂ i \ {e})`). In particular, when
  $H_1 = \overline{K}_{[k]}$, every vertex in `[2]^k_i(2)` is uniquely covered by a matching edge in
  `graphR k`, so the corollary for $\overline{K}_{[k]}$-minimal graphs remains valid
  (`isBMinimalFor_bot_card_edgeFinset_eq_pow_iff` in `PosetBExamples.lean`).

### 2. Perfectness-Resolvable Graphs with a Universal Vertex

- **Source location**: `main.tex` (`arXiv:2101.02838`), Section 5,
  Observation 5.2(ii) (line 993).
- **Source statement**: A graph in $\mathcal{K}$ (a nontrivial finite graph admitting a universal
  vertex) is perfectness-resolvable if and only if it is complete.
- **Discrepancy**: Every nontrivial finite complete graph is indeed perfectness-resolvable
  (`isPerfectnessResolvable_top`). However, the converse does not hold in $\mathcal{K}$: a
  non-complete graph with a universal vertex has diameter $2$ and can admit a metric basis that is a
  $(k, 2)$-completeness-resolving set rather than a $(k, 1)$-completeness-resolving set.
- **Counterexamples (`Perfectness.lean`)**:
  1. `exists_isUniversal_isPerfectnessResolvable_ne_top_pathGraph`: The path $P_3$ (`pathGraph 3`)
     has universal vertex `1`, metric dimension `1` with perfect metric basis `{0}` (a
     $(1, 2)$-completeness-resolving set), and is not complete (`pathGraph 3 ≠ ⊤`).
  2. `exists_isUniversal_isPerfectnessResolvable_ne_top_familyB`: The graph
     `H = circGraph (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2 → Fin 2))` in `familyB 2`
     is not isomorphic to `pathGraph 6`, has universal vertex `.inr (fun _ ↦ 0)`, diameter `2`,
     metric dimension `2` with perfect metric basis `inlFinset 2 (Fin 2 → Fin 2)` (a
     $(2, 2)$-completeness-resolving set), and is not complete (`H ≠ ⊤`).
- **Repaired statements (`Perfectness.lean`)**:
  1. `isPerfectnessResolvable_and_has_universal_iff`: A nontrivial finite graph `G` with a
     universal vertex is perfectness-resolvable if and only if `G = ⊤`, `G` is isomorphic to
     `pathGraph 3`, or `G` is isomorphic to a graph `H ∈ familyB k` (`k ≥ 2`) admitting a
     universal vertex.
  2. `exists_isMetricBasis_and_isKM_one_right_iff_eq_top`: A nontrivial finite graph `G` with a
     universal vertex admits a metric basis that is a `(k, 1)`-completeness-resolving set if and
     only if `G = ⊤`.
