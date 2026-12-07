# Quasi-Isometric Graph Simplification (`arXiv:2111.13238`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Quasi-Isometric Graph Simplification* by Roger Su,
Bakhadyr Khoussainov, and Simone Linz (`arXiv:2111.13238`). All definitions, theorems,
lemmas, propositions, corollaries, examples, and counterexamples are proved unconditionally
under standard Lean axioms inside `namespace Papers.arxiv_2111_13238` and exported via
`Papers/arxiv_2111_13238.lean`.

## Source & Attribution

- **Title**: *Quasi-Isometric Graph Simplification*
- **Author(s)**: Roger Su, Bakhadyr Khoussainov, Simone Linz
- **Copyright**: Copyright © 2021 Roger Su, Bakhadyr Khoussainov, Simone Linz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13238 (`arXiv:2111.13238v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Upstream Reuse

The formalization reuses canonical carriers from `Mathlib` (`SimpleGraph`, `SimpleGraph.dist`,
`SimpleGraph.edist`, `SimpleGraph.eccent`, `SimpleGraph.radius`, `SimpleGraph.diam`,
`SimpleGraph.center`, `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`,
`MetricSpace`, `Isometry`), `TauCeti` (`SimpleGraph.edgeSide`), and `PaperLib`
(`PaperLib.Combinatorics.GraphMinor.Contraction` for `SimpleGraph.IsConnectedSetoid` and
`SimpleGraph.quotientGraph`, `PaperLib.Combinatorics.SimpleGraph.RootedTree` for
`IsTree.uniquePath`, `IsAncestor`, `IsChild`, and `treeParent`, and
`PaperLib.Combinatorics.VertexSpan.BridgeMetric` for `SimpleGraph.bridgeReachSet` and bridge
distance decompositions).

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2111_13238/Defs.lean` | §2 | Shortest-path graph metrics, eccentricity, subset distances, distance-sums, medians, `(A, B, C)`-quasi-isometries, Proposition 2.2, Proposition 2.7 (repairs & counterexamples), QI equivalence |
| `Papers/arxiv_2111_13238/IndepSet.lean` | §3 | MIS-derived graphs `G_S`, connectivity (Lemma 3.2), MIS mappings (Def 3.3), sharpened distance inequalities (Thm 3.4 & counterexample), `(3, 1, 0)`-QI (Cor 3.5), star-graph observation |
| `Papers/arxiv_2111_13238/PartitionGraph.lean` | §4 | Connected partitions & partition-graphs `G(P)`, distance contraction (Prop 4.3), cycle lifting (Cor 4.4 & counterexample), tree retention (Cor 4.5), `c`-sharp QI (Thm 4.7), `b`-coarse compression, Example 4.9 |
| `Papers/arxiv_2111_13238/CenterShift.lean` | §5 | Center-shift, eccentricity distortion (Lemma 5.2 & counterexample), uni-ecc graphs, center-shift bounds (Thm 5.4, Cor 5.5), rooted-tree LCA & Jordan tree center, Lemma 5.6, Thm 5.7, non-uni-ecc witness |
| `Papers/arxiv_2111_13238/PathCompositions.lean` | §6 | Integer-composition path partitions (Def 6.7), center-shift formula (Lemma 6.9), `w = 332231` example, arbitrary center-shift family (Example 6.1) |
| `Papers/arxiv_2111_13238/OutwardContraction.lean` | §6 | Rooted-tree levels, monotone paths, turning points (Prop 6.4), outward-contraction partition (Def 6.6), `2`-sharpness & `0`-coarseness, quotient-tree LCA distance identity, zero center-shift (Thm 6.10) |
| `Papers/arxiv_2111_13238/WeightedMedian.lean` | §7 | Vertex-weighted distance-sums & medians (Def 7.1), edge-cut identity (Lemma 7.2), monotonicity & tree median structure (Cor 7.3–7.5), cardinality-weighted median preservation (Thm 7.7), unweighted counterexample |
| `Papers/arxiv_2111_13238.lean` | Root | Re-exports all seven modules |

## Statement Correspondence

All declarations below reside in `namespace Papers.arxiv_2111_13238`.

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Def 2.1 (`defn:center`, L185) | `SimpleGraph.eccent`, `SimpleGraph.radius`, `SimpleGraph.diam`, `SimpleGraph.center`, `IsEccWit`, `setDist`, `vertSetDist` |
| Prop 2.2 (`prop:ecc-diff`, L194) | `abs_eccent_sub_eccent_le_dist`, `abs_eccent_sub_eccent_le_dist_real` |
| Note 2.3 (`note:leaf-removal`, L210) | `tree_center_eq_singleton_or_pair_adj` |
| Def 2.4 (L222) | `distanceSum`, `graphMedian`, `graphMedian_nonempty` |
| Def 2.5 (`def:metric-space`, L240) | `MetricSpace`, `GraphMetric`, `metricSpaceOfConnected` |
| Def 2.6 (`def:q-iso`, L256) | `IsQuasiIsometricInequality`, `IsCoarselyDense`, `IsQuasiIsometry`, `IsGraphQuasiIsometry`, `AreQuasiIsometric` |
| Prop 2.7 (`prop:q-iso`, L275) | `isQuasiIsometry_one_zero_zero_iff`, `isCoarselyDense_zero_iff_surjective`, `isQuasiIsometry_zero_iff_surjective`, `IsQuasiIsometry.injective_of_add_zero`, `counterexample_prop_q_iso_isometry`, `counterexample_prop_q_iso_surjective_fixed`, `counterexample_prop_q_iso_surjective_real` |
| §2.2 QI equivalence & singleton (L293–301) | `areQuasiIsometric_refl`, `IsQuasiIsometry.comp`, `areQuasiIsometric_trans`, `areQuasiIsometric_symm`, `isGraphQuasiIsometry_to_singleton` |
| Def 3.1 (L312) | `misDerivedGraph` |
| Lemma 3.2 (L318) | `connected_misDerivedGraph` |
| Def 3.3 (`defn:mis-f`, L346) | `IsMISMapping`, `exists_isMISMapping` |
| Thm 3.4 (`thm:ind-set-ineq`, L355) | `misDerivedGraph_dist_bounds`, `dist_le_three_mul_misDerivedGraph_dist_add_two`, `counterexample_thm_ind_set_ineq`, `tight_misDerivedGraph_dist_lower` |
| Cor 3.5 (`cor:ind-set-q-iso`, L382) | `isGraphQuasiIsometry_misMapping`, `misDerivedGraph_starGraph_leaves_eq_top` |
| Def 4.1 (`def:partition`, L405) | `GraphPartition` |
| Def 4.2 (`def:partition-graph`, L411) | `GraphPartition.partitionGraph`, `GraphPartition.proj`, `GraphPartition.superVertex`, `GraphPartition.connected_partitionGraph` |
| Prop 4.3 (`prop:pgrf-path-leq`, L422) | `GraphPartition.dist_partitionGraph_le` |
| Cor 4.4 (`cor:pgrf-cycle-leq`, L433) | `GraphPartition.exists_cycle_ge_length`, `GraphPartition.cycle_length_le_of_forall_cycle_length_le`, `counterexample_cor_pgrf_cycle_leq_iff` |
| Cor 4.5 (`cor:pgrf-tree-retention`, L439) | `GraphPartition.isTree_partitionGraph` |
| Def 4.6 (`defn:sharp-partition`, L446) | `GraphPartition.IsSharp` |
| Thm 4.7 (`thm:sharp-partition-q-iso`, L451) | `GraphPartition.dist_le_of_isSharp`, `GraphPartition.isGraphQuasiIsometry_of_isSharp` |
| Def 4.8 (`defn:coarse-partition`, L474) & L478 | `GraphPartition.IsCoarse`, `GraphPartition.add_one_le_card_superVertex`, `GraphPartition.card_partitionGraph_le_of_isCoarse`, `GraphPartition.card_partitionGraph_le_div_of_isCoarse` |
| Example 4.9 (L483–498) | `exists_four_sharp_one_coarse_partition`, `exists_four_sharp_two_coarse_partition`, `counterexample_example_4_9_two_coarse` |
| Def 5.1 (`defn:center-shift`, L508) | `centerShift` |
| Lemma 5.2 (`lma:q-iso-ecc`, L515) | `eccent_bounds_of_isGraphQuasiIsometry`, `eccent_bounds_of_isGraphQuasiIsometry_surjective`, `counterexample_lma_q_iso_ecc` |
| Def 5.3 (`def:uni-ecc`, L540) | `IsUniEcc`, `isUniEcc_iff_int`, `eccent_sub_radius_le_vertSetDist`, `not_isUniEcc_witness` |
| Thm 5.4 (`thm:center-shift-2side`, L547) | `centerShift_le_of_isGraphQuasiIsometry_surjective`, `centerShift_le_of_isGraphQuasiIsometry`, `counterexample_thm_center_shift_non_surjective` |
| Cor 5.5 (`cor:center-shift-1side`, L592) | `centerShift_le_of_oneSided` |
| Lemma 5.6 (`lma:cent-ecc-wit`, L616) | `tree_exists_eccWit_mem_uniquePath` |
| Thm 5.7 (`thm:tree-uni-ecc`, L629) | `tree_isUniEcc` |
| Example 6.1 (`eg-comb`, L680) | `exists_tree_partition_centerShift_eq` |
| Def 6.2 (`def:tree-level`, L714) | `treeLevel` |
| Def 6.3 (`def:monotone-path`, L718) | `IsMonotonePath` |
| Prop 6.4 (`prop:at-most-1-turnpt`, L726) | `tree_path_monotone_or_split`, `tree_turningPoint_unique` |
| Def 6.5 (`def:turn-pt`, L738) | `IsTurningPoint` |
| Def 6.6 (`def:outward-contraction`, L745) | `outwardChildren`, `outwardRep`, `outwardContractionPartition`, `outwardContractionPartition_superVertex_eq`, `outwardContractionPartition_isSharp`, `outwardContractionPartition_isCoarse` |
| Def 6.7 (L776) & Example 6.8 (L791) | `compCenterIndices`, `compCenterSum`, `compLeftSum`, `compRightSum`, `pathPartitionOfComp`, `pathPartitionOfCompIso`, `example_comp_332231` |
| Lemma 6.9 (`lma:int-comp-center-shift`, L799) | `centerShift_pathPartitionOfComp` |
| Thm 6.10 (`thm:tree-center-preserve`, L835) | `outwardContraction_dist_identity`, `centerShift_outwardContraction_eq_zero` |
| §7 Unweighted median witness (L918) | `outwardContraction_not_preserve_unweighted_median` |
| Def 7.1 (`def:vert-wei`, L923) | `subsetWeight`, `weightedDistSum`, `weightedMedian`, `weightedMedian_const_one_eq_graphMedian` |
| Lemma 7.2 (`lma:tree-vw-ds-cut`, L937) | `tree_weightedDistSum_add_edgeSide`, `tree_weightedDistSum_lt_iff_subsetWeight_lt` |
| Cor 7.3 (`cor:vert-wei-trees-1`, L972) | `tree_weightedDistSum_lt_of_mem_edgeSide` |
| Cor 7.4 (`cor:vert-wei-trees-2`, L992) | `tree_weightedMedian_eq_pair_of_weightedDistSum_eq` |
| Cor 7.5 (`cor:vert-wei-trees-med`, L1008) | `tree_weightedMedian_eq_singleton_or_pair_adj` |
| Def 7.6 (L1050) | `GraphPartition.cardWeight`, `GraphPartition.cardWeight_pos` |
| Thm 7.7 (`thm:median-preserved`, L1061) | `GraphPartition.median_preserved_of_isTree` |

## Formalization Notes

During formalization of `arXiv:2111.13238` (`main.tex`), five
statements required minor boundary or converse sharpenings to hold as stated. All main results
of the paper (Corollary 3.5, Corollary 4.5, Theorem 4.7, Theorem 5.4, Corollary 5.5, Theorem 5.7,
Lemma 6.9, Theorem 6.10, and Theorem 7.7) hold unconditionally as proved in this repository. Each
discrepancy below is accompanied by a compiling counterexample and its sharp repair under
standard Lean axioms:

1. **Proposition 2.7 (`main.tex:275–282`, `arXiv:2111.13238`)**:
   - Item (1) states that `f` is a `(1, 0, 0)`-quasi-isometry iff `f` is an isometry. A
     non-surjective isometry fails `0`-density (Q2), witnessed by the inclusion
     `pathGraph 1 → pathGraph 2` in `Papers.arxiv_2111_13238.counterexample_prop_q_iso_isometry`.
     The sharp equivalence is `(1, 0, 0)`-QI iff `Isometry f ∧ Function.Surjective f`
     (`Papers.arxiv_2111_13238.isQuasiIsometry_one_zero_zero_iff`).
   - Item (2) states that `f` is an `(A, B, 0)`-quasi-isometry iff `f` is surjective. Surjectivity
     is equivalent to `IsCoarselyDense 0 f`
     (`Papers.arxiv_2111_13238.isCoarselyDense_zero_iff_surjective`), not to the full
     `(A, B, 0)`-quasi-isometry condition (which also requires (Q1)). Surjective non-(Q1) maps
     are witnessed by `pathGraph 3 → pathGraph 1` (for `(1, 0, 0)`) and `x ↦ x^3` on `ℝ` (for all
     `A, B`) in `Papers.arxiv_2111_13238.counterexample_prop_q_iso_surjective_fixed` and
     `Papers.arxiv_2111_13238.counterexample_prop_q_iso_surjective_real`, with the sharp
     characterization in `Papers.arxiv_2111_13238.isQuasiIsometry_zero_iff_surjective`.

2. **Theorem 3.4 (`main.tex:355–361`, `arXiv:2111.13238`)**:
   - The literal lower bound `⌊d_G(x, y) / 3⌋ + 1 ≤ d_S(f(x), f(y))` fails at `x = y` and also
     for distinct vertices `x, y ∈ S` with `f(x) ≠ f(y)`, witnessed on `pathGraph 4` with
     maximal independent set `S = {0, 3}` (`d_G(0, 3) = 3`, `d_S(0, 3) = 1 < 2`) in
     `Papers.arxiv_2111_13238.counterexample_thm_ind_set_ineq`.
   - The sharp inequality `⌊d_G(x, y) / 3⌋ ≤ d_S(f(x), f(y)) ≤ d_G(x, y)` is proved in
     `Papers.arxiv_2111_13238.misDerivedGraph_dist_bounds` (tight on `pathGraph 6` in
     `Papers.arxiv_2111_13238.tight_misDerivedGraph_dist_lower`), alongside
     `d_G(x, y) ≤ 3 * d_S(f(x), f(y)) + 2` in
     `Papers.arxiv_2111_13238.dist_le_three_mul_misDerivedGraph_dist_add_two`, which yields
     Corollary 3.5 (`Papers.arxiv_2111_13238.isGraphQuasiIsometry_misMapping`) verbatim.

3. **Corollary 4.4 (`main.tex:433–435`, `arXiv:2111.13238`)**:
   - Contracting an edge can strictly decrease the longest simple cycle length, so the literal
     "if and only if" does not hold; contracting one edge of `cycleGraph 4` produces
     `cycleGraph 3` (longest cycle `3`, whereas `cycleGraph 4` has a `4`-cycle), witnessed in
     `Papers.arxiv_2111_13238.counterexample_cor_pgrf_cycle_leq_iff`.
   - The valid one-way direction—every simple cycle in `G(P)` lifts to a simple cycle in `G` of
     at least the same length—is proved in
     `Papers.arxiv_2111_13238.GraphPartition.exists_cycle_ge_length` and
     `Papers.arxiv_2111_13238.GraphPartition.cycle_length_le_of_forall_cycle_length_le`,
     yielding Corollary 4.5 (`Papers.arxiv_2111_13238.GraphPartition.isTree_partitionGraph`)
     verbatim.

4. **Example 4.9 (`main.tex:483–498`, line 497, `arXiv:2111.13238`)**:
   - Line 497 states that the modified completely-free greedy partition is `4`-sharp and
     `2`-coarse. On general connected graphs (even with minimum degree `2`, such as `K_3`),
     no partition can be `2`-coarse because every induced subgraph of `K_3` has diameter at most
     `1` (`Papers.arxiv_2111_13238.counterexample_example_4_9_two_coarse`).
   - On every finite connected graph with at least two vertices, the construction produces a
     `4`-sharp, `1`-coarse partition
     (`Papers.arxiv_2111_13238.exists_four_sharp_one_coarse_partition`), and when every vertex
     has two non-adjacent neighbors (e.g., triangle-free graphs of minimum degree at least `2`),
     it is `4`-sharp and `2`-coarse
     (`Papers.arxiv_2111_13238.exists_four_sharp_two_coarse_partition`).

5. **Lemma 5.2 (`main.tex:515–520`) and Theorem 5.4 (`main.tex:547–551`, `arXiv:2111.13238`)**:
   - For a general (non-surjective) `(A, B, C)`-quasi-isometry with `C > 0`, the upper bound in
     Lemma 5.2 requires an additive `+ C` term (`ecc_H(φ v) ≤ A * ecc_G(v) + B + C`); omitting
     `+ C` fails for `0 ↦ 0` from `pathGraph 1` to `pathGraph 3` (`C = 2`), witnessed in
     `Papers.arxiv_2111_13238.counterexample_lma_q_iso_ecc`. Similarly, Theorem 5.4 requires
     surjectivity (`C = 0`, as in Definition 5.1) for its literal bound even when `φ⁻¹(C_H)` is
     nonempty, witnessed by `i ↦ i + 5` from `pathGraph 5` to `pathGraph 11` (`C = 5`) in
     `Papers.arxiv_2111_13238.counterexample_thm_center_shift_non_surjective`.
   - Both the general `(A, B, C)` forms (`Papers.arxiv_2111_13238.eccent_bounds_of_isGraphQuasiIsometry`,
     `Papers.arxiv_2111_13238.centerShift_le_of_isGraphQuasiIsometry`) and the verbatim
     surjective forms (`Papers.arxiv_2111_13238.eccent_bounds_of_isGraphQuasiIsometry_surjective`,
     `Papers.arxiv_2111_13238.centerShift_le_of_isGraphQuasiIsometry_surjective`) are proved.

**Proof note for Theorem 6.10 (`main.tex:835–912`)**: The
theorem itself holds unconditionally and is proved in
`Papers.arxiv_2111_13238.centerShift_outwardContraction_eq_zero` via the exact quotient-tree
LCA distance identity `Papers.arxiv_2111_13238.outwardContraction_dist_identity` rather than
projecting a single diameter-path of `T` to a diameter-path of `T̄`.
