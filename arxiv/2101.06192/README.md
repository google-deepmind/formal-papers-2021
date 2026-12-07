# New Approximation Algorithms for Forest Closeness Centrality -- for Individual Vertices and Vertex Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander van der Grinten, Eugenio Angriman, Maria Predari, and Henning
Meyerhenke, *"New Approximation Algorithms for Forest Closeness Centrality -- for Individual
Vertices and Vertex Groups"* (`arXiv:2101.06192`). All theorems, algorithms, and hardness
reductions in `main.tex` are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with source-statement clarifications and implicit domain
hypotheses documented with compiling counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *New Approximation Algorithms for Forest Closeness Centrality -- for Individual Vertices and Vertex Groups*
- **Author(s)**: Alexander van der Grinten, Eugenio Angriman, Maria Predari, Henning Meyerhenke
- **Copyright**: Copyright © 2021 Alexander van der Grinten, Eugenio Angriman, Maria Predari, Henning Meyerhenke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.06192 (`arXiv:2101.06192v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2101_06192` and are exported through the umbrella
module `Papers/arxiv_2101_06192.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `WeightedGraph V`, Laplacians, M-matrix monotonicity, forest matrix `Ω_α = (α L + I)⁻¹`, forest distance (Def. 1), forest farness/closeness (Def. 2), effective resistance, augmented graph `G_⋆`, and group forest farness/closeness. |
| `ForestResistance.lean` | Closed-form pseudoinverse `L_⋆†`, Proposition 2 (`ρ_α = r_{G_⋆}`), pivot-column solution, Corollary 1 sharp forms and ranking equivalence, and `K₂` counterexample. |
| `SpanningTreeEstimator.lean` | Weighted spanning trees, Matrix-Tree bridge, combinatorial 2-forest proof of Kirchhoff's theorem, Proposition 3 (unbiased UST pivot estimator), killed random-walk Neumann series, and Proposition 4 (`≤ α vol(G) + n` expected Wilson steps). |
| `ApproximationAnalysis.lean` | Laplacian energy norm equivalences, Hoeffding concentration and union bounds, Algorithm 1 and Theorem 1 (literal, bias-corrected, and direct UST guarantees plus `K₂` counterexample), Proposition 1, and Corollary 2. |
| `GroupSupermodularity.lean` | Rank-1 Schur inverse update (Algorithm 2), Lemma 2 (strict monotonicity and supermodularity of group forest farness), and Corollary 3 (greedy `(1 - k / (e (k - 1)))`-approximation). |
| `GroupHardness.lean` | Lemma 1 (`tr((L_{-S} + I)⁻¹) ≥ (n - k) / 4`), M-matrix block-Schur exact 3-regular threshold equivalence (`t(n, k)`), and `K₃,₃` counterexample for intermediate Eq. (5). |
| `CubicGadget.lean` | 6-block 3-regular vertex-cover gadget (`cubicGraph`), regularity (`cubicGraph_regular`), and exact independent-set / cubic-vertex-cover correspondence (`cubicGraph_vc_iff`). |
| `CubicReduction.lean` | Polynomial-time reduction from `Cslib.Complexity.IndependentSet` via `CubicVertexCover` to `GroupForestCloseness`, proving Theorem 2 (`groupForestCloseness_npHard`). |
| `Witnesses.lean` | Non-degenerate joint-hypothesis non-vacuity witnesses on connected weighted (`weightedTriangle`), disconnected (`twoEdgesGraph`), and 3-regular (`K₄`) graphs. |

## Paper-to-Lean Correspondence

All declarations below are inside `namespace Papers.arxiv_2101_06192`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| **Definition 1** (`def:forest-dist-pair`, L374–384): parametric forest distance `ρ_α(u, v)` | `WeightedGraph.forestMatrix`, `WeightedGraph.forestDist`, `WeightedGraph.forestDist_eq` |
| **Definition 2** (`forest-dist-vertex`, L393–399) & Eq. (`eq-fdistu-tr`, L572–577): forest farness and closeness | `WeightedGraph.forestFarness`, `WeightedGraph.forestCloseness`, `WeightedGraph.forestFarness_eq_card_mul_diag_add_trace_sub_two` |
| Effective resistance & electrical closeness (Eq. `eq:eff-res`, L427–436) | `WeightedGraph.effRes`, `WeightedGraph.electricalFarness`, `WeightedGraph.electricalCloseness`, `WeightedGraph.effRes_eq_quad` |
| **Proposition 1** (`effres:time-complexity`, L464–472): `diag(L†)` approximation and UST work bound | `WeightedGraph.signedPathAvg`, `WeightedGraph.proposition1_approx_laplacian_pinv_diag`, `WeightedGraph.proposition1_expected_ust_work_le` |
| Augmented graph `G_⋆` & **Proposition 2** (`forest-resistance`, L525–536): `ρ_α(v₁, v₂) = r_{G_⋆}(v₁, v₂)` | `WeightedGraph.augmentedGraph`, `WeightedGraph.augmentedLaplacian_pinv_eq`, `WeightedGraph.forestDist_eq_augmented_effRes`, `WeightedGraph.augmented_effRes_pivot` |
| **Corollary 1** (`fcl-elcl`, L556–559): forest closeness vs. augmented electrical closeness | `WeightedGraph.forestFarness_eq_sum_augmented_effRes_orig`, `WeightedGraph.augmented_electricalFarness_eq_forestFarness_add_diag`, `WeightedGraph.forestCloseness_le_iff_augmented_electricalCloseness_le`, `counterexample_fcl_elcl_k2` |
| **Algorithm 1** (`alg:approx-diag-omega`, L622–656) & **Algorithm 3** (`alg:sampling-ust`, L1423–1448) | `WeightedGraph.pivotColumnSolution`, `WeightedGraph.ustPivotAvg`, `WeightedGraph.alg1LiteralEstimate`, `WeightedGraph.alg1CorrectedEstimate` |
| **Proposition 3** (`prop:unbiased`, L669–674): unbiased UST edge-frequency estimator | `WeightedGraph.kirchhoff_edge_prob`, `WeightedGraph.augmented_pivot_edge_prob`, `WeightedGraph.augmented_pivot_edge_prob_eq_forestMatrix_diag`, `WeightedGraph.ustPivotAvg_unbiased` |
| **Proposition 4** (`prop:ust-wilson-time`, L686–693): expected Wilson steps on `G_⋆` | `WeightedGraph.wilsonExpectedSteps`, `WeightedGraph.wilsonExpectedSteps_eq_sum_weightedDegree_mul_effRes`, `WeightedGraph.augmented_wilsonExpectedSteps_le` |
| **Theorem 1** (`thm:time-approx`, L709–719): `(ε, δ)`-approximation guarantee and expected UST work | `WeightedGraph.solver_err_infNorm_le_of_augmentedLaplacian`, `WeightedGraph.theorem1_alg1_literal_approx_pinv_diag`, `WeightedGraph.theorem1_alg1_corrected_approx_forestMatrix_diag`, `WeightedGraph.theorem1_direct_ust_approx_forestMatrix_diag`, `WeightedGraph.theorem1_expected_ust_work_le`, `counterexample_alg1_literal_shift` |
| **Corollary 2** (L725–730): unweighted high-probability complexity simplification | `corollary2_unweighted_time_bound`, `corollary2_small_eps_simplification` |
| Group forest farness `ρ(S)` and closeness `f_α(S)` (L751–775) | `WeightedGraph.groupLaplacianSub`, `WeightedGraph.groupForestFarness`, `WeightedGraph.groupForestCloseness`, `WeightedGraph.groupForestFarness_singleton_eq_forestFarness_add_diag` |
| **Theorem 2** (`thm:GFC-NP-hard`, L784–787): NP-hardness of maximizing group forest closeness | `GroupForestClosenessInstance`, `GroupForestCloseness`, `cubicGraph_regular`, `cubicGraph_vc_iff`, `cubicVertexCover_npHard`, `groupForestCloseness_npHard` |
| **Lemma 1** (`lemma:a-vc`, L800–805): trace lower bound on 3-regular graphs | `shiftedSub`, `lemma1_trace_shiftedSub_inv`, `cubic_groupForestFarness_ge_threshold`, `cubic_exists_groupForestCloseness_ge_iff_vertexCover`, `counterexample_eq_rowcol_relation_k33` |
| **Lemma 2** (L833–836): monotonicity and supermodularity of `ρ(·)` | `WeightedGraph.groupForestFarness_insert_lt`, `WeightedGraph.groupForestFarness_anti`, `WeightedGraph.groupForestFarness_supermodular`, `WeightedGraph.isSubmodular_groupForestGain` |
| **Corollary 3** (L844–849): greedy `(1 - k / (e (k - 1)))`-approximation | `WeightedGraph.greedyGroup`, `WeightedGraph.card_greedyGroup`, `WeightedGraph.greedyGroup_approx`, `WeightedGraph.corollary3_greedy_groupForestFarness` |
| **Algorithm 2** (`algo:li-greedy`, L851–870): greedy rank-1 Schur inverse update (using the prose loop bound `|S| < k` from L840 to output a size-`k` group, matching `card_greedyGroup`) | `WeightedGraph.alg2_seed_equiv`, `WeightedGraph.groupLaplacianSub_inv_insert`, `WeightedGraph.groupForestFarness_sub_insert_eq_quad` |
| Non-vacuity witnesses | `witness_weightedTriangle_main_theorems`, `witness_disconnected_twoEdgesGraph`, `witness_hardness_and_corollary2` |

## Upstream Library Reuse

This formalization directly reuses upstream definitions and theorems from `Mathlib`, `Cslib`, and
`CslibFrontier`:

- **Graph Laplacians & Matrix-Tree theorem**:
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian.laplacian` (bridged via
  `WeightedGraph.laplacian_eq_matrixLaplacian`) and
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree.det_laplacian_weightedAdjMatrix_submatrix_eq_finsum_isTree`.
- **Discrete probability & Hoeffding concentration**:
  `Cslib.Probability.PMF.sum_pi_mul_sum`,
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`, and
  `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`.
- **Submodular maximization**:
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `submodularGreedy`,
  `card_submodularGreedy_eq_min`, and `one_sub_exp_neg_div_mul_le_submodularGreedy`.
- **NP-hardness & polynomial-time computability**:
  `Cslib.Complexity.Graph`, `encGraph`, `IndependentSet`, `IndependentSet_npHard`, `VertexCover`,
  `IndependentSet.toVertexCover_mem_iff`, `PolyTimeReducible`, `NPHard`,
  `Turing.MultiTapeTM.ComputableInPolyTime`, and `Cslib.BitString.boundedBinaryValue`.

## Formalization Notes

During formalization of `arXiv:2101.06192` (`main.tex`), localized mathematical discrepancies in
intermediate statements or pseudocode and implicit domain conventions were identified, witnessed by
public standard-Lean-axioms counterexamples, and paired with sharp repaired theorems:

1. **Corollary 1 (`fcl-elcl`, `main.tex:556-559`) and singleton group compatibility (`main.tex:768-774`)**:
   By Proposition 2, `ρ_α(u, v) = r_{G_⋆}(u, v)` for all `u, v ∈ V`, so summing `r_{G_⋆}(v, w)`
   strictly over original vertices `w ∈ V \ {v}` recovers `ρ(v)` identically
   (`WeightedGraph.forestFarness_eq_sum_augmented_effRes_orig`). However, the full electrical
   farness of `v` in `G_⋆` (and likewise the singleton group forest farness `ρ({v}) = tr((L_⋆)_{-{v}}⁻¹)`)
   also includes the pivot edge term `r_{G_⋆}(v, u⋆) = Ω_α[v, v]`
   (`WeightedGraph.augmented_electricalFarness_eq_forestFarness_add_diag`,
   `WeightedGraph.groupForestFarness_singleton_eq_forestFarness_add_diag`). On the unweighted
   2-vertex complete graph `K₂` at `α = 1`, `Papers.arxiv_2101_06192.counterexample_fcl_elcl_k2`
   verifies `ρ(0) = 2/3` whereas the full electrical farness in `G_⋆` is `4/3` and the closeness
   values are `3 ≠ 9/4`. Crucially, because `ρ(v) + Ω_α[v, v]` is a strictly increasing affine
   function of `Ω_α[v, v]`, vertex rankings are preserved identically
   (`WeightedGraph.forestCloseness_le_iff_augmented_electricalCloseness_le`).

2. **Algorithm 1 Line 13 (`main.tex:647`, prose `main.tex:549-551`) and sample size (`main.tex:634`)**:
   Because `L_⋆†` must satisfy `L_⋆† 1 = 0`, its `V × V` principal block differs from `Ω_α` by a
   uniform additive constant: `L_⋆†[u, v] = Ω_α[u, v] - (n + 2) / (n + 1)²`
   (`WeightedGraph.augmentedLaplacian_pinv_some_some`), with `L_⋆†[u⋆, u⋆] = n / (n + 1)²` and
   `L_⋆†[u⋆, v] = -1 / (n + 1)²`. Consequently, the literal Line 13 update
   `R[v] / τ - x(u⋆) + 2 x(v)` approximates `L_⋆†[v, v]`
   (`WeightedGraph.theorem1_alg1_literal_approx_pinv_diag`) rather than `Ω_α[v, v]`. On `K₂` at
   `α = 1` and `ε = 1/4`, `Papers.arxiv_2101_06192.counterexample_alg1_literal_shift` verifies
   that even with an exact solver and exact edge probabilities, the literal output equals `2/9`
   while `Ω_1[0, 0] = 2/3` (`|2/9 - 2/3| = 4/9 > 1/4`). Two exact repairs are proved: adding the
   constant `(n + 2) / (n + 1)²` to Line 13
   (`WeightedGraph.theorem1_alg1_corrected_approx_forestMatrix_diag`), or directly returning
   `R[v] / τ` since `r_{G_⋆}(u⋆, v) = Ω_α[v, v]`
   (`WeightedGraph.theorem1_direct_ust_approx_forestMatrix_diag`). In addition, the sample count
   `⌈log(2n / δ) / (2 (1 - κ)² ε²)⌉` uses `n` (matching the union bound over `V` and the
   `O(log(n / δ) / ε² · α vol(G))` bound in Theorem 1, `main.tex:718`) rather than `m` in Line 8
   (`main.tex:634`).

3. **Intermediate equation (5) (`eq:rowcol-relation`) in the proof of Theorem 2 (`main.tex:1345-1348`)**:
   In the Appendix proof of Theorem 2 for a connected unweighted 3-regular graph `G` and nonempty
   `S ⊂ V`, Eq. (5) writes `(∑_ℓ A_{iℓ}) (∑_ℓ (A⁻¹)_{ℓi}) = 1` for
   `A = L_{-S} + I`. When `A` has unequal row sums, this pointwise product can exceed `1`:
   `Papers.arxiv_2101_06192.counterexample_eq_rowcol_relation_k33` constructs the connected
   unweighted 3-regular graph `K₃,₃` on `Fin 6` with `S = {0, 3, 4}` and verifies
   `(∑_ℓ A_{1,ℓ}) (∑_ℓ (A⁻¹)_{ℓ,1}) = 3 · (5/14) = 15/14 ≠ 1`. The subsequent bound
   `∑_ℓ (A⁻¹)_{iℓ} ≤ 1` (and hence Theorem 2 itself with the exact threshold `t(n, k)`) remains
   unconditionally true and is proved directly via M-matrix monotonicity applied to `A *ᵥ 1 ≥ 1`
   (`shiftedSub_inv_mulVec_one_bounds`, `cubic_groupForestFarness_ge_threshold`,
   `groupForestCloseness_npHard`).

4. **Proposition 1 (`effres:time-complexity`, `main.tex:464-472`) implicit domain hypotheses**:
   In `WeightedGraph.proposition1_approx_laplacian_pinv_diag` and
   `WeightedGraph.proposition1_expected_ust_work_le`, the formalization makes explicit the standard
   hypotheses from Angriman et al. (2020) that `G` is connected (`G.supportGraph.Connected`), the
   pivot eccentricity satisfies `1 ≤ G.eccentricity u`, and adjacent edge weights are normalized by
   `1 ≤ G.weight x y` (needed to bound `|signedPathEstimator|` by the walk length and `n ≤ vol(G)`).

5. **Lemma 2 (`main.tex:833-836`) nonempty-set domain restriction**:
   `WeightedGraph.groupForestFarness_anti`, `WeightedGraph.groupForestFarness_insert_lt`, and
   `WeightedGraph.groupForestFarness_supermodular` restrict monotonicity and supermodularity of
   group forest farness `ρ(·)` to nonempty subsets (`S₁.Nonempty` / `(A ∩ B).Nonempty`) so that
   the principal submatrix `(L_⋆)_{-S}` is nonsingular (`(L_⋆)_{-∅} = L_⋆` is singular).
