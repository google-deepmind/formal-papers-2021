# Coresets for Clustering with Missing Values

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Coresets for Clustering with Missing Values* (`arXiv:2106.16112`).

All declarations live in `namespace Papers.arxiv_2106_16112`, are exported through
`Papers/arxiv_2106_16112.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Coresets for Clustering with Missing Values*
- **Author(s)**: Vladimir Braverman, Shaofeng H. -C. Jiang, Robert Krauthgamer, Xuan Wu
- **Copyright**: Copyright © 2021 Vladimir Braverman, Shaofeng H. -C. Jiang, Robert Krauthgamer, Xuan Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.16112 (`arXiv:2106.16112v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_16112.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2106_16112/Defs.lean` | Missing-value space `ℝ_?^d`, distances, `(k, z)`-Clustering cost, `ε`-coresets, sensitivity, shattering dimension, `k`-Center coresets, restrictions, and `(j, k, d)`-families |
| `Papers/arxiv_2106_16112/ShatteringDim.lean` | Lemma 3.3: `sdim_max(ℝ_?^d) ≤ 3d + 2` via Sauer–Shelah |
| `Papers/arxiv_2106_16112/CoordinateFamily.lean` | Lemma 3.7, Lemma 3.8, `(jk)^{O(min(j, k))}` bound, and the `j + k > d` edge-case counterexample |
| `Papers/arxiv_2106_16112/RandomProjection.lean` | Lemma 3.9, Facts 3.10–3.11, Lemma 3.12, and the single-constant Fact 3.11 counterexample |
| `Papers/arxiv_2106_16112/ImportanceSampling.lean` | Theorem 3.2: double-sample relative VC approximation and Feldman–Schmidt–Sohler importance sampling |
| `Papers/arxiv_2106_16112/AVLFurthest.lean` | 1D AVL-tree `UpperBound`, `LowerBound`, and `Furthest(C)` queries with logarithmic visit bounds |
| `Papers/arxiv_2106_16112/DynamicGonzalez.lean` | Algorithm 5 and Lemma 3.13: dynamic projected Gonzalez data structure |
| `Papers/arxiv_2106_16112/DynamicCoreset.lean` | Algorithm 4 and Lemma 3.6: dynamic `k`-Center coreset for missing-value `j`-points |
| `Papers/arxiv_2106_16112/Sensitivity.lean` | Algorithm 2, Lemma 3.5, Algorithm 3, Lemma 3.4, and the exact-`log` counterexample |
| `Papers/arxiv_2106_16112/MainResults.lean` | Theorem 3.1, Theorem 1.1, Corollary 1.3, Theorems 1.2 & 5.1, and joint non-vacuity witness |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_16112` |
| :--- | :--- |
| Preliminaries: `ℝ_?^d`, `I_x`, `j`-points, `dist_I`, `dist` (`main.tex:345-350`) | `MissingPoint`, `presentCoords`, `missingCoords`, `IsJPoint`, `inducedDist`, `missingDist`, `centerDist`, `distToSet` (`Defs.lean`) |
| Definition 2.1 (`main.tex:356-364`): `(k, z)`-Clustering | `clusteringCost`, `weightedClusteringCost` (`Defs.lean`) |
| Definition 2.2 (`main.tex:366-375`): `ε`-coreset for `(k, z)`-Clustering | `IsEpsCoreset` (`Defs.lean`) |
| Equation (1) (`main.tex:406-410`): Sensitivity `σ*_x` | `sensitivity` (`Defs.lean`) |
| Definition 3.1 (`main.tex:435-445`): Shattering dimension | `weightedBall`, `weightedBallFamily`, `HasShatteringDimBound`, `weightedShatteringDim`, `maxShatteringDim` (`Defs.lean`) |
| Theorem 3.2 (`main.tex:453-471`): Importance-sampling framework | `importancePMF`, `frameworkSampleCount`, `relative_vc_approx_prob`, `importance_sampling_framework` (`ImportanceSampling.lean`) |
| Lemma 3.3 (`main.tex:497-500`): `sdim_max(ℝ_?^d) = O(d)` | `hasShatteringDimBound_three_mul_add_two`, `maxShatteringDim_le`, `maxShatteringDim_le_five_mul` (`ShatteringDim.lean`) |
| Definition 3.2 (`main.tex:600-609`): `α`-coreset for `k`-Center | `maxDistToSet`, `IsKCenterCoreset`, `IsMetricKCenterCoreset` (`Defs.lean`) |
| Algorithm 2 (`main.tex:626-641`) & Lemma 3.5 (`main.tex:644-651`) | `peelLayers`, `sensitivityPeel`, `lemma_vx12_sensitivity`, `counterexample_vx12_exact_log` (`Sensitivity.lean`) |
| Lemma 3.6 (`main.tex:688-699`) & Algorithm 4 (`main.tex:943-968`) | `DynamicMissingKCenterState`, `lemma_dynamic_missing_kcenter_given_family`, `lemma_dynamic_missing_kcenter` (`DynamicCoreset.lean`) |
| Algorithm 3 (`main.tex:709-726`) & Lemma 3.4 (`main.tex:503-512`) | `dynamicPeelLoop`, `dynamicSensitivityAlgorithm`, `lemma_sensitivity_full` (`Sensitivity.lean`) |
| Definition 3.3 (`main.tex:752-761`): Restricted dataset `X_{|I}` and `Y^{-1}` | `restrictPoint`, `restrictCenter`, `restrictDataset`, `preimageRestrict` (`Defs.lean`) |
| Definition 3.4 (`main.tex:775-778`): `(j, k, d)`-family | `IsJKDFamily`, `IsStrongJKDFamily`, `isStrongJKDFamily_iff_isJKDFamily` (`Defs.lean`) |
| Lemma 3.7 (`main.tex:781-807`): Family-to-coreset lifting | `strongFamily2coreset`, `family2coreset_of_le`, `counterexample_family2coreset_of_gt` (`CoordinateFamily.lean`), `strongFamily2coreset_of_reps` (`DynamicCoreset.lean`) |
| Lemma 3.8 (`main.tex:814-835`): Existence & sampling of `(j, k, d)`-families | `randomFamilyPMF`, `familySampleCount`, `randomFamily_isStrongJKDFamily_prob`, `exists_strongJKDFamily`, `familyRatio_le_exp_mul_pow_min`, `familySampleCount_le_exp_pow_min` (`CoordinateFamily.lean`) |
| Lemma 3.9 (`main.tex:847-877`): Approximate Gonzalez | `IsApproxGonzalezSeq`, `approx_gonzalez_coreset`, `exact_gonzalez_is_three_coreset` (`RandomProjection.lean`) |
| Facts 3.10 & 3.11 (`main.tex:899-905`): 1D Gaussian projections | `stdGaussian_inner_unit_law`, `gaussian_anticoncentration_le`, `gaussian_tail_le_exp`, `gaussian_anticoncentration_and_tail`, `not_exists_single_const_gaussian_bounds` (`RandomProjection.lean`) |
| Lemma 3.12 (`main.tex:908-927`): Random projection guarantee | `GoodProjectionCollection`, `projectionVectorCount`, `random_projection_guarantee` (`RandomProjection.lean`) |
| 1D `Furthest(C)` queries (`main.tex:979-1003`) | `avlLowerBound`, `avlUpperBound`, `furthestQuery`, `furthestQuery_spec`, `furthestQueryVisits_le_log` (`AVLFurthest.lean`) |
| Algorithm 5 (`main.tex:1017-1043`) & Lemma 3.13 (`main.tex:933-940`) | `DynamicGonzalezState`, `dynamicGonzalez_getCoreset_isCoreset`, `lemma_dynamic_gonzalez` (`DynamicGonzalez.lean`) |
| Theorem 3.1 (Algorithm 1, `main.tex:381-390, 484-494`) | `mainApproxFactor`, `totalSensitivityUpperBound`, `mainCoresetSizeBound`, `theorem_main_full`, `exists_eps_coreset_kzc` (`MainResults.lean`) |
| Theorem 1.1 (`main.tex:190-200`): `k`-Means specialization | `theorem_main_kmeans` (`MainResults.lean`) |
| Corollary 1.3 (`main.tex:234-240`) & Optimal 1-Mean (`main.tex:1247`) | `optimalOneMean`, `optimalOneMean_le`, `coreset_approx_transfer`, `log_power_absorption`, `corollary_near_linear_ptas`, `corollary_near_linear_ptas_k_eq_one` (`MainResults.lean`) |
| Theorems 1.2 & 5.1 (`main.tex:208-211, 1312-1325`): Lower bound | `lbPoint`, `lbDataset`, `lower_bound_coreset_contains_all`, `four_pow_le_mul_centralBinom`, `theorem_lower_bound` (`MainResults.lean`) |

## Formalization Notes

1. **Definition 3.4 and Lemma 3.7 when `j + k > d` (`main.tex:775-807`, `arXiv:2106.16112`)**:
   Definition 3.4 defines a `(j, k, d)`-family using exact cardinalities `|J| = j` and `|K| = k`
   with `J ∩ K = ∅`. When `j + k > d`, no such disjoint pair `(J, K)` exists in `[d]`, so the
   empty family `ℐ = ∅` vacuously satisfies `IsJKDFamily j k d ∅`, refuting the literal statement
   of Lemma 3.7 (`Papers.arxiv_2106_16112.counterexample_family2coreset_of_gt`). When
   `j + k ≤ d`, the exact-cardinality definition is equivalent to the strong inequality condition
   `|J| ≤ j` and `|K| ≤ k` (`Papers.arxiv_2106_16112.isStrongJKDFamily_iff_isJKDFamily`),
   yielding Lemma 3.7 directly (`Papers.arxiv_2106_16112.family2coreset_of_le`). Using
   `Papers.arxiv_2106_16112.IsStrongJKDFamily` (`|J| ≤ j, |K| ≤ k`), both Lemma 3.7
   (`Papers.arxiv_2106_16112.strongFamily2coreset`,
   `Papers.arxiv_2106_16112.strongFamily2coreset_of_reps`) and Lemma 3.8
   (`Papers.arxiv_2106_16112.randomFamily_isStrongJKDFamily_prob`,
   `Papers.arxiv_2106_16112.exists_strongJKDFamily`) hold unconditionally for all `d, j, k ≥ 1`.

2. **Two universal constants in Fact 3.11 (`main.tex:903-905`, `arXiv:2106.16112`)**:
   Fact 3.11 writes a single universal constant `c > 0` for both the small-ball bound
   `P[|Z| ≤ 1/k] ≤ c/k` and the tail bound `P[|Z| ≥ t] ≤ exp(-c t²)` for all `t > 0`. No single
   `c > 0` satisfies both inequalities simultaneously across all `t > 0` and `k ≥ 1`
   (`Papers.arxiv_2106_16112.not_exists_single_const_gaussian_bounds`). The formalization proves
   both bounds with two explicit universal constants (`c₁ = 1`, as well as the sharp constant
   `√(2/π)`, and `c₂ = 1/20`) in `Papers.arxiv_2106_16112.gaussian_anticoncentration_and_tail`
   and `Papers.arxiv_2106_16112.gaussian_anticoncentration_le`, which suffices for Lemma 3.12.

3. **Harmonic number bound in Lemma 3.5 (`main.tex:644-651`, `arXiv:2106.16112`)**:
   Lemma 3.5 states `∑_{x ∈ X} σ_x ≤ α^z · T · log |X|`. Because layer `i` contributes at most
   `α^z · T / i`, the exact peeling sum is bounded by `α^z · T · H_{|X|}`, and at `|X| = 2`,
   `T = 1`, `α = 1`, `z = 1` the sum `H_2 = 3/2` strictly exceeds both `ln 2` and `log₂ 2 = 1`
   (`Papers.arxiv_2106_16112.counterexample_vx12_exact_log`). The sharp bound
   `α^z · T · H_{|X|} ≤ α^z · T · (1 + ln |X|)` is proved in
   `Papers.arxiv_2106_16112.lemma_vx12_sensitivity`.

4. **Explicit operation counts, single-representative lifting, and asymptotic bookkeeping (`main.tex:389, 509-511, 964, 1037, 1076-1085`)**:
   - In Algorithm 5 (`main.tex:1037`), selecting `v⋆ = argmax_{v ∈ 𝒱} dist(x_v, Q)` across `k + 1`
     iterations computes `O(k² l)` distances in `ℝ^m` (`O(k² m l)` coordinate operations) in
     addition to the `O((k² log q + m) l)` projection and AVL-tree visits tallied at
     `main.tex:1076-1085`. `Papers.arxiv_2106_16112.DynamicGonzalezState.getCoresetVisits_le` and
     `Papers.arxiv_2106_16112.DynamicGonzalezState.getCoresetFullOps_eq` establish the exact
     bounds for both tree visits (`≤ 4 (k + 1) k l log₂(q + 1)`) and full distance operations
     (`≤ (k + 1) k l m`), which are aggregated per update in
     `Papers.arxiv_2106_16112.DynamicMissingKCenterState.perUpdateFullOps_le` and across the full
     peeling loop in `Papers.arxiv_2106_16112.lemma_sensitivity_full`, preserving Lemma 3.4's
     `Õ(((j+k)^{j+k+2}/(j^j k^{k-2})) n d)` total running time.
   - In Algorithm 4 (`main.tex:964`), distinct missing-value points can restrict to the same vector
     in `ℝ^I`; lifting one active preimage representative per restricted coreset point
     (`Papers.arxiv_2106_16112.strongFamily2coreset_of_reps`) maintains the `α √d`-coreset
     guarantee with size `≤ (k + 1) · |ℐ|`.
   - In Lemma 3.4 (`main.tex:509`), our explicit sensitivity-sum bound retains the `log d` factor
     from `|ℐ|` and the explicit `(1 + 16 √2)^z` factor from `α = O(k √(d log n))`. In Theorem 3.1
     (`main.tex:389`), the running time is written with `(j + k)^{j+k+1}` whereas Algorithm 1
     invokes Lemma 3.4 (`main.tex:511`), which has `(j + k)^{j+k+2}`; both specialize to
     `(jk)^{O(min(j, k))}` in Theorem 1.1 (`main.tex:199`).

5. **Corollary 1.3 (`main.tex:226-240`, `arXiv:2106.16112`)**:
   Corollary 1.3 speeds up the external quadratic-time weighted `k`-Means PTAS of Eiben et al.
   (SODA 2021) by executing it on the coreset. Rather than postulating an axiom for that external
   algorithm, the formalization proves the unconditional approximation transfer
   (`Papers.arxiv_2106_16112.coreset_approx_transfer`), the polylog-absorption inequality
   (`Papers.arxiv_2106_16112.log_power_absorption`), the parametric near-linear PTAS speedup for
   any weighted `k`-Means PTAS (`Papers.arxiv_2106_16112.corollary_near_linear_ptas`), and an
   unconditional concrete `k = 1` instantiation
   (`Papers.arxiv_2106_16112.corollary_near_linear_ptas_k_eq_one`) via the exact weighted 1-mean
   (`Papers.arxiv_2106_16112.optimalOneMean`).

6. **Non-vacuity witness**:
   `Papers.arxiv_2106_16112.nonvacuity_witness_main_results` constructs a concrete 3-point
   dataset `X ⊂ ℝ_?^4` of `1`-points with genuine missing coordinates and strictly positive
   `2`-Means cost, and instantiates `Papers.arxiv_2106_16112.exists_eps_coreset_kzc` at
   `d = 4, j = 1, k = 2, z = 2, ε = 1/4`.

## Reused Upstream Libraries

Beyond `Mathlib`, this formalization directly builds on:
- `PaperLib.Statistics.HighDimensional.VapnikChervonenkis.SauerShelahShattering` (Sauer–Shelah
  shattering bound used in `ShatteringDim.lean`).
- `CslibFrontier.Algorithms.Lean.KCenter.Gonzalez` (exact Gonzalez 2-approximation bridge in
  `RandomProjection.lean`).
- `CslibFrontier.DataStructure.AVLTree.Erase` (balanced AVL trees with logarithmic height bounds
  used in `AVLFurthest.lean` and `DynamicGonzalez.lean`).
- `CslibFrontier.Probability.{IID,PMF.Event,Product,BitString.Rademacher}`,
  `CslibFrontier.Foundations.Data.BitString.Sign`, and
  `CslibFrontier.MachineLearning.PACLearning.DoubleSample` (i.i.d. sampling, Rademacher
  concentration, and double-sample symmetrization in `CoordinateFamily.lean` and
  `ImportanceSampling.lean`).
