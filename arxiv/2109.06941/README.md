# Monotone Complexity of Spanning Tree Polynomial Re-visited (`arXiv:2109.06941`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, claims, and theorems in *Monotone Complexity of Spanning Tree Polynomial Re-visited* (`arXiv:2109.06941v1`), built on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Monotone Complexity of Spanning Tree Polynomial Re-visited*
- **Author(s)**: Arkadev Chattopadhyay, Rajit Datta, Utsab Ghosal, Partha Mukhopadhyay
- **Copyright**: Copyright © 2021 Arkadev Chattopadhyay, Rajit Datta, Utsab Ghosal, Partha Mukhopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06941 (`arXiv:2109.06941v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2109_06941.lean`: Top-level umbrella importing all eight submodules.
- `Papers/arxiv_2109_06941/Defs.lean`: Monotone arithmetic circuits over `ℝ≥0` (`MonotoneCircuit`, `monotoneCircuitPoly`) built on `Cslib.Circuits.Circuit` and `Cslib.Circuits.arithSignature`; coefficientwise order and `L∞` norm (`IsMonotonePoly`, `PolyLe`, `IsZeroOnePoly`, `polyInfNorm`); set-multilinear monomials and the complete polynomial `F_{n,m}` (`fullSetMultilinear`) built on `MvPolynomial.IsSetMultilinear`; nearly-balanced partitions, communication function `commFunc`, and best-partition discrepancy (`bestPartitionDiscrepancy`) built on `Cslib.Communication.discrepancy`; directed spanning tree maps (`parentOfMap`, `IsSpanningTreeMap`) and polynomials (`spanningTreePoly`, `completeSpanningTreePoly`).
- `Papers/arxiv_2109_06941/MonotoneStructure.lean`: Theorem 2.1 (`monotone_circuit_structure`) proved directly by multiplication-gate peeling induction, and Theorem 2.2 (`ip_discrepancy_le`) derived from `Cslib.Communication.discrepancy_dotProduct_sq_mul_two_pow_le`.
- `Papers/arxiv_2109_06941/SpectralMatrixTree.lean`: Adjacency and Laplacian spectral parameters (`secondAdjEigenvalue`, `secondAbsAdjEigenvalue`, `ascLapEigenvalue`), Lemma 3.1 (`expander_mixing_lemma`), one-sided edge expansion (`card_interedges_compl_ge`), Theorem 3.1 (`matrix_tree_eigenvalue_formula`) via Kirchhoff's Matrix-Tree Theorem (`SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree'`), and the regular-graph spanning tree lower bound (`card_spanningTrees_ge_of_isRegular`).
- `Papers/arxiv_2109_06941/ExpanderLowerBound.lean`: Remark 3.1 (`spanningTreeEquivSpanningTreeMap`, `card_support_spanningTreePoly_eq_natCard_isTree`) via Tutte's directed matrix-tree theorem (`Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence`), Theorem 1.1 (`spanning_tree_expander_monotone_lower_bound`), and the non-complete cocktail party graph witness (`cocktailPartyGraph`, `cocktailPartyGraph_witness`).
- `Papers/arxiv_2109_06941/DiscrepancySensitivity.lean`: Lemma 4.3 (`monotone_eq_sum_zeroOne`, `monotone_product_rectangular_decomp`), signed measure `signedMeasure`, Lemma 4.1 (`signedMeasure_product_le`), Lemma 4.2 (`signedMeasure_sub_ge`, `signedMeasure_add_ge`), and Theorem 1.3 (`discrepancy_sensitivity_sub`, `discrepancy_sensitivity_add_general`, `discrepancy_sensitivity_add`).
- `Papers/arxiv_2109_06941/GadgetReduction.lean`: Problem 5.1 (`commSpanningTree`), Remarks 5.1–5.2 (`commSpanningTree_eq_true_iff`), Section 5.1 gadget reduction `G_{x,y}` (`gadgetV1`, `gadgetParent`), Claim 5.1 (`gadget_isSpanningTree_iff_dotProduct`), Lemma 5.1 (`exists_fixed_partition_dist_low_discrepancy`), embedded gadget (`embedGadget`, `isSpanningTreeMap_embedGadget_iff`), universal distribution (`universalDist`), Definition 5.1 (`HonoursSubgadget`, `goodSubgadgets`), and Remark 5.3 (`good_perm_factorizes`).
- `Papers/arxiv_2109_06941/UniversalDiscrepancy.lean`: Lemma 5.3 (`prob_bad_perm_le`) via injection counting and binary entropy (`Cslib.sum_choose_le_exp_mul_binEntropy`, `Cslib.binEntropy_le_mul_log_exp_one_div`), Lemma 5.2 (`universal_dist_discrepancy_le`), and Lemma 1.1 (`exists_universal_dist_spanning_tree`).
- `Papers/arxiv_2109_06941/SensitiveLowerBound.lean`: Theorem 1.2 (`spanning_tree_sensitive_lower_bound`) and joint intended-domain non-vacuity witnesses (`theorem12_nonvacuity_witness`, `theorem13_nonvacuity_witness`).

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2109.06941v1`) | Lean Declaration (`Papers.arxiv_2109_06941.*`) | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm:spanning-tree`) | `spanning_tree_expander_monotone_lower_bound` | `ExpanderLowerBound.lean` |
| Theorem 1.2 (`thm:spanning-tree-sensitive`) | `spanning_tree_sensitive_lower_bound` | `SensitiveLowerBound.lean` |
| Theorem 1.3 (`thm-sensitivity-intro`) | `discrepancy_sensitivity_sub`, `discrepancy_sensitivity_add`, `discrepancy_sensitivity_add_general` | `DiscrepancySensitivity.lean` |
| Lemma 1.1 (`lem:variable-dist-intro`) | `exists_universal_dist_spanning_tree` | `UniversalDiscrepancy.lean` |
| Theorem 2.1 (`thm:monotone-structure`) | `monotone_circuit_structure` | `MonotoneStructure.lean` |
| Theorem 2.2 (`thm:ip-discrepancy`) | `ip_discrepancy_le` | `MonotoneStructure.lean` |
| Lemma 3.1 (`lem:expmixing`) | `expander_mixing_lemma`, `card_interedges_compl_ge` | `SpectralMatrixTree.lean` |
| Theorem 3.1 (`thm:matrix-tree`) | `matrix_tree_eigenvalue_formula`, `card_spanningTrees_ge_of_isRegular` | `SpectralMatrixTree.lean` |
| Remark 3.1 | `spanningTreeEquivSpanningTreeMap`, `card_support_spanningTreePoly_eq_natCard_isTree` | `ExpanderLowerBound.lean` |
| Lemma 4.1 (`upper-bound-lemma`) | `signedMeasure_product_le`, `abs_signedMeasure_product_le_norm_mul` | `DiscrepancySensitivity.lean` |
| Lemma 4.2 (`lower-bound-lemma`) | `signedMeasure_sub_ge`, `signedMeasure_add_ge` | `DiscrepancySensitivity.lean` |
| Lemma 4.3 (`rect-poly`) | `monotone_eq_sum_zeroOne`, `monotone_product_rectangular_decomp` | `DiscrepancySensitivity.lean` |
| Problem 5.1 & Remarks 5.1–5.2 | `commSpanningTree`, `commSpanningTree_eq_true_iff` | `GadgetReduction.lean` |
| Claim 5.1 (`rectangular-reduction`) | `gadget_isSpanningTree_iff_dotProduct` | `GadgetReduction.lean` |
| Lemma 5.1 (`lem:fixed-dist`) | `exists_fixed_partition_dist_low_discrepancy` | `GadgetReduction.lean` |
| Definition 5.1 (`honour`) & Remark 5.3 (`good`) | `HonoursSubgadget`, `goodSubgadgets`, `good_perm_factorizes` | `GadgetReduction.lean` |
| Lemma 5.2 (`lem:variable-dist`) | `universal_dist_discrepancy_le` | `UniversalDiscrepancy.lean` |
| Lemma 5.3 (`bad-prob`) | `prob_bad_perm_le` | `UniversalDiscrepancy.lean` |

## Upstream Carriers Reused

- `Cslib.Circuits.Circuit`, `Cslib.Circuits.arithSignature`, `Cslib.Circuits.arithInterpretationWith`, `Cslib.Circuits.ArithOp.mulCost`
- `MvPolynomial.IsSetMultilinear`, `MvPolynomial.BlockChoice`, `MvPolynomial.blockMonomial`, `MvPolynomial.coeff_mul_blockMonomial` (`CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear`)
- `Cslib.Communication.discrepancy`, `Cslib.Communication.abs_sum_le_discrepancy`, `Cslib.Communication.exists_abs_sum_eq_discrepancy`, `Cslib.Communication.discrepancy_dotProduct_sq_mul_two_pow_le` (`CslibFrontier.Computability.Communication.Discrepancy`)
- `SimpleGraph.det_lapMatrix_submatrix_eq_natCard_isTree'` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MatrixTree`)
- `Digraph.det_laplacian_adjMatrix_submatrix_eq_natCard_isInArborescence`, `Digraph.parentDigraph`, `Digraph.isInArborescence_parentDigraph_iff` (`CslibFrontier.Foundations.Combinatorics.Digraph.{Arborescence,MatrixTree}`)
- `Cslib.sum_choose_le_exp_mul_binEntropy`, `Cslib.binEntropy_le_mul_log_exp_one_div` (`CslibFrontier.Foundations.Data.Nat.Choose.Entropy`)
- `Matrix.IsHermitian.eigenvalues₀`, `Matrix.IsHermitian.eigenvectorBasis`, `SimpleGraph.lapMatrix`, `SimpleGraph.posSemidef_lapMatrix` (`Mathlib`)

## Formalization Notes

- **Theorem 1.1 & Lemma 3.1**: Theorem 1.1 is proved for the signed second-largest adjacency eigenvalue `secondAdjEigenvalue G ≤ d ^ (1 - ε)` (which is weaker as a hypothesis—hence yields a stronger theorem—than bounding `max |λ₂| |λ_n|`), while Lemma 3.1 is proved both in full two-sided form for `secondAbsAdjEigenvalue G` (`expander_mixing_lemma`) and in one-sided cut lower-bound form for `secondAdjEigenvalue G` (`card_interedges_compl_ge`). The cocktail party graph family `cocktailPartyGraph` (`K_{2m} \ M`) provides an explicit non-complete witness with `λ₂ ≤ 0`.
- **Theorem 1.3 & Theorem 1.2**: In `discrepancy_sensitivity_sub`, `ε ≤ 1` follows automatically from monotonicity of the circuit and `γ < 1 / 3`. For `F_{n,m} + ε * f`, `discrepancy_sensitivity_add_general` establishes the unrestricted-`ε` bound `ε / (3 * (1 + ε) * γ) ≤ C.size` for all `ε ≥ 6γ / (1 - 3γ)`, from which both the exact paper bound `ε / (6γ)` for `ε ≤ 1` (`discrepancy_sensitivity_add`) and the unrestricted-`ε` Theorem 1.2 follow.
- **Explicit constants**: All asymptotic `O(·)` / `Ω(·)` expressions are formalized with explicit positive universal constants verified in Lean (`c = 1 / 100, N₀ = 500` in Theorem 1.1; `α = 1 / 65536, β = 1 / 256` and exponent `1 / 300` in Lemma 5.3; `c = 1 / 20000000, N₀ = 10000000` in Lemma 1.1; `η = c₀ / 2, c = c₀ / 4` in Theorem 1.2).
