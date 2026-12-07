# Circular flow number of Goldberg snarks (`arXiv:2109.02921`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Robert Lukoťka, *Circular flow number of Goldberg snarks* (`arXiv:2109.02921`, *Discrete Mathematics*, 2024, DOI `https://doi.org/10.1016/j.disc.2023.113792`).

- **Main Theorem (`Papers.arxiv_2109_02921.circularFlowNumber_goldbergSnark_eq`)**: For every `k ≥ 1`, the circular flow number of the Goldberg snark `G_{2k+1}` is `4 + 1 / (k + 1)` (together with `circularFlowNumber_reducedGoldbergGraph_eq` for `H_{2k+1}` and concrete witness `circularFlowNumber_goldbergSnark_one` showing `φ(G_3) = 9 / 2`).
- **Axiom profile**: Proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- **Formalization note (`goldberg.tex:89-95`)**: Lines 89–95 of `goldberg.tex` omit Jaeger's total-sum normalization `b(V(G)) = 0` from the literal definition of balanced valuations, rendering `goldberg.tex:94`, Lemma 2, and Theorem 1 false on `K_4` with `b_err(v) = -1`. Both `K_4` counterexamples and the sharp equivalence repair (`Graph.IsBalancedValuation` in `PaperLib/Combinatorics/NowhereZeroFlow/CircularFlow.lean`) are formalized in `BalancedValuations.lean` and documented in `## Formalization Notes`. All downstream Section 2 and Section 3 results are proved on the repaired canonical carrier.

## Formalization Notes

### 1. Missing Total-Sum Condition `b(V(G)) = 0` (`goldberg.tex:89-95`)

- **Source location**: `goldberg.tex:89-95` (`arXiv:2109.02921`, Section 2, *Balanced valuations*), together with its immediate consequences in `goldberg.tex:94`, Lemma 2 (`goldberg.tex:107-110`), and Theorem 1 (`goldberg.tex:99-104`).
- **Note**: In `goldberg.tex:89-93`, a *balanced valuation* on a bridgeless graph `G` is defined literally as a function `b : V(G) → ℤ` satisfying `b(S) ≤ ∂(S)` for every `S ⊆ V(G)` and `b(v) ≡ ∂({v}) (mod 2)` for every `v ∈ V(G)`, omitting Jaeger's total-sum requirement `b(V(G)) = 0`. Line 94 immediately claims that *"for sets $S$ with $\partial(S) = 0$ the definition of balanced valuation implies $b(S)=0$."* Because taking `S = V(G)` only yields `b(V(G)) ≤ ∂(V(G)) = 0` without a matching lower bound, `b(V(G)) = 0` does not follow from the literal definition.
- **Formalized counterexamples** (`BalancedValuations.lean`, proved under standard Lean axioms):
  Taking `K₄ = Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))` and `b_err(v) = -1` for all `v ∈ Fin 4`:
  1. `Papers.arxiv_2109_02921.literalCounterexample_isLiteralOrientableBalancedValuation`: `b_err` satisfies both literal balancedness (`IsLiteralBalancedValuation`) and literal orientability (`IsLiteralOrientableBalancedValuation`) on `K₄`.
  2. `Papers.arxiv_2109_02921.literalCounterexample_refutes_vertexSum_zero`: `K₄.edgeCut V(K₄) = ∅` (`∂(V(K₄)) = 0`), yet `K₄.vertexSum b_err V(K₄) = -4 ≠ 0`, giving a counterexample to `goldberg.tex:94` under the literal definition.
  3. `Papers.arxiv_2109_02921.literalCounterexample_refutes_complement`: `-b_err` fails literal balancedness and `K₄.phiCut b_err {0} ≠ K₄.phiCut (-b_err) (V(K₄) \ {0})`, giving a counterexample to Lemma 2 under the literal definition.
  4. `Papers.arxiv_2109_02921.literalCounterexample_refutes_bv`: `K₄.phiCut b_err S ≤ 2` for every nonempty edge cut `S ⊑ K₄`, yet `¬ K₄.HasCircularFlow 2`, giving a counterexample to the sufficiency direction of Theorem 1 under the literal definition.
- **Adjusted formulation and downstream verification**:
  Adding the standard zero-sum condition `b(V(G)) = 0` (`vertexSum_vertexSet`) yields Jaeger's canonical definition `Graph.IsBalancedValuation` and `Graph.IsOrientableBalancedValuation` in `PaperLib/Combinatorics/NowhereZeroFlow/CircularFlow.lean`. In `BalancedValuations.lean`, `Papers.arxiv_2109_02921.isBalancedValuation_iff_isLiteralBalancedValuation_and_vertexSum_vertexSet` proves the exact equivalence `G.IsBalancedValuation b ↔ IsLiteralBalancedValuation G b ∧ G.vertexSum b V(G) = 0`, and all Section 2 results (Theorem 1, Lemma 2, Lemma 3, Lemma 4, Lemma 5, Lemma 6, Lemma 7) as well as all Section 3 claims (Claim 1–Claim 16) and the main theorem `φ(G_{2k+1}) = 4 + 1 / (k + 1)` hold cleanly on the repaired carrier.

## Source & Attribution

- **Title**: *Circular flow number of Goldberg snarks*
- **Author(s)**: Robert Lukoťka
- **Copyright**: Copyright © 2024 Robert Lukoťka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02921 (`arXiv:2109.02921v1`); DOI: https://doi.org/10.1016/j.disc.2023.113792; *Discrete Mathematics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All paper modules live under module root `Papers.arxiv_2109_02921` and build on the shared library module `PaperLib.Combinatorics.NowhereZeroFlow.CircularFlow`.

- **`PaperLib/Combinatorics/NowhereZeroFlow/CircularFlow.lean`** (reusable theory built on `Mathlib` graphs and `TauCeti` Hoffman feasibility): defines `Graph.Orientation.IsCircularFlow`, `Graph.HasCircularFlow`, `Graph.circularFlowNumber`, `Graph.vertexSum`, `Graph.IsBalancedValuation`, `Graph.IsOrientableBalancedValuation`, `Graph.phiCut`, and `Graph.valuationFlowNumber`; proves Jaeger's balanced-valuation theorem (`Graph.exists_hasCircularFlow_iff_exists_orientableBalancedValuation` and `Graph.exists_hasCircularFlow_iff_exists_orientableBalancedValuation_of_loopless`), attainment (`Graph.exists_valuationFlowNumber_eq_circularFlowNumber`, `Graph.hasCircularFlow_circularFlowNumber`), contraction monotonicity (`Graph.circularFlowNumber_contractEdges_le`), $(\mathbb{Z}/2\mathbb{Z})^2$-flow extraction for $\varphi(G) \le 4$ (`Graph.exists_isNowhereZeroFlow_fin2_zmod2_of_circularFlowNumber_le_four`), and witness graphs (`B_2`, `B_1`, `K_4`).
- **`BalancedValuations.lean`**: Section 2 (`L89-170`), `K_4` counterexamples and adjusted formulation for `L89-95`, plus Theorem 1, Lemma 2, Lemma 3, Lemma 4, Lemma 5, Lemma 6, and Lemma 7.
- **`GoldbergGraph.lean`**: `goldbergSnark`, `reducedGoldbergGraph`, looplessness, vertex degrees, connectivity of `H_{2k+1}`, and exact contraction isomorphism `reducedGoldbergGraphIsoContractEdges` (`H_{2k+1} ≃ G_{2k+1} / {h_i h_{i+1}}`).
- **`UpperBoundFlow.lean`**: explicit integer flow `goldbergUpperFlow` giving `φ(G_{2k+1}) ≤ 4 + 1/(k+1)`, $V_4$-flow parity obstruction on `H_{2k+1}`, **Claim 1** (`four_lt_circularFlowNumber_reducedGoldbergGraph`), and **Claim 8** (`ncard_edgeCut_ge_four_mul_add_nine`).
- **`OptimalCut.lean`**: block reversal (`revIso`) and twisting (`twistIso`) automorphisms, optimal cut selection (`exists_optimal_cut_maximal_connected`), and **Claim 2** (`connected_compl_of_maximal_optimal_cut`).
- **`Boundaries.lean`**: `BlockComplPath`, `IsLeftBoundary`, `IsRightBoundary`, reversal symmetry, and **Claim 3** (`leftBoundary_unique`, `rightBoundary_unique`).
- **`ColoringAndBoundary.lean`**: **Claim 4**, **Claim 5**, **Claim 6**, **Claim 7** (Configurations 1–4 up to colour switching and reversal, Figure 2), and **Claim 9** (iterated Lemma 6 chains).
- **`BlockTypeDefs.lean`**: the 42 basic block types and all 84 oriented types (`BasicType`, `BlockType`, `HasPreBlockType`, `HasBlockType`) and `revIso`/`twistIso` symmetry transfers.
- **`SwapEngine.lean`**: computable 2-block window engine verifying Lemma 5, Lemma 6/Claim 9, Claim 4, and Claim 5 contradictions on `H_{2k+1}`.
- **`BlockTypes.lean`**: **Claim 10** (`exists_hasBlockType`, classifying all 84 block types with `H_2`/`H_4` external constraints from Figures 3–5) and **Claim 11** (`not_hasBlockType_D3`, `not_hasBlockType_D3_rev`, `exists_survivingBlockType`).
- **`DischargingClaims.lean`**: Claim 16 (`cl04_not_adj`), Claim 12 (`cl01_right`, `cl01_left`), Claim 13, Claim 14, Claim 15, exact Step-3 DAG identities, and local discharging inequality (`block_finalHalfCharge_le`).
- **`DischargingAndMain.lean`**: Step-1 cut accounting, cyclic Step-2/3 telescoping, boundary-bonus bounds, global contradiction (`4k + 9 ≤ ∂(S) ≤ 4k + 8`), `circularFlowNumber_reducedGoldbergGraph_eq`, `circularFlowNumber_goldbergSnark_eq`, and `circularFlowNumber_goldbergSnark_one`.

## Source-to-Lean Correspondence (`goldberg.tex`)

| Source item (`goldberg.tex`) | Lean declaration(s) in `Papers.arxiv_2109_02921` |
|:--- |:--- |
| Main Theorem (`L44`, `L78-80`) | `circularFlowNumber_goldbergSnark_eq`, `circularFlowNumber_reducedGoldbergGraph_eq`, `circularFlowNumber_goldbergSnark_one` |
| `G_{2k+1}`, `H_{2k+1}`, Figure 1 (`L65-80`) | `goldbergSnark`, `reducedGoldbergGraph`, `reducedGoldbergGraphIsoContractEdges` |
| Balanced valuations (`L89-95`, Formalization note) | `IsLiteralBalancedValuation`, `literalCounterexample_*`, `isBalancedValuation_iff_isLiteralBalancedValuation_and_vertexSum_vertexSet` |
| Theorem 1 (`L99-104`) | `balancedValuationTheorem_of_two_le`, `balancedValuationTheorem_of_loopless` |
| Lemma 2 (`L107-110`) | `phiCut_complement`, `valuationFlowNumber_neg_eq` |
| Lemma 3 (`L113-128`) | `phiCut_eq_of_partition`, `phiCut_eq_of_partition_of_connected` |
| Lemma 4 (`L130-136`) | `phiCut_compl_eq_of_partition`, `phiCut_compl_eq_of_partition_of_connected` |
| Lemma 5 (`L140-152`) | `valuation_eq_neg_one_of_not_mem_adj`, `valuation_eq_one_of_mem_adj` |
| Lemma 6 (`L155-159`) | `phiCut_sdiff_eq_of_swap`, `phiCut_union_eq_of_swap`, `phiCut_sdiff_eq_of_half_inter`, `phiCut_union_eq_of_half_inter` |
| Lemma 7 (`L162-170`) | `ncard_edgeCut_ge_of_four_lt_phiCut` |
| Claim 1 (`L179-186`) | `not_isNowhereZeroFlow_fin2_zmod2_reducedGoldbergGraph`, `four_lt_circularFlowNumber_reducedGoldbergGraph` |
| Optimal cut & Claim 2 (`L188-193`) | `exists_optimal_cut_maximal_connected`, `connected_compl_of_maximal_optimal_cut` |
| Boundaries & Claim 3 (`L198-208`) | `IsLeftBoundary`, `IsRightBoundary`, `leftBoundary_unique`, `rightBoundary_unique` |
| Claim 4, Claim 5, Claim 6 (`L212-220`) | `not_all_same_color_of_three_set`, `not_mono_walk_length_two_of_lt_nine_halves`, `not_le_one_color_of_isTree_seven_of_lt_nine_halves`, `not_le_two_color_of_two_five_cycles_of_lt_nine_halves` |
| Claim 7, Figure 2 (`L222-236`) | `blockColoring_matches_confs`, `blockColoring_matches_eight_up_to_rev` |
| Claim 8 (`L239-241`) | `ncard_edgeCut_ge_four_mul_add_nine` |
| Claim 9 (`L253-256`) | `swapChain_phiCut_eq`, `ncard_edgeCut_ge_of_swapChain_component_S`, `ncard_edgeCut_ge_of_swapChain_component_compl` |
| Claim 10, Figures 3–5 (`L260-349`) | `exists_hasPreBlockType`, `exists_hasBlockType` |
| Claim 11 (`L363-370`) | `not_hasBlockType_D3`, `not_hasBlockType_D3_rev`, `exists_survivingBlockType` |
| Claim 12 (`L373-391`) | `isRbPair_of_step2SendRight`, `isLbPair_of_step2SendLeft`, `cl01_right`, `cl01_left` |
| Claim 13, Claim 14, Claim 15 (`L394-404`) | `claim_cl02`, `claim_cl02_right`, `claim_cl02b`, `claim_cl02b_right`, `claim_cl03`, `claim_cl03_of_isRbPair_false`, `claim_cl03_right`, `claim_cl03_right_of_isLbPair_false` |
| Claim 16 (`L407-413`) | `cl04_not_adj`, `pairValid_of_adj` |
| Discharging argument (`L352-434`) | `block_finalHalfCharge_le`, `two_mul_ncard_edgeCut_eq_sum_step1`, `sum_step2_net_eq_zero`, `sum_step3_net_eq_zero`, `not_exists_valuationFlowNumber_lt_reducedGoldbergGraph` |
