# Boundary Independence Broadcast Number of a Tree (`arXiv:2105.02312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of C. M. Mynhardt and L. Neilson, *Lower Bound and Exact Values for the Boundary Independence Broadcast Number of a Tree* (`arXiv:2105.02312v1`, submitted 2021-05-05).

All definitions, lemmas, propositions, observations, theorems, corollaries, and claims from the paper are formalized `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `SimpleGraph` carriers (`IsTree`, `IsStarlike`, `IsCaterpillar`, `pathGraph`, `spiderGraph`, `doubleStar`), with no extra external axioms or conditional conjectures. Open questions from Sections 2 and 6 are left as open mathematical problems; the affirmative strict-inequality remark for two-branch trees after Corollary 5.3 is formalized.

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Lower Bound and Exact Values for the Boundary Independence Broadcast Number of a Tree*
- **Author(s)**: C. M. Mynhardt, L. Neilson
- **Copyright**: Copyright © 2021 C. M. Mynhardt, L. Neilson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02312 (`arXiv:2105.02312v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of Sections 1–5 of `arXiv:2105.02312v1`, including the cited prerequisites from Mynhardt–Neilson (`Prop 3.1`, `Obs 3.2`, `Prop 3.3`, `Cor 3.4`, `Lemma 3.5`, `Lemma 3.6`, and `Theorem 2.2`) proved in full rather than assumed. Section 6 lists open research questions and problems, together with the separation remark on spiders `Sp(2^k)` (`α_bn = 2k` vs `α = k + 1`); both that separation and Question 1's strict upper inequality for the two-branch family of Corollary 5.3 are proved alongside the main results.

## Section-to-Module Mapping

| Source section / label | Formalized content | Lean module & main declarations |
|:--- |:--- |:--- |
| §1 (`Sec_broadcast_Defs`, `SecTreeDefs`) | Broadcasts, boundary independence, `α_bn(G)`, branch sets, endpaths, `R(T)`, `W_int(T)`, `Int(T)`, `T_b`, `loss(v)` | `Papers/arxiv_2105_02312/Defs.lean`: `IsBroadcast`, `IsBnIndep`, `bnIndepBroadcastNum`, `branchNum`, `IsEndpath`, `branchLeaves`, `smallLeafBranchSet`, `rhoNum`, `intDegTwoSet`, `interiorGraph`, `branchSubtree`, `lossVal` |
| §3 (`prop-max-bn`, `edge-covered`, `Prop=`) | Maximality criteria, unique edge coverage, spanning-tree bound, `α_bn(T) ≤ n - 1` iff path or generalized spider | `Papers/arxiv_2105_02312/Maximality.lean`: `isMaximalBnIndep_iff_isDominating_and`, `isMaximalBnIndep_iff_forall_component_ncard`, `bnIndepBroadcastNum_le_spanningTree`, `IsTree.bnIndepBroadcastNum_le_card_sub_one`, `bnIndepBroadcastNum_eq_card_sub_one_iff_path_or_spider` |
| Endpath & subtree metric APIs | Path distance additivity, endpath balls, branch-subtree convexity, two-branch `R(T) = ∅` | `Papers/arxiv_2105_02312/Endpaths.lean`: `IsTree.mem_support_of_dist_le_endpath`, `IsTree.dist_branchSubtree_eq`, `IsTree.two_le_ncard_branchLeaves_of_branchNum_eq_two`, `IsTree.rhoNum_eq_zero_of_branchNum_eq_two` |
| §2 (`Thm_LB`), §4 (`Sec_lower_pf`) | General lower bound `n - b(T) - \|W_int(T)\| + α(Int(T)) ≤ α_bn(T)` and `doubleStar 2 2` witness | `Papers/arxiv_2105_02312/LowerBound.lean`: `IsTree.lowerBound_bnIndepBroadcastNum`, `IsTree.card_add_indepNum_interiorGraph_le`, `exists_doubleStar_two_two_lowerBound` |
| §3 (`Lem_hear1`) | Local broadcast replacement, leaf-hearing & non-leaf reduction lemmas, `diam(T) < α_bn(T)`, branch-leaf values | `Papers/arxiv_2105_02312/TreeLemmas.lean`: `localReplacement_isBnIndep`, `IsAlphaBnBroadcast.not_hears_of_isLeaf_of_not_isLeaf`, `IsTree.exists_isAlphaBnBroadcast_gtOneSet_subset_leafSet`, `IsAlphaBnBroadcast.leaf_of_mem_branchLeaves` |
| §2 (`ThmMain`), §3 (`Lem_branch`) | Branch-overdomination dichotomy and general tree upper bound `α_bn(T) ≤ n - b(T) + ρ(T)` | `Papers/arxiv_2105_02312/TreeBroadcasts.lean`: `IsTree.exists_isAlphaBnBroadcast_branch_cases`, `IsTree.bnIndepBroadcastNum_le_card_sub_branchNum_add_rhoNum` |
| §2 (`Thm_Trees_both`, `Wint=empty`, `Cor_RT_Ind`), §3 (`Cor_Cat`), §6 | Combined bounds for non-path trees, `W_int(T) = ∅` bounds, empty/independent `R(T)`, caterpillar equality, `Fin 8` & `Sp(2^k)` witnesses | `Papers/arxiv_2105_02312/MainBounds.lean`: `IsTree.bounds_of_not_iso_pathGraph`, `IsTree.bounds_of_intDegTwoSet_eq_empty`, `IsTree.bnIndepBroadcastNum_eq_of_intDegTwoSet_eq_empty`, `IsCaterpillar.bnIndepBroadcastNum_eq_of_induce_branchVertexSet`, `exists_threeBranchCat_witness`, `spiderGraph_two_bnIndep_and_indepNum` |
| §5 (`Thm_b(T)2_pf`) decomposition | Vertex & weight partitions, `Int(T) ≃g P_{k-1}`, lower-bound broadcasts, branch-vertex zero lemma | `Papers/arxiv_2105_02312/TwoBranchStructure.lean`: `twoBranch_vertex_partition`, `twoBranch_indepNum_interiorGraph`, `twoBranch_lower_bound`, `twoBranch_alpha_branchVertex_zero`, `twoBranch_sum_branchSubtree_le` |
| §2 (`b(T)2`), §5 (`Cl1`, `Cl2`, `between`, `Fig_lb4`) | Exact formula for two-branch trees, Claims 1 & 2, strict-separation corollary (with Question 1 strict bound), `Fin 14` witness | `Papers/arxiv_2105_02312/TwoBranch.lean`: `twoBranch_claim_one`, `twoBranch_claim_two`, `IsTree.bnIndepBroadcastNum_eq_of_branchVertexSet_eq_pair`, `IsTree.strict_between_of_branchVertexSet_eq_pair`, `IsTree.strict_between_question1_of_branchVertexSet_eq_pair`, `exists_fig4_twoBranch_witness` |
