# Verified Approximation Algorithms (`arXiv:2104.13851`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes *Verified Approximation Algorithms* by Robin Eßmann, Tobias Nipkow,
Simon Robillard, and Ujkan Sulejmani (`arXiv:2104.13851`) in Lean 4 (`v4.36.0`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s. All six
imperative approximation algorithms, their loop invariants, all 19 intermediate lemmas, both
counterexamples to un-strengthened literature invariants, the runtime-ratio independent-set
variant, the Section 2 multiplication example, and termination (total correctness) proofs are
verified in full.

## Source & Attribution

- **Title**: *Verified Approximation Algorithms*
- **Author(s)**: Robin Eßmann, Tobias Nipkow, Simon Robillard, Ujkan Sulejmani
- **Copyright**: Copyright © 2021 Robin Eßmann, Tobias Nipkow, Simon Robillard, Ujkan Sulejmani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13851 (`arXiv:2104.13851v4`); arXiv:2104.13851
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2104_13851.lean`: Public umbrella re-exporting all submodules.
- `Papers/arxiv_2104_13851/Hoare.lean` (`Papers.arxiv_2104_13851.Hoare`): Section 2
  shallow-embedded `WHILE`-language (`Com`, `BigStep`), partial-correctness Hoare logic
  (`HoareTriple`, soundness rules), termination and total-correctness rules (`Terminates`,
  `TotalTriple`, `terminates_while_nat`), arbitrary element selection (`pickOr`), and the
  introductory multiplication program (`mul_hoare`, `mul_terminates`, `mul_total`).
- `Papers/arxiv_2104_13851/VertexCover.lean` (`Papers.arxiv_2104_13851.VertexCover`):
  Section 3 greedy `k`-approximation algorithm for minimum vertex covers in rank-`k`
  hypergraphs (`IsVertexCover`, `IsMatching`, `ncard_le_of_isMatching_isVertexCover`,
  `InvMatching`, `Invar`, `invar_step`, `vc_hoare`, `vc_terminates`, `vc_total`,
  `weak_invar_not_preserved`, `vc_nonvacuous_witness`).
- `Papers/arxiv_2104_13851/IndependentSet.lean` (`Papers.arxiv_2104_13851.IndependentSet`):
  Section 4 Wei's greedy `Δ`-approximation algorithm for maximum independent sets on graphs
  without isolated vertices (`neighbors`, `maxDegree`, `IsIndepSet`, `InvIv`, `InvPartition`,
  `invPartition_step`, `approx_of_invPartition`, `mis_hoare`, `mis_terminates`, `mis_total`),
  the runtime-ratio variant (`InvRatio`, `invRatio_step`, `misRatio_hoare`,
  `misRatio_terminates`, `misRatio_total`), and `mis_nonvacuous_witness`.
- `Papers/arxiv_2104_13851/LoadBalancing.lean` (`Papers.arxiv_2104_13851.LoadBalancing`):
  Section 5 greedy load balancing (`IsPartialLoadBalancing`, `makespan`, `minArg`,
  `IsSortedDesc`, `add_job`, `job_dist_lower_bound_makespan`, `max_job_lower_bound_makespan`,
  `sorted_job_lower_bound_makespan`, `minArg_eq_zero_of_eq_zero`, `minArg_le_of_eq_zero`,
  `remove_small_job`, `smaller_optimum`, `InvSorted`, `InvUnsorted`, `invSorted_step`,
  `invUnsorted_step`, `lb_sorted_hoare`, `lb_unsorted_hoare`, `lb_terminates`,
  `lb_sorted_total`, `lb_unsorted_total`, `lb_nonvacuous_witness`).
- `Papers/arxiv_2104_13851/CenterSelection.lean` (`Papers.arxiv_2104_13851.CenterSelection`):
  Section 6 greedy `2`-approximation algorithm for metric `k`-center selection (`distance`,
  `radius`, `furthestFrom`, `Invar`, `dist_ins`, `invar_step`, `inv_last_2`,
  `approx_of_invar`, `cs_hoare`, `cs_terminates`, `cs_total`, `cs_nonvacuous_witness`).
- `Papers/arxiv_2104_13851/SetCover.lean` (`Papers.arxiv_2104_13851.SetCover`):
  Section 7 greedy `H(d*)`-approximation algorithm for weighted set cover (`IsSetCover`,
  `coverWeight`, `setCost`, `maxSetCard`, `minArg`, `minArg_mem_Icc`, `minArg_inter_eq_empty`,
  `minArg_cost_le`, `CExists`, `Invar`, `invar_step`, `approx_of_invar`, `sc_hoare`,
  `sc_terminates`, `sc_total`, `sc_nonvacuous_witness`), reusing Mathlib's `harmonic : ℕ → ℚ`.
- `Papers/arxiv_2104_13851/BinPacking.lean` (`Papers.arxiv_2104_13851.BinPacking`):
  Section 8 Berghammer–Reuter `3/2`-approximation algorithm for bin packing (`binWeight`,
  `IsPartitionOn`, `IsBinPacking`, `wrapBin`, `fullPacking`, `BijExists`, `Inv1`, `Inv2`,
  `Inv3`, `inv1_case1`, `inv1_case2`, `inv1_case3`, `weak_inv1_not_preserved`,
  `large_card_le_bins`, `large_bins_card_le_bins`, `sum_weight_le_cap_mul_bins`,
  `p1_card_add_one_le_bins`, `two_mul_p2_card_le_p1_add_one`, `approx_of_inv2`, `bp_hoare`,
  `bp_terminates`, `bp_total`, `bp_nonvacuous_witness`).

## Main Results Correspondence

| Paper section / claim (`main.tex`) | Lean declaration (`Papers.arxiv_2104_13851.*`) |
| :--- | :--- |
| §2 Multiplication triple (`main.tex:178-182`) | `Hoare.mul_hoare`, `Hoare.mul_total` |
| §3 Matching–VC bound (`main.tex:213`) | `VertexCover.ncard_le_of_isMatching_isVertexCover` |
| §3 Lemma (`main.tex:247-250`) | `VertexCover.invar_step` |
| §3 Framed Hoare triple (`main.tex:225-231`) | `VertexCover.vc_hoare`, `VertexCover.vc_total` |
| §3 Weak invariant remark (`main.tex:252-253`) | `VertexCover.weak_invar_not_preserved` |
| §4 Lemma 1 (`main.tex:444-447`) | `IndependentSet.invPartition_step` |
| §4 Lemma 2 (`main.tex:455-457`) | `IndependentSet.approx_of_invPartition` |
| §4 Framed Hoare triple (`main.tex:402-408`) | `IndependentSet.mis_hoare`, `IndependentSet.mis_total` |
| §4 Runtime-ratio variant (`main.tex:476-491`) | `IndependentSet.misRatio_hoare`, `IndependentSet.misRatio_total` |
| §5 `lem:add_job` (`main.tex:781-784`) | `LoadBalancing.add_job` |
| §5 `lem:job_dist_lower_bound_makespan` (`main.tex:789-791`) | `LoadBalancing.job_dist_lower_bound_makespan` |
| §5 `lem:max_job_lower_bound_makespan` (`main.tex:797-799`) | `LoadBalancing.max_job_lower_bound_makespan` |
| §5 `lem:sorted_job_lower_bound_makespan` (`main.tex:804-806`) | `LoadBalancing.sorted_job_lower_bound_makespan` |
| §5 `lem:min_zero` (1–2) (`main.tex:809-818`) | `LoadBalancing.minArg_eq_zero_of_eq_zero`, `LoadBalancing.minArg_le_of_eq_zero` |
| §5 `lem:remove_small_job` (`main.tex:835-841`) | `LoadBalancing.remove_small_job` |
| §5 `lem:smaller_optimum` (`main.tex:843-846`) | `LoadBalancing.smaller_optimum` |
| §5 Sorted Hoare triple (`main.tex:757-767`) | `LoadBalancing.lb_sorted_hoare`, `LoadBalancing.lb_sorted_total` |
| §5 Unsorted Hoare triple (`main.tex:876-883`) | `LoadBalancing.lb_unsorted_hoare`, `LoadBalancing.lb_unsorted_total` |
| §6 `lem:dist_ins` (`main.tex:1144-1151`) | `CenterSelection.dist_ins` |
| §6 Invariant step (`main.tex:1162-1176`) | `CenterSelection.invar_step` |
| §6 `lem:inv_last_2` (`main.tex:1180-1186`) | `CenterSelection.inv_last_2` |
| §6 Postcondition step (`main.tex:1203-1214`) | `CenterSelection.approx_of_invar` |
| §6 Framed Hoare triple (`main.tex:1110-1117`) | `CenterSelection.cs_hoare`, `CenterSelection.cs_total` |
| §7 `lem:min_arg` (1–3) (`main.tex:1434-1444`) | `SetCover.minArg_mem_Icc`, `SetCover.minArg_inter_eq_empty`, `SetCover.minArg_cost_le` |
| §7 Invariant step (`main.tex:1484-1504`) | `SetCover.invar_step` |
| §7 Lemma (`main.tex:1507-1509`) | `SetCover.approx_of_invar` |
| §7 Framed Hoare triple (`main.tex:1411-1420`) | `SetCover.sc_hoare`, `SetCover.sc_total` |
| §8 `inv₁` Cases 1–3 (`main.tex:1718-1783`) | `BinPacking.inv1_case1`, `BinPacking.inv1_case2`, `BinPacking.inv1_case3` |
| §8 Weak `inv₁` remark (`main.tex:1739-1744`) | `BinPacking.weak_inv1_not_preserved` |
| §8 `lem:L_lower_bound_card` (`main.tex:1786-1791`) | `BinPacking.large_card_le_bins` |
| §8 `lem:L_bins_lower_bound_card` (`main.tex:1800-1806`) | `BinPacking.large_bins_card_le_bins` |
| §8 `lem:sum_lower_bound_card` (`main.tex:1809-1813`) | `BinPacking.sum_weight_le_cap_mul_bins` |
| §8 `lem:P1_lower_bound_card` (`main.tex:1821-1827`) | `BinPacking.p1_card_add_one_le_bins` |
| §8 `P₂` cardinality bound (`main.tex:1848-1850`) | `BinPacking.two_mul_p2_card_le_p1_add_one` |
| §8 Main lower bound (`main.tex:1853-1856`) | `BinPacking.approx_of_inv2` |
| §8 Framed Hoare triple (`main.tex:1700-1715`) | `BinPacking.bp_hoare`, `BinPacking.bp_total` |

## Formalization Notes

- **Representation of `some`, `card`, and `Max₀`:** Isabelle/HOL's `card` returns `0` on
  infinite sets and `Max₀` returns `0` on `∅`, which match Mathlib's `Set.ncard` and `sSup` on
  `ℕ` verbatim. In place of HOL's globally nonempty types for `some`, `Hoare.pickOr` takes a
  fallback argument so that every definition and theorem remains universe-polymorphic without
  adding extra `[Nonempty α]` assumptions.
- **Total correctness:** The paper proves partial-correctness Hoare triples `{P} c {Q}`. To
  complement partial correctness and rule out vacuous non-termination, every program also ships
  a termination theorem (`*_terminates`) and total-correctness theorem (`*_total`) via
  `Hoare.terminates_while_nat`, together with concrete non-degenerate intended-domain witnesses
  (`*_nonvacuous_witness`).
- **Minor display details in `main.tex`:** In the framed Center Selection box
  (`main.tex:1112`), the initialization omits set braces around `SOME s. s ∈ S`, whereas the
  accompanying proof text (`main.tex:1141`) writes `C = {SOME s. s ∈ S}`; the formalization
  uses the singleton set `{pickOr hS.choose S}` matching `main.tex:1141`. In `CenterSelection.dist_ins`
  and `CenterSelection.inv_last_2`, the redundant hypotheses `C ≠ ∅` and `C.Finite` are dropped
  because they are implied by the remaining assumptions, yielding strictly more general statements.
- **Bin Packing hypotheses:** In `BinPacking.bp_hoare` and `BinPacking.bp_total`, the disjointness
  assumption `S ∩ L = ∅` from `main.tex:1682` is actually implied automatically by `∀ u ∈ S, w u ≤ c / 2`
  and `∀ u ∈ L, c / 2 < w u`, so omitting it as a separate binder generalizes the theorem without
  weakening the specification.
