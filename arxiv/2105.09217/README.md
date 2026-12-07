# Approximation Algorithms For The Euclidean Dispersion Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Approximation Algorithms For The Euclidean Dispersion Problems*
(`arXiv:2105.09217v1`) by Pawan K. Mishra and Gautam K. Das. All definitions, algorithms, lemmas,
corollaries, and main theorems are formalized and verified unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximation Algorithms For The Euclidean Dispersion Problems*
- **Author(s)**: Pawan K. Mishra, Gautam K. Das
- **Copyright**: Copyright © 2021 Pawan K. Mishra, Gautam K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09217v1 (`arXiv:2105.09217v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

The formalization models Euclidean points using Mathlib's `EuclideanSpace ℝ (Fin 2)` for `ℝ²` and
`ℝ` for points on a line, and instruments all algorithms in `Cslib.Algorithms.Lean.TimeM ℕ`
(unit-cost real-RAM distance/comparison operation counting). In Sections 3 and 4.1, a partitioned
bipartite double-counting argument (`exists_mem_sdiff_card_filter_lt_two`) directly produces an
optimal point `pⱼ ∈ S* \ Sᵢ` disjoint from the current partial solution `Sᵢ`, and Lemmas 4.6 and
4.16 are proved without requiring an unused cost hypothesis on `S` or `M`.

All declarations live inside `namespace Papers.arxiv_2105_09217` across seven modules re-exported
by `Papers/arxiv_2105_09217.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2105_09217/Defs.lean` | `pointCost`, `dispersionCost`, `optDispersionCost`, `IsOptimalDispersion`, `IsTwoSolutionPoint`, `IsOneSolutionPoint`, `closedDiskPoints`, `openDiskPoints`, `chooseFinsets`, Euclidean disk-packing bounds, and bipartite double-counting lemmas |
| `Papers/arxiv_2105_09217/GreedyAlgo.lean` | Section 3: Algorithm 1 (`greedyDispersionAlgorithm`), Theorem 3.1 (`(2√3 + ε)`-factor approximation in `O(n⁴)` operations), Lemma 3.2, and Lemma 3.3 |
| `Papers/arxiv_2105_09217/Framework.lean` | Section 4: Common framework Algorithm 2 (`dispersionAlgorithm`, `dispersionFactor`), inner-loop invariant theorem, and general soundness/time bounds |
| `Papers/arxiv_2105_09217/TwoDispPlane.lean` | Section 4.1: Lemma 4.1 (triangle-emptiness lemma), Lemmas 4.2–4.3, Corollaries 4.4–4.5 (with counterexample and sharp repair for Corollary 4.4), Lemma 4.6, Theorem 4.7 (`2√3`-factor approximation for `2`-dispersion in `ℝ²`), and planar `2`-dispersion non-vacuity witness |
| `Papers/arxiv_2105_09217/TwoDispLine.lean` | Section 4.2: Lemma 4.8, exact 1D order characterization, exchange invariant `LineInv`, Lemma 4.9, and Theorem 4.11 for `dispersionAlgorithm` |
| `Papers/arxiv_2105_09217/TwoDispLineFast.lean` | Section 4.2: Amortized `O(n⁴)` two-pointer realization (`lineDispersionAlgorithm`) of Algorithm 2 on a sorted line, Lemma 4.10, Theorem 4.11 (`theorem_lineDispersionAlgorithm_optimal`), line-10 clarification witness, and line non-vacuity witness |
| `Papers/arxiv_2105_09217/OneDispPlane.lean` | Section 4.3: Lemmas 4.12–4.13, Corollaries 4.14–4.15 (with counterexample and sharp repair for Corollary 4.14), Lemma 4.16, Theorem 4.17 (`2`-factor approximation for `1`-dispersion in `ℝ²`), and planar `1`-dispersion non-vacuity witness |

## Correspondence to the Source Paper (`arXiv:2105.09217v1`)

| Source item | Lean declaration (`Papers.arxiv_2105_09217.*`) |
| :--- | :--- |
| Algorithm 1 (Section 3) | `greedyDispersionAlgorithm` |
| Theorem 3.1 | `theorem_greedyDispersionAlgorithm_approx` |
| Lemma 3.2 | `lemma_closedDisk_inter_opt_card_le_two` |
| Lemma 3.3 | `lemma_exists_opt_disk_inter_card_lt_two` (+ `exists_opt_sdiff_disk_inter_card_lt_two`) |
| Algorithm 2 (Section 4) | `dispersionAlgorithm` (+ `lineDispersionAlgorithm`) |
| Lemma 4.1 (Section 4.1) | `lemma_triangle_disjoint_of_isTwoSolutionPoint` |
| Lemma 4.2 | `lemma_openDisk_inter_opt_card_le_two` |
| Lemma 4.3 | `lemma_no_point_in_three_openDisks` |
| Corollary 4.4 | `cor1_repaired` + `cor1_literal_counterexample` |
| Corollary 4.5 | `cor2_openDisks_containing_card_le_two` |
| Lemma 4.6 | `lemma_exists_opt_openDisk_inter_card_le_one` (+ `exists_opt_sdiff_openDisk_inter_card_le_one`) |
| Theorem 4.7 | `theorem_dispersionAlgorithm_two_plane_approx` |
| Lemma 4.8 | `lemma_line_solutionPoint_consecutive` |
| Lemma 4.9 | `lemma_line_innerLoop_maintains_cost` |
| Lemma 4.10 | `lemma_lineDispersionAlgorithm_time` |
| Theorem 4.11 | `theorem_dispersionAlgorithm_two_line_optimal`, `theorem_lineDispersionAlgorithm_optimal` |
| Lemma 4.12 | `lemma_oneDisp_openDisk_inter_opt_card_le_one` |
| Lemma 4.13 | `lemma_oneDisp_no_point_in_two_openDisks` |
| Corollary 4.14 | `cor11_repaired` + `cor11_literal_counterexample` |
| Corollary 4.15 | `cor12_oneDisp_openDisks_containing_card_le_one` |
| Lemma 4.16 | `lemma_oneDisp_exists_opt_openDisk_disjoint` |
| Theorem 4.17 | `theorem_dispersionAlgorithm_one_plane_approx` |

## Formalization Notes

1. **Boundary condition in Corollary 4.4 (Section 4.1, `arXiv:2105.09217v1`)**:
   The statement as written claims that for any `p ∈ P`, if `D' ⊆ D*` is the subset of closed disks
   of radius `ρ = cost₂(S*) / (2√3)` containing `p`, then `|D'| ≤ 3` and `p` lies on the boundary
   of each disk in `D'`. The boundary conclusion requires the sharp cardinality condition
   `|D'| = 3`: whenever `1 ≤ |D'| ≤ 2`, `p` may lie strictly inside a disk of `D'`.
   `Papers.arxiv_2105_09217.cor1_literal_counterexample` gives a concrete `4`-point planar
   configuration (`k = 3`) with a point `p ∈ P \ S*` strictly inside an optimal disk, and
   `Papers.arxiv_2105_09217.cor1_repaired` proves the sharp statement (`|D'| ≤ 3`, and if
   `|D'| = 3` then `dist q p = ρ` for every `q ∈ D'`). All downstream results in Section 4.1 hold
   unchanged using `cor1_repaired` (and `cor2_openDisks_containing_card_le_two`).

2. **Boundary condition in Corollary 4.14 (Section 4.3, `arXiv:2105.09217v1`)**:
   Analogously for `1`-dispersion (`ρ = cost₁(S*) / 2`), the boundary conclusion requires
   `|D'| = 2`. `Papers.arxiv_2105_09217.cor11_literal_counterexample` exhibits a concrete
   `3`-point planar configuration (`k = 2`) with a point `s ∈ P \ S*` strictly inside an optimal
   disk, and `Papers.arxiv_2105_09217.cor11_repaired` proves the sharp statement (`|D'| ≤ 2`, and
   if `|D'| = 2` then `dist q s = ρ` for both `q ∈ D'`). All downstream results in Section 4.3 hold
   unchanged.

3. **Feasible-set minimization in Algorithm 2, Line 10 (Section 4, `arXiv:2105.09217v1`)**:
   Line 10 writes `cost_γ(Sᵢ ∪ {p}) ≥ ρ` and `cost_γ(p, Sᵢ) = min_{q ∈ P \ Sᵢ} cost_γ(q, Sᵢ)`.
   Taking the minimum unconstrainedly over all `q ∈ P \ Sᵢ` fails whenever an infeasible point is
   closer to `Sᵢ` than all feasible candidates, as verified on the `5`-point line instance
   `P = [0, 1, 10, 20, 30]` (`k = 4`, `S₃ = {0, 10, 20}`) by
   `Papers.arxiv_2105_09217.algorithm2_line10_unconstrained_fails`. Consistent with the proofs
   throughout Sections 4.1–4.3, `dispersionInnerStepM` and `lineDispersionAlgorithm` minimize
   `pointCost γ q Sᵢ` over the feasible set `{q ∈ P \ Sᵢ | cost_γ(Sᵢ ∪ {q}) ≥ ρ}`.
