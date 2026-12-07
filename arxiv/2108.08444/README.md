# A `1 + O(1/N)` Approximation Algorithm for `TTP(2)` (`arXiv:2108.08444`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shinji Imahori's paper *"A `1 + O(1/N)` approximation algorithm for `TTP(2)`"* (`arXiv:2108.08444`), proving a `1 + 24 / n` approximation guarantee for the Traveling Tournament Problem with maximum consecutive home/away streak length 2 (`TTP(2)`) whenever `n = 4m + 2 ≥ 30` (together with finite-enumeration optimality for constant `n < 30`).

## Source & Attribution

- **Title**: *A 1+O(1/N) approximation algorithm for TTP(2)*
- **Author(s)**: Shinji Imahori
- **Copyright**: Copyright © 2021 Shinji Imahori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08444 (`arXiv:2108.08444v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

The formalization reuses canonical upstream definitions rather than re-declaring them:

- `TauCeti.PerfectMatching` (`TauCeti.Combinatorics.Enumerative.PerfectMatching`) for minimum-weight perfect matchings `M` and permutation conjugation `TauCeti.PerfectMatching.congr`.
- `SimpleGraph.IsMST` and `SimpleGraph.edgeWeightSum` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`) for minimum spanning trees `T` in the MST lower bound and the Case-1 tour counterexample.
- `Cslib.Algorithms.Lean.Euler.eulerCircuit` (`CslibFrontier.Algorithms.Lean.Euler.Circuit`) for the Euler-circuit shortcutting proof in the Star+Matching tour construction.

## Module & Theorem Map

| Source location (`main.tex`) | Mathematical statement | Lean declaration |
| :--- | :--- | :--- |
| §1–§2 (`lines 75-115`) | Double round-robin & `TTP(2)` schedules, venue sequence, `teamDist`, `totalDist` | `DRRSchedule`, `TTP2Schedule`, `teamDist`, `totalDist` (`Defs.lean`) |
| §4 (`lines 670-672`) | Existence of an optimal `TTP(2)` schedule via finite enumeration (`n < 30`) | `exists_optimal_ttp2Schedule` (`Defs.lean`), `ttp2Schedule_four_witness` (`Schedule.lean`) |
| §4 (`lines 559-561`) | Block-return + single-slot round-trip upper bound | `teamDist_le_blocks_add_singles` (`Defs.lean`) |
| §2, eq. (1) (`lines 165-174`) | Independent lower bound `Δ + n · d(M) ≤ totalDist d S` | `starWeight_add_matchingWeight_le_teamDist`, `independent_lower_bound` (`LowerBounds.lean`) |
| §2, eq. (2) (`lines 181-187`) | MST + matching lower bound `n · (d(T) + d(M)) ≤ totalDist d S` | `mstWeight_le_starWeight`, `mst_matching_lower_bound` (`LowerBounds.lean`) |
| §2–§3 (`lines 188-190, 213-215`) | Counterexample to claimed `length(C) ≤ d(T) + d(M)` & sharp Star+Matching tour repair `length(C) ≤ Δ / n + d(M)` | `no_hamiltonianCycle_le_mst_add_matching`, `exists_hamiltonianCycle_le_avg_star_add_matching` (`LowerBounds.lean`) |
| §3 (`lines 216-236`) | Good team numbering aligning `M` with consecutive pairs `(2k, 2k+1)` and establishing properties (a), (b), (c) | `exists_good_numbering`, `sum_pairTargetDist_le_sum_gray_starWeight`, `strict_ineq_line235_witness` (`Numbering.lean`) |
| §3–§4 (`lines 257-400`) | Phase 1 modified circle-method block schedule (`edge1`–`edge4`) and invariants | `phase1Game`, `phase1_slot_props`, `phase1HAP_compat`, `phase1_opp_ne_across_blocks` (`SchedulePhase1.lean`) |
| §3–§4 (`lines 401-480`) | Phase 2 mirrored 14-slot schedules for `T₁` and `T₂` (Fig. `second2`) | `second2Table`, `phase2T1Half`, `phase2Game`, `second2_props`, `phase2T1Half_props` (`SchedulePhase2.lean`) |
| §3–§4 (`lines 237-549`) | Complete verified `TTP2Schedule (4 * m + 2)` for every `m ≥ 4` and shift `r` | `imahoriSchedule`, `imahoriSchedule_phase1`, `imahoriSchedule_phase2` (`Schedule.lean`) |
| §4, eqs. (3)–(4) (``–``, `lines 563-626`) | Phase 1 matching bound `(n - 8) · d(M)` and shift-averaging bound `2 · ∑ r, lastBlockSurplus r ≤ Δ` | `phase1_block_surplus_le`, `sum_lastBlockSurplus_le_half_totalStarWeight` (`Phase1Cost.lean`) |
| §4, eqs. (5)–(8) (``–``, `lines 628-677`) | Phase 2 `T₁` & `T₂` bounds, combined shift bound, and `Δ/(n-8) + 12Δ/(n(n-6)) ≤ 2Δ/n` for `n ≥ 30` | `exists_shift_totalDist_le`, `eq6_bound` (`Analysis.lean`) |
| §4 (`lines 678-687`) | Headline `1 + 24 / n` approximation theorem for `TTP(2)` with `n = 4m + 2 ≥ 30` | `ttp2_approx_four_mul_add_two` (`Analysis.lean`) |
| §4 (`lines 670-687`) | Non-degenerate joint non-vacuity witness on `n = 30` (1D Euclidean line metric, strictly positive total cost) | `lineDist30`, `ttp2_approx_witness_thirty` (`Analysis.lean`) |

## Scope & Modeling Notes

- **Distance matrix conventions**: The paper assumes symmetry, nonnegativity, and the triangle inequality (`hnonneg`, `hsymm`, `htri`) with no extra `d i i = 0` requirement; `stepDist d u v := if u = v then 0 else d u v` models staying at home with zero travel.
- **Schedule tables and figures**: The staged `arXiv:2108.08444` source archive contains `main.tex` without the external `.eps` figure files (`whole.eps`, `first1..3.eps`, `edge1..4.eps`, `second1..3.eps`). All four Phase 1 arc tables (`edge1`–`edge4`) and the `T₂` table (`second2`) are given inline in `main.tex`, and the full Phase 1 circle-method layout and Phase 2 `T₁` 3-edge-coloring + 4-matching decomposition (using modular arithmetic on the `n - 8` teams of `T₁`, rather than the typographical `"mod 2n - 8"` in `main.tex:424-428`) are explicitly constructed and formally verified in `SchedulePhase1.lean`, `SchedulePhase2.lean`, and `Schedule.lean`.
- **Coverage**: The concluding paragraph (`main.tex:688-692`) notes combining this paper's `1 + 24 / n` result for `n = 4m + 2 ≥ 30` with the prior `1 + 16 / n` algorithm of Thielen and Westphal (2012) for `n = 4m ≥ 12` and finite enumeration for `n < 30`. This formalization proves all original results of `arXiv:2108.08444` (`n = 4m + 2 ≥ 30` and finite-enumeration existence of optimal solutions) strictly under standard Lean axioms without introducing any external axiom for Thielen–Westphal (2012).

## Formalization Notes

1. **Hamiltonian cycle bound in §2–§3 (`main.tex:188-190, 213-215, 650`, `arXiv:2108.08444`)**:
   The paper states that Christofides' algorithm produces a Hamiltonian cycle `C` of length at most `d(T) + d(M)`, where `T` is a minimum spanning tree and `M` is a minimum-weight perfect matching on all `n` vertices. In Christofides' algorithm, however, the matching is taken over the *odd-degree* vertices of `T`, whose minimum-weight perfect matching can strictly exceed `d(M)`. In fact, for every even `n ≥ 4`, placing `n - 2` teams at coordinate `0` and `2` teams at coordinate `1` yields `d(T) = 1` and `d(M) = 0`, whereas every Hamiltonian cycle crosses between the two clusters at least twice and thus has length at least `2 > d(T) + d(M)` (proved in `Papers.arxiv_2108_08444.no_hamiltonianCycle_le_mst_add_matching` on `twoClusterDist`, `LowerBounds.lean`, strictly under standard Lean axioms).

   The headline `1 + 24 / n` approximation ratio holds unconditionally via a direct replacement: instead of `T ⊎ M`, form the Eulerian multigraph `Star(i₀) ⊎ M` where `i₀` minimizes the star weight `s(i)` (`Star(i₀)` has odd degree at every vertex since `n` is even). Shortcutting an Euler circuit (`Cslib.Algorithms.Lean.Euler.eulerCircuit`) gives a Hamiltonian cycle `C` of length at most `s(i₀) + d(M) ≤ Δ / n + d(M)` (`exists_hamiltonianCycle_le_avg_star_add_matching`, `LowerBounds.lean`). Substituting `16 · (Δ / n + d(M))` in place of `16 · (d(T) + d(M))` into the final Section 4 sum gives `(1 + 24 / n) Δ + (n + 22) d(M) ≤ (1 + 24 / n) (Δ + n · d(M)) ≤ (1 + 24 / n) OPT`, recovering the exact `1 + 24 / n` guarantee (`ttp2_approx_four_mul_add_two`, `Analysis.lean`).

2. **Sum identity in §3 (`main.tex:235`, `arXiv:2108.08444`)**:
   In the averaging step proving property (b), `main.tex:235` writes `∑_{i=1}^{(n-6)/2} (t(2i-1) + t(2i)) = s(n-5) + ⋯ + s(n)`. Because `s(j)` (`j ∈ {n-5, …, n}`) also includes mutual distances among the six gray teams `{n-5, …, n}`, this relation is an inequality `≤` rather than an equality. We formalize the valid inequality (`sum_pairTargetDist_le_sum_gray_starWeight`) together with an explicit `n = 10` counterexample to equality (`strict_ineq_line235_witness`, giving `24 < 54`, `Numbering.lean`, strictly under standard Lean axioms). Property (b) itself (`t(n-7) + t(n-6) ≤ 12 Δ / (n(n-6))`) is unaffected and proved in full.
