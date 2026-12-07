# Sleeping Model: Local and Dynamic Algorithms (`arXiv:2112.05344`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tzalik Maimon, *"Sleeping Model: Local and Dynamic Algorithms"*
(`arXiv:2112.05344`, OPODIS'21). All definitions, algorithms, upper bounds, counterexamples,
impossibility lower bounds, and sharp repairs across Sections 2–6 are formalized unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2112_05344`.

Several literal statements in Sections 4, 5, and 6 require strengthening or qualification (for
example, Lemma 5.1 fails for general O-LOCAL problems such as MIS, and the literal `O(log* β)`
bound in Theorem 5.2 / Table 2 is impossible by Linial's `Ω(log* n)` cycle coloring lower bound).
In every such case, this formalization proves both a public counterexample / lower-bound theorem
refuting the literal formulation and a sharp repaired theorem establishing the corrected result
(see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Sleeping Model: Local and Dynamic Algorithms*
- **Author(s)**: Tzalik Maimon
- **Copyright**: \Copyright{T. Maimon}
- **Source**: https://arxiv.org/abs/2112.05344 (`arXiv:2112.05344v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2112_05344` | Public umbrella re-exporting all submodules |
| `Papers.arxiv_2112_05344.Defs` | `SleepingProtocol`, `awakeComplexity`, `AcyclicOrientation`, `OLocalProblem`, `HereditaryOLocalProblem`, MIS, `(Δ + 1)`-coloring, `neighborhoodIndependence` (§2) |
| `Papers.arxiv_2112_05344.AlgorithmA` | Binary-tree in-order sleeping protocol `algorithmA` and Performance Property of Algorithm `A` (§3) |
| `Papers.arxiv_2112_05344.PolynomialColoring` | Self-contained polynomial defective coloring (`O(p²)` colors, `O(Δ / p)` defect) and Linial `O(Δ²)`-coloring in `O(log* C)` rounds |
| `Papers.arxiv_2112_05344.TradeOffs` | Sleeping KW reduction, polynomial-clock trade-off, Algorithm 1 (`H_k`), Theorems 3.1, 3.2, 3.3, and Table 1 (§3) |
| `Papers.arxiv_2112_05344.BoundedNeighborhood` | Greedy independent ruling-set orientation, Lemma 4.1, Theorems 4.2 & 4.3, Corollaries 4.4 & 4.5, `min`-typo disproof, clique clock lower bound, and `K + 3` tightness (§4) |
| `Papers.arxiv_2112_05344.DynamicOLocal` | MIS counterexample to literal Lemma 5.1, hereditary Lemma 5.1 repair, universal `Ω(log* n)` disproof of literal Theorem 5.2 / Table 2, and sharp `log* C` repairs (§5) |
| `Papers.arxiv_2112_05344.DLTPrimitives` | `DLTForest`, `DistributedLayeredTree`, `DynamicDLTTrace`, Lemma 6.1 (`O(t Δ)` and `2 b² + 1` bounds), and `≤ 2`-awake broadcast, convergecast, and gather (§6) |
| `Papers.arxiv_2112_05344.DLTSuperRound` | Contracted-graph super-round (`≤ 5` awake, `2 L + 2` clock), Cole–Vishkin 6-coloring, 6-stage star decomposition, and pure sub-DLT path reversal (§6) |
| `Papers.arxiv_2112_05344.DLTMerging` | Two-pass distributed re-rooting and one complete DLT merging phase halving `F.numTrees` (§6) |
| `Papers.arxiv_2112_05344.DynamicDLT` | Multi-phase DLT merging, global gather-solve-broadcast, Theorem 6.2 (unconditional and compressed-tag), end-to-end Lemma 6.1 + Theorem 6.2, and L301 contracted-coloring lower bound (§6) |

## Upstream Dependencies Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Connected`, `SimpleGraph.degree`, `SimpleGraph.induce`, `ZMod`, `Finset`, `Multiset`, `Nat.clog`, `Real.rpow`.
- **CSLib / cslib-frontier**:
  - `Cslib.Distributed.LocalGraph.BroadcastProtocol` (`CslibFrontier.Computability.Distributed.LocalGraph.Basic`, embedded via `SleepingProtocol.ofBroadcast`)
  - `Nat.logStar`, `Nat.twoTower`, `Nat.iterLog`, and `Nat.logStar_twoTower` (`CslibFrontier.Foundations.Data.Nat.{LogStar,IterLog}`)
  - `Cslib.IsShiftColoring` and `Cslib.IsShiftColoring.logStar_le` (`CslibFrontier.Foundations.Combinatorics.ShiftColoring`)
  - `Cslib.Distributed.OrientedCycle.{cvColor, cvColor_ne, cvColor_lt, cvBound, iterate_cvBound_logStar_le}` (`CslibFrontier.Computability.Distributed.OrientedCycle.ColeVishkin`)

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2112_05344.*`) | Status |
| :--- | :--- | :--- |
| §2 Sleeping model, awake complexity (`L142`) | `SleepingProtocol`, `SleepingProtocol.awakeRounds`, `SleepingProtocol.awakeComplexity` | Formalized |
| §2 O-LOCAL class, MIS, `(Δ+1)`-coloring (`L140`) | `AcyclicOrientation`, `OLocalProblem`, `HereditaryOLocalProblem`, `misOLocalProblem`, `deltaPlusOneColoringOLocalProblem` | Formalized |
| §2 Neighborhood independence (`L144`) | `vertexNeighborhoodIndependence`, `neighborhoodIndependence` | Formalized |
| §3 Performance Property of Algorithm `A` (`L154`) | `algorithmA`, `algorithmA_performance` | Formalized |
| §3 Theorem 3.1 (`thm:KWsub`, `L163–165`) & Table 1 row 2 | `kwSubColoring`, `tradeoff_kw_sub` | Formalized |
| §3 Theorem 3.2 (`thm:KWdebts`, `L172–174`) & Table 1 row 3 | `kwPolyColoring`, `tradeoff_poly_clock` | Formalized |
| §3 Algorithm 1 (`alg:ak`, `L182–198`), Theorem 3.3 (`thm: BEvar`, `L201–203`) & Table 1 row 1 | `algHRec`, `algHColoring`, `tradeoff_linear_clock` | Formalized |
| §4 Greedy orientation construction (`L221`) | `greedyMaxParents`, `min_ruling_set_fails_K3` | Repaired (`max` vs `min` typo; see notes) |
| §4 Lemma 4.1 (`L225–227`) | `exists_phiPath_of_lt` | Formalized |
| §4 Theorem 4.2 (`thm:givenOrient`, `L238–240`) | `bni_given_orientation_exec`, `bni_given_orientation_full`, `bniFullProtocol_awake_tight_K3` | Formalized (exact `K + 1` exec / `K + 3` total; see notes) |
| §4 Theorem 4.3 (`thm:main`, `L244–246`) | `bni_main` | Formalized (`K + 3` awake; see notes) |
| §4 Corollary 4.4 (`L248–250`) | `bni_const_awake_corollary` | Formalized |
| §4 Remark & Corollary 4.5 (`L255–260`) | `proper_coloring_clock_lower_bound`, `bni_linial_tradeoff`, `bni_bounded_degree_logStar_corollary` | Repaired (`O(Δ² + log* n)` clock; `O(log* n)` when `Δ = O(1)`; see notes) |
| §5 Lemma 5.1 (`lem:partialS`, `L270–276`) | `lemma5_1_mis_counterexample`, `lemma5_1_hereditary_repair` | Literal refuted on MIS; repaired for `HereditaryOLocalProblem` |
| §5 Theorem 5.2 (`L281–283`) & Table 2 (`tab:dynLocal`, `L106–121`, `L286`) | `thm5_2_logStar_beta_false`, `thm5_2_repaired`, `table2_linear_clock_repaired`, `table2_kw_sub_repaired`, `table2_poly_clock_repaired` | Literal `O(log* β)` refuted; repaired to `log* C` for `HereditaryOLocalProblem` |
| §6 Lemma 6.1 (`L293–298`) | `DLTForest`, `DistributedLayeredTree`, `DynamicDLTTrace`, `lemma6_1_dlt_partition_bound` | Formalized (`1 + t · max 1 Δ`, `≤ n`, `≤ 2 b² + 1`) |
| §6 Contracted-graph merging phases (`L301`) | `dltSuperRound_spec`, `dltMergePhaseProtocol_spec`, `dltMultiMergeProtocol_spec`, `dlt_contracted_coloring_lower_bound` | Formalized + `Ω(log* n)` lower bound without tag compression |
| §6 Theorem 6.2 (`L303–305`) & Remark (`L307`) | `thm6_2_dynamic_dlt_unconditional`, `thm6_2_dynamic_dlt_compressed_ids`, `dynamic_dlt_end_to_end` | Formalized (`O((log b + 1)(log* C + 1))` unconditional; `O((log b + 1)(log* b + 1))` with compressed tags) |

## Formalization Notes

The following discrepancies between literal statements in `arXiv:2112.05344` (`main.tex`) and provable mathematical facts were identified during formalization; each is accompanied by a compiling public counterexample or lower bound and a sharp repaired theorem under standard Lean axioms.

1. **Section 4 greedy ruling-set selection (`main.tex:221`, `arXiv:2112.05344`)**: The prose states that each vertex `v` selects parents whose labels are *"the greatest among the potential parents of v"*, but the parenthetical formula writes `ID(u) = min(ID(w) | w ∈ N*(v))`. Using `min` breaks the descending-label propagation invariant in Lemma 4.1 (`main.tex:225–234`): `Papers.arxiv_2112_05344.min_ruling_set_fails_K3` exhibits a `3`-clique (`K₃`) with orientation `0 < 1 < 2` where choosing minimum-label independent parents leaves vertex `2` with only parent `0`, preventing propagation of `s(1)` to `2`. Selecting maximum-label independent parents (`greedyMaxParents`) restores Lemma 4.1 (`Papers.arxiv_2112_05344.exists_phiPath_of_lt`) and all downstream Section 4 results.

2. **Section 4 exact awake count (`K + 1` vs `K + 3`) (`main.tex:221, 238–246`, `arXiv:2112.05344`)**: Theorem 4.2 (`thm:givenOrient`) and Theorem 4.3 (`thm:main`) state `K + 1` awake rounds. During the execution phase (`bniExecProtocol`), each vertex wakes once for each of its `≤ K` parents in `φ` plus once in its own round, giving at most `K + 1` awake rounds (`Papers.arxiv_2112_05344.bni_given_orientation_exec`). However, the 1-hop neighborhood collection at `main.tex:221` requires two setup rounds (one round to broadcast orientation labels/IDs and one round to exchange neighbor sets so each vertex knows induced 1-hop edges to compute `greedyMaxParents`), yielding `K + 3` total awake rounds (`Papers.arxiv_2112_05344.bni_given_orientation_full` and `Papers.arxiv_2112_05344.bni_main`). On `K₃` (`K = 1`), `Papers.arxiv_2112_05344.bniFullProtocol_awake_tight_K3` proves `bniFullProtocol` incurs exactly `4 = K + 3` awake rounds. Both bounds remain `O(K)` (`Papers.arxiv_2112_05344.bni_const_awake_corollary`).

3. **Section 4 Corollary 4.5 clock-round bound (`main.tex:258–260`, `arXiv:2112.05344`)**: Corollary 4.5 claims `O(log* n)` awake time and `O(log* n)` clock rounds in graphs with bounded neighborhood independence, following the Remark (`main.tex:256`) suggesting Linial's `O(Δ²)`-coloring as the orientation. With an `O(Δ²)`-coloring, the execution schedule runs in `O(Δ²)` clock rounds rather than `O(log* n)`. Moreover, `Papers.arxiv_2112_05344.proper_coloring_clock_lower_bound` proves that on `K_n` (`n ≥ 2`), `neighborhoodIndependence (⊤ : SimpleGraph (Fin n)) = 1`, yet every proper `L`-coloring satisfies `L ≥ n > C * (Nat.logStar n + 1)` for arbitrarily large `n`, so any orientation-length schedule spending `≥ L` clock rounds cannot run in `O(log* n)` clock rounds when `Δ` is unbounded. The sharp repair `Papers.arxiv_2112_05344.bni_linial_tradeoff` achieves `O(K + log* C)` awake rounds and `O(Δ² + log* C)` clock rounds, and `Papers.arxiv_2112_05344.bni_bounded_degree_logStar_corollary` recovers `O(log* C)` awake and `O(log* C)` clock rounds when `Δ = O(1)` (bounded degree).

4. **Section 5 Lemma 5.1 (`lem:partialS`) fails for non-hereditary O-LOCAL problems such as MIS (`main.tex:270–276`, `arXiv:2112.05344`)**: Keeping the pre-update solution fixed on `V \ S` and re-solving only inside the affected vertex set `S` is invalid for general O-LOCAL problems, even under a single edge addition. `Papers.arxiv_2112_05344.lemma5_1_mis_counterexample` constructs a 3-vertex graph `G_old` with single edge `{0, 1}` and valid MIS `f_old = {1, 2}`; adding edge `{1, 2}` produces `G_new` (`0 — 1 — 2`) with affected set `S = {1, 2}`. Fixing `f 0 = f_old 0 = false` on `V \ S` and re-evaluating `misOLocalProblem` on `S` along the acyclic orientation `2 → 1` yields `f = {2}`, which is not a Maximal Independent Set of `G_new` (vertex `0` can be added to `{2}`). The sharp repair `Papers.arxiv_2112_05344.lemma5_1_hereditary_repair` proves Lemma 5.1 for every `HereditaryOLocalProblem` (problems whose validity is preserved whenever vertices outside `S` retain their decisions and vertices in `S` decide from all neighbors in `V \ S` and earlier parents in `S`, which includes `(Δ + 1)`-coloring via `deltaPlusOneColoringOLocalProblem`).

5. **Section 5 Theorem 5.2 and Table 2 (`tab:dynLocal`) `O(log* β)` bound (`main.tex:106–121, 281–286`, `arXiv:2112.05344`)**: Theorem 5.2 and Table 2 replace `log* n` by `log* β` where `β = min(n, t)`, claiming that recoloring the `|S| = O(t)` affected vertices takes `O(log* t)` rounds. However, vertices in `S` carry original identifiers from `{0, …, n - 1}` rather than `{0, …, O(t)}`. `Papers.arxiv_2112_05344.thm5_2_logStar_beta_false` proves unconditionally (using `Cslib.IsShiftColoring.logStar_le` on embedded `t`-cycles in `Fin N`, starting from `G_old = ⊥` with arbitrary precomputed vertex state `prep : Fin N → S₀` and `Δ = 2`) that for every constant `K`, there exist `3 ≤ t ≤ N` such that no deterministic sleeping protocol maintains a proper `3`-coloring after `t` edge additions in `K * (Nat.logStar (min N t) + 4)` clock rounds. The sharp repairs `Papers.arxiv_2112_05344.thm5_2_repaired`, `Papers.arxiv_2112_05344.table2_linear_clock_repaired`, `Papers.arxiv_2112_05344.table2_kw_sub_repaired`, and `Papers.arxiv_2112_05344.table2_poly_clock_repaired` prove all four dynamic bounds for every `HereditaryOLocalProblem` with `log* C` (`log* n` for `n`-vertex IDs) and `1` awake round outside `S`.

6. **Section 6 per-phase contracted coloring (`O(log* b)` vs `O(log* n)`) (`main.tex:301–307`, `arXiv:2112.05344`)**: `main.tex:301` asserts that each of the `O(log b)` DLT merging phases colors the `≤ O(t Δ)` contracted sub-DLTs in `O(log* t + log* Δ)` awake time. As in Section 5, when the sub-DLTs retain uncompressed `n`-vertex root UIDs from `{0, …, n - 1}`, `Papers.arxiv_2112_05344.dlt_contracted_coloring_lower_bound` proves via `Cslib.IsShiftColoring.logStar_le` that coloring an embedded `b`-cycle of sub-DLTs with any fixed palette `q ≥ 1` (in particular `q = 6` in Cole–Vishkin) cannot be done in `O(log* b)` contracted rounds. We prove both sharp formulations of Theorem 6.2:
   - `Papers.arxiv_2112_05344.thm6_2_dynamic_dlt_unconditional` (and end-to-end `Papers.arxiv_2112_05344.dynamic_dlt_end_to_end`): for arbitrary injective vertex UIDs `< C`, solves any decidable graph problem in `O((log b + 1) * (log* C + 1))` awake rounds and `O(n * (log b + 1) * (log* C + 1))` clock rounds (aligning with [BM21] `O(log n * log* n)` when `C = n` and `b = Ω(n)`, matching `main.tex:307`);
   - `Papers.arxiv_2112_05344.thm6_2_dynamic_dlt_compressed_ids`: when the `≤ 2 b² + 1` post-change sub-DLTs carry compressed distinct root tags in `{0, …, 2 b² + 1}`, solves any decidable graph problem in explicit `O((log b + 1) * (log* b + 1))` awake rounds and `O(n * (log b + 1) * (log* b + 1))` clock rounds (`main.tex:303–305`).
