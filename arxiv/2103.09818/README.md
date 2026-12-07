# Faster Quantum Concentration via Grover's Search (`arXiv:2103.09818`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> Cem M. Unsal and A. Yavuz Oruc,
> *Faster Quantum Concentration via Grover's Search*, `arXiv:2103.09818` (2021).

## Source & Attribution

- **Title**: *Faster Quantum Concentration via Grover's Search*
- **Author(s)**: Cem M. Unsal, A. Yavuz Oruc
- **Copyright**: Copyright © 2021 Cem M. Unsal, A. Yavuz Oruc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09818 (`arXiv:2103.09818v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2103_09818` and are re-exported by
[`Papers/arxiv_2103_09818.lean`](Papers/arxiv_2103_09818/):

| Module | Contents |
|---|---|
| [`Defs.lean`](Papers/arxiv_2103_09818/Defs.lean) | Bipartite `Crossbar` concentrators (`IsConcentrator`, `IsFullConcentrator`, `IsBoundedConcentrator`), bridge to Mathlib `SimpleGraph.IsBipartiteWith` and `SimpleGraph.Subgraph.IsMatching`, Oruc–Huang crosspoint lower bounds, and the three fat-and-slim crossbar constructions (`fullFSCrossbar`, `boundedFSCrossbar`, `regularFSCrossbar`) with exact crosspoint counts, degree formulas, and Figure 1–3 instances. |
| [`ClassicalRouting.lean`](Papers/arxiv_2103_09818/ClassicalRouting.lean) | `O(m)` request completion (`completeRequest`), Algorithm 1 (`classicalFullFSRoute`), Algorithm 2 (`classicalBoundedFSRoute` and `routeBoundedFromActive` with exact amortized `O(c)` nested-loop analysis), capacity extension `c = ⌊m / q⌋` (`boundedFSCrossbar_isConcentrator`, `fig2_isConcentrator_three`), and Remark 1 classical decision-tree lower bounds (`Ω(n)` / `Ω(n - m)`). |
| [`RegularCaseA.lean`](Papers/arxiv_2103_09818/RegularCaseA.lean) | Heavy-section uniqueness (`unique_heavy_section`, `p ≥ 2`) and Case (a) of Algorithm 3 (`routeRegularCaseA`, `routeRegularCaseA_spec`, `≤ 4 * m` steps). |
| [`RegularRouting.lean`](Papers/arxiv_2103_09818/RegularRouting.lean) | Prefix-sum reindexing permutation `reindexPerm`, Case (b) strictly non-diagonal routing (`routeRegularCaseB`, `routeRegularCaseB_spec`), shared `O(m)` backend (`routeRegularFromActiveSet`), Algorithm 3 (`classicalRegularFSRoute`, `≤ 4 * n` steps), and `regularFSCrossbar_isFullConcentrator`. |
| [`QuantumSearch.lean`](Papers/arxiv_2103_09818/QuantumSearch.lean) | Boyer–Brassard–Høyer–Tapp (BBHT) unknown-count quantum search (`bbht_expected_queries_le`, `≤ 136 * √(N / t)`), Childs–Kothari Lemma 4.1 (`sum_inv_sqrt_le`, `bbht_findAll_expected_queries_le`), and Remark 2 Monte Carlo amplified discovery (`quantumFindAll`, `quantumFindAll_spec`, `quantumFindAll_spec_const_err`, `O(√(N M) ln M)`) built directly on `Cslib.Quantum.randomGrover`, `Cslib.Quantum.check`, and `Cslib.Quantum.measure`. |
| [`QuantumRouting.lean`](Papers/arxiv_2103_09818/QuantumRouting.lean) | Algorithms 4, 5, and 6 (`quantumFullFSRoute`, `quantumBoundedFSRoute`, `quantumRegularFSRoute`) with arbitrary-`δ` and constant-error (`δ = 1 / 3`) complexity bounds, asymptotic speedup theorems (`n = Θ(c ln² c)`, `c ln² c = o(n)`, `c = n^μ` for `0 < μ < 1`, `c = √n → O(n^{3/4} ln n)`), parallel `k`-processor comparison, and non-degenerate joint witnesses for Figures 1–3 and the `m = 12, p = 3` Case (a) example. |

## Upstream Library Reuse

- **`Mathlib`**: `SimpleGraph.IsBipartiteWith`, `SimpleGraph.Subgraph.IsMatching`, `PMF`,
  `Filter.atTop`, `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`, `isLittleO_log_rpow_atTop`,
  `Real.log_two_gt_d9`, `Equiv.Perm`.
- **`CslibFrontier` / `Cslib`**:
  - `Cslib.BitString`, `Cslib.BitString.weight` (`weight_le_length`, `weight_update_false`,
    `weight_eq_card_subtype`)
  - `Cslib.DecisionTree` (`eval`, `depth`, `queries`, `card_queries_le_depth`,
    `eval_eq_of_forall_mem_queries`)
  - `Cslib.Quantum.grover`, `Cslib.Quantum.randomGrover`, `Cslib.Quantum.randomGroverInit`,
    `Cslib.Quantum.searchAngle`, `Cslib.Quantum.check`, `Cslib.Quantum.measure`,
    `Cslib.Quantum.measureProb`, `Cslib.Quantum.regProb`, `sum_regProb_run_randomGrover`,
    `le_sum_sin_sq`, `run_randomGrover_ctrl`, `run_check`, `measureProb_run_check`.

## Statement-by-Statement Formalization Map

| Paper Reference (`main.tex`) | Claim / Construction | Lean Declaration (`Papers.arxiv_2103_09818`) | Status |
|---|---|---|---|
| §2 (`main.tex:112–120`) | Bipartite `(n, m, c)`-concentrator & matching definition | `Crossbar`, `Crossbar.toSimpleGraph`, `Crossbar.isBipartiteWith_toSimpleGraph`, `Crossbar.IsValidMatching`, `Crossbar.IsValidMatching.exists_subgraph_isMatching`, `Crossbar.IsConcentrator`, `Crossbar.IsFullConcentrator`, `Crossbar.IsBoundedConcentrator` | Faithful |
| §2 (`main.tex:123–127`, Fig. 1) | Full-capacity F-S crossbar, `(n - m + 1)m` crosspoints, optimality vs. Oruc–Huang lower bound, Fig. 1 (`35` crosspoints) | `fullFSCrossbar`, `fullFSCrossbar_crosspointCount`, `Crossbar.IsFullConcentrator.crosspointCount_ge`, `fig1_fullFSCrossbar_crosspointCount` | Faithful |
| §2 (`main.tex:132–153`, Fig. 2) | Bounded-capacity F-S crossbar, capacity extension `c = ⌊m / q⌋`, crosspoint count & factor-of-2 lower-bound ratio, Fig. 2 capacity `3` and sharpness `¬ IsConcentrator 4` | `boundedFSCrossbar`, `boundedFSCrossbar_crosspointCount`, `Crossbar.IsConcentrator.crosspointCount_ge`, `boundedFSCrossbar_crosspointCount_le_two_mul_lowerBound`, `boundedFSCrossbar_isConcentrator`, `fig2_isConcentrator_three`, `fig2_not_isConcentrator_four` | Faithful |
| §2 (`main.tex:156–170`, Fig. 3) | Regular F-S `(p * m, m)`-crossbar (`p ≥ 3, p ∣ m`), output degree `p*m - m + 1`, input degree `m - m/p` or `m - m/p + 1`, Fig. 3 (`18, 6`) degrees | `regularFSCrossbar`, `regularFSCrossbar_output_degree`, `regularFSCrossbar_input_degree`, `regularFSCrossbar_crosspointCount`, `fig3_regularFSCrossbar_degrees`, `regularFSCrossbar_isFullConcentrator` | Faithful |
| §4.1 (`main.tex:238–272`) | Algorithm 1 (classical full F-S routing), validity & `O(n)` (`= n`) time | `classicalFullFSRoute`, `classicalFullFSRoute_valid`, `classicalFullFSRoute_steps`, `fullFSCrossbar_isFullConcentrator` | Faithful |
| §4.1, §4.3 Remark 1 (`main.tex:274–278, 382–386, 577–580`) | `O(m)` request completion (`k ≤ m` to `m`) & classical `Ω(n)` / `Ω(n - m)` decision-tree lower bounds | `completeRequest`, `activeInputs_subset_completeRequest`, `weight_completeRequest`, `classical_exact_routing_depth_ge`, `classical_completed_routing_depth_ge` | Faithful |
| §4.2 (`main.tex:304–369`) | Algorithm 2 (classical bounded F-S routing), validity & amortized `O(c)` nested loop (`≤ n + c ≤ 2n` / `≤ 3m` steps) | `routeBoundedFromActive`, `routeBoundedFromActive_spec`, `classicalBoundedFSRoute`, `classicalBoundedFSRoute_valid`, `classicalBoundedFSRoute_steps_le` | Faithful |
| §4.3 (`main.tex:388–463, 526–575`) | Heavy-section uniqueness, Case (a) (`O(m)`), prefix-sum reindexing `d`, Case (b) strictly non-diagonal (`O(m)`), Algorithm 3 (`O(n)`) | `unique_heavy_section`, `routeRegularCaseA`, `routeRegularCaseA_spec`, `reindexPerm`, `routeRegularCaseB`, `routeRegularCaseB_spec`, `routeRegularFromLists`, `routeRegularFromActiveSet`, `classicalRegularFSRoute`, `classicalRegularFSRoute_spec`, `classicalRegularFSRoute_steps_le_four_mul` | Faithful |
| §5 (`main.tex:591–603`, Remark 2) | BBHT unknown-count search `O(√(N / t))`, Childs–Kothari `O(√(N k))`, Monte Carlo amplified discovery `O(√(N k) ln k)` | `quantumSearchTrial`, `scaleTrial`, `bbht_expected_queries_le`, `sum_inv_sqrt_le`, `bbht_findAll_expected_queries_le`, `ampGroverSearch_spec`, `quantumFindAll`, `quantumFindAll_spec`, `quantumFindAll_spec_const_err` | Faithful |
| §5.1 (`main.tex:606–661`) | Algorithm 4 (quantum full F-S routing), `O(m + √(k(n - m)) ln m) = O(√(n m) ln m)` | `quantumFullFSRoute`, `quantumFullFSRoute_spec`, `quantumFullFSRoute_spec_const_err` | Faithful |
| §5.2 (`main.tex:663–716`, Remark 3) | Algorithm 5 (quantum bounded F-S routing), `O(√(m c) ln c) = O(√(n c) ln c)` | `quantumBoundedFSRoute`, `quantumBoundedFSRoute_spec`, `quantumBoundedFSRoute_spec_const_err` | Faithful |
| §5.3 (`main.tex:719–769`) | Algorithm 6 (quantum regular F-S routing), `O(√(n m) ln m)` | `quantumRegularFSRoute`, `quantumRegularFSRoute_spec`, `quantumRegularFSRoute_spec_const_err` | Faithful |
| §5.1–5.3, §6 (`main.tex:68–69, 657–660, 672, 776–784`) | Asymptotic speedup criteria (`n = Θ(c ln² c)`, `c ln² c = o(n)`, `c = n^μ` for `0 < μ < 1`, `c = √n → O(n^{3/4} ln n)`), parallel `k`-processor comparison | `quantum_isBigO_of_isBigO`, `quantum_isLittleO_of_isLittleO`, `rpow_mul_log_sq_isLittleO`, `quantum_rpow_isBigO`, `quantum_rpow_isLittleO`, `quantum_sqrt_isBigO`, `quantum_sqrt_isLittleO`, `parallel_speedup_comparison` | Faithful |
| Figures 1–3 & §4.3 example (`main.tex:468`) | Non-degenerate intended-domain joint witnesses across all 3 crossbars and all 6 algorithms | `witness_fullFS_fig1`, `witness_boundedFS_fig2`, `witness_regularFS_fig3_caseB`, `witness_regularFS_caseA_example` | Verified |

## Formalization Notes

All mathematical claims, concentrator capacity theorems, crosspoint bounds, and classical/quantum
asymptotic complexity results in `arXiv:2103.09818` hold unconditionally and are proved as
intended. The following minor notational and pseudocode clarifications from `main.tex` are resolved
cleanly in the Lean formalization:

1. **0-based indexing & pseudocode array offsets**: Lean uses 0-based `Fin n`, `Fin m`, `Fin p`
   indices. In the pseudocode of Algorithms 1 and 4 (`main.tex:251, 619`), the slim-section index
   is printed as `in[m - n + i]` instead of `in[n - m + i]`; in Algorithm 2 (`main.tex:353`), the
   pseudo-fat index is printed as `in[i + m]` instead of `in[i + n - q]` (Algorithm 5,
   `main.tex:695`, writes `in[n - q + 1 : n]`); and Algorithm 6 (`main.tex:737–739, 755–758`)
   omits the unmarking step `in[i, j] ← 0`, the complementary prefix sum `s`, and the output-block
   reindexing `U'_{d[j]} ← U_j` that are written explicitly in Algorithm 3 (`main.tex:445–452`).
   Our implementations (`classicalFullFSRoute`, `classicalBoundedFSRoute`, `quantumFullFSRoute`,
   `quantumBoundedFSRoute`, `quantumRegularFSRoute`) follow the paper's intended index ranges and
   are verified on concrete examples in `witness_fullFS_fig1`, `witness_boundedFS_fig2`,
   `witness_regularFS_fig3_caseB`, and `witness_regularFS_caseA_example`.
2. **Logarithmic boundary case (`m = 1` / `c = 1`)**: Because `ln 1 = 0`, the constant-error
   `O(√(n m) ln m)` and `O(√(m c) ln c)` bounds require `m ≥ 2` and `c ≥ 2`, respectively. We prove
   both the arbitrary-`δ` bounds using `ln (M / δ) + 1` for all `m ≥ 1` / `c ≥ 1`
   (`quantumFullFSRoute_spec`, `quantumBoundedFSRoute_spec`, `quantumRegularFSRoute_spec`) and the
   exact `ln m` / `ln c` constant-error (`δ = 1 / 3`) bounds for `m ≥ 2` / `c ≥ 2`
   (`quantumFullFSRoute_spec_const_err`, `quantumBoundedFSRoute_spec_const_err`,
   `quantumRegularFSRoute_spec_const_err`).
3. **Figure 2 capacity sharpness**: Alongside proving the paper's extended capacity `c = 3` for
   the `(9, 7, 2)` bounded-capacity crossbar (`fig2_isConcentrator_three`, `main.tex:132–135, 153`),
   we also prove sharpness (`fig2_not_isConcentrator_four`: it is not a `(9, 7, 4)`-concentrator).
