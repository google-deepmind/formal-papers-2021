# Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection Network (`arXiv:2109.05176`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the interconnection-network topology, parallel QuickSort partitioning and
message-passing protocol, and analytical performance theorems of Esam Nsour and Mohammad Fasha,
*"Implementing Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection
Network"* (`arXiv:2109.05176`).

All declarations live in `namespace Papers.arxiv_2109_05176`, exported via
`Papers/arxiv_2109_05176.lean`, and are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Implementing Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection Network*
- **Author(s)**: Esam Nsour, Mohammad Fasha
- **Copyright**: Copyright © 2021 Esam Nsour, Mohammad Fasha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05176 (`arXiv:2109.05176v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Module Overview

The paper's analytical content spans Sections 1.3–1.5 (Table 1.1), Section 3 (array division and
Figures 3.1–3.5 message-passing accumulation), and Section 4 (five numbered theorems—numbered
Theorems 1, 3, 4, 5, and 6 in `arXiv:2109.05176`, skipping Theorem 2—and
Table 4.1). Sections 5 and 6 report empirical multithreaded C++ simulation measurements and plots
and contain no additional mathematical theorems.

| Module | Source Coverage | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2109_05176/Topology.lean` | Sections 1.3–1.5, Table 1.1, Sec. 4.5 diameter | `qCube`, `hhc1Graph` ($\simeq_g K_2 \square K_3$), `hhcGraph`, `otisGraph`, `ohhcGraph`, `fullOHHCGraph`, `halfOHHCGraph`, exact diameters `diam_hhcGraph` ($d_h + 1$) and `diam_fullOHHCGraph` ($2 d_h + 3$), `table_1_1_counts` |
| `Papers/arxiv_2109_05176/Protocol.lean` | Sections 3.1–3.2 (Figs. 3.1–3.5), Section 4.2 (Theorem 3) | `parallelQuickSort_perm`, `parallelQuickSort_sorted`, `hhc1WaitFor_conservation`, `hypercubeWaitFor_conservation`, `group0_total_payload_conservation`, `ohhcCommTree_isTree`, repaired Theorem 3 (`theorem_3_communication_steps_repaired`), graph-theoretic lower bound, and counterexample for $d_h \ge 3$ |
| `Papers/arxiv_2109_05176/Analysis.lean` | Sections 4.1, 4.3–4.6, Table 4.1 (Theorems 1, 4, 5, 6) | Exact average-case sequential QuickSort comparison count $C(n) = 2(n+1) H_n - 4n = \Theta(n \log n)$, Theorems 1, 4, 5, and 6 (general `Asymptotics.IsTheta` and unconditional OHHC QuickSort instantiations), and asymptotic separation for Theorem 6's `+` vs. `*` discrepancy |
| `Papers/arxiv_2109_05176.lean` | Umbrella export | Public re-export of `Topology`, `Protocol`, and `Analysis` |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2109.05176`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| 1-D & $d_h$-D HHC (Section 1.4, Figs. 1.1–1.2) | `hhc1Graph`, `hhc1GraphIsoBoxProd`, `hhcGraph`, `hhcGraph_isRegularOfDegree`, `diam_hhcGraph` | Faithful |
| OTIS & Full/Half OHHC, Table 1.1 (Section 1.5, Table 1.1, Figs. 1.3–1.4) | `otisGraph`, `diam_otisGraph`, `ohhcGraph`, `fullOHHCGraph`, `halfOHHCGraph`, `diam_fullOHHCGraph`, `ediam_ohhcGraph_le`, `fullOHHC_processor_count`, `halfOHHC_processor_count`, `table_1_1_counts` | Faithful |
| Array division & zero-merge parallel sort (Section 3.1) | `partitionBuckets`, `parallelQuickSort`, `clampedRangeBucket`, `parallelQuickSort_perm`, `parallelQuickSort_sorted`, `parallelQuickSort_clampedRange_correct`, `parallelQuickSort_ohhc_1d_witness` | Faithful (with clarified range clamping; see Formalization Notes) |
| OHHC accumulation protocol (Section 3.2, Figs. 3.1–3.5) | `hhc1Parent_adj`, `hhc1WaitFor_conservation`, `hypercubeParent_adj`, `bitsToNat_hypercubeParent`, `hypercubeWaitFor_conservation`, `group0_total_payload_conservation`, `ohhcParent_adj`, `ohhcCommTree_le`, `ohhcCommTree_isTree` | Faithful |
| **Theorem 1** — Time complexity (Section 4.1, Table 4.1) | `quicksortAvgComparisons_eq`, `quicksortAvgComparisons_isTheta_mul_log`, `theorem_1_parallel_time_complexity`, `theorem_1_parallel_time_complexity_fixed_P`, `theorem_1_quicksort_fullOHHC`, `theorem_1_quicksort_halfOHHC` | Faithful |
| **Theorem 3** — Communication steps (Section 4.2, Table 4.1) | `theorem_3_communication_steps_repaired`, `communication_steps_lower_bound`, `theorem_3_literal_eq_iff`, `theorem_3_literal_strict_undercount`, `theorem_3_literal_counterexample` | Repaired with compiling counterexample (see Formalization Notes) |
| **Theorem 4** — Speedup (Section 4.3, Table 4.1) | `speedup_model_eq`, `theorem_4_speedup`, `theorem_4_speedup_fixed_P`, `theorem_4_quicksort_fullOHHC`, `theorem_4_quicksort_halfOHHC` | Faithful |
| **Theorem 5** — Efficiency (Section 4.4, Table 4.1) | `efficiency_model_eq`, `theorem_5_efficiency`, `theorem_5_efficiency_fixed_P`, `theorem_5_quicksort_fullOHHC`, `theorem_5_quicksort_halfOHHC` | Faithful |
| **Theorem 6** — Message delay (Section 4.5, Table 4.1) | `theorem_6_message_delay_average`, `theorem_6_message_delay_worst`, `theorem_6_fullOHHC_scaling_witness`, `theorem_6_literal_additive_not_isBigO`, `theorem_6_literal_additive_not_isTheta` | Faithful to proof & Table 4.1; statement `+` typo documented with asymptotic separation (see Formalization Notes) |

## Formalization Notes

1. **Theorem 3 communication-step count (Section 4.2, Table 4.1)**:
   - The source states the total round-trip number of communication steps as $12 \cdot G \cdot d_h - 2$
     (from $6 d_h - 1 = 5 + 6(d_h - 1)$ electrical steps per group and $G - 1$ optical steps one way).
   - However, a $d_h$-dimensional HHC group contains $2^{d_h - 1}$ one-dimensional HHC cells
     ($6 \cdot 2^{d_h - 1}$ processors, as tabulated in Table 1.1, Section 1.5), rather than
     $d_h$ cells. In the paper's own Figures 3.1–3.5 accumulation spanning tree `ohhcCommTree`
     (and in any connected spanning communication subgraph on all $N = 6 G \cdot 2^{d_h - 1}$
     processors), each group performs $5 \cdot 2^{d_h - 1} + (2^{d_h - 1} - 1) = 6 \cdot 2^{d_h - 1} - 1$
     one-way electrical transfers, giving $12 G \cdot 2^{d_h - 1} - 2G$ round-trip electrical steps,
     $2G - 2$ round-trip optical steps, and $12 G \cdot 2^{d_h - 1} - 2$ total round-trip steps
     (`theorem_3_communication_steps_repaired`, matching the spanning-tree lower bound
     `communication_steps_lower_bound`).
   - `theorem_3_literal_eq_iff` proves that the paper's literal formula $12 G d_h - 2$ agrees with
     $12 G \cdot 2^{d_h - 1} - 2$ if and only if $d_h \in \{1, 2\}$. For every $d_h \ge 3$ and
     $G \ge 1$, `theorem_3_literal_strict_undercount` proves that $12 G d_h - 2$ falls strictly
     below the connected-spanning-subgraph lower bound $2(N - 1)$, with explicit Table 1.1
     counterexamples in `theorem_3_literal_counterexample` ($d_h = 3$, full OHHC $G = 24$:
     $862 < 1150$; half OHHC $G = 12$: $430 < 574$). No other theorem in the paper depends on
     Theorem 3.

2. **Theorem 6 statement `+` vs. proof and Table 4.1 `*` (Section 4.5, Table 4.1)**:
   - The proof of Theorem 6 (Section 4.5) explicitly invokes store-and-forward routing with
     multiplicative cost $\Theta(t \cdot L) = \Theta(t \cdot (2 d_h + 3))$ for $L = 2 d_h + 3$, and
     Table 4.1 records $\Theta(n \cdot (2 d_h + 3))$ (worst case) and
     $\Theta((n/P) \cdot (2 d_h + 3))$ (average case). The statement line of Theorem 6, however,
     prints `+` instead of `*` ($\Theta(t + (2 d_h + 3))$ and $\Theta(n + (2 d_h + 3))$).
   - `theorem_6_message_delay_average` and `theorem_6_message_delay_worst` formalize the
     multiplicative store-and-forward bounds proved in Section 4.5 and summarized in Table 4.1,
     wired directly to `diam_fullOHHCGraph` (`(fullOHHCGraph dh).diam = 2 * dh + 3`).
   - `theorem_6_literal_additive_not_isBigO` and `theorem_6_literal_additive_not_isTheta` formally
     establish that when message size $t$ and dimension $d_h$ scale jointly ($t = d_h = k + 1$), the
     multiplicative store-and-forward cost is not $O(t + (2 d_h + 3))$ and hence not
     $\Theta(t + (2 d_h + 3))$.

3. **Minor pseudocode and numbering clarifications**:
   - Theorem numbering in `arXiv:2109.05176` (Section 4) runs 1, 3, 4, 5, 6 (there is no Theorem 2 in the source).
   - In Section 3.1, `masterArray[i] / SubDivider` is clarified via
     `clampedRangeBucket` (`min (P - 1) ((a - minVal) / d)`) so elements with nonzero minimum or
     equal to the maximum map into `Fin P` while preserving strict monotonicity
     (`clampedRangeBucket_lt_imp_lt`).
   - In Figure 3.3 (Section 3.2(c)), the flat-index formula for `SendTo` includes an extraneous
     `OTISGroupId * ...` offset contrary to the accompanying prose (Section 3.2(c)), which
     routes optically from `(g, 0)` to node `g` of OTIS group `0`; `ohhcParent` implements the
     prose specification and `ohhcParent_adj` proves every transfer traverses a valid optical link.
   - In Theorem 5 (Section 4.4), parentheses omitted around `log n - log P` are restored per the
     derivation in Section 4.4 and Table 4.1.
