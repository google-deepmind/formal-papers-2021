# Local Fractional Metric Dimension of Rotationally Symmetric Planar Graphs Arisen from Planar Chorded Cycles (`arXiv:2105.07808v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Discrepancies identified in the compiled source `main.tex` (`arXiv:2105.07808v1`), together with compiled Lean counterexamples and sharp amended theorems in `namespace Papers.arxiv_2105_07808`:

1. **Section 3 (``, `main.tex` line 164 — order of $\mathcal{G}^m(G)$ when $n = 4$)**
   - **Source statement**: States that for any chorded cycle $G$ of order $n$, $\mathcal{G}^m(G)$ has order $m(n - 2)$.
   - **Mathematical issue**: When $n = 4$, identifying $v_2^k v_3^k$ with $v_3^{k+1} v_4^{k+1}$ merges all $m$ copies of $v_3$ into a single vertex, so the graph has $2m + 1$ vertices rather than $2m$ (note that the proof of `` on `main.tex` line 261 writes the correct order $2m + 1$ for $W_{2m+1}$). The $m(n - 2)$ formula holds for all $n \ge 5$.
   - **Verified witnesses & repairs**: `Coalescence.card_rotSymmVert_four` ($|V(\mathcal{G}^m(G))| = 2m + 1$ for $n = 4, m \ge 2$), `Coalescence.card_rotSymmVert_four_ne` ($2m + 1 \ne m(4 - 2)$), and `Coalescence.card_rotSymmVert` ($|V(\mathcal{G}^m(G))| = m(n - 2)$ for $n \ge 5, m \ge 2$).

2. **Section 3 (``, `main.tex` line 217 — resolving neighborhood $\mathcal{R}\{v_2, v_3\}$ in $H_5$)**
   - **Source statement**: States $\mathcal{R}\{v_1, v_2\} = \mathcal{R}\{v_2, v_3\} = \mathcal{R}\{v_3, v_4\} = V(H_5)$.
   - **Mathematical issue**: In $H_5$, paths $v_2 v_1 v_5$ and $v_3 v_4 v_5$ give $d(v_2, v_5) = 2 = d(v_3, v_5)$, so $v_5 \notin \mathcal{R}\{v_2, v_3\}$ and $|\mathcal{R}\{v_2, v_3\}| = 5$. The resulting LP and $\mathrm{ldim}_{\mathrm{f}}(H_5) = 3/2$ remain valid.
   - **Verified witnesses**: `ChordedCyclesDim.localResolvingFinset_hexChordedCycle5_one_two` ($\mathcal{R}\{v_2, v_3\} = \{v_1, v_2, v_3, v_4, v_6\}$) and `ChordedCyclesDim.localResolvingFinset_hexChordedCycle5_one_two_ne_univ`.

3. **Section 3 (``, `main.tex` lines 254–258 and 261–271 — $\mathcal{G}^5(Q_2)$ and proof notation)**
   - **Source statement**: States $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_2)) = m/4$ for all $m \ge 5$, proposing $\vartheta(v_4^i) = 1/4$ and $0$ elsewhere (also referring to $W_n$ on line 270).
   - **Mathematical issue**: At $m = 5$, $\mathcal{R}\{v_1^i, v_4^i\}$ omits $\{v_1^{i+1}, v_1^{i+2}, v_4^{i+1}, v_4^{i+2}\}$, leaving only three vertices $v_4^j$ whose weights sum to $3/4 < 1$. Because $\mathcal{G}^5(Q_2)$ contains a triangle ($3/2 \le \mathrm{ldim}_{\mathrm{f}}$) and weighting $v_3^1$ and $\{v_1^i\}$ at $1/4$ is valid with total weight $6/4 = 3/2$, the true value at $m = 5$ is $3/2 \ne 5/4$. The $m/4$ formula holds for all $m \ge 6$.
   - **Verified witnesses & repairs**: `QuadrilateralDim.localFracMetricDim_rotSymm_quad2_five` ($= 3/2$), `QuadrilateralDim.localFracMetricDim_rotSymm_quad2_five_ne` ($\ne 5/4$), and `QuadrilateralDim.localFracMetricDim_rotSymm_quad2` (`if m ≤ 5 then 3 / 2 else (m : ℝ) / 4`).

4. **Section 4.1 (``(1), `main.tex` lines 290–293 — $\ell(\mathcal{G}^3(P_1))$)**
   - **Source statement**: States $\ell(\mathcal{G}^m(P_1)) = m + 2$ for $m \in \{2, 3\}$ and $8$ otherwise.
   - **Mathematical issue**: At $m = 3$, $\ell(\mathcal{G}^3(P_1)) = 6 \ne 5$.
   - **Verified witnesses & repair**: `Pentagonal.minLocalResolvingCard_rotSymm_pent1_three` ($= 6$), `Pentagonal.minLocalResolvingCard_rotSymm_pent1_three_ne` ($\ne 3 + 2$), and `Pentagonal.minLocalResolvingCard_rotSymm_pent1` (`if m = 2 then 4 else if m = 3 then 6 else 8`). (The sharp $m = 3$ bound $3/2$ is in `localFracMetricDim_rotSymm_pent1_le_sharp`, while the stated $3 \cdot 3 / (3 + 2) = 9/5$ also holds since $3/2 \le 9/5$.)

5. **Section 4.1 (``(2), `main.tex` line 295 — parity of $\ell(\mathcal{G}^m(P_2))$)**
   - **Source statement**: States $\ell(\mathcal{G}^m(P_2)) = (3m + 3)/2$ for all $m \ge 2$.
   - **Mathematical issue**: For even $m$, $(3m + 3)/2$ is non-integral; the exact value for even $m$ is $(3m + 2)/2$.
   - **Verified witness & repair**: `Pentagonal.minLocalResolvingCard_rotSymm_pent2_four_real_ne` ($\ell(\mathcal{G}^4(P_2)) \ne 15/2$) and `Pentagonal.two_mul_minLocalResolvingCard_rotSymm_pent2` ($2\ell(\mathcal{G}^m(P_2)) = 3m + 2 + (m \bmod 2)$).

6. **Section 4.1 (``(3), `main.tex` lines 297–302 — $\ell(\mathcal{G}^m(P_3))$ at $m \in \{2, 3\}$)**
   - **Source statement**: States $\ell(\mathcal{G}^2(P_3)) = 3$ and $\ell(\mathcal{G}^3(P_3)) = 5$.
   - **Mathematical issue**: Edge $v_4^1 v_4^2$ has resolving neighborhood cardinality $2$ at $m = 2$ and $4$ at $m = 3$.
   - **Verified witnesses & repair**: `Pentagonal.minLocalResolvingCard_rotSymm_pent3_two` ($= 2$), `Pentagonal.minLocalResolvingCard_rotSymm_pent3_two_ne` ($\ne 3$), `Pentagonal.minLocalResolvingCard_rotSymm_pent3_three` ($= 4$), `Pentagonal.minLocalResolvingCard_rotSymm_pent3_three_ne` ($\ne 5$), and `Pentagonal.minLocalResolvingCard_rotSymm_pent3`.

7. **Section 4.1 (``(4), `main.tex` lines 304–307 — $\ell(\mathcal{G}^m(P_4))$ and $\ell(\mathcal{G}^m(P_6))$)**
   - **Source statement**: States $\ell(\mathcal{G}^m(P_4)) = \ell(\mathcal{G}^m(P_6)) = 5$ if $m = 3$ and $(3m + 3)/2$ otherwise.
   - **Mathematical issue**: At $m = 2$, $\ell(\mathcal{G}^2(P_4)) = 3 \ne 9/2$ and $\ell(\mathcal{G}^2(P_6)) = 2 \ne 9/2$; at $m = 3$, $\ell(\mathcal{G}^3(P_6)) = 4 \ne 5$; and for even $m \ge 4$ both equal $(3m + 2)/2 \ne (3m + 3)/2$.
   - **Verified witnesses & repairs**: `Pentagonal.minLocalResolvingCard_rotSymm_pent4_two_real_ne`, `Pentagonal.minLocalResolvingCard_rotSymm_pent4_four_real_ne`, `Pentagonal.minLocalResolvingCard_rotSymm_pent6_two_real_ne`, `Pentagonal.minLocalResolvingCard_rotSymm_pent6_three_ne`, `Pentagonal.minLocalResolvingCard_rotSymm_pent6_four_real_ne`, and amended formulas `minLocalResolvingCard_rotSymm_pent4`, `minLocalResolvingCard_rotSymm_pent6`.

8. **Section 4.1 (``(4), `main.tex` lines 348–355 — omission of $(i, m) = (6, 2)$)**
   - **Source statement**: Restricts the $2$ branch in $i \in \{4, 5, 6\}$ to $(i, m) = (5, 2)$, placing $(i, m) = (6, 2)$ in the "otherwise" branch $\frac{6m}{3m+2} = \frac{3}{2}$.
   - **Mathematical issue**: As the proof itself (`main.tex` line 360) calculates, $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_6)) = 2 > 3/2$.
   - **Verified witness & repair**: `Pentagonal.localFracMetricDim_rotSymm_pent6_two` ($= 2$), `Pentagonal.localFracMetricDim_rotSymm_pent6_two_gt_formula` ($3/2 < \mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^2(P_6))$), and amended bound `Pentagonal.localFracMetricDim_rotSymm_pent456_le`.

9. **Section 4.2 (``(1), `main.tex` line 371 — $\ell(\mathcal{G}^2(H_3))$)**
   - **Source statement**: States $\ell(\mathcal{G}^m(H_3)) = 2m + 1$ for every $m \ge 2$.
   - **Mathematical issue**: At $m = 2$, the edge $v_1^1 v_6^1$ has non-resolving neighborhood $\{v_4^1, v_4^2, v_5^1, v_5^2\}$, giving $|\mathcal{R}\{v_1^1, v_6^1\}| = 4 \ne 5$. The formula $2m + 1$ holds for all $m \ge 3$, and the bound ``(2) ($\le 8/5$ at $m = 2$) still holds via an explicit resolving function of total weight $3/2$.
   - **Verified witnesses & repairs**: `HexagonalLinear.minLocalResolvingCard_rotSymm_hex3_two` ($= 4$), `HexagonalLinear.minLocalResolvingCard_rotSymm_hex3_two_ne` ($\ne 5$), `HexagonalLinear.minLocalResolvingCard_rotSymm_hex3`, and `HexagonalLinear.localFracMetricDim_rotSymm_hex3_le`.

10. **Section 4.2 (`main.tex` line 411, ``(3) line 423, and `` line 713 — index typos)**
    - **Source statements**: Line 411 introduces `` as covering "$H_1$ to $H_6$" although items (1)–(8) cover $H_1$ through $H_{17}$; line 423 (``(3)) assumes $i \in \{4, 10, 12, 17\}$ while writing $\mathcal{G}^m(H_4)$ instead of $\mathcal{G}^m(H_i)$ in the bound; line 713 (``) writes $V(\mathcal{G}^m(H_{14})) \setminus \{11, 41, 61, 62\}$ in the row for $H_{16}$ edge $v_1^1 v_4^1$.
    - **Verified repairs**: `HexagonalAsymptotics.localFracMetricDim_rotSymm_hex` (all $17$ hexagonal cycles), `HexagonalLinear.localFracMetricDim_rotSymm_hex_group2_le` (uniform over $i \in \{4, 10, 12, 17\}$), `HexagonalBounded.localResolvingFinset_hex16_v1_v4`, and `HexagonalBounded.notMem_localResolvingFinset_hex16_v1_v4_last` (confirming $\{v_1^1, v_4^1, v_6^1, v_6^2\}$ for $\mathcal{G}^m(H_{16})$).

## Source & Attribution

- **Title**: *Local fractional metric dimension of rotationally symmetric planar graphs arisen from planar chorded cycles*
- **Author(s)**: Shahbaz Ali, Raúl M. Falcón, Muhammad Khalid Mahmood
- **Copyright**: Copyright © 2021 Shahbaz Ali, Raúl M. Falcón, Muhammad Khalid Mahmood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.07808 (`arXiv:2105.07808v1`); *Rendiconti di Matematica e delle sue Applicazioni* 44 (2023), 159–179
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions, theorems, and examples of `arXiv:2105.07808v1` inside `namespace Papers.arxiv_2105_07808` (exported by `Papers/arxiv_2105_07808.lean`). All results build on canonical `SimpleGraph` carriers from `Mathlib` and `PaperLib` (`PaperLib.Combinatorics.SimpleGraph.LocalFractionalMetric`, `PaperLib.Combinatorics.SimpleGraph.MetricDimension`, `PaperLib.Combinatorics.SimpleGraph.Gluing`, `PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing`, `PaperLib.Combinatorics.StructuralDecomposition.Twin`, and `PaperLib.Combinatorics.FailedZeroForcing.Products`) and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `sorry`s.

Where the paper itself proves exact formulas (`Example0`, Table 1 for the 25 small chorded cycles, `ExampleH5`, `LemmaW` for wheel graphs, `Proposition_GQ` for $\mathcal{G}^m(Q_1)$ and $\mathcal{G}^m(Q_2)$, $m = 2$ exact values for $P_2, P_4, P_6$, bipartite families $\mathcal{G}^m(H_1)$ and $\mathcal{G}^m(H_2)$, and all minimum local resolving neighborhood cardinalities $\ell(\mathcal{G}^m(\cdot))$), exact equalities are formalized; where the paper establishes upper bounds (`P1` for $P_1 \dots P_6$, Theorem 4.5 for $H_3 \dots H_{17}$, and asymptotic upper bounds in Table 8, where $P_1, H_6, H_8, H_9, H_{14}, H_{16}$ are marked *Unknown*), the corresponding upper bounds and asymptotic limits are formalized faithfully. Discrepancies found in `arXiv:2105.07808v1`—together with verified counterexample witnesses and adjusted formulations—are documented in `## Formalization Notes`. (The authors' own correction to Liu et al. on $|\mathcal{R}\{v_4^i, v_5^i\}|$ in $\mathcal{G}^m(P_3)$ is formalized in `card_resolvingFinset_pent3_four_five_even` and `card_resolvingFinset_pent3_four_five_eight_ne`.)

## Module Map

| Module | Role in formalization |
| --- | --- |
| `Preliminaries.lean` | True-twin, resolving-neighborhood, fractional metric dimension, dual packing lower bound, and `lemmaBenish` (Section 2) |
| `ExampleZero.lean` | 24-vertex benchmark planar graph `exampleZeroGraph`, $\ell(G) = 14$, upper bound $12/7$, exact value $3/2$ (``) |
| `PeriodicStrip.lean` | Bellman shortest-path optimality and periodic-strip covering distance engine |
| `Coalescence.lean` | Sequential and cyclic edge coalescence (`seqCoalesceGraph`, `rotSymmGraph`), vertex counts, and rotational automorphism (Section 3) |
| `StripRepresentations.lean` | Explicit embeddings of pentagonal ($n=5$) and hexagonal ($n=6$) cyclic coalescences into `periodicStripGraph` |
| `ChordedCycles.lean` | Explicit definitions of the $25$ planar chorded cycles $Q_1..Q_2$, $P_1..P_6$, $H_1..H_{17}$, connectedness, and outerplanarity/Wagner planarity |
| `ChordedCyclesDim.lean` | Local fractional metric dimensions of all $25$ small chorded cycles (``) and worked LP example on $H_5$ (``) |
| `WheelGraphs.lean` | Connectedness and exact local fractional metric dimension of wheel graphs $W_n$ for $n \ge 4$ (``) |
| `Quadrilateral.lean` | Isomorphism $\mathcal{G}^m(Q_1) \simeq W_{2m+1}$, exact dimension of $\mathcal{G}^m(Q_1)$, and canonical graph `quadTwoGraph` for $\mathcal{G}^m(Q_2)$ |
| `QuadrilateralDim.lean` | Shortest-path distances on `quadTwoGraph`, exact $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_2))$ with $m = 5$ repair (``), and Table 8 unboundedness (``) |
| `PentagonalEngine.lean` | Certified pentagonal distance tables (`pentTable`), resolving-count affine engine, and weight/lower-bound helpers |
| `Pentagonal.lean` | Exact $\ell(\mathcal{G}^m(P_i))$ (``), `P2P5` & $P_3$ correction, upper bounds (``), $m=2$ values, and Table 8 asymptotics (``) |
| `HexagonalStrip.lean` | Hexagonal periodic-strip connectedness, base-edge orbit reduction, fiber counting, and `HexAffineTable` Bellman engine |
| `HexagonalAffine.lean` | Small-$m$ and asymptotic linear resolving-count formulas (`minLocalResolvingCard_rotSymm_hex_of_table`) |
| `HexagonalLinear.lean` | Bipartite cases $H_1, H_2$, amended case $H_3$, Group (2) ($H_4, H_{10}, H_{12}, H_{17}$), and Group (3) ($H_5, H_{11}, H_{13}$) |
| `HexagonalBounded.lean` | Group (4) ($H_6, H_9, H_{14}, H_{16}$) and distinguished-edge resolving neighborhoods (``–``) |
| `HexagonalAsymptotics.lean` | Cases $H_7, H_8, H_{15}$, unified Proposition 4.4 (``), unified Theorem 4.5 (``), and Table 8 asymptotics (``) |

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2105.07808v1`) | Primary Lean Theorems |
| --- | --- |
| Lemma 2.1 (``, eqs. `eq_Benish1`–`eq_Benish3`) | `lemmaBenish`, `localFracMetricDim_le_fracMetricDim`, `localFracMetricDim_eq_half_card_iff_forall_isTrueTwin` |
| Example 2.2 (``, Figure `Figure_Example0`) | `minLocalResolvingCard_exampleZeroGraph`, `localFracMetricDim_exampleZeroGraph_le_twelve_div_seven`, `localFracMetricDim_exampleZeroGraph` |
| Section 3 (``) | `seqCoalesceGraphZeroIso`, `seqCoalesceGraph_succ_iso_edgeCoalesce`, `rotSymmGraph_adj_iff_seqCoalesce_quot`, `card_rotSymmVert`, `card_rotSymmVert_four`, `rotSymmAut` |
| Table 1 (``) | `localFracMetricDim_quadChordedCycle`, `localFracMetricDim_pentChordedCycle`, `localFracMetricDim_hexChordedCycle` |
| Example 3.1 (``) | `localResolvingFinset_hexChordedCycle5_*`, `isLocalResolvingFn_exampleH5`, `localFracMetricDim_hexChordedCycle5` |
| Lemma 3.2 (``) | `localFracMetricDim_wheelGraph_succ`, `localFracMetricDim_wheelGraph` |
| Proposition 3.3 (``) | `rotSymmQuadOneIsoWheel`, `localFracMetricDim_rotSymm_quad1`, `localFracMetricDim_rotSymm_quad2` |
| Proposition 4.1 (``) & Liu et al. $P_3$ note | `localFracMetricDim_rotSymm_pent_even_le`, `card_resolvingFinset_pent3_four_five_even` |
| Proposition 4.2 (``, Tables `Table0a`–`Table0`) | `minLocalResolvingCard_rotSymm_pent1`–`minLocalResolvingCard_rotSymm_pent6`, `minLocalResolvingCard_rotSymm_pent` |
| Theorem 4.3 (``) | `localFracMetricDim_rotSymm_pent2_two`, `localFracMetricDim_rotSymm_pent4_two`, `localFracMetricDim_rotSymm_pent6_two`, `localFracMetricDim_rotSymm_pent456_le`, `localFracMetricDim_rotSymm_pent_le` |
| Proposition 4.4 (``) & Tables `Table6a`–`Table6d` | `minLocalResolvingCard_rotSymm_hex3`, `minLocalResolvingCard_rotSymm_hex_group2`–`group4`, `minLocalResolvingCard_rotSymm_hex7`/`8`/`15`, `minLocalResolvingCard_rotSymm_hex`, `localResolvingFinset_hex{6,9,14,16}_*` |
| Theorem 4.5 (``) | `localFracMetricDim_rotSymm_hex1`, `localFracMetricDim_rotSymm_hex2`, `localFracMetricDim_rotSymm_hex3_le`, `localFracMetricDim_rotSymm_hex_group2_le`–`group4_le`, `localFracMetricDim_rotSymm_hex7_le`/`8_le`/`15_le`, `localFracMetricDim_rotSymm_hex` |
| Section 5 & Table 8 (``) | `localFracMetricDim_rotSymm_quad{1,2}_tendsto_atTop`, `localFracMetricDim_rotSymm_pent_bounded_le_two`, `localFracMetricDim_rotSymm_pent_upperBound_tendsto_two`, `localFracMetricDim_rotSymm_hex_const_one`, `localFracMetricDim_rotSymm_hex_bounded_le_two`, `localFracMetricDim_rotSymm_hex_upperBound_tendsto_two` |
