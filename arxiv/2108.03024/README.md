# An iterative exact algorithm for the weighted fair sequences problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Markus Sinnl, *"An iterative exact algorithm for the weighted fair sequences problem"*, `arXiv:2108.03024v1` (`wfs-techreport.tex`).

## Formalization Notes

The following discrepancies between compiled statements in Markus Sinnl, *"An iterative exact algorithm for the weighted fair sequences problem"*, `arXiv:2108.03024v1` (`wfs-techreport.tex`), and their exact mathematical conditions were identified during formalization and are verified by compiling counterexamples in Lean 4:

1. **Upper bound formula $M_i = \min(\mathcal{T}/2, \mathcal{T} - n - 1)$ in Observation 1 (``, `wfs-techreport.tex`, line 223)**
   - *Source statement*: Following Observation 1 ($\sum_{1 \le t \le \mathcal{T}} x_i^t \le M_i$), the text states that $M_i = \min(\mathcal{T}/2, \mathcal{T} - n - 1)$ is a valid upper bound admitting at least one optimal solution, based on avoiding cyclically adjacent duplicates.
   - *Discrepancy*: First, when all $n$ symbols occur at least once ($f_j \ge 1$), the remaining $n - 1$ symbols occupy at least $n - 1$ positions, leaving at most $\mathcal{T} - (n - 1) = \mathcal{T} - n + 1$ positions for $a_i$ rather than $\mathcal{T} - n - 1$. Second, the half-length bound $\lfloor \mathcal{T}/2 \rfloor$ holds for sequences without cyclically adjacent duplicates, which always exist among optimal solutions when $f_j \le 1$ (and $\sum_j f_j \ne 1$), but fails when some symbol has minimum demand $f_i > \lfloor \mathcal{T}/2 \rfloor$.
   - *Formal counterexamples & repair*:
     - `Papers.arxiv_2108_03024.counterexample_obs1_T_minus_n_minus_1` (`Papers/arxiv_2108_03024/ValidInequalities.lean`): for $n = 3$, $T = 4$, $f = (1, 1, 1)$, and $w = (10, 1, 1)$, every optimal sequence has length $\mathcal{T} = 4$ and places symbol $a_1$ twice, whereas $\mathcal{T} - n - 1 = 4 - 3 - 1 = 0$.
     - `Papers.arxiv_2108_03024.counterexample_obs1_obs2_high_demand` (`Papers/arxiv_2108_03024/ValidInequalities.lean`): for $n = 2$, $T = 3$, $f = (2, 1)$, and $w = (1, 1)$, every feasible sequence has length $\mathcal{T} = 3$ and places symbol $a_1$ twice ($2 > \lfloor 3/2 \rfloor = 1$).
     - The sharp demand-based upper bound $\mathcal{T} - n + 1$ is proved in `occCount_le_sub_card_add_one`, and $\lfloor \mathcal{T}/2 \rfloor$ for sequences without cyclically adjacent duplicates is proved in `occCount_le_half_of_not_hasAdjacentDup`.

2. **Unit-demand scope of adjacent-variable fixing in Observation 2 (``, `wfs-techreport.tex`, lines 228–230)**
   - *Source statement*: Observation 2 states unconditionally that all variables $p_i^{t,t'}, s_i^{t,t'}$ with $|t - t'| = 1$ or $\{t, t'\} = \{1, \mathcal{T}\}$ can be fixed to zero.
   - *Discrepancy*: Fixing adjacent predecessor/successor indicators to zero excludes sequences with cyclically adjacent duplicate symbols. When $f_j \le 1$ for all $j$ (with $\sum_j f_j \ne 1$), adjacent duplicates can always be deleted without worsening the objective (`exists_noAdjacentDup_le_wfsObj`, `iterAlgNoAdjVal_eq_wfsOptVal`), whereas when $f_i > 1$ every feasible sequence may require cyclically adjacent duplicates.
   - *Formal counterexample & repair*: `Papers.arxiv_2108_03024.counterexample_obs1_obs2_high_demand` (`Papers/arxiv_2108_03024/ValidInequalities.lean`) shows that for $n = 2$, $T = 3$, $f = (2, 1)$, and $w = (1, 1)$, every feasible sequence contains cyclically adjacent duplicates; `canonicalP_eq_zero_of_adjacent`, `canonicalS_eq_zero_of_adjacent`, and `iterAlgNoAdjVal_eq_wfsOptVal` establish validity under the explicit unit-demand / no-adjacent-duplicate hypothesis.

3. **Summation upper limit in the exchange symmetry-breaking inequality (``, `wfs-techreport.tex`, line 278)**
   - *Source statement*: Equation `\eqref{eq:sym2}` is printed as $\sum_{1 \le t \le \mathcal{T}'} x_\ell^t \ge x_{\ell+1}^t$ for $1 \le t \le \mathcal{T}$, reusing the outer quantifier variable $t$ as the dummy summation index and summing up to $\mathcal{T}'$ rather than $t$.
   - *Discrepancy*: Summing over all positions $1 \le t' \le \mathcal{T}'$ compares the total count of $a_\ell$ against $x_{\ell+1}^t$ and fails to enforce the accompanying prose requirement ("the one with smaller index must be placed first in the solution sequence"). The intended prefix inequality is $\sum_{1 \le t' \le t} x_\ell^{t'} \ge x_{\ell+1}^t$.
   - *Formal counterexample & repair*: `Papers.arxiv_2108_03024.counterexample_eq_sym2_literal` (`Papers/arxiv_2108_03024/ExtendedModel.lean`) shows that for $n = 2$, $\mathcal{T}' = 2$, $w = (1, 1)$, and $f = (1, 1)$, both $(a_1, a_2)$ and $(a_2, a_1)$ satisfy the full-range sum inequality, whereas `SatisfiesExchSymBreak` (using the prefix sum $t' \le t$) eliminates $(a_2, a_1)$ and is proved valid jointly with `\eqref{eq:sym}` in `exists_symBreak_seq`.

4. **One-hot multiplicity constraint $\sum_{1 \le j \le M_i^*} d_i^j = 1$ in the extended formulation (``–``, `wfs-techreport.tex`, lines 286–295)**
   - *Source statement*: Binary variables $d_i^j$ ($1 \le j \le M_i^*$) are introduced in prose to "indicate the number of times symbol $a_i$ is appearing in the sequence $S$", followed by the linking equation $\sum_{1 \le t \le \mathcal{T}} x_i^t - \sum_{1 \le j \le M_i^*} j d_i^j = 0$ (`\eqref{eq:d}`) and valid inequality `\eqref{eq:d2}`, without displaying the one-hot equation $\sum_{1 \le j \le M_i^*} d_i^j = 1$.
   - *Discrepancy*: Without $\sum_{1 \le j \le M_i^*} d_i^j = 1$, binary variables $d_i^j \in \{0, 1\}$ can satisfy `\eqref{eq:d}` by representing an occurrence count as a sum of distinct indices (such as $3 = 1 + 2$), which makes the sum in `\eqref{eq:d2}` strictly smaller so that `\eqref{eq:d2}` no longer holds.
   - *Formal counterexample & repair*: `Papers.arxiv_2108_03024.counterexample_eq_d2_without_onehot` (`Papers/arxiv_2108_03024/ExtendedModel.lean`) constructs an optimal sequence of length $6$ with $3$ occurrences of $a_1$ where setting $d_1^1 = d_1^2 = 1, d_1^3 = 0$ satisfies `\eqref{eq:d}` and violates `\eqref{eq:d2}`; `IsExtendedMIPFeasible` includes $\sum_j d_i^j = 1$, under which `exists_extended_mip_and_cut` proves `\eqref{eq:d2}` valid.

## Source & Attribution

- **Title**: *An iterative exact algorithm for the weighted fair sequences problem*
- **Author(s)**: Markus Sinnl
- **Copyright**: Copyright © 2021 Markus Sinnl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03024 (`arXiv:2108.03024v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite alphabet $A = \{a_1, \dots, a_n\}$ with weights $w : A \to \mathbb{N}$, minimum occurrence requirements $f : A \to \mathbb{N}$, and maximum sequence length $T \in \mathbb{N}$, the **Weighted Fair Sequences (WFS)** problem asks for a finite sequence $S = (s_1, \dots, s_{T'})$ of length $T' \le T$ containing at least $f_i$ copies of each symbol $a_i$ so as to minimize

$$\max_{a_i \in A} w(a_i) D_i(S),$$

where $D_i(S)$ is the maximum circular gap between consecutive occurrences of $a_i$ in $S$ (wrapping around from the last occurrence back to the first).

Sinnl's exact solution framework decomposes the variable-length problem into a sequence of fixed-length mixed-integer programming (MIP) subproblems for $\sum_{a_i \in A} f_i \le \mathcal{T}' \le T$, strengthened by valid inequalities, variable fixings, demand lifting, symmetry-breaking constraints, and an extended occurrence-count formulation.

## Module Map

- [`Papers/arxiv_2108_03024.lean`](Papers/arxiv_2108_03024/): Top-level umbrella re-exporting all modules of the formalization.
- [`Papers/arxiv_2108_03024/Defs.lean`](Papers/arxiv_2108_03024/Defs.lean): Circular distance `circDist`, cyclic shifts `cyclicShiftEquiv`, ordered symbol occurrences `occPositions`, consecutive circular distances `symbolConsecDists`, maximum gap `maxSymbolDist`, circular predecessor/successor maps `circPred`/`circSucc`, rotational and alphabet-bijection symmetries, and the ceiling circular gap bound $\lceil \mathcal{T}' / k \rceil \le D_i$ with Beatty even-distribution tightness.
- [`Papers/arxiv_2108_03024/Basic.lean`](Papers/arxiv_2108_03024/Basic.lean): WFS objective (`wfsObj`, `wfsListObj`), fixed-length and variable-length feasibility (`IsFixedLenFeasible`, `IsWFSFeasibleList`), the initial block heuristic (`trivialHeuristicList`), exactness of the iterative fixed-length decomposition (`Algorithm 1`, `iterAlgVal_eq_wfsOptVal`), and the fixed-length MIP carrier (`IsFixedLenMIPFeasible`, `canonicalX`, `canonicalP`, `canonicalS`).
- [`Papers/arxiv_2108_03024/MIPModel.lean`](Papers/arxiv_2108_03024/MIPModel.lean): Equivalence between the fixed-length MIP formulation and the combinatorial fixed-length WFS problem (`fixedLenMIPOptVal_eq_fixedLenOptVal`), canonical predecessor/successor re-selection (`exists_reselected_mip`), tightness of predecessor/successor indicators on active objective constraints (`eq_circPred_of_objpred_eq`, `eq_circSucc_of_objsucc_eq`), and end-to-end exactness of `Algorithm 1` (`iterAlgMIPVal_eq_wfsOptVal`).
- [`Papers/arxiv_2108_03024/ValidInequalities.lean`](Papers/arxiv_2108_03024/ValidInequalities.lean): Adjacent-duplicate deletion reduction (`exists_adjacent_delete`, `exists_noAdjacentDup_le_wfsObj`), Observation 1 occurrence upper bounds (``), Observation 2 adjacent-position variable fixing (``) and global exactness for unit-bounded demands (`iterAlgNoAdjVal_eq_wfsOptVal`), Observation 3 objective-based variable fixing (``), the objective cutoff $\theta(z^*)$ (`cutoffTheta`), Observation 4 demand lifting (``), Observation 5 length skipping (``), and Observation 6 lifted upper bounds (``, ``).
- [`Papers/arxiv_2108_03024/ExtendedModel.lean`](Papers/arxiv_2108_03024/ExtendedModel.lean): Joint rotational (``) and exchange (``) symmetry breaking (`exists_symBreak_seq`), occurrence-count extended MIP model (``) and ceiling-gap cuts (``, `exists_extended_mip_and_cut`), end-to-end exactness of configurations `\ineqs` and `\enhanced` (`ineqsIterVal_eq_wfsOptVal`, `enhancedIterVal_eq_wfsOptVal`), and the worked Figure 1 (``) benchmark with joint intended-domain non-vacuity (`fig1_wfsOptVal_eq_48`, `fig1_joint_nonvacuity`).

## Scope

- Every mathematical definition, observation, algorithmic equivalence, and benchmark verification in `wfs-techreport.tex` is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section 3 (``, Tables 1–2 and Figure 2) reports empirical CPLEX wall-clock runtimes and solved-instance counts on the `normal` and `large` benchmark suites; those experimental solver timings are non-theorem computational benchmarks, whereas the exact mathematical algorithms underlying all three tested configurations (`\basic`, `\ineqs`, and `\enhanced`) and the worked Figure 1 instance are completely formalized.
- Four minor mathematical/notational discrepancies in Section 2.2 of `arXiv:2108.03024v1` are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.
