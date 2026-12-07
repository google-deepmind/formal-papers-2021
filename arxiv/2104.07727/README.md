# Formalization of *A Tale of Two Limits: An Extremal Pagerank Problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Joseph Farnan and Franklin H. J. Kenter, *A Tale of Two Limits: An Extremal Pagerank Problem* (`arXiv:2104.07727v1` / `arXiv:2104.07727`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Tale of Two Limits: An Extremal Pagerank Problem*
- **Author(s)**: Joseph Farnan, Franklin H. J. Kenter
- **Copyright**: Copyright © 2021 Joseph Farnan, Franklin H. J. Kenter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.07727 (`arXiv:2104.07727v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Contents |
| :--- | :--- |
| [PageRank.lean](Papers/arxiv_2104_07727/PageRank.lean) | PageRank transition matrix `pageRankMatrix`, Perron–Frobenius / unichain existence, uniqueness (`existsUnique_isPageRankVector_of_lt_one`, `IsPageRankConvergent.existsUnique_isPageRankVector`), and Markov-chain convergence (`tendsto_pageRankMatrix_pow_of_lt_one`, `IsPageRankConvergent.tendsto_pow`), Section 1.4 Facts 1.2–1.6, isomorphism invariance, and $\ell_1/\ell_2/\ell_\infty$ Dirac-spike identities. |
| [LadderGraph.lean](Papers/arxiv_2104_07727/LadderGraph.lean) | The $(k+3)$-vertex ladder digraph `ladderDigraph k` ($\Gamma(k)$), $\alpha = 1$ absorbing PageRank distribution $\mathbf{e}_A$, and exact stationary equations for $0 \le \alpha < 1$. |
| [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) | Asymptotic bounds on $\Gamma(k)$ at $\alpha = 1 - 1/k$ ($\pi_A \to 0$, $\pi_{C_1} = \pi_{C_2} \to 2/5$, $\|\pi\|_2^2 \to 17/50$), **Theorem 2.1** (`theorem_mainresult`), Figure 2 discontinuity at $\alpha = 1$ (`ladder_diff_l2_norm_at_one_eq_zero`), and Section 3 $\ell_1$/$\ell_\infty$ extremal limits. |
| [GeneralConstruction.lean](Papers/arxiv_2104_07727/GeneralConstruction.lean) | Section 3 generalized ladder digraph `genLadderDigraph m k` ($\Gamma_{m,k}$), $\Gamma_{2,k} \cong \Gamma(k)$, $\ell_1$/$\ell_\infty$ limits, algebraic heuristic optimization (`genLadderSqNormApprox`), uniform discrepancy bounds, and **Conjecture 2.2** (`FarnanKenterConjecture`). |
| [GeneralAsymptotics.lean](Papers/arxiv_2104_07727/GeneralAsymptotics.lean) | Rigorous Section 3 asymptotic $\ell_2$-limit theorems on $\Gamma_{m,k}$ (`tendsto_genLadder_stationary_c`, `tendsto_genLadder_l2_norm_sq`, `tendsto_genLadder_diff_l2_norm`, including the $m = 1 \implies \sqrt{4/3}$ limit `tendsto_genLadder_one_diff_l2_norm`) and continuous unimodality / peak bounds for `genLadderSqNormApprox` (`strictMonoOn_genLadderSqNormApprox_Icc`, `strictAntiOn_genLadderSqNormApprox_Ici`, `genLadderSqNormApprox_peak_bounds`). |
| [Errata.lean](Papers/arxiv_2104_07727/Errata.lean) | Formal counterexamples and disproofs for repairable intermediate discrepancies in `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727v1`). |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2104_07727` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Digraph`, `Matrix.colStochastic`, `Matrix.IsUnichain`, `ProbabilityTheory.IsProbDist`, `WithLp.toLp`).

### Section 1: PageRank Formulation and Elementary Bounds (`PageRank.lean`)
- **Transition Matrix & Unichain Convergence**: `pageRankMatrix` is proved column-stochastic (`pageRankMatrix_mem_colStochastic`), strictly positive and unichain whenever $0 \le \alpha < 1$ (`isUnichain_pageRankMatrix_transpose_of_lt_one`), yielding unique stationary PageRank vectors (`existsUnique_isPageRankVector_of_lt_one`, `IsPageRankConvergent.existsUnique_isPageRankVector`) and geometric Markov-chain convergence (`tendsto_pageRankMatrix_pow_of_lt_one`, `IsPageRankConvergent.tendsto_pow`).
- **Facts 1.2–1.6**:
  - **Fact 1.2**: `fact_alpha_zero_pageRankVector` ($\pi_0 = \frac{1}{n}\mathbf{1}$).
  - **Fact 1.3**: `fact_l2_norm_le_one` ($\|\pi_\alpha\|_2 \le 1$).
  - **Fact 1.4**: `fact_linf_norm_le_one` / `fact_piLp_top_norm_le_one` ($\|\pi_\alpha\|_\infty \le 1$).
  - **Fact 1.5**: `fact_diff_linf_norm_le_one` / `fact_diff_piLp_top_norm_le_one` ($\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_\infty \le 1$).
  - **Fact 1.6**: `fact_diff_l2_norm_le_sqrt_two` ($\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2 \le \sqrt{2}$), plus the Section 3 bound `fact_diff_l1_norm_le_two` ($\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_1 \le 2$).

### Section 2: Main Extremal Construction, Theorem 2.1, and Conjecture 2.2 (`LadderGraph.lean`, `Asymptotics.lean`, `GeneralConstruction.lean`)
- **Ladder Graph $\Gamma(k)$**: `LadderVertex k` and `ladderDigraph k` formalize the $(k+3)$-vertex graph of Figure 1. At $\alpha = 1$, `pageRankMatrix` is unichain and converges to $\mathbf{e}_A$ (`isPageRankConvergent_ladderDigraph_one`, `pageRankVector_ladderDigraph_one`).
- **Asymptotics at $\alpha = 1 - 1/k$**: `ladder_stationary_b_eq` and `ladder_stationary_a_eq_alphaSubOne` solve the exact forward recurrence, proving $\pi_A \to 0$ (`tendsto_ladder_stationary_a`), $\pi_{C_1} = \pi_{C_2} \to 2/5$ (`tendsto_ladder_stationary_c2`), and $\|\pi_{\alpha=1-1/k}\|_2^2 \to 17/50$ (`tendsto_ladder_l2_norm_sq`).
- **Theorem 2.1 (`theorem_mainresult`)**: For every $\delta > 0$, there exist $n \ge 1$, a finite digraph $D$ on `Fin n`, and convergent parameters $\alpha_1 = 1$, $0 \le \alpha_2 < 1$ satisfying $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2 \ge \sqrt{67/50} - \delta$, with `tendsto_ladder_diff_l2_norm` proving the $\sqrt{67/50}$ limit on $\Gamma(k)$ and `ladder_diff_l2_norm_at_one_eq_zero` recording the discontinuity at $\alpha_2 = 1$.
- **Conjecture 2.2 (`FarnanKenterConjecture`)**: States the conjectured strict upper bound $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2 < \sqrt{67/50}$ over all finite nonempty directed graphs on `Fin n` and convergent $\alpha_1, \alpha_2 \in [0, 1]$.

### Section 3: Generalized Ladder $\Gamma_{m,k}$ and Open Extensions (`Asymptotics.lean`, `GeneralConstruction.lean`, `GeneralAsymptotics.lean`)
- **Generalized Family $\Gamma_{m,k}$**: `GenLadderVertex m k` and `genLadderDigraph m k` formalize Figure 3, with isomorphism `genLadderTwoIsoLadder : genLadderDigraph 2 k ≃g ladderDigraph k`, absorbing $\alpha = 1$ limit $\mathbf{e}_A$, and $\pi_A \to 0$ at $\alpha = 1 - 1/k$ (`tendsto_genLadder_stationary_a`).
- **Rigorous $\ell_2$ Asymptotics on $\Gamma_{m,k}$**: `tendsto_genLadder_stationary_c`, `tendsto_genLadder_l2_norm_sq` / `tendsto_genLadder_l2_norm_sq_rational`, `tendsto_genLadder_diff_l2_norm` / `tendsto_genLadder_diff_l2_norm_rational`, and `tendsto_genLadder_one_diff_l2_norm` prove that the cluster weights converge to $m/(m^2+1)$, $\|\pi\|_2^2 \to (m^4+2m^3+m)/((m+2)(m^2+1)^2)$, and $\|\pi_{\alpha=1} - \pi_{\alpha=1-1/k}\|_2 \to \sqrt{1 + \dots}$ (specializing to $\sqrt{4/3}$ at $m = 1$).
- **$\ell_1$ and $\ell_\infty$ Supremum Attainment**: `ladder_diff_l1_supremum`, `ladder_diff_linf_supremum`, `tendsto_ladder_diff_l1_norm`, `tendsto_genLadder_diff_l1_norm`, and `tendsto_genLadder_diff_linf_norm` prove that the global bounds $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_1 \to 2$ and $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_\infty \to 1$ are asymptotically achieved.
- **Heuristic Optimization, Continuous Unimodality & Uniform Discrepancy**: `genLadderSqNormApprox` simplifies the limiting $\ell_2^2$ formula, proves its unique integer maximum $17/50$ at $m = 2$ (`genLadderSqNormApprox_lt_two_of_ne`, `sqrt_one_add_genLadderSqNormApprox_le`), establishes continuous strict increase on $[0, 1]$ (`strictMonoOn_genLadderSqNormApprox_Icc`), strict decrease on $[2, \infty)$ (`strictAntiOn_genLadderSqNormApprox_Ici`), and peak bounds at $m \approx 1.445036$ (`genLadderSqNormApprox_peak_bounds`), evaluates $\sqrt{4/3}$ at $m = 1$ (`sqrt_one_add_genLadderSqNormApprox_one`), and proves the 3-vertex uniform discrepancy identity (`three_uniform_discrepancy_norm`) together with the general bound `uniform_discrepancy_l2_norm_le_of_three_le` ($\sqrt{1 + 1/|S|} \le \sqrt{4/3}$ for $|S| \ge 3$).

## Formalization Notes

All discrepancies below refer to `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727v1` / `arXiv:2104.07727`, Joseph Farnan and Franklin H. J. Kenter, *A Tale of Two Limits: An Extremal Pagerank Problem*, 2021). Every main theorem and open problem in the paper (Theorem 2.1, Conjecture 2.2, and all Section 3 extremal conclusions) holds intact; each intermediate calculation error below is minor and repairable, formally refuted under standard Lean axioms in [Errata.lean](Papers/arxiv_2104_07727/Errata.lean) and repaired in the corresponding proof modules.

### Summary of Discrepancies

1. **Section 1.1 (`ATaleOfLimitsPageRank.tex:185-188`) — Missing arc condition in $\mathbf{R}_{i,j}$**
   - **Compiled claim**: The displayed piecewise definition of the PageRank matrix $\mathbf{R}_{i,j}$ includes the $\alpha / d_j^+$ transition term whenever $d_j^+ \ne 0$, omitting the condition $(j, i) \in E$.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_pageRankMatrix_missing_adj` proves on `ladderDigraph 1` at $\alpha = 1/2$ that column `a` of the literal matrix sums to $5/2 \ne 1$, violating `Matrix.colStochastic`.
   - **Repair**: `pageRankMatrix` in [PageRank.lean](Papers/arxiv_2104_07727/PageRank.lean) includes the condition `D.Adj j i`.

2. **Section 2.2.2 (`ATaleOfLimitsPageRank.tex:497, 503, 536`) — $\Delta \pi_A$ telescoping formulas**
   - **Compiled claim**: Lines 497 and 503 write $((1 - 1/k)/3)^k \pi_{C_2}$ instead of $((1 - 1/k)/3)^{k+1} \pi_{C_2}$ and sum over $k$ terms ($i = 1, \dots, k$), omitting the $B_1 \to \dots \to B_k \to A$ term; line 536 additionally replaces $(1 - 1/k)^{k-i}$ by $(1 - 1/k)^k$.
   - **Formal disproof**: Using the exact stationary distribution on $\Gamma(2)$ at $\alpha = 1/2$ (`Papers.arxiv_2104_07727.ladderPR_two_values`), `Papers.arxiv_2104_07727.erratum_deltaPi_a_eq_lines_497_503` evaluates the line 497/503 expression to $1/340 \ne 0$, and `Papers.arxiv_2104_07727.erratum_deltaPi_a_eq_line_536` evaluates the line 536 expression to $-41/510 \ne 0$, whereas `deltaPi (ladderDigraph 2) (alphaSubOne 2) π .a = 0`.
   - **Repair**: `ladder_stationary_a_eq_alphaSubOne` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) proves the exact $k + 1$-term formula with exponent $k + 1$ on the $\pi_{C_2}$ term.

3. **Section 2.2.2 (`ATaleOfLimitsPageRank.tex:552`, Eq. (2.1)) — Strict inequality vs. equality in $\pi_A$ bound**
   - **Compiled claim**: Writes $(1/3)^k / (1/k) + 3 / (2(3+k)) = k / 3^k + 3 / (2(k+1))$ as an equality.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_eq_pi_a2_line_552` proves $(1/3)^k/(1/k) + 3/(2(3+k)) < k/3^k + 3/(2(k+1))$ for all $k \in \mathbb{N}$ (hence equality fails).
   - **Repair**: `ladder_stationary_a_lt_sharp` and `ladder_stationary_a_lt_paper` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) establish both the sharp bound with $3/(2(k+3))$ and the paper's strict inequality $\pi_A < k/3^k + 3/(2(k+1))$.

4. **Section 2.2.3 (`ATaleOfLimitsPageRank.tex:589, 591, 598, 614`) — Omitted $(1 - 1/k)$ factor in $\pi_{C_1}$ and $\Delta \pi_{C_1}$**
   - **Compiled claim**: Writes $\pi_{C_2}/3$ (or $\pi_{C_1}/3$) instead of $(1 - 1/k)\pi_{C_2}/3$ in the equations for $\pi_{C_1}$, $\pi_{C_2}$, and $\Delta \pi_{C_1}$.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_pi_c1_lines_589_614` proves for every $k \ge 1$ that the displayed expressions strictly exceed $\pi_{C_1}$ by $(1/k)\pi_{C_2}/3 > 0$.
   - **Repair**: `ladder_stationary_eq_c1` and `ladder_stationary_eq_c2` in [LadderGraph.lean](Papers/arxiv_2104_07727/LadderGraph.lean) include the $\alpha = 1 - 1/k$ factor on the $\pi_{C_2}/3$ term.

5. **Section 2.2.3 (`ATaleOfLimitsPageRank.tex:694`) — Geometric series index shift for $\sum_{i=1}^k \pi_{B_i}$**
   - **Compiled claim**: Evaluates $\sum_{i=1}^k ((1-1/k)/3)^i \pi_{C_2}$ as $(\pi_{C_2} - \pi_{C_2} r^k)/(1 - r)$ (starting from $i = 0$ rather than $i = 1$, missing the leading factor $r = (1 - 1/k)/3$).
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_geom_sum_b_line_694` proves strict inequality (hence non-equality) for every $k \ge 1$.
   - **Repair**: `ladder_stationary_b_sum_gt` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) proves the corrected lower bound including the leading $r$ factor (while `ladder_c1_add_geom_lt_one` verifies line 795, where adding $\pi_{C_1} = \pi_{C_2}$ restores the $i = 0$ term).

6. **Section 2.2.4 (`ATaleOfLimitsPageRank.tex:807`) — Strict `>` in limiting equality**
   - **Compiled claim**: Writes $1 > 2/5 + (2/5)/(1 - 1/3) - 0$ in the limit.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_limit_strict_gt_line_807` evaluates the three component limits and proves $\neg (1 > L_1 + L_2 - L_3)$ because $L_1 + L_2 - L_3 = 1$.

7. **Section 2.2.4 (`ATaleOfLimitsPageRank.tex:842, 847, 850, 852`) — Over-relaxed $1/(2k)$ substitution and omitted $2/5$ coefficient**
   - **Compiled claim**: Line 842 substitutes $1/(2k)$ for $3/(2(k+3))$ in the upper bound on $\pi_A$, leading to line 847; lines 850 and 852 then solve $1 < (5/2)\pi_{C_2} + d$ as $\pi_{C_2} > 2/5 - d$.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_pi_a_bound_implicit_line_842` proves $\pi_A > k/3^k + 1/(2k)$ at $k = 5$; `Papers.arxiv_2104_07727.erratum_ineq_lines_842_847` proves the full literal inequality $1 < \text{RHS}$ fails at $k = 10$; and `Papers.arxiv_2104_07727.erratum_solve_pi_c2_line_850` proves for every $d > 0$ that $1 < (5/2)x + d \iff 2/5 - (2/5)d < x$ while $2/5 - d < x$ fails to imply $1 < (5/2)x + d$.
   - **Repair**: `ladder_stationary_a_lt` and `ladder_stationary_c2_gt` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) retain the valid bound $3/(2(k+3))$ and the factor $2/5$ on $d$, recovering $\pi_{C_2} \to 2/5$ in full rigor (`tendsto_ladder_stationary_c2`).

8. **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:885, 887`) — Omitted squares and missing $i = k$ term in $\ell_2^2$ lower bound**
   - **Compiled claim**: Line 885 omits the squares on the summands $((1 - 1/k)/3)^i \pi_{C_2}$, and line 887 equates the resulting sum to $(\pi_{C_2}^2 - \pi_{C_2}^2 r^{2k})/(1 - r^2)$.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_l2_lower_line_885` proves at $k = 2$ that omitting the squares reverses the strict inequality ($\|\pi\|_2^2 = 3113/14450 < \text{RHS}$). Even with squares restored, `Papers.arxiv_2104_07727.erratum_geom_sum_sq_line_887` proves for every $k \ge 2$ that the geometric sum strictly exceeds the line 887 RHS because of the missing $i = k$ term (exponent $2k + 2$ rather than $2k$ in the numerator).
   - **Repair**: `ladder_l2_norm_sq_gt` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) proves the valid lower bound using the squared summands and exact finite geometric sum.

9. **Section 2.2.5 (`ATaleOfLimitsPageRank.tex:912, 922`) — $\pi_{B_i}$ recurrence sum range and cross-term factor $2$**
   - **Compiled claim**: Line 912 writes the recurrence sum for $\pi_{B_i}$ over $n = 1 \dots i - 1$ instead of $n = 1 \dots i$, and line 922 omits the factor of $2$ in the cross term when squaring the upper bound on $\pi_{B_i}$.
   - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_pi_b_eq_line_912` proves the line 912 expression is strictly less than $\pi_{B_i}$ by $(1/k)/(k+3) > 0$ for every $k \ge 1$ and $i \in \mathrm{Fin}\ k$. `Papers.arxiv_2104_07727.erratum_pi_b_sq_line_922` proves at $k = 6$, $i = B_1$ that omitting the factor $2$ reverses the inequality.
   - **Repair**: `ladder_stationary_b_eq` and `ladder_stationary_b_sq_lt` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) include all $i$ direct-jump terms and use $2((1 - 1/k)/3)^i \pi_{C_2} < 1$ to obtain the valid upper bound on $\sum_i \pi_{B_i}^2$.

10. **Section 2.2.6 (`ATaleOfLimitsPageRank.tex:961`) — Omitted square on $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2$**
    - **Compiled claim**: Writes $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2 = \sum (\pi_{\alpha_1,i} - \pi_{\alpha_2,i})^2$ without squaring the left-hand side.
    - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_l2_norm_sq_line_961` proves at $k = 1$ that the left-hand side is $\sqrt{3/4}$ while the right-hand side is $3/4$.
    - **Repair**: `tendsto_ladder_diff_l2_norm_sq` and `tendsto_ladder_diff_l2_norm` in [Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean) track both the squared norm (`→ 67/50`) and its square root (`→ √(67/50)`).

11. **Section 3 (`ATaleOfLimitsPageRank.tex:1073`) — Typographical `1` for `2` in $\ell_1$ limit**
    - **Compiled claim**: States $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_1 \to 1$ immediately after observing that the $\ell_1$ maximum is $2$.
    - **Formal disproof**: `Papers.arxiv_2104_07727.erratum_l1_limit_line_1073` proves $\neg \mathrm{Tendsto}(\dots, \mathcal{N}(1))$ for both `ladderDigraph` and `genLadderDigraph` ($m \ge 1$).
    - **Repair**: `tendsto_ladder_diff_l1_norm` ([Asymptotics.lean](Papers/arxiv_2104_07727/Asymptotics.lean)) and `tendsto_genLadder_diff_l1_norm` ([GeneralConstruction.lean](Papers/arxiv_2104_07727/GeneralConstruction.lean)) prove convergence to $2$.

## Inspected Figures

All figures referenced in mathematical definitions and discussions in `ATaleOfLimitsPageRank.tex` were inspected:
- **Figure 1** (TikZ, lines 371–417): exact $(k+3)$-vertex ladder digraph $\Gamma(k)$, formalized as `ladderDigraph k`.
- **Figure 2** (`ralphaone-ralphatwo.png`): curve illustrating $\|\pi_{\alpha_1} - \pi_{\alpha_2}\|_2$ on $\Gamma(5)$ as $\alpha_2$ increases from $0$ toward $1$, visually masking the jump discontinuity to $0$ at $\alpha_2 = 1$ (`ladder_diff_l2_norm_at_one_eq_zero`).
- **Figure 3** (TikZ, lines 985–1039): generalized $(m+k+1)$-vertex ladder digraph $\Gamma_{m,k}$, formalized as `genLadderDigraph m k`.
- **Figure 4** (`f_n_.png`): curve of $\sqrt{1 + (m^4 + 2m^3 + m)/((m+2)(m^2+1)^2)}$ on $[0, 5]$, showing the continuous peak near $m \approx 1.445036$ (`genLadderSqNormApprox_peak_bounds`) and discrete integer maximum $\sqrt{67/50}$ at $m = 2$ (`sqrt_one_add_genLadderSqNormApprox_two`, `genLadderSqNormApprox_le_two`).
