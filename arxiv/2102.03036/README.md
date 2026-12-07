# Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation (`arXiv:2102.03036v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records compiled mathematical discrepancies identified during the formalization of
Zezu Liang, Yuan Liu, Tat-Ming Lok, and Kaibin Huang, *Multi-Cell Mobile Edge Computing: Joint
Service Migration and Resource Allocation* (`arXiv:2102.03036v1`, `multicell_MEC.tex`). Each item
below includes a verified counterexample and an adjusted formulation proved under standard Lean axioms in
`Papers/arxiv_2102_03036/`.

1. **Section 3.1 & Section 3.3 — Nonconvex sum-of-ratios converse (`multicell_MEC.tex:228`), multiplier uniqueness (`multicell_MEC.tex:355`), and outer global optimality (`multicell_MEC.tex:370, 438`; cf. `476, 661`)**
   - **Note**: Line `228` asserts that `(P1')` shares the same optimal solution with `(P2)` at any tuple `(\alpha^*, \beta^*, \gamma^*)` satisfying Eqs. `(15)–(17)` together with its `(P2)`-optimal solution `(\mathbf{X}, \mathbf{y})`; line `355` asserts that such `(\alpha^*, \beta^*, \gamma^*)` is unique; and lines `370, 438` (cross-referenced at `476, 661`) assert that the two-layer Newton-Armijo sum-of-ratios algorithm converges to the global optimum of `(P1')`. Because `(P1')` is nonconvex, Eqs. `(15)–(17)` combined with `(P2)` global optimality implies only first-order KKT / directional stationarity of `(P1')`, not global optimality or multiplier uniqueness. On a valid `K = 1, N = 2` network instance (`uplinkRate` with `B = 1024`, `d = 4095`, `z = 1`, `M = (1, 1)`), the point `(X^*, y^*) = ((1/2, 1/2), (1/2, 1/2))` and multipliers `(\alpha^*, \beta^*, \gamma^*)` satisfy Eqs. `(15)–(17)`, globally maximize `(P2)` on `\mathcal{F}`, and form an exact fixed point of the Newton updates (`sorResidualSq = 0`), yet `(3/4, 1/4)` strictly improves the `(P1')` objective (`11905/129 > 1041/17`), and any true `(P1')` global maximizer yields a distinct multiplier tuple satisfying Eqs. `(15)–(17)` and `(P2)` optimality (`Papers.arxiv_2102_03036.sec31_sec33_global_opt_and_uniqueness_counterexample`).
   - **Formalization**: `Papers.arxiv_2102_03036.theorem1_fractionalTransform` establishes the forward global optimality transfer from `(P1')` to `(P2)`, while `hasDerivAt_p1RelaxedObj_nonpos_of_isMaxOn_p2Obj` proves the sharp converse: KKT directional non-positivity (`D ≤ 0`) of `(P1')` along every feasible segment starting at `(X^*, y^*)`.

2. **Section 3.2 — Closed-form dual load maximizer Eq. (23) (`multicell_MEC.tex:284–291`)**
   - **Note**: Defines $q_n = \bigl(\sum_{k \in \mathcal{K}} \frac{\alpha_{k,n}\beta_{k,n}}{f_{k,n}}\bigr)\ln(1 + d_n)$ and evaluates $\ln q_n$ whenever $\mu_n \ge q_n / (1 + d_n)$. When $\beta_{k,n} = 0$ for all $k$ (for instance at an unchosen base station via Eq. (16) at $x_{k,n} = 0$ or $\omega_k = 0$), $q_n = 0$ and $\ln q_n$ is undefined on $(0, \infty)$; for $\mu_n > 0$ the true maximizer of $\xi_n(\mu_n)$ on $[0, M_n]$ is $y_n^* = M_n$, whereas the unguarded formula can produce infeasible values outside $[0, M_n]$ under totalized $\ln 0 = 0$ (`Papers.arxiv_2102_03036.paperOptLoadFormula_degenerate_counterexample`).
   - **Formalization**: `Papers.arxiv_2102_03036.optLoadDualCoord` and `isMaxOn_optLoadDualCoord` (handling both $q_n > 0$ and $q_n = 0$, returning `M_n` when $q_n = 0 < \mu_n$ and `0` when $q_n = 0 = \mu_n$).

3. **Section 3.2 — Theorem 2 (`multicell_MEC.tex:317–323`)**
   - **Note**: Asserts pointwise convergence $\bar{x}_{k,n}^t \to x_{k,n}^*$ of the $s^\nu$-averaged user-association iterates for the primal-dual scheme (Eqs. (22), (23), (24)). When the linear subproblem Eq. (20) admits multiple maximizing base stations at $\mu^*$, tie-breaking can cause $\bar{x}^t$ to oscillate indefinitely even while $\mu^t \to \mu^*$, $\bar{y}^t \to y^*$ (when $q_n > 0$), constraint violations vanish, objective values converge to the `(P2)` optimum, and all cluster points are primal optimal (`Papers.arxiv_2102_03036.theorem2_pointwise_x_counterexample`).
   - **Formalization**: `Papers.arxiv_2102_03036.theorem2_primal_recovery` (dual convergence, feasibility, objective convergence, cluster-point optimality, and unique-BS pointwise convergence of $\bar{y}^t$ whenever $q_n > 0$).

4. **Section 3.5 — Closed-form residual RB allocation $b_{k,n}^*(\nu_n)$ (Eq. (52), `multicell_MEC.tex:492`)**
   - **Note**: The residual dual maximizer in Eq. (52) for the relaxed problem Eq. (51) is written as
     $b_{k,n}^*(\nu_n) = \frac{f_{k,n}}{(1 + d_n)^{y_n - 1}} \bigl[\sqrt{\omega_k / \nu_n} - \frac{1}{\eta_{k,n}}\bigr]^+$,
     omitting the factor $1/\eta_{k,n}$ inside the square root. Differentiating $V_{k,n}(b) - \nu_n b$ with respect to $b > 0$ shows the true unique maximizer is $\frac{f_{k,n}}{(1 + d_n)^{y_n - 1}} \bigl[\sqrt{\omega_k / (\nu_n \eta_{k,n})} - \frac{1}{\eta_{k,n}}\bigr]^+$. Whenever $\eta_{k,n} \neq 1$ and the positive branch is active, the printed formula is strictly suboptimal (`Papers.arxiv_2102_03036.rra_paper_b_nu_counterexample`).
   - **Formalization**: `Papers.arxiv_2102_03036.rraOptRBResidual` and `rraOptRBResidual_isMaxOn`.

5. **Appendix D — Lemma 2 (`multicell_MEC.tex:1002–1011`)**
   - **Note**: Lemma 2 states that if $f : \mathbb{R}_+^N \to \mathbb{R}$ is continuous and directionally strictly convex in each coordinate ($\partial^2 f / \partial m_i^2 > 0$), then any optimal integer solution $m^*$ of $\min_{m \in \mathbb{Z}_+^N, \sum m_i = M} f(m)$ satisfies $m_i^* \in \{\lfloor m_i' \rfloor, \lceil m_i' \rceil\}$ relative to the continuous minimizer $m'$. This holds for $N = 2$, but fails for $N \ge 3$ even for smooth strictly convex separable objectives (`Papers.arxiv_2102_03036.lemma2_counterexample_fin3` on `Fin 3`).
   - **Repairs**: `lemma2_repair_card_two` (exact floor/ceiling property at $N = 2$), `lemma2_repair_one_sided` (uniform one-sided overshoot exclusion for all $N$), and `lemma2_repair_proximity` ($|m_i^* - m_i'| < N - 1$ for $N \ge 2$).

6. **Section 4.1 — Propositions 3 and 4 (`multicell_MEC.tex:573–579` and `586–595`)**
   - **Note**: Applying Lemma 2 over $\mathcal{N}^+$ ($|\mathcal{N}^+| = N + 1$), Proposition 3 asserts $y_n^* \in \{\lfloor y_n' \rfloor, \lceil y_n' \rceil\}$ for `(P4)` when $K \le K^*$, and Proposition 4 asserts optimality of the marginal rounding rule Eq. (62) over $\{\lfloor y_n' \rfloor, \lceil y_n' \rceil\}$. On `Fin 3` ($N = 2$ small BSs plus macro-BS $0$) with $K = 2 < K^*$ and strictly positive MEC parameters, the unique continuous maximizer satisfies $\lfloor y_0' \rfloor = 1, \lceil y_0' \rceil = 2$ while the unique integer maximizer is $y^* = (0, 1, 1)$, strictly dominating every floor/ceiling rounding (`Papers.arxiv_2102_03036.prop3_prop4_counterexample_fin3`).
   - **Repairs**: `prop3_repair_general` (one-sided bound and strict $N$-proximity for $N \ge 1$), `prop3_repair_N_eq_one`, and `prop4_repair_N_eq_one` (both floor/ceiling rounding and rule Eq. (62) hold identically for $N = 1$, i.e., `Fin 2`).

7. **Section 4.2 — Proposition 5 (Eq. (65), `multicell_MEC.tex:650–656`)**
   - **Note**: Equation (65) writes $y_n^* = \bigl[1 + \ln\bigl(\frac{(\alpha_n + z_n - \nu)f_n}{\alpha_n \beta_n \ln(1+d_n)}\bigr)\bigr]_0^{M_n}$, omitting the denominator $\ln(1 + d_n)$ multiplying $\ln(\cdot)$ (from solving $(1 + d_n)^{y_n - 1} = \frac{(\alpha_n + z_n - \nu)f_n}{\alpha_n \beta_n \ln(1+d_n)}$) and omitting the sign guard $y_n^* = 0$ when $\alpha_n + z_n - \nu \le 0$. Both the unguarded formula and a sign-guarded version without $1/\ln(1+d_n)$ fail for every $\nu \in \mathbb{R}$ on a concrete `Fin 2` instance satisfying $c_0 = 0$, $z_n = \max_m \{\lambda c_m\} - \lambda c_n$, and $K > K^*$ (`Papers.arxiv_2102_03036.prop5_original_formula_counterexample`).
   - **Formalization**: `Papers.arxiv_2102_03036.hotspotP4OptCoord`, `prop5_repaired_isMaxOn`, and bisection multiplier existence `exists_dual_eq_budget`.

## Source & Attribution

- **Title**: *Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation*
- **Author(s)**: Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin Huang
- **Copyright**: Copyright © 2021 Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03036 (`arXiv:2102.03036v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, models, algorithms, lemmas, propositions, theorems, and appendices in `multicell_MEC.tex` (`arXiv:2102.03036v1`) inside `namespace Papers.arxiv_2102_03036`, verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 (`Simulation Results`, numerical plots/tables) and Section 6 (`Conclusions`) contain experimental figures and prose summaries without formal theorems. Seven mathematical discrepancies in the source preprint—including that nonconvexity of `(P1')` gives KKT directional stationarity rather than guaranteed global optimality or multiplier uniqueness for the outer sum-of-ratios loop—were repaired with counterexamples and sharp theorems in `Papers/arxiv_2102_03036/` (see [Formalization Notes](#formalization-notes)).

## Module Map

### Paper Modules (`Papers/arxiv_2102_03036/`)

- [Papers/arxiv_2102_03036.lean](Papers/arxiv_2102_03036/): Top-level export re-importing all paper modules.
- [SystemModel.lean](Papers/arxiv_2102_03036/SystemModel.lean): Section 2 & 3.1/3.4 formulations (`uplinkRate`, `compRate`, `offloadRate`, `jmhUserCost`, `(P1)`, `(P1')`, relaxed feasibility compactness/convexity, relaxation tightness, fixed-load `(P3)`, and a `K = 2, N = 2` non-vacuity witness).
- [FractionalTransform.lean](Papers/arxiv_2102_03036/FractionalTransform.lean): Section 3.1, Appendix A, and Section 3.3 sum-of-ratios theory (`p2Obj`, `p2ReducedObj`, `IsSumOfRatiosCond`, `theorem1_fractionalTransform`, KKT directional derivative converse `hasDerivAt_p1RelaxedObj_nonpos_of_isMaxOn_p2Obj`, modified Newton updates `newtonAlpha`/`Beta`/`Gamma`, Armijo step selection `armijoMinExp`, strict residual descent `sorResidualSq_newtonStep_lt`, and `sec31_sec33_global_opt_and_uniqueness_counterexample`).
- [DualDecomposition.lean](Papers/arxiv_2102_03036/DualDecomposition.lean): Section 3.2 Lagrangian dual decomposition (`dualDomainSet`, `jmhRevenue` Remark 1, `optUserJmhVec` Eq. (22), repaired `optLoadDualCoord` + `paperOptLoadFormula_degenerate_counterexample`, Farkas strong duality `exists_dualOpt_p2ReducedObj`, subgradient update `subgradDualUpdate`, repaired `theorem2_primal_recovery`, `IsP2PrimalDualTraj` Algorithm 1, and pointwise `x`-oscillation counterexample `theorem2_pointwise_x_counterexample`).
- [IntegerRecovery.lean](Papers/arxiv_2102_03036/IntegerRecovery.lean): Section 3.4, Appendix B, and Section 3.5 (`theorem3_p1_to_p3_and_lap_equiv` & `theorem3_p3_continuous_relaxation_integrality` via `PaperLib.Optimization.Combinatorial.Hungarian`, `prop1_rounding_optimal`, `alg2_integer_recovery`, and the radio resource allocation extension including `rraOptRB_isMinOn`, `rraOptRBResidual_isMaxOn`, `rra_paper_b_nu_counterexample`, and `rra_dual_lap_optimal`).
- [HotspotMitigation.lean](Papers/arxiv_2102_03036/HotspotMitigation.lean): Section 4.1 and Appendix C hotspot mitigation `(P4)` (`hotspotTerm`, `hotspotObj`, `p1Obj_eq_hotspotObj`, `hotspotRoot`/`hotspotPeak`/`hotspotCapacityKStar`, `lemma1_hotspot_unimodal`, `prop2_property1_eq_kStar`, `prop2_property2_lt_kStar`, `prop2_property3_gt_kStar`, `prop2_property4_mono_and_upper`, and strict concavity on `[0, J_n]`).
- [HotspotRounding.lean](Papers/arxiv_2102_03036/HotspotRounding.lean): Section 4.1–4.2 and Appendix D (`lemma2_counterexample_fin3`, `lemma2_repair_card_two`/`one_sided`/`proximity`, `prop3_prop4_counterexample_fin3`, `prop3_repair_general`/`N_eq_one`, `prop4_repair_N_eq_one`, `hotspotP4OptCoord`, `exists_dual_eq_budget`, `prop5_repaired_isMaxOn`, and `prop5_original_formula_counterexample`).

### Shared Supporting Modules (`PaperLib/`)

- `PaperLib.Optimization.LagrangianRelaxation.ErgodicPrimalRecovery`: `s^ν`-weighted ergodic primal recovery for projected dual subgradient methods (`Optimization.tendsto_dual_of_isDualSubgradTraj`, `Optimization.tendsto_powerErgodicAvg_feas_and_obj`, `Optimization.tendsto_comp_powerErgodicAvg_of_eqOn`, plus uniqueness and non-uniqueness oscillation witnesses).
- `PaperLib.Optimization.DiscreteAllocation.SeparableProximity`: Min-norm $L^q$ / $L^\infty$ integer simplex rounding (`Optimization.simplexRound_isMinOn_lq`, `Optimization.simplexRound_isMinOn_linf`) and separable unimodal / strictly convex integer proximity (`Optimization.one_sided_rounding_bound`, `Optimization.proximity_bound_of_two_le_card`, `Optimization.exact_floor_ceil_of_card_eq_two`, `Optimization.cubicQuarticCounterObj`).

## Formalization Context

- **Repaired mathematical claims (7 items)**: (1) Sec 3.1/3.3 nonconvex `(P1')` sum-of-ratios converse, multiplier uniqueness, and outer Algorithm 2 global optimality (`multicell_MEC.tex:228, 355, 370, 438`), (2) Sec 3.2 Eq. (23) at $q_n = 0$, (3) Sec 3.2 `Theorem 2` pointwise $\bar{x}^t$ convergence under LP tie-breaking, (4) Sec 3.5 $b^*_{k,n}(\nu_n)$ missing $1/\eta_{k,n}$, (5) App. D `Lemma 2` ($N \ge 3$), (6) Sec 4.1 `Propositions 3–4` ($N \ge 2$), and (7) Sec 4.2 `Proposition 5` / Eq. (65) are verified with counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).
- **Source notation details**: `eq_sum_col_of_isMaxOn_p1RelaxedObj` sharpens `multicell_MEC.tex:204` (`\sum_k x^*_{k,n} = y^*_n`) with `∃ k, 0 < xStar k n * ω k` (while `exists_eq_sum_col_isMaxOn_p1RelaxedObj` gives unconditional existence of a tight maximizer); Eq. (33) (`armijoMinExp`) holds at `m_l = 0` (`\zeta = 1`) as written because `(q, x)` are held fixed in Eq. (33); Eq. (54) prints `\sum_{n \in \mathcal{N}}` instead of `\sum_{n \in \mathcal{N}^+}` (matching `c_0 = 0` and Eqs. (55)–(56), (60), and (63)); Eqs. (48)–(49) reverse the index order relative to `(P3)` (Eqs. (35)–(36)); and Proposition 1(a) writes `0 ≤ y_n ≤ K` in prose while `𝒴` and Appendix B verify `0 ≤ y_n ≤ M_n` (both hold and are proved).
