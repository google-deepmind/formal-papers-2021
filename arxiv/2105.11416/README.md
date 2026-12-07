# Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity Markets (`arXiv:2105.11416v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record discrepancies, omitted boundary assumptions, or missing terms observed when checking the compiled manuscript `marketsVL_v8.tex` (`arXiv:2105.11416v3`) verbatim in Lean 4. Every counterexample listed compiles on genuine paper carriers under all standing nonnegativity and feasibility assumptions of the paper.

1. **Omitted upper computing-capacity constant in the partial Lagrangian and closed-form dual (Sections 3.1–3.2, (3.44) and the closed-form display for `\mathcal{D}(\pi,\omega)`)**:
   In (3.44), the fourth line includes the upper computing-capacity penalty
   `+\sum_{n\in\mathcal{N}, t\in\mathcal{T}} \omega^u_{n,t}(\hat{d}_{n,t} - \bar{d}^{\max}_{n,t})`,
   whose `- \omega^u_{n,t} \bar{d}^{\max}_{n,t}` term is omitted when rewriting `L` as the negative sum of participant profits and in the closed-form Section 3.2 expression for `\mathcal{D}(\pi,\omega)`.
   - **Witnesses**: `exists_counterexample_omitted_compCap_lagrangian` and `exists_counterexample_omitted_d_daCe_profit` (`Papers/arxiv_2105_11416/Lagrangian.lean`).
   - **Exact formulation**: `stLagrangian_eq_neg_sum_profits` and `stDualFun` retain `-\sum_{n,t} \omega^u_{n,t} \bar{d}^{\max}_{n,t}`. Since this constant is independent of `\pi`, all `\pi`-subgradients in Section 3.2 and Theorem 3.8 (`dualPartialSuperdiff_eq`) are unaffected, whereas strong duality and weak duality (`stWeakDuality`) require the constant term.
   - *(Note also the typographical omission of `d_{j,t}` inside `\sum_{j,t} \alpha^d_{j,t}` in Section 3.1 display (3.46); `stDaCe_total_profit_eq` restores the exact factor `d_{j,t}`, and `exists_counterexample_omitted_d_daCe_profit` witnesses failure without it.)*

2. **Individual line vs. aggregated transmission network cost recovery (Section 2.2, informal cost-recovery discussion)**:
   The informal cost-recovery discussion in Section 2.2 writes `\phi^f_l \ge 0` for each individual transmission line `l`. Under Kirchhoff's voltage law coupling (2.7c) on meshed networks, competitive equilibrium maximizes the aggregated network profit `\sum_{k} \phi^f_k` (`static_cost_recovery`), rather than each line independently; loop flows around a cycle can force an individual line to incur strictly negative profit.
   - **Witness**: `exists_counterexample_static_lineProfit_neg` (`Papers/arxiv_2105_11416/StaticModels.lean`) constructs a nonnegative 3-bus triangle market and competitive equilibrium where line `2` carries forced flow with `lineProfit < 0` and `dirEdgeProfit < 0`.
   - **Exact formulation**: `static_cost_recovery` proves `0 \le \sum_k \mathrm{dirEdgeProfit}\; G\; \pi\; x.f\; k`, matching the formal period-wise network statement `\sum_{k \in \mathcal{K}} \phi^f_{k,t} \ge 0` in Section 3.1 ((3.49), `st_cost_recovery`).

3. **Unconditioned raw price-difference comparison under transmission capacity expansion without DC constraints (Section 2.2, display (2.17))**:
   Display (2.17) states `\pi'^*_{\mathrm{rec}(k)} - \pi'^*_{\mathrm{snd}(k)} \le \pi^*_{\mathrm{rec}(k)} - \pi^*_{\mathrm{snd}(k)}` whenever `\bar{f}_k < \bar{f}'_k` without assuming `\Delta_k(\pi^*) \ge 0` or dual uniqueness. When `\Delta_k(\pi^*) < 0` on an uncongested directed edge and the dual LP is degenerate, an alternate dual maximizer `\pi'^*` under `\bar{f}'_k` can have a strictly larger raw price difference than `\pi^*`, even when the base capacities satisfy `\bar{f}_k = B_k \bar{\theta}_k`.
   - **Witness**: `exists_counterexample_static_trans_expansion_neg_profit` (`Papers/arxiv_2105_11416/StaticModels.lean`).
   - **Sharpened repair**: positive-part unit profit is unconditionally nonincreasing (`static_trans_expansion_pos_part_le`), the base dual maximizer persists (`static_trans_expansion_dual_persists`), and the raw price spread decreases whenever `\Delta_k(\pi^*) \ge 0` (`static_trans_expansion_price_diff_le`).

4. **Inclusion of self-shift `\delta_{n_h, n_h}` in the hub-spoke virtual-link bijection (Section 2.4, (2.33))**:
   In (2.33) and the subsequent bijection formulas, `\delta_{n_h, n}` is indexed over all `n \in \mathcal{N}_d`, which includes a free self-shift variable `\delta_{n_h, n_h} \ge 0`. Varying `d` and `\delta_{n_h, n_h}` together by the same positive constant leaves all disaggregated nodal loads unchanged, breaking injectivity of the literal mapping.
   - **Witness**: `exists_counterexample_hubVL_self_shift_not_injective` (`Papers/arxiv_2105_11416/LoadDisaggregation.lean`).
   - **Exact formulation**: indexing alternate-node virtual shifts over `allowedNodes.erase hub` (`\mathcal{N}_d \setminus \{n_h\}`) yields an exact bijection `disagg_equiv_hubVL` preserving feasibility (`isFeasibleHubVL_iff`) and optimality (`isOptimalHubVL_iff`).

5. **Sign typo `\omega^l_{n,t} < 0` in the `\omega_{n,t}` trichotomy (Section 3.2, third bullet of the `\omega_{n,t}` sign discussion)**:
   Because `\omega^u_{n,t}, \omega^l_{n,t} \ge 0` and `\omega_{n,t} := \omega^u_{n,t} - \omega^l_{n,t}`, the case `\omega_{n,t} < 0` corresponds to `\omega^u_{n,t} = 0` and `\omega^l_{n,t} > 0` (the manuscript prints `\omega^l_{n,t} < 0` in the third bullet, while correctly noting nonnegativity `\omega^l_{n,t} \in \mathbb{R}_+` in Section 3).
   - **Witness**: `exists_counterexample_omega_lower_sign` (`Papers/arxiv_2105_11416/PricingSensitivity.lean`).
   - **Exact formulation**: `st_omega_trichotomy` (`Papers/arxiv_2105_11416/PricingSensitivity.lean`) proves `y.omega n t < 0 \leftrightarrow y.ωu n t = 0 \wedge 0 < y.ωl n t`.

6. **Degenerate zero-flow boundary in uncongested and congested virtual-link capacity sensitivity (Section 3.2, Theorems 3.6 and 3.7)**:
   - In Theorem 3.6, the hypothesis `\delta^{*0}_v < \bar{\delta}^0_v` alone allows `\delta^{*0}_v = 0 < \bar{\delta}^0_v`; under dual degeneracy, alternate optimal duals `y^0` and `y^\epsilon` can take distinct negative unit profits (`\Delta_v(\hat{\pi}^0) \ne \Delta_v(\hat{\pi}^\epsilon)`), even though `(x^{*0}, y^{*0})` persists as a competitive equilibrium for `\mathcal{M}(\epsilon)` (`st_no_effect_persists`).
   - In Theorem 3.7, when `\delta^{*0}_v = \bar{\delta}^0_v = 0` (zero base capacity), a dual optimal `y^0` can have strictly negative unit profit `\Delta_v(\hat{\pi}^{*0}) < 0` while an alternate dual optimal `y^\epsilon` has a higher nonpositive unit profit.
   - **Witnesses**: `exists_counterexample_no_effect_dual_degeneracy` and `exists_counterexample_decrease_price_diff_zero_cap` (`Papers/arxiv_2105_11416/PricingSensitivity.lean`).
   - **Sharpened repairs**: `st_no_effect_of_pos_flow` establishes equality across all dual optima under strict interior flow `0 < x₀.δ v₀ < δbar₀ v₀` (and `st_no_effect_pos_part_eq` establishes equality of positive-part unit profit and dual value under `x₀.δ v₀ < δbar₀ v₀`); `st_decrease_price_diff` establishes both price-difference inequalities of Theorem 3.7 across all dual optima under `0 < δbar₀ v₀`.

7. **Transposed `\pi` / `\hat{\pi}` case conditions in the Section 3.2 partial subdifferentials of `\phi^{p*}_{i,t}` and `\phi^{d*}_{j,t}`**:
   In Section 3.2, the case expressions for `\partial_{\pi_{n(i),t}} \phi^{p*}_{i,t}` and `\partial_{\pi_{n(j),t}} \phi^{d*}_{j,t}` inspect `\hat{\pi}` in the supplier formula and `\pi` in the consumer formula, whereas the Section 3.2 optimal profit definitions evaluate `\phi^{p*}_{i,t}` at `\pi_{n(i),t}` and `\phi^{d*}_{j,t}` at `\hat{\pi}_{n(j),t}`. Whenever `\omega_{n,t} \ne 0`, these transposed case splits fail to equal the actual partial subdifferentials.
   - **Witness**: `exists_counterexample_swapped_piHat_subdiff` (`Papers/arxiv_2105_11416/SubgradientConvergence.lean`).
   - **Exact formulation**: `partialSubdiff_stMaxSupplierProfit` tests `y.π (M.supplierNode i) t` against `M.bidPriceP i t`, and `partialSubdiff_stMaxConsumerProfit` tests `y.piHat (M.consumerNode j) t` against `M.bidPriceD j t`.

8. **Reversed inequality direction in social-surplus monotonicity (Section 3.1, Theorem 3.4)**:
   In `marketsVL_v8.tex`, Theorem 3.4 prints `\phi(\mathcal{V}, \bar{\delta}) \ge \phi(\mathcal{V}^+, \bar{\delta}^+)` while the prose and Section 4 tables define `\phi` as social surplus (which is maximized and nondecreasing as virtual links or capacities are expanded). Under the minimization formulation (3.42), the minimum negative social surplus satisfies `\inf \mathrm{obj}(\mathcal{V}^+, \bar{\delta}^+) \le \inf \mathrm{obj}(\mathcal{V}, \bar{\delta})`, whereas the maximum social surplus satisfies `\sup \phi(\mathcal{V}, \bar{\delta}) \le \sup \phi(\mathcal{V}^+, \bar{\delta}^+)` (assuming `0 \le \bar{\delta}^+` on newly added links so zero flow on added links is feasible).
   - **Exact formulation**: `st_higher_welfare_obj`, `st_higher_welfare_surplus`, and `st_higher_welfare_finset` (`Papers/arxiv_2105_11416/MarketProperties.lean`) prove both directions explicitly with `0 \le \bar{\delta}_2` on added links.

9. **Positive computing-capacity guard in `\omega_{n,t}` complementarity and sign trichotomy (Section 3.2)**:
   The Section 3.2 complementarity relation `\omega^u_{n,t} \omega^l_{n,t} = 0` and the resulting sign trichotomy for `\omega_{n,t} = \omega^u_{n,t} - \omega^l_{n,t}` rely on the lower bound `0 \le \hat{d}_{n,t}` and the upper bound `\hat{d}_{n,t} \le \bar{d}^{\max}_{n,t}` not being simultaneously active. When `\bar{d}^{\max}_{n,t} = 0`, both bounds bind at `\hat{d}_{n,t} = 0` and both multipliers `\omega^u_{n,t}` and `\omega^l_{n,t}` can be strictly positive simultaneously.
   - **Exact formulation**: `st_compCap_mul_eq_zero` and `st_omega_trichotomy` (`Papers/arxiv_2105_11416/PricingSensitivity.lean`) require the sharp guard `0 < M.compCap n t`.

## Source & Attribution

- **Title**: *Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity Markets*
- **Author(s)**: Weiqi Zhang, Victor M. Zavala
- **Copyright**: Copyright © 2021 Weiqi Zhang, Victor M. Zavala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.11416 (`arXiv:2105.11416v3`); arXiv eess.SY (2021); compiled LaTeX source `marketsVL_v8.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical market-clearing formulations, duality proofs, economic properties, pricing and capacity sensitivity theorems, load-disaggregation equivalence, nonsmooth subgradient calculus (Appendix A), and Section 4.2 ramped temporal clearing certificates (all nine scenarios, Scenarios 1–9) of `arXiv:2105.11416v3` in Lean 4 (`Papers.arxiv_2105_11416`).

Every declaration in `Papers/arxiv_2105_11416/` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical Mathlib, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and zero external axiomatized megatheorems or conjecture binders:

- Strong linear programming duality for both static and space-time market clearing is proved unconditionally via `LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal` and `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow`.
- Appendix A nonsmooth subdifferential calculus and Theorem 3.8 are built directly on `TauCeti.subdifferential`, `TauCeti.isCompact_subgradientImage`, `TauCeti.nonempty_subdifferential_of_mem_interior`, and `Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull`.
- In Section 4 (Computational Studies), the formalization constructs the multi-bus space-time network equilibrium instantiation `twoBus_joint_equilibrium_and_pricing` and the exact 1-bus 4-period ramped temporal LP clearing model and primal-dual certificates for all nine scenarios of Section 4.2 (`sec42_scenario1_cert` through `sec42_scenario9_cert`, matching Section 4.2 prose and Tables 4–6 where `\bar{d}_2 = 25`, whereas the Section 4.2 schematic figure draws `\bar{d}_2 = 20`). The numerical Gurobi/JuMP solver simulations reported in Section 4.1 (7-bus system Tables 1–3) and Section 4.3 (IEEE 30-bus LMP summary statistics and histograms) are empirical solver experiments rather than mathematical theorems; moreover, Section 4.1 prose omits the transmission line susceptances `B_l` and phase-angle limits `\Delta\bar{\theta}_l` (while the Section 4.1 7-bus network diagram omits drawing the small co-located generators and places DaCes at `{1, 3, 6, 7}` rather than `{2, 3, 6, 7}` as in the prose and Table 1), and Section 4.3 omits full raw generator, demand, and network input tables (`git` external script link only), so those JuMP/Gurobi numerical solver outputs lie outside the theorem scope.

## Module Map

Root module: [`Papers/arxiv_2105_11416.lean`](Papers/arxiv_2105_11416/)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2105_11416/Defs.lean) | Sec. 2.5–2.6, 3 ((2.39), (2.41), (3.42)) | `SpaceTimeMarket`, `VirtualLink`, `ofSpatial`, `ofTemporal`, `STPrimalSol`, `IsSTPrimalFeasible`, `stPrimalObj`, `stSocialSurplus`, `expandVirtualLinkCap` |
| [`Lagrangian.lean`](Papers/arxiv_2105_11416/Lagrangian.lean) | Sec. 3.1–3.2 ((3.44), (3.46), (3.47)) | `STDualSol`, `omega`, `piHat`, `stLagrangian`, `stLagrangian_eq_neg_sum_profits`, `stDaCe_total_profit_eq`, `stDualFun`, `stDualFun_eq_sInf_stLagrangian`, `stWeakDuality` |
| [`StrongDuality.lean`](Papers/arxiv_2105_11416/StrongDuality.lean) | Sec. 3.1–3.2 (strong LP duality for (3.42) / (3.47)) | `exists_isSTDualOptimal_of_isSTPrimalOptimal`, `exists_isSTPrimalOptimal_of_isSTDualOptimal`, `exists_isSTPrimalOptimal_and_isSTDualOptimal` |
| [`MarketProperties.lean`](Papers/arxiv_2105_11416/MarketProperties.lean) | Sec. 3.1 Theorems 3.1–3.4 | `IsSTCompetitiveEquilibrium`, `stZeroGap_iff`, `exists_stCompetitiveEquilibrium_of_nonneg`, `st_revenue_adequacy`, `st_cost_recovery`, `st_higher_welfare_surplus` |
| [`StaticModels.lean`](Papers/arxiv_2105_11416/StaticModels.lean) | Sec. 2.1–2.2 ((2.3), (2.7), (2.16)) | `StaticGrid`, `effectiveAngleLimit`, `staticNonsmooth_equiv_staticLP`, `staticDualFun_eq_sInf`, `exists_staticCompetitiveEquilibrium_of_nonneg`, `static_trans_expansion_price_diff_le` |
| [`LoadDisaggregation.lean`](Papers/arxiv_2105_11416/LoadDisaggregation.lean) | Sec. 2.3–2.4 ((2.26), (2.33)) | `FlexDisaggGrid`, `DisaggSol`, `IsDisaggCompetitiveEquilibrium`, `disagg_cleared_price_bounds`, `HubVLSol`, `disagg_equiv_hubVL`, `isOptimalHubVL_iff`, `hubVL_prosumer_profit_eq` |
| [`PricingSensitivity.lean`](Papers/arxiv_2105_11416/PricingSensitivity.lean) | Sec. 3.2 Theorems 3.5–3.7 | `st_price_bound`, `st_virtualLink_interior_imp_eq_bidPrice`, `st_omega_trichotomy`, `exists_counterexample_omega_lower_sign`, `st_no_effect_of_pos_flow`, `st_decrease_price_diff` |
| [`CaseStudies.lean`](Papers/arxiv_2105_11416/CaseStudies.lean) | Sec. 3.1–3.2 joint instance; Sec. 4.2 (Tables 4–6) | `twoBus_joint_equilibrium_and_pricing`, `RampedTemporalPrimalSol`, `RampedTemporalDualSol`, `rampedTemporal_revenue_adequacy`, `rampedTemporal_cost_recovery`, `sec42_scenario1_cert`–`sec42_scenario9_cert` |
| [`SubgradientConvergence.lean`](Papers/arxiv_2105_11416/SubgradientConvergence.lean) | Sec. 3.2 Theorem 3.8 & Appendix A | `euclideanSubdiff`, `euclideanSubdiff_finset_sum`, `euclideanSubdiff_finset_sup'`, `isMinOn_univ_iff_zero_mem_euclideanSubdiff`, `dualPartialSuperdiff_eq`, `st_convergence` |
