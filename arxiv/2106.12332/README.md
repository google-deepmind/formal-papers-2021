# From Griefing to Stability in Blockchain Mining Economies (`arXiv:2106.12332v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
observations, and algorithmic convergence results of *From Griefing to Stability in Blockchain
Mining Economies* (`arXiv:2106.12332v1`) by Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras,
and Shyam Sridhar.

All declarations live in `namespace Papers.arxiv_2106_12332` and verify under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external
megatheorems.

## Source & Attribution

- **Title**: *From Griefing to Stability in Blockchain Mining Economies*
- **Author(s)**: Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras, Shyam Sridhar
- **Copyright**: Copyright © 2021 Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras, Shyam Sridhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12332 (`arXiv:2106.12332v1`); arXiv cs.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical results of `arXiv:2106.12332v1` under standard Lean
axioms, built on shared game-theoretic and entropic / Bregman optimization carriers
(`GameTheory.IsNashEquilibriumOn`, `GameTheory.IsBestResponseOn`,
`Optimization.klDivergenceScalar`, `Optimization.linearBregmanDiv`,
`Optimization.IsLBregmanConvexOn`, `Optimization.IsMirrorDescentStep`, and
`InformationTheory.klFun`):

1. **Single-Blockchain Strategic Model and Nash Equilibria (Section 2.1 & Appendix A)**:
   - Proportional-reward mining game payoffs (`miningPayoffRev`, `miningPayoff`), cost threshold
     $c^*$ (`equilibriumCostThreshold`), and closed-form Nash allocation `nashAlloc`.
   - Theorem 1 (`isMiningNashEquilibrium_nashAlloc`, `isMiningNashEquilibrium_iff_eq_nashAlloc`,
     `existsUnique_isMiningNashEquilibrium`): existence and global uniqueness of the pure-strategy
     Nash equilibrium on $[0, \infty)^\iota$, total equilibrium hashrate $X^* = 1 / c^*$, and
     unnormalized-revenue and symmetric-cost specializations.
   - Observation 1 (`costSampleVariance_lt_equilibriumCostThreshold_bound`,
     `costSampleVariance_lt_max_cost_bound`, `costSampleVariance_lt_max_cost_bound_rev`):
     active-miner cost sample-variance bounds under $0 < c_i \le 1$ (or $0 < c_i \le v$) and
     $c_i < c^*$ (see `## Formalization Notes` §3).

2. **Evolutionary Stability, Griefing Factors, and Over-Mining (Sections 2.2–2.3 & Appendix A)**:
   - Evolutionary Stable Allocations (`IsESA`), pairwise and network griefing factors
     (`indivGriefingFactor`, `networkGriefingFactor`, `griefingFactorSup`), and griefability
     predicates (`IsGriefable`, `IsIndividuallyGriefable`, `IsUpwardIndividuallyGriefable`).
   - Lemma 5 (`isESA_iff_signed_loss_lt`, `isESA_symmetricAlloc_iff`,
     `indivGriefingFactor_lt_one_of_isESA_of_costly`,
     `isESA_iff_ir_and_not_isUpwardIndividuallyGriefable`): signed-loss equivalence, closed-form
     symmetric ESA $x^{\mathrm{ESA}} = \frac{1}{n c_0}$, and upward griefing-factor equivalence
     under individual rationality (see `## Formalization Notes` §1).
   - Theorem 6 (`not_isESA_nashAlloc_symmetricAlloc`,
     `exists_deviator_relative_gain_nashAlloc_symmetricAlloc`,
     `networkGriefingFactor_nashAlloc_add`, `griefingFactorSup_nashAlloc`,
     `isGriefable_nashAlloc`, `relativePayoff_lt_update_nashAlloc_add`,
     `isNashEquilibriumOn_relativePayoff_iff_eq_nonGriefableAlloc`,
     `networkGriefingFactor_nonGriefableAlloc_add_lt`): failure of evolutionary stability at the
     symmetric Nash equilibrium, exact griefing factor $\mathrm{GF}_i = \frac{1}{c^* \Delta} =
     \frac{n - 1}{\Delta \sum_j c_j}$ for over-mining deviations, small-increment asymptotics
     ($\mathrm{GF}_i \to \infty$ while absolute peer loss $\to 0$ as $\Delta \to 0^+$), and
     uniqueness of $y_i = \frac{n}{n - 1} x_i^*$ as the evolutionary relative-payoff Nash
     equilibrium (see `## Formalization Notes` §2).
   - Expenditure Remark (`totalExpenditure_nashAlloc`, `totalExpenditure_nonGriefableAlloc`,
     `totalExpenditure_nonGriefableAlloc_le_one`, `totalExpenditure_nonGriefableAlloc_eq_one_iff`,
     `totalExpenditure_nashAlloc_lt_one`): Cauchy-Schwarz bound $E(y) \le 1$ with equality iff
     all costs coincide, and $E(x^*) = \frac{n - 1}{n} E(y) < 1$.
   - Corollary 7 (`indivGriefingFactor_gt_one_of_lt_nashAlloc`,
     `miningPayoff_nashAlloc_own_loss_lt_peer_loss_of_lt_nashAlloc`,
     `isIndividuallyGriefable_nashAlloc`) and Proposition 8
     (`miningPayoff_update_nashAlloc_add_eq_zero_iff`,
     `sum_peer_loss_nashAlloc_breakevenIncrease`,
     `sum_peer_loss_nashAlloc_le_of_le_breakevenIncrease`,
     `peer_loss_nashAlloc_le_of_le_breakevenIncrease`): pairwise griefability for
     $0 < \Delta < x_j^*$ and maximum non-negative-payoff network loss $c_i x_i^*$ at the
     break-even increment $\Delta_i = \frac{1}{c_i} - \frac{1}{c^*}$.

3. **Quasi-CES Fisher Markets, Shmyrev Convex Program, and `PR-QCES` Convergence (Section 3 & Appendix B)**:
   - Multi-coin spending reparameterization (`multiCoinStrategicPayoff_eq_quasiLinearSpendingPayoff`,
     `quasiCESPayoff_one`) and single-coin Gradient Ascent / Best Response dynamics
     (`gradientAscentStep_eq_self_iff`, `isBestResponseOn_iff_eq_bestResponseStep`,
     `abs_deriv_gaSymmetricMap_lt_one_iff`, `gaCriticalStep_lt_gaCriticalStep`,
     `exists_ga_two_cycle_of_gt_critical`, `abs_deriv_brSymmetricMap_lt_one_iff`,
     `abs_deriv_brTwoMinerComposite_lt_one_iff`): symmetric GA linear-stability threshold
     $\theta_{\mathrm{crit}}(n, c_0) = \frac{2(n - 1)}{n^2 c_0^2}$, its strict decrease with $n$,
     an explicit 2-cycle beyond $\theta_{\mathrm{crit}}$, symmetric BR linear instability for
     $n \ge 5$, and asymmetric 2-miner BR flip-bifurcation threshold
     $(c_1 / c_0)^2 - 6(c_1 / c_0) + 1 = 0$.
   - Lemma 11 (`isMarketEquilibriumSpending_of_isMinOn_shmyrevObj`,
     `isMinOn_shmyrevObj_of_isMarketEquilibriumSpending`,
     `isMinOn_shmyrevObj_iff_isMarketEquilibriumSpending`,
     `exists_isMarketEquilibriumSpending`,
     `exists_marketClearing_allocation_of_isMinOn_shmyrevObj`): full equivalence between minimizers
     of the Shmyrev convex program `SH-QCES` on `shmyrevDomain K` and quasi-CES Fisher market
     equilibrium spendings for all $0 < \rho_i \le 1$, plus primal market-clearing allocations.
   - Theorem 12 (`mirrorDescent_rate_of_isLBregmanConvexOn`, `mirrorDescent_rate_weightedKLDiv`,
     recalled from `PaperLib.Optimization.FirstOrder.BregmanMirrorDescent`), Lemma 13
     (`isLBregmanConvexOn_shmyrevObj`, `convexOn_shmyrevObj`), Lemma 14
     (`klDivergenceScalar_sum_le`, `vecKLDiv_block_sum_le`), and negative-$\rho$ breakdown
     (`neither_convexOn_nor_concaveOn_shmyrevObj_of_rho_neg`): KL block-sum refinement, $O(1 / T)$
     Bregman Mirror Descent convergence, 1-Bregman convexity of `shmyrevObj` w.r.t.
     `weightedKLDiv ρ` for $0 < \rho_i \le 1$, and failure of convexity and concavity when
     $\rho_i < 0$.
   - Theorem 9 (`isMirrorDescentStep_prStep`, `prStep_unique_mirrorDescentStep`,
     `tendsto_infDist_prTrajectory_marketEquilibrium`,
     `tendsto_infDist_prTrajectory_miningEconomy`): derivation of `PR-QCES` as the unique Mirror
     Descent step for `shmyrevObj` and convergence of `prTrajectory` to the set of market
     equilibrium spendings from any strictly positive initial allocation $b^0 > 0$.

4. **Profitability Ratios and Case-Study Analytical Laws (Section 4)**:
   - Hardware unit-cost formula (`dailyUnitHashCost`), and Definition 10 coin profitability ratio
     $\mathrm{PFR}_k$ (`profitabilityRatio`) and proportional profitability ratio $\mathrm{PPR}_k$
     (`propProfitabilityRatio`, `sum_propProfitabilityRatio`).
   - Exact quasi-CES optimal spending-share characterizations explaining the analytical regimes of
     Section 4.2: Cobb-Douglas power-mean limit (`tendsto_powerMean_cobbDouglas`), uniform shares
     $1 / |\kappa|$ as $\rho \to 0^+$ (`tendsto_quasiCESShare_nhdsGT_zero`), exact $\mathrm{PPR}_k$
     matching at $\rho = 1 / 2$ (`quasiCESPayoff_half_share_eq_propProfitabilityRatio`,
     `isMarketEquilibriumSpending_half_share_eq_propProfitabilityRatio`), and concentration on
     maximum-$\mathrm{PPR}_k$ coins at $\rho = 1$
     (`quasiCESPayoff_one_optimal_concentrates_on_max_ppr`).
   - Empirical historical time-series plots and hardware/electricity lookup tables (Figures 1–5
     and Tables 1–2) are numerical illustrations rather than theorem statements and are not
     re-plotted in Lean.

## Formalization Notes

Three compiled statements in `Griefing_arxiv.tex` (`arXiv:2106.12332v1`) require minor scope
qualifications relative to their literal formulations; for each, we formalize both a concrete
counterexample disproving the literal statement under all standing assumptions and the sharp
repaired statement used by the paper's subsequent results.

### 1. Lemma 5 (Section 2.2, `Griefing_arxiv.tex:211-222`)

- **Statement discrepancy**: In a symmetric mining game with equal per-unit costs $c_i = c_0 > 0$,
  Lemma 5 states that a symmetric allocation $\vec{x}^{\mathrm{ESA}}$ is an Evolutionary Stable
  Allocation (`IsESA`) if and only if
  $\mathrm{GF}_{ij}((x_i, \vec{x}_{-i}^{\mathrm{ESA}}); \vec{x}^{\mathrm{ESA}}) < 1$ for all
  $j \neq i$ and all $x_i \ge 0$ with $x_i \neq x^{\mathrm{ESA}}$. On `Griefing_arxiv.tex:220`,
  the signed loss inequality
  $\Pi_j(\vec{x}^{\mathrm{ESA}}) - \Pi_j(x', \vec{x}_{-i}^{\mathrm{ESA}}) <
  \Pi_i(\vec{x}^{\mathrm{ESA}}) - \Pi_i(x', \vec{x}_{-i}^{\mathrm{ESA}})$
  is divided by $\Pi_i(\vec{x}^{\mathrm{ESA}}) - \Pi_i(x', \vec{x}_{-i}^{\mathrm{ESA}})$ assuming
  every unilateral deviation lowers the deviator's absolute payoff. However, at the symmetric ESA
  $x^{\mathrm{ESA}} = \frac{1}{n c_0}$ (where aggregate expenditure equals total revenue $1$ and
  every miner's payoff is $0$), any strictly positive downward deviation $0 < x' < x^{\mathrm{ESA}}$
  strictly increases both the deviator's and peers' absolute payoffs, making numerator and
  denominator strictly negative and reversing the inequality upon division (while at the endpoint
  $x' = 0$, the deviator's payoff equals its ESA payoff $0 = 0$, so the griefing denominator
  vanishes rather than being strictly negative).
- **Disproof (`EvolutionaryStability.lean`)**:
  `Papers.arxiv_2106_12332.exists_counterexample_lem_equivalent_downward` and
  `Papers.arxiv_2106_12332.not_lem_equivalent_literal` exhibit $n = 2$ (`Fin 2`), $c_0 = 1 / 4$,
  $x^{\mathrm{ESA}} = 2$, and downward deviation $x'_0 = 1$, where `IsESA` holds while
  $\mathrm{GF}_{01}((1, 2); (2, 2)) = (-1 / 6) / (-1 / 12) = 2 > 1$.
- **Repaired formalization (`EvolutionaryStability.lean`)**: `isESA_iff_signed_loss_lt` (exact
  signed-loss equivalence for all deviations), `indivGriefingFactor_lt_one_of_isESA_of_costly`
  ($\mathrm{GF}_{ij} < 1$ for every strictly costly deviation, including all upward deviations),
  and `isESA_iff_ir_and_not_isUpwardIndividuallyGriefable` (for $s > 0$, `IsESA` holds iff the
  allocation is individually rational, $\Pi_i \ge 0$, and upward individually non-griefable).

### 2. Theorem 6(iii) (Section 2.3 & Appendix A, `Griefing_arxiv.tex:237, 543-564`)

- **Statement discrepancy**: Theorem 6(iii) states that in both homogeneous and non-homogeneous
  populations, the unique individually non-griefable allocation is
  $y_i = \frac{n}{n - 1} x_i^*$ (`nonGriefableAlloc c`). In the proof
  (`Griefing_arxiv.tex:548-552`), pairwise upward non-griefability ($\Delta > 0$) gives
  $c_i Y^2 \ge Y + y_j - y_i$ for all $j \neq i$; converting this inequality to equality and
  averaging over $j \neq i$ produces $(n - 1) c_i Y^2 = n(Y - y_i)$, which is the first-order
  optimality condition of the finite-population evolutionary relative payoff
  $\Pi_i(y) - \frac{1}{n - 1} \sum_{j \neq i} \Pi_j(y)$ (`relativePayoff c`). Two gaps arise for
  literal pairwise non-griefability: (a) in homogeneous populations, every symmetric $s \ge
  \frac{1}{n c_0}$ is upward individually non-griefable without individual rationality; (b) in
  heterogeneous populations with $n \ge 3$ and distinct costs, the unaveraged pairwise system is
  overdetermined and `nonGriefableAlloc c` can exhibit $\mathrm{GF}_{ij} > 1$ against a specific
  peer under an upward deviation.
- **Disproofs (`Griefing.lean`)**:
  - `Papers.arxiv_2106_12332.exists_counterexample_thm_grief_iii_homogeneous_uniqueness` and
    `Papers.arxiv_2106_12332.not_thm_grief_iii_literal`: on `Fin 2` with $c_0 = 1 / 4$, both
    $(2, 2)$ and $(100, 100)$ are upward individually non-griefable.
  - `Papers.arxiv_2106_12332.exists_counterexample_thm_grief_iii_heterogeneous`: on `Fin 3` with
    costs $c = (1 / 5, 3 / 10, 2 / 5)$ ($0 < c_i < 1$, $c_i < c^* = 9 / 20$), at
    $y = \mathrm{nonGriefableAlloc}(c)$ and $\Delta = 1 / 9 > 0$,
    $\mathrm{GF}_{01} = 15 / 11 > 1$.
- **Repaired formalization (`Griefing.lean`)**:
  `isNashEquilibriumOn_relativePayoff_iff_eq_nonGriefableAlloc` and
  `existsUnique_isNashEquilibriumOn_relativePayoff` establish that `nonGriefableAlloc c` is the
  unique pure-strategy Nash equilibrium of `relativePayoff c` on $[0, \infty)^\iota$ for all
  active heterogeneous populations; `networkGriefingFactor_nonGriefableAlloc_add_lt` shows every
  upward deviation has network griefing factor $< n - 1$ (average pairwise griefing factor $< 1$);
  and `eq_nonGriefableAlloc_symmetricAlloc_iff_ir_and_not_upward` restores uniqueness in
  homogeneous populations under individual rationality. (In the unnumbered expenditure Remark
  following Theorem 6 in Section 2.3, `Griefing_arxiv.tex:244`, the middle inline step prints
  $\frac{n-1}{n}$ where $\frac{n}{n-1}$ is meant; the displayed closed form for $E(y)$ and
  $E(x^*) = \frac{n-1}{n} E(y)$ on line 246 are exact and proved in
  `totalExpenditure_nonGriefableAlloc` and `totalExpenditure_nonGriefableAlloc_eq_mul`.)

### 3. Observation 1 (Appendix A, `Griefing_arxiv.tex:504-516`)

- **Statement discrepancy**: The statement of Observation 1 writes
  $\sigma_c^2 := \sum_{i=1}^n (c_i - \bar{c})$ (which vanishes identically) instead of the sample
  variance $\sigma_c^2 = \frac{1}{n - 1} \sum_{i=1}^n (c_i - \bar{c})^2$ used on line 510 of its
  proof (`costSampleVariance c`), and omits from the statement the normalization hypothesis
  $c_i \le 1$ (equivalently $c_i \le v$ prior to normalizing block revenue $v = 1$) invoked on
  `Griefing_arxiv.tex:508`.
- **Disproof (`NashEquilibrium.lean`)**:
  `Papers.arxiv_2106_12332.exists_counterexample_obs_bound_without_lt_one` and
  `Papers.arxiv_2106_12332.not_obs_bound_literal` exhibit $n = 2$ (`Fin 2`) with
  $c = (5 / 2, 7 / 2)$, where $0 < c_i < c^* = 6$ yet
  $c_{\max}(\frac{n}{n - 1} - c_{\max}) = -21 / 4 < 1 / 2 = \sigma_c^2$.
- **Repaired formalization (`NashEquilibrium.lean`)**:
  `costSampleVariance_lt_equilibriumCostThreshold_bound` proves the intermediate bound
  $\sigma_c^2 < c^*(1 - \frac{n - 1}{n} c^*)$ under $0 < c_i < 1$, and
  `costSampleVariance_lt_max_cost_bound` (with unnormalized variant
  `costSampleVariance_lt_max_cost_bound_rev`) proves
  $\sigma_c^2 < c_{\max}(\frac{n}{n - 1} - c_{\max})$ for all $n \ge 2$ and active-miner cost
  profiles with $0 < c_i \le 1$ and $c_i < c^*$.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_12332/Defs.lean` | Single-blockchain mining game, ESA, griefing factors, and GA/BR definitions |
| `Papers/arxiv_2106_12332/FisherMarket.lean` | Multi-coin utilities, Fisher market, `SH-QCES`, KL/Bregman recalls, `PR-QCES`, and PPR definitions |
| `Papers/arxiv_2106_12332/NashEquilibrium.lean` | Theorem 1 (Nash uniqueness), Observation 1 + disproof, multi-coin reparameterizations, GA/BR fixed points |
| `Papers/arxiv_2106_12332/StrategicEquilibrium.lean` | Symmetric GA stability threshold & 2-cycle, symmetric BR stability, asymmetric 2-miner BR bifurcation |
| `Papers/arxiv_2106_12332/EvolutionaryStability.lean` | Lemma 5 + disproof, Theorem 6(i)–(ii), relative-payoff gains, and $\Delta \to 0^+$ asymptotics |
| `Papers/arxiv_2106_12332/Griefing.lean` | Theorem 6(iii) + disproofs, expenditure bounds, Corollary 7, Proposition 8, and 3-miner non-vacuity |
| `Papers/arxiv_2106_12332/KLRefinement.lean` | Lemma 14 (KL refinement) and Theorem 12 (MD rate, recalled from `PaperLib`) |
| `Papers/arxiv_2106_12332/BregmanMirrorDescent.lean` | Lemma 13 (1-Bregman convexity of `shmyrevObj`) and negative-$\rho$ non-convexity / non-concavity |
| `Papers/arxiv_2106_12332/ShmyrevProgram.lean` | `SH-QCES` convexity, compactness, minimum attainment, perturbation identities, and CES inequalities |
| `Papers/arxiv_2106_12332/ProfitabilityRatios.lean` | Definition 10 (`PFR`, `PPR`), Cobb-Douglas $\rho \to 0^+$ limit, $\rho = 1/2$ PPR law, $\rho = 1$ concentration |
| `Papers/arxiv_2106_12332/MarketEquilibrium.lean` | Lemma 11 (`SH-QCES` $\leftrightarrow$ market equilibrium), primal market clearing, and equilibrium share laws |
| `Papers/arxiv_2106_12332/ProportionalResponse.lean` | `PR-QCES` invariants, Mirror Descent derivation, Theorem 9 convergence, and 2-miner 3-coin non-vacuity |
