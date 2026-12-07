# On the Stratification of Product Portfolios (`arXiv:2106.02917v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Stratification of Product Portfolios* by Vikram Govindan and Wei
Xie (`arXiv:2106.02917v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2106_02917`. Every sound mathematical definition,
inequality, structural guarantee, calculus derivation, and numerical benchmark in the source text is
formalized with zero `sorry`s; collegial counterexamples and repaired characterizations for four
source discrepancies (including the refuted class-uniformity remark in Observation 2 at
`On_the_Stratification_of_Product_Portfolios.tex:319`, `arXiv:2106.02917v1`, disproved under all standing hypotheses by
`Papers.arxiv_2106_02917.uniform_portfolio_not_same_class_counterexample`, with zero downstream
results omitted) are recorded upfront and in [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *On the Stratification of Product Portfolios*
- **Author(s)**: Vikram Govindan, Wei Xie
- **Copyright**: Copyright © 2021 Vikram Govindan, Wei Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02917 (`arXiv:2106.02917v1`, submitted 2021-06-05); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, formulas, inequalities, algorithmic
guarantees, calculus derivations, and tabulated portfolio benchmarks in `arXiv:2106.02917v1` under
standard Lean axioms, reusing canonical shared definitions from `PaperLib` and `TauCeti`:

- **Cumulative revenue shares and ABCD classification (Introduction, Equations (1)–(2), Table 1)**:
  finite $n$-item portfolios `r : Fin n → ℝ`, cumulative shares $C_k$, priority-ordered classes
  `ABCDClass` (`Optimization.AbcdTier`), threshold-straddling assignment `abcdClass`
  (`Optimization.abcdClassify`), nonemptiness and cumulative revenue guarantees for class `A`,
  monotonicity along sorted items, comparison with the literal piecewise clauses of Equation (2),
  and verification of Table 1.
- **Multi-pass hierarchy segmentation and remainder threshold rescaling (Section "Segmentation Along
  Product Hierarchy Dimensions", Equations (3)–(4), Challenges 1–4, Table 2)**: product hierarchy
  fiber slices, within-slice cumulative shares, formal slice under-representation
  (`Optimization.IsSliceUnderRepresented`) and its equivalence with the maximum within-slice
  cumulative share over `A` items, Stage-1 multi-pass class-`A` union guarantees (eliminating
  under-representation on targeted slices while adding zero items to already adequately represented
  slices), Challenges 2–4 (new-product vs. in-line split, large-slice capture by the unconstrained
  first pass, and limiting-case intersection inflation), Table 2 benchmark verification, and Stage-2
  remainder stratification via the affine rescaling $t' = (t - t_a) / (1 - t_a)$.
- **Herfindahl–Hirschman concentration and threshold adjustment (Section "Varying Revenue Thresholds
  Based on Concentration", Equations (5)–(6), Tables 3–4, Observations 1–2)**: market-share,
  portfolio, and hierarchy-slice Herfindahl–Hirschman indices (`InformationTheory.herfindahlIndex`,
  `InformationTheory.basisPointsHerfindahl`, `InformationTheory.conditionalHerfindahl`), exact
  squared-deviation decomposition, sharp bounds $10^4 / n \le H(r) \le 10^4$ with exact equality
  characterizations, strict monotonicity under Pigou–Dalton revenue transfers and majorization,
  proof that $H(r) \ge 10^4 t_a$ forces a singleton class `A` on sorted portfolios while raising
  $t_a > C_1$ expands class `A`, the uniform inverse item-count ratio $H_2 / H_1 = n_1 / n_2$, and
  Tables 3–4 verifications.
- **Discrete and continuous blended portfolio productivity (Section "Productivity", Equations
  (7)–(13), Tables 5–6, and Appendix)**: prefix productivity $S_p$ (`Optimization.prefixAverage`) and
  its recurrence and antitonicity on sorted portfolios, discrete blended productivity $T_p$
  (`Optimization.blendedAverage`), exact step differences and discrete crossing optimality, Tables
  5–6 verification, endogenous first-pass $t_a^*$ selection maximizing Stage-1 blended class-`A`
  productivity, and continuous `intervalIntegral` blended productivity $T(p)$
  (`Optimization.continuousBlendedAverage`) with the Appendix quotient-rule derivative, equivalence
  $T'(p^*) = 0 \iff r(p^*) = T(p^*)$, global optimality on $[0, b]$ for antitone continuous
  profiles, and existence via the Intermediate Value Theorem.

Empirical brand charts in Figures 3–5 (whose PNG source files and item-level revenue tables are not
included in the preprint source) are represented mathematically via the general concentration bounds,
asymptotic concentration family (`concentratedPortfolio`), low- and high-concentration brand
witnesses (`low_concentration_brand_witness`, `high_concentration_brand_witness`), and endogenous
threshold optimization theorems (`exists_endogenous_ta_maximizing_blendedProductivity`).

## Module Mapping

| Source section (`arXiv:2106.02917v1`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Umbrella re-export | `Papers/arxiv_2106_02917.lean` | Re-exports all six paper modules |
| Introduction (Eqs. (1)–(2), special cases 1–2, Table 1) | `Papers/arxiv_2106_02917/Stratification.lean` | `ABCDClass`, `totalRevenue`, `cumRevenue`, `cumRevenueShare`, `abcdClass`, `literalClauses_agree_with_abcdClass`, `abcdClass_zero_eq_classA`, `abcdClass_mono`, `classA_revenue_share_ge`, `table1Revenue` |
| Segmentation Along Product Hierarchy Dimensions (slices, Eq. (3), Stage-1 multi-pass) | `Papers/arxiv_2106_02917/Hierarchy.lean` | `hierarchySlice`, `sliceCumShare`, `sliceAClassSet`, `sliceAShare`, `IsSliceUnderRepresented`, `sup'_sliceCumShare_eq_sliceAShare`, `multiPassASet`, `partitionTierAPass`, `multiPassTierASet`, `not_isSliceUnderRepresented_multiPassASet`, `overRepresented_slice_no_additional_classA`, `underRepresented_slice_adds_classA` |
| Table 2 multi-category multi-pass benchmark | `Papers/arxiv_2106_02917/HierarchyBenchmarks.lean` | `Table2Category`, `table2Revenue`, `table2Category`, `table2_multiPass_verification`, `table2_gated_multiPass_verification` |
| Challenges 2–4, Stage-2 remainder rescaling (Eq. (4)), & endogenous $t_a^*$ | `Papers/arxiv_2106_02917/HierarchyTwoStage.lean` | `new_vs_inline_pass_guarantees`, `large_slice_unconstrained_capture`, `partitionTierAPass_bot`, `multiPassTierASet_card_le_intersection`, `rescaledThreshold`, `twoStageABCDClass_eq_abcdClass`, `twoStageABCDClass_eq_abcdClass_witness`, `borderline_tierB_shift_of_straddle`, `exists_straddle_borderline_shift`, `multiPassTierASet_blendedProductivity_eq`, `exists_endogenous_ta_maximizing_blendedProductivity` |
| Varying Revenue Thresholds Based on Concentration (Eqs. (5)–(6), Tables 3–4, Observations 1–2) | `Papers/arxiv_2106_02917/Concentration.lean` | `marketHerfindahl`, `herfindahlIndex`, `sliceHerfindahlIndex`, `herfindahlIndex_eq_add_sq_dev`, `div_le_herfindahlIndex`, `herfindahlIndex_le_ten_thousand`, `herfindahlIndex_lt_of_pigouDalton`, `single_classA_of_herfindahlIndex_ge`, `herfindahlIndex_uniform_ratio`, `uniform_portfolio_not_same_class_counterexample`, `uniform_portfolio_all_same_class_iff`, `table3Revenue`, `table4Revenue` |
| Productivity (Eqs. (7)–(13), Tables 5–6) & Appendix | `Papers/arxiv_2106_02917/Productivity.lean` | `prefixProductivity`, `prefixProductivity_succ`, `prefixProductivity_antitoneOn`, `secondProductivity`, `blendedProductivity`, `isMaxOn_blendedProductivity_iff_crossing`, `table5_unique_maximizer`, `continuousBlendedProductivity`, `deriv_continuousBlendedProductivity`, `isMaxOn_continuousBlendedProductivity_of_stationary`, `exists_stationary_max_continuousBlendedProductivity` |

## Formalization Notes

1. **Boundary Ties, Multi-Threshold Straddles, and Table 1 Rounding in Equation (2)** (`On_the_Stratification_of_Product_Portfolios.tex:103–111` and `124–154`, `arXiv:2106.02917v1`):
   - Literal Equation (2) (`IsLiteralAClause`, `IsLiteralBClause`, `IsLiteralCClause`, `IsLiteralDClause`) writes strict lower bounds $t < C_{k-1}$ in the non-straddling branches for $B, C, D$ and omits lower guards in the straddle disjuncts for $B$ and $C$. Consequently, boundary ties ($C_{k-1} \in \{t_a, t_b, t_c\}$) satisfy none of the literal clauses (witnessed on $r = (100, 90, 85, 70, 55)$ at $(0.25, 0.65, 0.95)$ by `Papers.arxiv_2106_02917.eq2_literal_gap_counterexample`), while double-threshold jumps satisfy multiple literal clauses simultaneously (witnessed on $r = (70, 15, 10, 5)$ by `Papers.arxiv_2106_02917.eq2_literal_overlap_counterexample`), even on strictly decreasing positive portfolios.
   - `Papers.arxiv_2106_02917.abcdClass` (`Optimization.abcdClassify`) repairs this via weak lower bounds $t \le C_{k-1}$ evaluated in priority order $A \prec B \prec C \prec D$ (`abcdClass_eq_classA_iff` through `abcdClass_eq_classD_iff`), agreeing identically with the literal Equation (2) predicates whenever shares avoid threshold ties and multi-threshold single-item jumps (`Papers.arxiv_2106_02917.literalClauses_agree_with_abcdClass`).
   - In Table 1 ($r = (100, 90, \dots, 10)$, total $550$, $(0.25, 0.65, 0.95)$), exact arithmetic gives $C_8 = 520 / 550 = 52 / 55 \approx 0.9455 < 0.95 < 540 / 550 = C_9$, placing Item 9 in class `C` (`Papers.arxiv_2106_02917.abcdClass_table1Revenue`), whereas two-decimal rounding displays $C_8 = 0.95$ and prints `f(9) = D` (`Papers.arxiv_2106_02917.abcdClass_table1RoundedRevenue`).
   - In the second inline example (`On_the_Stratification_of_Product_Portfolios.tex:118–120`, `C_8 = 0.23, C_9 = 0.26`), `Antitone r` forces $C_{k+1} - C_k \le C_k / k$ (`Papers.arxiv_2106_02917.not_antitone_of_share_zero_point_two_three_two_six`); removing `Antitone` realizes the example on a strictly positive portfolio (`Papers.arxiv_2106_02917.ninth_item_classA_of_straddle_example_witness`).

2. **Exact-Hit Condition and Straddle Shift in Equation (4) Remainder Threshold Rescaling** (Section "Segmentation Along Product Hierarchy Dimensions", Equation (4), `arXiv:2106.02917v1`):
   - Equation (4) rescales the Stage-2 remainder threshold as $t'_b = (t_b - t_a) / (1 - t_a)$ (`Papers.arxiv_2106_02917.rescaledThreshold`), implicitly assuming that the realized Stage-1 class-`A` revenue share $s_a$ hits the target threshold $t_a$ exactly.
   - `Papers.arxiv_2106_02917.twoStageABCDClass_eq_abcdClass` proves that two-stage classification (`Papers.arxiv_2106_02917.twoStageABCDClass`) agrees with single-stage `Papers.arxiv_2106_02917.abcdClass` on the full portfolio under the exact-hit condition `cumRevenueShare r A.card = ta` (witnessed by `Papers.arxiv_2106_02917.twoStageABCDClass_eq_abcdClass_witness`).
   - When the final Stage-1 class-`A` item straddles $t_a$ so that the realized class-`A` share satisfies $s_a > t_a$, the rescaled threshold $t'_b = (t_b - t_a) / (1 - t_a)$ strictly exceeds the realized remainder cutoff $(t_b - s_a) / (1 - s_a)$ (`Papers.arxiv_2106_02917.rescaledThreshold_sub_realized`), shifting borderline items that would be classified as `C` in single-stage stratification into class `B` (`Papers.arxiv_2106_02917.borderline_tierB_shift_of_straddle`, witnessed by `Papers.arxiv_2106_02917.exists_straddle_borderline_shift`).

3. **Evenly Distributed Portfolios in Observation 2** (`On_the_Stratification_of_Product_Portfolios.tex:319–320`, `arXiv:2106.02917v1`):
   - While `Papers.arxiv_2106_02917.herfindahlIndex_uniform_ratio` holds identically ($H_2 / H_1 = n_1 / n_2$), the accompanying prose remark that *"all items within each portfolio are identical and will receive the same class"* fails because $f(k)$ thresholds cumulative prefix shares $C_k = k / n$ by item index $k$. On sorted positive uniform portfolios with $n \ge 2$ and $t_a \le 1 - 1 / n$ (including $r = (100, 100, 100)$ with $H = 10000 / 3$ and Table 4's $r = (85, 85, 85, 85)$ assigning `A, B, B, C`), items span distinct classes under both `abcdClass` and the literal Equation (2) clauses (`Papers.arxiv_2106_02917.uniform_portfolio_not_same_class_counterexample`, `Papers.arxiv_2106_02917.abcdClass_table4Revenue`), paired with standing-hypothesis non-vacuity witness `Papers.arxiv_2106_02917.uniform_portfolio_standing_witness` and sharp monochromaticity characterizations `Papers.arxiv_2106_02917.uniform_portfolio_all_same_class_iff` and `Papers.arxiv_2106_02917.uniform_portfolio_all_same_class_iff_eq_one` ($1 - 1 / n < t_a$, or $n = 1$ for $0 < t_a \le 1 / 2$). No downstream results depend on this remark (`0` omitted).

4. **Second-Portfolio Revenue Numerator and Discrete Stationarity in Section "Productivity"** (`On_the_Stratification_of_Product_Portfolios.tex:338–369`, Tables 5–6 at `370–408`, and Appendix at `434–447`, `arXiv:2106.02917v1`):
   - Line 338 and Equation (9) define $J$ as the combined revenue of the second portfolio ($S_j = J / j$), whereas Equations (10), (11), and the Appendix write $j J$ in the numerator $(p S_p + j J) / (p + j)$, contrasting with Tables 5–6 (`table5Revenue`, `table6SecondRevenue` $= (20, 20, 20)$) where $J = 60, j = 3, r_1 = 100$ yields $(100 + 60)/(1 + 3) = 40$ rather than $(100 + 3 \cdot 60)/4 = 70$ (`Papers.arxiv_2106_02917.eq10_extra_factor_counterexample`, `Papers.arxiv_2106_02917.eq11_extra_factor_counterexample`). `Papers.arxiv_2106_02917.blendedProductivity` and `Papers.arxiv_2106_02917.continuousBlendedProductivity` formalize the consistent $(p S_p + J) / (p + j)$ and $(\int_0^p r(x)\,dx + J)/(p + j)$ definitions and unify them with $p S_p + j S_j$ (`blendedProductivity_eq_of_prefixProductivity`, `blendedProductivity_eq_of_secondProductivity`).
   - Line 368 asserts discrete maximization when $r_p = T_p$ and cites Table 5. On integer indices $p$, exact equality $r_p = T_p$ is sufficient for global optimality on sorted portfolios (`Papers.arxiv_2106_02917.isMaxOn_blendedProductivity_of_eq`) but not necessary: in Table 5, $T_p$ attains its unique maximum at $p = 5$ ($T_5 = 460 / 8 = 57.5$, rounded to $58$) while $r_p \ne T_p$ for all $p \in \{1, \dots, 9\}$ (`Papers.arxiv_2106_02917.table5_unique_maximizer`, `Papers.arxiv_2106_02917.discrete_stationary_eq_counterexample`). The sharp necessary and sufficient condition is the discrete crossing pair $T_{p^*} \le r_{p^*}$ and $r_{p^* + 1} \le T_{p^*}$ (`Papers.arxiv_2106_02917.isMaxOn_blendedProductivity_iff_crossing`). In the continuous model on $[0, b]$, interior stationarity $r(p^*) = T(p^*)$ is proved equivalent to $T'(p^*) = 0$ (`deriv_continuousBlendedProductivity`, `deriv_continuousBlendedProductivity_eq_zero_iff`), sufficient for global optimality under `AntitoneOn` (`isMaxOn_continuousBlendedProductivity_of_stationary`), and guaranteed to exist under the endpoint crossing bounds $J / j \le r(0)$ and $r(b) \le T(b)$ (`Papers.arxiv_2106_02917.exists_stationary_max_continuousBlendedProductivity`, witnessed on $r(x) = 100 - 10x$ at $p^* = \sqrt{57} - 3$ by `Papers.arxiv_2106_02917.linear_profile_stationary_max_witness`).
